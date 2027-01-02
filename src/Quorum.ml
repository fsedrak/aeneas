(** Recover the durable vote transaction, including which terms and log reach
    persistence and which result is released to the transport. *)
open Types

open Expressions
open LlbcAst
open Concurrent

type origin =
  | Store
  | Phase
  | Ballot
  | Log
  | Pair
  | High
  | Last
  | Decision
  | NewHigh
  | NewLast
  | Ack
  | Unit

(* Reject driver primitives whose normal path has lost the operation that
   justifies its effect label. Only the external calls below and the named
   local adapters are in the contract. *)
let check_calls ?(internal = false) c f expected =
  let calls = ref [] in
  let check =
    object
      inherit [_] iter_statement as super
      method! visit_statement _ st = super#visit_statement st.span st

      method! visit_Call span call _ _ =
        let callee =
          match call.func with
          | FnOpRegular { kind = Fun id; _ } -> (
              match FunDeclId.Map.find_opt id c.fun_decls with
              | Some (Ok fn)
                when (internal && not fn.item_meta.is_local)
                     || not fn.signature.is_unsafe -> path fn
              | _ -> reject span "unsafe or missing primitive")
          | _ -> reject span "indirect primitive"
        in
        if (not internal) || String.starts_with ~prefix:(c.name ^ "::") callee
        then calls := callee :: !calls
    end
  in
  let block = (body f).body in
  check#visit_block block.span block;
  if List.rev !calls <> expected then
    reject block.span
      ("unexpected primitive calls in " ^ path f ^ ": "
      ^ String.concat "," (List.rev !calls))

(* Lower the normal control flow of the driver's single-context routines.
   Preserve both switch arms, early returns and the innermost back edge.
   The effect implementations remain at the I/O boundary. *)
let controls (c : crate) =
  let disk =
    [
      "create_pending";
      "write_pending";
      "sync_pending";
      "replace_vote";
      "sync_parent";
    ]
  in
  let lookup n =
    BatchPool.find c
      ((if List.mem n ("flush" :: disk) then "storage::" else "node::") ^ n)
  in
  let effects =
    disk
    @ [
        "read_chunk";
        "add_chunk";
        "drain_stream";
        "at_eof";
        "release_frame";
        "admitted";
        "process_vote";
        "send_reply";
        "send_request";
        "receive_reply";
        "valid_header";
        "read_payload";
      ]
    @ [
        "more_peers";
        "ping";
        "receive_result";
        "current_result";
        "commit_result";
        "receive_tcp";
        "dispatch";
        "receive_udp";
        "reply_udp";
        "refresh";
        "expired";
        "pulse";
        "jobs";
        "elect";
        "clients";
        "more";
        "prepare_peer";
        "accept_peer";
        "prepare_loop";
        "accept_loop";
        "local_accept";
        "promises";
        "accepted";
        "install";
        "serving";
        "writing";
        "read_round";
        "submit_round";
        "answer_client";
      ]
  in
  let local_path n = c.name ^ "::" ^ n in
  (* Check that the surrounding Rust adapters actually use the lowered
     routines and the codec functions from the standalone wire crate. *)
  List.iter
    (fun (name, deps) ->
      let f =
        BatchPool.functions c
        |> List.filter (fun (f : fun_decl) ->
               f.item_meta.is_local
               && path f = local_path name
               && f.signature.inputs <> []
               &&
               match f.body with
               | StructuredBody _ -> true
               | _ -> false)
        |> BatchPool.one name
      in
      check_calls ~internal:true c f (List.map local_path deps))
    [
      ( "storage::save",
        [ "wire::changes"; "storage::valid_log"; "storage::sync" ] );
      ("storage::sync", [ "storage::flush" ]);
      ( "storage::open",
        [
          "storage::sync";
          "wire::unsnapshot";
          "storage::valid_log";
          "wire::recovery";
        ] );
      ("storage::encode", [ "wire::snapshot"; "wire::mirror" ]);
      ("storage::valid_log", [ "wire::size_ok" ]);
      ("node::frame", [ "wire::job"; "wire::times" ]);
      ("node::event", [ "wire::unjob"; "wire::untimes" ]);
      ("node::packet", [ "wire::packet" ]);
      ("node::decode", [ "wire::unpacket"; "wire::valid_worker" ]);
      ( "node::serve",
        [
          "node::timeout";
          "node::receive";
          "framing::client";
          "wire::unclient";
          "node::invalid";
          "framing::request";
          "wire::unrequest";
          "wire::unlength";
          "node::valid_body";
          "node::invalid";
          "node::handle_rpc";
          "node::invalid";
        ] );
      ("node::receive", [ "node::read_frame" ]);
      ("node::valid_body", [ "framing::payload"; "storage::valid_log" ]);
      ("node::admitted", [ "wire::route" ]);
      ( "node::rpc",
        [
          "node::timeout";
          "wire::request";
          "wire::length";
          "framing::encode_request";
          "node::invalid";
          "node::exchange";
        ] );
      ( "node::respond",
        [
          "storage::read_terms";
          "wire::action";
          "vote";
          "storage::read_terms";
          "storage::log";
        ] );
    ];
  let unwrap = "core::result::unwrap"
  and join = [ "std::path::deref"; "std::path::join" ] in
  List.iter
    (fun (n, seq) -> check_calls c (lookup n) seq)
    [
      ("create_pending", join @ [ "std::fs::create"; unwrap ]);
      ( "write_pending",
        [
          "core::option::as_mut";
          "core::option::unwrap";
          local_path "storage::encode";
          "alloc::vec::deref";
          "core::io::write::Write::write_all";
          unwrap;
        ] );
      ( "sync_pending",
        [
          "core::option::as_ref";
          "core::option::unwrap";
          "std::fs::sync_all";
          unwrap;
        ] );
      ("replace_vote", join @ join @ [ "std::fs::rename"; unwrap ]);
      ("sync_parent", [ "std::fs::sync_all"; unwrap ]);
      ("read_chunk", [ "core::array::as_mut_slice"; "std::net::tcp::read" ]);
      ("add_chunk", [ "core::array::index"; local_path "framing::feed" ]);
      ("release_frame", [ "core::mem::take" ]);
      ( "transmit",
        [
          "core::io::write::Write::write_all";
          "core::result::branch";
          "core::result::from_residual";
          "std::net::tcp::shutdown";
        ] );
      ( "valid_header",
        [
          local_path "wire::unresponse";
          local_path "wire::valid_reply";
          "alloc::vec::deref";
          local_path "node::valid_body";
        ] );
      ("process_vote", [ local_path "node::respond" ]);
      ("read_payload", [ local_path "wire::unresponse"; "core::mem::take" ]);
      ( "receive_reply",
        [
          "alloc::vec::len";
          local_path "node::receive";
          "alloc::vec::deref";
          "alloc::vec::deref";
          local_path "framing::reply";
          "core::array::as_mut_slice";
          "core::slice::copy_from_slice";
          "alloc::slice::to_vec";
        ] );
      ( "send_request",
        [
          "alloc::vec::deref";
          local_path "node::transmit";
          "core::result::is_ok";
        ] );
      ( "send_reply",
        [
          "core::option::take";
          "core::option::unwrap";
          "core::convert::num::from";
          "alloc::vec::len";
          local_path "wire::response";
          "core::array::as_slice";
          "alloc::vec::deref";
          local_path "framing::encode_reply";
          "alloc::vec::deref";
          local_path "node::transmit";
        ] );
    ];
  let ids = List.map (fun n -> ((lookup n).def_id, n)) effects in
  let lower n =
    let f = lookup n in
    let fail msg = reject f.item_meta.span (n ^ ": " ^ msg) in
    (match f.signature.inputs with
    | [ TRef (_, TAdt _, _) ] -> ()
    | _ -> fail "expected one driver context");
    let clean xs =
      List.filter
        (fun (s : statement) ->
          match s.kind with
          | StorageLive _ | StorageDead _ | Borrowck _ -> false
          | Assign (p, Aggregate (AggregatedAdt (t, None, None), []))
            when local s.span p = LocalId.zero && BatchPool.is_tuple c t.id ->
              false
          | _ -> true)
        xs
    in
    let rec emit loop (xs : statement list) tail =
      match xs with
      | [] -> tail
      | [ { kind = Return; _ } ] -> ".stop"
      | [ { kind = Continue 0; _ } ] when loop -> ".again"
      | [ { kind = Break 0; _ } ] when loop -> ".leave"
      | { kind = Loop b; _ } :: rest when not loop ->
          Printf.sprintf "(.repeatBody %s %s)"
            (emit true (clean b.statements) ".stop")
            (emit false rest tail)
      | {
          kind =
            Assign
              (tmp, RvRef ({ kind = PlaceProjection (ctx, Deref); _ }, _, _));
          span;
          _;
        }
        :: {
             kind =
               Call
                 ( {
                     func = FnOpRegular { kind = Fun id; _ };
                     args = [ Move arg ];
                     safety = Inherit;
                   },
                   dst,
                   _ );
             _;
           }
        :: rest
        when local span ctx = LocalId.of_int 1
             && local span tmp = local span arg
             && LocalId.to_int (local span tmp) > 1
             && LocalId.to_int (local span dst) > 1 -> (
          let op =
            match List.assoc_opt id ids with
            | Some op -> op
            | None -> fail "unknown driver effect"
          in
          let fn = lookup op in
          if fn.signature.is_unsafe then fail "unsafe driver effect";
          match rest with
          | {
              kind =
                Switch
                  ( {
                      scrutinee = SwitchValue (Move p);
                      branches = [ ({ kind = CBool bit; _ }, one) ];
                      fallback = Some other;
                    },
                    bs );
              _;
            }
            :: after
            when List.length bs = 2 && local span p = local span dst ->
              let next = emit loop after tail in
              let arm k =
                emit loop
                  (clean (List.nth bs (BranchId.to_int k)).statements)
                  next
              in
              let yes, no = if bit then (one, other) else (other, one) in
              Printf.sprintf "(.test .%s %s %s)" op (arm yes) (arm no)
          | _ -> Printf.sprintf "(.act .%s %s)" op (emit loop rest tail))
      | s :: _ -> reject s.span (n ^ ": unexpected driver control or operands")
    in
    Printf.sprintf "def %s : Code := %s" n
      (emit false (clean (body f).body.statements) ".stop")
  in
  List.map lower
    [
      "drain_stream";
      "read_frame";
      "handle_rpc";
      "exchange";
      "flush";
      "heartbeat_loop";
      "inbox_loop";
      "listen_loop";
      "worker_loop";
      "election_loop";
      "prepare_loop";
      "accept_loop";
      "campaign";
      "transact";
    ]
  |> String.concat "\n"

let project (c : crate) =
  let driver = controls c in
  let find = BatchPool.find c in
  let vote = find "vote"
  and advance = find "advance"
  and quorum = find "quorum"
  and prefer = find "prefer" in
  if StreamPool.has_entry c "handle" then
    reject vote.item_meta.span "ambiguous distributed entry";
  List.iter Durable.closed [ advance; quorum; prefer ];
  (match vote.signature.inputs with
  | [ TRef (_, TAdt store, _); p; b; TRef _ ]
    when BatchPool.type_path c store.id = c.name ^ "::storage::Store"
         && p = TScalar TBool && b = u64 -> ()
  | _ -> reject vote.item_meta.span "expected Store, phase, ballot and log");
  let env = Hashtbl.create 32 and effects = ref [] in
  List.iteri
    (fun i x -> Hashtbl.add env (LocalId.of_int (i + 1)) x)
    [ Store; Phase; Ballot; Log ];
  let emit op value =
    effects := op :: !effects;
    value
  in
  let visit (s : statement) =
    let bad msg = reject s.span msg in
    let rec read (p : place) =
      match p.kind with
      | PlaceLocal id -> (
          match Hashtbl.find_opt env id with
          | Some x -> x
          | None -> bad "unbound operand")
      | PlaceProjection (q, Deref) -> read q
      | PlaceProjection (q, Field (None, i)) -> (
          match (read q, FieldId.to_int i) with
          | Pair, 0 -> High
          | Pair, 1 -> Last
          | Decision, 0 -> NewHigh
          | Decision, 1 -> NewLast
          | Decision, 2 -> Ack
          | _ -> bad "unexpected decision field")
      | _ -> bad "projection"
    in
    let arg = function
      | Move p ->
          let x = read p in
          Hashtbl.remove env (local s.span p);
          x
      | Copy (p, _) -> read p
      | _ -> bad "unexpected vote argument"
    in
    let put p x = Hashtbl.replace env (local s.span p) x in
    match s.kind with
    | StorageLive _ | StorageDead _ | Borrowck _ -> ()
    | Assign (p, Use (x, _)) -> put p (arg x)
    | Assign (p, RvRef (q, _, _)) -> put p (read q)
    | Call
        ( { func = FnOpRegular { kind = Fun id; _ }; args; safety = Inherit },
          p,
          _ ) ->
        let callee =
          match FunDeclId.Map.find_opt id c.fun_decls with
          | Some (Ok f) when f.item_meta.is_local && not f.signature.is_unsafe
            -> f
          | _ -> bad "unsafe or external vote call"
        in
        let storage name = path callee = c.name ^ "::storage::" ^ name in
        put p
          (match List.map arg args with
          | [ Store ] when storage "read_terms" -> emit ".read" Pair
          | [ Phase; Ballot; High; Last ] when id = advance.def_id ->
              emit ".decide" Decision
          | [ Store; NewHigh; NewLast; Log ] when storage "save" ->
              emit ".sync" Unit
          | _ -> bad ("incorrect vote call: " ^ path callee))
    | _ -> bad "unexpected vote control flow"
  in
  List.iter visit (statements vote);
  if
    Hashtbl.find_opt env LocalId.zero <> Some Ack
    || List.rev !effects <> [ ".read"; ".decide"; ".sync" ]
  then
    reject vote.item_meta.span "vote must persist before returning the decision";
  let write dir =
    let ch = open_out (Filename.concat dir "ReplicaProgram.lean") in
    Fun.protect
      ~finally:(fun () -> close_out ch)
      (fun () ->
        Printf.fprintf ch
          {|-- Generated by Aeneas -distributed
module
public import Aeneas.Concurrent.ReplicaIR
@[expose] public section
namespace extracted_replica
def program : List Aeneas.Concurrent.Replica.Op := [%s, .reply]
open Aeneas.Concurrent.Replica
%s
end extracted_replica
|}
          (String.concat ", " (List.rev !effects))
          driver)
  in
  ( BatchPool.core
      ~additional:[ ("quorum", quorum); ("prefer", prefer) ]
      ~name:"replica_core" ~fn:"advance" c advance,
    write )
