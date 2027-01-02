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
          | FnOpRegular { kind = TraitMethod (tr, id); _ } when not internal
            -> (
              match
                Charon.GAstUtils.TraitDecls.find_opt tr.trait_decl_ref.id
                  c.trait_decls
              with
              | Some decl -> (
                  match TraitMethodId.Map.find_opt id decl.methods with
                  | Some m when not m.binder_value.signature.is_unsafe ->
                      List.filter_map
                        (function
                          | PeIdent (s, _) -> Some s
                          | _ -> None)
                        m.binder_value.item_meta.name
                      |> String.concat "::"
                  | _ -> reject span "missing or unsafe I/O method")
              | _ -> reject span "unknown I/O trait")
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

(* The native persist adapter must forward the locked store, terms and
   payload unchanged. Track copies and reborrows without fixing temporary IDs.
   The caller separately checks the guard access and save call targets. *)
let check_persist (f : fun_decl) =
  let env = Hashtbl.create 16 in
  List.iteri
    (fun i x -> Hashtbl.add env (LocalId.of_int (i + 1)) x)
    [ Store; High; Last; Log ];
  let saved = ref false in
  let visit (s : statement) =
    let bad () = reject s.span "altered peer persistence operands" in
    let rec read (p : place) =
      match p.kind with
      | PlaceLocal id -> (
          match Hashtbl.find_opt env id with
          | Some v -> v
          | None -> bad ())
      | PlaceProjection (q, Deref) -> read q
      | PlaceProjection (q, Field (None, _)) when read q = Store -> Store
      | _ -> bad ()
    in
    let arg = function
      | Move p | Copy (p, _) -> read p
      | _ -> bad ()
    in
    let put p v = Hashtbl.replace env (local s.span p) v in
    match s.kind with
    | Assign (p, Use (x, _)) -> put p (arg x)
    | Assign (p, RvRef (q, _, _)) -> put p (read q)
    | Call ({ args; safety = Inherit; _ }, dst, _) when not !saved -> (
        match List.map arg args with
        | [ Store ] -> put dst Store
        | [ Store; High; Last; Log ] ->
            saved := true;
            put dst Unit
        | _ -> bad ())
    | _ -> bad ()
  in
  List.iter visit (statements f);
  if not !saved then reject f.item_meta.span "missing peer persistence"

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
      "mark_durable";
    ]
  in
  let lookup n =
    if List.mem n [ "get"; "put"; "close_write" ] then
      BatchPool.functions c
      |> List.filter (fun (f : fun_decl) ->
             f.item_meta.is_local && f.signature.inputs <> []
             && path f = c.name ^ "::port::" ^ n)
      |> BatchPool.one n
    else
      BatchPool.find c
        ((if List.mem n ("flush" :: disk) then "storage::"
          else if List.mem n [ "receive_tcp"; "dispatch" ] then "server::"
          else if
            List.mem n
              [ "handle_rpc"; "process_vote"; "send_reply"; "admitted" ]
          then "peer::"
          else if
            List.mem n
              [
                "read_chunk";
                "read_frame";
                "add_chunk";
                "at_eof";
                "drain_stream";
                "release_frame";
                "transmit";
              ]
          then "port::"
          else "node::")
        ^ n)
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
          "port::receive";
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
      ("server::drain", [ "adapters::next"; "server::route"; "framing::feed" ]);
      ("node::serve", [ "server::serve" ]);
      ("peer::peer", [ "peer::decode"; "peer::handle_rpc" ]);
      ( "peer::decode",
        [
          "wire::unrequest";
          "wire::unlength";
          "framing::payload";
          "wire::size_ok";
          "peer::tags";
        ] );
      ("port::receive", [ "port::new"; "port::read_frame"; "port::failure" ]);
      ("node::valid_body", [ "framing::payload"; "storage::valid_log" ]);
      ("peer::admitted", [ "wire::route" ]);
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
  let ok = "core::result::is_ok"
  and join = [ "std::path::deref"; "std::path::join" ] in
  (* The listener and server traits are extracted separately. Check their
     native implementations too, distinguishing Node::client by arity. *)
  let option = [ "core::option::as_ref"; "core::option::unwrap" ] in
  let timeout setter =
    option @ [ "core::time::from_millis"; "std::net::tcp::" ^ setter; ok ]
  in
  List.iter
    (fun (name, arity, seq) ->
      let f =
        BatchPool.functions c
        |> List.filter (fun (f : fun_decl) ->
               f.item_meta.is_local
               && path f = local_path ("node::" ^ name)
               && List.length f.signature.inputs = arity)
        |> BatchPool.one name
      in
      check_calls c f seq;
      if name = "persist" then check_persist f)
    [
      ( "lock_terms",
        1,
        [
          "std::sync::poison::mutex::lock";
          "core::result::unwrap";
          "std::sync::poison::mutex::deref";
          local_path "storage::read_terms";
        ] );
      ( "persist",
        4,
        [
          "core::option::as_mut";
          "core::option::unwrap";
          "std::sync::poison::mutex::deref_mut";
          local_path "storage::save";
        ] );
      ( "contact",
        1,
        [
          "std::time::now";
          "core::option::as_mut";
          "core::option::unwrap";
          "std::sync::poison::mutex::deref_mut";
        ] );
      ( "snapshot",
        1,
        option
        @ [
            "std::sync::poison::mutex::deref";
            local_path "storage::log";
            "alloc::slice::to_vec";
          ] );
      ("unlock", 1, [ "core::option::take"; "core::mem::drop" ]);
      ( "put",
        2,
        [
          "core::option::as_mut";
          "core::option::unwrap";
          local_path "port::new";
          local_path "port::put";
        ] );
      ( "close_write",
        1,
        [
          "core::option::as_mut";
          "core::option::unwrap";
          local_path "port::new";
          local_path "port::close_write";
        ] );
      ( "accept",
        1,
        [ "std::net::tcp::accept"; "core::result::ok"; "core::option::map" ] );
      ( "spawn",
        2,
        [
          "alloc::rcs::arc::clone";
          "std::sync::mpsc::clone";
          "alloc::vec::clone";
          "std::thread::functions::spawn";
        ] );
      ("spawn::call_once", 2, [ "alloc::vec::deref"; local_path "node::serve" ]);
      ("read_timeout", 2, timeout "set_read_timeout");
      ("write_timeout", 2, timeout "set_write_timeout");
      ("nodelay", 2, option @ [ "std::net::tcp::set_nodelay"; ok ]);
      ( "get",
        1,
        [
          "core::option::as_mut";
          "core::option::unwrap";
          local_path "port::new";
          local_path "port::get";
        ] );
      ( "client",
        4,
        [
          "core::option::take";
          "core::option::unwrap";
          "std::sync::mpsc::send";
          ok;
        ] );
    ];
  List.iter
    (fun (n, seq) -> check_calls c (lookup n) seq)
    [
      ( "create_pending",
        join
        @ [ "std::fs::create"; "core::result::ok"; "core::option::is_some" ] );
      ( "write_pending",
        [
          "core::option::as_mut";
          "core::option::unwrap";
          local_path "port::new";
          local_path "storage::encode";
          "alloc::vec::deref";
          local_path "adapters::write_all";
        ] );
      ( "sync_pending",
        [
          "core::option::as_ref";
          "core::option::unwrap";
          "std::fs::sync_all";
          ok;
        ] );
      ("replace_vote", join @ join @ [ "std::fs::rename"; ok ]);
      ("sync_parent", [ "std::fs::sync_all"; ok ]);
      ("mark_durable", []);
      ("read_chunk", [ local_path "adapters::next" ]);
      ("add_chunk", [ "alloc::vec::deref"; local_path "framing::feed" ]);
      ("release_frame", [ "core::mem::take" ]);
      ( "transmit",
        [
          local_path "port::new";
          local_path "adapters::transmit";
          local_path "port::failure";
        ] );
      ( "put",
        [
          "core::io::write::Write::write";
          "core::io::error::kind";
          "core::io::error::eq";
        ] );
      ( "get",
        [
          "core::array::repeat";
          "core::array::as_mut_slice";
          "alloc::io::read::Read::read";
          "core::array::as_slice";
          "core::slice::len";
          "core::array::index";
          "alloc::slice::to_vec";
          "core::io::error::kind";
          "core::io::error::eq";
        ] );
      ("close_write", [ "std::net::tcp::shutdown" ]);
      ( "valid_header",
        [
          local_path "wire::unresponse";
          local_path "wire::valid_reply";
          "alloc::vec::deref";
          local_path "node::valid_body";
        ] );
      ("process_vote", [ local_path "peer::respond" ]);
      ("read_payload", [ local_path "wire::unresponse"; "core::mem::take" ]);
      ( "receive_reply",
        [
          "alloc::vec::len";
          local_path "port::receive";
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
          local_path "port::transmit";
          "core::result::is_ok";
        ] );
      ( "send_reply",
        [
          "core::option::take";
          "alloc::vec::len";
          local_path "wire::response";
          "core::array::as_slice";
          "alloc::vec::deref";
          local_path "framing::encode_reply";
          "alloc::vec::deref";
          local_path "adapters::transmit";
        ] );
    ];
  (* A primitive's success must be the actual final call result. A negated or
     discarded return must not receive the same Boolean effect label. *)
  let meaningful (b : block) =
    List.filter
      (fun (s : statement) ->
        match s.kind with
        | StorageLive _ | StorageDead _ | Borrowck _ | Drop _ -> false
        | _ -> true)
      b.statements
  in
  List.iter
    (fun name ->
      let b = (body (lookup name)).body in
      match List.rev (meaningful b) with
      | { kind = Return; _ } :: { kind = Call (_, dst, _); _ } :: _
        when local b.span dst = LocalId.zero -> ()
      | { kind = Return; _ }
        :: { kind = Assign (ret, Use ((Copy (p, _) | Move p), _)); _ }
        :: { kind = Call (_, dst, _); _ }
        :: _
        when local b.span ret = LocalId.zero
             && local b.span p = local b.span dst -> ()
      | _ -> reject b.span ("ignored or altered status in " ^ name))
    [
      "create_pending";
      "write_pending";
      "sync_pending";
      "replace_vote";
      "sync_parent";
      "add_chunk";
    ];
  let mark = (body (lookup "mark_durable")).body in
  let committed =
    match meaningful mark with
    | [
     {
       kind =
         Assign
           ( {
               kind =
                 PlaceProjection
                   ({ kind = PlaceProjection (ctx, Deref); _ }, Field (None, i));
               _;
             },
             Use (Constant { kind = CBool true; _ }, _) );
       _;
     };
     { kind = Assign (ret, Aggregate (_, [])); _ };
     { kind = Return; _ };
    ]
      when local mark.span ctx = LocalId.of_int 1
           && local mark.span ret = LocalId.zero -> i
    | _ -> reject mark.span "invalid durable marker"
  in
  let sync =
    BatchPool.functions c
    |> List.filter (fun (f : fun_decl) ->
           f.item_meta.is_local && f.signature.inputs <> []
           && path f = local_path "storage::sync")
    |> BatchPool.one "storage::sync"
  in
  let b = (body sync).body in
  let bad () = reject b.span "missing fail-stop publication check" in
  (match List.rev (meaningful b) with
  | { kind = Return; _ }
    :: { kind = Assign (_, Aggregate (_, [])); _ }
    :: {
         kind =
           Switch
             ( {
                 scrutinee = SwitchValue (Move pred);
                 branches = [ ({ kind = CBool false; _ }, no) ];
                 fallback = Some yes;
               },
               arms );
         _;
       }
    :: {
         kind =
           Assign
             ( tmp,
               Use
                 ( Copy ({ kind = PlaceProjection (ctx, Field (None, i)); _ }, _),
                   _ ) );
         _;
       }
    :: { kind = Call ({ args = [ Move arg ]; _ }, _, _); _ }
    :: {
         kind =
           Assign
             (arg', RvRef ({ kind = PlaceProjection (ptr, Deref); _ }, _, _));
         _;
       }
    :: { kind = Assign (ptr', RvRef (ctx', _, _)); _ }
    :: { kind = Assign (init, Aggregate (_, fields)); _ }
    :: _
    when i = committed
         && local b.span tmp = local b.span pred
         && local b.span arg = local b.span arg'
         && local b.span ptr = local b.span ptr'
         && local b.span ctx = local b.span ctx'
         && local b.span init = local b.span ctx
         && List.length arms = 2 -> (
      match
        ( List.nth_opt fields (FieldId.to_int i),
          meaningful (List.nth arms (BranchId.to_int yes)),
          List.rev (meaningful (List.nth arms (BranchId.to_int no))) )
      with
      | ( Some (Constant { kind = CBool false; _ }),
          [],
          { kind = Panic _; _ } :: _ ) -> ()
      | _ -> bad ())
  | _ -> bad ());
  (* Associate the EOF latch with the actual Input::Eof branch, never
     the error fallback. Resolve variants by name, not numeric tag. *)
  let variant span (ty : type_decl_ref) tag =
    match TypeDeclId.Map.find_opt ty.id c.type_decls with
    | Some (Ok { kind = Enum vs; _ }) -> (VariantId.nth vs tag).variant_name
    | _ -> reject span "missing I/O enum"
  in
  let check_bool span value (arm : block) =
    match List.rev (meaningful arm) with
    | { kind = Assign (ret, Use (Constant { kind = CBool bit; _ }, _)); _ }
      :: rest
      when local span ret = LocalId.zero && bit = value -> rest
    | _ -> reject span "invalid I/O branch status"
  in
  let read = (body (lookup "read_chunk")).body in
  let eof =
    match meaningful (body (lookup "at_eof")).body with
    | [
     {
       kind =
         Assign
           ( ret,
             Use
               ( Copy
                   ( {
                       kind =
                         PlaceProjection
                           ( { kind = PlaceProjection (ctx, Deref); _ },
                             Field (None, i) );
                       _;
                     },
                     _ ),
                 _ ) );
       _;
     };
     { kind = Return; _ };
    ]
      when local read.span ctx = LocalId.of_int 1
           && local read.span ret = LocalId.zero -> i
    | _ -> reject read.span "invalid EOF check"
  in
  let cases b =
    match List.rev (meaningful b) with
    | { kind = Return; _ }
      :: {
           kind =
             Switch
               ({ scrutinee = SwitchDiscriminant p; branches; fallback }, arms);
           _;
         }
      :: { kind = Call (call, dst, _); _ }
      :: rest
      when local b.span p = local b.span dst ->
        let arm j = List.nth arms (BranchId.to_int j) in
        let by_name name =
          List.filter_map
            (fun ((v : constant_expr), j) ->
              match v.kind with
              | CDiscriminant (ty, tag) when variant b.span ty tag = name ->
                  Some (arm j)
              | _ -> None)
            branches
          |> BatchPool.one name
        in
        (by_name, Option.map arm fallback, call, rest, List.length branches)
    | _ -> reject b.span "missing device result switch"
  in
  let arm, other, _, _, count = cases read in
  (match (check_bool read.span false (arm "Eof"), other) with
  | ( [
        {
          kind =
            Assign
              ( {
                  kind =
                    PlaceProjection
                      ( { kind = PlaceProjection (ctx, Deref); _ },
                        Field (None, i) );
                  _;
                },
                Use (Constant { kind = CBool true; _ }, _) );
          _;
        };
      ],
      Some error )
    when count = 2
         && local read.span ctx = LocalId.of_int 1
         && i = eof
         && check_bool read.span false error = [] -> ()
  | _ -> reject read.span "error confused with EOF");
  ignore (check_bool read.span true (arm "Chunk"));
  let close = (body (lookup "close_write")).body in
  let arm, other, call, rest, count = cases close in
  (match (call.args, rest) with
  | ( [ Move _; Move mode ],
      {
        kind = Assign (tmp, Aggregate (AggregatedAdt (ty, Some tag, None), []));
        _;
      }
      :: _ )
    when count = 2 && other = None
         && local close.span mode = local close.span tmp
         && variant close.span ty tag = "Write" -> ()
  | _ -> reject close.span "expected write half-close");
  ignore (check_bool close.span true (arm "Ok"));
  ignore (check_bool close.span false (arm "Err"));
  (* Inspect the result arms of the single-call shims. Treat only a zero
     read as EOF. An ordinary OS error must never become a retry or EOF. *)
  let expect_event name block =
    match List.rev (meaningful block) with
    | {
        kind = Assign (ret, Aggregate (AggregatedAdt (ty, Some tag, None), _));
        _;
      }
      :: _
      when local block.span ret = LocalId.zero
           && variant block.span ty tag = name -> ()
    | _ -> reject block.span ("expected I/O event " ^ name)
  in
  let guarded b =
    match List.rev (meaningful b) with
    | {
        kind =
          Switch
            ( {
                scrutinee = SwitchValue _;
                branches = [ ({ kind = CBool bit; _ }, one) ];
                fallback = Some other;
              },
              arms );
        _;
      }
      :: _
      when List.length arms = 2 ->
        let at i = List.nth arms (BranchId.to_int i) in
        if bit then (at one, at other) else (at other, at one)
    | _ -> reject b.span "missing primitive status test"
  in
  let outcomes n =
    let b = (body (lookup n)).body in
    let arm, other, _, _, count = cases b in
    if other <> None || count <> 2 then reject b.span "missing I/O error";
    let retry, fail = guarded (arm "Err") in
    expect_event "Interrupted" retry;
    expect_event "Failed" fail;
    arm "Ok"
  in
  expect_event "Wrote" (outcomes "put");
  (match meaningful (outcomes "get") with
  | [
   {
     kind =
       Switch
         ( {
             scrutinee = SwitchValue _;
             branches =
               [ ({ kind = CInteger (UnsignedInteger (Usize, n)); _ }, zero) ];
             fallback = Some data;
           },
           arms );
     _;
   };
  ]
    when Z.equal n Z.zero && List.length arms = 2 ->
      expect_event "Eof" (List.nth arms (BranchId.to_int zero));
      let valid, oversize = guarded (List.nth arms (BranchId.to_int data)) in
      expect_event "Chunk" valid;
      expect_event "Failed" oversize
  | _ -> reject read.span "missing zero read test");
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
