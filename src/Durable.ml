(** Normal-path LLBC effects for a single-record durable handler. The transport
    module is the trusted boundary. Both the transition and response must be
    closed pure functions. *)
open Types

open Values
open Expressions
open LlbcAst
open Concurrent

type origin = Port | Key | Input | Old | Decision | Next | Send | Unit
type instruction = Load | Apply | Persist | Guard | Transmit

let name = function
  | Load -> ".load"
  | Apply -> ".apply"
  | Persist -> ".persist"
  | Guard -> ".guardSend"
  | Transmit -> ".transmit"

(* The projected crate has no helper or global declarations. Check those
   dependencies before translation, including in nested branches. *)
let closed f =
  let b = (body f).body in
  let check =
    object
      inherit [_] iter_statement as super
      method! visit_statement _ st = super#visit_statement st.span st

      method! visit_PlaceGlobal span _ =
        reject span "global in pure protocol function"

      method! visit_Call span _ _ _ =
        reject span "call in pure protocol function"
    end
  in
  check#visit_block b.span b

let project (c : crate) =
  let entry = BatchPool.find c "handle"
  and transition = BatchPool.find c "transition" in
  let u32 = TScalar (TInteger (Unsigned U32))
  and u64 = TScalar (TInteger (Unsigned U64)) in
  (match entry.signature.inputs with
  | [ TRef (_, TAdt port, _); k; TAdt event ]
    when k = u32
         && BatchPool.type_path c port.id = c.name ^ "::transport::Port"
         && BatchPool.is_tuple c event.id
         && event.generics.types
            = [ TScalar (TInteger (Unsigned U8)); u32; u32; u64; u64 ] -> ()
  | _ -> reject entry.item_meta.span "expected (&Port, u32, Event)");
  let env = Hashtbl.create 32 in
  List.iteri
    (fun i x -> Hashtbl.add env (LocalId.of_int (i + 1)) x)
    [ Port; Key; Input ];
  let flow = ref [] in
  let emit op origin =
    flow := op :: !flow;
    origin
  in
  let visit (s : statement) =
    let bad msg = reject s.span msg in
    let rec read (p : place) =
      match p.kind with
      | PlaceLocal k -> (
          match Hashtbl.find_opt env k with
          | Some x -> x
          | None -> bad "unbound operand")
      | PlaceProjection (p, Deref) -> read p
      | PlaceProjection (p, Field (None, i)) when read p = Decision -> (
          match FieldId.to_int i with
          | 0 -> Next
          | 1 -> Send
          | _ -> bad "decision field")
      | _ -> bad "unsupported projection"
    in
    let put p x = Hashtbl.replace env (local s.span p) x in
    let arg = function
      | Move p ->
          let x = read p in
          Hashtbl.remove env (local s.span p);
          x
      | Copy (p, _) -> read p
      | _ -> bad "unexpected argument"
    in
    match s.kind with
    | StorageLive _ | StorageDead _ | Borrowck _ -> ()
    | Assign (p, Use (x, _)) -> put p (arg x)
    | Assign (p, RvRef (q, _, _)) -> put p (read q)
    | Assign (p, Aggregate (AggregatedAdt (t, None, None), []))
      when BatchPool.is_tuple c t.id -> put p Unit
    | Call
        ( { func = FnOpRegular { kind = Fun id; _ }; args; safety = Inherit },
          p,
          _ ) ->
        let callee =
          match FunDeclId.Map.find_opt id c.fun_decls with
          | Some (Ok f) when f.item_meta.is_local && not f.signature.is_unsafe
            -> f
          | _ -> bad "expected safe local callee"
        in
        let port n = path callee = c.name ^ "::transport::" ^ n in
        put p
          (match List.map arg args with
          | [ Port; Key ] when port "load" -> emit Load Old
          | [ Old; Input ] when id = transition.def_id -> emit Apply Decision
          | [ Port; Key; Next ] when port "persist" -> emit Persist Unit
          | [ Port; Key; Next ] when port "transmit" -> emit Transmit Unit
          | _ -> bad ("unexpected operands or call: " ^ path callee))
    | Switch
        ( {
            scrutinee = SwitchValue x;
            branches = [ ({ kind = CBool false; _ }, no) ];
            fallback = Some yes;
          },
          bs )
      when arg x = Send && List.length bs = 2 -> (
        let arm id =
          (List.nth bs (BranchId.to_int id)).statements
          |> List.filter_map (fun (s : statement) ->
                 match s.kind with
                 | StorageLive _ | StorageDead _ | Borrowck _ -> None
                 | k -> Some k)
        in
        match (arm no, arm yes) with
        | ( [ Assign (p, Aggregate (AggregatedAdt (t, None, None), [])); Return ],
            [] )
          when local s.span p = LocalId.zero && BatchPool.is_tuple c t.id ->
            ignore (emit Guard Unit)
        | _ -> bad "expected return on suppressed transmission")
    | _ -> bad "unsupported durable handler control flow"
  in
  List.iter visit (statements entry);
  let ops = List.rev !flow in
  if
    ops <> [ Load; Apply; Persist; Guard; Transmit ]
    || Hashtbl.find_opt env LocalId.zero <> Some Unit
  then
    reject entry.item_meta.span
      "expected load, decide, persist, then conditional transmission";
  let write dir =
    let ch = open_out (Filename.concat dir "DurableProgram.lean") in
    Fun.protect
      ~finally:(fun () -> close_out ch)
      (fun () ->
        Printf.fprintf ch
          {|-- Generated by Aeneas -distributed
module
public import Aeneas.Concurrent.DurableIR
@[expose] public section
namespace extracted_durable
def program : List Aeneas.Concurrent.Durable.Op := [%s]
end extracted_durable
|}
          (String.concat ", " (List.map name ops)))
  in
  let respond = BatchPool.find c "respond" in
  closed respond;
  closed transition;
  ( BatchPool.core
      ~additional:[ ("respond", respond) ]
      ~name:"durable_core" ~fn:"transition" c transition,
    write )
