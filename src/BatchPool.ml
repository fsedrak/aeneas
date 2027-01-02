(** Symbolic data flow for a closed batch of jobs. Local and type IDs are read
    from the input. Only Rust's argument and tuple ABI has positions. *)
open Types

open Values
open Expressions
open LlbcAst
open Concurrent

type bound = Workers | Capacity | Literal of Z.t

type origin =
  | Bound of bound
  | Jobs
  | Cancel
  | Lose
  | Length
  | Limit of bound
  | Rejected
  | Mutex
  | Shared
  | Gate of bound
  | Barrier of bound
  | Handles
  | Range of bound
  | Iterator of bound
  | Next of bound
  | Cell
  | Sync of bound
  | Closure of type_decl_id * origin list
  | Handle
  | Unit
  | Into
  | Mapped
  | Replies
  | Unique
  | Inner
  | Remaining
  | Slot
  | Locked
  | Guard
  | Protected
  | Ticket
  | Passed
  | Answer
  | Joined
  | Tuple of origin list
  | Outcome
  | Dead

type scope = Parent | Iteration | Worker | Mapper

let fail msg = raise (Unsupported ("batch LLBC: " ^ msg))
let ensure b msg = if not b then fail msg

let one msg = function
  | [ v ] -> v
  | _ -> fail ("missing or ambiguous " ^ msg)

let functions (c : crate) = Charon.GAstUtils.FunDecls.values c.fun_decls

let find c name =
  functions c
  |> List.filter (fun (f : fun_decl) ->
         f.item_meta.is_local && f.src = NormalFun
         && path f = c.name ^ "::" ^ name)
  |> one name

let applies c =
  List.exists
    (fun (f : fun_decl) ->
      f.item_meta.is_local && f.src = NormalFun
      && path f = c.name ^ "::run_pool"
      && f.signature.inputs <> [])
    (functions c)

let type_path (c : crate) id =
  match TypeDeclId.Map.find_opt id c.type_decls with
  | Some (Ok t) ->
      t.item_meta.name
      |> List.filter_map (function
           | PeIdent (n, _) -> Some n
           | _ -> None)
      |> String.concat "::"
  | _ -> fail "unresolved type"

let closure c name key =
  functions c
  |> List.filter (fun (f : fun_decl) ->
         f.item_meta.is_local
         && Filename.check_suffix (path f) ("::" ^ name)
         &&
         match f.signature.inputs with
         | TAdt t :: _ | TRef (_, TAdt t, _) :: _ -> t.id = key
         | _ -> false)
  |> one name

let is_tuple (c : crate) id =
  match TypeDeclId.Map.find_opt id c.type_decls with
  | Some (Ok { item_meta = { name = [ PeBuiltin (PeTuple _, _) ]; _ }; _ }) ->
      true
  | _ -> false

let core ?(additional = []) ?(name = "batch_route") ?(fn = "route") (c : crate)
    (f : fun_decl) =
  let keep =
    Charon.GAstUtils.TypeDecls.values c.type_decls
    |> List.filter (fun (t : type_decl) ->
           is_tuple c t.def_id || type_path c t.def_id = "core::option::Option")
  in
  let id s = PeIdent (s, Disambiguator.zero) in
  let pure =
    List.map
      (fun (fn, (f : fun_decl)) ->
        { f with item_meta = { f.item_meta with name = [ id name; id fn ] } })
      ((fn, f) :: additional)
  in
  {
    c with
    name;
    entry_point = None;
    fun_decls =
      FunDeclId.Map.of_list
        (List.map (fun (f : fun_decl) -> (f.def_id, Ok f)) pure);
    type_decls =
      TypeDeclId.Map.of_list
        (List.map (fun (t : type_decl) -> (t.def_id, Ok t)) keep);
    declarations =
      Some
        (List.map (fun (t : type_decl) -> TypeGroup (NonRecGroup t.def_id)) keep
        @ List.map (fun (f : fun_decl) -> FunGroup (NonRecGroup f.def_id)) pure
        );
    assoc_item_names = TraitDeclId.Map.of_list [];
    global_decls = GlobalDeclId.Map.of_list [];
    trait_impls = TraitImplId.Map.of_list [];
    trait_decls = TraitDeclId.Map.of_list [];
  }

let deque = "alloc::collections::vec_deque::"
let barrier = "std::sync::barrier::"
let iter = "core::iter::traits::iterator::Iterator::"
let vec = "alloc::vec::"

let bound = function
  | Workers -> ".workers"
  | Capacity -> ".capacity"
  | Literal n -> ".literal " ^ Z.to_string n

let project (c : crate) =
  let root = find c "run_pool" and route = find c "route" in
  let usize = TScalar (TInteger (Unsigned Usize))
  and u32 = TScalar (TInteger (Unsigned U32)) in
  (match root.signature.inputs with
  | [ a; b; TAdt t; d; e ]
    when a = usize && b = usize && d = u32 && e = TScalar TBool
         && type_path c t.id = "alloc::collections::vec_deque::VecDeque"
         &&
         match t.generics.types with
         | a :: _ -> a = u32
         | _ -> false -> ()
  | _ -> fail "expected (usize, usize, VecDeque<u32>, u32, bool)");
  let limit = ref None and count = ref None and parties = ref None in
  let handles = ref None in
  let events = ref [] in
  let record e = events := e :: !events in
  let once r x =
    ensure (!r = None) "duplicate configuration";
    r := Some x
  in
  let rec analyze scope (f : fun_decl) inputs expected =
    let env = Hashtbl.create 32 in
    List.iteri (fun i v -> Hashtbl.add env (LocalId.of_int (i + 1)) v) inputs;
    let rec read (p : place) =
      match p.kind with
      | PlaceLocal k -> (
          match Hashtbl.find_opt env k with
          | Some v when v <> Dead -> v
          | _ -> reject f.item_meta.span "unknown or consumed local")
      | PlaceProjection (q, Deref) -> read q
      | PlaceProjection (q, Field (None, i)) -> (
          match read q with
          | Tuple vs -> (
              match List.nth_opt vs (FieldId.to_int i) with
              | Some v -> v
              | _ -> fail "bad capture")
          | _ -> fail "unexpected field")
      | _ -> fail "unsupported projection"
    in
    let move (p : place) =
      let v = read p in
      (match p.kind with
      | PlaceLocal k -> Hashtbl.replace env k Dead
      | _ -> ());
      v
    in
    let operand = function
      | Move p -> move p
      | Copy (p, _) -> read p
      | Constant { kind = CInteger (UnsignedInteger (Usize, n)); _ } ->
          Bound (Literal n)
      | _ -> fail "unexpected operand"
    in
    let rec visit phase (s : statement) =
      let put p v = Hashtbl.replace env (local s.span p) v in
      match s.kind with
      | StorageLive _ | StorageDead _ | Borrowck _ -> ()
      | Assign (d, Use (x, _)) -> put d (operand x)
      | Assign (d, RvRef (p, _, _)) -> put d (read p)
      | Assign (d, Aggregate (AggregatedAdt (t, None, None), xs)) ->
          let values = List.map operand xs in
          let v =
            match values with
            | [ Bound (Literal n); Bound b ]
              when Z.equal n Z.zero
                   && type_path c t.id = "core::ops::range::Range" -> Range b
            | [ Rejected; Replies; Remaining ] when is_tuple c t.id -> Outcome
            | _ -> Closure (t.id, values)
          in
          put d v
      | Call
          ( {
              func = FnOpRegular { kind = Fun id; generics };
              args;
              safety = Inherit;
            },
            d,
            _ ) ->
          let callee =
            match FunDeclId.Map.find_opt id c.fun_decls with
            | Some (Ok f) -> f
            | _ -> fail "callee"
          in
          let name = path callee in
          let is n = (not callee.item_meta.is_local) && name = n in
          let v =
            match (phase, List.map operand args) with
            | Parent, [ Jobs ] when is (deque ^ "len") -> Length
            | Parent, ([ Bound b; Length ] | [ Length; Bound b ])
              when is "core::cmp::impls::min" || is "core::cmp::min" -> Limit b
            | Parent, [ Jobs; Limit b ] when is (deque ^ "split_off") ->
                once limit b;
                record ".admit";
                Rejected
            | Parent, [ Jobs ] when is (mutex ^ "new") -> Mutex
            | Parent, [ Mutex ] when is (arc ^ "new") ->
                record ".share";
                Shared
            | Parent, [ Bound b ] when is (barrier ^ "new") -> Gate b
            | Parent, [ Gate b ] when is (arc ^ "new") ->
                once parties b;
                Barrier b
            | Parent, [] when is (vec ^ "new") ->
                once handles ();
                Handles
            | Parent, [ Range b ]
              when is "core::iter::traits::collect::into_iter" -> Iterator b
            | Iteration, [ Iterator b ] when is "core::iter::range::next" ->
                record ".next";
                Next b
            | Iteration, [ Shared ] when is (arc ^ "clone") -> Cell
            | Iteration, [ Barrier b ] when is (arc ^ "clone") -> Sync b
            | Iteration, [ Closure (key, captures) ]
              when is "std::thread::functions::spawn" ->
                ensure
                  (match generics.types with
                  | TAdt t :: _ -> t.id = key
                  | _ -> false)
                  "spawn type";
                ensure
                  (List.length captures = 4
                  && List.mem Cell captures && List.mem Lose captures
                  && List.mem Cancel captures
                  && List.exists
                       (function
                         | Sync b -> Some b = !count
                         | _ -> false)
                       captures)
                  "capture or barrier mismatch";
                record ".spawn";
                analyze Worker
                  (closure c "call_once" key)
                  [ Tuple captures; Unit ] Answer;
                Handle
            | Iteration, [ Handles; Handle ] when is (vec ^ "push") ->
                record ".push";
                Unit
            | Parent, [ Handles ] when is (vec ^ "into_iter") ->
                record ".consume";
                Into
            | Parent, [ Into; Closure (key, []) ] when is (iter ^ "map") ->
                analyze Mapper (closure c "call_mut" key)
                  [ Unit; Tuple [ Handle ] ] Answer;
                Mapped
            | Parent, [ Mapped ] when is (iter ^ "collect") ->
                record ".collect";
                Replies
            | Parent, [ Shared ] when is (arc ^ "try_unwrap") ->
                record ".unique";
                Unique
            | Parent, [ Unique ] when is unwrap -> Mutex
            | Parent, [ Mutex ] when is (mutex ^ "into_inner") -> Inner
            | Parent, [ Inner ] when is unwrap ->
                record ".remaining";
                Remaining
            | Worker, [ Guard ] when is "core::mem::drop" ->
                record ".unlock";
                Unit
            | Worker, [ Cell ] when is (arc ^ "deref") -> Slot
            | Worker, [ Slot ] when is (mutex ^ "lock") ->
                record ".lock";
                Locked
            | Worker, [ Locked ] when is unwrap -> Guard
            | Worker, [ Guard ] when is (mutex ^ "deref_mut") -> Protected
            | Worker, [ Protected ] when is (deque ^ "pop_front") ->
                record ".pop";
                Ticket
            | Worker, [ Sync b ] when is (arc ^ "deref") -> Sync b
            | Worker, [ Sync _ ] when is (barrier ^ "wait") ->
                record ".wait";
                Passed
            | Worker, [ Ticket; Cancel; Lose ] when id = route.def_id ->
                record ".route";
                Answer
            | Mapper, [ Handle ] when is "std::thread::join_handle::join" ->
                record ".join";
                Joined
            | Mapper, [ Joined ] when is unwrap ->
                record ".unwrap";
                Answer
            | _ ->
                reject s.span
                  ("unsupported pool call or argument origin: " ^ name)
          in
          put d v
      | Loop b when phase = Parent ->
          let outer = Hashtbl.copy env in
          List.iter (visit Iteration) b.statements;
          (* Each iteration must preserve the provenance of live inputs,
             including the handle collection and the iterator itself. *)
          Hashtbl.iter
            (fun k v ->
              ensure (Hashtbl.find_opt env k = Some v) "changed loop input")
            outer;
          Hashtbl.clear env;
          Hashtbl.iter (Hashtbl.replace env) outer
      | Switch
          ({ scrutinee = SwitchDiscriminant p; branches; fallback = None }, bs)
        when phase = Iteration -> (
          let arm i =
            match
              List.find_opt
                (function
                  | ({ kind = CDiscriminant (_, k); _ } : constant_expr), _ ->
                      VariantId.to_int k = i
                  | _ -> false)
                branches
            with
            | Some (_, j) ->
                (List.nth bs (BranchId.to_int j)).statements
                |> List.filter_map (fun (s : statement) ->
                       match s.kind with
                       | StorageLive _ | StorageDead _ | Borrowck _ -> None
                       | k -> Some k)
            | _ -> fail "missing range arm"
          in
          ensure
            (List.length branches = 2
            && List.length bs = 2
            && arm 0 = [ Break 0 ]
            && arm 1 = [])
            "range edges";
          match read p with
          | Next b ->
              once count b;
              record ".range"
          | _ -> fail "range test")
      | Continue 0 when phase = Iteration -> record ".repeat"
      | Drop (p, _, Conditional, _) ->
          let i = local s.span p in
          (match Hashtbl.find_opt env i with
          | Some Guard -> record ".unlock"
          | Some (Barrier _ | Tuple _ | Dead) -> ()
          | _ -> reject s.span "unexpected resource drop");
          Hashtbl.replace env i Dead
      | _ -> reject s.span "unexpected pool control flow"
    in
    List.iter (visit scope) (statements f);
    ensure
      (Hashtbl.find_opt env LocalId.zero = Some expected)
      "wrong return value"
  in
  analyze Parent root
    [ Bound Workers; Bound Capacity; Jobs; Cancel; Lose ]
    Outcome;
  let flow = List.rev !events in
  ensure
    (flow
    = [
        ".admit";
        ".share";
        ".next";
        ".range";
        ".spawn";
        ".lock";
        ".pop";
        ".unlock";
        ".wait";
        ".route";
        ".push";
        ".repeat";
        ".consume";
        ".join";
        ".unwrap";
        ".collect";
        ".unique";
        ".remaining";
      ])
    "incomplete or reordered protocol";
  let n, k =
    match (!count, !limit) with
    | Some n, Some k when Some n = !parties -> (n, k)
    | _ -> fail "inconsistent worker count"
  in
  ensure (n <> Capacity && k <> Workers) "worker and capacity arguments crossed";
  let emit dest =
    let ch = open_out (Filename.concat dest "BatchProgram.lean") in
    Fun.protect
      ~finally:(fun () -> close_out ch)
      (fun () ->
        Printf.fprintf ch
          {|-- Generated by Aeneas -concurrent-pool
module
public import Aeneas.Concurrent.Batch
@[expose] public section
open Aeneas.Concurrent.Batch
namespace extracted_batch
def program : Program := ⟨%s, %s,
  [%s]⟩
end extracted_batch
|}
          (bound n) (bound k) (String.concat ", " flow))
  in
  (core c route, emit)
