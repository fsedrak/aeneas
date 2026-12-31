(** Typed LLBC lowering for the normal-path Arc<Mutex<u64>> fragment. This runs
    before the sequential pass can erase a guard write. *)
open Types

open Values
open Expressions
open LlbcAst

exception Unsupported of string

let reject (span : Meta.span) why =
  let p = span.data.beg_loc in
  raise
    (Unsupported
       (Printf.sprintf "concurrent LLBC at %d:%d: %s" p.line p.col why))

let check span ok why = if not ok then reject span why
let u64 = TScalar (TInteger (Unsigned U64))

let path (f : fun_decl) =
  List.filter_map
    (function
      | PeIdent (s, _) -> Some s
      | _ -> None)
    f.item_meta.name
  |> String.concat "::"

let body (f : fun_decl) =
  match f.body with
  | StructuredBody b when not f.signature.is_unsafe -> b
  | _ -> reject f.item_meta.span "expected a safe structured function"

let statements f =
  let b = body f in
  match List.rev b.body.statements with
  | { kind = Return; _ } :: rest ->
      List.rev rest
      |> List.filter (fun (s : statement) ->
             match s.kind with
             | StorageLive _ | StorageDead _ | Borrowck _ -> false
             | _ -> true)
  | _ -> reject b.span "expected a single normal return"

let local span (p : place) =
  match p.kind with
  | PlaceLocal id -> id
  | _ -> reject span "expected local"

let call_name (c : crate) span id =
  match FunDeclId.Map.find_opt id c.fun_decls with
  | Some (Ok f) when not f.item_meta.is_local -> path f
  | _ -> reject span "unknown or local call"

let ordinary c (s : statement) =
  match s.kind with
  | Call
      ( {
          func = FnOpRegular { kind = Fun id; generics };
          args = [ Move p ];
          safety = Inherit;
        },
        dst,
        _ ) ->
      (call_name c s.span id, local s.span p, local s.span dst, generics.types)
  | _ -> reject s.span "expected a direct single-argument call"

let literal span = function
  | Constant { kind = CInteger (UnsignedInteger (U64, _)); _ } as v -> v
  | _ -> reject span "expected u64 literal"

let unwrap = "core::result::unwrap"
let arc = "alloc::rcs::arc::"
let mutex = "std::sync::poison::mutex::"

(* Check all normal-path effects, including the use of the addition result. *)
let worker c closure =
  let fs = Charon.GAstUtils.FunDecls.values c.fun_decls in
  let f =
    match
      List.filter
        (fun (f : fun_decl) ->
          f.item_meta.is_local
          && Filename.check_suffix (path f) "::call_once"
          &&
          match f.signature.inputs with
          | TAdt t :: _ -> t.id = closure
          | _ -> false)
        fs
    with
    | [ f ] -> f
    | _ -> raise (Unsupported "unresolved closure capture")
  in
  let pos = f.item_meta.span in
  let ref_src (s : statement) =
    match s.kind with
    | Assign (d, RvRef (p, _, _)) -> (local s.span d, p.kind)
    | _ -> reject s.span "expected borrow"
  in
  let invoke name src s =
    let callee, arg, dst, _ = ordinary c s in
    check s.span (callee = name && src = arg) ("expected " ^ name);
    dst
  in
  match statements f with
  | [ a; b; d; e; g; h; i; add; store; unit; drop; env ] ->
      let captured, src = ref_src a in
      (match src with
      | PlaceProjection (p, Field (None, k))
        when local pos p = LocalId.of_int 1 && k = FieldId.zero -> ()
      | _ -> reject a.span "wrong captured field");
      let m = invoke (arc ^ "deref") captured b in
      let borrow, src = ref_src d in
      (match src with
      | PlaceProjection (p, Deref) when local pos p = m -> ()
      | _ -> reject d.span "wrong mutex");
      let guard = invoke unwrap (invoke (mutex ^ "lock") borrow e) g in
      let mut, src = ref_src h in
      check h.span (src = PlaceLocal guard) "wrong guard";
      let ptr = invoke (mutex ^ "deref_mut") mut i in
      let through (p : place) =
        match p.kind with
        | PlaceProjection (base, Deref) -> local pos base = ptr && p.ty = u64
        | _ -> false
      in
      let tmp, op, rhs =
        match add.kind with
        | Assign (dst, BinaryOp ((Add OPanic as op), Copy (p, _), rhs))
          when through p -> (local pos dst, op, literal add.span rhs)
        | _ -> reject add.span "expected a checked guarded addition"
      in
      let unit, drop =
        match unit.kind with
        | Drop _ -> (drop, unit)
        | _ -> (unit, drop)
      in
      (match (store.kind, unit.kind, drop.kind, env.kind) with
      | ( Assign (dst, Use (Move t, _)),
          Assign (ret, Aggregate (_, [])),
          Drop (q, _, _, _),
          Drop (r, _, _, _) )
        when through dst
             && local pos t = tmp
             && local pos ret = LocalId.zero
             && local pos q = guard
             && local pos r = LocalId.of_int 1 -> ()
      | _ -> reject store.span "missing guard store, return or drop");
      ( add,
        BinaryOp
          (op, Move { kind = PlaceLocal (LocalId.of_int 1); ty = u64 }, rhs) )
  | _ -> reject pos "unsupported closure effects or control flow"

type provenance =
  | Fresh
  | Shared
  | Clone
  | Closure of type_decl_id
  | Handle of int
  | Joined of int
  | UnitValue
  | MutexRef
  | Lock
  | Guard
  | View
  | Observed

let lower (c : crate) entry =
  let fs = Charon.GAstUtils.FunDecls.values c.fun_decls in
  let root =
    match
      List.filter
        (fun (f : fun_decl) ->
          f.src = NormalFun && f.item_meta.is_local
          && path f = c.name ^ "::" ^ entry)
        fs
    with
    | [ f ] -> f
    | _ -> raise (Unsupported "expected a unique top-level function")
  in
  let pos = root.item_meta.span in
  check pos
    (root.signature.inputs = [] && root.signature.output = u64)
    "expected fn() -> u64";
  let vars = Hashtbl.create 32 in
  let init = ref None and workers = ref [] and joins = ref [] in
  let guard = ref None and released = ref false in
  let visit (s : statement) =
    let loc = local s.span in
    let get id =
      match Hashtbl.find_opt vars id with
      | Some v -> v
      | None -> reject s.span "unknown or consumed local"
    in
    let take id =
      let v = get id in
      Hashtbl.remove vars id;
      v
    in
    let put dst v = Hashtbl.replace vars (loc dst) v in
    let ensure = check s.span in
    match s.kind with
    | Call
        ( {
            func = FnOpRegular { kind = Fun fid; _ };
            args = [ (Constant _ as v) ];
            safety = Inherit;
          },
          dst,
          _ ) ->
        ensure
          (!init = None && call_name c s.span fid = mutex ^ "new")
          "expected one allocation";
        init := Some (s, Use (literal s.span v, YesRetag));
        put dst Fresh
    | Call _ ->
        let name, src, dst, tys = ordinary c s in
        let value =
          match take src with
          | Fresh when name = arc ^ "new" -> Shared
          | Shared when name = arc ^ "clone" -> Clone
          | Shared when name = arc ^ "deref" -> MutexRef
          | Closure key when name = "std::thread::functions::spawn" ->
              ensure
                (!joins = [] && !guard = None
                &&
                match tys with
                | TAdt t :: _ -> t.id = key
                | _ -> false)
                "unexpected spawn";
              let right = List.length !workers in
              workers := worker c key :: !workers;
              Handle right
          | Handle i when name = "std::thread::join_handle::join" -> Joined i
          | Joined i when name = unwrap ->
              joins := i :: !joins;
              UnitValue
          | MutexRef when name = mutex ^ "lock" ->
              ensure
                (!guard = None && !workers <> []
                && List.sort Int.compare !joins
                   = List.mapi (fun i _ -> i) !workers)
                "expected all joins before read";
              Lock
          | Lock when name = unwrap ->
              guard := Some dst;
              Guard
          | Guard when name = mutex ^ "deref" -> View
          | _ -> reject s.span ("unsupported call or provenance: " ^ name)
        in
        Hashtbl.replace vars dst value
    | Assign (dst, RvRef (p, _, _)) ->
        let src =
          match p.kind with
          | PlaceProjection (q, Deref) -> q
          | _ -> p
        in
        put dst (get (loc src))
    | Assign (dst, Aggregate (AggregatedAdt (t, None, None), [ Move p ])) ->
        ensure (take (loc p) = Clone) "expected cloned Arc";
        put dst (Closure t.id)
    | Assign (dst, Use (Move p, _)) -> put dst (take (loc p))
    | Assign (dst, Use (Copy (p, _), _)) -> (
        match p.kind with
        | PlaceProjection (q, Deref) when get (loc q) = View && not !released ->
            put dst Observed
        | PlaceLocal l when get l = Observed -> put dst Observed
        | _ -> reject s.span "unexpected read")
    | Drop (p, _, _, _) ->
        let id = loc p in
        if Some id = !guard then (
          ensure (take id = Guard) "invalid guard drop";
          released := true)
        else
          ensure
            (match Hashtbl.find_opt vars id with
            | None | Some Shared -> true
            | _ -> false)
            "unexpected drop"
    | _ -> reject s.span "unsupported effect or control flow"
  in
  List.iter visit (statements root);
  check pos
    (!released && Hashtbl.find_opt vars LocalId.zero = Some Observed)
    "expected final protected result";
  match !init with
  | Some initial -> (root, initial, List.rev !workers, List.rev !joins)
  | None -> reject pos "missing initialization"

let worker_name n =
  match n with
  | 0 -> "left"
  | 1 -> "right"
  | _ -> Printf.sprintf "worker%d" n

let project c entry =
  let root, init, workers, joins = lower c entry in
  let number = function
    | Constant { kind = CInteger (UnsignedInteger (U64, n)); _ } ->
        Z.to_string n
    | _ -> reject root.item_meta.span "expected literal certificate"
  in
  let literals =
    match (snd init, workers) with
    | Use (v, _), [ (_, BinaryOp (_, _, l)); (_, BinaryOp (_, _, r)) ] ->
        Some (number v, number l, number r)
    | _ -> None
  in
  let b = body root in
  let emit n (name, ((s : statement), rv)) =
    let span = s.span in
    let out = { (List.hd b.locals.locals) with span } in
    let args =
      if n = 0 then []
      else [ { out with index = LocalId.of_int 1; name = Some "snapshot" } ]
    in
    let locals = { arg_count = List.length args; locals = out :: args } in
    let dst : place = { kind = PlaceLocal LocalId.zero; ty = u64 } in
    let statements =
      List.mapi
        (fun i kind ->
          {
            s with
            kind;
            statement_id = StatementId.of_int i;
            comments_before = [];
          })
        [ StorageLive LocalId.zero; Assign (dst, rv); Return ]
    in
    let structured =
      {
        span;
        bound_body_regions = 0;
        locals;
        body = { b.body with span; statements };
      }
    in
    let ident n = PeIdent (n, Disambiguator.zero) in
    let item_meta =
      {
        root.item_meta with
        span;
        name = [ ident "sections"; ident name ];
        source_text = None;
      }
    in
    let signature =
      { root.signature with inputs = List.map (fun _ -> u64) args }
    in
    let id = FunDeclId.of_int n in
    ( id,
      {
        root with
        def_id = id;
        signature;
        item_meta;
        body = StructuredBody structured;
      } )
  in
  let decls =
    List.mapi emit
      (("initial", init)
      :: List.mapi (fun n sec -> (worker_name n, sec)) workers)
  in
  let fun_decls =
    FunDeclId.Map.of_list (List.map (fun (k, v) -> (k, Ok v)) decls)
  in
  let declarations =
    Some (List.map (fun (k, _) -> FunGroup (NonRecGroup k)) decls)
  in
  ( {
      c with
      name = "sections";
      declarations;
      fun_decls;
      entry_point = None;
      assoc_item_names = TraitDeclId.Map.of_list [];
      type_decls = TypeDeclId.Map.of_list [];
      global_decls = GlobalDeclId.Map.of_list [];
      trait_impls = TraitImplId.Map.of_list [];
      trait_decls = TraitDeclId.Map.of_list [];
    },
    (joins, literals) )

let write_model dest entry (joins, literals) =
  (match (joins, literals) with
  | [ i; _ ], Some (x, l, r) ->
      let cert = open_out (Filename.concat dest "Witness.lean") in
      Fun.protect
        ~finally:(fun () -> close_out cert)
        (fun () ->
          Printf.fprintf cert
            {|-- Generated by Aeneas -concurrent
module
public import Aeneas.Concurrent.Certificate
public import Aeneas.Concurrent.Direct
@[expose] public section
open Aeneas.Std Aeneas.Concurrent.Validation
namespace direct
def witness : Certificate := ⟨%s#u64, %s#u64, %s#u64, %b⟩
theorem linked : project witness = %s := by rfl
end direct
|}
            x l r (i = 1) entry)
  | _ -> ());

  let ch = open_out (Filename.concat dest "Direct.lean") in
  Fun.protect
    ~finally:(fun () -> close_out ch)
    (fun () ->
      match joins with
      | [ i; _ ] ->
          Printf.fprintf ch
            {|-- Generated by Aeneas -concurrent
module
public import Aeneas.Concurrent.Sections
public import Aeneas.Concurrent.Joined
@[expose] public section

namespace direct

def %s : Aeneas.Concurrent.Joined where
  initial := sections.initial
  left := sections.left
  right := sections.right
  joinRightFirst := %b

end direct
|}
            entry (i = 1)
      | _ ->
          let names =
            List.mapi (fun i _ -> "sections." ^ worker_name i) joins
          in
          Printf.fprintf ch
            {|-- Generated by Aeneas -concurrent
module
public import Aeneas.Concurrent.Sections
public import Aeneas.Concurrent.Many
@[expose] public section
namespace direct
def %s : Aeneas.Concurrent.Many where
  initial := sections.initial
  workers := [%s]
  joins := [%s]
end direct
|}
            entry (String.concat ", " names)
            (String.concat ", " (List.map string_of_int joins)))
