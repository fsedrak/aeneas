(** Lower the blocking monitor fragment before sequential borrow simplification.
    Origins are semantic values, including the payload of each iterator. *)
open Types

open Values
open Expressions
open LlbcAst
open Concurrent
open BatchPool

type value =
  | N
  | K
  | Jobs
  | Zero
  | Positive of value
  | Bit of bool
  | Item
  | ResultItem
  | Product of value list
  | Capture of type_decl_id * value list
  | Queue
  | Vector
  | Lock
  | Cv
  | SharedArc
  | Clone
  | Guard
  | Protected
  | Wrapped of value
  | Range
  | Iterator of value
  | SomeOf of value
  | Handle
  | Length
  | Empty
  | Closed
  | Open
  | Full
  | Block
  | RawJobs
  | Seen
  | Key
  | Fresh
  | Budget
  | First
  | Inclusive
  | Attempt
  | Child
  | Joined
  | Allowed
  | Payload
  | Success
  | Exhausted
  | Dead

let state = Product [ Queue; Closed; Vector ]
let shared = Product [ Lock; Cv ]
let unit_value = Product []
let cv = "std::sync::poison::condvar::"

let has_entry c name =
  List.exists
    (fun (f : fun_decl) ->
      f.item_meta.is_local && path f = c.name ^ "::" ^ name)
    (functions c)

let applies c = has_entry c "run_stream" || has_entry c "run_recovery"

let project (c : crate) =
  let recovery = has_entry c "run_recovery" in
  if recovery && has_entry c "run_stream" then
    raise (Unsupported "concurrent LLBC: ambiguous pool entry");
  let root = find c (if recovery then "run_recovery" else "run_stream")
  and process = find c "process" in
  let usize = TScalar (TInteger (Unsigned Usize)) in
  (match root.signature.inputs with
  | [ a; b; TAdt t ]
    when a = usize && b = usize
         && type_path c t.id = "alloc::collections::vec_deque::VecDeque"
         &&
         match t.generics.types with
         | TScalar (TInteger (Unsigned U32)) :: _ -> not recovery
         | TAdt job :: _ when recovery && is_tuple c job.id ->
             job.generics.types
             = List.init 4 (fun _ -> TScalar (TInteger (Unsigned U32)))
         | _ -> false -> ()
  | _ -> reject root.item_meta.span "expected two sizes and a ticket deque");
  let rec lower (f : fun_decl) inputs expected =
    let env = Hashtbl.create 32 and effects = ref [] in
    let issue op = effects := op :: !effects in
    let bad msg = reject f.item_meta.span (path f ^ ": " ^ msg) in
    List.iteri (fun i x -> Hashtbl.add env (LocalId.of_int (i + 1)) x) inputs;
    let rec get (p : place) =
      match p.kind with
      | PlaceLocal id -> (
          match Hashtbl.find_opt env id with
          | Some x when x <> Dead -> x
          | _ -> bad "unbound or moved local")
      | PlaceProjection (p, Deref) -> get p
      | PlaceProjection (p, Field (variant, i)) -> (
          let index = FieldId.to_int i in
          match (get p, variant) with
          | Item, None when recovery && index = 0 -> Key
          | Item, None when recovery && index = 3 -> Budget
          | Joined, Some tag when index = 0 && VariantId.to_int tag = 0 ->
              Payload
          | Product xs, None -> (
              match List.nth_opt xs index with
              | Some x -> x
              | _ -> bad "product field")
          | Protected, None -> (
              match index with
              | 0 -> Queue
              | 1 -> Closed
              | 2 -> Vector
              | _ -> bad "state field")
          | SomeOf x, Some tag when index = 0 && VariantId.to_int tag = 1 -> x
          | _ -> bad "field origin")
      | PlaceGlobal _ -> Dead
      | _ -> bad "projection"
    in
    let arg = function
      | Copy (p, _) -> get p
      | Move p ->
          let v = get p in
          (match p.kind with
          | PlaceLocal id -> Hashtbl.replace env id Dead
          | _ -> ());
          v
      | Constant { kind = CBool b; _ } -> Bit b
      | Constant { kind = CInteger (UnsignedInteger (Usize, x)); _ }
        when Z.equal x Z.zero -> Zero
      | Constant { kind = CInteger (UnsignedInteger (U32, x)); _ }
        when recovery && Z.equal x Z.zero -> First
      | _ -> bad "operand"
    in
    let rec visit loop (s : statement) =
      let put p x = Hashtbl.replace env (local s.span p) x in
      let invalid why = reject s.span (path f ^ ": " ^ why) in
      match s.kind with
      | StorageLive _ | StorageDead _ | Borrowck _ -> ()
      | Assign
          ( ({ kind = PlaceProjection (base, Field (None, i)); _ } : place),
            Use (x, _) )
        when get base = Protected && FieldId.to_int i = 1 && arg x = Bit true ->
          issue "seal"
      | Assign (p, Use (x, _)) -> put p (arg x)
      | Assign (p, RvRef (q, _, _)) -> put p (get q)
      | Assign (p, Aggregate (AggregatedAdt (t, Some tag, None), xs))
        when recovery && type_path c t.id = "core::option::Option" ->
          put p
            (match (VariantId.to_int tag, List.map arg xs) with
            | 1, [ Payload ] -> Success
            | 0, [] -> Exhausted
            | _ -> invalid "report payload")
      | Assign (p, Aggregate (AggregatedAdt (t, None, None), xs)) ->
          let vs = List.map arg xs in
          put p
            (if is_tuple c t.id then Product vs
             else if
               type_path c t.id = "core::ops::range::Range" && vs = [ Zero; N ]
             then Range
             else Capture (t.id, vs))
      | Assign (p, BinaryOp (op, x, y)) ->
          put p
            (match (op, arg x, arg y) with
            | Gt, ((N | K) as a), Zero -> Positive a
            | Eq, Length, K | Eq, K, Length -> Full
            | BitAnd, Empty, Open | BitAnd, Open, Empty -> Block
            | _ -> invalid "predicate")
      | Assign (p, UnaryOp (Not, x)) when arg x = Closed -> put p Open
      | Assert ({ cond; expected = true; _ }, _, _) ->
          issue
            (match arg cond with
            | Allowed -> "panicUnless"
            | Positive N -> "positiveWorkers"
            | Positive K -> "positiveCapacity"
            | _ -> invalid "assert")
      | Call
          ( { func = FnOpRegular { kind = Fun id; _ }; args; safety = Inherit },
            p,
            _ ) ->
          let callee =
            match FunDeclId.Map.find_opt id c.fun_decls with
            | Some (Ok g) -> g
            | _ -> invalid "callee"
          in
          let name = path callee in
          let ext n = (not callee.item_meta.is_local) && n = name in
          let own n = callee.item_meta.is_local && name = c.name ^ "::" ^ n in
          let event label x =
            issue label;
            x
          in
          let sub key method_name args output =
            let ops = lower (closure c method_name key) args output in
            if ops <> if method_name = "call_once" then [ "worker" ] else []
            then invalid "effectful predicate or trampoline"
          in
          let v =
            match List.map arg args with
            | [ RawJobs ] when recovery && own "distinct" ->
                event "distinct" Jobs
            | [] when recovery && ext "std::collections::hash::set::new" ->
                event "seen" Seen
            | [ Seen; Key ]
              when recovery && ext "std::collections::hash::set::insert" ->
                event "insertId" Fresh
            | [ Item ] when recovery && own "recover" ->
                event "recover" ResultItem
            | [ First; Budget ] when recovery && ext "core::ops::range::new" ->
                event "inclusive" Inclusive
            | [ Inclusive ] when ext "core::iter::traits::collect::into_iter" ->
                Iterator Attempt
            | [ Iterator Attempt ] when ext "core::iter::range::next" ->
                event "attempt" (SomeOf Attempt)
            | [
             Capture (key, (([ Item; Attempt ] | [ Attempt; Item ]) as captures));
            ]
              when recovery && ext "std::thread::functions::spawn" ->
                let ops =
                  lower
                    (closure c "call_once" key)
                    [ Product captures; unit_value ]
                    Payload
                in
                if ops <> [ "process"; "panicUnless" ] then
                  invalid "attempt closure";
                issue "spawn";
                List.iter issue ops;
                Child
            | [ Item; Attempt ] when recovery && id = process.def_id ->
                event "process" (Product [ Allowed; Payload ])
            | [ Child ] when ext "std::thread::join_handle::join" ->
                event "join" Joined
            | [] when ext (deque ^ "new") -> event "queue" Queue
            | [] when ext (vec ^ "new") -> event "vector" Vector
            | [ Product [ Queue; Bit false; Vector ] ] when ext (mutex ^ "new")
              -> event "mutex" Lock
            | [] when ext (cv ^ "new") -> event "condvar" Cv
            | [ x ] when ext (arc ^ "new") && x = shared ->
                event "share" SharedArc
            | [ Range ]
              when (not loop) && ext "core::iter::traits::collect::into_iter" ->
                Iterator N
            | [ Jobs ] when ext (deque ^ "into_iter") -> Iterator Item
            | [ Vector ] when ext (vec ^ "into_iter") -> Iterator Handle
            | [ Iterator N ] when ext "core::iter::range::next" ->
                event "workers" (SomeOf N)
            | [ Iterator Item ] when ext (deque ^ "into_iter::next") ->
                event "jobs" (SomeOf Item)
            | [ Iterator Handle ] when ext (vec ^ "into_iter::next") ->
                event "handles" (SomeOf Handle)
            | [ SharedArc ] when ext (arc ^ "clone") -> event "clone" Clone
            | [ SharedArc ] when ext (arc ^ "deref") -> shared
            | [ Capture (key, [ Clone ]) ]
              when ext "std::thread::functions::spawn" ->
                sub key "call_once" [ Product [ Clone ]; unit_value ] unit_value;
                event "spawn" Handle
            | [ Clone ] when own "worker" -> event "worker" unit_value
            | [ Vector; Handle ] when ext (vec ^ "push") ->
                event "save" unit_value
            | [ x; K; Item ] when own "send" && x = shared ->
                event "send" unit_value
            | [ x ] when own "receive" && x = shared ->
                event "receive" (SomeOf Item)
            | [ x ] when own "close" && x = shared -> event "close" unit_value
            | [ Handle ] when ext "std::thread::join_handle::join" ->
                event "join" (Wrapped unit_value)
            | [ SharedArc ] when ext (arc ^ "try_unwrap") ->
                event "unique" (Wrapped shared)
            | [ Lock ] when ext (mutex ^ "into_inner") ->
                event "report" (Wrapped state)
            | [ Wrapped x ] when ext unwrap -> event "unwrap" x
            | [ Lock ] when ext (mutex ^ "lock") -> event "lock" (Wrapped Guard)
            | [ Guard ] when ext (mutex ^ "deref_mut") -> Protected
            | [ Cv; Guard; Capture (key, vs) ] when ext (cv ^ "wait_while") ->
                let predicate, op =
                  match vs with
                  | [ K ] -> (Full, "waitFull")
                  | [] -> (Block, "waitEmptyOpen")
                  | _ -> invalid "wait captures"
                in
                sub key "call_mut" [ Product vs; Product [ state ] ] predicate;
                event op (Wrapped Guard)
            | [ Queue ] when ext (deque ^ "len") -> Length
            | [ Queue ] when ext (deque ^ "is_empty") -> Empty
            | [ Queue; Item ] when ext (deque ^ "push_back") ->
                event "enqueue" unit_value
            | [ Queue ] when ext (deque ^ "pop_front") ->
                event "dequeue" (SomeOf Item)
            | [ Cv ] when ext (cv ^ "notify_all") ->
                event "broadcast" unit_value
            | [ Item ] when (not recovery) && id = process.def_id ->
                event "process" ResultItem
            | [ Vector; ResultItem ] when ext (vec ^ "push") ->
                event "complete" unit_value
            | _ -> invalid ("unexpected call or arguments: " ^ name)
          in
          put p v
      | Loop b when not loop ->
          let before = Hashtbl.copy env in
          issue "loopStart";
          List.iter (visit true) b.statements;
          Hashtbl.iter
            (fun k v ->
              if Hashtbl.find_opt env k <> Some v then
                invalid "changed loop input")
            before;
          Hashtbl.clear env;
          Hashtbl.iter (Hashtbl.replace env) before;
          issue "loopEnd"
      | Switch
          ( {
              scrutinee = SwitchDiscriminant p;
              branches = [ ({ kind = CDiscriminant (_, tag); _ }, ok) ];
              fallback = Some err;
            },
            bs )
        when recovery && loop && get p = Joined -> (
          if VariantId.to_int tag <> 0 || List.length bs <> 2 then
            invalid "join result";
          let arm id =
            (List.nth bs (BranchId.to_int id)).statements
            |> List.filter (fun (s : statement) ->
                   match s.kind with
                   | StorageLive _ | StorageDead _ | Borrowck _ -> false
                   | _ -> true)
          in
          match (List.rev (arm ok), arm err) with
          | { kind = Return; _ } :: rev, [] ->
              let saved = Hashtbl.copy env in
              List.iter (visit true) (List.rev rev);
              if
                Hashtbl.find_opt env LocalId.zero
                <> Some (Product [ Item; Success; Attempt ])
              then invalid "expected original job, joined value, attempt";
              Hashtbl.clear env;
              Hashtbl.iter (Hashtbl.replace env) saved;
              issue "commitOnOk"
          | _ -> invalid "join must return on success and retry on panic")
      | Switch
          ( {
              scrutinee = SwitchValue x;
              branches = [ ({ kind = CBool false; _ }, no) ];
              fallback = Some yes;
            },
            bs )
        when List.length bs = 2 -> (
          (* Short-circuit AND: on nonempty queue return false immediately.
             The fall-through expression must be the open flag. *)
          let arm id =
            (List.nth bs (BranchId.to_int id)).statements
            |> List.filter_map (fun (s : statement) ->
                   match s.kind with
                   | StorageLive _ | StorageDead _ | Borrowck _ -> None
                   | k -> Some k)
          in
          match (arg x, arm no, arm yes) with
          | Fresh, [], _ when recovery && loop ->
              issue "ifFresh";
              List.iter (visit true)
                (List.nth bs (BranchId.to_int yes)).statements;
              issue "endIf"
          | ( Empty,
              [
                Assign (p, Use (Constant { kind = CBool false; _ }, _)); Return;
              ],
              [] )
            when local s.span p = LocalId.zero -> issue "whenEmpty"
          | _ -> invalid "short circuit")
      | Switch ({ scrutinee = SwitchDiscriminant p; branches; fallback }, bs)
        when loop -> (
          let arm n =
            let target =
              List.find_map
                (function
                  | ({ kind = CDiscriminant (_, k); _ } : constant_expr), j
                    when VariantId.to_int k = n -> Some j
                  | _ -> None)
                branches
            in
            let j =
              match (target, fallback) with
              | Some j, _ | None, Some j -> j
              | _ -> invalid "missing arm"
            in
            (List.nth bs (BranchId.to_int j)).statements
            |> List.filter_map (fun (s : statement) ->
                   match s.kind with
                   | StorageLive _ | StorageDead _ | Borrowck _ -> None
                   | k -> Some k)
          in
          if List.length bs <> 2 || arm 0 <> [ Break 0 ] || arm 1 <> [] then
            invalid "loop exits";
          match get p with
          | SomeOf _ -> issue "someOrBreak"
          | _ -> invalid "loop source")
      | Continue 0 when loop -> issue "again"
      | Drop (p, _, Conditional, _) ->
          let k = local s.span p in
          (match Hashtbl.find_opt env k with
          | Some Guard -> issue "unlock"
          | Some
              ( Dead | Seen | Joined | Iterator _
              | SomeOf Handle
              | Product _ | SharedArc )
          | None -> ()
          | _ -> invalid "unexpected drop");
          Hashtbl.replace env k Dead
      | _ -> invalid "control flow"
    in
    List.iter (visit false) (statements f);
    if
      !effects = [ "whenEmpty" ] && expected = Block
      && Hashtbl.find_opt env LocalId.zero = Some Open
    then (
      Hashtbl.replace env LocalId.zero Block;
      effects := []);
    if Hashtbl.find_opt env LocalId.zero <> Some expected then
      bad "incorrect return";
    List.rev !effects
  in
  let routines =
    [
      ( "parent",
        lower root [ N; K; (if recovery then RawJobs else Jobs) ] Vector,
        "positiveWorkers positiveCapacity "
        ^ (if recovery then "distinct " else "")
        ^ "queue vector mutex condvar share vector loopStart workers \
           someOrBreak clone spawn save again loopEnd loopStart jobs \
           someOrBreak send again loopEnd close loopStart handles someOrBreak \
           join unwrap again loopEnd unique unwrap report unwrap" );
      ( "sender",
        lower (find c "send") [ shared; K; Item ] unit_value,
        "lock unwrap waitFull unwrap enqueue broadcast unlock" );
      ( "receiver",
        lower (find c "receive") [ shared ] (SomeOf Item),
        "lock unwrap waitEmptyOpen unwrap dequeue broadcast unlock" );
      ( "shutdown",
        lower (find c "close") [ shared ] unit_value,
        "lock unwrap seal broadcast unlock" );
      ( "consumer",
        lower (find c "worker") [ SharedArc ] unit_value,
        "loopStart receive someOrBreak "
        ^ (if recovery then "recover" else "process")
        ^ " lock unwrap complete unlock again loopEnd" );
    ]
  in
  let extension =
    if recovery then
      [
        ( "admission",
          lower (find c "distinct") [ Jobs ] Queue,
          "seen queue loopStart jobs someOrBreak insertId ifFresh enqueue \
           endIf again loopEnd" );
        ( "attempts",
          lower (find c "recover") [ Item ]
            (Product [ Item; Exhausted; Budget ]),
          "inclusive loopStart attempt someOrBreak spawn process panicUnless \
           join commitOnOk again loopEnd" );
      ]
    else []
  in
  List.iter
    (fun (role, ops, expected) ->
      let flow = String.concat " " ops in
      if flow <> expected then
        reject root.item_meta.span (role ^ " protocol: " ^ flow))
    (routines @ extension);
  let emit dir =
    let ch =
      open_out
        (Filename.concat dir
           (if recovery then "RecoveryProgram.lean" else "StreamProgram.lean"))
    in
    Fun.protect
      ~finally:(fun () -> close_out ch)
      (fun () ->
        let namespace =
          if recovery then "extracted_recovery" else "extracted_stream"
        in
        let imports = if recovery then "RecoveryIR" else "Monitor" in
        Printf.fprintf ch
          "-- Generated by Aeneas -concurrent-pool\n\
           module\n\
           public import Aeneas.Concurrent.%s\n\
           @[expose] public section\n\
           open Aeneas.Concurrent.Monitor\n\
           namespace %s\n\
           def %s : Program where\n"
          imports namespace
          (if recovery then "monitor" else "program");
        let fields =
          List.iter (fun (role, ops, _) ->
              Printf.fprintf ch "  %s := [.%s]\n" role (String.concat ", ." ops))
        in
        fields routines;
        if recovery then (
          output_string ch
            "def program : Aeneas.Concurrent.Recovery.Program where\n\
            \  monitor := monitor\n";
          fields extension);
        Printf.fprintf ch "end %s\n" namespace)
  in
  ( core
      ~name:(if recovery then "recovery_process" else "stream_process")
      ~fn:"process" c process,
    emit )
