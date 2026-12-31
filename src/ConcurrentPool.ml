(** Normal-path extraction of the bounded pool. The register grammar below
    checks all executable statements in the launcher, closure adapters and queue
    wrappers. Resolve type IDs from the input crate. Numeric locals in the
    grammar describe the supported Charon layout, not runtime values. *)
open Types

open Values
open Expressions
open LlbcAst
open Concurrent

let fmt = Printf.sprintf
let fail msg = raise (Unsupported ("pool LLBC: " ^ msg))

let rec place (p : place) =
  match p.kind with
  | PlaceLocal i -> string_of_int (LocalId.to_int i)
  | PlaceProjection (b, Deref) -> "*" ^ place b
  | PlaceProjection (b, Field (None, i)) ->
      fmt "%s.%d" (place b) (FieldId.to_int i)
  | _ -> fail "unsupported projection"

let arg = function
  | Move p -> "m" ^ place p
  | Copy (p, _) -> "c" ^ place p
  | Constant { kind = CInteger (UnsignedInteger (U32, n)); _ } ->
      "job:" ^ Z.to_string n
  | Constant { kind = CInteger (UnsignedInteger (Usize, n)); _ } ->
      "size:" ^ Z.to_string n
  | Constant { kind = CInteger (SignedInteger (I32, n)); _ } ->
      "int:" ^ Z.to_string n
  | Constant { kind = CBool b; _ } -> string_of_bool b
  | _ -> fail "unsupported operand"

let args l = String.concat "," (List.map arg l)
let ty_id t = string_of_int (TypeDeclId.to_int t)

let value = function
  | Use (v, _) -> arg v
  | RvRef (p, k, _) ->
      (match k with
      | BShared -> "&"
      | BMut -> "&mut"
      | BTwoPhaseMut -> "&two"
      | _ -> fail "borrow")
      ^ place p
  | Aggregate (AggregatedAdt (t, v, None), l) ->
      fmt "T%s%s(%s)" (ty_id t.id)
        (match v with
        | None -> ""
        | Some i -> "." ^ string_of_int (VariantId.to_int i))
        (args l)
  | Aggregate (AggregatedArray _, l) -> "array(" ^ args l ^ ")"
  | BinaryOp (Eq, a, b) -> arg a ^ "==" ^ arg b
  | _ -> fail "unexpected expression"

let rec block c (b : block) = List.concat_map (statement c) b.statements

and statement (c : crate) (s : statement) =
  match s.kind with
  | StorageLive _ | StorageDead _ | Borrowck _ -> []
  | Assign (p, v) -> [ place p ^ "=" ^ value v ]
  | Drop (p, _, Conditional, _) -> [ "drop " ^ place p ]
  | Call
      ( {
          func = FnOpRegular { kind = Fun id; generics };
          args = l;
          safety = Inherit;
        },
        p,
        _ ) ->
      let f =
        match FunDeclId.Map.find_opt id c.fun_decls with
        | Some (Ok f) -> f
        | _ -> fail "unknown call"
      in
      let name = path f in
      let key =
        if name = "std::thread::functions::spawn" then
          match generics.types with
          | TAdt t :: _ -> "<" ^ ty_id t.id ^ ">"
          | _ -> fail "indirect spawn"
        else ""
      in
      [
        fmt "%s=%s%s%s(%s)" (place p)
          (if f.item_meta.is_local then "local:" else "")
          name key (args l);
      ]
  | Loop body -> [ "loop" ] @ block c body @ [ "end" ]
  | Switch ({ scrutinee = SwitchDiscriminant p; branches; fallback = None }, bs)
    ->
      let branch (v : constant_expr) =
        match v.kind with
        | CDiscriminant (_, i) -> string_of_int (VariantId.to_int i)
        | _ -> fail "switch"
      in
      [
        "match " ^ place p ^ " "
        ^ String.concat ","
            (List.map
               (fun (v, i) ->
                 branch v ^ ":" ^ string_of_int (BranchId.to_int i))
               branches);
      ]
      @ List.concat_map (fun b -> "arm" :: block c b) bs
      @ [ "end" ]
  | Break 0 -> [ "break" ]
  | Continue 0 -> [ "continue" ]
  | Return -> [ "return" ]
  | _ -> reject s.span "unsupported pool control flow"

(* Reuse the sequential translator on the actual Queue definition and functions
   from the same Charon crate. Only the outer module name changes. *)
let core (c : crate) fs option_id queue_id =
  let functions =
    List.map
      (fun name ->
        match
          List.filter
            (fun (f : fun_decl) ->
              path f = "pool::core_queue::" ^ name
              && f.src = NormalFun && f.item_meta.is_local)
            fs
        with
        | [ f ] ->
            ( f.def_id,
              Ok
                {
                  f with
                  item_meta =
                    { f.item_meta with name = List.tl f.item_meta.name };
                } )
        | _ -> fail ("missing queue operation " ^ name))
      [ "send"; "take"; "finish"; "disconnect"; "deliver" ]
  in
  let td id =
    match TypeDeclId.Map.find_opt (TypeDeclId.of_int id) c.type_decls with
    | Some (Ok t) -> t
    | _ -> fail "missing type"
  in
  let queue = td queue_id in
  let queue =
    {
      queue with
      item_meta = { queue.item_meta with name = List.tl queue.item_meta.name };
    }
  in
  let keep = [ td 0; td option_id; queue ] in
  {
    c with
    name = "core_queue";
    entry_point = None;
    fun_decls = FunDeclId.Map.of_list functions;
    type_decls =
      TypeDeclId.Map.of_list
        (List.map (fun (d : type_decl) -> (d.def_id, Ok d)) keep);
    declarations =
      Some
        (List.map (fun (d : type_decl) -> TypeGroup (NonRecGroup d.def_id)) keep
        @ List.map (fun (id, _) -> FunGroup (NonRecGroup id)) functions);
    assoc_item_names = TraitDeclId.Map.of_list [];
    global_decls = GlobalDeclId.Map.of_list [];
    trait_impls = TraitImplId.Map.of_list [];
    trait_decls = TraitDeclId.Map.of_list [];
  }

let project (c : crate) =
  let fs = Charon.GAstUtils.FunDecls.values c.fun_decls in
  let type_id name =
    let matches (t : type_decl) =
      let ids =
        List.filter_map
          (function
            | PeIdent (s, _) -> Some s
            | _ -> None)
          t.item_meta.name
      in
      String.concat "::" ids = name
    in
    match
      List.filter matches (Charon.GAstUtils.TypeDecls.values c.type_decls)
    with
    | [ t ] -> TypeDeclId.to_int t.def_id
    | _ -> fail ("unresolved type " ^ name)
  in
  let get name pred =
    match
      List.filter
        (fun (f : fun_decl) ->
          f.item_meta.is_local && path f = "pool::" ^ name && pred f)
        fs
    with
    | [ f ] -> block c (body f).body
    | _ -> fail ("missing or ambiguous " ^ name)
  in
  let closure key (f : fun_decl) =
    match f.signature.inputs with
    | TAdt t :: _ | TRef (_, TAdt t, _) :: _ -> TypeDeclId.to_int t.id = key
    | _ -> false
  in
  let named key (f : fun_decl) =
    match f.src with
    | InherentImplFun _ -> closure key f
    | _ -> false
  in
  let parent =
    get "run_pool" (fun f -> f.src = NormalFun && f.signature.inputs = [])
  in
  let vars = Hashtbl.create 12 in
  let bind key v =
    match Hashtbl.find_opt vars key with
    | Some old when old <> v -> fail ("inconsistent " ^ key)
    | _ -> Hashtbl.replace vars key v
  in
  let register key name = bind key (string_of_int (type_id name)) in
  register "pool" "pool::Pool";
  register "job" "pool::Job";
  register "report" "pool::Report";
  register "queue" "pool::core_queue::Queue";
  register "range" "core::ops::range::Range";
  register "option" "core::option::Option";
  let param = Hashtbl.find vars in
  let number key = int_of_string (param key) in
  let parse name code spec =
    let spec =
      List.fold_left
        (fun text key ->
          Str.global_replace
            (Str.regexp_string ("@" ^ key ^ "@"))
            (param key) text)
        spec
        [ "pool"; "job"; "report"; "queue"; "range"; "option" ]
    in
    let expected = String.split_on_char '\n' (String.trim spec) in
    if List.length expected <> List.length code then
      fail (name ^ ": changed control flow or effect count");
    List.iter2
      (fun pattern actual ->
        match String.split_on_char '$' pattern with
        | [ before; var; after ]
          when String.starts_with ~prefix:before actual
               && String.ends_with ~suffix:after actual ->
            let len =
              String.length actual - String.length before - String.length after
            in
            if len <= 0 then fail name;
            let n = String.sub actual (String.length before) len in
            if
              not
                (String.for_all
                   (function
                     | '0' .. '9' -> true
                     | _ -> false)
                   n
                || n = "true" || n = "false")
            then fail name;
            bind var n
        | _ ->
            if actual <> pattern then
              fail (fmt "%s: expected %s, got %s" name pattern actual))
      expected code
  in
  parse "parent" parent
    {|
2=T@queue@.0()
1=T@pool@(m2,false)
4=&two1
5=T@job@(job:$a$)
3=local:pool::send(m4,m5)
7=&two1
8=T@job@(job:$b$)
6=local:pool::send(m7,m8)
10=&two1
11=T@job@(job:$full$)
9=local:pool::send(m10,m11)
1.1=true
13=&two1
14=T@job@(job:$closed$)
12=local:pool::send(m13,m14)
17=m1
16=std::sync::poison::mutex::new(m17)
15=alloc::rcs::arc::new(m16)
19=std::sync::barrier::new(size:$barrier$)
18=alloc::rcs::arc::new(m19)
20=alloc::vec::new()
22=T@range@(int:0,int:$workers$)
21=core::iter::traits::collect::into_iter(m22)
23=m21
loop
26=&mut23
25=&two*26
24=core::iter::range::next(m25)
match 24 0:0,1:1
arm
break
arm
end
28=&15
27=alloc::rcs::arc::clone(m28)
30=&18
29=alloc::rcs::arc::clone(m30)
32=&two20
34=T$child$(m27,m29)
33=std::thread::functions::spawn<$child$>(m34)
31=alloc::vec::push(m32,m33)
drop 29
drop 27
continue
end
38=m20
37=alloc::vec::into_iter(m38)
39=T$mapper$()
36=core::iter::traits::iterator::Iterator::map(m37,m39)
35=core::iter::traits::iterator::Iterator::collect(m36)
48=&15
47=alloc::rcs::arc::deref(m48)
46=&*47
45=std::sync::poison::mutex::lock(m46)
44=core::result::unwrap(m45)
43=&mut44
42=std::sync::poison::mutex::deref_mut(m43)
41=&two*42
40=local:pool::take(m41)
drop 44
50=T@queue@.0()
49=T@pool@(m50,false)
52=&two49
53=T@job@(job:$orphan$)
51=local:pool::send(m52,m53)
57=T$shutdown$(m49)
56=std::thread::functions::spawn<$shutdown$>(m57)
55=std::thread::join_handle::join(m56)
54=core::result::unwrap(m55)
62=T@job@(job:$lost$)
61=T@option@.1(m62)
60=local:pool::core_queue::finish(m61,false)
58=m60.0
59=m60.1
64=m3
65=m6
66=m9
67=m12
63=array(m64,m65,m66,m67)
68=m35
69=m40
70=m51
71=m54
74=m58
73=local:pool::core_queue::deliver(m74,$dropLast$)
75=m59
72=T0(m73,m75)
0=T@report@(m63,m68,m69,m70,m71,m72)
drop 68
drop 35
drop 20
drop 18
drop 15
return
|};
  let worker = get "run_pool::call_once" (closure (number "child")) in
  let join = get "run_pool::call_mut" (closure (number "mapper")) in
  let cleanup = get "run_pool::call_once" (closure (number "shutdown")) in
  let adapter name = get name (named (number "pool")) in
  let send = adapter "send"
  and take = adapter "take"
  and disconnect = adapter "disconnect" in
  parse "send" send
    {|
8=&mut*1.0
7=&two*8
9=T@queue@.0()
6=core::mem::replace(m7,m9)
10=c*1.1
11=m2
5=local:pool::core_queue::send(m6,m10,m11)
3=m5.0
4=m5.1
12=m3
*1.0=m12
0=m4
return
|};
  parse "take" take
    {|
7=&mut*1.0
6=&two*7
8=T@queue@.0()
5=core::mem::replace(m6,m8)
9=T@option@.0()
4=local:pool::core_queue::take(m5,m9)
2=m4.0
3=m4.1
10=m2
*1.0=m10
0=m3
return
|};
  parse "disconnect" disconnect
    {|
*1.1=true
7=&mut*1.0
6=&two*7
8=T@queue@.0()
5=core::mem::replace(m6,m8)
4=local:pool::core_queue::disconnect(m5)
2=m4.0
3=m4.1
9=m2
*1.0=m9
0=m3
return
|};
  parse "worker" worker
    {|
12=&1.0
11=alloc::rcs::arc::deref(m12)
10=&*11
9=std::sync::poison::mutex::lock(m10)
8=core::result::unwrap(m9)
7=&mut8
6=std::sync::poison::mutex::deref_mut(m7)
5=&two*6
4=local:pool::take(m5)
3=core::option::unwrap(m4)
drop 8
16=&1.1
15=alloc::rcs::arc::deref(m16)
14=&*15
13=std::sync::barrier::wait(m14)
18=c3.0
17=m18==job:$cancel$
23=m3
22=T@option@.1(m23)
24=c17
21=local:pool::core_queue::finish(m22,m24)
19=m21.0
20=m21.1
26=m19
25=local:pool::core_queue::deliver(m26,$dropReply$)
27=m20
0=T0(m25,m27)
drop 1
return
|};
  parse "join" join
    {|
3=m2.0
5=m3
4=std::thread::join_handle::join(m5)
0=core::result::unwrap(m4)
drop 3
return
|};
  parse "cleanup" cleanup {|
3=&two1.0
0=local:pool::disconnect(m3)
return
|};

  if param "workers" <> "2" || param "barrier" <> "2" then
    fail "expected two workers and a two-party barrier";
  let emit dest =
    let out = open_out (Filename.concat dest "PoolProgram.lean") in
    Fun.protect
      ~finally:(fun () -> close_out out)
      (fun () ->
        Printf.fprintf out
          {|-- Generated by Aeneas -concurrent-pool from run_pool
module
public import Aeneas.Concurrent.Orchestration
@[expose] public section
open Aeneas.Concurrent.Orchestration
namespace extracted_pool
def program : Program where
  producer := [.send %s, .send %s, .send %s, .close, .send %s]
  workers := %s
  parties := %s
  launch := [.shareMutex, .shareBarrier, .spawn 0, .spawn 1]
  receiver := [.lock, .take, .unlock, .wait, .finish %s, .deliver %s]
  collect := [.join 0, .join 1, .lock, .probe, .unlock]
  cleanup := [.spawn 2, .disconnect, .join 2]
  disconnectJob := %s
  finalJob := %s
  dropLast := %s
end extracted_pool
|}
          (param "a") (param "b") (param "full") (param "closed")
          (param "workers") (param "barrier") (param "cancel")
          (param "dropReply") (param "orphan") (param "lost") (param "dropLast"))
  in
  (core c fs (number "option") (number "queue"), emit)
