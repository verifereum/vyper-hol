(* Shared pure value, place, statement and memory posts.
   These definitions precede gas certificates and simulation judgments. *)
Theory loweringPosts
Ancestors
  list rich_list finite_map pred_set pair words
  fragExec varsExt loweringSlice localPtrsProps venomMemDefs
  exprLowering stmtLowering emitHelper emitHelperProps exprLoweringProps compileEnv context
  vyperInterpreter vyperState vyperValueOperation vyperContext vyperValue vyperAST
  allocLimits vyperSubscriptOverlap
  supportedExprTraverse
  valueEncoding valueEncodingProofs vyperTypeSystem vyperTyping
  venomExecSemantics venomInst venomState vyperLookupStorage vyperStorageBackend vyperStorageFootprint accountsRelProps supportedExprTraverse
  vyperEvalScopesProgress
Libs
  monadsyntax

(* The value v of an expression of type t held by operand op in s: a word
   type's value as the operand, in the typed word encoding of t (the one
   the lowering uses for address and bytesN), any other type's value in
   memory at the operand's address, as val_in_memory lays it out.  The
   lowering makes the same split: unwrap_value loads a word type and hands
   out the pointer of any other.  Nothing is said where t does not
   evaluate. *)
Definition expr_val_rel_def:
  expr_val_rel cx t v op s <=>
    ?w. eval_operand op s = SOME w /\
        !tv. evaluate_type (get_tenv cx) t = SOME tv ==>
             if is_word_type t then w = typed_val_to_w256 tv v
             else val_in_memory tv v (w2n w) s.vs_memory
End

(* The bytes from its address that the value v of type tv occupies in
   memory: for a dynamic bytes or string value, its length word and its data
   bytes; for any other value, type_memory_size tv.  A
   bytes or string literal's annotation is the type it is used at (Bytes[100]
   for a literal of 3 bytes assigned to a Bytes[100] local), while the
   lowering, like Python's _lower_bytelike, allocates a buffer the size of
   the literal's own length, so expr_val_at bounds a value by this and not
   by its type's size.  val_in_memory reads no more than these bytes
   (val_in_memory_footprint_agree). *)
Definition val_footprint_def:
  val_footprint tv v =
    case v of
      BytesV bs =>
        (case tv of
           BaseTV (BytesT (Dynamic _)) => 32 + LENGTH bs
         | _ => type_memory_size tv)
    | StringV str =>
        (case tv of
           BaseTV (StringT _) => 32 + LENGTH str
         | _ => type_memory_size tv)
    | _ => type_memory_size tv
End

(* ===== Offsets in a local's memory ===== *)

(* The byte offset of a field in a struct's memory layout, and its type:
   the preceding fields' sizes, as struct_field_slot sums slots. *)
Definition mem_field_offset_def:
  mem_field_offset [] id = NONE /\
  mem_field_offset ((name,tv)::fields) id =
    if name = id then SOME (0n,tv)
    else OPTION_MAP (\(off,ftv). (type_memory_size tv + off,ftv))
           (mem_field_offset fields id)
End

(* One step of a path: a field, or an element of an array (past the length
   word of a DynArray) or a tuple, where subscript_type has it. *)
Definition mem_step_offset_def:
  mem_step_offset (StructTV fields) (AttrSubscript id) =
    mem_field_offset fields id /\
  mem_step_offset (ArrayTV etv (Fixed n)) (ValueSubscript (IntV i)) =
    (if 0 <= i /\ Num i < n then SOME (Num i * type_memory_size etv, etv)
     else NONE) /\
  mem_step_offset (ArrayTV etv (Dynamic n)) (ValueSubscript (IntV i)) =
    (if 0 <= i /\ Num i < n then SOME (32 + Num i * type_memory_size etv, etv)
     else NONE) /\
  mem_step_offset (TupleTV tvs) (ValueSubscript (IntV i)) =
    (if 0 <= i /\ Num i < LENGTH tvs then
       SOME (type_memory_size_list (TAKE (Num i) tvs), EL (Num i) tvs)
     else NONE) /\
  mem_step_offset _ _ = NONE
End

Definition mem_path_offset_def:
  mem_path_offset tv [] = SOME (0n,tv) /\
  mem_path_offset tv (sb::path) =
    case mem_step_offset tv sb of
    | NONE => NONE
    | SOME (k,etv) =>
        OPTION_MAP (\(k',ptv). (k + k',ptv)) (mem_path_offset etv path)
End

Theorem mem_path_offset_append_decompose:
  !prefix tv suffix k ctv.
    mem_path_offset tv (prefix ++ suffix) = SOME (k,ctv) ==>
    ?d ptv r.
      mem_path_offset tv prefix = SOME (d,ptv) /\
      mem_path_offset ptv suffix = SOME (r,ctv) /\ k = d + r
Proof
  Induct >> simp[mem_path_offset_def] >> rpt gen_tac >>
  strip_tac >> gvs[AllCaseEqs(), EXISTS_PROD, PULL_EXISTS] >>
  first_x_assum drule >> strip_tac >>
  simp[mem_path_offset_def] >> metis_tac[arithmeticTheory.ADD_ASSOC]
QED

(* The cenv twin of mem_step_offset and mem_path_offset, over declared
   types and read off the compile environment alone: a field sits at
   struct_field_offset of its struct's ce_struct_fields entry, as
   attr_offset places it, an element at its index times the element type's
   type_memory_bytes.  Under expr_sim_inv a path's offset here is its
   mem_path_offset in the evaluated type (type_path_offset_mem, in
   exprSimAttributeFields). *)
Definition type_step_offset_def:
  type_step_offset cenv (StructT nsid) (AttrSubscript id) =
    (let fields = get_struct_fields cenv.ce_struct_fields (nsid_to_string nsid)
     in OPTION_MAP (\(fty,sz). (struct_field_offset fields id, fty))
          (ALOOKUP fields id)) /\
  type_step_offset cenv (ArrayT et (Fixed n)) (ValueSubscript (IntV i)) =
    (if 0 <= i /\ Num i < n then
       SOME (Num i * type_memory_bytes cenv et, et)
     else NONE) /\
  type_step_offset cenv (ArrayT et (Dynamic n)) (ValueSubscript (IntV i)) =
    (if 0 <= i /\ Num i < n then
       SOME (32 + Num i * type_memory_bytes cenv et, et)
     else NONE) /\
  type_step_offset cenv (TupleT tys) (ValueSubscript (IntV i)) =
    (if 0 <= i /\ Num i < LENGTH tys then
       SOME (SUM (MAP (type_memory_bytes cenv) (TAKE (Num i) tys)),
             EL (Num i) tys)
     else NONE) /\
  type_step_offset cenv _ _ = NONE
End

Definition type_path_offset_def:
  type_path_offset cenv t [] = SOME (0n,t) /\
  type_path_offset cenv t (sb::path) =
    case type_step_offset cenv t sb of
    | NONE => NONE
    | SOME (k,et) =>
        OPTION_MAP (\(k',pt). (k + k',pt)) (type_path_offset cenv et path)
End

(* k is the offset of a dynamic array's length word in the local n's
   region: a path through n's declared type reaches a dynamic array at k,
   k = 0 for a dynamic array local itself. *)
Definition dynarray_len_at_def:
  dynarray_len_at cenv n k <=>
    ?t0 path et m.
      cenv.ce_var_type n = SOME t0 /\
      type_path_offset cenv t0 path = SOME (k, ArrayT et (Dynamic m))
End

(* A dynamic array header that a mutable path can reach without
   stepping through a tuple. *)
Definition dynarray_len_untupled_def:
  dynarray_len_untupled cenv n k <=>
    ?t0 path et m.
      cenv.ce_var_type n = SOME t0 /\
      type_path_offset cenv t0 path = SOME (k, ArrayT et (Dynamic m)) /\
      !pre sb rest j ts. path = pre ++ sb::rest ==>
        type_path_offset cenv t0 pre <> SOME (j, TupleT ts)
End

(* A value of type tv sits at offset k of the local n's region: a path
   through the type value of n's declared type reaches tv at k. *)
Definition local_path_at_def:
  local_path_at cenv cx n k tv <=>
    ?t0 tv0 path.
      cenv.ce_var_type n = SOME t0 /\
      evaluate_type (get_tenv cx) t0 = SOME tv0 /\
      mem_path_offset tv0 path = SOME (k, tv)
End

(* Normalize the bounds that can change without changing an evaluated layout.
   Structs retain their fields since widening preserves the struct type. *)
Definition evaluated_memory_layout_def:
  evaluated_memory_layout (BaseTV (BytesT (Dynamic n))) =
    BaseTV (BytesT (Dynamic (32 * word_size n))) /\
  evaluated_memory_layout (BaseTV (StringT n)) =
    BaseTV (StringT (32 * word_size n)) /\
  evaluated_memory_layout (ArrayTV tv bd) =
    ArrayTV (evaluated_memory_layout tv) bd /\
  evaluated_memory_layout (TupleTV tvs) =
    TupleTV (MAP evaluated_memory_layout tvs) /\
  evaluated_memory_layout tv = tv
End

(* The bound widening allowed by arg_type_fits, on evaluated types.
   Nominal types can only widen to themselves. *)
Definition evaluated_type_fits_def:
  (evaluated_type_fits (BaseTV (BytesT (Dynamic n))) (BaseTV (BytesT (Dynamic m))) <=>
     n <= m) /\
  (evaluated_type_fits (BaseTV (StringT n)) (BaseTV (StringT m)) <=> n <= m) /\
  (evaluated_type_fits (ArrayTV src (Dynamic n)) (ArrayTV dst (Dynamic m)) <=>
     n <= m /\ evaluated_type_fits src dst) /\
  (evaluated_type_fits (ArrayTV src (Fixed n)) (ArrayTV dst (Fixed m)) <=>
     n = m /\ evaluated_type_fits src dst) /\
  (evaluated_type_fits (TupleTV src) (TupleTV dst) <=>
     LIST_REL evaluated_type_fits src dst) /\
  (evaluated_type_fits src dst <=> src = dst)
Termination
  WF_REL_TAC `measure (type_value_size o FST)` >>
  simp[MEM_type_value_size_TupleTV] >> simp[type_value_size_def]
End

(* A path's type widens to the value's type without changing layout.
   A bytestring conversion can also reuse a path that covers its bytes. *)
Definition local_val_at_def:
  local_val_at cenv cx n k tv v <=>
    (?src. local_path_at cenv cx n k src /\
           evaluated_type_fits src tv /\
           evaluated_memory_layout src = evaluated_memory_layout tv) \/
    ?bt bt0. tv = BaseTV bt /\ local_path_at cenv cx n k (BaseTV bt0) /\
             val_footprint tv v <= type_memory_size (BaseTV bt0)
End

(* Where a source result of type ptv sits when its pointer is k bytes into
   the local n's region: a memory place there is n's own, along a path that
   reaches ptv at offset k in n's declared type.  A value is unconstrained. *)
Definition local_place_at_def:
  local_place_at cenv cx n k ptv tv <=>
    (!id path. tv = PlaceR (MemoryPlace id path) ==>
       id = n /\
       ?t0 tv0.
         cenv.ce_var_type n = SOME t0 /\
         evaluate_type (get_tenv cx) t0 = SOME tv0 /\
         mem_path_offset tv0 path = SOME (k, ptv))
End

(* No path through tv reaches a dynamic array: no part of a value of type
   tv is a length word that a pop writes. *)
Definition dynarray_free_def:
  dynarray_free tv <=>
    !path k etv m. mem_path_offset tv path <> SOME (k, ArrayTV etv (Dynamic m))
End

(* ===== The posts ===== *)

(* The snapshot h = (path, pv) of a local of type tv held in the region
   [b, b + sz) sits in memory mem: pv laid out at the offset of path in tv,
   inside the region. *)
Definition snapshot_in_def:
  snapshot_in tv b sz (path,pv) mem <=>
    ?k ptv. mem_path_offset tv path = SOME (k,ptv) /\
            k + type_memory_size ptv <= sz /\
            val_wf ptv pv /\ val_in_memory ptv pv (b + k) mem
End

Definition vv_detached_local_def:
  vv_detached_local cenv cx t es v vv s <=>
    ?id entry path err k rt b sz t' p w.
      vv = LocatedValue t' p /\ p.ptr_location = LocMemory /\
      lookup_scopes id es.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INR err /\
      mem_path_offset entry.type path = SOME (k,rt) /\
      evaluate_type (get_tenv cx) t = SOME rt /\
      local_region cenv es.scopes s id b sz /\
      eval_operand p.ptr_operand s = SOME w /\ w2n w = b + k /\
      snapshot_in entry.type b sz (path,v) s.vs_memory
End

(* A value whose widened result reuses a path's local memory pointer. *)
Definition vv_widened_local_def:
  vv_widened_local cenv cx e t es v vv s <=>
    base_from_widened_ifexp cenv e /\
    ?id entry path k src dst b sz tag p w.
      vv = LocatedValue tag p /\ p.ptr_location = LocMemory /\
      lookup_scopes id es.scopes = SOME entry /\
      (evaluate_subscripts entry.type entry.value path = INL v /\
       MEM (ReadAcc (LocalRef id)) (widened_ifexp_base_accesses accesses_expr e) /\
       (expr_writes_ok (\_. F) e ==>
        !pending. ?target attrs tail.
          MEM target (expr_places e) /\
          place_access target pending = (NameTarget id,attrs) /\
          path ++ MAP AttrSubscript pending = MAP AttrSubscript attrs ++ tail) \/
       ~expr_writes_ok (\_. F) e /\
       ?err. evaluate_subscripts entry.type entry.value path = INR err /\
             snapshot_in entry.type b sz (path,v) s.vs_memory) /\
      mem_path_offset entry.type path = SOME (k,src) /\
      evaluate_type (get_tenv cx) t = SOME dst /\
      evaluated_type_fits src dst /\
      evaluated_memory_layout src = evaluated_memory_layout dst /\
      local_region cenv es.scopes s id b sz /\
      k + type_memory_size src <= sz /\
      eval_operand p.ptr_operand s = SOME w /\ w2n w = b + k
End

(* Code run from s0 to s, taking the source from es to es', leaves the
   live locals' memory alone, but for the length words of their dynamic
   arrays (dynarray_len_at). The only memory of a local an expression writes
   is the length word of the array a pop pops (exprSimPop for a local
   x.pop(); a pop on a nested place, x.f.pop(), x[i].pop() or x[0].pop()
   on a tuple x, writes the length word at its offset in x's declared
   type). A local with the same entry keeps its whole region. A typed
   path that is already dead keeps its full interval, including padding. *)
Definition locals_kept_def:
  locals_kept cenv es es' s0 s <=>
    (!n b sz off len.
       local_region cenv es.scopes s0 n b sz /\ b <= off /\
       off + len <= b + sz /\
       (!k. dynarray_len_at cenv n k ==> off + len <= b + k \/ b + k + 32 <= off) ==>
       mem_bytes_at off len s.vs_memory = mem_bytes_at off len s0.vs_memory) /\
    MAP FDOM es'.scopes = MAP FDOM es.scopes /\
    scopes_progress es.scopes es'.scopes /\
    (!n b sz.
       local_region cenv es.scopes s0 n b sz /\
       lookup_scopes n es'.scopes = lookup_scopes n es.scopes ==>
       mem_bytes_at b sz s.vs_memory = mem_bytes_at b sz s0.vs_memory) /\
    (!id b sz entry path err k rt.
       local_region cenv es.scopes s0 id b sz /\
       lookup_scopes id es.scopes = SOME entry /\
       evaluate_subscripts entry.type entry.value path = INR err /\
       mem_path_offset entry.type path = SOME (k,rt) /\ k + type_memory_size rt <= sz ==>
       mem_bytes_at (b+k) (type_memory_size rt) s.vs_memory =
       mem_bytes_at (b+k) (type_memory_size rt) s0.vs_memory)
End

(* Where the value v of an expression of type t, lowered from compile state
   sa to sb, sits in s when t is not a word type: well formed for its type
   (val_wf), and its val_footprint bytes lie inside
   - an allocation of one of the expression's own ALLOCAs (instruction id
     in [sa.cs_next_id, sb.cs_next_id)), clear of every live local's
     region, or
   - the region of a live local at es, at the offset of a path through
     the local's declared type that reaches the value's type (the local
     itself, a field or element of it, or the element a pop popped) or,
     for a base value, a base type covering its bytes (a bytestring
     convert keeps its operand's pointer) (local_val_at),
   or it occupies no bytes (a NoneV, the result of send, has
   val_footprint 0 and sits nowhere: the lowering hands out Lit 0w).
   An operator's proof needs this to keep a first operand's value through
   the second operand's fragment: an allocation of the first is below the
   second's start counter and clear of the live locals, and expr_post H
   keeps such allocations' bytes;
   a local's region it keeps but for its dynamic arrays' length words
   (locals_kept), which the path keeps apart from a value with no dynamic
   array in it. *)
Definition wb_frame_def:
  wb_frame cenv es es' sa s0 s <=>
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
           lookup_var x s = SOME w) /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
             FLOOKUP s.vs_allocas aid = SOME b) /\
    (!aid off sz.
       FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
       (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                  off + sz <= b \/ b + sz' <= off) ==>
       mem_bytes_at off sz s.vs_memory = mem_bytes_at off sz s0.vs_memory) /\
    locals_kept cenv es es' s0 s
End

(* The memory frame of an effect-free expression's fragment, run from s0 to
   s, lowered from compile state sa: every live local's region at es keeps
   all its bytes, dynamic array length words included (no pop runs), and so
   does every window clear of the allocations, in s, of the function's
   ALLOCAs with instruction id sa.cs_next_id or above: the expression's own,
   which are the only memory it writes.  expr_post H and vv_post H carry it for
   an expression with no call and no pop (expr_has_effect). *)
Definition pure_frame_def:
  pure_frame cenv func es sa s0 s <=>
    (!n b sz. local_region cenv es.scopes s0 n b sz ==>
       mem_bytes_at b sz s.vs_memory = mem_bytes_at b sz s0.vs_memory) /\
    (!off len.
       (!inst b sz.
          MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
          sa.cs_next_id <= inst.inst_id /\
          FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
          regions_disjoint off len b sz) ==>
       mem_bytes_at off len s.vs_memory = mem_bytes_at off len s0.vs_memory)
End

(* pure_frame reads only the scopes of the evaluation state. *)
Theorem pure_frame_scopes:
  es1.scopes = es.scopes ==>
  (pure_frame cenv func es1 sa s0 s <=> pure_frame cenv func es sa s0 s)
Proof
  simp[pure_frame_def]
QED

Theorem pure_frame_gas_obs[simp]:
  pure_frame cenv func (es with gas_obs := gs) sa s0 s <=>
  pure_frame cenv func es sa s0 s
Proof
  simp[pure_frame_def]
QED

Theorem pure_frame_refl[simp]:
  pure_frame cenv func es sa s s
Proof
  simp[pure_frame_def]
QED

Theorem pure_frame_mem_eq[simp]:
  s.vs_memory = s0.vs_memory ==> pure_frame cenv func es sa s0 s
Proof
  simp[pure_frame_def]
QED

Theorem pure_frame_state_cong:
  t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas ==>
  (pure_frame cenv func es sa s0 t <=> pure_frame cenv func es sa s0 s)
Proof
  simp[pure_frame_def]
QED

Theorem pure_frame_inst_idx[simp]:
  pure_frame cenv func es sa s0 (s with vs_inst_idx := n) <=>
  pure_frame cenv func es sa s0 s
Proof
  simp[pure_frame_def]
QED

(* expr_has_effect by constructor. *)
Theorem expr_has_effect_thm[simp]:
  (expr_has_effect (Name ty name) <=> F) /\
  (expr_has_effect (Literal ty lit) <=> F) /\
  (expr_has_effect (TopLevelName ty id) <=> F) /\
  (expr_has_effect (FlagMember ty id mem) <=> F) /\
  (expr_has_effect (IfExp ty c a b) <=>
     expr_has_effect c \/ expr_has_effect a \/ expr_has_effect b) /\
  (expr_has_effect (StructLit ty id fields) <=>
     EXISTS (expr_has_effect o SND) fields) /\
  (expr_has_effect (Subscript ty e1 e2) <=>
     expr_has_effect e1 \/ expr_has_effect e2) /\
  (expr_has_effect (Attribute ty e1 fname) <=> expr_has_effect e1) /\
  (expr_has_effect (Builtin ty blt es) <=> EXISTS expr_has_effect es) /\
  (expr_has_effect (TypeBuiltin ty tb t0 es) <=> EXISTS expr_has_effect es) /\
  (expr_has_effect (Pop ty target) <=> T) /\
  (expr_has_effect (Call ty ct es default) <=> T)
Proof
  `expr_has_effect = supported_expr_exists expr_effect_root` by
    simp[FUN_EQ_THM, expr_has_effect_def] >>
  pop_assum SUBST1_TAC >>
  simp[supported_expr_exists_def, expr_effect_root_def,
       supported_exprs_exists_every, supported_fields_exists_every,
       combinTheory.o_DEF, SF ETA_ss]
QED

Definition expr_val_at_def:
  expr_val_at cenv cx t sa sb es v op s <=>
    !tv. evaluate_type (get_tenv cx) t = SOME tv /\ ~is_word_type t ==>
      val_wf tv v /\
      ?w. eval_operand op s = SOME w /\
          ((?aid b sz. FLOOKUP s.vs_allocas aid = SOME (b, sz) /\
                       sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
                       b <= w2n w /\ w2n w + val_footprint tv v <= b + sz /\
                       (!n lb lsz. local_region cenv es.scopes s n lb lsz ==>
                                   b + sz <= lb \/ lb + lsz <= b)) \/
           (?n b sz. local_region cenv es.scopes s n b sz /\
                     b <= w2n w /\ w2n w + val_footprint tv v <= b + sz /\
                     local_val_at cenv cx n (w2n w - b) tv v) \/
           val_footprint tv v = 0)
End

(* expr_val_at without its local-region case: the value of type t held by
   op sits in one of the expression's own allocations (clear of every live
   local) or occupies no bytes.  An internal call whose value is laid out
   at the callee's declared return type, not its annotation
   (post_value_type), hands out its own return buffer, never a pointer
   into a local. *)
Definition expr_val_own_def:
  expr_val_own cenv cx t sa sb es v op s <=>
    !tv. evaluate_type (get_tenv cx) t = SOME tv /\ ~is_word_type t ==>
      ?w. eval_operand op s = SOME w /\
          ((?aid b sz. FLOOKUP s.vs_allocas aid = SOME (b, sz) /\
                       sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
                       b <= w2n w /\ w2n w + val_footprint tv v <= b + sz /\
                       (!n lb lsz. local_region cenv es.scopes s n lb lsz ==>
                                   b + sz <= lb \/ lb + lsz <= b)) \/
           val_footprint tv v = 0)
End

(* The type at which expr_post H and vv_post H describe e's value: the type its
   lowered memory is laid out at.  An internal call's value is its callee's
   return buffer, laid out at the callee's declared return type
   (lowered_value_type), which a widening call site (a DynArray[Bytes[32], 2]
   result used as DynArray[Bytes[64], 2]) annotates with a wider type of
   another stride.  A word or bytestring value reads the same at either type,
   so those stay at the annotation; every other expression's value is laid
   out at its annotation. *)
Definition post_value_type_def[simp]:
  post_value_type cenv (Call ty (IntCall abstract fid) args drv) =
    (if is_word_type ty \/ is_bytestring_type ty then ty
     else lowered_value_type cenv (Call ty (IntCall abstract fid) args drv)) /\
  post_value_type cenv e = expr_type e
End

Theorem post_value_type_word[simp]:
  !cenv e. is_word_type (expr_type e) ==> post_value_type cenv e = expr_type e
Proof
  rpt gen_tac >> Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- gvs[post_value_type_def, vyperASTTheory.expr_type_def] >>
  Cases_on `e` >> gvs[post_value_type_def] >>
  rename1 `Call _ tgt _ _` >> Cases_on `tgt` >> gvs[post_value_type_def]
QED

Theorem post_value_type_bytestring[simp]:
  !cenv e. is_bytestring_type (expr_type e) ==>
           post_value_type cenv e = expr_type e
Proof
  rpt gen_tac >> Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- gvs[post_value_type_def, vyperASTTheory.expr_type_def] >>
  Cases_on `e` >> gvs[post_value_type_def] >>
  rename1 `Call _ tgt _ _` >> Cases_on `tgt` >> gvs[post_value_type_def]
QED

Theorem post_value_type_not_int_call[simp]:
  !cenv e. (!ty abstract fid args drv. e <> Call ty (IntCall abstract fid) args drv) ==>
           post_value_type cenv e = expr_type e
Proof
  rpt gen_tac >> Cases_on `e` >> simp[post_value_type_def] >>
  rename1 `Call _ tgt _ _` >> Cases_on `tgt` >> simp[post_value_type_def]
QED

Theorem post_value_type_lowered:
  !cenv e. lowered_value_type cenv e = expr_type e ==>
           post_value_type cenv e = expr_type e
Proof
  rpt strip_tac >>
  Cases_on `?ty abstract fid args drv. e = Call ty (IntCall abstract fid) args drv`
  >- gvs[post_value_type_def, vyperASTTheory.expr_type_def] >>
  irule post_value_type_not_int_call >> metis_tac[]
QED


(* Where the fragment of e that started in s0, related at es, lowered from
   compile state sa to sb, ends when the source gives v and es': related at
   es', the operand op holding v (and, for a memory-backed value, placed as
   expr_val_at says), the variables handed out before sa and the
   allocations of s0 kept, and the memory of the allocations of s0 kept,
   but for two kinds:
   - those of e's own ALLOCAs (instruction id sa.cs_next_id or above): an
     ALLOCA run again, in a loop body, returns its earlier buffer, which e
     then writes again;
   - those holding a live local: e can write a local (x.pop()), and
     stmt_state_rel H at es' says what the locals hold.
   The rest are the buffers of the expressions lowered before e, so a
   value an earlier operand left in memory survives e's fragment.  And the
   live locals' regions kept but for their dynamic arrays' length words
   (locals_kept), so a value an earlier operand left in a local survives
   too, where it covers no such word (expr_val_at). *)
Definition expr_post_def:
  expr_post H ctx func cenv cx e es sa sb s0 es' v op s <=>
    stmt_state_rel H ctx func cenv cx es' s ∧
    storage_well_formed_on cx es' (FST H) ∧
    expr_val_rel cx (post_value_type cenv e) v op s /\
    expr_val_at cenv cx (post_value_type cenv e) sa sb es' v op s /\
    (post_value_type cenv e <> expr_type e ==>
     expr_val_own cenv cx (post_value_type cenv e) sa sb es' v op s) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
           lookup_var x s = SOME w) /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
             FLOOKUP s.vs_allocas aid = SOME b) /\
    (!aid off sz.
       FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
       (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                  off + sz <= b \/ b + sz' <= off) ==>
       mem_bytes_at off sz s.vs_memory = mem_bytes_at off sz s0.vs_memory) /\
    locals_kept cenv es es' s0 s /\
    (~expr_has_effect e ==> pure_frame cenv func es sa s0 s)
End

(* The slot w holds the value obtained by reading the captured source
   result at es, the slots it occupies are in range (slots_in_range):
   a word's slot holds its value's encoding, so a load of the slot gives
   the value's word, and s's storage or transient storage agrees with the
   source's on those slots, but at the bytes the value itself leaves dead
   (storage_range_agree).  A read of a declared region has that from
   storage_rel and transient_rel; a popped element, past its array's new
   length, keeps it though its slots are dead in the array. *)
Definition storage_holds_def:
  storage_holds cx is_transient t tv (w:bytes32) es s <=>
    ?tvt v. evaluate_type (get_tenv cx) t = SOME tvt /\
            read_storage_slot cx is_transient w tvt es = (INL v, es) /\
            read_result cx tv es = (INL v, es) /\
            slots_in_range (get_storage cx es is_transient) (w2n w) tvt /\
            storage_range_agree (get_storage cx es is_transient)
              (if is_transient then contract_transient s
               else contract_storage s) w tvt
End

(* tvt v sits at offset k inside the layout of itv iv: wherever memory holds
   iv, it holds v k bytes further on, inside iv's bytes.  A struct's field
   sits so in the struct, and any value at offset 0 in itself. *)
Definition sub_layout_def:
  sub_layout itv iv k tvt v <=>
    k + type_memory_size tvt <= type_memory_size itv /\
    !b mem. val_in_memory itv iv b mem ==> val_in_memory tvt v (b + k) mem
End

(* w points k bytes into the data of an immutable of the module being
   lowered, and tv is the value of type t that sits there, inside the
   immutable's value at es (sub_layout), where immutables_rel says the
   Venom state keeps it. A constructor pop may leave the returned value
   past the new length, so its physical constructor memory can witness it.
   The immutable's bytes end below 2 ** 256, so a load reads at off + k itself.
   No invariant gives that bound yet:
   immutables_rel at runtime bounds the offset only by the data section's
   length, so a producer of a code pointer needs a compile-env clause
   bounding ImmutableLoc offsets. *)
Definition immutable_holds_def:
  immutable_holds cenv cx t tv (w:bytes32) (es:evaluation_state)
                  (s:venom_state) <=>
    ?src name off itv iv k tvt v.
      (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
      FLOOKUP cenv.ce_module_vars (src, name) =
        SOME (ImmutableLoc off) /\ w = n2w (off + k) /\
      off + type_memory_size itv < dimword (:256) /\
      FLOOKUP (case ALOOKUP es.immutables cx.txn.target of
                 NONE => FEMPTY
               | SOME imms => get_source_immutables src imms)
              name = SOME (itv, iv) /\
      evaluate_type (get_tenv cx) t = SOME tvt /\
      (sub_layout itv iv k tvt v \/
       cenv.ce_is_ctor /\ tv = Value v /\
       k + type_memory_size tvt <= type_memory_size itv /\
       (?base.
          (case cenv.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) =
            SOME base /\
          val_in_memory tvt v (w2n (base + w)) s.vs_memory)) /\
      value_has_type tvt v /\
      read_result cx tv es = (INL v, es)
End

(* A compiled value holds the value read from the captured source result
   at es.  Located values retain their type and location: the type t the
   value is described at, but for a bytestring in memory, whose layout does
   not depend on its bound, which may carry another bytestring type (an
   internal call's narrower declared return type); memory words also
   retain their typed encoding.  No current compiler
   case returns a calldata pointer. *)
Definition vv_holds_def:
  (vv_holds cenv cx t tv (StackValue t' op) es s <=>
     ?v. read_result cx tv es = (INL v, es) /\ expr_val_rel cx t v op s) /\
  (vv_holds cenv cx t tv (LocatedValue t' p) es s <=>
     (t' = t \/
      p.ptr_location = LocMemory /\ is_bytestring_type t /\
      is_bytestring_type t') /\
     ?w. eval_operand p.ptr_operand s = SOME w /\
         case p.ptr_location of
           LocMemory =>
             ?v. read_result cx tv es = (INL v, es) /\
                 !tvt. evaluate_type (get_tenv cx) t = SOME tvt ==>
                       val_in_memory tvt v (w2n w) s.vs_memory /\
                       (is_word_type t ==>
                        mem_word_at (w2n w) s.vs_memory =
                          typed_val_to_w256 tvt v)
         | LocStorage => storage_holds cx F t tv w es s
         | LocTransient => storage_holds cx T t tv w es s
         | LocCode => immutable_holds cenv cx t tv w es s
         | LocCalldata => F)
End

(* Where a value in memory sits, as expr_val_at says for expr_post H: for a
   StackValue, expr_val_at itself; for a pointer into memory, the value's
   bytes inside one of the expression's own allocations or a live local's
   region, word types included, unless it occupies none.  In a local's
   region, a source result that is a place of a local is that place
   (local_place_at).  A result of a non-word type is a memory place only
   behind a pointer into memory, whose references are defined: a ternary
   assigns them on its edges (merge_then_edge). *)
Definition vv_at_def:
  (vv_at cenv cx t sa sb es tv (StackValue t' op) s <=>
     (~is_word_type t ==> !p. tv <> PlaceR p) /\
     !v. read_result cx tv es = (INL v, es) ==> expr_val_at cenv cx t sa sb es v op s) /\
  (vv_at cenv cx t sa sb es tv (LocatedValue t' p) s <=>
     (p.ptr_location = LocMemory ==>
      EVERY (\op. IS_SOME (eval_operand op s)) p.ptr_refs) /\
     (p.ptr_location <> LocMemory /\ ~is_word_type t ==>
      !id path. tv <> PlaceR (MemoryPlace id path)) /\
     (p.ptr_location = LocMemory ==>
     !v tvt. read_result cx tv es = (INL v, es) /\
             evaluate_type (get_tenv cx) t = SOME tvt ==>
       val_wf tvt v /\
       ?w. eval_operand p.ptr_operand s = SOME w /\
           ((?aid b sz. FLOOKUP s.vs_allocas aid = SOME (b, sz) /\
                        sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
                        b <= w2n w /\ w2n w + val_footprint tvt v <= b + sz /\
                        (!n lb lsz. local_region cenv es.scopes s n lb lsz ==>
                                    b + sz <= lb \/ lb + lsz <= b)) \/
            (?n b sz. local_region cenv es.scopes s n b sz /\
                      b <= w2n w /\ w2n w + val_footprint tvt v <= b + sz /\
                      local_val_at cenv cx n (w2n w - b) tvt v /\
                      local_place_at cenv cx n (w2n w - b) tvt tv) \/
            val_footprint tvt v = 0)))
End

(* vv_at without its local-region case (expr_val_own). *)
Definition vv_own_def:
  (vv_own cenv cx t sa sb es tv (StackValue t' op) s <=>
     !v. read_result cx tv es = (INL v, es) ==> expr_val_own cenv cx t sa sb es v op s) /\
  (vv_own cenv cx t sa sb es tv (LocatedValue t' p) s <=>
     p.ptr_location = LocMemory ==>
     !v tvt. read_result cx tv es = (INL v, es) /\
             evaluate_type (get_tenv cx) t = SOME tvt ==>
       ?w. eval_operand p.ptr_operand s = SOME w /\
           ((?aid b sz. FLOOKUP s.vs_allocas aid = SOME (b, sz) /\
                        sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
                        b <= w2n w /\ w2n w + val_footprint tvt v <= b + sz /\
                        (!n lb lsz. local_region cenv es.scopes s n lb lsz ==>
                                    b + sz <= lb \/ lb + lsz <= b)) \/
            val_footprint tvt v = 0))
End

(* A storage or transient pointer reads live slots at es: no byte of the
   slots it reads is dead but those its own type leaves dead
   (storage_read_live). *)
Definition vv_storage_live_def[simp]:
  (vv_storage_live H cx (StackValue _ _) es s <=> T) /\
  (vv_storage_live H cx (LocatedValue t p) es s <=>
     (p.ptr_location = LocStorage ==>
      !w tvt. eval_operand p.ptr_operand s = SOME w /\
        evaluate_type (get_tenv cx) t = SOME tvt ==>
        storage_read_live H F (get_storage cx es F) w tvt) /\
     (p.ptr_location = LocTransient ==>
      !w tvt. eval_operand p.ptr_operand s = SOME w /\
        evaluate_type (get_tenv cx) t = SOME tvt ==>
        storage_read_live H T (get_storage cx es T) w tvt))
End

Theorem vv_storage_live_gas_obs[simp]:
  !H.
  vv_storage_live H cx vv (es with gas_obs := gs) s <=> vv_storage_live H cx vv es s
Proof
  gen_tac >>
  Cases_on `vv` >> simp[get_storage_def]
QED

Theorem vv_storage_live_inst_idx[simp]:
  !H.
  vv_storage_live H cx vv es (s with vs_inst_idx := n) <=> vv_storage_live H cx vv es s
Proof
  gen_tac >>
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  Cases_on `vv` >> simp[]
QED

(* The location of a storage or transient place. *)
Definition slot_loc_def:
  slot_loc tr = if tr then LocTransient else LocStorage
End

(* A located source place retains its address as well as its value. *)
Definition vv_place_ptr_def:
  (vv_place_ptr cenv cx (es:evaluation_state) s tv (StackValue t op) <=> T) /\
  (vv_place_ptr cenv cx es s tv (LocatedValue t p) <=>
     case tv of
       PlaceR (MemoryPlace id path) =>
         p.ptr_location = LocMemory /\
         ?q sz b t0 tv0 k tvk.
           FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz) /\
           lookup_var q s = SOME b /\ cenv.ce_var_type id = SOME t0 /\
           evaluate_type (get_tenv cx) t0 = SOME tv0 /\
           mem_path_offset tv0 path = SOME (k, tvk) /\
           eval_operand p.ptr_operand s = SOME (b + n2w k)
     | PlaceR (StoragePlace tr slot tvs) =>
         p.ptr_location = slot_loc tr /\
         eval_operand p.ptr_operand s = SOME slot
     | HashMapRef tr slot kt vt =>
         p.ptr_location = slot_loc tr /\
         eval_operand p.ptr_operand s = SOME slot
     | PlaceR (ImmutablePlace src id path) =>
         p.ptr_location = LocCode /\
         (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
         ?off itv iv k tvk.
           FLOOKUP cenv.ce_module_vars (src, id) =
             SOME (ImmutableLoc off) /\
           FLOOKUP (case ALOOKUP es.immutables cx.txn.target of
                      NONE => FEMPTY
                    | SOME imms => get_source_immutables src imms)
                   id = SOME (itv, iv) /\
           mem_path_offset itv path = SOME (k, tvk) /\
           eval_operand p.ptr_operand s = SOME (n2w (off + k))
     | Value v => T)
End

Theorem vv_place_ptr_Value[simp]:
  vv_place_ptr cenv cx es s (Value v) vv
Proof
  Cases_on `vv` >> simp[vv_place_ptr_def]
QED

Theorem vv_place_ptr_StackValue[simp]:
  vv_place_ptr cenv cx es s tv (StackValue t op)
Proof
  simp[vv_place_ptr_def]
QED

Theorem vv_place_ptr_gas_obs[simp]:
  vv_place_ptr cenv cx (es with gas_obs := gs) s tv vv <=>
  vv_place_ptr cenv cx es s tv vv
Proof
  Cases_on `vv` >> simp[vv_place_ptr_def]
QED

Theorem vv_place_ptr_inst_idx[simp]:
  vv_place_ptr cenv cx es (s with vs_inst_idx := n) tv vv <=>
  vv_place_ptr cenv cx es s tv vv
Proof
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  Cases_on `vv` >> simp[vv_place_ptr_def, lookup_var_def]
QED

(* The pin reads only the result operand and locals' pointer variables. *)
Theorem vv_place_ptr_vars_frame:
  vv_place_ptr cenv cx es s tv vv /\
  eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s /\
  (!id q sz w. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz) /\
               lookup_var q s = SOME w ==> lookup_var q t = SOME w) ==>
  vv_place_ptr cenv cx es t tv vv
Proof
  Cases_on `vv` >> simp[vv_place_ptr_def, contextTheory.vv_operand_def] >>
  BasicProvers.every_case_tac >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem vv_place_ptr_region_frame:
  vv_place_ptr cenv cx ee s tv vv /\
  (?v. read_result cx tv ee = (INL v,ee)) /\
  eval_operand (vv_operand vv) u = eval_operand (vv_operand vv) s /\
  (!n b sz. local_region cenv ee.scopes u n b sz <=>
            local_region cenv ee.scopes s n b sz) ==>
  vv_place_ptr cenv cx ee u tv vv
Proof
  strip_tac >>
  `!id entry q sz w.
    lookup_scopes id ee.scopes = SOME entry /\
    FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var q) sz) /\
    lookup_var q s = SOME w ==> lookup_var q u = SOME w` by
    (rpt strip_tac >>
     `local_region cenv ee.scopes s id (w2n w) sz` by
       (simp[loweringStateRelDefsTheory.local_region_def] >> metis_tac[]) >>
     `local_region cenv ee.scopes u id (w2n w) sz` by metis_tac[] >>
     qpat_x_assum `local_region _ _ u _ _ _`
       (strip_assume_tac o REWRITE_RULE [loweringStateRelDefsTheory.local_region_def]) >>
     gvs[] >> metis_tac[wordsTheory.w2n_11]) >>
  Cases_on `vv` >> gvs[vv_place_ptr_def, contextTheory.vv_operand_def] >>
  Cases_on `tv` >> gvs[] >>
  rename1 `PlaceR place` >> Cases_on `place` >> gvs[] >>
  rename1 `read_result cx (PlaceR (MemoryPlace id path)) ee = _` >>
  `?entry. lookup_scopes id ee.scopes = SOME entry` by
    (Cases_on `lookup_scopes id ee.scopes` >>
     gvs[read_result_def, read_place_def, get_scopes_def, bind_def,
         lift_option_type_def, return_def, raise_def]) >>
  metis_tac[]
QED

(* expr_post H with a value_vv in place of an operand. *)
Definition vv_post_def:
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv s <=>
    stmt_state_rel H ctx func cenv cx es' s ∧
    storage_well_formed_on cx es' (FST H) ∧
    vv_holds cenv cx (post_value_type cenv e) tv vv es' s /\
    vv_at cenv cx (post_value_type cenv e) sa sb es' tv vv s /\
    vv_place_ptr cenv cx es' s tv vv /\
    (post_value_type cenv e <> expr_type e ==>
     vv_own cenv cx (post_value_type cenv e) sa sb es' tv vv s) /\
    (~expr_has_effect e ==> vv_storage_live H cx vv es' s) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
           lookup_var x s = SOME w) /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
             FLOOKUP s.vs_allocas aid = SOME b) /\
    (!aid off sz.
       FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
       (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                  off + sz <= b \/ b + sz' <= off) ==>
       mem_bytes_at off sz s.vs_memory = mem_bytes_at off sz s0.vs_memory) /\
    locals_kept cenv es es' s0 s /\
    (~expr_has_effect e ==> pure_frame cenv func es sa s0 s)
End

(* w is where the lowering finds the source place pv of type vt, at
   location loc, in s (see the header).  A local's place is at its pointer
   plus the path's offset in its declared type. *)
Definition place_ptr_rel_def:
  (place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w loc vt <=>
     ?p sz b t0 tv0 k tv t.
       FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz) /\
       lookup_var p s = SOME b /\
       cenv.ce_var_type id = SOME t0 /\
       evaluate_type (get_tenv cx) t0 = SOME tv0 /\
       mem_path_offset tv0 path = SOME (k,tv) /\
       w = b + n2w k /\ loc = SOME LocMemory /\
       vt = Type t /\ evaluate_type (get_tenv cx) t = SOME tv) /\
  (place_ptr_rel cenv cx s (PlaceR (StoragePlace tr slot tv)) w loc vt <=>
     w = slot /\ loc = SOME (slot_loc tr) /\
     ?t. vt = Type t /\ evaluate_type (get_tenv cx) t = SOME tv) /\
  (place_ptr_rel cenv cx s (HashMapRef tr slot kt vt') w loc vt <=>
     w = slot /\ loc = SOME (slot_loc tr) /\ vt = HashMapT kt vt') /\
  (place_ptr_rel cenv cx s (PlaceR (ImmutablePlace src id path)) w loc vt <=>
     F) /\
  (place_ptr_rel cenv cx s (Value v) w loc vt <=> F)
End

(* A local's place reads at es: extending it can fail only by a type
   error.  A place is formed where it reads, but an index evaluated after
   the base can pop the base's array (x[i][x[i].pop()]). *)
Definition place_readable_def:
  (place_readable cx es (PlaceR (MemoryPlace id path)) <=>
     ?v. read_place cx (MemoryPlace id path) es = (INL v,es)) /\
  (place_readable cx es pv <=> T)
End

(* After the target's fragment, run from s0 related at es, in s related at
   es', with the source's place pv of type vt: the pointer r's operand is
   at pv, and r's place type is vt's.  The operand is not fresh at the
   fragment's end, so code lowered after it keeps it.  The frame is
   vv_post H's: the variables and allocations from before, the memory of the
   allocations made before the fragment's start but those holding a local,
   and the live locals' memory but their dynamic arrays' length words
   (locals_kept), the root's and the nested ones'. *)
Definition target_post_def:
  target_post H ctx func cenv cx es sa sb s0 es' pv vt
    (r : operand # data_location option # place_ty option) s <=>
    stmt_state_rel H ctx func cenv cx es' s ∧
    storage_well_formed_on cx es' (FST H) ∧
    (?w. eval_operand (FST r) s = SOME w /\
         place_ptr_rel cenv cx s pv w (FST (SND r)) vt) /\
    SND (SND r) = SOME (value_type_place vt) /\
    (!x. FST r = Var x ==> not_fresh_at sb x) /\
    place_readable cx es' pv /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
           lookup_var x s = SOME w) /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
             FLOOKUP s.vs_allocas aid = SOME b) /\
    (!aid off sz.
       FLOOKUP s0.vs_allocas aid = SOME (off, sz) /\ aid < sa.cs_next_id /\
       (!n b sz'. local_region cenv es.scopes s0 n b sz' ==>
                  off + sz <= b \/ b + sz' <= off) ==>
       mem_bytes_at off sz s.vs_memory = mem_bytes_at off sz s0.vs_memory) /\
    locals_kept cenv es es' s0 s
End

(* compile_stmts, returning the compile environment after the list's
   declarations. *)
Definition stmts_env_def:
  stmts_env cenv lctx ty [] = return cenv /\
  stmts_env cenv lctx ty (s::ss) =
    do cs <- comp_get;
       if block_is_terminated cs then return cenv
       else
         do cenv' <- declare_stmt_local cenv s;
            compile_stmt cenv' lctx ty s;
            stmts_env cenv' lctx ty ss
         od
    od
End

(* A statement with its declaration, as compile_stmts compiles it,
   returning the compile environment after the declaration. *)
Definition stmt_env_def:
  stmt_env cenv lctx ty s =
    do cenv' <- declare_stmt_local cenv s;
       compile_stmt cenv' lctx ty s;
       return cenv'
    od
End

(* Where the code of a fragment from sa to sb leaves off on an outcome
   that does not exit: its end, or the start of the loop's exit or
   increment block. *)
Definition stmt_lands_def:
  stmt_lands lctx (sb : compile_state) (res : unit + exception) s <=>
    (res = INL () /\ s.vs_current_bb = sb.cs_current_bb /\
     s.vs_inst_idx = LENGTH sb.cs_current_insts) \/
    (?ex inc. lctx = InLoop ex inc /\ s.vs_inst_idx = 0 /\
       ((res = INR BreakException /\ s.vs_current_bb = ex) \/
        (res = INR ContinueException /\ s.vs_current_bb = inc)))
End

(* cenv' is cenv with bindings changed only for names of locals (unbound
   or held through a pointer on both sides) that the scopes below the
   innermost do not hold: the declarations of the innermost scope, and
   names out of scope.  Leaving the innermost scope goes back to cenv
   (stmt_state_rel_pop_top_ext).  Of the other fields only ce_var_type and
   ce_dynarray_capacity may differ, for any name. *)
Definition cenv_top_ext_def:
  cenv_top_ext cenv cenv' (scopes : (string |-> scope_entry) list) <=>
    cenv' with <| ce_vars := cenv.ce_vars; ce_var_type := cenv.ce_var_type;
                  ce_dynarray_capacity := cenv.ce_dynarray_capacity |> =
      cenv /\
    !n. FLOOKUP cenv'.ce_vars n <> FLOOKUP cenv.ce_vars n ==>
        (!l. FLOOKUP cenv.ce_vars n = SOME l ==> ?p sz. l = PtrVar p sz) /\
        (!l. FLOOKUP cenv'.ce_vars n = SOME l ==> ?p sz. l = PtrVar p sz) /\
        ?sc rest. scopes = sc :: rest /\ lookup_scopes n rest = NONE
End

(* The return PC of an internal function's frame (ce_return_pc, the
   variable RETPC_PARAM binds at the function's entry) is defined, and it
   was handed out before sa, so stmt_frag's frame on old variables keeps
   it.  RET reads it; an external function has none. *)
Definition ret_pc_ok_def:
  ret_pc_ok cenv sa s <=>
    !x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
           not_fresh_at sa x /\ ?w. lookup_var x s = SOME w
End

(* The size in ce_return_buf describes a pointer slot.  Capacity below is
   the actual caller allocation, supplied by the declared return layout. *)
Definition return_buf_frame_def:
  (return_buf_frame NONE (cenv : compile_env) sa s <=>
    cenv.ce_return_buf = NONE) /\
  (return_buf_frame (SOME (bw : bytes32, capacity)) cenv sa s <=>
    ?x slot_size.
      cenv.ce_return_buf = SOME (PtrVar (Var x) slot_size) /\
      lookup_var x s = SOME bw /\ not_fresh_at sa x /\
      w2n bw + capacity <= s.vs_alloca_next)
End
