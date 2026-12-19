Theory extendRestoreOperandScope
Ancestors
  extendRestoreDecodeCopy exprLowering exprLoweringProps compileEnv emitHelper moduleLowering
  compilerInstructionSuffix compilerFirstEmission loweringShapeDefs loweringStateRelDefs context stmtLowering
  loweringShapeProps[qualified]
  list rich_list venomInst finite_map vyperAST
  exprSimHypsDefs[qualified] exprCallBounds[qualified]
  builtinSimple[qualified] builtinHashing[qualified] builtinMath[qualified]
  builtinMisc[qualified] builtinBytes[qualified] builtinStrings[qualified]
  abiEncoder builtinAbi[qualified] builtinSystem[qualified] builtinCreate[qualified]

(* Once v has been allocated, subsequent compilation can mention it only
   through explicit arguments. The result predicate describes which
   components a continuation can use as operands. *)
Definition emit_avoids_operand_def:
  emit_avoids_operand v result_ok m <=>
    !a x b. not_fresh_at a v /\ m a = (x,b) ==>
      ci_mono a b /\ result_ok x /\
      EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts a b)
End

Theorem emit_avoids_operand_bind:
  emit_avoids_operand v P m /\
  (!x. P x ==> emit_avoids_operand v Q (k x)) ==>
  emit_avoids_operand v Q (comp_bind m k)
Proof
  simp[emit_avoids_operand_def, comp_bind_def, pairTheory.ELIM_UNCURRY] >>
  strip_tac >> rpt gen_tac >> Cases_on `m a` >> simp[] >>
  rename1 `m a = (y,c)` >> strip_tac >> res_tac >>
  `not_fresh_at c v` by metis_tac[ci_mono_def, not_fresh_at_mono] >>
  res_tac >>
  `cs_extends a c /\ cs_extends c b` by fs[ci_mono_def] >>
  drule_all added_insts_append >> simp[] >> strip_tac >>
  fs[ci_mono_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS, cs_extends_trans]
QED

Theorem emit_avoids_operand_ignore:
  emit_avoids_operand v P m /\ emit_avoids_operand v Q k ==>
  emit_avoids_operand v Q (comp_ignore_bind m k)
Proof
  strip_tac >> simp[comp_ignore_bind_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `P` >> simp[]
QED

Theorem emit_avoids_operand_return[simp]:
  P x ==> emit_avoids_operand v P (comp_return x)
Proof
  simp[emit_avoids_operand_def, comp_return_def, ci_mono_refl, added_insts_def]
QED

Triviality emit_avoids_operand_cond:
  emit_avoids_operand v P (if c then m else n) <=>
  if c then emit_avoids_operand v P m else emit_avoids_operand v P n
Proof
  Cases_on `c` >> simp[]
QED

Theorem emit_avoids_operand_emit_op[simp]:
  ~MEM (Var v) ops ==>
  emit_avoids_operand v (\op. op <> Var v) (emit_op opc ops)
Proof
  simp[emit_avoids_operand_def] >> rpt strip_tac >>
  drule added_insts_emit_op >> strip_tac >> gvs[mk_inst_def]
QED

Theorem emit_avoids_operand_emit_inst[simp]:
  ~MEM (Var v) ops ==>
  emit_avoids_operand v (K T) (emit_inst opc ops outs)
Proof
  simp[emit_avoids_operand_def] >> rpt strip_tac >>
  drule added_insts_emit_inst >> strip_tac >> gvs[mk_inst_def]
QED

Theorem emit_avoids_operand_emit_void[simp]:
  ~MEM (Var v) ops ==>
  emit_avoids_operand v (K T) (emit_void opc ops)
Proof
  simp[emit_avoids_operand_def] >> rpt strip_tac >>
  drule added_insts_emit_void >> strip_tac >> gvs[mk_inst_def]
QED

Theorem emit_avoids_operand_fresh_var[simp]:
  emit_avoids_operand v (\x. x <> v) fresh_var
Proof
  simp[emit_avoids_operand_def] >> rpt strip_tac >>
  `ci_mono a b` by metis_tac[ci_mono_fresh_var, pairTheory.SND] >>
  gvs[fresh_var_def, added_insts_def, state_insts_def, all_blocks_def, DROP_APPEND, DROP_LENGTH_TOO_LONG] >>
  fs[not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Theorem emit_avoids_operand_fresh_label[simp]:
  emit_avoids_operand v (K T) (fresh_label tag)
Proof
  simp[emit_avoids_operand_def] >> metis_tac[added_insts_fresh_label, EVERY_DEF]
QED

Theorem emit_avoids_operand_new_block[simp]:
  emit_avoids_operand v (K T) (new_block lbl)
Proof
  simp[emit_avoids_operand_def] >> metis_tac[added_insts_new_block, EVERY_DEF]
QED

Theorem emit_avoids_operand_get[simp]:
  emit_avoids_operand v (K T) comp_get
Proof
  simp[emit_avoids_operand_def, comp_get_def, ci_mono_refl, added_insts_def]
QED

Theorem emit_avoids_operand_bind_rule[local]:
  emit_avoids_operand v P m ==>
  ((!x. P x ==> emit_avoids_operand v Q (k x)) ==>
   emit_avoids_operand v Q (comp_bind m k))
Proof
  metis_tac[emit_avoids_operand_bind]
QED

fun avoid_bind th =
  SIMP_RULE (srw_ss()) [AND_IMP_INTRO]
    (DISCH_ALL (MATCH_MP emit_avoids_operand_bind_rule
      (UNDISCH_ALL (SPEC_ALL (UNDISCH_ALL (SPEC_ALL th))))));

val avoid_emit_binds = map avoid_bind
  [emit_avoids_operand_emit_op, emit_avoids_operand_fresh_var,
   emit_avoids_operand_fresh_label, emit_avoids_operand_get,
   emit_avoids_operand_new_block, emit_avoids_operand_emit_void,
   emit_avoids_operand_emit_inst];

fun avoid_emit_tac extra =
  rpt (FIRST [CHANGED_TAC (simp[LET_THM, comp_bind_assoc, fragFuelTheory.comp_bind_return,
                                 Once comp_ignore_bind_def] >>
                                 simp extra),
              FIRST (map irule (extra @ avoid_emit_binds)),
              irule emit_avoids_operand_return,
              gen_tac, disch_tac, conj_tac, IF_CASES_TAC] >> BETA_TAC);

Theorem emit_avoids_operand_copy_memory[simp]:
  dst <> Var v /\ src <> Var v ==>
  emit_avoids_operand v (K T) (compile_copy_memory dst src nbytes)
Proof
  Cases_on `nbytes` >> simp[compile_copy_memory_def]
QED

Theorem emit_avoids_operand_copy_memory_dynamic[simp]:
  dst <> Var v /\ src <> Var v /\ len <> Var v ==>
  emit_avoids_operand v (K T) (compile_copy_memory_dynamic dst src len)
Proof
  simp[compile_copy_memory_dynamic_def]
QED

Theorem emit_avoids_operand_offset[simp]:
  dst <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_with_byte_offset dst off)
Proof
  simp[compile_with_byte_offset_def] >> rw[]
QED

Theorem emit_avoids_operand_store_bytestring[simp]:
  dst <> Var v /\ src <> Var v ==>
  emit_avoids_operand v (K T) (compile_store_bytestring src dst)
Proof
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def] >>
  avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_weaken:
  emit_avoids_operand v P m /\ (!x. P x ==> Q x) ==>
  emit_avoids_operand v Q m
Proof
  simp[emit_avoids_operand_def] >> metis_tac[]
QED

Theorem emit_avoids_operand_fresh_vars[simp]:
  emit_avoids_operand v (EVERY (\x. x <> v)) (fresh_vars n)
Proof
  Induct_on `n` >> simp[fresh_vars_def] >>
  irule (avoid_bind emit_avoids_operand_fresh_var) >>
  rpt strip_tac >> BETA_TAC >> irule emit_avoids_operand_bind >>
  qexists_tac `EVERY (\x. x <> v)` >> simp[]
QED

Theorem emit_avoids_operand_multi[simp]:
  ~MEM (Var v) ops ==>
  emit_avoids_operand v (\args. ~MEM (Var v) args) (emit_multi_op opc ops n)
Proof
  simp[emit_multi_op_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_fresh_vars] >>
  fs[EVERY_MEM, MEM_MAP] >> metis_tac[]
QED

Theorem emit_avoids_operand_ptr_load[simp]:
  addr <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_ptr_load ctor imm loc addr)
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def] >>
  avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_ptr_store[simp]:
  addr <> Var v /\ data <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (K T) (compile_ptr_store ctor imm loc addr data)
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def] >>
  avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_begin_loop[simp]:
  count_op <> Var v ==>
  emit_avoids_operand v (\info. FST info <> v) (begin_slot_loop prefix count_op)
Proof
  simp[begin_slot_loop_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_end_loop[simp]:
  FST info <> v ==>
  emit_avoids_operand v (K T) (end_slot_loop info)
Proof
  PairCases_on `info` >> simp[end_slot_loop_def] >> avoid_emit_tac [] >> fs[]
QED

Triviality emit_avoids_operand_word_loop_offset:
  addr <> Var v /\ counter <> v ==>
  emit_avoids_operand v (\op. op <> Var v)
    (if scale = 1 then emit_op ADD [addr; Var counter]
     else comp_bind (emit_op MUL [Var counter; Lit (n2w scale)])
            (\off. emit_op ADD [addr; off]))
Proof
  strip_tac >> IF_CASES_TAC >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_word_loop[simp]:
  src <> Var v /\ dst <> Var v /\ count_op <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (K T)
    (compile_word_copy_loop_base src dst count_op load_loc store_loc ctor imm)
Proof
  simp[compile_word_copy_loop_base_def, LET_THM] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_word_loop_offset, emit_avoids_operand_ptr_load,
     emit_avoids_operand_ptr_store]) >> fs[]
QED

fun avoid_typed_copy_tac (asl,w) =
  let val copy_rules =
    mapfilter (avoid_bind o SPEC_ALL) (map ASSUME asl)
  in
    (avoid_emit_tac (map avoid_bind [emit_avoids_operand_offset] @ copy_rules) >>
     fs[]) (asl,w)
  end;

Theorem emit_avoids_operand_typed_copy:
  (!ce dst dty src sty. dst <> Var v /\ src <> Var v ==>
     emit_avoids_operand v (K T) (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dtys stys doff soff. dst <> Var v /\ src <> Var v ==>
     emit_avoids_operand v (K T) (compile_typed_copy_fields ce dst src dtys stys doff soff)) /\
  (!ce dst dty src sty n. dst <> Var v /\ src <> Var v ==>
     emit_avoids_operand v (K T) (compile_copy_sarray_typed ce dst dty src sty n)) /\
  (!ce dst dty cap src sty. dst <> Var v /\ src <> Var v ==>
     emit_avoids_operand v (K T) (compile_copy_dynarray_typed ce dst dty cap src sty)) /\
  (!ce dst src dfs sfs doff soff. dst <> Var v /\ src <> Var v ==>
     emit_avoids_operand v (K T) (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      Cases_on `is_word_type dty`
      >- (simp[Once compile_store_memory_typed_def] >> avoid_emit_tac [] >> fs[]) >>
      Cases_on `is_bytestring_type dty /\ is_bytestring_type sty`
      >- simp[Once compile_store_memory_typed_def] >>
      Cases_on `acyclic_struct_metadata ce.ce_struct_fields`
      >- (Cases_on `dty` >> Cases_on `sty` >>
          TRY (rename1 `emit_avoids_operand _ _
                  (compile_store_memory_typed _ _ (ArrayT _ bd) _ (ArrayT _ bs))` >>
               Cases_on `bd` >> Cases_on `bs`) >>
          gvs[] >> simp[Once compile_store_memory_typed_def] >> fs[]) >>
      simp[Once compile_store_memory_typed_def])
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- (rpt gen_tac >> ntac 2 strip_tac >>
      simp[Once compile_store_memory_typed_def] >> avoid_typed_copy_tac)
  >- (rpt gen_tac >> ntac 2 strip_tac >> simp[Once compile_store_memory_typed_def] >>
      IF_CASES_TAC >> fs[] >> avoid_typed_copy_tac)
  >- (rpt gen_tac >> ntac 2 strip_tac >> simp[Once compile_store_memory_typed_def] >>
      avoid_typed_copy_tac)
  >- simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> ntac 2 strip_tac >>
  simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[]
  >- avoid_typed_copy_tac >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >>
  avoid_typed_copy_tac
QED

Theorem emit_avoids_operand_lit_offset[simp]:
  addr <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_lit_byte_offset addr off)
Proof
  Cases_on `addr` >> simp[compile_lit_byte_offset_def] >> rw[]
QED

Theorem emit_avoids_operand_bytestring_count[simp]:
  src <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_bytestring_word_count src)
Proof
  simp[compile_bytestring_word_count_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_memory_to_slots[simp]:
  src <> Var v /\ slot <> Var v ==>
  emit_avoids_operand v (K T) (compile_memory_to_storage src slot n) /\
  emit_avoids_operand v (K T) (compile_memory_to_transient src slot n)
Proof
  simp[compile_memory_to_storage_def, compile_memory_to_transient_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  rpt strip_tac >> IF_CASES_TAC >> fs[]
QED

fun avoid_slot_copy_tac (asl,w) =
  let val binds = map avoid_bind [emit_avoids_operand_lit_offset,
    emit_avoids_operand_begin_loop, emit_avoids_operand_bytestring_count,
    emit_avoids_operand_word_loop] @ map avoid_bind (CONJUNCTS
      (UNDISCH emit_avoids_operand_memory_to_slots))
  in
    (avoid_emit_tac (binds @ mapfilter (avoid_bind o SPEC_ALL) (map ASSUME asl)) >>
     fs[compile_word_copy_loop_op_def] >> metis_tac[]) (asl,w)
  end;

Theorem emit_avoids_operand_slot_copy:
  (!ce src slot ty t. src <> Var v /\ slot <> Var v ==>
     emit_avoids_operand v (K T) (compile_store_slots ce src slot ty t)) /\
  (!ce src slot ms off so t. src <> Var v /\ slot <> Var v ==>
     emit_avoids_operand v (K T) (compile_store_slots_members ce src slot ms off so t)) /\
  (!ce src slot elem count_op t. src <> Var v /\ slot <> Var v /\ count_op <> Var v ==>
     emit_avoids_operand v (K T) (compile_copy_elements_to_slots ce src slot elem count_op t))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> ntac 2 strip_tac >> Cases_on `ty` >>
      TRY (rename1 `emit_avoids_operand _ _ (compile_store_slots _ _ _ (ArrayT _ bd) _)` >>
           Cases_on `bd`) >>
      simp[Once compile_store_slots_def, compile_word_copy_loop_op_def] >>
      avoid_slot_copy_tac)
  >- simp[Once compile_store_slots_def]
  >- (rpt gen_tac >> ntac 2 strip_tac >>
      simp[Once compile_store_slots_def] >> avoid_slot_copy_tac) >>
  rpt gen_tac >> ntac 2 strip_tac >>
  simp[Once compile_store_slots_def] >> avoid_slot_copy_tac
QED

Theorem emit_avoids_operand_alloc_dynamic[simp]:
  len <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_alloc_dynamic len)
Proof
  simp[compile_alloc_dynamic_def]
QED

Theorem emit_avoids_operand_stage_extend_source[simp]:
  src <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (stage_extend_source ce src src_ty elem_ty)
Proof
  simp[stage_extend_source_def] >>
  avoid_emit_tac
    (map avoid_bind [emit_avoids_operand_alloc_dynamic,
       emit_avoids_operand_copy_memory_dynamic, emit_avoids_operand_begin_loop,
       emit_avoids_operand_end_loop, cj 1 emit_avoids_operand_typed_copy]) >>
  fs[]
QED

Theorem emit_avoids_operand_alloc_buffer[simp]:
  emit_avoids_operand v (\buf. buf.buf_operand <> Var v) (compile_alloc_buffer len)
Proof
  simp[compile_alloc_buffer_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_imm_load[simp]:
  addr <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_imm_load_word ctor imm addr)
Proof
  Cases_on `ctor` >> Cases_on `imm` >> simp[compile_imm_load_word_def] >>
  avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_imm_copy[simp]:
  !off. src <> Var v /\ dst <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (K T) (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct_on `n` >> simp[compile_imm_copy_to_memory_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_lit_offset, emit_avoids_operand_imm_load]) >> fs[]
QED

Theorem emit_avoids_operand_slots_to_memory[simp]:
  src <> Var v /\ dst <> Var v ==>
  emit_avoids_operand v (K T) (compile_storage_to_memory src dst n) /\
  emit_avoids_operand v (K T) (compile_transient_to_memory src dst n)
Proof
  simp[compile_storage_to_memory_def, compile_transient_to_memory_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  rpt strip_tac >> IF_CASES_TAC >> fs[]
QED

Theorem emit_avoids_operand_ensure_memory[simp]:
  addr <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (\op. op <> Var v)
    (compile_ensure_in_memory addr loc len n ctor imm)
Proof
  Cases_on `loc` >> simp[compile_ensure_in_memory_def] >>
  avoid_emit_tac
    (map avoid_bind ([emit_avoids_operand_alloc_buffer, emit_avoids_operand_imm_copy] @
     CONJUNCTS (UNDISCH emit_avoids_operand_slots_to_memory))) >> fs[]
QED

Theorem emit_avoids_operand_unwrap[simp]:
  vv_operand vv <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) ==>
  emit_avoids_operand v (\op. op <> Var v) (unwrap_value ce vv)
Proof
  Cases_on `vv` >> simp[unwrap_value_def, vv_operand_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  rename1 `p.ptr_operand <> Var v` >> Cases_on `p.ptr_location` >> simp[]
QED

Theorem emit_avoids_operand_extend_array:
  dst <> Var v /\ vv_operand vv <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) ==>
  emit_avoids_operand v (K T) (compile_extend_array ce dst loc elem cap src_ty vv)
Proof
  Cases_on `loc` >> simp[compile_extend_array_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_unwrap, emit_avoids_operand_stage_extend_source,
     emit_avoids_operand_ptr_load, emit_avoids_operand_ptr_store,
     cj 3 emit_avoids_operand_slot_copy, emit_avoids_operand_copy_memory_dynamic,
     emit_avoids_operand_word_loop]) >> fs[]
QED

Definition vv_avoids_operand_def:
  vv_avoids_operand v vv <=>
    vv_operand vv <> Var v /\ ~MEM (Var v) (vv_refs vv)
End

Theorem vv_avoids_operand_forms[simp]:
  (vv_avoids_operand v (StackValue ty op) <=> op <> Var v) /\
  (vv_avoids_operand v (LocatedValue ty (mk_ptr op loc)) <=> op <> Var v) /\
  (vv_avoids_operand v (LocatedValue ty (base_ptr buf)) <=> buf.buf_operand <> Var v) /\
  (vv_avoids_operand v (vv_with_type ty vv) <=> vv_avoids_operand v vv)
Proof
  Cases_on `vv` >>
  simp[vv_avoids_operand_def, vv_operand_def, vv_refs_def, mk_ptr_def, base_ptr_def,
       vv_with_type_def]
QED

Theorem vv_avoids_operand_refs[simp]:
  vv_avoids_operand v (LocatedValue ty ((mk_ptr op loc) with ptr_refs := refs)) <=>
  op <> Var v /\ ~MEM (Var v) refs
Proof
  simp[vv_avoids_operand_def, vv_operand_def, vv_refs_def, mk_ptr_def]
QED

Definition cenv_avoids_operand_def:
  cenv_avoids_operand v ce <=>
    (!id n. FLOOKUP ce.ce_vars id <> SOME (PtrVar (Var v) n)) /\
    (!id n. FLOOKUP ce.ce_module_vars id <> SOME (PtrVar (Var v) n)) /\
    (!n. ce.ce_return_buf <> SOME (PtrVar (Var v) n)) /\
    (!n. ce.ce_return_pc <> SOME (PtrVar (Var v) n)) /\
    ce.ce_imm_alloca <> SOME (Var v)
End

Theorem cenv_avoids_operand_imm[simp]:
  cenv_avoids_operand v ce ==> ce.ce_imm_alloca <> SOME (Var v)
Proof
  simp[cenv_avoids_operand_def]
QED

Triviality vv_avoids_operand_operand_ok[simp]:
  vv_avoids_operand v vv ==> vv_operand vv <> Var v
Proof
  simp[vv_avoids_operand_def]
QED

Triviality cenv_avoids_operand_local_ptr:
  cenv_avoids_operand v ce /\ FLOOKUP ce.ce_vars id = SOME (PtrVar addr n) ==>
  addr <> Var v
Proof
  simp[cenv_avoids_operand_def] >> metis_tac[]
QED

Theorem emit_avoids_operand_lower_value:
  cenv_avoids_operand v ce /\ emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e) ==>
  emit_avoids_operand v (\op. op <> Var v) (lower_value cfn ce ty e)
Proof
  strip_tac >> simp[lower_value_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >>
  fs[vv_avoids_operand_def, cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_name[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_name_vv ce ty id)
Proof
  simp[cenv_avoids_operand_def, compile_name_vv_def, AllCaseEqs()] >>
  Cases_on `FLOOKUP ce.ce_vars id` >> simp[]
  >- avoid_emit_tac [] >>
  Cases_on `x` >> simp[] >> rpt strip_tac >> avoid_emit_tac [] >> fs[] >> metis_tac[]
QED

Theorem emit_avoids_operand_env_var[simp]:
  emit_avoids_operand v (\op. op <> Var v) (compile_env_var envvar)
Proof
  Cases_on `envvar` >> simp[compile_env_var_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_store_chunks:
  !buf chunks off. buf <> Var v ==>
    emit_avoids_operand v (K T) (compile_store_byte_chunks buf chunks off)
Proof
  ho_match_mp_tac compile_store_byte_chunks_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
  simp[Once compile_store_byte_chunks_def] >>
  avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_bytelike[simp]:
  emit_avoids_operand v (\buf. buf.buf_operand <> Var v)
    (compile_bytelike_literal bs len)
Proof
  simp[compile_bytelike_literal_def] >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_alloc_buffer,
                                 emit_avoids_operand_store_chunks]) >> fs[]
QED

Theorem emit_avoids_operand_literal[simp]:
  emit_avoids_operand v (vv_avoids_operand v) (compile_literal_vv ty lit)
Proof
  Cases_on `lit` >> Cases_on `ty` >>
  TRY (rename1 `compile_literal_vv _ (BoolL b)` >> Cases_on `b`) >>
  simp[compile_literal_vv_def, AllCaseEqs()] >>
  rpt (CHANGED_TAC (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_bytelike] >> fs[]
QED

Theorem emit_avoids_operand_multi_vvs:
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (EVERY (vv_avoids_operand v)) (compile_multi_vvs cfn ce es)
Proof
  strip_tac >> Induct_on `es` >> simp[compile_multi_vvs_def] >>
  rpt gen_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >>
  simp[] >> rpt strip_tac >> BETA_TAC >>
  irule emit_avoids_operand_bind >> qexists_tac `EVERY (vv_avoids_operand v)` >> simp[]
QED

Theorem emit_avoids_operand_neg[simp]:
  arg <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_neg arg ty)
Proof
  Cases_on `type_bounds ty` >> simp[compile_neg_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_cmp[simp]:
  x <> Var v /\ y <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_compare bop x y ty)
Proof
  Cases_on `bop` >> simp[compile_compare_def] >>
  Cases_on `is_uint256 ty` >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_clamp[simp]:
  x <> Var v ==>
  emit_avoids_operand v (K T) (compile_clamp x ty)
Proof
  Cases_on `type_bounds ty` >> Cases_on `is_signed_type ty` >>
  simp[compile_clamp_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_clamp_result[simp]:
  x <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (clamp_and_return x ty)
Proof
  simp[clamp_and_return_def] >> avoid_emit_tac [avoid_bind emit_avoids_operand_clamp] >> fs[]
QED

Triviality emit_avoids_operand_mul_overflow_check:
  x <> Var v /\ y <> Var v /\ z <> Var v ==>
  emit_avoids_operand v (K T) (compile_mul_overflow_check x y z signed bits)
Proof
  simp[compile_mul_overflow_check_def] >> avoid_emit_tac [] >> fs[]
QED

Triviality emit_avoids_operand_safe_arithmetic:
  x <> Var v /\ y <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_add x y ty) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_sub x y ty) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_mul x y ty) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_div x y ty) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_decimal_div x y divisor ty) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_mod x y ty)
Proof
  simp[compile_safe_add_def, compile_safe_sub_def, compile_safe_mul_def,
       compile_safe_div_def, compile_safe_decimal_div_def, compile_safe_mod_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_clamp, emit_avoids_operand_mul_overflow_check]) >> fs[]
QED

Triviality emit_avoids_operand_safe_pow:
  x <> Var v /\ y <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_safe_pow x y ty base_lit exponent_lit)
Proof
  Cases_on `base_lit` >> Cases_on `exponent_lit` >> simp[compile_safe_pow_def] >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_clamp, emit_avoids_operand_clamp_result]) >>
  fs[]
QED

Triviality emit_avoids_operand_truncate:
  x <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (wrap_truncate x ty)
Proof
  simp[wrap_truncate_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_binop[simp]:
  x <> Var v /\ y <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_binop op x y ty base_lit exponent_lit)
Proof
  Cases_on `op` >> simp[compile_binop_def, builtinSimpleTheory.compile_select_def] >>
  avoid_emit_tac (map avoid_bind (CONJUNCTS (UNDISCH emit_avoids_operand_safe_arithmetic)) @
    [emit_avoids_operand_safe_arithmetic, emit_avoids_operand_safe_pow, emit_avoids_operand_truncate]) >>
  fs[]
QED

Theorem emit_avoids_operand_wrap_result[simp]:
  (emit_avoids_operand v (vv_avoids_operand v) (\s. as_stack_val ty (m s)) <=>
   emit_avoids_operand v (\op. op <> Var v) m) /\
  (emit_avoids_operand v (vv_avoids_operand v) (\s. as_ptr_val ty loc (m s)) <=>
   emit_avoids_operand v (\op. op <> Var v) m)
Proof
  simp[emit_avoids_operand_def] >>
  conj_tac >> eq_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `not_fresh_at s v` >> first_x_assum (qspec_then `s` mp_tac) >>
  Cases_on `m s` >> gvs[as_stack_val_def, as_ptr_val_def]
QED

Theorem emit_avoids_operand_store_memory[simp]:
  src <> Var v /\ dst <> Var v ==>
  emit_avoids_operand v (K T) (compile_store_memory ce src dst dst_ty src_ty)
Proof
  simp[compile_store_memory_def] >> avoid_emit_tac [emit_avoids_operand_typed_copy] >>
  fs[]
QED

Theorem emit_avoids_operand_materialize[simp]:
  vv_avoids_operand v vv /\ cenv_avoids_operand v ce ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_materialize_vv ce ty vv)
Proof
  simp[vv_avoids_operand_def, cenv_avoids_operand_def, compile_materialize_vv_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_alloc_buffer, emit_avoids_operand_unwrap,
     emit_avoids_operand_store_memory]) >> fs[]
QED

Theorem emit_avoids_operand_snapshot[simp]:
  vv_avoids_operand v vv /\ cenv_avoids_operand v ce ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_snapshot_vv ce copy vv)
Proof
  simp[compile_snapshot_vv_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_unwrap, emit_avoids_operand_materialize]) >>
  fs[vv_avoids_operand_def, cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_array_subscript:
  arr <> Var v /\ idx <> Var v /\
  emit_avoids_operand v (\op. op <> Var v) (loader arr) ==>
  emit_avoids_operand v (\op. op <> Var v)
    (compile_array_subscript arr idx dyn static_count scale sz signed_idx loader)
Proof
  strip_tac >> Cases_on `dyn` >> Cases_on `signed_idx` >>
  simp[compile_array_subscript_def] >>
  first_x_assum (fn th => assume_tac th >> avoid_emit_tac [avoid_bind th]) >>
  fs[]
QED

Theorem emit_avoids_operand_subscript_addr[simp]:
  addr <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_tuple_subscript addr off) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_bytestring_hash addr) /\
  (key <> Var v ==>
   emit_avoids_operand v (\op. op <> Var v) (compile_mapping_subscript addr key))
Proof
  simp[compile_tuple_subscript_def, compile_bytestring_hash_def,
       compile_mapping_subscript_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer] >> fs[]
QED

Theorem emit_avoids_operand_mapping_key:
  cenv_avoids_operand v ce /\ emit_avoids_operand v (vv_avoids_operand v)
    (cfn ce (expr_type e) e) ==>
  emit_avoids_operand v (\op. op <> Var v) (lower_mapping_key cfn ce kt e)
Proof
  strip_tac >> Cases_on `is_bytestring_type kt` >>
  Cases_on `bytestring_literal_hash e` >>
  simp[lower_mapping_key_def, emit_avoids_operand_lower_value] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_lower_value]
QED

Theorem emit_avoids_operand_attribute:
  emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e) ==>
  emit_avoids_operand v (vv_avoids_operand v)
    (compile_attribute cfn ce ret_ty ty e field_name)
Proof
  strip_tac >> simp[compile_attribute_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >> simp[] >>
  rpt strip_tac >> simp[LET_THM] >>
  avoid_emit_tac [] >> fs[vv_avoids_operand_def]
QED

Theorem emit_avoids_operand_subscript:
  cenv_avoids_operand v ce /\
  (!ty ex. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty ex)) ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_subscript cfn ce rt ty base_e idx_e)
Proof
  strip_tac >> simp[compile_subscript_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >> simp[] >>
  rpt strip_tac >> BETA_TAC >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >>
  simp[emit_avoids_operand_cond] >>
  rpt strip_tac >> BETA_TAC >>
  Cases_on `place_type ce base_e` >> simp[LET_THM]
  >- (avoid_emit_tac [avoid_bind emit_avoids_operand_mapping_key,
                       avoid_bind (cj 3 emit_avoids_operand_subscript_addr)] >>
      fs[vv_avoids_operand_def]) >>
  rename1 `place_type ce base_e = ValPT bty` >> Cases_on `bty` >>
  simp[LET_THM] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_lower_value] >>
  rpt strip_tac >> BETA_TAC >> fs[vv_avoids_operand_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[MEM_APPEND, COND_RAND, COND_RATOR] >>
  irule emit_avoids_operand_array_subscript >> fs[cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_multi_exprs:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (EVERY (\op. op <> Var v)) (compile_multi_exprs cfn ce es)
Proof
  strip_tac >> Induct_on `es` >> simp[compile_multi_exprs_def, LET_THM] >>
  gen_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_lower_value] >> rpt strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `EVERY (\op. op <> Var v)` >> simp[]
QED

Theorem emit_avoids_operand_make_tuple:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !es tys dst off. dst <> Var v ==>
    emit_avoids_operand v (\op. op <> Var v) (compile_make_tuple cfn ce es tys dst off)
Proof
  strip_tac >> Induct >> simp[compile_make_tuple_def] >> rpt gen_tac >>
  Cases_on `tys` >> simp[compile_make_tuple_def, LET_THM] >> strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >> simp[] >>
  rpt strip_tac >> BETA_TAC >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_unwrap, emit_avoids_operand_store_memory]) >>
  fs[vv_avoids_operand_def, cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_make_array:
  cenv_avoids_operand v ce /\ dst <> Var v /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_make_array cfn ce es ty sz len_word dst)
Proof
  strip_tac >>
  `!xs idx. emit_avoids_operand v (\op. op <> Var v)
    (compile_make_array_elems cfn ce xs ty sz len_word dst idx)` suffices_by
    (strip_tac >> Cases_on `len_word` >> simp[compile_make_array_def] >>
     avoid_emit_tac [] >> fs[]) >>
  Induct >> simp[compile_make_array_elems_def, LET_THM] >> rpt strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >> simp[] >>
  rpt strip_tac >> BETA_TAC >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_unwrap, emit_avoids_operand_store_memory]) >>
  fs[vv_avoids_operand_def, cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_make_struct:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !fields dst off. dst <> Var v ==>
    emit_avoids_operand v (\op. op <> Var v) (compile_struct_lit cfn ce ty fields dst off)
Proof
  strip_tac >> Induct >> simp[compile_struct_lit_def] >> rpt gen_tac >>
  PairCases_on `h` >> simp[compile_struct_lit_def, LET_THM] >> strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `vv_avoids_operand v` >> simp[] >>
  rpt strip_tac >> BETA_TAC >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_unwrap, emit_avoids_operand_store_memory]) >>
  fs[vv_avoids_operand_def, cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_ifexp_arm:
  vv_avoids_operand v vv /\ cenv_avoids_operand v ce ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_ifexp_arm ce ty aty vv)
Proof
  simp[compile_ifexp_arm_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_alloc_buffer, emit_avoids_operand_unwrap,
     emit_avoids_operand_store_memory]) >>
  fs[vv_avoids_operand_def, cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_merge_else:
  !lhs rhs. EVERY (\op. op <> Var v) rhs ==>
    emit_avoids_operand v (EVERY (\out. out <> SOME v)) (merge_else_edge lhs rhs)
Proof
  Induct >> gen_tac >> Cases_on `rhs` >> simp[merge_else_edge_def] >>
  rpt strip_tac >> rename1 `if a = b then _ else _` >>
  Cases_on `a = b` >> simp[fragFuelTheory.comp_bind_return, comp_bind_assoc] >>
  avoid_emit_tac [] >>
  irule emit_avoids_operand_bind >> qexists_tac `EVERY (\out. out <> SOME v)` >> simp[]
QED

Theorem emit_avoids_operand_merge_then:
  !vars args. EVERY (\op. op <> Var v) args ==>
    emit_avoids_operand v (K T) (merge_then_edge vars args)
Proof
  Induct >> gen_tac >> Cases_on `args` >> simp[merge_then_edge_def] >>
  rename1 `merge_then_edge (opt::vars) (a::args)` >> Cases_on `opt` >>
  simp[merge_then_edge_def] >> avoid_emit_tac [] >> fs[]
QED

Theorem merged_refs_avoid_operand:
  !vs refs. EVERY (\op. op <> Var v) refs /\ EVERY (\out. out <> SOME v) vs ==>
    EVERY (\op. op <> Var v) (merged_refs refs vs)
Proof
  Induct >> gen_tac >> Cases_on `refs` >> simp[merged_refs_def] >>
  rename1 `out <> SOME v` >> Cases_on `out` >> fs[merged_refs_def]
QED

Theorem ifexp_refs_avoid_operand:
  vv_avoids_operand v vv ==>
  EVERY (\op. op <> Var v) (pad_refs (Lit 0w) n (ifexp_arm_refs ce ty aty vv))
Proof
  simp[vv_avoids_operand_def, pad_refs_def, ifexp_arm_refs_def, memory_refs_def,
       EVERY_APPEND, EVERY_MEM, MEM_REPLICATE] >> rw[]
QED

Theorem emit_avoids_operand_bool_chain:
  cenv_avoids_operand v ce /\
  (!e. MEM e es ==> emit_avoids_operand v (vv_avoids_operand v)
    (cfn ce (BaseT BoolT) e)) ==>
  emit_avoids_operand v (K T) (compile_bool_chain_ops cfn ce is_and result exit_lbl es)
Proof
  Cases_on `is_and` >> Induct_on `es` >> simp[compile_bool_chain_ops_def] >>
  rpt gen_tac >> Cases_on `es` >> simp[compile_bool_chain_ops_def] >>
  rpt strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_lower_value, comp_bind_assoc] >>
  avoid_emit_tac [] >> fs[] >> first_x_assum irule >> metis_tac[]
QED

Theorem emit_avoids_operand_ifexp:
  cenv_avoids_operand v ce /\
  emit_avoids_operand v (vv_avoids_operand v) (cfn ce (BaseT BoolT) cond) /\
  emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty yes) /\
  emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty no) ==>
  emit_avoids_operand v (vv_avoids_operand v)
    (compile_expr_body cfn bfn tfn ce ty (IfExp t cond yes no))
Proof
  strip_tac >>
  `emit_avoids_operand v (\op. op <> Var v) (lower_value cfn ce (BaseT BoolT) cond)` by
    simp[emit_avoids_operand_lower_value] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, expr_type_def, LET_THM, state_pair_let_bind] >>
  Cases_on `is_word_type t` >> simp[SF ETA_ss, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
  (fn (asl,w) =>
    avoid_emit_tac (map avoid_bind
      [emit_avoids_operand_ifexp_arm, emit_avoids_operand_merge_else,
       emit_avoids_operand_merge_then] @ mapfilter avoid_bind (map ASSUME asl))
    (asl,w)) >>
  fs[ifexp_refs_avoid_operand, emit_avoids_operand_def, ci_mono_refl, added_insts_def] >>
  rpt strip_tac >> qmatch_asmsub_abbrev_tac `merged_refs refs vs` >>
  `EVERY (\op. op <> Var v) refs` by
    simp[Abbr `refs`, ifexp_refs_avoid_operand] >>
  drule_all merged_refs_avoid_operand >> fs[EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF]
QED

Overload target_ancestors_avoid =
  ``\v. EVERY (\(base,index,loc). base <> Var v /\ index <> Var v)``

Overload target_reference_avoids =
  ``\v (result,ancestors). FST result <> Var v /\ target_ancestors_avoid v ancestors``

Theorem emit_avoids_operand_target_reference:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !bt. emit_avoids_operand v (target_reference_avoids v)
    (compile_target_reference cfn ce bt)
Proof
  strip_tac >> ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  simp[compile_target_reference_def, LET_THM] >> rpt conj_tac
  >- (gen_tac >> rename1 `FLOOKUP ce.ce_vars id` >> Cases_on `FLOOKUP ce.ce_vars id` >>
      simp[] >> rename1 `FLOOKUP ce.ce_vars id = SOME loc` >>
      Cases_on `loc` >> fs[cenv_avoids_operand_def] >>
      irule emit_avoids_operand_return >> simp[] >> metis_tac[])
  >- (gen_tac >> rename1 `FLOOKUP ce.ce_module_vars id` >>
      Cases_on `FLOOKUP ce.ce_module_vars id` >>
      simp[] >> rename1 `FLOOKUP ce.ce_module_vars id = SOME loc` >>
      Cases_on `loc` >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `target_reference_avoids v` >>
  simp[] >> gen_tac >> PairCases_on `x` >>
  simp[LET_THM] >> strip_tac >>
  Cases_on `x2` >> simp[] >>
  rpt (CHANGED_TAC (BasicProvers.CASE_TAC >> simp[])) >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_lower_value, emit_avoids_operand_mapping_key,
     cj 1 emit_avoids_operand_subscript_addr, cj 3 emit_avoids_operand_subscript_addr]) >>
  fs[] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_lower_value] >>
  rpt strip_tac >> BETA_TAC >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[EVERY_APPEND] >>
  irule emit_avoids_operand_array_subscript >> fs[cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_get_target:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (\res. FST res <> Var v) (compile_get_target_ptr cfn ce bt)
Proof
  strip_tac >> simp[compile_get_target_ptr_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `target_reference_avoids v` >>
  simp[emit_avoids_operand_target_reference, pairTheory.ELIM_UNCURRY]
QED

Theorem emit_avoids_operand_recheck_target:
  cenv_avoids_operand v ce ==>
  !as. target_ancestors_avoid v as ==>
    emit_avoids_operand v (K T) (compile_recheck_target ce as)
Proof
  strip_tac >> Induct >> simp[compile_recheck_target_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_recheck_target_def] >>
  strip_tac >> avoid_emit_tac [avoid_bind emit_avoids_operand_ptr_load] >>
  fs[cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_simple_builtins[simp]:
  (x <> Var v ==> emit_avoids_operand v (\op. op <> Var v)
    (compile_invert x ty ce)) /\
  (x <> Var v ==> emit_avoids_operand v (\op. op <> Var v)
    (builtinSimple$compile_builtin_abs x)) /\
  emit_avoids_operand v (\op. op <> Var v) builtinSimple$compile_builtin_calldatasize /\
  (x <> Var v /\ imm <> SOME (Var v) ==> emit_avoids_operand v (\op. op <> Var v)
    (builtinSimple$compile_builtin_len ctor imm x loc))
Proof
  Cases_on `ty` >>
  simp[compile_invert_def, builtinSimpleTheory.compile_builtin_abs_def,
       builtinSimpleTheory.compile_builtin_calldatasize_def,
       builtinSimpleTheory.compile_builtin_len_def, builtinSimpleTheory.compile_select_def] >>
  avoid_emit_tac []
QED

Theorem emit_avoids_operand_modular[simp]:
  (x <> Var v /\ y <> Var v /\ z <> Var v ==>
    emit_avoids_operand v (\op. op <> Var v) (builtinMath$compile_addmod x y z) /\
    emit_avoids_operand v (\op. op <> Var v) (builtinMath$compile_mulmod x y z)) /\
  (x <> Var v /\ y <> Var v ==>
    emit_avoids_operand v (\op. op <> Var v) (builtinMath$compile_pow_mod256 x y))
Proof
  simp[builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
       builtinMathTheory.compile_pow_mod256_def] >>
  avoid_emit_tac []
QED

Theorem emit_avoids_operand_hashing[simp]:
  x <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_keccak256_word x) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_keccak256_bytes x) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_keccak256_bytesm x n) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_sha256_word x) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_sha256_bytes x) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_sha256_bytesm x n)
Proof
  simp[builtinHashingTheory.compile_keccak256_word_def,
       builtinHashingTheory.compile_keccak256_bytes_def,
       builtinHashingTheory.compile_keccak256_bytesm_def,
       builtinHashingTheory.compile_sha256_word_def,
       builtinHashingTheory.compile_sha256_bytes_def,
       builtinHashingTheory.compile_sha256_bytesm_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Theorem emit_avoids_operand_method_id[simp]:
  x <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_method_id_runtime ty x flag)
Proof
  strip_tac >>
  `emit_avoids_operand v (\op. op <> Var v) (builtinHashing$compile_method_id_hash ty x)` by
    (simp[oneline builtinHashingTheory.compile_method_id_hash_def] >>
     rpt (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  simp[builtinHashingTheory.compile_method_id_runtime_def] >>
  first_x_assum (fn th => assume_tac th >>
    avoid_emit_tac [avoid_bind th, avoid_bind emit_avoids_operand_alloc_buffer])
QED

Theorem emit_avoids_operand_acc:
  cenv_avoids_operand v ce /\
  emit_avoids_operand v (vv_avoids_operand v) (cfn ce (BaseT AddressT) e) ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_acc cfn ce e item)
Proof
  strip_tac >>
  `emit_avoids_operand v (\op. op <> Var v) (lower_value cfn ce (BaseT AddressT) e)` by
    simp[emit_avoids_operand_lower_value] >>
  Cases_on `item` >> Cases_on `is_self_addr e` >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_acc_def, state_pair_let_bind] >>
  simp[SF ETA_ss] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl)) (asl,w)) >>
  simp[emit_avoids_operand_def, ci_mono_refl, added_insts_def]
QED

Theorem emit_avoids_operand_modular_names[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_addmod_names ce rt aty a bty b mty m) /\
  emit_avoids_operand v (vv_avoids_operand v) (compile_mulmod_names ce rt aty a bty b mty m) /\
  emit_avoids_operand v (vv_avoids_operand v) (compile_powmod256_names ce rt aty a bty b)
Proof
  strip_tac >> rpt conj_tac >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_addmod_names_def, compile_mulmod_names_def,
       compile_powmod256_names_def, state_pair_let_bind] >>
  simp[SF ETA_ss] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_name, emit_avoids_operand_unwrap]) >>
  fs[SF ETA_ss, cenv_avoids_operand_def, vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_membership_eqs:
  !es. needle <> Var v /\ EVERY (\op. op <> Var v) es ==>
    emit_avoids_operand v (EVERY (\op. op <> Var v)) (emit_membership_eqs needle es)
Proof
  Induct >> simp[emit_membership_eqs_def] >> strip_tac >>
  avoid_emit_tac [] >>
  irule emit_avoids_operand_bind >> qexists_tac `EVERY (\op. op <> Var v)` >> simp[]
QED

Triviality emit_avoids_operand_membership_fold:
  !es acc. acc <> Var v /\ EVERY (\op. op <> Var v) es ==>
    emit_avoids_operand v (\op. op <> Var v) (fold_membership_or acc es) /\
    emit_avoids_operand v (\op. op <> Var v) (fold_membership_and acc es)
Proof
  Induct >> simp[fold_membership_or_def, fold_membership_and_def] >>
  rpt strip_tac >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_list_membership[simp]:
  needle <> Var v /\ EVERY (\op. op <> Var v) es ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_list_membership_in needle es) /\
  emit_avoids_operand v (\op. op <> Var v) (compile_list_membership_notin needle es)
Proof
  strip_tac >> simp[compile_list_membership_in_def, compile_list_membership_notin_def] >>
  conj_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `EVERY (\op. op <> Var v)` >>
  simp[emit_avoids_operand_membership_eqs] >> Cases >> simp[emit_avoids_operand_membership_fold] >>
  strip_tac >> avoid_emit_tac [emit_avoids_operand_membership_fold] >> fs[]
QED

Triviality emit_avoids_operand_membership_loop:
  needle <> Var v /\ arr <> Var v /\ len <> Var v /\
  (!op. op <> Var v ==> emit_avoids_operand v (\op. op <> Var v) (loader op)) ==>
  emit_avoids_operand v (\op. op <> Var v)
    (compile_array_membership_loop needle arr len sz off loader cap is_in)
Proof
  strip_tac >> Cases_on `cap` >> simp[compile_array_membership_loop_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl)) (asl,w)) >>
  fs[]
QED

Theorem emit_avoids_operand_var_membership:
  cenv_avoids_operand v ce /\ vv_avoids_operand v vv /\ needle <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_var_array_membership ce needle vv ty is_in)
Proof
  strip_tac >> simp[compile_var_array_membership_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_membership_loop, emit_avoids_operand_cond] >>
  Cases_on `ty` >> simp[] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  fs[cenv_avoids_operand_def, vv_avoids_operand_def] >>
  rpt strip_tac >> irule emit_avoids_operand_membership_loop >> simp[]
QED

Theorem emit_avoids_operand_concat:
  cenv_avoids_operand v ce /\ dst <> Var v /\ off <> Var v /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !es infos. emit_avoids_operand v (K T) (compile_concat cfn ce es dst infos off)
Proof
  strip_tac >> Induct >> simp[compile_concat_def] >>
  rpt gen_tac >> Cases_on `infos` >> simp[compile_concat_def] >>
  rename1 `compile_concat _ _ (_::_) _ (info::_) _` >> PairCases_on `info` >>
  Cases_on `info0` >> simp[compile_concat_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[emit_avoids_operand_lower_value] >>
  avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_numeric_builtins[simp]:
  x <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_blockhash x) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_blobhash x) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_ceil x divr) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_floor x divr) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_as_wei_value_int x n sg) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_as_wei_value_decimal x n divr)
Proof
  Cases_on `sg` >> Cases_on `n = 1` >>
  simp[builtinMiscTheory.compile_blockhash_def, builtinMiscTheory.compile_blobhash_def,
       builtinMiscTheory.compile_ceil_def, builtinMiscTheory.compile_floor_def,
       builtinMiscTheory.compile_as_wei_value_int_def,
       builtinMiscTheory.compile_as_wei_value_decimal_def,
       builtinSimpleTheory.compile_select_def] >>
  avoid_emit_tac []
QED

Theorem emit_avoids_operand_curve_builtins[simp]:
  (x <> Var v /\ y <> Var v /\ z <> Var v /\ w <> Var v ==>
   emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_ecrecover x y z w)) /\
  (x <> Var v /\ y <> Var v ==>
   emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_ecadd_points x y) /\
   emit_avoids_operand v (\op. op <> Var v) (builtinMisc$compile_ecmul_point x y))
Proof
  simp[builtinMiscTheory.compile_ecrecover_def, builtinMiscTheory.compile_ecadd_points_def,
       builtinMiscTheory.compile_ecmul_point_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Overload operand_pair_avoids =
  ``\v (x,y). x <> Var v /\ y <> Var v``

Triviality emit_avoids_operand_slice_bounds:
  off <> Var v /\ len <> Var v /\ available <> Var v ==>
  emit_avoids_operand v (K T) (builtinBytes$compile_assert_slice_bounds off len available)
Proof
  simp[builtinBytesTheory.compile_assert_slice_bounds_def] >>
  avoid_emit_tac []
QED

Triviality emit_avoids_operand_slice_out_buf:
  emit_avoids_operand v (operand_pair_avoids v) (builtinBytes$compile_slice_out_buf out_size)
Proof
  simp[builtinBytesTheory.compile_slice_out_buf_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Theorem emit_avoids_operand_bytestring_src[simp]:
  src <> Var v ==>
  emit_avoids_operand v (operand_pair_avoids v) (builtinBytes$compile_bytestring_src src)
Proof
  simp[builtinBytesTheory.compile_bytestring_src_def] >>
  avoid_emit_tac []
QED

Theorem emit_avoids_operand_slices[simp]:
  off <> Var v /\ len <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (builtinBytes$compile_slice_calldata off len n) /\
  emit_avoids_operand v (\op. op <> Var v) (builtinBytes$compile_slice_code off len n) /\
  (addr <> Var v ==> emit_avoids_operand v (\op. op <> Var v)
    (builtinBytes$compile_slice_extcode addr off len n)) /\
  (src <> Var v /\ available <> Var v ==> emit_avoids_operand v (\op. op <> Var v)
    (builtinBytes$compile_slice_data available src off len n))
Proof
  simp[builtinBytesTheory.compile_slice_calldata_def, builtinBytesTheory.compile_slice_code_def,
       builtinBytesTheory.compile_slice_extcode_def, builtinBytesTheory.compile_slice_data_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_slice_bounds, emit_avoids_operand_slice_out_buf,
     emit_avoids_operand_alloc_buffer]) >>
  rename1 `operand_pair_avoids v pair` >> PairCases_on `pair` >> fs[] >> avoid_emit_tac []
QED

Theorem emit_avoids_operand_extract32_load[simp]:
  available <> Var v /\ src <> Var v /\ off <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (builtinBytes$compile_extract32_load available src off)
Proof
  simp[builtinBytesTheory.compile_extract32_load_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_slice_bounds]
QED

Theorem emit_avoids_operand_zero_words[simp]:
  !n. dst <> Var v ==>
      emit_avoids_operand v (K T) (builtinSimple$compile_zero_words dst n)
Proof
  Induct >> simp[builtinSimpleTheory.compile_zero_words_def] >> strip_tac >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl)) (asl,w))
QED

Theorem emit_avoids_operand_empty_complex[simp]:
  emit_avoids_operand v (\buf. buf.buf_operand <> Var v)
    (builtinSimple$compile_builtin_empty_complex buf_size bytestring)
Proof
  simp[builtinSimpleTheory.compile_builtin_empty_complex_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer, avoid_bind emit_avoids_operand_zero_words]
QED

Theorem emit_avoids_operand_uint2str[simp]:
  op <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (builtinStrings$compile_uint2str op digits buf_size)
Proof
  simp[builtinStringsTheory.compile_uint2str_def] >> strip_tac >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Triviality emit_avoids_operand_convert_helpers:
  op <> Var v ==>
  emit_avoids_operand v (operand_pair_avoids v) (load_bytestring_as_word op opc) /\
  emit_avoids_operand v (\x. x <> Var v) (compile_int_clamp signed bits op) /\
  emit_avoids_operand v (\x. x <> Var v) (compile_bytestring_widen_copy dst_sz op src_sz)
Proof
  simp[load_bytestring_as_word_def, compile_int_clamp_def,
       compile_bytestring_widen_copy_def] >> strip_tac >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer, avoid_bind emit_avoids_operand_copy_memory]
QED

Theorem emit_avoids_operand_type_convert[simp]:
  op <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_type_convert op conv)
Proof
  Cases_on `conv` >> simp[compile_type_convert_def] >> strip_tac >>
  (let val rules = map DISCH_ALL (CONJUNCTS (UNDISCH emit_avoids_operand_convert_helpers))
   in avoid_emit_tac (map avoid_bind rules @ rules) end) >>
  rename1 `operand_pair_avoids v pair` >> PairCases_on `pair` >>
  fs[] >> avoid_emit_tac [] >> metis_tac[emit_avoids_operand_convert_helpers]
QED

Theorem emit_avoids_operand_clamp_basetype[simp]:
  op <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_clamp_basetype op ty)
Proof
  simp[oneline compile_clamp_basetype_def] >>
  strip_tac >> BasicProvers.every_case_tac >> simp[] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_abi_encode_static[simp]:
  dst <> Var v /\ src <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_static dst src) /\
  emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_static_info dst src info)
Proof
  Cases_on `info` >> simp[compile_abi_encode_static_def, compile_abi_encode_static_info_def] >>
  strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_abi_encode_dyn_static[simp]:
  dst <> Var v /\ src <> Var v /\ len <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v)
    (compile_abi_encode_dyn_static_loop dst src info asz msz len)
Proof
  simp[compile_abi_encode_dyn_static_loop_def] >> strip_tac >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer,
    avoid_bind (DISCH_ALL (cj 2 (UNDISCH emit_avoids_operand_abi_encode_static)))]
QED

Theorem emit_avoids_operand_abi_encode:
  (!dst cp ci dyn off dp. dst <> Var v /\ cp <> Var v /\ dp <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_child dst cp ci dyn off dp)) /\
  (!dst src info. dst <> Var v /\ src <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_to_buf dst src info)) /\
  (!dst src elems so ho dp. dst <> Var v /\ src <> Var v /\ dp <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v)
      (compile_abi_encode_complex_elems dst src elems so ho dp)) /\
  (!dst src ei asz msz len. dst <> Var v /\ src <> Var v /\ len <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_dyn_loop dst src ei asz msz len))
Proof
  ho_match_mp_tac compile_abi_encode_child_ind >> rpt strip_tac >>
  simp[Once compile_abi_encode_child_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer] >>
  fs[] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_alloc_buffer, emit_avoids_operand_abi_encode_dyn_static])
    (asl,w))
QED

Triviality emit_avoids_operand_abi_clamp[simp]:
  op <> Var v ==>
  emit_avoids_operand v (K T) (compile_abi_clamp_basetype op clamp)
Proof
  Cases_on `clamp` >>
  simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def, compile_abi_bytes_clamp_def] >>
  strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_abi_dec_addr[simp]:
  bop <> Var v /\ pos <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_abi_dec_addr bop pos)
Proof
  simp[compile_abi_dec_addr_def] >> strip_tac >> IF_CASES_TAC >> simp[]
QED

Triviality emit_avoids_operand_abi_range[simp]:
  lo <> Var v /\ upper <> Var v /\ hi <> Var v ==>
  emit_avoids_operand v (K T) (compile_abi_decode_range_check lo upper hi)
Proof
  simp[compile_abi_decode_range_check_def] >> strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_getelemptr_abi[simp]:
  src <> Var v /\ bop <> Var v /\ hi <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_getelemptr_abi src dyn off opc bop hi)
Proof
  simp[compile_getelemptr_abi_def] >> strip_tac >>
  Cases_on `hi = Lit 0w` >> simp[] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_abi_dec_addr]
QED

Triviality emit_avoids_operand_abi_dyn_elem_ptr[simp]:
  bop <> Var v /\ src <> Var v /\ pos <> Var v /\ hi <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_abi_decode_dyn_elem_ptr opc bop src pos hi sz)
Proof
  simp[compile_abi_decode_dyn_elem_ptr_def] >> strip_tac >>
  Cases_on `hi = Lit 0w` >> simp[] >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_abi_dec_addr, emit_avoids_operand_abi_range])
QED

Triviality abi_decode_copy_opcode:
  (case opc of CALLDATALOAD => emit_void CALLDATACOPY ops
     | DLOAD => emit_void DLOADBYTES ops | _ => emit_void MCOPY ops) =
  emit_void (if opc = CALLDATALOAD then CALLDATACOPY
             else if opc = DLOAD then DLOADBYTES else MCOPY) ops
Proof
  Cases_on `opc` >> simp[]
QED

Theorem emit_avoids_operand_abi_decode:
  (!dst src opc bop hi info. dst <> Var v /\ src <> Var v /\ bop <> Var v /\ hi <> Var v ==>
    emit_avoids_operand v (K T) (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  (!dst src opc bop hi elems ao vo. dst <> Var v /\ src <> Var v /\ bop <> Var v /\ hi <> Var v ==>
    emit_avoids_operand v (K T) (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo)) /\
  (!dst src opc bop hi ei asz msz ip cnt.
    dst <> Var v /\ src <> Var v /\ bop <> Var v /\ hi <> Var v /\ ip <> Var v /\ cnt <> Var v ==>
    emit_avoids_operand v (K T) (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt))
Proof
  ho_match_mp_tac compile_abi_decode_to_buf_ind >> rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_abi_decode_to_buf_def] >>
  PURE_REWRITE_TAC [abi_decode_copy_opcode] >>
  simp[compile_abi_decode_static_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_alloc_buffer, emit_avoids_operand_abi_dec_addr,
      emit_avoids_operand_abi_range, emit_avoids_operand_abi_clamp,
      emit_avoids_operand_getelemptr_abi, emit_avoids_operand_abi_dyn_elem_ptr]) (asl,w)) >>
  fs[]
QED

Triviality emit_avoids_operand_abi_encode_rows:
  !rows dst cursor off.
    dst <> Var v /\ cursor <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) /\
    EVERY (vv_avoids_operand v o FST) rows ==>
    emit_avoids_operand v (K T) (compile_abi_encode_value_rows ce dst cursor off rows)
Proof
  Induct >> simp[compile_abi_encode_value_rows_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_abi_encode_value_rows_def] >>
  rpt strip_tac >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_unwrap, cj 2 emit_avoids_operand_abi_encode, emit_avoids_operand_store_memory]) >>
  fs[vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_abi_encode_value_pairs:
  dst <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) /\
  EVERY (vv_avoids_operand v o FST) rows ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_values_to_buf ce dst rows)
Proof
  simp[compile_abi_encode_values_to_buf_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_alloc_buffer, emit_avoids_operand_abi_encode_rows])
QED

Triviality every_vv_avoids_zip:
  EVERY (vv_avoids_operand v) vals /\ LENGTH vals = LENGTH tys ==>
  EVERY (vv_avoids_operand v o FST) (ZIP (vals,tys))
Proof
  simp[EVERY_MEM] >> rpt strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`ps` |-> `(vals,tys)`] MEM_ZIP_MEM_MAP)) >>
  fs[EVERY_MEM]
QED

Theorem emit_avoids_operand_abi_encode_values[simp]:
  dst <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) /\
  EVERY (vv_avoids_operand v) vals /\ LENGTH vals = LENGTH tys ==>
  emit_avoids_operand v (\x. x <> Var v)
    (compile_abi_encode_values_to_buf ce dst (ZIP (vals,tys)))
Proof
  simp[every_vv_avoids_zip, emit_avoids_operand_abi_encode_value_pairs]
QED

Triviality emit_avoids_operand_abi_payload:
  dst <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) /\
  EVERY (vv_avoids_operand v) vals /\ LENGTH vals = LENGTH tys /\
  (single ==> vals <> []) ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_abi_encode_payload ce single vals tys dst)
Proof
  Cases_on `single` >> simp[compile_abi_encode_payload_def] >>
  Cases_on `vals` >> simp[] >> strip_tac >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_unwrap, cj 2 emit_avoids_operand_abi_encode] >>
  fs[vv_avoids_operand_def]
QED

Theorem emit_avoids_operand_abi_lower[simp]:
  (!dst. dst <> Var v ==> emit_avoids_operand v (\x. x <> Var v) (encode dst)) ==>
  emit_avoids_operand v (\x. x <> Var v) (builtinAbi$lower_abi_encode mid maxlen encode)
Proof
  Cases_on `mid` >> simp[builtinAbiTheory.lower_abi_encode_def] >> strip_tac >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    [avoid_bind emit_avoids_operand_alloc_buffer]) (asl,w))
QED

Theorem emit_avoids_operand_abi_lower_decode[simp]:
  src <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v)
    (builtinAbi$lower_abi_decode src info lo hi n)
Proof
  Cases_on `lo = hi` >> simp[builtinAbiTheory.lower_abi_decode_def] >> strip_tac >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_alloc_buffer, cj 1 emit_avoids_operand_abi_decode])
QED

Theorem emit_avoids_operand_ext_positional:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !es tys. emit_avoids_operand v
    (\vs. EVERY (vv_avoids_operand v) vs /\ LENGTH vs = MIN (LENGTH es) (LENGTH tys))
    (compile_ext_call_args cfn ce kws tys es)
Proof
  strip_tac >>
  `!ty vv. vv_avoids_operand v (ext_call_arg_value ty vv) <=> vv_avoids_operand v vv` by
    (gen_tac >> Cases >> simp[ext_call_arg_value_def, vv_avoids_operand_def, vv_operand_def, vv_refs_def]) >>
  Induct >> Cases_on `tys` >> simp[compile_ext_call_args_def, arithmeticTheory.MIN_DEF] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    [avoid_bind emit_avoids_operand_snapshot]) (asl,w)) >>
  fs[arithmeticTheory.MIN_DEF]
QED

Triviality value_wrapper_bind:
  as_stack_val ty (m st) = comp_bind m (\x. comp_return (StackValue ty x)) st /\
  as_ptr_val ty loc (m st) =
    comp_bind m (\x. comp_return (LocatedValue ty (mk_ptr x loc))) st
Proof
  Cases_on `m st` >> simp[as_stack_val_def, as_ptr_val_def, comp_bind_def, comp_return_def]
QED

Triviality emit_avoids_operand_ext_abi_args:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (\vs. EVERY (vv_avoids_operand v) vs /\ LENGTH vs = LENGTH args)
    (compile_abi_encode_args cfn ce args)
Proof
  strip_tac >> simp[compile_abi_encode_args_def] >>
  drule_all emit_avoids_operand_ext_positional >>
  disch_then (qspecl_then [`[]`, `args`, `MAP (lowered_value_type ce) args`] mp_tac) >> simp[]
QED

Theorem emit_avoids_operand_type_builtin:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (vv_avoids_operand v)
    (compile_type_builtin_dispatch_body cfn ce vv_ty ty tb ret_ty args)
Proof
  strip_tac >>
  `!ety e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ety e)` by
    simp[emit_avoids_operand_lower_value] >>
  Cases_on `tb` >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  PURE_REWRITE_TAC [compile_type_builtin_dispatch_body_def] >>
  simp[LET_THM, state_pair_let_bind, pairTheory.ELIM_UNCURRY] >>
  PURE_REWRITE_TAC [pair_comp_return, value_wrapper_bind, compiler_cond_app] >>
  CONV_TAC (RAND_CONV (DEPTH_CONV ETA_CONV)) >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_unwrap,
      emit_avoids_operand_ext_abi_args, emit_avoids_operand_type_convert,
      emit_avoids_operand_bytestring_src, emit_avoids_operand_extract32_load,
      emit_avoids_operand_empty_complex, emit_avoids_operand_clamp_basetype,
      emit_avoids_operand_abi_lower_decode,
      DISCH_ALL (cj 3 (UNDISCH emit_avoids_operand_convert_helpers))]) (asl,w)) >>
  fs[SF ETA_ss, cenv_avoids_operand_def, vv_avoids_operand_def, memory_refs_def] >>
  rpt (CHANGED_TAC (BasicProvers.CASE_TAC >> fs[SF ETA_ss])) >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_type_convert, emit_avoids_operand_abi_lower,
     DISCH_ALL (cj 3 (UNDISCH emit_avoids_operand_convert_helpers))]) >>
  fs[cenv_avoids_operand_def, vv_avoids_operand_def, memory_refs_def,
     emit_avoids_operand_abi_payload] >>
  TRY (rename1 `operand_pair_avoids v pair` >> PairCases_on `pair` >> fs[]) >>
  rename1 `compile_abi_encode_payload ce T vals _ dst` >> Cases_on `vals` >>
  fs[emit_avoids_operand_abi_payload]
QED

Theorem emit_avoids_operand_dynarray_pop[simp]:
  ptr_op <> Var v /\ imm <> SOME (Var v) ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_dynarray_pop ptr_op ws sz ctor imm loc)
Proof
  simp[compile_dynarray_pop_def] >> strip_tac >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_ptr_load, emit_avoids_operand_ptr_store])
QED

fun avoid_rules th =
  case CONJUNCTS (UNDISCH_ALL (SPEC_ALL th)) of
    [row] => [DISCH_ALL row]
  | rows => List.concat (map avoid_rules rows);

Triviality emit_avoids_operand_bytestring_hash:
  ptr_op <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_bytestring_hash ptr_op)
Proof
  simp[compile_bytestring_hash_def] >> strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_select[simp]:
  cond <> Var v /\ yes <> Var v /\ no <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (builtinSimple$compile_select cond yes no)
Proof
  simp[builtinSimpleTheory.compile_select_def] >> strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_shift:
  value <> Var v /\ bits <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_shift value bits signed signed_amount)
Proof
  Cases_on `signed_amount` >> Cases_on `signed` >>
  simp[builtinMathTheory.compile_shift_def] >>
  strip_tac >> avoid_emit_tac [avoid_bind emit_avoids_operand_select]
QED

val builtin_avoid_binds = map avoid_bind (List.concat (map avoid_rules
  [emit_avoids_operand_acc, emit_avoids_operand_neg, emit_avoids_operand_binop,
   emit_avoids_operand_unwrap, emit_avoids_operand_bytestring_src,
   emit_avoids_operand_alloc_buffer, emit_avoids_operand_concat,
   emit_avoids_operand_make_tuple, emit_avoids_operand_make_array,
   emit_avoids_operand_bool_chain, emit_avoids_operand_literal, emit_avoids_operand_method_id,
   emit_avoids_operand_simple_builtins, emit_avoids_operand_modular,
   emit_avoids_operand_hashing, emit_avoids_operand_numeric_builtins,
   emit_avoids_operand_curve_builtins, emit_avoids_operand_slices,
   emit_avoids_operand_uint2str, emit_avoids_operand_list_membership,
   emit_avoids_operand_multi_exprs, emit_avoids_operand_var_membership,
   emit_avoids_operand_bytestring_hash, emit_avoids_operand_shift]));

fun avoid_state_cond (asl,w) =
  let val (st,body) = dest_abs (rand w)
      val (cond,_,_) = boolSyntax.dest_cond body
  in
    if free_in st cond then NO_TAC (asl,w)
    else (ASM_CASES_TAC cond >> fs[SF ETA_ss]) (asl,w)
  end;

fun avoid_builtin_tac (asl,w) =
  (PURE_REWRITE_TAC [state_pair_let_bind, pair_comp_return, compiler_cond_app] >>
   CONV_TAC (DEPTH_CONV ETA_CONV) >>
   avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @ builtin_avoid_binds)) (asl,w);

Theorem emit_avoids_operand_builtin:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  strip_tac >>
  `!ety e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ety e)` by
    simp[emit_avoids_operand_lower_value] >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  Cases_on `bi` >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  PURE_REWRITE_TAC [compile_builtin_dispatch_body_def] >>
  simp[LET_THM, state_pair_let_bind] >>
  PURE_REWRITE_TAC [pair_comp_return, value_wrapper_bind, compiler_cond_app] >>
  simp[SF ETA_ss] >>
  avoid_builtin_tac >> fs[vv_avoids_operand_def] >>
  rpt avoid_state_cond >> avoid_builtin_tac >>
  TRY (BasicProvers.CASE_TAC >> fs[SF ETA_ss]) >> avoid_builtin_tac >>
  TRY (BasicProvers.CASE_TAC >> fs[SF ETA_ss]) >> avoid_builtin_tac >>
  TRY (BasicProvers.CASE_TAC >> fs[SF ETA_ss]) >> avoid_builtin_tac >>
  TRY (rename1 `operand_pair_avoids v pair` >> PairCases_on `pair` >> fs[]) >>
  avoid_builtin_tac >> fs[vv_avoids_operand_def, emit_avoids_operand_acc] >>
  Cases_on `x` >> fs[]
QED

Triviality emit_avoids_operand_store_results[simp]:
  !ops off. dst <> Var v /\ EVERY (\x. x <> Var v) ops ==>
    emit_avoids_operand v (K T) (store_multi_results dst ops off)
Proof
  Induct >> simp[store_multi_results_def] >> rpt strip_tac >> avoid_emit_tac [] >> fs[]
QED

Theorem emit_avoids_operand_intcall_args:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !es flags tys. emit_avoids_operand v (EVERY (\x. x <> Var v))
    (compile_stage_intcall_args cfn ce es flags tys)
Proof
  strip_tac >> Induct >> simp[compile_stage_intcall_args_def] >>
  gen_tac >> Cases_on `flags` >> Cases_on `tys` >> simp[compile_stage_intcall_args_def] >>
  TRY (rename1 `compile_stage_intcall_args _ _ (_::_) (fl::_) (_::_)` >> Cases_on `fl`) >>
  simp[compile_stage_intcall_args_def, LET_THM] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_alloc_buffer, emit_avoids_operand_unwrap,
      emit_avoids_operand_store_memory, emit_avoids_operand_store_bytestring]) (asl,w)) >>
  fs[cenv_avoids_operand_def, vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_external_return[simp]:
  (addr <> Var v ==> emit_avoids_operand v (K T) (compile_extcodesize_check addr)) /\
  emit_avoids_operand v (\x. x <> Var v) (compile_return_value_decode lo hi)
Proof
  simp[compile_extcodesize_check_def, compile_return_value_decode_def] >>
  avoid_emit_tac []
QED

Triviality emit_avoids_operand_default_return[simp]:
  buf <> Var v /\ result <> Var v /\ d <> Var v /\ addr <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v)
    (compile_default_return_path ce ty dty buf result d addr skip lo hi info)
Proof
  Cases_on `skip` >> simp[compile_default_return_path_def] >> strip_tac >>
  avoid_emit_tac (map avoid_bind
    (avoid_rules emit_avoids_operand_external_return @
     [emit_avoids_operand_store_memory, cj 1 emit_avoids_operand_abi_decode]))
QED

Theorem emit_avoids_operand_external_call[simp]:
  ce.ce_imm_alloca <> SOME (Var v) /\ addr <> Var v /\
  EVERY (vv_avoids_operand v) vals /\ LENGTH vals = LENGTH tys /\
  cv <> Var v /\ gas <> Var v /\ d <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v)
    (compile_external_call_kwargs ce addr vals tys asz mid rsz mins memsz
      static cv gas skip has d rt dty info)
Proof
  simp[compile_external_call_kwargs_def] >> strip_tac >>
  avoid_emit_tac (map avoid_bind
    (avoid_rules emit_avoids_operand_external_return @
     [emit_avoids_operand_alloc_buffer, emit_avoids_operand_abi_encode_values,
      emit_avoids_operand_default_return, cj 1 emit_avoids_operand_abi_decode]))
QED

Overload keyword_operands_avoid =
  ``\v (value,gas,default). value <> SOME (Var v) /\ gas <> SOME (Var v) /\
    (!ty. default <> SOME (Var v,ty))``

Triviality emit_avoids_operand_ext_keyword:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (\arg. FST arg <> Var v) (compile_ext_call_kwarg cfn ce rt k e)
Proof
  strip_tac >>
  `!ty e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ty e)` by
    simp[emit_avoids_operand_lower_value] >>
  simp[compile_ext_call_kwarg_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    [avoid_bind emit_avoids_operand_materialize]) (asl,w))
QED

Theorem emit_avoids_operand_ext_keywords:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !es ks. emit_avoids_operand v (keyword_operands_avoid v) (compile_ext_call_kwargs cfn ce rt ks es)
Proof
  strip_tac >> Induct >> simp[compile_ext_call_kwargs_def] >> gen_tac >>
  Cases_on `ks` >> simp[compile_ext_call_kwargs_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    [avoid_bind emit_avoids_operand_ext_keyword]) (asl,w)) >>
  rename1 `FST pair <> Var v` >> PairCases_on `pair` >> fs[] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl)) (asl,w)) >>
  rename1 `keyword_operands_avoid v triple` >> PairCases_on `triple` >> fs[] >>
  avoid_emit_tac []
QED

Theorem emit_avoids_operand_raw_call_buffers[simp]:
  emit_avoids_operand v (operand_pair_avoids v) (builtinSystem$compile_raw_call_outbuf n) /\
  emit_avoids_operand v (operand_pair_avoids v) builtinSystem$compile_msg_data_to_memory
Proof
  simp[builtinSystemTheory.compile_raw_call_outbuf_def, builtinSystemTheory.compile_msg_data_to_memory_def] >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_alloc_buffer, emit_avoids_operand_alloc_dynamic])
QED

Theorem emit_avoids_operand_raw_call_finish[simp]:
  addr <> Var v /\ data <> Var v /\ len <> Var v /\ gas <> Var v /\
  cv <> Var v /\ outval <> Var v /\ outptr <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v)
    (builtinSystem$compile_raw_call_finish addr data len gas cv ct n reverts outval outptr)
Proof
  Cases_on `ct` >> simp[builtinSystemTheory.compile_raw_call_finish_def] >>
  strip_tac >> avoid_emit_tac (map avoid_bind [emit_avoids_operand_alloc_buffer, emit_avoids_operand_select])
QED

Triviality emit_avoids_operand_raw_revert[simp]:
  data <> Var v ==> emit_avoids_operand v (K T) (builtinSystem$compile_raw_revert data)
Proof
  simp[builtinSystemTheory.compile_raw_revert_def] >> strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_selfdestruct[simp]:
  dst <> Var v ==> emit_avoids_operand v (K T) (builtinSystem$compile_selfdestruct dst)
Proof
  simp[builtinSystemTheory.compile_selfdestruct_def]
QED

Overload optional_operand_avoids = ``\v opt. opt <> SOME (Var v)``

Triviality emit_avoids_operand_check_create_result[simp]:
  result <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (builtinCreate$compile_check_create_result result rof)
Proof
  Cases_on `rof` >> simp[builtinCreateTheory.compile_check_create_result_def] >>
  strip_tac >> avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Triviality emit_avoids_operand_create_dispatch[simp]:
  dst <> Var v /\ len <> Var v /\ cv <> Var v /\ optional_operand_avoids v salt ==>
  emit_avoids_operand v (\x. x <> Var v) (builtinCreate$compile_create_dispatch dst len cv salt rof)
Proof
  Cases_on `salt` >> simp[builtinCreateTheory.compile_create_dispatch_def] >>
  strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_create_primitives[simp]:
  (addr <> Var v ==> emit_avoids_operand v (\x. x <> Var v) (builtinCreate$compile_create_proxy_buf addr)) /\
  (addr <> Var v /\ cv <> Var v /\ optional_operand_avoids v salt ==>
    emit_avoids_operand v (\x. x <> Var v) (builtinCreate$compile_create_copy addr cv salt rof)) /\
  (addr <> Var v /\ off <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v) (builtinCreate$compile_create_blueprint_check literal addr off)) /\
  (addr <> Var v /\ cv <> Var v /\ optional_operand_avoids v salt /\ off <> Var v /\
   sz <> Var v /\ dst <> Var v /\ len <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v)
      (builtinCreate$compile_create_blueprint_append addr cv salt off sz dst len rof))
Proof
  Cases_on `salt` >>
  simp[builtinCreateTheory.compile_create_proxy_buf_def, builtinCreateTheory.compile_create_copy_def,
       builtinCreateTheory.compile_create_blueprint_check_def, builtinCreateTheory.compile_create_blueprint_append_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer, avoid_bind emit_avoids_operand_alloc_dynamic,
    avoid_bind emit_avoids_operand_copy_memory_dynamic] >>
  fs[]
QED

Triviality emit_avoids_operand_create_snapshot[simp]:
  vv_operand vv <> Var v /\ ce.ce_imm_alloca <> SOME (Var v) ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_create_snapshot ce vv ty)
Proof
  simp[compile_create_snapshot_def] >> strip_tac >>
  Cases_on `vv_location vv` >> fs[] >>
  TRY (rename1 `vv_location vv = SOME loc` >> Cases_on `loc` >> fs[]) >>
  PURE_REWRITE_TAC [compile_slot_to_memory_def] >>
  PURE_REWRITE_TAC [GSYM compile_storage_to_memory_def, GSYM compile_transient_to_memory_def] >>
  avoid_emit_tac (map avoid_bind (List.concat (map avoid_rules
    [emit_avoids_operand_alloc_buffer, emit_avoids_operand_slots_to_memory,
     emit_avoids_operand_imm_copy, emit_avoids_operand_copy_memory_dynamic])))
QED

Triviality emit_avoids_operand_create_salt:
  (!ty e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ty e)) ==>
  !salt. emit_avoids_operand v (optional_operand_avoids v) (compile_create_salt cfn ce salt)
Proof
  strip_tac >> Cases >> simp[compile_create_salt_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl)) (asl,w))
QED

Triviality emit_avoids_operand_create_ctor_args:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  !es. emit_avoids_operand v
    (\vs. EVERY (vv_avoids_operand v) vs /\ LENGTH vs = LENGTH es)
    (compile_create_ctor_args cfn ce es)
Proof
  strip_tac >>
  `!ty vv. vv_avoids_operand v (ext_call_arg_value ty vv) <=> vv_avoids_operand v vv` by
    (gen_tac >> Cases >> simp[ext_call_arg_value_def, vv_avoids_operand_def, vv_operand_def, vv_refs_def]) >>
  Induct >> simp[compile_create_ctor_args_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    [avoid_bind emit_avoids_operand_snapshot]) (asl,w)) >>
  fs[]
QED

Triviality emit_avoids_operand_create_blueprint_args:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (operand_pair_avoids v)
    (compile_create_blueprint_args cfn ce raw later args)
Proof
  strip_tac >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  (Cases_on `raw` THENL
    [Cases_on `args` >> simp[compile_create_blueprint_args_def] >>
     TRY (BasicProvers.TOP_CASE_TAC >> simp[]),
     simp[compile_create_blueprint_args_def]]) >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_create_ctor_args, emit_avoids_operand_snapshot,
      emit_avoids_operand_unwrap, emit_avoids_operand_alloc_buffer,
      emit_avoids_operand_abi_encode_values]) (asl,w)) >>
  fs[vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_raw_create:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (\x. x <> Var v)
    (compile_raw_create cfn ce code cv args salt rof)
Proof
  strip_tac >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  `!ty e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ty e)` by
    simp[emit_avoids_operand_lower_value] >>
  `!sa. emit_avoids_operand v (optional_operand_avoids v) (compile_create_salt cfn ce sa)` by
    simp[emit_avoids_operand_create_salt] >>
  Cases_on `args = []` >> simp[compile_raw_create_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_create_ctor_args, emit_avoids_operand_create_snapshot,
      emit_avoids_operand_alloc_buffer, emit_avoids_operand_copy_memory_dynamic,
      emit_avoids_operand_abi_encode_values]) (asl,w)) >>
  fs[vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_create_call:
  cenv_avoids_operand v ce /\
  (!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)) ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_create_call cfn ce ck has_salt rof args)
Proof
  strip_tac >>
  `!ty e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ty e)` by
    simp[emit_avoids_operand_lower_value] >>
  `!sa. emit_avoids_operand v (optional_operand_avoids v) (compile_create_salt cfn ce sa)` by
    simp[emit_avoids_operand_create_salt] >>
  Cases_on `ck` >> simp[compile_create_call_def] >>
  (fn (asl,w) =>
     rpt (FIRST
       [CHANGED_TAC (avoid_emit_tac
         (mapfilter avoid_bind (map ASSUME asl) @
          map avoid_bind (emit_avoids_operand_create_blueprint_args ::
            avoid_rules emit_avoids_operand_create_primitives))),
        (rename1 `operand_pair_avoids v ptr_len` >> PairCases_on `ptr_len`),
        BasicProvers.TOP_CASE_TAC] >> fs[SF ETA_ss]) (asl,w)) >>
  fs[emit_avoids_operand_raw_create]
QED

Overload optional_buffer_avoids = ``\v opt. !buf. opt = SOME buf ==> buf.buf_operand <> Var v``

Triviality emit_avoids_operand_intcall_buffer:
  emit_avoids_operand v (optional_buffer_avoids v)
    (if 0 < n then
       do buf <- compile_alloc_buffer (32 * n); comp_return (SOME buf) od
     else if 0 < sz then
       do buf <- compile_alloc_buffer sz; comp_return (SOME buf) od
     else comp_return NONE)
Proof
  Cases_on `0 < n` >> Cases_on `0 < sz` >> simp[] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Triviality cenv_avoids_operand_without_defaults[simp]:
  cenv_avoids_operand v (cenv_without_defaults ce name) <=> cenv_avoids_operand v ce
Proof
  simp[cenv_avoids_operand_def, cenv_without_defaults_def]
QED

Triviality emit_avoids_operand_ext_gas:
  optional_operand_avoids v opt ==>
  emit_avoids_operand v (\x. x <> Var v)
    (option_CASE opt (emit_op GAS []) comp_return)
Proof
  Cases_on `opt` >> simp[SF ETA_ss]
QED

Triviality compiler_option_app:
  (case opt of NONE => (f:'a compiler) st | SOME x => g x st) =
  (case opt of NONE => f | SOME x => g x) st
Proof
  Cases_on `opt` >> simp[]
QED

Triviality emit_avoids_operand_send:
  addr <> Var v /\ value <> Var v /\ gas <> Var v ==>
  emit_avoids_operand v (K T) (compile_send addr value gas)
Proof
  simp[builtinSystemTheory.compile_send_def] >> strip_tac >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

val call_avoid_binds = map avoid_bind (List.concat (map avoid_rules
  [emit_avoids_operand_intcall_buffer, emit_avoids_operand_intcall_args,
   emit_avoids_operand_multi, emit_avoids_operand_multi_exprs,
   emit_avoids_operand_ext_positional, emit_avoids_operand_ext_keywords,
   emit_avoids_operand_ext_gas, emit_avoids_operand_external_call,
   emit_avoids_operand_raw_call_buffers, emit_avoids_operand_raw_call_finish,
   emit_avoids_operand_raw_revert, emit_avoids_operand_selfdestruct,
   emit_avoids_operand_send,
   emit_avoids_operand_create_call, emit_avoids_operand_alloc_buffer,
   emit_avoids_operand_store_results]));

fun avoid_call_tac (asl,w) =
  (simp[LET_THM, state_pair_let_bind, rich_listTheory.EVERY_REVERSE] >>
   PURE_REWRITE_TAC [state_pair_let_bind, pair_comp_return, value_wrapper_bind,
     compiler_cond_app, compiler_option_app] >>
   CONV_TAC (DEPTH_CONV ETA_CONV) >>
   simp[SF ETA_ss] >>
   avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @ call_avoid_binds)) (asl,w);

Triviality no_var_mem:
  ~MEM (Var v) ops <=> EVERY (\x. x <> Var v) ops
Proof
  Induct_on `ops` >> simp[EQ_SYM_EQ]
QED

Theorem emit_avoids_operand_call:
  cenv_avoids_operand v ce /\
  (!env ty e. cenv_avoids_operand v env ==>
    emit_avoids_operand v (vv_avoids_operand v) (cfn env ty e)) ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_call cfn ce rt ty target args d)
Proof
  strip_tac >>
  `!ty e. emit_avoids_operand v (vv_avoids_operand v) (cfn ce ty e)` by simp[] >>
  `!ty e. emit_avoids_operand v (\x. x <> Var v) (lower_value cfn ce ty e)` by
    simp[emit_avoids_operand_lower_value] >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  Cases_on `target` >>
  TRY (rename1 `compile_call _ _ _ _ (ExtCall _ _ sigdata _) _ _` >>
       PairCases_on `sigdata`) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  PURE_REWRITE_TAC [compile_call_def] >>
  simp[LET_THM] >>
  TRY (rename1 `ce.ce_func_info (nsid_to_string fid)` >>
       qabbrev_tac `triple = ce.ce_func_info (nsid_to_string fid)` >>
       PairCases_on `triple` >> simp[]) >>
  avoid_call_tac >>
  TRY (BasicProvers.TOP_CASE_TAC >> fs[SF ETA_ss]) >>
  avoid_call_tac >> simp[rich_listTheory.EVERY_REVERSE] >> fs[GSYM no_var_mem] >>
  TRY (BasicProvers.TOP_CASE_TAC >> fs[SF ETA_ss]) >>
  avoid_call_tac >> simp[rich_listTheory.EVERY_REVERSE] >> fs[GSYM no_var_mem] >>
  TRY (rename1 `keyword_operands_avoid v kws` >> PairCases_on `kws` >> fs[]) >>
  TRY (rename1 `!ty. dopt <> SOME (Var v,ty)` >>
       Cases_on `dopt` >> fs[] >>
       TRY (rename1 `!ty. dpair <> (Var v,ty)` >> PairCases_on `dpair` >> fs[])) >>
  TRY (rename1 `case value of NONE => Lit 0w | SOME x => x` >> Cases_on `value` >> fs[]) >>
  avoid_call_tac >>
  TRY (rename1 `operand_pair_avoids v ops` >> PairCases_on `ops` >> fs[]) >>
  avoid_call_tac >> fs[GSYM no_var_mem] >>
  fs[listTheory.LENGTH_EQ_1] >>
  TRY (rename1 `list_CASE es _ _` >> Cases_on `es` >> fs[SF ETA_ss]) >>
  avoid_call_tac >>
  TRY (rename1 `operand_pair_avoids v ops` >> PairCases_on `ops` >> fs[]) >>
  avoid_call_tac >> fs[GSYM no_var_mem, emit_avoids_operand_create_call]
QED

Triviality emit_avoids_operand_expr_body:
  cenv_avoids_operand v ce /\
  (!env aty x. cenv_avoids_operand v env ==>
     emit_avoids_operand v (vv_avoids_operand v) (cfn env aty x)) /\
  (!rt bi args. e = Builtin rt bi args ==>
     emit_avoids_operand v (vv_avoids_operand v) (bfn ce rt ty bi args)) /\
  (!vt tb rt args. e = TypeBuiltin vt tb rt args ==>
     emit_avoids_operand v (vv_avoids_operand v) (tfn ce vt ty tb rt args)) ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_expr_body cfn bfn tfn ce ty e)
Proof
  Cases_on `e` >> simp[] >> strip_tac >>
  `!aty x. emit_avoids_operand v (vv_avoids_operand v) (cfn ce aty x)` by simp[] >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (IfExp _ _ _ _)`] >-
    simp[emit_avoids_operand_ifexp] >>
  all_tac >~ [`compile_expr_body _ _ _ _ _ (Builtin _ bi args)`] >-
    (Cases_on `exprSimHypsDefs$names_builtin bi args`
     >- (qpat_x_assum `exprSimHypsDefs$names_builtin _ _` mp_tac >>
         map_every qid_spec_tac [`args`, `bi`] >>
         recInduct exprSimHypsDefsTheory.names_builtin_ind >>
         simp[exprSimHypsDefsTheory.names_builtin_def] >>
         rpt strip_tac >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
         PURE_REWRITE_TAC [compile_expr_body_def] >> simp[SF ETA_ss]) >>
     rename1 `Builtin rt bi args` >>
     `compile_expr_body cfn bfn tfn ce ty (Builtin rt bi args) = bfn ce rt ty bi args` by
       simp[FUN_EQ_THM, exprSimHypsDefsTheory.compile_expr_body_builtin_dispatch] >>
     simp[]) >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  PURE_REWRITE_TAC [compile_expr_body_def] >>
  simp[SF ETA_ss, expr_type_def, emit_avoids_operand_attribute, emit_avoids_operand_subscript,
       emit_avoids_operand_call] >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  avoid_call_tac >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  TRY (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_make_struct, emit_avoids_operand_alloc_buffer,
      emit_avoids_operand_get_target, emit_avoids_operand_dynarray_pop]) (asl,w)) >>
  TRY (rename1 `FST result <> Var v` >> PairCases_on `result` >> fs[]) >>
  simp[SF ETA_ss] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_dynarray_pop]
QED

Triviality emit_avoids_operand_at:
  emit_avoids_operand v P m <=>
  !a. not_fresh_at a v ==>
    ci_mono a (SND (m a)) /\ P (FST (m a)) /\
    EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts a (SND (m a)))
Proof
  simp[emit_avoids_operand_def] >> eq_tac >> strip_tac >>
  gen_tac >> first_x_assum (qspec_then `a` mp_tac) >>
  Cases_on `m a` >> simp[]
QED

Triviality emit_avoids_operand_invalid_expr:
  emit_avoids_operand v (vv_avoids_operand v) (exprCallBounds$invalid_expr_call ty)
Proof
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV[GSYM ETA_AX])) >>
  simp[exprCallBoundsTheory.invalid_expr_call_def, state_pair_let_bind] >>
  PURE_REWRITE_TAC [pair_comp_return] >> simp[SF ETA_ss] >>
  avoid_emit_tac []
QED

Triviality emit_avoids_operand_compile_expr_at:
  (!ce ty e st. cenv_avoids_operand v ce /\ not_fresh_at st v ==>
     ci_mono st (SND (compile_expr ce ty e st)) /\
     vv_avoids_operand v (FST (compile_expr ce ty e st)) /\
     EVERY (\i. ~MEM (Var v) i.inst_operands)
       (added_insts st (SND (compile_expr ce ty e st)))) /\
  (!ce rt ty bi args st. cenv_avoids_operand v ce /\ not_fresh_at st v ==>
     ci_mono st (SND (compile_builtin_dispatch ce rt ty bi args st)) /\
     vv_avoids_operand v (FST (compile_builtin_dispatch ce rt ty bi args st)) /\
     EVERY (\i. ~MEM (Var v) i.inst_operands)
       (added_insts st (SND (compile_builtin_dispatch ce rt ty bi args st)))) /\
  (!ce vt ty tb rt args st. cenv_avoids_operand v ce /\ not_fresh_at st v ==>
     ci_mono st (SND (compile_type_builtin_dispatch ce vt ty tb rt args st)) /\
     vv_avoids_operand v (FST (compile_type_builtin_dispatch ce vt ty tb rt args st)) /\
     EVERY (\i. ~MEM (Var v) i.inst_operands)
       (added_insts st (SND (compile_type_builtin_dispatch ce vt ty tb rt args st))))
Proof
  ho_match_mp_tac compile_expr_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >>
  PURE_REWRITE_TAC [COND_CLAUSES] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  FIRST (map (irule o REWRITE_RULE [emit_avoids_operand_at])
    [emit_avoids_operand_expr_body, emit_avoids_operand_builtin, emit_avoids_operand_type_builtin]) >>
  simp[] >> rpt strip_tac >>
  PURE_REWRITE_TAC [exprCallBoundsTheory.expr_child_callback_def,
                    exprCallBoundsTheory.builtin_child_callback_def,
                    exprCallBoundsTheory.type_child_callback_def] >>
  IF_CASES_TAC >>
  fs[arithmeticTheory.ADD_COMM] >>
  FIRST (map irule (avoid_rules
    (REWRITE_RULE [emit_avoids_operand_at] emit_avoids_operand_invalid_expr))) >>
  simp[] >> qexists_tac `v` >> simp[]
QED

Theorem emit_avoids_operand_compile_expr:
  (!ce ty e. cenv_avoids_operand v ce ==>
     emit_avoids_operand v (vv_avoids_operand v) (compile_expr ce ty e)) /\
  (!ce rt ty bi args. cenv_avoids_operand v ce ==>
     emit_avoids_operand v (vv_avoids_operand v) (compile_builtin_dispatch ce rt ty bi args)) /\
  (!ce vt ty tb rt args. cenv_avoids_operand v ce ==>
     emit_avoids_operand v (vv_avoids_operand v)
       (compile_type_builtin_dispatch ce vt ty tb rt args))
Proof
  simp[emit_avoids_operand_at, emit_avoids_operand_compile_expr_at, compile_expr_ci_mono]
QED

Triviality emit_avoids_operand_local_env[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (cenv_avoids_operand v) (declare_local ce id ty)
Proof
  simp[declare_local_def] >> avoid_emit_tac [] >>
  fs[cenv_avoids_operand_def, FLOOKUP_UPDATE] >> rw[]
QED

Triviality emit_avoids_operand_stmt_local_env[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (cenv_avoids_operand v) (declare_stmt_local ce stmt)
Proof
  Cases_on `stmt` >> simp[declare_stmt_local_def]
QED

Triviality emit_avoids_operand_local_alloca[simp]:
  emit_avoids_operand v (K T) (emit_local_alloca ce id)
Proof
  simp[emit_local_alloca_def] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[]
QED

Triviality emit_avoids_operand_jmp_if_open[simp]:
  emit_avoids_operand v (K T) (emit_jmp_if_not_terminated lbl)
Proof
  simp[emit_jmp_if_not_terminated_def] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_imm_store_word[simp]:
  imm <> SOME (Var v) /\ dst <> Var v /\ data <> Var v ==>
  emit_avoids_operand v (K T) (compile_imm_store_word imm dst data)
Proof
  Cases_on `imm` >> simp[compile_imm_store_word_def] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_imm_store_words[simp]:
  !n off. imm <> SOME (Var v) /\ dst <> Var v /\ src <> Var v ==>
  emit_avoids_operand v (K T) (compile_imm_store_words imm src dst n off)
Proof
  Induct >> simp[compile_imm_store_words_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_lit_offset, emit_avoids_operand_imm_store_word]) >>
  fs[]
QED

Triviality emit_avoids_operand_store_imm_bytestring[simp]:
  imm <> SOME (Var v) /\ dst <> Var v /\ src <> Var v ==>
  emit_avoids_operand v (K T) (compile_store_immutable_bytestring imm src dst)
Proof
  simp[compile_store_immutable_bytestring_def, compile_bytestring_word_count_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_word_loop]
QED

Triviality emit_avoids_operand_store_at_loc[simp]:
  imm <> SOME (Var v) /\ dst <> Var v /\ data <> Var v ==>
  emit_avoids_operand v (K T) (compile_store_at_loc imm dst data loc)
Proof
  Cases_on `loc` >> TRY (rename1 `compile_store_at_loc _ _ _ (SOME l)` >> Cases_on `l`) >>
  simp[compile_store_at_loc_def]
QED

Triviality emit_avoids_operand_assign_value[simp]:
  ce.ce_imm_alloca <> SOME (Var v) /\ dst <> Var v /\ data <> Var v ==>
  emit_avoids_operand v (K T) (compile_assign_value ce dst loc data prim src_loc dty sty sz)
Proof
  Cases_on `loc` >> simp[compile_assign_value_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_alloc_buffer, emit_avoids_operand_copy_memory,
     cj 1 emit_avoids_operand_typed_copy, emit_avoids_operand_store_memory,
     emit_avoids_operand_imm_store_word, emit_avoids_operand_imm_store_words]) >>
  simp[cj 1 emit_avoids_operand_slot_copy]
QED

Triviality emit_avoids_operand_dynarray_append[simp]:
  ce.ce_imm_alloca <> SOME (Var v) /\ dst <> Var v /\ data <> Var v ==>
  emit_avoids_operand v (K T) (compile_dynarray_append ce dst data stride n dty sty cap prim loc)
Proof
  simp[compile_dynarray_append_def] >> strip_tac >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_ptr_load, emit_avoids_operand_ptr_store,
     emit_avoids_operand_store_memory, emit_avoids_operand_imm_store_words,
     cj 1 emit_avoids_operand_slot_copy]) >> fs[]
QED

Triviality emit_avoids_operand_iter_elem_copy[simp]:
  ce.ce_imm_alloca <> SOME (Var v) /\ src <> Var v /\ dst <> Var v ==>
  emit_avoids_operand v (K T) (compile_iter_elem_copy ce src dst sz loc slot sty dty)
Proof
  Cases_on `loc` >>
  simp[compile_iter_elem_copy_def, compile_slot_to_memory_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_word_loop, emit_avoids_operand_ptr_load,
     emit_avoids_operand_imm_copy, emit_avoids_operand_copy_memory])
QED

Triviality emit_avoids_operand_load_memory[simp]:
  src <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v) (compile_load_memory src prim)
Proof
  Cases_on `prim` >> simp[compile_load_memory_def]
QED

Triviality emit_avoids_operand_tuple_load[simp]:
  !tys off. src <> Var v ==>
    emit_avoids_operand v (EVERY (\op. op <> Var v)) (compile_tuple_load_all ce src tys off) /\
    emit_avoids_operand v (EVERY (\op. op <> Var v)) (compile_load_tuple_elements ce src tys off)
Proof
  Induct >> simp[compile_tuple_load_all_def, compile_load_tuple_elements_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind
    (List.concat (map avoid_rules (map ASSUME asl))) @
    [avoid_bind emit_avoids_operand_load_memory]) (asl,w))
QED

Triviality emit_avoids_operand_tuple_store[simp]:
  cenv_avoids_operand v ce ==>
  !tys targets vals. EVERY (\op. op <> Var v) vals ==>
    emit_avoids_operand v (K T) (compile_tuple_store_all ce tys targets vals)
Proof
  strip_tac >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  Induct >> Cases_on `targets` >> Cases_on `vals` >> simp[compile_tuple_store_all_def] >>
  TRY (rename1 `compile_tuple_store_all _ _ (target::targets) _` >>
       Cases_on `target` >> simp[compile_tuple_store_all_def]) >>
  `!bt. emit_avoids_operand v (\res. FST res <> Var v) (compile_get_target_ptr compile_expr ce bt)` by
    simp[emit_avoids_operand_get_target, emit_avoids_operand_compile_expr] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_store_at_loc, emit_avoids_operand_assign_value]) (asl,w)) >>
  fs[]
QED

Triviality emit_avoids_operand_tuple_unpack[simp]:
  src <> Var v /\ cenv_avoids_operand v ce ==>
  emit_avoids_operand v (K T) (compile_tuple_unpack ce ty stage targets src)
Proof
  simp[compile_tuple_unpack_def] >> strip_tac >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_alloc_buffer, cj 1 emit_avoids_operand_tuple_load])
QED

Triviality emit_avoids_operand_range_checks[simp]:
  first <> Var v /\ last <> Var v /\ rounds <> Var v ==>
  emit_avoids_operand v (K T) (compile_range_bound_checks first last rounds bound signed)
Proof
  Cases_on `signed` >> simp[compile_range_bound_checks_def] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_unlock[simp]:
  emit_avoids_operand v (K T) (compile_nonreentrant_unlock key tr view) /\
  emit_avoids_operand v (K T) (compile_return_unlock ce)
Proof
  simp[compile_return_unlock_def, compile_nonreentrant_unlock_def] >>
  Cases_on `ce.ce_nonreentrant` >> rename1 `ce.ce_nonreentrant = (_,tail)` >>
  PairCases_on `tail` >> simp[] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_internal_return[simp]:
  optional_operand_avoids v ret /\ pc <> Var v /\ optional_operand_avoids v buf ==>
  emit_avoids_operand v (K T) (compile_internal_return ce ret pc n ty sty tys buf)
Proof
  Cases_on `ret` >> Cases_on `buf` >> simp[compile_internal_return_def] >>
  avoid_emit_tac (map avoid_bind
    [cj 2 emit_avoids_operand_tuple_load, emit_avoids_operand_store_memory]) >>
  fs[GSYM no_var_mem]
QED

Triviality emit_avoids_operand_internal_return_env[simp]:
  data <> Var v /\ pc <> Var v /\ cenv_avoids_operand v ce ==>
  emit_avoids_operand v (K T) (compile_internal_return_from_env ce ty sty data pc)
Proof
  simp[compile_internal_return_from_env_def] >> strip_tac >>
  avoid_emit_tac [avoid_bind (cj 2 emit_avoids_operand_unlock)] >>
  rpt (CHANGED_TAC (BasicProvers.TOP_CASE_TAC >> fs[])) >>
  avoid_emit_tac [] >> fs[cenv_avoids_operand_def]
QED

Triviality emit_avoids_operand_external_return_stmt[simp]:
  optional_operand_avoids v ret ==>
  emit_avoids_operand v (K T) (compile_external_return ret prim raw info sz nr key tr vw)
Proof
  Cases_on `ret` >> simp[compile_external_return_def] >>
  avoid_emit_tac (map avoid_bind
    [cj 1 emit_avoids_operand_unlock, emit_avoids_operand_alloc_buffer,
     cj 2 emit_avoids_operand_abi_encode])
QED

Triviality emit_avoids_operand_reason_message[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (vv_avoids_operand v) (compile_reason_message ce e)
Proof
  Cases_on `e` >>
  TRY (rename1 `Literal ty lit` >> Cases_on `ty` >>
       TRY (rename1 `BaseT b` >> Cases_on `b` >> Cases_on `lit`)) >>
  simp[compile_reason_message_def, emit_avoids_operand_compile_expr] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_bytelike]
QED

Triviality emit_avoids_operand_revert_reason[simp]:
  vv_avoids_operand v msg /\ ce.ce_imm_alloca <> SOME (Var v) ==>
  emit_avoids_operand v (K T) (compile_revert_with_reason ce msg ty n)
Proof
  simp[compile_revert_with_reason_def] >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_alloc_buffer, emit_avoids_operand_unwrap]) >>
  fs[vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_linked_args:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (\vs. EVERY (vv_avoids_operand v) vs /\ LENGTH vs = LENGTH es)
    (compile_ext_call_args compile_expr ce kws (MAP (lowered_value_type ce) es) es)
Proof
  strip_tac >>
  `!ty e. emit_avoids_operand v (vv_avoids_operand v) (compile_expr ce ty e)` by
    simp[emit_avoids_operand_compile_expr] >>
  drule_all emit_avoids_operand_ext_positional >>
  disch_then (qspecl_then [`kws`, `es`, `MAP (lowered_value_type ce) es`] mp_tac) >>
  simp[]
QED

Triviality emit_avoids_operand_revert_error[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (K T) (compile_revert_with_custom_error ce err)
Proof
  strip_tac >> Cases_on `err` >> simp[compile_revert_with_custom_error_def] >>
  `ce.ce_imm_alloca <> SOME (Var v)` by fs[cenv_avoids_operand_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_linked_args, emit_avoids_operand_alloc_buffer,
     emit_avoids_operand_abi_encode_values])
QED

Triviality emit_avoids_operand_log_topic[simp]:
  op <> Var v ==>
  emit_avoids_operand v (\x. x <> Var v) (compile_encode_log_topic op bytestring)
Proof
  simp[compile_encode_log_topic_def] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_log_topics[simp]:
  !rows. ce.ce_imm_alloca <> SOME (Var v) /\ EVERY (vv_avoids_operand v o FST) rows ==>
  emit_avoids_operand v (EVERY (\op. op <> Var v)) (compile_log_saved_topics ce rows)
Proof
  Induct >> simp[compile_log_saved_topics_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_log_saved_topics_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_unwrap, emit_avoids_operand_log_topic]) (asl,w)) >>
  fs[vv_avoids_operand_def]
QED

Triviality emit_avoids_operand_clear_words[simp]:
  !n off. dst <> Var v ==>
  emit_avoids_operand v (K T) (clear_slot_words opc dst off n)
Proof
  Induct >> simp[clear_slot_words_def] >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_clear_slots:
  (!ce dst ty opc. dst <> Var v ==>
    emit_avoids_operand v (K T) (compile_store_empty_slots ce dst ty opc)) /\
  (!ce dst tys off opc. dst <> Var v ==>
    emit_avoids_operand v (K T) (compile_clear_slot_members ce dst tys off opc))
Proof
  ho_match_mp_tac compile_store_empty_slots_ind >> rpt conj_tac >>
  rpt strip_tac >>
  TRY (rename1 `compile_store_empty_slots _ _ ty _` >> Cases_on `ty` >>
       TRY (rename1 `compile_store_empty_slots _ _ (ArrayT _ bound) _` >> Cases_on `bound`)) >>
  simp[Once compile_store_empty_slots_def] >>
  (fn (asl,w) => avoid_emit_tac (mapfilter avoid_bind (map ASSUME asl) @
    map avoid_bind [emit_avoids_operand_begin_loop, emit_avoids_operand_end_loop]) (asl,w)) >>
  fs[] >> qexists_tac `n` >> simp[]
QED

Triviality emit_avoids_operand_stmt_exprs[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (\op. op <> Var v) (lower_value compile_expr ce ty e) /\
  emit_avoids_operand v (\res. FST res <> Var v) (compile_get_target_ptr compile_expr ce bt) /\
  emit_avoids_operand v (target_reference_avoids v) (compile_target_reference compile_expr ce bt)
Proof
  simp[emit_avoids_operand_lower_value, emit_avoids_operand_get_target,
       emit_avoids_operand_target_reference, emit_avoids_operand_compile_expr]
QED

Triviality range_int_literals:
  (case (start_e,end_e) of
     (Literal _ (IntL start_n),Literal _ (IntL end_n)) => both start_n end_n
   | _ => other) =
  (case (expr_int_literal start_e,expr_int_literal end_e) of
     (SOME start_n,SOME end_n) => both start_n end_n
   | _ => other)
Proof
  Cases_on `start_e` >> simp[expr_int_literal_def] >>
  TRY (rename1 `literal_CASE lit _ _ _ _ _ _` >> Cases_on `lit` >> simp[]) >>
  Cases_on `end_e` >> simp[expr_int_literal_def] >>
  TRY (rename1 `literal_CASE lit _ _ _ _ _ _` >> Cases_on `lit` >> simp[expr_int_literal_def])
QED

Triviality emit_avoids_operand_range_setup:
  (first <> Var v /\ last <> Var v ==>
    emit_avoids_operand v (\x. x <> Var v)
      (case (start,endpt) of
        (SOME a,SOME b) => comp_return (Lit (i2w b - i2w a))
      | _ => emit_op SUB [last;first])) /\
  (first <> Var v /\ last <> Var v /\ rounds <> Var v ==>
    emit_avoids_operand v (K T)
      (case (start,endpt) of (SOME _,SOME _) => comp_return ()
       | _ => compile_range_bound_checks first last rounds bound signed))
Proof
  Cases_on `start` >> Cases_on `endpt` >> simp[]
QED

Triviality emit_avoids_operand_local_write:
  cenv_avoids_operand v ce /\ data <> Var v ==>
  emit_avoids_operand v (K T)
    (case FLOOKUP ce.ce_vars id of
       SOME (MemLoc off _) => emit_void MSTORE [Lit (n2w off);data]
     | SOME (PtrVar ptr_op _) => emit_void MSTORE [ptr_op;data]
     | _ => emit_void INVALID [])
Proof
  strip_tac >> Cases_on `FLOOKUP ce.ce_vars id` >> fs[] >>
  rename1 `FLOOKUP ce.ce_vars id = SOME loc` >> Cases_on `loc` >>
  fs[cenv_avoids_operand_def] >>
  rename1 `FLOOKUP ce.ce_vars id = SOME (PtrVar dst n)` >>
  Cases_on `dst = Var v` >> fs[] >>
  qpat_x_assum `!id n. FLOOKUP ce.ce_vars id <> _`
    (qspecl_then [`id`,`n`] mp_tac) >> simp[]
QED

Triviality emit_avoids_operand_iter_stage:
  emit_avoids_operand v (optional_operand_avoids v)
    (if stage then
       do buf <- compile_alloc_buffer sz; comp_return (SOME buf.buf_operand) od
     else comp_return NONE)
Proof
  Cases_on `stage` >> simp[] >> avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

Triviality emit_avoids_operand_compile_value[simp]:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (\op. op <> Var v) (lower_value compile_expr ce ty e)
Proof
  simp[emit_avoids_operand_lower_value, emit_avoids_operand_compile_expr]
QED

Triviality emit_avoids_operand_return_operand:
  src <> Var v ==>
  emit_avoids_operand v (\op. op <> Var v)
    (if norm then
       do buf <- compile_alloc_buffer sz;
          compile_store_memory_typed ce buf.buf_operand ty src sty;
          comp_return buf.buf_operand
       od
     else comp_return src)
Proof
  strip_tac >> Cases_on `norm` >> simp[] >>
  avoid_emit_tac (map avoid_bind
    [emit_avoids_operand_alloc_buffer, cj 1 emit_avoids_operand_typed_copy])
QED

Triviality emit_avoids_operand_iter_bound:
  len <> Var v ==>
  emit_avoids_operand v (K T)
    (do invalid <- emit_op GT [len;Lit (n2w capacity)];
        valid <- emit_op ISZERO [invalid];
        emit_void ASSERT [valid]
     od)
Proof
  strip_tac >> avoid_emit_tac []
QED

Triviality emit_avoids_operand_iter_done:
  arr_ptr <> Var v /\ idx <> Var v /\ at_end <> Var v /\
  ce.ce_imm_alloca <> SOME (Var v) ==>
  emit_avoids_operand v (\op. op <> Var v)
    (do cur_len <- compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc arr_ptr;
        in_bounds <- emit_op LT [idx;cur_len];
        past_end <- emit_op ISZERO [in_bounds];
        emit_op OR [at_end;past_end]
     od)
Proof
  strip_tac >> avoid_emit_tac [avoid_bind emit_avoids_operand_ptr_load]
QED

Triviality emit_avoids_operand_iter_write:
  cenv_avoids_operand v body_ce /\ ce.ce_imm_alloca <> SOME (Var v) /\
  elem_ptr <> Var v /\ optional_operand_avoids v staged ==>
  emit_avoids_operand v (K T)
    (case FLOOKUP body_ce.ce_vars id of
       SOME (MemLoc off _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce elem_ptr (Lit (n2w off))
                      (elem_size_in_location ce loc elem_ty) loc
                      slot ty elem_ty
          | SOME p =>
              do compile_iter_elem_copy ce elem_ptr p
                   (elem_size_in_location ce loc elem_ty) loc
                   slot elem_ty elem_ty;
                 compile_store_memory ce p (Lit (n2w off)) ty elem_ty
              od)
     | SOME (PtrVar dst _) =>
         (case staged of
            NONE => compile_iter_elem_copy ce elem_ptr dst
                      (elem_size_in_location ce loc elem_ty) loc
                      slot ty elem_ty
          | SOME p =>
              do compile_iter_elem_copy ce elem_ptr p
                   (elem_size_in_location ce loc elem_ty) loc
                   slot elem_ty elem_ty;
                 compile_store_memory ce p dst ty elem_ty
              od)
     | _ => emit_void INVALID [])
Proof
  strip_tac >> Cases_on `FLOOKUP body_ce.ce_vars id` >> fs[] >>
  rename1 `FLOOKUP body_ce.ce_vars id = SOME dst_loc` >> Cases_on `dst_loc` >>
  fs[] >> Cases_on `staged` >> fs[] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_iter_elem_copy] >> fs[] >>
  rename1 `FLOOKUP body_ce.ce_vars id = SOME (PtrVar dst n)` >>
  fs[cenv_avoids_operand_def] >>
  qpat_x_assum `!id n. FLOOKUP body_ce.ce_vars id <> _`
    (qspecl_then [`id`,`n`] mp_tac) >> simp[]
QED

Theorem emit_avoids_operand_empty_revert[simp]:
  emit_avoids_operand v (K T) compile_empty_revert
Proof
  simp[compile_empty_revert_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer]
QED

val stmt_avoid_binds = map avoid_bind (List.concat (map avoid_rules
  [cj 1 emit_avoids_operand_compile_expr, emit_avoids_operand_stmt_exprs,
   emit_avoids_operand_compile_value,
   REWRITE_RULE [comp_ignore_bind_def] emit_avoids_operand_return_operand,
   emit_avoids_operand_local_env, emit_avoids_operand_stmt_local_env,
   emit_avoids_operand_local_alloca, emit_avoids_operand_jmp_if_open,
   emit_avoids_operand_unwrap, emit_avoids_operand_snapshot,
   emit_avoids_operand_assign_value, emit_avoids_operand_recheck_target,
   emit_avoids_operand_extend_array, emit_avoids_operand_dynarray_append,
   emit_avoids_operand_iter_elem_copy, emit_avoids_operand_store_memory,
   emit_avoids_operand_alloc_buffer, emit_avoids_operand_reason_message,
   emit_avoids_operand_empty_revert,
   emit_avoids_operand_revert_reason, emit_avoids_operand_revert_error,
   emit_avoids_operand_unlock, emit_avoids_operand_internal_return_env,
   emit_avoids_operand_external_return_stmt, emit_avoids_operand_range_checks,
   emit_avoids_operand_range_setup, emit_avoids_operand_local_write,
   emit_avoids_operand_iter_stage, emit_avoids_operand_iter_bound,
   emit_avoids_operand_iter_done,
   REWRITE_RULE [comp_ignore_bind_def] emit_avoids_operand_iter_write,
   SIMP_RULE (srw_ss()) [comp_ignore_bind_def]
     (Q.INST [`staged` |-> `SOME stage_ptr`] emit_avoids_operand_iter_write),
   SIMP_RULE (srw_ss()) [comp_ignore_bind_def]
     (Q.INST [`staged` |-> `NONE`] emit_avoids_operand_iter_write),
   emit_avoids_operand_linked_args, emit_avoids_operand_log_topics,
   emit_avoids_operand_abi_encode_value_pairs, emit_avoids_operand_ptr_load,
   emit_avoids_operand_ptr_store, emit_avoids_operand_binop,
   cj 1 emit_avoids_operand_typed_copy, cj 1 emit_avoids_operand_clear_slots]));

fun avoid_stmt_tac (asl,w) =
  (simp[LET_THM, rich_listTheory.EVERY_REVERSE, SF ETA_ss] >>
   PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_assoc, fragFuelTheory.comp_bind_return] >>
   rpt (FIRST [FIRST (map irule
                 (mapfilter avoid_bind (map ASSUME asl) @ stmt_avoid_binds @ avoid_emit_binds)),
               irule emit_avoids_operand_return, gen_tac, disch_tac, conj_tac,
               IF_CASES_TAC, CHANGED_TAC (PURE_REWRITE_TAC [comp_bind_assoc]),
               CHANGED_TAC (simp[fragFuelTheory.comp_bind_return])] >>
        BETA_TAC) >>
   fs[]) (asl,w);

Theorem emit_avoids_operand_stmts:
  (!ce lc ty stmt. cenv_avoids_operand v ce ==>
     emit_avoids_operand v (K T) (compile_stmt ce lc ty stmt)) /\
  (!ce lc ty stmts. cenv_avoids_operand v ce ==>
     emit_avoids_operand v (K T) (compile_stmts ce lc ty stmts))
Proof
  ho_match_mp_tac compile_stmt_ind >> rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _)`] >- suspend "range"
  >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _)`] >- suspend "array"
  >~ [`compile_stmt _ _ _ (Log _ _)`] >- suspend "log"
  >~ [`compile_stmt _ _ _ (Return (SOME _))`] >- suspend "return"
  >~ [`compile_stmt _ _ _ (Return NONE)`] >- suspend "return_none"
  >~ [`compile_stmts _ _ _ (_::_)`] >- suspend "cons"
  >~ [`compile_stmt _ _ _ (AnnAssign _ _ _)`] >- suspend "decl"
  >~ [`compile_stmt _ _ _ (Append _ _)`] >- suspend "append"
  >~ [`compile_stmt _ _ _ (Extend _ _)`] >- suspend "extend"
  >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _)`] >- suspend "aug"
  >~ [`compile_stmt _ _ _ (Assign (BaseTarget _) _)`] >- suspend "assign"
  >> simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> fs[cenv_avoids_operand_def, vv_avoids_operand_def]
QED

Resume emit_avoids_operand_stmts[range]:
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  simp[LET_THM, range_int_literals, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> fs[]
QED

Resume emit_avoids_operand_stmts[array]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> fs[] >>
  fs[vv_avoids_operand_def] >> avoid_stmt_tac >> fs[cenv_avoids_operand_def]
QED

Resume emit_avoids_operand_stmts[log]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  rename1 `ce.ce_event_info _ = SOME info` >> PairCases_on `info` >> simp[] >>
  avoid_stmt_tac >>
  rename1 `EVERY (vv_avoids_operand v) saved` >>
  `EVERY (vv_avoids_operand v o FST) (ZIP (saved,MAP (lowered_value_type ce) args))`
    by simp[every_vv_avoids_zip] >>
  drule every_split_log_ops >>
  disch_then (qspec_then `info2` strip_assume_tac) >>
  avoid_stmt_tac >> fs[cenv_avoids_operand_def, EVERY_MEM, rich_listTheory.EVERY_REVERSE]
QED

Resume emit_avoids_operand_stmts[return]:
  Cases_on `ce.ce_return_pc`
  >- (simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
      avoid_stmt_tac >> fs[]) >>
  rename1 `ce.ce_return_pc = SOME ret_loc` >> Cases_on `ret_loc` >>
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> fs[cenv_avoids_operand_def] >>
  rename1 `ce.ce_return_pc = SOME (PtrVar pc n)` >>
  qpat_x_assum `!n. ce.ce_return_pc <> _` (qspec_then `n` mp_tac) >> simp[]
QED

Resume emit_avoids_operand_stmts[return_none]:
  Cases_on `ce.ce_return_pc` >-
   (Cases_on `ce.ce_ctor_exit_label` >>
    Cases_on `ce.ce_nonreentrant` >> rename1 `ce.ce_nonreentrant = (_,nr_info)` >>
    PairCases_on `nr_info` >>
    simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
    avoid_stmt_tac) >>
  rename1 `ce.ce_return_pc = SOME ret_loc` >> Cases_on `ret_loc` >>
  Cases_on `ce.ce_ctor_exit_label` >> Cases_on `ce.ce_nonreentrant` >>
  rename1 `ce.ce_nonreentrant = (_,nr_info)` >> PairCases_on `nr_info` >>
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> fs[cenv_avoids_operand_def] >>
  rename1 `ce.ce_return_pc = SOME (PtrVar pc n)` >>
  qpat_x_assum `!n. ce.ce_return_pc <> _` (qspec_then `n` mp_tac) >> simp[]
QED

Resume emit_avoids_operand_stmts[cons]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> rename1 `~block_is_terminated open_cs`
  >~ [`?cs. ~block_is_terminated cs`] >- (qexists_tac `open_cs` >> simp[])
  >~ [`emit_avoids_operand v (K T) (compile_stmt env lc ty stmt)`] >-
   (qpat_x_assum `!cs ce. ~block_is_terminated cs ==> _ ==>
                     emit_avoids_operand v (K T) (compile_stmt ce lc ty stmt)`
      (qspec_then `open_cs` mp_tac) >> fs[])
  >> qpat_x_assum `!cs ce. ~block_is_terminated cs ==> _ ==>
                    emit_avoids_operand v (K T) (compile_stmts ce lc ty stmts)`
       (qspec_then `open_cs` mp_tac) >> fs[]
QED

Resume emit_avoids_operand_stmts[decl]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> rpt (CHANGED_TAC (BasicProvers.TOP_CASE_TAC >> fs[])) >>
  avoid_stmt_tac >> drule_then assume_tac cenv_avoids_operand_imm >>
  fs[vv_avoids_operand_def] >> fs[] >>
  drule_all cenv_avoids_operand_local_ptr >> strip_tac >>
  simp[]
QED

Resume emit_avoids_operand_stmts[append]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >>
  rename1 `target_reference_avoids v ref` >> PairCases_on `ref` >>
  fs[] >> avoid_stmt_tac >> fs[cenv_avoids_operand_def]
QED

Resume emit_avoids_operand_stmts[extend]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >>
  rename1 `target_reference_avoids v ref` >> PairCases_on `ref` >>
  fs[] >>
  rpt (CHANGED_TAC (BasicProvers.TOP_CASE_TAC >> simp[])) >>
  avoid_stmt_tac >>
  fs[cenv_avoids_operand_def, vv_avoids_operand_def, emit_avoids_operand_extend_array]
QED

Resume emit_avoids_operand_stmts[aug]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >>
  rename1 `FST result <> Var v` >> Cases_on `FST (SND result)` >> fs[] >>
  avoid_stmt_tac >> fs[cenv_avoids_operand_def]
QED

Resume emit_avoids_operand_stmts[assign]:
  simp[Once compile_stmt_def, fragFuelTheory.comp_bind_return, SF ETA_ss] >>
  avoid_stmt_tac >> fs[pairTheory.ELIM_UNCURRY] >>
  TRY (rename1 `FST result <> Var v` >> Cases_on `FST (SND result)` >> fs[]) >>
  avoid_stmt_tac >>
  fs[cenv_avoids_operand_def, vv_avoids_operand_def, emit_avoids_operand_clear_slots]
QED

Finalise emit_avoids_operand_stmts

Triviality emit_avoids_operand_arg_ptr_guard[simp]:
  actual <> Var v /\ parent <> Var v ==>
  emit_avoids_operand v (K T) (compile_abi_arg_ptr_guard opc actual parent)
Proof
  simp[compile_abi_arg_ptr_guard_def] >> strip_tac >> IF_CASES_TAC >> simp[] >>
  avoid_emit_tac []
QED

Triviality emit_avoids_operand_register_abi_arg:
  cenv_avoids_operand v ce /\ hi <> Var v ==>
  emit_avoids_operand v (cenv_avoids_operand v)
    (compile_register_abi_arg ce name prim dyn info bytes off opc hi adj)
Proof
  simp[compile_register_abi_arg_def, LET_THM] >> strip_tac >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_alloc_buffer,
    emit_avoids_operand_arg_ptr_guard, cj 1 emit_avoids_operand_abi_decode]) >>
  fs[cenv_avoids_operand_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[]
QED

Theorem emit_avoids_operand_positional_args:
  !args ce off. cenv_avoids_operand v ce ==>
    emit_avoids_operand v (cenv_avoids_operand v)
      (compile_register_positional_args ce args off)
Proof
  Induct >> simp[compile_register_positional_args_def] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >>
  simp[compile_register_positional_args_def] >> rpt strip_tac >>
  rpt (CHANGED_TAC (BasicProvers.TOP_CASE_TAC >> simp[])) >> gvs[] >>
  irule (avoid_bind emit_avoids_operand_register_abi_arg) >> simp[]
QED

Theorem emit_avoids_operand_guarded_body:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (K T) (compile_guarded_body ce nr key tr view ss rt)
Proof
  strip_tac >> simp[compile_guarded_body_def] >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
  conj_tac
  >- (IF_CASES_TAC >> simp[compile_nonreentrant_lock_def] >> avoid_emit_tac []) >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
  simp[cj 2 emit_avoids_operand_stmts] >>
  irule (avoid_bind emit_avoids_operand_get) >> simp[] >>
  gen_tac >> IF_CASES_TAC >> simp[] >>
  Cases_on `rt` >> simp[] >> IF_CASES_TAC >> simp[] >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[]
QED

Theorem emit_avoids_operand_fallback_body:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (K T) (compile_fallback_body ce pay nr key tr view ss rt)
Proof
  strip_tac >> simp[compile_fallback_body_def] >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
  simp[emit_avoids_operand_guarded_body] >> IF_CASES_TAC >> simp[] >>
  avoid_emit_tac []
QED

Theorem emit_avoids_operand_external_body:
  cenv_avoids_operand v ce ==>
  emit_avoids_operand v (K T)
    (compile_external_function_body ce args nr key tr view ss rt)
Proof
  strip_tac >> simp[compile_external_function_body_def] >>
  irule emit_avoids_operand_bind >> qexists_tac `cenv_avoids_operand v` >>
  simp[emit_avoids_operand_positional_args, emit_avoids_operand_guarded_body]
QED

Theorem emit_avoids_operand_entry_checks:
  emit_avoids_operand v (K T) (compile_entry_checks cds pay)
Proof
  Cases_on `pay` >> Cases_on `cds > 4` >> simp[compile_entry_checks_def] >>
  rpt (FIRST [irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[],
              CHANGED_TAC (avoid_emit_tac [])])
QED

Theorem cenv_shape_mode_avoids_operand:
  loweringShapeProps$cenv_shape_mode_ok static a ce /\ ~not_fresh_at a v ==>
  cenv_avoids_operand v ce
Proof
  simp[cenv_avoids_operand_def, loweringShapePropsTheory.cenv_shape_mode_ok_def] >>
  rpt strip_tac >>
  fs[loweringShapePropsTheory.loc_shape_ok_def,
     plain_operand_def, retpc_operand_def] >>
  res_tac >>
  fs[loweringShapePropsTheory.loc_shape_ok_def, plain_operand_def]
QED

Theorem compile_stmts_avoids_scoped_operand:
  compile_stmts ce lc ty stmts b = (x,c) /\
  loweringShapeProps$cenv_shape_mode_ok static a ce /\
  ~not_fresh_at a v /\ not_fresh_at b v ==>
  EVERY (\i. ~MEM (Var v) i.inst_operands) (added_insts b c)
Proof
  strip_tac >> drule_all cenv_shape_mode_avoids_operand >> strip_tac >>
  drule (cj 2 emit_avoids_operand_stmts) >>
  disch_then (qspecl_then [`lc`,`ty`,`stmts`] mp_tac) >>
  simp[emit_avoids_operand_def] >> metis_tac[]
QED

Theorem emit_avoids_operand_constructor_epilogue:
  imm <> Var v ==>
  emit_avoids_operand v (K T) (compile_constructor_epilogue runtime_size cap imm)
Proof
  simp[compile_constructor_epilogue_def] >> strip_tac >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer] >> fs[]
QED

Theorem emit_avoids_operand_selector_case:
  method <> Var v /\ emit_avoids_operand v (K T) action ==>
  emit_avoids_operand v (K T) (compile_selector_case method sel lbl action)
Proof
  strip_tac >> simp[compile_selector_case_def] >>
  irule (avoid_bind emit_avoids_operand_emit_op) >> simp[] >>
  gen_tac >> strip_tac >> BETA_TAC >>
  irule (avoid_bind emit_avoids_operand_fresh_label) >> simp[] >>
  rpt strip_tac >>
  rpt (irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[])
QED

Triviality emit_avoids_operand_create_kwargs:
  !specs. emit_avoids_operand v (EVERY (\(_,ptr,_,_). ptr <> Var v))
    (compile_create_kwarg_allocas ce specs)
Proof
  Induct >> simp[compile_create_kwarg_allocas_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_create_kwarg_allocas_def] >>
  avoid_emit_tac [avoid_bind emit_avoids_operand_alloc_buffer] >>
  irule emit_avoids_operand_bind >>
  qexists_tac `EVERY (\(_,ptr,_,_). ptr <> Var v)` >> simp[]
QED

Triviality emit_avoids_operand_init_kwargs:
  !vars off n hi. cenv_avoids_operand v ce /\
    EVERY (\(_,ptr,_,_). ptr <> Var v) vars ==>
    emit_avoids_operand v (K T) (compile_init_kwargs ce vars off n hi)
Proof
  Induct >> simp[compile_init_kwargs_def] >>
  gen_tac >> PairCases_on `h` >> simp[compile_init_kwargs_def, LET_THM] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  avoid_emit_tac (map avoid_bind [emit_avoids_operand_arg_ptr_guard,
    cj 1 emit_avoids_operand_abi_decode,
    emit_avoids_operand_store_bytestring, cj 1 emit_avoids_operand_typed_copy]) >>
  simp[cj 1 emit_avoids_operand_compile_expr, cj 1 emit_avoids_operand_abi_decode,
       cj 1 emit_avoids_operand_typed_copy] >>
  irule emit_avoids_operand_bind >> qexists_tac `\op. op <> Var v` >>
  simp[cj 1 emit_avoids_operand_compile_expr, emit_avoids_operand_lower_value] >>
  rpt strip_tac >>
  irule emit_avoids_operand_bind >> qexists_tac `K T : unit -> bool` >> simp[] >>
  rpt IF_CASES_TAC >> simp[cj 1 emit_avoids_operand_typed_copy]
QED

Triviality emit_avoids_operand_group_entries:
  !entries. method <> Var v /\ cenv_avoids_operand v common.ec_env /\
    EVERY (\(_,ptr,_,_). ptr <> Var v) vars ==>
    emit_avoids_operand v (K T) (compile_group_entries method entries common vars off)
Proof
  Induct >> simp[compile_group_entries_def] >>
  gen_tac >> PairCases_on `h` >> simp[Once compile_group_entries_def] >>
  rpt strip_tac >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[] >>
  irule emit_avoids_operand_selector_case >> simp[compile_entry_point_kwargs_def] >>
  rpt (irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
       simp[emit_avoids_operand_entry_checks, emit_avoids_operand_init_kwargs])
QED

Definition external_job_avoids_operand_def:
  external_job_avoids_operand v job <=>
    case job of
      ExternalLegacyJob (k,ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
        cenv_avoids_operand v ce
    | ExternalCommonJob common vars =>
        cenv_avoids_operand v (compile_register_kwarg_vars common.ec_env vars)
End

Triviality register_kwarg_vars_avoids_operand:
  !vars ce. cenv_avoids_operand v ce /\
    EVERY (\(_,ptr,_,_). ptr <> Var v) vars ==>
    cenv_avoids_operand v (compile_register_kwarg_vars ce vars)
Proof
  Induct >> simp[compile_register_kwarg_vars_def] >>
  qx_gen_tac `var` >> PairCases_on `var` >>
  simp[compile_register_kwarg_vars_def] >> rpt strip_tac >>
  first_x_assum irule >> simp[cenv_avoids_operand_def, FLOOKUP_UPDATE] >>
  rw[] >> fs[cenv_avoids_operand_def]
QED

Theorem emit_avoids_operand_external_groups:
  !groups. method <> Var v /\
    EVERY (\g. case g of
        ExternalSingle sel (lbl,ce,args,cds,pay,nr,key,tr,vw,ss,rt) =>
          cenv_avoids_operand v ce
      | ExternalDefaults common entries specs off =>
          cenv_avoids_operand v common.ec_env) groups ==>
    emit_avoids_operand v (EVERY (external_job_avoids_operand v))
      (compile_external_groups method groups)
Proof
  Induct >> simp[compile_external_groups_def] >>
  Cases >-
    (rename1 `ExternalSingle sel pkg` >> PairCases_on `sel` >> PairCases_on `pkg` >>
     simp[compile_external_groups_def, compile_external_fn_body_def] >> strip_tac >>
     irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >> simp[] >>
     irule emit_avoids_operand_selector_case >> simp[] >>
     irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
     simp[emit_avoids_operand_entry_checks, emit_avoids_operand_external_body]) >>
  simp[compile_external_groups_def] >> rpt strip_tac >>
  irule emit_avoids_operand_bind >>
  qexists_tac `EVERY (\(_,ptr,_,_). ptr <> Var v)` >>
  simp[emit_avoids_operand_create_kwargs] >> rpt strip_tac >>
  irule (Q.INST [`P` |-> `K T`] emit_avoids_operand_ignore) >>
  simp[emit_avoids_operand_group_entries] >>
  irule emit_avoids_operand_bind >>
  qexists_tac `EVERY (external_job_avoids_operand v)` >>
  simp[external_job_avoids_operand_def, register_kwarg_vars_avoids_operand]
QED
