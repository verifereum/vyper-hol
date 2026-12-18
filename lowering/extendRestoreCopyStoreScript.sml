Theory extendRestoreCopyStore
Ancestors
  extendRestoreDecodeCopy pointerConfinedDefs compilerInstructionSuffix
  loweringShapeDefs exprLoweringProps context compileEnv emitHelper venomInst list pred_set

Definition extend_copy_store_values_def:
  extend_copy_store_values P insts <=>
    !i dst x. MEM i insts /\ MEM i.inst_opcode [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] /\
      i.inst_operands = [dst; Var x] ==> x NOTIN P
End

Definition extend_copy_stores_def:
  extend_copy_stores P post m <=>
    !a x b. m a = (x,b) ==> ci_mono a b /\
      (extend_copy_reads P (added_insts a b) ==>
       post x /\ extend_copy_store_values P (added_insts a b))
End

Theorem extend_copy_stores_bind:
  extend_copy_stores P pre m /\ (!x. pre x ==> extend_copy_stores P post (k x)) /\
  (!x a. ci_mono a (SND (k x a))) ==>
  extend_copy_stores P post (comp_bind m k)
Proof
  simp[extend_copy_stores_def] >> strip_tac >> rpt gen_tac >>
  Cases_on `m a` >> rename1 `m a = (v,c)` >>
  gvs[comp_bind_def] >> strip_tac >>
  `ci_mono a c /\ ci_mono c b` by metis_tac[pairTheory.SND] >>
  conj_tac >- metis_tac[ci_mono_trans] >>
  `cs_extends a c /\ cs_extends c b` by fs[ci_mono_def] >>
  drule_all added_insts_append >> disch_then SUBST1_TAC >>
  `!xs ys. extend_copy_reads P (xs ++ ys) <=>
           extend_copy_reads P xs /\ extend_copy_reads P ys` by
    (simp[extend_copy_reads_def, MEM_APPEND] >> metis_tac[]) >>
  `!xs ys. extend_copy_store_values P (xs ++ ys) <=>
           extend_copy_store_values P xs /\ extend_copy_store_values P ys` by
    (simp[extend_copy_store_values_def, MEM_APPEND] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

Theorem extend_copy_stores_bind_any:
  extend_copy_stores P (K T) m /\ (!x. extend_copy_stores P post (k x)) ==>
  extend_copy_stores P post (comp_bind m k)
Proof
  strip_tac >>
  irule (Q.INST [`pre` |-> `K T`] extend_copy_stores_bind) >> simp[] >>
  fs[extend_copy_stores_def] >> rpt gen_tac >>
  Cases_on `k x a` >> metis_tac[pairTheory.SND]
QED

Theorem extend_copy_stores_ignore:
  extend_copy_stores P (K T) m /\ extend_copy_stores P post n ==>
  extend_copy_stores P post (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, extend_copy_stores_bind_any]
QED

Theorem extend_copy_stores_from_no_store:
  (!a. ci_mono a (SND (m a)) /\
    EVERY (\i. ~MEM i.inst_opcode [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE])
      (added_insts a (SND (m a)))) ==>
  extend_copy_stores P (K T) m
Proof
  simp[extend_copy_stores_def, extend_copy_store_values_def, EVERY_MEM] >>
  metis_tac[pairTheory.SND]
QED

Theorem extend_copy_stores_return[simp]:
  extend_copy_stores P post (comp_return x) <=> post x
Proof
  simp[extend_copy_stores_def, extend_copy_store_values_def, extend_copy_reads_def,
       comp_return_def, ci_mono_def, cs_extends_def, added_insts_def]
QED

Theorem extend_copy_stores_skips[simp]:
  extend_copy_stores P (K T) (fresh_var) /\
  extend_copy_stores P (K T) (fresh_label tag) /\
  extend_copy_stores P (K T) (new_block lbl)
Proof
  rpt conj_tac >> irule extend_copy_stores_from_no_store >>
  simp[ci_mono_fresh_var, ci_mono_fresh_label, ci_mono_new_block,
       fresh_var_def, fresh_label_def, new_block_def, added_insts_def, state_insts_def,
       all_blocks_def, DROP_APPEND, DROP_LENGTH_TOO_LONG]
QED

Theorem extend_copy_stores_emit[simp]:
  ~MEM opc [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] ==>
  extend_copy_stores P (K T) (emit_op opc ops) /\
  extend_copy_stores P (K T) (emit_inst opc ops outs) /\
  extend_copy_stores P (K T) (emit_void opc ops)
Proof
  strip_tac >> rpt conj_tac >> irule extend_copy_stores_from_no_store >> gen_tac
  >- (Cases_on `emit_op opc ops a` >> drule added_insts_emit_op >>
      strip_tac >> gvs[mk_inst_def])
  >- (Cases_on `emit_inst opc ops outs a` >> drule added_insts_emit_inst >>
      strip_tac >> gvs[mk_inst_def]) >>
  Cases_on `emit_void opc ops a` >> drule added_insts_emit_void >>
  strip_tac >> gvs[mk_inst_def]
QED

Theorem extend_copy_stores_store[simp]:
  MEM opc [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] /\
  (!x. val = Var x ==> x NOTIN P) ==>
  extend_copy_stores P (K T) (emit_void opc [dst; val])
Proof
  simp[extend_copy_stores_def] >> rpt strip_tac >>
  drule added_insts_emit_void >> simp[extend_copy_store_values_def, mk_inst_def]
QED

Theorem extend_copy_stores_op_result:
  ~MEM opc [MSTORE; MSTORE8; ISTORE; SSTORE; TSTORE] /\ opc <> ASSIGN /\
  (is_pointer_preserving_op opc ==> !x. MEM (Var x) ops ==> x NOTIN P) ==>
  extend_copy_stores P (\out. !x. out = Var x ==> x NOTIN P) (emit_op opc ops)
Proof
  simp[extend_copy_stores_def] >> rpt strip_tac >>
  drule added_insts_emit_op >> strip_tac >>
  gvs[extend_copy_store_values_def, extend_copy_reads_def, mk_inst_def] >>
  metis_tac[]
QED

Theorem extend_copy_stores_clean_bind:
  extend_copy_stores P (\out. !x. out = Var x ==> x NOTIN P) m /\
  (!out. (!x. out = Var x ==> x NOTIN P) ==> extend_copy_stores P post (k out)) /\
  (!out a. ci_mono a (SND (k out a))) ==>
  extend_copy_stores P post (comp_bind m k)
Proof
  strip_tac >> irule extend_copy_stores_bind >> simp[] >>
  qexists_tac `\out. !x. out = Var x ==> x NOTIN P` >> simp[]
QED

val split_copy_stores =
  rpt (FIRST [irule extend_copy_stores_bind_any,
              irule extend_copy_stores_ignore, conj_tac] >>
       simp[] >> rpt gen_tac);

Theorem extend_copy_stores_copy_primitives[simp]:
  extend_copy_stores P (K T) (compile_copy_memory dst src nbytes) /\
  extend_copy_stores P (K T) (compile_copy_memory_dynamic dst src len) /\
  extend_copy_stores P (K T) (compile_with_byte_offset dst off) /\
  extend_copy_stores P (K T) (compile_store_bytestring src dst) /\
  extend_copy_stores P (K T) (compile_bytestring_word_count src)
Proof
  Cases_on `nbytes` >>
  simp[compile_copy_memory_def, compile_copy_memory_dynamic_def,
       compile_with_byte_offset_def, compile_store_bytestring_def,
       compile_bytestring_copy_len_def, compile_bytestring_word_count_def,
       comp_bind_assoc] >>
  rpt (conj_tac ORELSE IF_CASES_TAC ORELSE
       (irule extend_copy_stores_bind_any >> simp[] >> rpt gen_tac)) >> simp[]
QED

Theorem extend_copy_stores_ptr_load:
  extend_copy_stores P (\out. !x. out = Var x ==> x NOTIN P)
    (compile_ptr_load ctor imm loc addr)
Proof
  Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_load_def, compile_imm_load_word_def] >>
  split_copy_stores >>
  simp[extend_copy_stores_op_result, is_pointer_preserving_op_def]
QED

Theorem extend_copy_stores_ptr_store[simp]:
  (!x. w = Var x ==> x NOTIN P) ==>
  extend_copy_stores P (K T) (compile_ptr_store ctor imm loc addr w)
Proof
  strip_tac >> Cases_on `loc` >> Cases_on `ctor` >> Cases_on `imm` >>
  simp[compile_ptr_store_def, compile_imm_store_word_def] >>
  split_copy_stores
QED

Theorem extend_copy_stores_slot_bookends[simp]:
  extend_copy_stores P (K T) (begin_slot_loop prefix count_op) /\
  extend_copy_stores P (K T) (end_slot_loop loop_vars)
Proof
  PairCases_on `loop_vars` >> simp[begin_slot_loop_def, end_slot_loop_def] >>
  split_copy_stores
QED

Theorem extend_copy_stores_bind_mload:
  (!out. (!x. out = Var x ==> x NOTIN P) ==> extend_copy_stores P post (k out)) /\
  (!out a. ci_mono a (SND (k out a))) ==>
  extend_copy_stores P post (comp_bind (emit_op MLOAD [src]) k)
Proof
  strip_tac >> irule extend_copy_stores_clean_bind >>
  simp[extend_copy_stores_op_result, is_pointer_preserving_op_def]
QED

Theorem extend_copy_stores_bind_ptr_load:
  (!out. (!x. out = Var x ==> x NOTIN P) ==> extend_copy_stores P post (k out)) /\
  (!out a. ci_mono a (SND (k out a))) ==>
  extend_copy_stores P post (comp_bind (compile_ptr_load ctor imm loc addr) k)
Proof
  strip_tac >> irule extend_copy_stores_clean_bind >> simp[extend_copy_stores_ptr_load]
QED

val copy_store_mono =
  [ci_mono_emit_op, ci_mono_emit_inst, ci_mono_emit_void, ci_mono_fresh_var,
   ci_mono_fresh_label, ci_mono_new_block, ci_mono_compile_ptr_store,
   ci_mono_compile_copy_memory_dynamic, ci_mono_typed_memory_family];

val split_stores =
  rpt (FIRST [irule extend_copy_stores_bind_mload,
              irule extend_copy_stores_bind_ptr_load,
              irule extend_copy_stores_bind_any,
              irule extend_copy_stores_ignore,
              strip_tac, IF_CASES_TAC] >>
       fs[]) >>
  rpt (FIRST [irule ci_mono_bind, irule ci_mono_ignore_bind, IF_CASES_TAC] >>
       rpt conj_tac >> rpt gen_tac >> simp[]) >>
  simp (ci_mono_comp_return :: copy_store_mono);

Theorem extend_copy_stores_word_loop[simp]:
  extend_copy_stores P (K T)
    (compile_word_copy_loop_base src dst count_op load_loc store_loc ctor imm)
Proof
  simp[compile_word_copy_loop_base_def] >> split_stores
QED

Theorem extend_typed_copy_stores:
  (!ce dst dty src sty P. extend_copy_stores P (K T) (compile_store_memory_typed ce dst dty src sty)) /\
  (!ce dst src dtys stys doff soff P.
     extend_copy_stores P (K T) (compile_typed_copy_fields ce dst src dtys stys doff soff)) /\
  (!ce dst dty src sty n P.
     extend_copy_stores P (K T) (compile_copy_sarray_typed ce dst dty src sty n)) /\
  (!ce dst dty cap src sty P.
     extend_copy_stores P (K T) (compile_copy_dynarray_typed ce dst dty cap src sty)) /\
  (!ce dst src dfs sfs doff soff P.
     extend_copy_stores P (K T) (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `is_word_type dty`
      >- (simp[Once compile_store_memory_typed_def] >> split_stores) >>
      Cases_on `is_bytestring_type dty /\ is_bytestring_type sty`
      >- simp[Once compile_store_memory_typed_def] >>
      Cases_on `acyclic_struct_metadata ce.ce_struct_fields`
      >- (Cases_on `dty` >> Cases_on `sty` >>
          TRY (rename1 `extend_copy_stores _ _ (compile_store_memory_typed _ _ (ArrayT _ bd) _ (ArrayT _ bs))` >>
               Cases_on `bd` >> Cases_on `bs`) >>
          gvs[] >> simp[Once compile_store_memory_typed_def] >> fs[]) >>
      simp[Once compile_store_memory_typed_def])
  >- simp[Once compile_store_memory_typed_def]
  >- simp[Once compile_store_memory_typed_def]
  >- (rpt gen_tac >> strip_tac >> gen_tac >>
      simp[Once compile_store_memory_typed_def] >> split_stores)
  >- (rpt gen_tac >> strip_tac >> gen_tac >>
      simp[Once compile_store_memory_typed_def] >> split_stores)
  >- (rpt gen_tac >> strip_tac >> gen_tac >>
      simp[Once compile_store_memory_typed_def] >> split_stores)
  >- simp[Once compile_store_memory_typed_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_memory_typed_def] >>
  Cases_on `ALOOKUP sfs name` >> gvs[]
  >- split_stores >>
  rename1 `SOME pair` >> PairCases_on `pair` >> gvs[] >>
  split_stores
QED


Theorem extend_copy_outputs_mono:
  extend_copy_outputs [] m ==> !a. ci_mono a (SND (m a))
Proof
  simp[extend_copy_outputs_def, extend_copy_output_frame_def]
QED

Theorem extend_copy_stores_slot_primitives[simp]:
  extend_copy_stores P (K T) (compile_lit_byte_offset ptr_op off) /\
  extend_copy_stores P (K T) (compile_memory_to_storage src slot n) /\
  extend_copy_stores P (K T) (compile_memory_to_transient src slot n)
Proof
  Cases_on `ptr_op` >>
  simp[compile_lit_byte_offset_def, compile_memory_to_storage_def,
       compile_memory_to_transient_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def] >>
  split_stores
QED

Theorem extend_slot_copy_stores:
  (!ce src slot ty t P. extend_copy_stores P (K T) (compile_store_slots ce src slot ty t)) /\
  (!ce src slot ms off so t P.
     extend_copy_stores P (K T) (compile_store_slots_members ce src slot ms off so t)) /\
  (!ce src slot elem count_op t P.
     extend_copy_stores P (K T) (compile_copy_elements_to_slots ce src slot elem count_op t))
Proof
  ho_match_mp_tac compile_store_slots_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `ty` >>
      TRY (rename1 `extend_copy_stores _ _ (compile_store_slots _ _ _ (ArrayT _ bd) _)` >>
           Cases_on `bd`) >>
      simp[Once compile_store_slots_def, compile_word_copy_loop_op_def] >>
      split_stores >>
      rpt gen_tac >> irule extend_copy_outputs_mono >>
      simp[extend_slot_copy_outputs])
  >- simp[Once compile_store_slots_def]
  >- (rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_slots_def] >>
      split_stores) >>
  rpt gen_tac >> strip_tac >> gen_tac >> simp[Once compile_store_slots_def] >>
  split_stores
QED


Theorem extend_copy_stores_bind_add:
  (!x. MEM (Var x) [lhs; rhs] ==> x NOTIN P) /\
  (!out. (!x. out = Var x ==> x NOTIN P) ==> extend_copy_stores P post (k out)) /\
  (!out a. ci_mono a (SND (k out a))) ==>
  extend_copy_stores P post (comp_bind (emit_op ADD [lhs; rhs]) k)
Proof
  strip_tac >> irule extend_copy_stores_clean_bind >>
  simp[extend_copy_stores_op_result]
QED


Theorem extend_copy_stores_mono:
  extend_copy_stores P post m ==> !a. ci_mono a (SND (m a))
Proof
  simp[extend_copy_stores_def] >> strip_tac >> gen_tac >>
  Cases_on `m a` >> metis_tac[pairTheory.SND]
QED

