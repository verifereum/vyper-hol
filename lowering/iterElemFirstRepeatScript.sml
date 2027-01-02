Theory iterElemFirstRepeat
Ancestors
  typedStoreLoopRegions wordCopyFirstRepeat loweringCopyLoopRegions
  stmtLowering context compileEnv venomInst venomState list arithmetic

val compose = rpt (FIRST [
  irule lowering_copy_region_action_bind >> simp[] >> rpt gen_tac,
  irule lowering_copy_region_action_ignore_bind >> simp[]]) >> simp[];

Triviality ordinary_load_copy_action[simp]:
  MEM opc [SLOAD;TLOAD;CALLDATALOAD;ILOAD;DLOAD;CALLDATACOPY] ==>
  lowering_copy_region_action (emit_op opc ops) /\ lowering_copy_region_action (emit_void opc ops)
Proof
  strip_tac >> irule lowering_copy_region_action_emit >>
  gvs[get_successors_def, mk_inst_def, is_terminator_def]
QED

Triviality immutable_word_action[simp]:
  lowering_copy_region_action (compile_imm_load_word ctor imm src_op)
Proof
  Cases_on `ctor` >> Cases_on `imm` >> simp[compile_imm_load_word_def] >> compose
QED

Theorem ptr_load_loop_region_action[simp]:
  lowering_copy_region_action (compile_ptr_load ctor imm loc src_op)
Proof
  Cases_on `loc` >> simp[compile_ptr_load_def]
QED

Triviality lit_offset_loop_region_action[simp]:
  lowering_copy_region_action (compile_lit_byte_offset opnd off)
Proof
  Cases_on `off = 0` >> Cases_on `opnd` >> simp[compile_lit_byte_offset_def]
QED

Theorem immutable_copy_loop_region_action[simp]:
  !n off. lowering_copy_region_action (compile_imm_copy_to_memory ctor imm src dst n off)
Proof
  Induct >> simp[compile_imm_copy_to_memory_def] >>
  gen_tac >> compose
QED

Triviality word_copy_action[simp]:
  lowering_copy_region_action (compile_slot_to_memory src dst n loc)
Proof
  simp[compile_slot_to_memory_def, compile_word_copy_loop_def, compile_word_copy_loop_op_def]
QED

Theorem store_memory_loop_region_action[simp]:
  lowering_copy_region_action (compile_store_memory ce src dst dt st)
Proof
  simp[compile_store_memory_def] >>
  rpt IF_CASES_TAC >> simp[cj 1 typed_store_loop_region_actions]
  >- (simp[compile_store_bytestring_def,
           SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                                fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def] >>
      rpt (FIRST [irule lowering_copy_region_action_bind >> conj_tac,
                  gen_tac, CHANGED_TAC (simp[])])) >>
  Cases_on `type_memory_bytes ce dt` >> simp[compile_copy_memory_def]
QED

Theorem iter_elem_loop_region_action[simp]:
  lowering_copy_region_action (compile_iter_elem_copy ce src dst n loc slots dt st)
Proof
  Cases_on `slots` >> Cases_on `n` >> Cases_on `loc` >>
  simp[compile_iter_elem_copy_def, compile_copy_memory_def] >>
  rpt IF_CASES_TAC >> simp[] >> compose
QED
