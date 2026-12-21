Theory externalCallFirstRepeat
Ancestors
  branchPairFirstRepeat callRevertFirstRepeat abiValueRowsFirstRepeat abiDecodeFirstRepeat
  exprValueFirstRepeat iterElemFirstRepeat loweringCopyLoopRegions abiDecoderContract abiEncoder
  exprLowering compileEnv context emitHelper venomInst list
Libs
  monadsyntax

val () = monadsyntax.enable_monadsyntax ();

Theorem default_return_path_region_action[simp]:
  lowering_copy_region_action
    (compile_default_return_path ce rt dt buf result default_op addr skip mn mx info)
Proof
  `compile_default_return_path ce rt dt buf result default_op addr skip mn mx info =
    do rds <- emit_op RETURNDATASIZE [];
       test <- emit_op ISZERO [rds];
       d <- fresh_label "extcall_default";
       p <- fresh_label "extcall_decode";
       j <- fresh_label "extcall_exit";
       emit_inst JNZ [test; Label d; Label p] [];
       new_block d;
       do compile_store_memory ce default_op result rt dt;
          if skip then comp_return () else compile_extcodesize_check addr od;
       emit_inst JMP [Label j] [];
       new_block p;
       do bytes <- compile_return_value_decode mn mx;
          hi <- emit_op ADD [buf; bytes];
          compile_abi_decode_to_buf result buf MLOAD (Lit 0w) hi info od;
       emit_inst JMP [Label j] [];
       new_block j;
       comp_return result od` by
    simp[compile_default_return_path_def, comp_ignore_bind_def, comp_bind_assoc] >>
  pop_assum SUBST1_TAC >> irule lowering_copy_region_action_bind >> simp[] >> gen_tac >>
  irule emit_op_region_bind_nonlabel >>
  simp[get_successors_def, mk_inst_def, is_terminator_def] >> rpt strip_tac >>
  irule branch_pair_region_action >> simp[] >> conj_tac
  >- (irule lowering_copy_region_action_ignore_bind >> Cases_on `skip` >> simp[]) >>
  irule lowering_copy_region_action_bind >> simp[] >> gen_tac >>
  irule lowering_copy_region_action_bind >>
  simp[abi_decode_loop_region_actions, abi_decode_source_opcode_def] >>
  irule lowering_copy_region_action_emit >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED

Triviality external_call_success_region:
  (!success. get_label success = NONE ==> lowering_copy_region_action (k success)) ==>
  lowering_copy_region_action
    (comp_bind (if use_staticcall then emit_op STATICCALL static_ops else emit_op CALL call_ops) k)
Proof
  Cases_on `use_staticcall` >> simp[] >> strip_tac >> irule emit_op_region_bind_nonlabel >>
  simp[get_successors_def, mk_inst_def, is_terminator_def]
QED

Theorem external_call_kwargs_region_action[simp]:
  lowering_copy_region_action
    (compile_external_call_kwargs ce addr av ats az mid rz mn bytes
      use_staticcall value gas skip has_default default_op rt dt info)
Proof
  simp[compile_external_call_kwargs_def, LET_THM, comp_ignore_bind_def, comp_bind_assoc] >>
  rpt (FIRST [
    irule (REWRITE_RULE [comp_ignore_bind_def, comp_bind_assoc] call_revert_then_region_action) >> simp[],
    irule external_call_success_region >> simp[],
    irule lowering_copy_region_action_bind >> simp[abi_decode_loop_region_actions, abi_decode_source_opcode_def],
    conj_tac, gen_tac, disch_tac,
    COND_CASES_TAC >> simp[]])
QED
