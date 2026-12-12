Theory venomVarDomain
Ancestors
  venomExecProofs venomExecSemantics venomState venomInst finite_map list

Theorem exec_pure_vars_grow[local]:
  exec_pure1 f1 inst s = OK s' \/ exec_pure2 f2 inst s = OK s' \/
  exec_pure3 f3 inst s = OK s' \/ exec_read0 f0 inst s = OK s' \/
  exec_read1 rf inst s = OK s' \/ exec_gas inst s = OK s' ==>
  FDOM s.vs_vars SUBSET FDOM s'.vs_vars
Proof
  simp[exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read0_def,
       exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[update_var_def, FDOM_FUPDATE, pred_setTheory.SUBSET_DEF]
QED

Theorem step_inst_base_vars_grow[local]:
  step_inst_base inst s = OK s' /\ ~is_terminator inst.inst_opcode ==>
  FDOM s.vs_vars SUBSET FDOM s'.vs_vars
Proof
  strip_tac >> Cases_on `inst.inst_opcode` >> fs[is_terminator_def] >>
  qpat_x_assum `step_inst_base inst s = _` mp_tac >>
  asm_simp_tac bool_ss [step_inst_base_opcode_eqs] >> strip_tac >>
  FIRST (map (fn th => drule th >> simp[])
    (CONJUNCTS (SIMP_RULE bool_ss [DISJ_IMP_THM] exec_pure_vars_grow)) @ [ALL_TAC]) >>
  gvs[exec_write2_def, exec_alloca_def, AllCaseEqs()] >>
  gvs[exec_ext_call_def, exec_delegatecall_def, exec_create_def, AllCaseEqs()] >>
  TRY (qpat_x_assum `extract_venom_result _ _ _ _ _ = SOME _` mp_tac >>
       simp[extract_venom_result_def, AllCaseEqs()] >> strip_tac) >>
  gvs[update_var_def, mstore_def, sstore_def, tstore_def, mstore8_def,
      istore_def, mcopy_def, write_memory_with_expansion_def, FDOM_FUPDATE,
      pred_setTheory.SUBSET_DEF]
QED

Theorem step_inst_vars_grow:
  step_inst fuel ctx inst s = OK s' ==>
  FDOM s.vs_vars SUBSET FDOM s'.vs_vars
Proof
  strip_tac >> Cases_on `is_terminator inst.inst_opcode`
  >- (drule_all step_terminator_preserves_vars >>
      simp[pred_setTheory.SUBSET_DEF, lookup_var_def, GSYM FLOOKUP_DEF] >>
      metis_tac[flookup_thm]) >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (gvs[Once step_inst_def] >> BasicProvers.every_case_tac >> gvs[] >>
      Cases_on `i.iret_adopt_fmp` >> gvs[adopt_return_fmp_def] >>
      imp_res_tac bind_outputs_fdom >> gvs[merge_callee_state_def] >> simp[pred_setTheory.SUBSET_DEF]) >>
  fs[step_inst_non_invoke] >> drule_all step_inst_base_vars_grow >> simp[]
QED
