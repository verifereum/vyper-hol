Theory fmpRestoreRuntime
Ancestors
  ptrDiscipline codegenRel venomExecSemantics venomState venomInst finite_map list pred_set

Theorem setfmp_var_execution:
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] ==>
  (step_inst_base i s = OK post <=>
    ?w. lookup_var v s = SOME w /\ post = s with vs_fmp := w)
Proof
  strip_tac >> pure_once_rewrite_tac[step_inst_base_def] >>
  asm_rewrite_tac[opcode_case_def] >> simp[eval_operand_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem setfmp_var_taint:
  i.inst_opcode = SETFMP /\ i.inst_operands = [Var v] /\ i.inst_outputs = [] ==>
  step_taint i s (s with vs_fmp := w) tn =
  tn with t_mem := tn.t_mem UNION {b | w2n s.vs_fmp <= b /\ b < w2n w}
Proof
  strip_tac >>
  `new_site_bytes s (s with vs_fmp := w) = {b | w2n s.vs_fmp <= b /\ b < w2n w}` by
    (simp[new_site_bytes_def, EXTENSION, FLOOKUP_DEF] >> metis_tac[]) >>
  simp[step_taint_def, mem_taint_def, step_writes_def, source_memory_write_ranges_def,
       written_taint_def, adopt_reset_def, store_taint_def, imm_taint_def, range_bytes_def,
       set_var_taint_def, taint_component_equality, DRESTRICT_UNIV]
QED
