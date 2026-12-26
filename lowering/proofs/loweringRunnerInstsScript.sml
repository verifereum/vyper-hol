Theory loweringRunnerInsts
Ancestors
  list vyperCompiler loweringPackageInsts loweringShapeDefs

Theorem run_lowering_every_inst:
  run_lowering selectors externals internals fallback rp buckets metadata
    dense entry_info entry = SOME unit /\
  EVERY P (state_insts (SND (compile_generate_runtime selectors externals
    internals fallback rp.rpol_frontend_dispatch buckets metadata dense
    entry_info (initial_compile_state entry)))) ==>
  EVERY (\fn. EVERY P (fn_insts fn)) unit.cu_context.ctx_functions
Proof
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >> drule_all extract_context_with_internals_every >> simp[]
QED

Theorem run_grouped_lowering_every_inst:
  run_grouped_lowering groups internals fallback rp entry = SOME unit /\
  EVERY P (state_insts (SND (compile_generate_grouped_runtime groups internals
    fallback (initial_compile_state entry)))) ==>
  EVERY (\fn. EVERY P (fn_insts fn)) unit.cu_context.ctx_functions
Proof
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >> drule_all extract_context_with_internals_every >> simp[]
QED

Theorem run_deploy_lowering_every_inst:
  run_deploy_lowering has_ctor rp runtime_bc imm_len args data_size internals
    cenv stmts payable nonreentrant key transient entry = SOME unit /\
  EVERY P (state_insts (SND (compile_generate_deploy has_ctor (LENGTH runtime_bc)
    imm_len args data_size internals cenv stmts payable nonreentrant
    key transient (initial_compile_state entry)))) ==>
  EVERY (\fn. EVERY P (fn_insts fn)) unit.cu_context.ctx_functions
Proof
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[install_immutable_reservation_def] >>
  drule_all extract_context_with_internals_every >> simp[]
QED
