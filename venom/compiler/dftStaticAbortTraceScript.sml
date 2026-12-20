Theory dftStaticAbortTrace
Ancestors
  dftGasInvFlexibleTrace dftGasInvOracleFrame dftGasOracleDefs passSharedFrame
  staticAbortDefs venomExecSemantics venomInst venomState list

Theorem inv_static_step_no_writes:
  s.vs_call_ctx.cc_static /\ ev_step orc p d fuel ctx inst s = OK u ==>
  ~static_abort_terminal_opcode inst.inst_opcode
Proof
  PURE_REWRITE_TAC [static_abort_terminal_opcode_def] >>
  strip_tac >> Cases_on `inst.inst_opcode = LOG`
  >- (gvs[Once ev_step_def, Once step_inst_def] >>
      metis_tac[log_ok_not_static]) >>
  strip_tac >>
  gvs[Once ev_step_def, Once step_inst_def] >>
  gvs[step_inst_base_opcode_eqs] >>
  Cases_on `eval_operands inst.inst_operands s` >>
  gvs[exec_write2_def, AllCaseEqs()] >>
  gvs[eval_operands_def]
QED

Theorem inv_static_ftrace_no_writes:
  !xs s t. s.vs_call_ctx.cc_static /\ inv_ev_ftrace orc p d ctx xs s t ==>
  EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode) xs
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt gen_tac >> strip_tac >>
  `~static_abort_terminal_opcode h.inst_opcode` by
    metis_tac[inv_static_step_no_writes] >>
  `u.vs_call_ctx = s.vs_call_ctx` by metis_tac[inv_ev_step_call_ctx] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`] mp_tac) >>
  gvs[]
QED
