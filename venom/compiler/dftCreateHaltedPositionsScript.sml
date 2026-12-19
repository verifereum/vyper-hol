Theory dftCreateHaltedPositions
Ancestors
  dftCreateWalkReference dftCrossedCreateFields dftCreateHaltPrefix dftCreateHaltSchedule
  createHaltRun createHaltRunPin createHaltRunUnclip createHaltDefs dftGasAheadDefs
  dftGasInvInversion dftGasInvTraceOrder dftGasInvFlexibleTrace dftGasInvCreateCrossing
  dftGasInvPrefixReach dftGasToListReachBoundary dftGasRequestObservation dftGasOracleDefs
  dftGasInvCallBoundary concretizeLayoutRequestRelations jointRequestCut
  dftLifting[qualified] dftRunRel dftWf dftScheduleOrder dftStructural dftCorrectness
  dftDefs passSharedDefs
  o1PassContract o2PassContract unitShapeDefs contextCodegenRel lowerDloadPtrCreateInterfaces
  venomExecSemantics venomExecProofs venomInstProofs1 venomState venomInst venomWf
  venomEffects venomCallOracleDefs oracleExecProps extCallOracle vfmConstants
  arithmetic list rich_list sorting pred_set words

Overload create_at[local] = ``\i. MEM i.inst_opcode [CREATE; CREATE2]``

Overload retained_requests[local] =
  ``\s r. !u. (r = OK u \/ ?ret. r = IntRet ret u) ==> s.vs_requests <<= u.vs_requests``

Triviality halted_event_requests_prefix:
  (!orc p d f C i s. retained_requests s (ev_step orc p d f C i s)) /\
  (!orc p d f C bb s. retained_requests s (ev_block orc p d f C bb s)) /\
  (!orc p d f C fn s. retained_requests s (ev_blocks orc p d f C fn s))
Proof
  BETA_TAC >> ho_match_mp_tac ev_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block" >>
  suspend "blocks"
QED

Resume halted_event_requests_prefix[step]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  rename1 `ev_step orc p d fuel ctx inst s = OK u` >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (once_rewrite_tac[ev_step_def] >>
      simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
      drule_all_then assume_tac (Q.ISPEC `\s:venom_state. s.vs_requests` bind_outputs_preserves
        |> SIMP_RULE (srw_ss()) [update_var_def]) >>
      gvs[adopt_return_fmp_def, merge_callee_state_def, setup_callee_def, AllCaseEqs()]) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- metis_tac[ev_step_requests_prefix] >>
  Cases_on `inst.inst_opcode = GAS`
  >- gvs[ev_step_def, ev_gas_def, AllCaseEqs()] >>
  `step_inst fuel ctx inst s = IntRet ret u` by
    gvs[ev_step_def, step_inst_non_invoke] >>
  drule step_inst_intret_requests >> simp[]
QED

Resume halted_event_requests_prefix[block]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  once_rewrite_tac[ev_block_def] >> simp[AllCaseEqs()] >> rpt strip_tac >>
  gvs[] >> metis_tac[isPREFIX_TRANS]
QED

Resume halted_event_requests_prefix[blocks]:
  rpt gen_tac >> strip_tac >> gen_tac >>
  rename1 `ev_blocks _ _ _ fuel _ fn s = OK _` >>
  Cases_on `fuel` >> once_rewrite_tac[ev_blocks_def] >> simp[] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  qspecl_then [`s`, `bb.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule eval_phis_requests >> strip_tac >> gvs[] >> metis_tac[isPREFIX_TRANS]
QED

Finalise halted_event_requests_prefix[local]

Theorem halted_ftrace_requests_prefix:
  !xs s u. inv_ev_ftrace orc p d C xs s u ==> s.vs_requests <<= u.vs_requests
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  first_x_assum drule >>
  simp[] >> metis_tac[halted_event_requests_prefix, isPREFIX_TRANS]
QED
