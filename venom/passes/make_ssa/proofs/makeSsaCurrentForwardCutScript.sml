Theory makeSsaCurrentForwardCut
Ancestors
  makeSsaCurrentCutInv makeSsaCurrentForwardBase makeSsaCurrentForwardInvoke
  makeSsaCurrentLockstepShape makeSsaCurrentCleanupShape makeSsaCurrentWfSsa
  o1PassLift o1FrameLockstep venomExecProps venomWf venomInst list
  makeSsaCurrentSourceCuts makeSsaCurrentDemand makeSsaCurrentCertificate
  makeSsaCurrentDemandRuntime simplifyCfgSimTools

Theorem current_cut_final_last_output_slots:
  current_wf_phi_context s fn renamed s' A H events /\
  entry_block fn = SOME eb /\
  lookup_block l fn.fn_blocks = SOME old /\
  A l = current_block_annotations old pre /\
  LENGTH (collect_phis old.bb_instructions) <= i /\
  i < LENGTH old.bb_instructions ==>
  ?bb. lookup_block l
    (simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed) = SOME bb /\
    current_last_output_slots (current_cut_sg fn A renamed H events l i)
      (EL i old.bb_instructions).inst_outputs
      (EL (LENGTH pre + i) bb.bb_instructions).inst_outputs
      (current_cut_sg fn A renamed H events l (SUC i))
Proof
  strip_tac >>
  mp_tac (Q.INST [`fn'` |-> `fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed`]
    current_cut_ordinary_alignment) >>
  simp[] >> metis_tac[]
QED

Theorem current_cut_inv_ordinary_step_forward:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  entry_block fn = SOME eb /\
  inst_wf (EL i old.bb_instructions) /\
  lookup_block l fn.fn_blocks = SOME old /\
  A l = current_block_annotations old pre /\
  LENGTH (collect_phis old.bb_instructions) <= i /\
  i < LENGTH old.bb_instructions /\
  st.vs_current_bb = l /\
  current_cut_inv fn A renamed H events l i st st' ==>
  ?bb'. lookup_block l fn'.fn_blocks = SOME bb' /\
    LENGTH bb'.bb_instructions = LENGTH pre + LENGTH old.bb_instructions /\
    inst_pair (current_cut_sg fn A renamed H events l i)
      (EL i old.bb_instructions) (EL (LENGTH pre + i) bb'.bb_instructions) /\
    (!fuel. case step_inst fuel C (EL i old.bb_instructions) st of
      OK t => ?t'. step_inst fuel C (EL (LENGTH pre + i) bb'.bb_instructions) st' = OK t' /\
        current_cut_inv fn A renamed H events l (SUC i) t t'
    | Error e => T
    | r => frame_result_rel r
        (step_inst fuel C (EL (LENGTH pre + i) bb'.bb_instructions) st'))
Proof
  strip_tac >>
  `ctx_bisim C C` by metis_tac[ctx_bisim_refl] >>
  drule_all current_cut_inv_ordinary_step >> strip_tac >>
  drule_all current_cut_final_last_output_slots >> strip_tac >>
  `bb = bb'` by gvs[] >>
  qpat_x_assum `bb = bb'` SUBST_ALL_TAC >>
  qexists_tac `bb'` >> asm_rewrite_tac [] >>
  `bb_well_formed old` by
    metis_tac[current_wf_phi_context_def, lookup_block_MEM, wf_function_def] >>
  `(EL i old.bb_instructions).inst_opcode <> PHI` by
    (fs[bb_well_formed_def] >>
     metis_tac[current_phi_index_before_prefix, arithmeticTheory.NOT_LESS]) >>
  `state_rel (current_cut_sg fn A renamed H events l i) st st'` by
    fs[current_cut_inv_def] >>
  `fn_inst_wf fn` by fs[current_wf_phi_context_def] >>
  `!v. current_demand fn v l i ==> IS_SOME (lookup_var v st)` by
    fs[current_cut_inv_def] >>
  gen_tac >> Cases_on `(EL i old.bb_instructions).inst_opcode = INVOKE`
  >- (drule_all current_exec_invoke_pair_forward >>
      disch_then (qspecl_then [`fuel`, `C`] mp_tac) >>
      Cases_on `step_inst fuel C (EL i old.bb_instructions) st` >>
      simp[arithmeticTheory.ADD_COMM] >>
      strip_tac >>
      `!w. current_demand fn w l (SUC i) ==> IS_SOME (lookup_var w v)` by
        (MATCH_MP_TAC (Q.INST [`bb` |-> `old`] current_demand_step_defined) >>
         asm_rewrite_tac[]) >>
      qexists_tac `t'` >> asm_rewrite_tac[current_cut_inv_def]) >>
  Cases_on `step_inst fuel C (EL i old.bb_instructions) st` >> simp[]
  >- (drule_all current_exec_step_noninvoke_ok_pair_forward >>
      disch_then (qspec_then `C` strip_assume_tac) >>
      qexists_tac `t'` >> simp[current_cut_inv_def] >>
      conj_tac >- fs[arithmeticTheory.ADD_COMM] >>
      MATCH_MP_TAC (Q.INST [`bb` |-> `old`] current_demand_step_defined) >>
      asm_rewrite_tac[])
  >- (drule_all current_exec_step_noninvoke_halt_pair_forward >>
      disch_then (qspec_then `C` strip_assume_tac) >> RULE_ASSUM_TAC (ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]) >>
      fs[frame_result_rel_def])
  >- (drule_all current_exec_step_noninvoke_abort_pair_forward >>
      disch_then (qspec_then `C` strip_assume_tac) >> RULE_ASSUM_TAC (ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]) >>
      fs[frame_result_rel_def]) >>
  drule_all current_exec_step_noninvoke_intret_pair_forward >>
  disch_then (qspec_then `C` strip_assume_tac) >> RULE_ASSUM_TAC (ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]) >>
      fs[frame_result_rel_def]
QED
