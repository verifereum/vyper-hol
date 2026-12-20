Theory makeSsaPresortFrameSim
Ancestors
  o1PassLift makeSsaDefs venomWf cfgWf venomInst irSupply
  unitShapeDefs o1PassContract makeSsaPresortLockstep o1FrameLockstep
  makeSsaCurrentForwardBlock makeSsaCurrentEdgePrefix
  makeSsaCurrentSuccessorRelation makeSsaCurrentPrefixTransport
  venomExecSemantics passSimulationDefs simplifyCfgBypassRootedEntry
  makeSsaCurrentCopyPrefixRuntime makeSsaCurrentEntryPrefix list rich_list
  makeSsaCurrentPlacementDefs

Theorem make_ssa_presort_frame_sim:
  ctx_bisim C C' /\
  make_ssa_precondition fn /\ fn_inst_wf fn /\ wf_function fn /\
  first_block_no_preds fn /\ first_block_no_phi fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  current_structural_certificate s fn fn' s' A H events /\
  fn_entry_label fn' = fn_entry_label fn /\ first_block_no_phi fn' ==>
  frame_sim L C C' fn fn'
Proof
  strip_tac >> drule_all make_ssa_presort_frame_lockstep >>
  simp[frame_lockstep_def] >> strip_tac >>
  simp[frame_sim_def] >> rpt strip_tac >>
  qpat_x_assum `!L. ?R. _` (qspec_then `L` strip_assume_tac) >>
  drule_all frame_reach_lockstep_rel >> strip_tac >>
  rename1 `R p (inst,st) sg (inst',st')` >>
  drule_all lockstep_rel >> strip_tac >>
  qexistsl_tac [`inst`, `st`] >> simp[] >>
  `execution_frame st' = execution_frame st` by fs[state_rel_def] >>
  `st'.vs_gas_readings = st.vs_gas_readings` by
    (qpat_x_assum `execution_frame st' = execution_frame st` mp_tac >>
     simp[stateFrameTheory.execution_frame_def,
          venomStateTheory.venom_state_component_equality]) >>
  Cases_on `p`
  >- (fs[] >> drule_all inst_mem_ranges_pair >> strip_tac >>
      `dalloca_no_wrap inst st ==> dalloca_no_wrap inst' st'` by
        (`LIST_REL (\op op'. op_rename sg op op' /\
            eval_operand op' st' = eval_operand op st)
            inst.inst_operands inst'.inst_operands` by
           (irule LIST_REL_op_rename_eval >> fs[inst_pair_def, state_rel_def]) >>
         fs[inst_pair_def, unitTransformDefsTheory.dalloca_no_wrap_def] >>
         rpt strip_tac >> gvs[listTheory.LIST_REL_CONS2] >> metis_tac[]) >>
      simp[mem_corr_def, call_corr_def] >>
      strip_tac >>
      `inst_wf inst` by
        (fs[contextCodegenRelTheory.active_inst_def, fn_inst_wf_def, listTheory.EVERY_MEM] >>
         metis_tac[listTheory.EL_MEM]) >>
      `?nm ops. inst.inst_operands = Label nm :: ops` by
        (gvs[inst_pair_def] >> fs[inst_wf_def] >> gvs[]) >>
      drule_all inst_pair_ops >>
      fs[ops_pair_def, inst_pair_def, venomExecSemanticsTheory.decode_invoke_def,
         AllCaseEqs(), listTheory.LIST_REL_CONS2, op_rename_label] >>
      `y = Label nm` by (Cases_on `y` >> gvs[op_rename_def]) >>
      gvs[] >> metis_tac[eval_operands_rel]) >>
  fs[] >> simp[mem_corr_def, call_corr_def,
    unitTransformDefsTheory.dalloca_no_wrap_def,
    unitMemInvTheory.inst_mem_ranges_def,
    contextCodegenRelTheory.source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def]
QED
