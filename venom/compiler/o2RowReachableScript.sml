Theory o2RowReachable
Ancestors
  o1PassContract o2PassContract venomPassDispatcher venomWf venomInst
  makeSsaCurrentCfg fmpStepLayout fmpRestoreEraseShape fmpRestoreEraseEntry
  fmpStepRetpcShape fmpStepMakeSsa fmpRestoreEraseSsa fmpStepBridge
  fmpRestoreEraseProps fmpRestoreCheck fmpWfDefs fmpAnalysisDefs
  wfSsaPhiFacts venomWfProps venomFnScheduleRunnerProps irSupply
  fmpPruneShape cfgReachability list pair

Theorem o2_make_ssa_all_reachable:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_MakeSSA) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ all_reachable f ==>
    all_reachable out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def, wf_function_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  drule_all_then ACCEPT_TAC make_ssa_current_fn_all_reachable
QED

Theorem o2_fmp_lowering_all_reachable:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_FmpLowering) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ all_reachable f ==>
    all_reachable out.fpo_function
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  drule_then (assume_tac o CONJUNCT1) fmp_lower_function_with_restores_strip >>
  drule_then assume_tac fmp_strip_wf_function >>
  drule_then assume_tac fmp_strip_first_block_no_phi >>
  `fn_cfg_edge (strip_dalloca_restores f) = fn_cfg_edge f` by
    metis_tac[fmp_strip_cfg] >>
  drule_all_then assume_tac fmp_lower_function_cfg_edge >>
  drule_then assume_tac fmp_lower_function_preserves_labels >>
  drule_then assume_tac fmp_lower_function_preserves_entry_label >>
  irule cfg_preserves_all_reachable >> qexists_tac `f` >> fs[]
QED

Theorem o2_fmp_lowering_phi_input_facts:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_FmpLowering) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ ir_supply_inst_ok s /\
    pre_fmp_syntax_ok f /\ wf_ssa f /\ all_reachable f ==>
    fn_defs_reach_uses out.fpo_function /\
    fn_phi_operands_single_def out.fpo_function /\
    fn_phis_cover_preds out.fpo_function /\
    fn_phi_outputs_single_def out.fpo_function /\
    (!bb inst. MEM bb out.fpo_function.fn_blocks /\
       MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
       ALL_DISTINCT (MAP FST (phi_pairs inst.inst_operands)) /\
       !l v. MEM (l,v) (phi_pairs inst.inst_operands) ==>
         fn_cfg_edge out.fpo_function l bb.bb_label)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac fmp_fn_pass_step_result >>
  `wf_function f /\ first_block_no_phi f` by fs[o1_fn_shape_at_def] >>
  drule_then assume_tac fmp_strip_wf_function >>
  drule_then assume_tac fmp_strip_first_block_no_phi >>
  `ir_supply_covers_fn s f` by
    (irule ir_supply_covers_unit_member >> qexists_tac `unit` >>
     fs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
  drule_then assume_tac fmp_strip_supply_covers >>
  `(fn_is_context_entry (strip_ctx_dalloca_restores unit.cu_context)
      (strip_dalloca_restores f) ==> entry_fn_no_params (strip_dalloca_restores f))` by
    (simp[fmp_strip_context_entry, entry_fn_no_params_def,
          strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >>
     fs[o1_fn_shape_at_def, fn_is_context_entry_def, entry_fn_no_params_def, EVERY_MEM] >>
     metis_tac[]) >>
  `EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode)
      (fn_insts (strip_dalloca_restores f))` by
    (simp[EVERY_MEM, strip_dalloca_restores_insts, MEM_FILTER] >>
     fs[pre_fmp_syntax_ok_def, EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `!i. MEM i (fn_insts f) ==> _` drule >> strip_tac >>
     gvs[pre_fmp_opcode_def, fmp_opcode_publishes_fmp_def]) >>
  drule_all_then assume_tac wf_ssa_defs_reach_uses >>
  drule_then strip_assume_tac wf_ssa_phi_input_facts >>
  drule_all_then strip_assume_tac fmp_strip_make_ssa_input_ok >>
  drule_all_then strip_assume_tac fmp_lower_function_make_ssa_input_ok >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality o2_fmp_prune_geometry:
  fn_pass_step rp (CFP_Simple VP_FmpPrune) unit s f out /\
  o1_fn_shape_at ShapeO2 unit.cu_context f ==>
  (all_reachable f ==> all_reachable out.fpo_function) /\
  (fn_pseudos_prefix f ==> fn_pseudos_prefix out.fpo_function)
Proof
  simp[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def,
       o1_fn_shape_at_def, AllCaseEqs(), PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule_then strip_assume_tac fmp_prune_function_cases >> simp[] >>
  drule_then (assume_tac o CONJUNCT1) fmp_prune_dead_outputs >>
  rename1 `fmp_prune_function f = SOME g` >>
  `g.fn_blocks = (fmp_prune_delete f param removed).fn_blocks` by simp[] >>
  drule_all_then strip_assume_tac fmp_prune_delete_geometry >> metis_tac[]
QED

Theorem o2_fmp_prune_all_reachable:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_FmpPrune) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ all_reachable f ==>
    all_reachable out.fpo_function
Proof
  metis_tac[o2_fmp_prune_geometry]
QED

Theorem o2_fmp_prune_pseudos_prefix:
  !rp unit s f out.
    fn_pass_step rp (CFP_Simple VP_FmpPrune) unit s f out /\
    o1_fn_shape_at ShapeO2 unit.cu_context f /\ fn_pseudos_prefix f ==>
    fn_pseudos_prefix out.fpo_function
Proof
  metis_tac[o2_fmp_prune_geometry]
QED
