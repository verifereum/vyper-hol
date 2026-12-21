Theory o2RowReachable
Ancestors
  o1PassContract o2PassContract venomPassDispatcher venomWf venomInst
  makeSsaCurrentCfg fmpStepStructural fmpStepLayout fmpRestoreEraseShape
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
  drule_all_then assume_tac fmp_lower_function_blocks_well_formed >>
  drule_then assume_tac fmp_lower_function_preserves_labels >>
  drule_then assume_tac fmp_lower_function_preserves_entry_label >>
  drule_then assume_tac fmp_lower_function_preserves_successors >>
  rename1 `fmp_lower_function _ _ (strip_dalloca_restores f) = SOME (g,t)` >>
  `!k a b. EVERY bb_well_formed k.fn_blocks ==>
      (fn_cfg_edge k a b <=>
       ?ss. MEM (a,ss)
         (MAP (\bb. (bb.bb_label, FLAT (MAP get_successors bb.bb_instructions)))
           k.fn_blocks) /\ MEM b ss)` by
    (simp[fn_cfg_edge_def, MEM_MAP, EVERY_MEM] >>
     metis_tac[bb_well_formed_successors_mem]) >>
  `EVERY bb_well_formed (strip_dalloca_restores f).fn_blocks` by
    fs[wf_function_def, EVERY_MEM] >>
  `fn_cfg_edge g = fn_cfg_edge (strip_dalloca_restores f)` by
    (simp[FUN_EQ_THM] >> rpt gen_tac >> asm_simp_tac (srw_ss()) []) >>
  irule cfg_preserves_all_reachable >> qexists_tac `f` >> fs[]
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
