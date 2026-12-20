Theory loadElimOccurrenceInvariants
Ancestors
  loadElimOccurrence loadElimSingletonSuffix loadElimKeyReadOperational
  cfgAnalysisProps codegenReadyCompute
  venomExecProofs venomInstProps venomState pred_set list

Theorem le_occ_phi_dfs:
  wf_function fn /\ fn_inst_wf fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ MEM (PhiOcc bb u t) es ==>
  MEM bb fn.fn_blocks /\ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >> drule_all le_occ_phi_static >> strip_tac >> simp[] >>
  drule fn_reachable_cfg_analyze >> strip_tac >>
  drule cfg_analyze_reachable_sets >> simp[EXTENSION] >> metis_tac[]
QED

Theorem le_occ_prefix_call_ctx:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    s.vs_call_ctx = s0.vs_call_ctx
Proof
  ho_match_mp_tac le_occ_prefix_ind >> rpt strip_tac >> simp[]
  >- (drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[])
  >- (drule_all step_preserves_call_ctx >> simp[]) >>
  drule eval_phis_only_updates_vs_vars >> disch_then SUBST1_TAC >> simp[] >>
  drule_all le_terminator_readonly_fields >> simp[]
QED
