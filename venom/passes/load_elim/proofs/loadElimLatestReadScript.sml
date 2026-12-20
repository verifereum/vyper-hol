Theory loadElimLatestRead
Ancestors
  loadElimLatestRetention loadElimSingletonCurrentness loadElimSingletonSuffix
  loadElimReachableSSA loadElimDefinitionCuts loadElimOccurrenceRead
  loadElimKeyRead loadElimKeyShapeInvariant loadElimActualGeneration
  loadElimOccurrence loadElimOccurrenceCoverage analysisSimProofsBase
  loadElimOperationalHistory simplifyCfgPhiSemantics
  loadElimReachedNormalize loadElimOperandValidity loadElimSingletonAvailability
  simplifyCfgPhiRepair venomExecProofs
  loadElimDefs venomExecProps venomWf list rich_list finite_map pred_set words

Theorem le_present_occ_key_no_write:
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  is_fixpoint (df_process_block Forward NONE load_join load_transfer
    load_edge_transfer ctx (OPTION_MAP (\l. (l,SOME FEMPTY)) (fn_entry_label fn))
    (cfg_analyze fn) fn.fn_blocks) (cfg_analyze fn).cfg_dfs_pre
    (load_analyze ctx fn) /\
  le_occ_prefix C fn s0 es i s /\ MEM e es /\
  (!b n fuel x y. e = StepOcc b n fuel x y ==>
    ?vs. FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
      b.bb_label n)) (LK_Op (Var a)) = SOME vs) /\
  (!b x y. e = PhiOcc b x y ==>
    ?vs. FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
      b.bb_label 0)) (LK_Op (Var a)) = SOME vs) ==>
  a NOTIN le_occ_writes e
Proof
  strip_tac >>
  Cases_on `e`
  >- (drule_all le_occ_step_static >> strip_tac >>
      fs[le_occ_writes_def] >> strip_tac >>
      `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
        b.bb_label n)) (LK_Op (Var a)) = NONE` by
        (irule le_ordinary_definition_key_cut >> simp[]) >> gvs[]) >>
  drule_all le_occ_phi_static >> strip_tac >>
  fs[le_occ_writes_def] >>
  strip_tac >> fs[le_phi_outputs_def, MEM_FLAT, MEM_MAP] >>
  `MEM i' b.bb_instructions` by
    (fs[le_phi_prefix_take] >> metis_tac[MEM_TAKE]) >>
  `i'.inst_opcode = PHI` by
    (mp_tac (Q.SPEC `b.bb_instructions` phi_prefix_all_phi) >>
     fs[le_phi_prefix_take, EVERY_MEM]) >>
  `FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn)
     b.bb_label 0)) (LK_Op (Var a)) = NONE` by
    (irule le_phi_definition_key_cut >> simp[] >> qexists `i'` >> gvs[]) >>
  gvs[]
QED
