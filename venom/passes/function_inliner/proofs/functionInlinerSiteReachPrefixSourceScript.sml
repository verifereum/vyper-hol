Theory functionInlinerSiteReachPrefixSource
Ancestors
  functionInlinerSiteShape functionInlinerSiteReachSync functionInlinerSiteGuard functionInlinerContract
  functionInlinerSiteFitDynamic functionInlinerSiteRun functionInlinerSiteReachEffectInputs
  functionInlinerSiteReachOperands
  contextRawReachable contextCodegenRel frameRawProjection ctxLookupAgreeHelpers
  o1ContractSimplifyCfgSrcFrame simplifyCfgFramePrefixes simplifyCfgMergeSemantics
  venomExecProofs venomInst venomWf o1PassContract unitShapeDefs unitTransformDefs list allocaFrontierBound ptrDiscipline

(* Proof before the SETFMP redraft - scratch break count, job 2005677 proof
Proof
  strip_tac >>
  drule_all inl_reach_aligned_source >> strip_tac >>
  `fmp_free_ctx C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inl_reach_source_shape >> strip_tac >> simp[] >>
  fs[reachable_ctx_def, MEM_FILTER, fmp_free_ctx_def, pre_fmp_ops_def, EVERY_MEM] >>
  metis_tac[]
QED
*)
Theorem inl_reach_prefix_source:
  inliner_guarded_site_inv D C vs ist /\ inl_reach_aligned vs C C' lo D site s t w ==>
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\ MEM s.rc_fn C.ctx_functions /\
  wf_function s.rc_fn /\ MEM s.rc_inst (fn_insts s.rc_fn) /\
  label_positions_ok s.rc_inst /\ pre_fmp_opcode s.rc_inst.inst_opcode
Proof
  strip_tac >> drule_all inl_reach_aligned_source >> strip_tac >>
  `inliner_shape_ok C /\ fmp_free_ctx C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inl_reach_source_shape >> strip_tac >>
  `s.rc_inst.inst_opcode <> SETFMP` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM s.rc_fn C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `pre_fmp_syntax_ok s.rc_fn` by fs[fmp_free_ctx_def, EVERY_MEM] >>
  simp[] >> metis_tac[fmpRestoreErasePropsTheory.pre_fmp_syntax_ok_opcode]
QED

Theorem inl_reach_prefix_source_inst:
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  inst_wf s.rc_inst /\ s.rc_inst.inst_opcode <> MEMTOP /\ s.rc_inst.inst_opcode <> OFFSET
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_aligned_source >> strip_tac >>
  drule_all inl_reach_source_shape >> strip_tac >>
  `s.rc_inst.inst_opcode <> SETFMP` by
    (fs[inliner_guarded_site_inv_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM s.rc_fn C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  drule inliner_guarded_shape_ptr >> strip_tac >>
  `fn_ptr_ok P s.rc_fn` by fs[EVERY_MEM] >>
  drule_all fn_ptr_ok_non_setfmp >> strip_tac >> simp[] >>
  fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >> metis_tac[inst_shape_ok_def, MEM]
QED

Theorem inl_reach_prefix_source_nonphi:
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  s.rc_inst.inst_opcode <> PHI
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_aligned_source >> strip_tac >>
  metis_tac[inl_reach_source_cursor]
QED
