Theory functionInlinerSiteReachPrefixSource
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteGuard functionInlinerContract
  functionInlinerSiteFitDynamic functionInlinerSiteRun functionInlinerSiteReachEffectInputs
  contextRawReachable contextCodegenRel frameRawProjection ctxLookupAgreeHelpers
  venomExecProofs venomInst venomWf o1PassContract unitShapeDefs list allocaFrontierBound

Theorem inl_reach_prefix_source:
  inliner_guarded_site_inv D C vs ist /\ inl_reach_aligned vs C C' lo D site s t w ==>
  MEM s.rc_fn (reachable_ctx C).ctx_functions /\ MEM s.rc_fn C.ctx_functions /\
  wf_function s.rc_fn /\ MEM s.rc_inst (fn_insts s.rc_fn) /\
  label_positions_ok s.rc_inst /\ pre_fmp_opcode s.rc_inst.inst_opcode
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ fmp_free_ctx C /\ (?nm fn. C.ctx_entry = SOME nm /\
     lookup_function nm C.ctx_functions = SOME fn)` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions /\ ctx_wf C` by
    (fs[inliner_shape_ok_def, LET_THM, ctx_wf_def, ctx_distinct_fn_names_def,
        ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  `inl_reach_guarded vs C s /\ inl_reach_active s` by fs[inl_reach_aligned_def] >>
  fs[inl_reach_guarded_def, inl_reach_active_def] >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all frame_reachable_raw >> strip_tac >>
  drule_all inl_fit_raw_reachable_member >> strip_tac >>
  `MEM s.rc_fn C.ctx_functions /\ MEM s.rc_inst (fn_insts s.rc_fn)` by
    (fs[reachable_ctx_def, MEM_FILTER] >> metis_tac[active_inst_mem_fn_insts]) >>
  simp[] >>
  fs[inliner_shape_ok_def, LET_THM, EVERY_MEM, fmp_free_ctx_def, pre_fmp_ops_def] >> metis_tac[]
QED
