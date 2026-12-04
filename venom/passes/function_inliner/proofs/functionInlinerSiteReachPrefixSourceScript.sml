Theory functionInlinerSiteReachPrefixSource
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteGuard functionInlinerContract
  functionInlinerSiteFitDynamic functionInlinerSiteRun functionInlinerSiteReachEffectInputs
  contextRawReachable contextCodegenRel frameRawProjection ctxLookupAgreeHelpers
  o1ContractSimplifyCfgSrcFrame simplifyCfgFramePrefixes simplifyCfgMergeSemantics
  venomExecProofs venomInst venomWf o1PassContract unitShapeDefs unitTransformDefs list allocaFrontierBound ptrDiscipline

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
  drule_all functionInlinerSiteShapeTheory.raw_prefix_in_reachable_ctx >> strip_tac >>
  `MEM s.rc_fn C.ctx_functions /\ MEM s.rc_inst (fn_insts s.rc_fn)` by
    (fs[reachable_ctx_def, MEM_FILTER] >> metis_tac[active_inst_mem_fn_insts]) >>
  simp[] >>
  fs[inliner_shape_ok_def, LET_THM, EVERY_MEM, fmp_free_ctx_def, pre_fmp_ops_def] >> metis_tac[]
QED

Theorem inl_reach_prefix_source_inst:
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  inst_wf s.rc_inst /\ s.rc_inst.inst_opcode <> MEMTOP /\ s.rc_inst.inst_opcode <> OFFSET
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    (fs[inliner_guarded_site_inv_def,EVERY_MEM] >> metis_tac[]) >>
  `fn_inst_wf s.rc_fn /\ fn_shape_ok s.rc_fn` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  conj_tac
  >- (qpat_x_assum `MEM s.rc_inst (fn_insts s.rc_fn)`
        (strip_assume_tac o REWRITE_RULE[fn_insts_def, MEM_fn_insts_blocks_iff]) >>
      fs[fn_inst_wf_def] >> metis_tac[]) >>
  conj_tac
  >- (fs[EVERY_MEM] >> res_tac >> metis_tac[fn_ptr_ok_def]) >>
  fs[fn_shape_ok_def,EVERY_MEM] >> metis_tac[inst_shape_ok_def,MEM]
QED

Theorem inl_reach_prefix_source_nonphi:
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  s.rc_inst.inst_opcode <> PHI
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    fs[inliner_guarded_site_inv_def,inliner_shape_ok_def,LET_THM] >>
  `inl_reach_guarded vs C s` by fs[inl_reach_aligned_def] >>
  fs[inl_reach_guarded_def] >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  `?r. fn_entry_state s.rc_fn r /\ frame_reach C s.rc_fn r s.rc_inst s.rc_state` by
    (irule scfg_frame_reachable_entry_root >>
     fs[o1_run_state_ok_def,o1_initial_state_ok_def,EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  drule_all scfg_frame_reach_decompose >> strip_tac >>
  metis_tac[scfg_wf_prefix_instruction_nonphi]
QED
