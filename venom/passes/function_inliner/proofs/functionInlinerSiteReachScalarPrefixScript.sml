Theory functionInlinerSiteReachScalarPrefix
Ancestors
  functionInlinerSiteReachPrefix functionInlinerSiteReachPrefixSource
  functionInlinerSiteReachScalar functionInlinerSiteReachScalarInputs
  functionInlinerSiteReachScalarBinaryInputs functionInlinerSiteScalarStep
  functionInlinerSiteReachSync functionInlinerSiteReachFetchPrefix
  functionInlinerSiteFitStatic functionInlinerSiteFitVarSupport
  functionInlinerSiteStep functionInlinerSiteRun functionInlinerSiteGuard functionInlinerContract
  frameRelocationScalarSteps o1PassContract venomWf venomInst unitShapeDefs unitTransformDefs list

Theorem inl_reach_retained_scalar_fields:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_scalar_opcode s.rc_inst.inst_opcode /\
  (w.rw_coframes <> [] ==> ~is_param_opcode s.rc_inst.inst_opcode) ==>
  t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
  t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\ wf_function s.rc_fn /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  (w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
    ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  drule_all inl_reach_prefix_source_inst >> strip_tac >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def,LET_THM] >>
  `vs.vs_vars = FEMPTY` by fs[o1_run_state_ok_def,o1_initial_state_ok_def] >>
  `~MEM s.rc_inst.inst_opcode [JMP;JNZ;PHI;INVOKE;RET;RETFMP]` by
    (Cases_on `s.rc_inst.inst_opcode` >> fs[inl_scalar_opcode_def, scalar_binary_opcode_def, is_read0_opcode_def]) >>
  `s.rc_inst.inst_opcode <> PHI` by fs[MEM] >>
  `w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
    ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index)` by
    (strip_tac >> strip_tac >>
     `active_inst s.rc_fn s.rc_inst s.rc_state` by fs[inl_reach_aligned_def,inl_reach_active_def] >>
     `ALL_DISTINCT (fn_labels s.rc_fn)` by fs[wf_function_def] >>
     drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
     fs[inl_site_layout_def,LET_THM] >> metis_tac[optionTheory.SOME_11,MEM]) >>
  simp[] >>
  Cases_on `w.rw_coframes = []`
  >- (`t.rc_inst = s.rc_inst` by
       (Cases_on `s.rc_fn = site.site_caller`
        >- (drule_all inl_reach_prefix_fetch_caller >> simp[MEM]) >>
        drule_all inl_reach_prefix_fetch_other >> simp[]) >>
      `w.rw_frame.if_var = I` by
        fs[inl_reach_aligned_def,inl_site_boundary_def,inl_site_frame_position_def] >>
      `inl_map_operand I = I` by (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
      simp[inl_effect_outputs_def, pred_setTheory.INJ_DEF] >> metis_tac[]) >>
  `~is_param_opcode s.rc_inst.inst_opcode` by metis_tac[] >>
  qhdtm_assum `inl_reach_aligned` (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def]) >>
  drule_all inl_fit_boundary_value_inst >> strip_tac >>
  drule_all inl_fit_distinct_local_names >> strip_tac >>
  `t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\
   t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
   t.rc_inst.inst_outputs = MAP w.rw_frame.if_var s.rc_inst.inst_outputs` by
    metis_tac[inl_operands_mapped_def] >>
  simp[inl_effect_outputs_def] >>
  qpat_x_assum `inst_wf s.rc_inst` mp_tac >>
  qpat_x_assum `inl_scalar_opcode _` mp_tac >>
  simp[inst_wf_def] >>
  Cases_on `s.rc_inst.inst_opcode` >>
  simp[inl_scalar_opcode_def, scalar_binary_opcode_def,is_read0_opcode_def] >>
  fs[is_param_opcode_def]
QED

Theorem inl_reach_prefix_scalar:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  inl_scalar_opcode s.rc_inst.inst_opcode /\
  (w.rw_coframes <> [] ==> ~is_param_opcode s.rc_inst.inst_opcode) /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_retained_scalar_fields >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `(s.rc_inst.inst_opcode = PARAM ==> w.rw_coframes = [])` by
    (strip_tac >> CCONTR_TAC >> fs[is_param_opcode_def]) >>
  `((inl_scalar_affine s.rc_inst.inst_opcode \/ inl_scalar_compare s.rc_inst.inst_opcode \/
     inl_scalar_masked s.rc_inst.inst_opcode) ==> !a b x z y q.
     s.rc_inst.inst_operands = [a;b] /\ eval_operand a w.rw_frame.if_state = SOME x /\
     eval_operand b w.rw_frame.if_state = SOME z /\
     eval_operand (inl_map_operand w.rw_frame.if_var a) t.rc_state = SOME y /\
     eval_operand (inl_map_operand w.rw_frame.if_var b) t.rc_state = SOME q ==>
     inl_scalar_binary_inputs w.rw_sites w.rw_dyn w.rw_frame s.rc_taint s.rc_inst.inst_opcode a b x z y q)` by
    (metis_tac[inl_reach_aligned_scalar_binary_inputs]) >>
  drule_all inl_reach_aligned_scalar_decoded >> strip_tac >>
  drule_all inl_reach_next_scalar_post >> strip_tac >>
  drule_all inl_reach_prefix_pack_ordinary >> simp[]
QED
