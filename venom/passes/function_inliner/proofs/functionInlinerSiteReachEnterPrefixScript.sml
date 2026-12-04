Theory functionInlinerSiteReachEnterPrefix
Ancestors
  functionInlinerSiteReachPrefix functionInlinerSiteReachPrefixSource
  functionInlinerSiteReachRewrite functionInlinerSiteReachCloneLedger
  functionInlinerSiteReachEffectInputs functionInlinerSiteGuard
  o1PassContract functionInlinerContract unitShapeDefs stackPlanTypes
  o1ScheduleDecompHelpers lowerDloadPtrInvoke o1LowerDloadEntryFetch
  functionInlinerSiteReachCloneRestore functionInlinerSiteReachSync
  functionInlinerSiteRun venomWf venomState venomInst venomExecSemantics fcgDefs option list
  lowerDloadPtrRawReachable

Theorem inl_reach_inline_entry_inputs:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  s.rc_fn = site.site_caller /\ s.rc_state.vs_current_bb = site.site_block.bb_label /\
  s.rc_state.vs_inst_idx = site.site_index ==>
  ?lbl nm ops args cs si.
    first_block_no_phi site.site_callee /\ fn_entry_label site.site_callee = SOME lbl /\
    s.rc_inst.inst_opcode = INVOKE /\ decode_invoke s.rc_inst = SOME (nm,ops) /\
    lookup_function nm C.ctx_functions = SOME site.site_callee /\
    eval_operands ops s.rc_state = SOME args /\
    setup_callee site.site_callee args s.rc_state = SOME cs /\ active_inst site.site_callee si cs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  `active_inst s.rc_fn s.rc_inst s.rc_state /\ inl_reach_guarded vs C s` by
    fs[inl_reach_aligned_def,inl_reach_active_def] >>
  `ALL_DISTINCT (fn_labels s.rc_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  qhdtm_assum `inl_site_layout` (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def,LET_THM]) >>
  `s.rc_inst.inst_opcode = INVOKE /\ s.rc_inst.inst_operands = Label site.site_callee.fn_name::args` by
    metis_tac[SOME_11] >>
  `first_block_no_phi site.site_callee` by
    (fs[inliner_shape_ok_def, LET_THM, o1_ctx_shape_def, EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  `?lbl. fn_entry_label site.site_callee = SOME lbl` by
    (Cases_on `site.site_callee.fn_blocks` >>
     fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def]) >>
  `lookup_function site.site_callee.fn_name C.ctx_functions = SOME site.site_callee` by
    (irule intCallLookupTheory.lookup_function_distinct_mem >>
     fs[inliner_shape_ok_def, LET_THM, reachable_ctx_def, MEM_FILTER]) >>
  `frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint s.rc_fn s.rc_inst s.rc_state` by
    fs[inl_reach_guarded_def, guarded_frame_reachable_plain] >>
  `s.rc_inst.inst_opcode <> PHI` by simp[] >>
  drule_all aligned_effect_source >> strip_tac >>
  `EVERY (\op. ~is_label_operand op) args` by fs[label_positions_ok_def] >>
  `?values. eval_operands args s.rc_state = SOME values` by
    (simp[GSYM IS_SOME_EXISTS, eval_operands_IS_SOME_EVERY, EVERY_MEM] >>
     Cases >> simp[eval_operand_def] >>
     fs[EVERY_MEM] >> metis_tac[is_label_operand_def]) >>
  `?cs. setup_callee site.site_callee values s.rc_state = SOME cs` by
    (Cases_on `site.site_callee.fn_blocks` >>
     fs[setup_callee_def, fn_entry_label_def, entry_block_def]) >>
  `enters_block site.site_callee cs cs` by
    (drule_all dload_setup_no_phi_entry >> simp[]) >>
  drule_all ld_wf_enters_block_fetch >> strip_tac >>
  qexistsl_tac [`lbl`,`site.site_callee.fn_name`,`args`,`values`,`cs`,`inst`] >>
  simp[decode_invoke_def]
QED

Theorem inl_reach_prefix_clone_entry:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  w.rw_coframes = [] /\ s.rc_fn = site.site_caller /\
  s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\ ~raw.vs_halted /\
  enters_block t.rc_fn raw post /\ active_inst t.rc_fn ti post ==>
  inl_reach_prefix vs C C' lo D site
    (t with <|rc_state := post; rc_inst := ti;
      rc_prov := entry_prov t.rc_fn raw t.rc_prov;
      rc_taint := entry_taint_vars t.rc_fn raw t.rc_taint|>)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_inline_entry_inputs >> strip_tac >>
  drule_all inl_reach_inline_entry >> simp[LET_THM] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `inl_reach_aligned _ _ _ _ _ _ p u v` >>
  `inl_reach_clone_snapshot vs C C' lo D site p u v (s,t,w)` by
    (simp[Abbr `p`, Abbr `u`, Abbr `v`] >>
     drule_all inl_reach_inline_entry_snapshot >> simp[LET_THM]) >>
  `snap = NONE` by
    (drule inl_reach_clone_ledger_view >> simp[] >> strip_tac >>
     fs[inl_reach_clone_snapshot_def]) >>
  `inl_reach_live_clone_ledger vs C C' lo D site p u v L A (SOME (s,t,w))` by
    (irule inl_reach_clone_ledger_enter >>
     fs[Abbr `v`, inl_reach_clone_entry_witness_def]) >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >>
  disj1_tac >> qexistsl_tac [`p`,`v`,`L`,`A`,`SOME (s,t,w)`] >> simp[]
QED
