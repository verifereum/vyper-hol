Theory functionInlinerSiteReachParamPrefix
Ancestors
  functionInlinerSiteReachPrefix functionInlinerSiteReachSync functionInlinerSiteReachRewrite
  functionInlinerSiteReachCloneRestore functionInlinerSiteReachCloneLedger
  functionInlinerSiteReachParamRoute functionInlinerSiteReachCalls functionInlinerSiteReachScalar
  functionInlinerSiteRun venomInst list

Theorem inl_reach_prefix_clone_param_opcode:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  w.rw_coframes <> [] /\ MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM] ==>
  t.rc_inst.inst_opcode = ASSIGN
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inl_reach_clone_ledger_view >> simp[] >> strip_tac >>
  qhdtm_x_assum `inl_reach_clone_snapshot`
    (strip_assume_tac o REWRITE_RULE[inl_reach_clone_snapshot_def]) >>
  `p.rc_fn = site.site_caller /\ p.rc_state.vs_current_bb = site.site_block.bb_label /\
   p.rc_state.vs_inst_idx = site.site_index /\
   s.rc_fn = site.site_callee /\ t.rc_fn = site.site_target /\
   inl_clone_pc site.site_prefix s.rc_state t.rc_state /\
   active_inst p.rc_fn p.rc_inst p.rc_state /\ active_inst s.rc_fn s.rc_inst s.rc_state /\
   active_inst t.rc_fn t.rc_inst t.rc_state` by
    gvs[inl_reach_aligned_def,inl_site_boundary_def,inl_site_frame_position_def,inl_reach_active_def] >>
  `active_inst site.site_caller p.rc_inst p.rc_state /\
   active_inst site.site_callee s.rc_inst s.rc_state /\
   active_inst site.site_target t.rc_inst t.rc_state` by metis_tac[] >>
  qabbrev_tac `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.rc_state.vs_inst_idx (fn_entry_insts site.site_callee)))` >>
  `ordinal = LENGTH (FILTER (\x. is_param_opcode x.inst_opcode)
    (TAKE s.rc_state.vs_inst_idx (fn_entry_insts site.site_callee)))` by simp[Abbr`ordinal`] >>
  drule_all inl_reach_param_layout_fetch >> simp[Abbr`ordinal`] >> metis_tac[]
QED

Theorem inl_reach_prefix_clone_param:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  w.rw_coframes <> [] /\ MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_inline_param_post >>
  disch_then (CHOOSE_THEN (CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS)) o
    CONJUNCT2 o CONJUNCT2) >>
  `(w.rw_coframes = [] /\ s.rc_fn = site.site_caller ==>
    ~(s.rc_state.vs_current_bb = site.site_block.bb_label /\
      s.rc_state.vs_inst_idx = site.site_index))` by simp[] >>
  drule_all scalar_advance_post >> strip_tac >>
  drule_all inl_reach_prefix_pack_ordinary >> simp[]
QED
