Theory functionInlinerSiteReachBranchPrefix
Ancestors
  functionInlinerSiteReachRewrite[qualified,ignore_grammar]
  functionInlinerSiteReachPrefix functionInlinerSiteReachPrefixSource
  functionInlinerSiteReachBranch functionInlinerSiteReachBranchMatch
  functionInlinerSiteReachBranchPhiInputs functionInlinerSiteReachCopyPrefix
  functionInlinerSiteReachEnterPrefix functionInlinerSiteReachParamPrefix
  functionInlinerSiteReachSync functionInlinerSiteReachForward functionInlinerSiteRun
  o1PassContract venomInst venomWf list

Theorem inl_reach_prefix_branch_aligned:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  inliner_headroom_at C s.rc_state /\
  ~cut_safe_decode_stop s.rc_prov s.rc_taint s.rc_fn s.rc_state /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  is_terminator t.rc_inst.inst_opcode /\ step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  ~raw.vs_halted /\ enters_block t.rc_fn raw post /\ active_inst t.rc_fn ti post ==>
  inl_reach_prefix vs C C' lo D site
    (t with <|rc_state := post; rc_inst := ti;
      rc_prov := entry_prov t.rc_fn raw t.rc_prov;
      rc_taint := entry_taint_vars t.rc_fn raw t.rc_taint|>)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `w.rw_coframes = [] /\ s.rc_fn = site.site_caller /\
     s.rc_state.vs_current_bb = site.site_block.bb_label /\ s.rc_state.vs_inst_idx = site.site_index`
  >- (pop_assum (MAP_EVERY assume_tac o CONJUNCTS) >>
      drule_all inl_reach_prefix_clone_entry >> simp[]) >>
  Cases_on `w.rw_coframes <> [] /\ MEM s.rc_inst.inst_opcode [RET;RETFMP]`
  >- (pop_assum (MAP_EVERY assume_tac o CONJUNCTS) >>
      drule_all inl_reach_return_copy_begin >> strip_tac >>
      qhdtm_assum `inl_reach_prefix_copies`
        (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE[inl_reach_prefix_copies_def]) >>
      `t.rc_inst.inst_opcode = JMP` by
        (drule_all functionInlinerSiteReachRewriteTheory.inl_reach_return_copy_opcode >>
         Cases_on `0 < LENGTH cf.cf_inst.inst_outputs` >>
         ASM_REWRITE_TAC[] >> strip_tac >> fs[is_terminator_def]) >>
      drule_all inl_reach_prefix_copy_jump >> simp[]) >>
  `(w.rw_coframes <> [] ==> ~is_param_opcode s.rc_inst.inst_opcode /\
        s.rc_inst.inst_opcode <> RET /\ s.rc_inst.inst_opcode <> RETFMP)` by
    (strip_tac >> reverse conj_tac >- (fs[MEM] >> metis_tac[]) >>
     strip_tac >> drule_all inl_reach_prefix_source >> strip_tac >>
     `MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM]` by
       (Cases_on `s.rc_inst.inst_opcode` >> fs[is_param_opcode_def,fmpRestoreCheckTheory.pre_fmp_opcode_def]) >>
     drule_all inl_reach_prefix_clone_param_opcode >> strip_tac >> fs[is_terminator_def]) >>
  drule_all inl_reach_aligned_branch_match >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_aligned_branch_phi_inputs >> simp[LET_THM] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all (SIMP_RULE bool_ss [LET_THM] inl_reach_next_branch_post) >> strip_tac >>
  drule_all inl_reach_prefix_pack_ordinary >> simp[inl_reach_cursor_component_equality]
QED
