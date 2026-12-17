Theory functionInlinerSiteReachPopPrefix
Ancestors
  functionInlinerSiteReachRewrite[qualified,ignore_grammar]
  functionInlinerSiteReachPrefix functionInlinerSiteReachPrefixSource
  functionInlinerSiteReachCopyPrefix functionInlinerSiteReachReturnSelect
  functionInlinerSiteReachCloneRestore functionInlinerSiteReachSavedLedger
  functionInlinerSiteReachCalls functionInlinerSiteReachSync functionInlinerSiteGuard
  functionInlinerSiteReachOperands functionInlinerContract o1PassContract
  opcodeClass o1ContractSimplifyCfgSrcFrame finite_map list

Theorem inl_reach_prefix_ret_aligned:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  wf_function t.rc_fn /\ inl_reach_prefix_aligned vs C C' lo D site t /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\ inliner_headroom_at C' t.rc_state /\
  t.rc_stack = tf::tstk /\ step_inst fuel C' t.rc_inst t.rc_state = IntRet ret te /\
  bind_outputs tf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state tf.cf_state te)) = SOME tp /\
  active_inst tf.cf_fn ti (tp with vs_inst_idx := SUC tf.cf_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_return_cursor t tf tstk ti tp)
Proof
  simp[inl_reach_prefix_aligned_def] >> strip_tac >>
  drule_all_then assume_tac inl_reach_aligned_headroom >>
  `inliner_shape_ok C /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions)` by
    metis_tac[inliner_guarded_shape_ptr] >>
  drule_all inl_reach_prefix_source >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule step_inst_intret_opcodes >> strip_tac >>
  `s.rc_inst.inst_opcode = t.rc_inst.inst_opcode` by
    (drule_all inl_reach_aligned_operands >> simp[LET_THM] >> strip_tac >> fs[MEM]) >>
  `t.rc_inst.inst_opcode = RET` by
    gvs[fmpRestoreCheckTheory.pre_fmp_opcode_def] >>
  `w.rw_coframes = []` by
    (CCONTR_TAC >>
     `MEM s.rc_inst.inst_opcode [RET;RETFMP]` by simp[] >>
     drule_all inl_reach_return_copy_begin >> strip_tac >>
     qhdtm_x_assum `inl_reach_prefix_copies`
       (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE[inl_reach_prefix_copies_def]) >>
     drule_all functionInlinerSiteReachRewriteTheory.inl_reach_return_copy_opcode >>
     Cases_on `0 < LENGTH cf.cf_inst.inst_outputs` >> fs[]) >>
  drule inl_reach_clone_ledger_view >> disch_then (assume_tac o CONJUNCT1) >>
  `inl_reach_saved_ledger vs C C' lo D site s.rc_stack w.rw_occ_stack
     w.rw_suspended t.rc_stack w.rw_sites w.rw_dyn L` by
    (qhdtm_x_assum `inl_reach_saved_ledger` mp_tac >> simp[]) >>
  drule_all inl_reach_saved_ledger_snapshot >> strip_tac >>
  Q.SUBGOAL_THEN `?P. EVERY (fn_ptr_ok P) C.ctx_functions` assume_tac >- metis_tac[] >>
  drule_all inl_reach_retained_return_select >> simp[LET_THM] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `inl_reach_aligned _ _ _ _ _ _ a b w'` >>
  `w'.rw_owner = v.rw_owner /\ b.rc_params = q.rc_params /\
   b.rc_state.vs_params = q.rc_state.vs_params /\
   w2n q.rc_state.vs_fmp <= w2n b.rc_state.vs_fmp` by
    fs[inl_reach_call_occ_def, inl_reach_call_frame_def] >>
  `?snap0. inl_reach_live_clone_ledger vs C C' lo D site a b w' L0 (TL A) snap0` by
    (`inl_reach_live_clone_ledger vs C C' lo D site s t w ((p,q,v)::L0) A snap /\
      w'.rw_sites = v.rw_sites` by metis_tac[] >>
     drule_all inl_reach_clone_ledger_pop >> strip_tac >> gvs[] >> metis_tac[]) >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >>
  disj1_tac >> qexistsl_tac [`a`,`w'`,`L0`,`TL A`,`snap0`] >> simp[]
QED
