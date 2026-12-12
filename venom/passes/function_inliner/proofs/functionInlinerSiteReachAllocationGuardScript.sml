Theory functionInlinerSiteReachAllocationGuard
Ancestors
  functionInlinerSiteReachAllocate functionInlinerSiteReachFit
  functionInlinerSiteReachOperands functionInlinerSiteReachSync
  functionInlinerSiteShape functionInlinerSiteGuard
  finite_map list words

Theorem inl_reach_aligned_allocation_guard:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  inliner_headroom_at C s.rc_state /\
  MEM t.rc_inst.inst_opcode [ALLOCA; DALLOCA] /\
  inliner_allocation_fits vs C' t.rc_inst t.rc_state ==>
  MEM s.rc_inst.inst_opcode [ALLOCA; DALLOCA] /\
  inliner_allocation_fits vs C s.rc_inst s.rc_state /\
  s.rc_state.vs_alloca_next < dimword (:256) /\
  t.rc_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  (ctx_has_dalloca C ==> s.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  (ctx_has_dalloca C' ==> t.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  `s.rc_inst.inst_opcode = t.rc_inst.inst_opcode /\
   guarded_frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
     s.rc_fn s.rc_inst s.rc_state /\
   w.rw_frame.if_state = s.rc_state /\
   inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
     (w.rw_frame::w.rw_coframes) t.rc_state` by
    (drule_all inl_reach_aligned_operands >> simp[LET_THM] >>
     strip_tac >> fs[]) >>
  `MEM s.rc_inst.inst_opcode [ALLOCA; DALLOCA]` by fs[] >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    (strip_tac >> drule_all inline_at_site_has_dalloca >> simp[]) >>
  `s.rc_state.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> s.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (drule inl_reach_guarded_frontier >> simp[]) >>
  `t.rc_state.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C' ==> t.rc_state.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (qpat_assum `inl_reach_guarded vs C' t`
       (mp_tac o REWRITE_RULE[inl_reach_guarded_def]) >>
     disch_then (mp_tac o MATCH_MP inl_reach_guarded_frontier) >> simp[]) >>
  drule_all inl_reach_allocation_inputs >> strip_tac >>
  `inliner_allocation_fits vs C s.rc_inst w.rw_frame.if_state` by
    (drule inl_reach_source_fit >> disch_then irule >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`C'`, `t.rc_inst`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
     >- (strip_tac >>
         qpat_assum `w.rw_frame.if_state = s.rc_state` SUBST_ALL_TAC >>
         qpat_x_assum `s.rc_inst.inst_opcode = ALLOCA ==> _`
           (drule_then strip_assume_tac) >>
         qpat_x_assum `FLOOKUP s.rc_state.vs_allocas s.rc_inst.inst_id = NONE ==> _`
           (drule_then strip_assume_tac) >>
         reverse conj_tac >- first_assum ACCEPT_TAC >>
         Cases_on `FLOOKUP t.rc_state.vs_allocas t.rc_inst.inst_id`
         >- metis_tac[] >>
         rename1 `_ = SOME entry` >> Cases_on `entry` >>
         metis_tac[optionTheory.SOME_11])
     >- (strip_tac >> sym_tac >>
         qpat_x_assum `s.rc_inst.inst_opcode = ALLOCA ==> _`
           (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
     rpt strip_tac >>
     qpat_assum `w.rw_frame.if_state = s.rc_state` SUBST_ALL_TAC >>
     qpat_x_assum `s.rc_inst.inst_opcode = DALLOCA ==> _`
       (drule_then (qspec_then `sz_op` mp_tac)) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >>
     qexistsl_tac [`inl_map_operand w.rw_frame.if_var sz_op`, `sz`] >>
     metis_tac[]) >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    (qpat_assum `w.rw_frame.if_state = s.rc_state` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
