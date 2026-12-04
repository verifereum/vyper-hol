Theory functionInlinerSiteReachEntryLedger
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteReachSavedLedger
  venomExecProofs contextCodegenRel

Theorem inl_reach_saved_empty_target[local]:
  inl_reach_saved sites dyn stk U susp [] ==> stk = [] /\ U = [] /\ susp = []
Proof
  Cases_on `susp` >- simp[inl_reach_saved_def] >>
  rename1 `h::rest` >> PairCases_on `h` >> simp[inl_reach_saved_def]
QED

Theorem inl_reach_aligned_empty_ledger[local]:
  inl_reach_aligned vs C C' lo D site s t w /\ t.rc_stack = [] ==>
  inl_reach_saved_ledger vs C C' lo D site
    (DROP (LENGTH w.rw_coframes) s.rc_stack)
    (DROP (LENGTH w.rw_coframes) w.rw_occ_stack)
    w.rw_suspended t.rc_stack w.rw_sites w.rw_dyn []
Proof
  strip_tac >> Cases_on `w.rw_coframes`
  >- (fs[inl_reach_aligned_def] >>
      drule inl_reach_saved_empty_target >> simp[inl_reach_saved_ledger_def]) >>
  rename1 `w.rw_coframes = g::gs` >> Cases_on `gs` >> fs[inl_reach_aligned_def] >>
  drule inl_reach_saved_empty_target >> simp[inl_reach_saved_ledger_def]
QED

Theorem inl_reach_sync_zero_index[local]:
  inl_reach_sync vs C C' lo D site t /\ t.rc_state.vs_inst_idx = 0 ==>
  ?s w. inl_reach_aligned vs C C' lo D site s t w
Proof
  simp[inl_reach_sync_def] >> strip_tac
  >- metis_tac[]
  >- (fs[inl_reach_return_copy_def] >>
      Cases_on `k` >> gvs[inl_reach_copy_steps_def]) >>
  fs[inl_reach_forward_window_def]
QED

Theorem inl_reach_entry_ledger:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\
  o1_run_state_ok vs /\ inliner_guarded_site_inv D C vs ist /\
  inliner_guarded_access lo C vs /\ inl_site_layout C C' id ist ist' site /\
  C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME tf /\
  fn_entry_label tf = SOME tlbl /\
  enters_block tf (vs with <|vs_prev_bb := NONE; vs_current_bb := tlbl;
                            vs_inst_idx := 0|>) t /\
  active_inst tf ti t /\ vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) ==>
  ?s w. inl_reach_aligned vs C C' lo D site s (<|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint; rc_fn := tf; rc_inst := ti; rc_state := t|>) w /\
          inl_reach_saved_ledger vs C C' lo D site
            (DROP (LENGTH w.rw_coframes) s.rc_stack)
            (DROP (LENGTH w.rw_coframes) w.rw_occ_stack)
            w.rw_suspended (<|rc_stack := []; rc_params := []; rc_prov := FEMPTY; rc_taint := entry_taint; rc_fn := tf; rc_inst := ti; rc_state := t|>).rc_stack w.rw_sites w.rw_dyn []
Proof
  pure_rewrite_tac[LET_THM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >> strip_tac >>
  drule_all_then assume_tac inl_reach_sync_entry >>
  `t.vs_inst_idx = 0` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >> simp[enters_block_def] >>
     strip_tac >> drule_at Any eval_phis_no_prev >> simp[]) >>
  qmatch_asmsub_abbrev_tac `inl_reach_sync _ _ _ _ _ _ t0` >>
  `t0.rc_state.vs_inst_idx = 0` by simp[Abbr `t0`] >>
  drule_all_then strip_assume_tac inl_reach_sync_zero_index >>
  `t0.rc_stack = []` by simp[Abbr `t0`] >>
  drule_all_then assume_tac inl_reach_aligned_empty_ledger >>
  qexistsl_tac [`s`,`w`] >> simp[]
QED
