Theory functionInlinerSiteReachPrefix
Ancestors
  functionInlinerSiteReachEntryLedger functionInlinerSiteReachCloneRestore
  functionInlinerSiteReachTargetShape functionInlinerSiteReachRetainedInvokeInputs
  functionInlinerSiteReachOrdinaryPack functionInlinerSiteReachScalar
  functionInlinerSiteReachForward functionInlinerSiteReachSync
  functionInlinerSiteGuard functionInlinerSiteReachCalls functionInlinerSiteReachSavedLedger
  functionInlinerSiteReachOrdinaryPost
  ptrDisciplineControl finite_map words

Definition inl_reach_prefix_aligned_def:
  inl_reach_prefix_aligned vs C C' lo D site t <=>
    ?s w L A snap. inl_reach_aligned vs C C' lo D site s t w /\
      inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap
End

(* k = 0 denotes the original aligned cursor. Larger k retains that same
   cursor and its ledger, but relates the current state via the copy view. *)
Definition inl_reach_prefix_copies_def:
  inl_reach_prefix_copies vs C C' lo D site s first w t k g cf stk <=>
    inl_reach_aligned vs C C' lo D site s first w /\
    MEM s.rc_inst.inst_opcode [RET;RETFMP] /\
    w.rw_coframes = [g] /\ s.rc_stack = cf::stk /\ g.if_var = I /\
    k <= LENGTH cf.cf_inst.inst_outputs /\ inl_reach_copy_steps C' k first t /\
    inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
      [w.rw_frame; inl_reach_copy_view k cf.cf_inst.inst_outputs g] t.rc_state /\
    inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame t.rc_prov t.rc_taint.t_var /\
    inl_reach_frame_ghost w.rw_sites w.rw_dyn
      (inl_reach_copy_view k cf.cf_inst.inst_outputs g) t.rc_prov t.rc_taint.t_var /\
    inl_reach_zero_offsets w.rw_frame t.rc_prov t.rc_state /\
    inl_reach_zero_offsets (inl_reach_copy_view k cf.cf_inst.inst_outputs g) t.rc_prov t.rc_state /\
    inl_reach_shared_taint s.rc_taint t.rc_taint /\
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\
    inl_reach_active t
End

Definition inl_reach_prefix_def:
  inl_reach_prefix vs C C' lo D site t <=>
    inl_reach_prefix_aligned vs C C' lo D site t \/
    (?s first w k g cf stk L A snap.
       0 < k /\ inl_reach_prefix_copies vs C C' lo D site s first w t k g cf stk /\
       inl_reach_live_clone_ledger vs C C' lo D site s first w L A snap) \/
    inliner_cut_safe_window t.rc_fn t.rc_state
End

Theorem inl_reach_prefix_entry:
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
  inl_reach_prefix vs C C' lo D site
    <|rc_stack := []; rc_params := []; rc_prov := FEMPTY;
      rc_taint := entry_taint; rc_fn := tf; rc_inst := ti; rc_state := t|>
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_entry_ledger >> simp[LET_THM] >> strip_tac >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >> disj1_tac >>
  qexistsl_tac [`s`,`w`,`[]`,`[]`,`NONE`] >> simp[] >>
  irule inl_reach_clone_ledger_initial >> simp[] >>
  drule enters_block_current_bb >> simp[] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `inl_reach_aligned _ _ _ _ _ _ _ t0 _` >>
  `fn_entry_label t0.rc_fn = SOME t0.rc_state.vs_current_bb` by simp[Abbr `t0`] >>
  gvs[] >> metis_tac[inl_reach_entry_no_coframes]
QED

val _ = temp_clear_overloads_on "tops";

Theorem inl_reach_prefix_call_aligned:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  ALL_DISTINCT (fn_labels t.rc_fn) /\
  inl_reach_prefix_aligned vs C C' lo D site t /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\ inliner_headroom_at C' t.rc_state /\
  t.rc_inst.inst_opcode = INVOKE /\ decode_invoke t.rc_inst = SOME (nm,tops) /\
  lookup_function nm C'.ctx_functions = SOME tf /\ eval_operands tops t.rc_state = SOME targs /\
  setup_callee tf targs t.rc_state = SOME ct /\ enters_block tf ct ts /\ active_inst tf ti ts ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_call_cursor t tops tf ti ts)
Proof
  simp[inl_reach_prefix_aligned_def] >> strip_tac >>
  drule_all_then assume_tac inl_reach_aligned_headroom >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inl_reach_retained_invoke_ledger_inputs >> strip_tac >>
  drule_all inl_reach_retained_call_select >> strip_tac >>
  drule inl_reach_clone_ledger_view >> disch_then (assume_tac o CONJUNCT1) >>
  drule_all inl_reach_saved_ledger_push >> strip_tac >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >> disj1_tac >>
  qexistsl_tac [`inl_reach_call_cursor s ops fn i cs`, `w'`, `(s,t,w)::L`, `snap::A`, `NONE`] >>
  conj_tac >- metis_tac[] >> irule inl_reach_clone_ledger_push >>
  simp[inl_reach_call_cursor_def]
QED

Theorem inl_reach_prefix_pack_ordinary:
  inl_reach_aligned vs C C' lo D site s t w /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  inl_reach_ordinary_post vs C C' lo D site s t w q u H ==>
  inl_reach_prefix vs C C' lo D site u
Proof
  strip_tac >> drule_all inl_reach_ordinary_pack >> strip_tac >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >> disj1_tac >>
  qexistsl_tac [`q`,`inl_reach_ordinary_witness w q u H`,`L`,`A`,`snap`] >> simp[] >>
  irule inl_reach_clone_ledger_advance >>
  simp[inl_reach_ordinary_witness_fields, LET_THM, SUBMAP_REFL] >>
  qexistsl_tac [`s`,`t`,`w`] >>
  fs[inl_reach_ordinary_post_def, inl_reach_ordinary_witness_def, LET_THM, SUBMAP_REFL]
QED
