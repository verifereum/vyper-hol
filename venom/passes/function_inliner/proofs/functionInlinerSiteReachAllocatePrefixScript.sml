Theory functionInlinerSiteReachAllocatePrefix
Ancestors
  functionInlinerSiteReachAllocate functionInlinerSiteReachAllocationGuard
  functionInlinerSiteReachPrefix functionInlinerSiteReachPrefixSource
  functionInlinerSiteReachCloneRestore functionInlinerSiteReachScalar
  functionInlinerSiteGuard functionInlinerSiteRun functionInlinerSiteReachSync
  functionInlinerSiteReachTargetShape functionInlinerContract venomWf venomInst list

Theorem inl_reach_prefix_allocate:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  C' = C with ctx_functions := fns /\
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  inl_reach_live_clone_ledger vs C C' lo D site s t w L A snap /\
  ALL_DISTINCT (fn_labels t.rc_fn) /\ MEM t.rc_inst.inst_opcode [ALLOCA;DALLOCA] /\
  inliner_allocation_fits vs C' t.rc_inst t.rc_state /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?lbl. fn_entry_label site.site_callee = SOME lbl` by
    (Cases_on `site.site_callee.fn_blocks` >>
     fs[inl_site_layout_def, LET_THM, wf_function_def, fn_has_entry_def,
        fn_entry_label_def, entry_block_def]) >>
  `lo <= vs.vs_alloca_next` by fs[inliner_guarded_access_def] >>
  drule_all inl_reach_prefix_source >> strip_tac >>
  drule_all inl_reach_aligned_allocation_guard >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `C' = C with ctx_functions := fns` kall_tac >>
  drule_all inl_reach_next_allocate_select >> strip_tac >>
  qmatch_asmsub_abbrev_tac `inl_reach_aligned _ _ _ _ _ _ p u w'` >>
  `inl_reach_live_clone_ledger vs C C' lo D site p u w' L A snap` by
    (irule inl_reach_clone_ledger_advance >> simp[] >>
     qexistsl_tac [`s`,`t`,`w`] >> simp[Abbr `p`, Abbr `u`]) >>
  `inl_reach_scalar_advance t ti raw = u` by simp[Abbr `u`, inl_reach_scalar_advance_def] >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >>
  disj1_tac >> qexistsl_tac [`p`,`w'`,`L`,`A`,`snap`] >> simp[]
QED
