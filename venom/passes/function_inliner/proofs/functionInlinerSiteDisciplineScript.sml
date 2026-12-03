Theory functionInlinerSiteDiscipline
Ancestors
  functionInlinerSiteReach functionInlinerSiteInv functionInlinerSitePtr
  functionInlinerSiteGuard functionInlinerSiteInvStatic
  functionInlinerSiteGuardedMemory functionInlinerSiteGuardedOffsets
  functionInlinerSiteGuardedTaint
  functionInlinerDefs functionInlinerContract o1PassContract ptrDiscipline
  unitMemInv lowerDloadDefs fcgDefs list

Theorem inline_site_guarded_access:
  !D C vs reach callee site_id ist fns ist' lo.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    fixed_region_reserved lo C /\ inliner_guarded_access lo C vs ==>
    inliner_guarded_access lo (C with ctx_functions := fns) vs
Proof
  cheat
QED

Theorem inline_site_fixed_region_reserved:
  !lo C fns.
    fixed_region_reserved lo C ==>
    fixed_region_reserved lo (C with ctx_functions := fns)
Proof
  simp[fixed_region_reserved_def]
QED

Theorem inline_site_guarded_inv:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D (C with ctx_functions := fns) vs ist'
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `inliner_guarded_site_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inliner_guarded_site_inv_def]) >>
  drule_all_then strip_assume_tac inline_at_site_inv_static >>
  drule_all_then assume_tac inline_site_guarded_access >>
  drule_all_then assume_tac inline_site_guarded_taint_transport >>
  `?P. EVERY (fn_ptr_ok P) (C with ctx_functions := fns).ctx_functions` by
    (qexists `P` >> simp[EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `EVERY (\fn. fn_ptr_ok P fn /\ _) fns`
       (drule_then (ACCEPT_TAC o CONJUNCT1) o SIMP_RULE bool_ss [EVERY_MEM])) >>
  `!stk PG G tn fn inst s.
     guarded_frame_reachable vs (C with ctx_functions := fns) stk PG G tn fn inst s ==>
     s.vs_alloca_next < dimword (:256) /\ inst_mem_ok_in_fn fn inst s /\
     w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
     dload_offset_ok (C with ctx_functions := fns) fn inst s` by
    (rpt gen_tac >> strip_tac >>
     drule_all_then assume_tac inline_site_guarded_dload_offset_ok >>
     imp_res_tac guarded_site_frame_memory_ok >> simp[]) >>
  rewrite_tac[inliner_guarded_site_inv_def] >> asm_rewrite_tac[] >>
  simp[] >> conj_tac
  >- (qexists `lo` >> simp[inline_site_fixed_region_reserved]) >>
  qexistsl_tac [`P`, `W'`] >> fs[]
QED
