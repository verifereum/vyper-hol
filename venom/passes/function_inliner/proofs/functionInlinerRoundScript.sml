Theory functionInlinerRound
Ancestors
  functionInlinerSiteCorrect functionInlinerSiteFit functionInlinerSiteInv
  functionInlinerSiteGuard functionInlinerRemovalAgree ctxLookupAgree
  functionInlinerRemovalShape functionInlinerGuardedAgree lowerDloadDefs
  functionInlinerFirstSplice functionInlinerDallocaClone functionInlinerDallocaFold
  functionInlinerContract functionInlinerDefs o1PassContract
  ptrDiscipline unitShapeDefs fcgDefs venomExecSemantics venomWf venomState list

Theorem inline_candidate_shape:
  !C walk threshold ist name callee C' ist' P W.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    inliner_shape_ok C /\ inliner_site_fresh C ist /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C).ctx_functions /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C) ==>
    inliner_shape_ok C' /\ ctx_wf C' /\ inliner_site_fresh C' ist' /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (reachable_ctx C').ctx_functions /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C'.ctx_functions /\
    inline_ptr_ok P W (reachable_ctx C') /\
    ~fcg_is_reachable (fcg_analyze C') name
Proof
  cheat
QED

Theorem inline_candidate_guarded_inv:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D C' vs ist'
Proof
  cheat
QED

Theorem inline_candidate_correct:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  cheat
QED

Theorem remove_function_fits:
  !C vs name.
    ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    (inlined_dallocas_fit vs (remove_function name C) <=> inlined_dallocas_fit vs C) /\
    ((ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
     (inlined_frames_fit vs (remove_function name C) <=> inlined_frames_fit vs C))
Proof
  rpt gen_tac >> strip_tac >> drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  `!fn inst s. raw_reachable vs (remove_function name C) fn inst s <=>
                raw_reachable vs C fn inst s` by
    metis_tac[raw_reachable_ctx_agree, ctx_agree_sym] >>
  conj_tac >- simp[inlined_dallocas_fit_def] >>
  strip_tac >>
  `ctx_has_dalloca (remove_function name C) ==> ctx_has_dalloca C` by
    (simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
     metis_tac[]) >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by metis_tac[] >>
  simp[inlined_frames_fit_def]
QED

Theorem remove_function_guarded_inv:
  !D C vs ist name.
    inliner_guarded_site_inv D C vs ist /\
    ~fcg_is_reachable (fcg_analyze C) name /\
    (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
    inliner_guarded_site_inv D (remove_function name C) vs ist
Proof
  rpt gen_tac >> strip_tac >> fs[inliner_guarded_site_inv_def] >>
  drule_all remove_function_shape_transport >> strip_tac >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  `!stk PG G tn fn inst s.
     guarded_frame_reachable vs (remove_function name C) stk PG G tn fn inst s ==>
     guarded_frame_reachable vs C stk PG G tn fn inst s /\
     (!fuel. active_inst fn inst s ==>
      step_inst fuel (remove_function name C) inst s = step_inst fuel C inst s)` by
    (rpt gen_tac >> strip_tac >>
     drule_all guarded_frame_reachable_ctx_agree_back >> simp[]) >>
  `(remove_function name C).ctx_global_reserved = C.ctx_global_reserved` by
    simp[remove_function_def] >>
  simp[inliner_guarded_site_inv_def] >> rpt conj_tac
  >- (qexistsl_tac [`fn`, `lbl`] >> simp[] >>
      fs[ctx_agree_def] >> metis_tac[])
  >- simp[remove_function_def, EVERY_FILTER_IMP]
  >- (qexists_tac `lo` >> conj_tac
      >- fs[fixed_region_reserved_def] >>
      `ctx_has_dalloca (remove_function name C) ==> ctx_has_dalloca C` by
        (simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
         metis_tac[]) >>
      fs[inliner_guarded_access_def] >> rpt gen_tac >> strip_tac >>
      first_assum (drule_then strip_assume_tac) >> metis_tac[])
  >- (qpat_x_assum `inliner_guarded_taint D C vs` mp_tac >>
      simp[inliner_guarded_taint_def] >> strip_tac >> conj_tac
      >- (rpt gen_tac >> strip_tac >>
          first_assum (drule_then strip_assume_tac) >> metis_tac[]) >>
      rpt gen_tac >> simp[inliner_guarded_final_taint_def] >> strip_tac >>
      first_assum (drule_then strip_assume_tac) >>
      qpat_x_assum `!t tt ret. inliner_guarded_final_taint vs C t tt ret ==> _`
        (mp_tac o REWRITE_RULE [inliner_guarded_final_taint_def]) >> metis_tac[])
  >- fs[fmp_free_ctx_def, remove_function_def, EVERY_FILTER_IMP]
  >- (rpt gen_tac >> strip_tac >> first_assum (drule_then strip_assume_tac) >>
      fs[dload_offset_ok_def] >> metis_tac[])
  >> qexistsl_tac [`P`, `W'`] >> simp[remove_function_def, EVERY_FILTER_IMP]
QED

Theorem remove_function_correct:
  !D C vs ist name.
    inliner_site_inv D C vs ist /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    inliner_site_inv D (remove_function name C) vs ist /\
    (!fuel. run_context fuel (remove_function name C) vs = run_context fuel C vs)
Proof
  rpt gen_tac >> strip_tac >> fs[inliner_site_inv_def] >>
  drule_all remove_function_shape_transport >> strip_tac >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  `(remove_function name C).ctx_global_reserved = C.ctx_global_reserved` by
    simp[remove_function_def] >>
  `!fn. MEM fn (remove_function name C).ctx_functions ==> MEM fn C.ctx_functions` by
    simp[remove_function_def, MEM_FILTER] >>
  reverse conj_tac
  >- (gen_tac >> sym_tac >> irule run_context_ctx_agree >> metis_tac[]) >>
  simp[inliner_site_inv_def] >> rpt conj_tac
  >- (irule mem_inv_ctx_agree >> metis_tac[unitMemInvTheory.raw_mem_ok_def])
  >- simp[remove_function_def, EVERY_FILTER_IMP]
  >- (qexists_tac `lo` >> rpt conj_tac
      >- fs[fixed_region_reserved_def]
      >- (irule ptrDisciplineAgreeTheory.ptr_discipline_ctx_agree >> metis_tac[]) >>
      fs[inliner_uncut_rfp_checked_def] >> rpt gen_tac >> strip_tac >>
      drule_all ptrDisciplineAgreeTheory.frame_reachable_ctx_agree_back >>
      strip_tac >> metis_tac[])
  >- (irule ptrDisciplineAgreeTheory.taint_within_ctx_agree >> metis_tac[])
  >- fs[fmp_free_ctx_def, remove_function_def, EVERY_FILTER_IMP]
  >- (irule mem_inv_ctx_agree >> metis_tac[dload_offset_ok_def])
  >> qexistsl_tac [`P`, `W'`] >> simp[remove_function_def, EVERY_FILTER_IMP]
QED

Theorem function_inliner_round_has_dalloca:
  !C walk threshold ist name callee C' ist'.
    select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
    lookup_function name C.ctx_functions = SOME callee /\
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    inliner_shape_ok C /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    ctx_has_dalloca C' ==>
    ctx_has_dalloca (remove_function name C')
Proof
  rpt gen_tac >> strip_tac >> drule_all selected_candidate_first_splice >>
  disch_then (qspec_then `ist` strip_assume_tac) >>
  `callee.fn_name = name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
  Cases_on `FOLDL
    (\(fns,s) i. inline_at_site (fcg_analyze C).fcg_reachable callee i.inst_id fns s)
    (C.ctx_functions,ist) (fcg_get_call_sites (fcg_analyze C) callee.fn_name)` >>
  rename1 `FOLDL _ _ _ = (fns,out_st)` >>
  qpat_x_assum `inline_candidate _ _ _ _ = _` mp_tac >>
  simp[inline_candidate_def] >> strip_tac >>
  Cases_on `EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee)`
  >- (drule_all inline_one_site_copies_dalloca >> strip_tac >>
      `ctx_has_dalloca (remove_function callee.fn_name
                         (C with ctx_functions := mid))` by
        (simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
         qexists_tac `caller'` >> simp[GSYM EXISTS_MEM]) >>
      `FOLDL
         (\(fns,s) i. inline_at_site (fcg_analyze C).fcg_reachable callee i.inst_id fns s)
         ((C with ctx_functions := mid).ctx_functions,st) sites = (fns,out_st)` by
        (qpat_x_assum `FOLDL _ _ _ = _` mp_tac >> simp[pairTheory.UNCURRY]) >>
      drule inline_site_fold_dalloca_witness >>
      disch_then (mp_tac o CONJUNCT1) >> simp[]) >>
  drule inline_site_fold_dalloca_witness >>
  disch_then (mp_tac o CONJUNCT2) >> impl_tac
  >- (simp[] >> `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
        fs[inliner_shape_ok_def] >>
      rpt strip_tac >> drule_all fmpLowerPropsTheory.fmp_lookup_function_self >> simp[]) >>
  strip_tac >>
  qpat_x_assum `C with ctx_functions := fns = C'` (SUBST_ALL_TAC o SYM) >>
  fs[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
  qexists_tac `fn` >> simp[] >> reverse conj_tac
  >- (qexists_tac `inst` >> simp[]) >>
  strip_tac >>
  `fn = callee` by
    (qpat_assum `!fn. MEM fn fns /\ _ ==> _` (qspec_then `fn` mp_tac) >> simp[]) >>
  qpat_x_assum `EVERY _ (fn_insts callee)` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  disch_then (qspec_then `inst` mp_tac) >> fs[]
QED

Theorem function_inliner_round_correct:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  cheat
QED

Theorem function_inliner_round_guarded_inv:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inliner_guarded_site_inv D C' vs ist'
Proof
  cheat
QED
