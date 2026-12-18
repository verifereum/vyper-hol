Theory functionInlinerRound
Ancestors
  fcgReachableContext
  functionInlinerSiteCorrect functionInlinerSiteFit functionInlinerSiteInv
  functionInlinerSiteGuard functionInlinerRemovalAgree ctxLookupAgree
  functionInlinerRemovalShape functionInlinerGuardedAgree lowerDloadDefs
  functionInlinerFirstSplice functionInlinerDallocaClone functionInlinerDallocaFold
  functionInlinerRoundShape functionInlinerCandidateFold functionInlinerCandidateMask
  functionInlinerContract functionInlinerDefs o1PassContract
  ptrDiscipline unitShapeDefs fcgDefs venomExecSemantics venomWf venomState list
  functionInlinerSiteShape functionInlinerSitePtr functionInlinerSnapshotScan
  functionInlinerSnapshotCalls functionInlinerSnapshotGraph
  o1FnScheduleDecompHelpers
  fcgAnalysisProps venomInst venomFnInstsProofs fmpAnalysisProps relation
  ctxLookupAgreeHelpers
  functionInlinerCandidateTransport functionInlinerResultTransport

Theorem inline_candidate_guarded_inv:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    inliner_guarded_site_inv D C' vs ist'
Proof
  rpt gen_tac >> simp[inline_candidate_def] >> pairarg_tac >>
  rpt strip_tac >> gvs[] >>
  `inliner_shape_ok C` by fs[inliner_guarded_site_inv_def] >>
  drule_all inliner_reachable_callee_lookup >> strip_tac >>
  `!nm. MEM nm (fcg_analyze C).fcg_reachable <=>
         fcg_is_reachable (fcg_analyze C) nm` by simp[fcg_is_reachable_def] >>
  irule (CONJUNCT1 (SIMP_RULE (srw_ss()) [LET_THM, IMP_CONJ_THM]
    (Q.INST [`R` |-> `\a j b k. T`] (SPEC_ALL inliner_snapshot_fold_rule)))) >>
  metis_tac[]
QED

Theorem inline_candidate_correct:
  !D C vs callee ist C' ist'.
    inline_candidate C (fcg_analyze C) callee ist = (C', ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' ==>
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`D`, `vs`, `callee`,
    `\A B. ctx_sim D A B vs vs /\
      (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
        ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
                  t.vs_returndata = s.vs_returndata)`]
    (mp_tac o BETA_RULE) inline_candidate_guarded_transport >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      qspecl_then [`D`, `vs`] mp_tac
        (SIMP_RULE pure_ss [LET_THM, BETA_THM] inliner_result_transport_laws) >>
      asm_rewrite_tac[] >> strip_tac >>
      conj_tac
      >- (rpt gen_tac >> disch_tac >>
          `inliner_shape_ok A` by fs[inliner_guarded_site_inv_def] >>
          qpat_assum `!a. inliner_shape_ok a ==> _` (drule_then ACCEPT_TAC)) >>
      conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
      rpt gen_tac >> strip_tac >>
      `EVERY (\nm. fcg_is_reachable (fcg_analyze A) nm)
         (fcg_analyze A).fcg_reachable` by simp[EVERY_MEM, fcg_is_reachable_def] >>
      drule_all inline_site_correct >> strip_tac >>
      conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  disch_then drule_all >> strip_tac >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem remove_function_fits:
  !C vs name.
    ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
    (inlined_dallocas_fit vs (remove_function name C) <=> inlined_dallocas_fit vs C) /\
    ((ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
     (inliner_headroom_ok vs (remove_function name C) <=> inliner_headroom_ok vs C)) /\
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
  PURE_REWRITE_TAC [GSYM IMP_CONJ_THM] >> strip_tac >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `(!n. C.ctx_entry = SOME n ==> R n)` by metis_tac[] >>
  `(inliner_headroom_ok vs (remove_function name C) <=> inliner_headroom_ok vs C)` by
    (simp[inliner_headroom_ok_def] >>
     eq_tac >> strip_tac >> irule mem_inv_ctx_agree
     >- (qexistsl_tac [`R`, `remove_function name C`] >>
         fs[inliner_headroom_at_def, ctx_agree_sym]) >>
     qexistsl_tac [`R`, `C`] >> fs[inliner_headroom_at_def]) >>
  simp[inlined_frames_fit_def]
QED

val remove_function_shape_agree_tac =
  drule_all remove_function_shape_transport >> strip_tac >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def];

Theorem remove_function_guarded_inv:
  !D C vs ist name.
    inliner_guarded_site_inv D C vs ist /\
    ~fcg_is_reachable (fcg_analyze C) name /\
    (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
    inliner_guarded_site_inv D (remove_function name C) vs ist
Proof
  rpt gen_tac >> strip_tac >> fs[inliner_guarded_site_inv_def] >>
  remove_function_shape_agree_tac >>
  `!stk PG G tn fn inst s.
     guarded_frame_reachable vs (remove_function name C) stk PG G tn fn inst s ==>
     guarded_frame_reachable vs C stk PG G tn fn inst s /\
     (!fuel. active_inst fn inst s ==>
      step_inst fuel (remove_function name C) inst s = step_inst fuel C inst s)` by
    (rpt gen_tac >> strip_tac >>
     drule_all guarded_frame_reachable_ctx_agree_back >> simp[]) >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `!s. inliner_headroom_at (remove_function name C) s <=> inliner_headroom_at C s` by
    simp[inliner_headroom_at_def] >>
  `!stk PG G tn fn inst s.
     inliner_checked_reachable vs (remove_function name C) stk PG G tn fn inst s ==>
     inliner_checked_reachable vs C stk PG G tn fn inst s /\
     (!fuel. active_inst fn inst s ==>
      step_inst fuel (remove_function name C) inst s = step_inst fuel C inst s)` by
    (rpt gen_tac >> strip_tac >>
     drule_all inliner_checked_reachable_ctx_agree_back >> simp[]) >>
  `(remove_function name C).ctx_global_reserved = C.ctx_global_reserved` by
    simp[remove_function_def] >>
  simp[inliner_guarded_site_inv_def] >> rpt conj_tac
  >- (qexistsl_tac [`fn`, `lbl`] >> simp[] >>
      fs[ctx_agree_def] >> metis_tac[])
  >- simp[remove_function_def, EVERY_FILTER_IMP]
  >- (qexists_tac `lo` >> conj_tac
      >- fs[fixed_region_reserved_def] >>
      fs[inliner_guarded_access_def] >> rpt gen_tac >> strip_tac >>
      qpat_assum `!a b c d e i t. guarded_frame_reachable vs (remove_function name C) a b c d e i t ==> _`
        (drule_then strip_assume_tac) >>
      qpat_assum `!a b c d e i t. guarded_frame_reachable vs C a b c d e i t ==> allocas_from lo t /\ _`
        (drule_then strip_assume_tac) >>
      simp[] >> strip_tac >>
      qpat_assum `!a b c d e i t. inliner_checked_reachable vs (remove_function name C) a b c d e i t ==> _`
        (drule_then strip_assume_tac) >>
      metis_tac[])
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
  remove_function_shape_agree_tac >>
  `(remove_function name C).ctx_global_reserved = C.ctx_global_reserved` by
    simp[remove_function_def] >>
  `!fn. MEM fn (remove_function name C).ctx_functions ==> MEM fn C.ctx_functions` by
    simp[remove_function_def, MEM_FILTER] >>
  reverse conj_tac
  >- (gen_tac >> sym_tac >> irule run_context_ctx_agree >> metis_tac[]) >>
  simp[inliner_site_inv_def] >> rpt conj_tac
  >- (irule mem_inv_ctx_agree >> metis_tac[unitMemInvTheory.raw_mem_ok_def])
  >- (irule mem_inv_ctx_agree >> qexistsl_tac [`R`, `C`] >> simp[])
  >- simp[remove_function_def, EVERY_FILTER_IMP]
  >- (qexists_tac `lo` >> rpt conj_tac
      >- fs[fixed_region_reserved_def]
      >- (irule ptrDisciplineAgreeTheory.ptr_discipline_ctx_agree >> metis_tac[]) >>
      fs[inliner_uncut_rfp_checked_def] >>
      rpt gen_tac >> strip_tac >>
      drule_all ptrDisciplineAgreeTheory.frame_reachable_while_ctx_agree_back >>
      strip_tac >> metis_tac[])
  >- (irule ptrDisciplineAgreeTheory.taint_within_ctx_agree >> metis_tac[])
  >- fs[fmp_free_ctx_def, remove_function_def, EVERY_FILTER_IMP]
  >- (irule mem_inv_ctx_agree >> metis_tac[dload_offset_ok_def])
  >> qexistsl_tac [`P`, `W'`] >> simp[remove_function_def, EVERY_FILTER_IMP]
QED

(* The round's deletion consumes the pre-removal facts, while the
   next round starts with reachability in the filtered context. *)
Theorem inliner_round_success_boundary:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    ?name callee A.
      select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
      lookup_function name C.ctx_functions = SOME callee /\
      MEM callee (reachable_ctx C).ctx_functions /\
      inline_candidate C (fcg_analyze C) callee ist = (A,ist') /\
      C' = remove_function name A /\
      ctx_wf A /\ ~fcg_is_reachable (fcg_analyze A) name /\
      (ctx_has_dalloca A ==> ctx_has_dalloca C') /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk'
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  fs[function_inliner_round_def] >>
  rename1 `select_inline_candidate _ _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> gvs[] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >> gvs[] >>
  rename1 `inline_candidate C (fcg_analyze C) callee ist = (A,ist')` >>
  `callee.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `fcg_is_reachable (fcg_analyze C) name` by
    (fs[EVERY_MEM] >> metis_tac[select_inline_candidate_snapshot]) >>
  `MEM callee (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  qpat_assum `inliner_guarded_site_inv _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inliner_guarded_site_inv_def]) >>
  drule_all inline_candidate_shape >> strip_tac >>
  `(ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A))` by
    metis_tac[function_inliner_round_has_dalloca] >>
  `!nm. nm <> name /\ fcg_is_reachable (fcg_analyze C) nm ==>
        fcg_is_reachable (fcg_analyze A) nm` by
    (drule_all inliner_reachable_callee_lookup >> strip_tac >>
     qpat_x_assum `inline_candidate C _ callee ist = _` mp_tac >>
     simp[inline_candidate_def] >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
     `!nm. nm <> callee.fn_name ==>
           (fcg_is_reachable (fcg_analyze C) nm <=>
            fcg_is_reachable (fcg_analyze (C with ctx_functions := fns')) nm)` by
       (gen_tac >> disch_tac >>
        irule (CONJUNCT2 (SIMP_RULE (srw_ss()) [LET_THM, IMP_CONJ_THM]
         (Q.INST [`R` |-> `\a j b k. T`] (SPEC_ALL inliner_snapshot_fold_rule)))) >>
        simp[fcg_is_reachable_def] >> metis_tac[]) >>
     metis_tac[]) >>
  simp[EVERY_MEM, MEM_FILTER] >>
  metis_tac[EVERY_MEM, remove_function_reachable_names]
QED

Theorem function_inliner_round_correct:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist /\
    inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\ inliner_headroom_ok vs C' ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ inliner_headroom_ok vs C /\
    ctx_sim D C C' vs vs /\ inliner_site_inv D C' vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t. run_context fuel' C' vs = Abort Revert_abort t /\
                t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> strip_tac >>
  drule_all inliner_round_success_boundary >> strip_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  qpat_x_assum `C' = remove_function _ _` SUBST_ALL_TAC >>
  drule_all remove_function_fits >> strip_tac >>
  `inlined_frames_fit vs A /\ inlined_dallocas_fit vs A /\
   inliner_headroom_ok vs A` by metis_tac[] >>
  drule_all inline_candidate_correct >> strip_tac >>
  drule_all remove_function_correct >> strip_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  conj_tac >- (simp[ctx_sim_def] >> fs[ctx_sim_def]) >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  asm_rewrite_tac[] >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem function_inliner_round_guarded_inv:
  !D C vs walk threshold ist C' walk' ist'.
    function_inliner_round C walk threshold ist = SOME (C', walk', ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_guarded_site_inv D C vs ist ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inliner_guarded_site_inv D C' vs ist'
Proof
  rpt gen_tac >> strip_tac >>
  drule_all inliner_round_success_boundary >> strip_tac >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  drule_all inline_candidate_guarded_inv >> strip_tac >>
  gvs[] >> irule remove_function_guarded_inv >> simp[]
QED
