Theory functionInlinerScopedLoop
Ancestors
  o2FunctionInlinerContract
  fcgReachableContext functionInlinerScopedCandidate functionInlinerScopedRemoval
  functionInlinerScopedBoundary functionInlinerRoundShape functionInlinerRemovalShape
  functionInlinerResultTransport functionInlinerPtrCheck functionInlinerContract
  functionInlinerFirstSplice fmpAnalysisProps
  functionInlinerRestoreContract functionInlinerDefs
  o1PassContract ptrDiscipline fcgDefs venomInst list pair

Overload scoped_fits[local] = ``\vs C.
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs``

Overload inliner_sim[local] = ``\D vs A B.
  ctx_sim D A B vs vs /\
  (!fuel s. run_context fuel A vs = Abort Revert_abort s ==>
     ?fuel' t. run_context fuel' B vs = Abort Revert_abort t /\
               t.vs_returndata = s.vs_returndata)``

Triviality inliner_scoped_round_at:
  function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist ==>
  EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
  inliner_scoped_site_inv_at shape lo D C' vs ist' /\
  (scoped_fits vs C' ==> scoped_fits vs C /\ inliner_sim D vs C C')
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  fs[function_inliner_round_def] >>
  rename1 `select_inline_candidate _ _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> gvs[] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >> gvs[] >>
  rename1 `inline_candidate C (fcg_analyze C) callee ist = (A,ist')` >>
  `callee.fn_name = name` by metis_tac[lookup_function_name] >>
  `fcg_is_reachable (fcg_analyze C) name` by
    (fs[EVERY_MEM] >> metis_tac[select_inline_candidate_snapshot]) >>
  `MEM callee (reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)
    (BETA_RULE inline_candidate_scoped_transport_at) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_all_then strip_assume_tac inline_candidate_shape_at >>
  `ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A)` by
    metis_tac[function_inliner_round_has_dalloca_at] >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) remove_function_scoped_inv_at >>
  conj_tac
  >- (simp[EVERY_MEM, MEM_FILTER, remove_function_reachable_names] >>
      rpt strip_tac >>
      qpat_assum `!nm. nm <> callee.fn_name ==> _` (qspec_then `nm` mp_tac) >>
      simp[] >> fs[EVERY_MEM] >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) remove_function_scoped_fits >>
  qpat_x_assum `scoped_fits vs A ==> _` mp_tac >>
  impl_tac >- fs[] >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- fs[ctx_sim_def] >>
  asm_rewrite_tac[] >> first_assum ACCEPT_TAC
QED

Triviality scoped_loop_refl_at:
  dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist ==>
  (?k. inliner_scoped_site_inv_at shape lo D C vs k) /\
  (scoped_fits vs C ==> scoped_fits vs C /\ inliner_sim D vs C C)
Proof
  BETA_TAC >> strip_tac >>
  conj_tac >- (qexists_tac `ist` >> first_assum ACCEPT_TAC) >>
  disch_tac >>
  `inliner_shape_ok_at shape C` by fs[inliner_scoped_site_inv_at_def] >>
  drule inliner_result_transport_laws_at >>
  disch_then (mp_tac o Q.SPEC `C` o CONJUNCT1 o BETA_RULE o Q.SPECL [`shape`,`vs`]) >>
  asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]
QED

Theorem function_inliner_loop_scoped_transport_at:
  !n C walk ist F.
    function_inliner_loop n C walk threshold ist = F /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist ==>
    (?k. inliner_scoped_site_inv_at shape lo D F vs k) /\
    (scoped_fits vs F ==> scoped_fits vs C /\ inliner_sim D vs C F)
Proof
  BETA_TAC >> Induct
  >- (PURE_REWRITE_TAC [CONJUNCT1 function_inliner_loop_def] >>
      rpt gen_tac >> strip_tac >>
      qpat_x_assum `C = (_:venom_context)` (SUBST_ALL_TAC o SYM) >>
      drule_all_then ACCEPT_TAC (BETA_RULE scoped_loop_refl_at)) >>
  rpt gen_tac >>
  Cases_on `function_inliner_round C walk threshold ist`
  >- (`function_inliner_loop (SUC n) C walk threshold ist = C` by
        simp[Once function_inliner_loop_def] >>
      qpat_assum `function_inliner_loop (SUC n) C _ _ _ = C`
        (fn th => PURE_REWRITE_TAC [th]) >>
      strip_tac >> qpat_x_assum `C = (_:venom_context)` (SUBST_ALL_TAC o SYM) >>
      drule_all_then ACCEPT_TAC (BETA_RULE scoped_loop_refl_at)) >>
  PairCases_on `x` >>
  rename1 `function_inliner_round C walk threshold ist = SOME (A,next,j)` >>
  `function_inliner_loop (SUC n) C walk threshold ist =
    function_inliner_loop n A next threshold j` by simp[Once function_inliner_loop_def] >>
  qpat_assum `function_inliner_loop (SUC n) C _ _ _ = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `function_inliner_loop n A next threshold j = target` >>
  drule_all_then (MAP_EVERY assume_tac o CONJUNCTS) (BETA_RULE inliner_scoped_round_at) >>
  qpat_assum `!A w j F. function_inliner_loop n A w threshold j = F /\ _ ==> _`
    (drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  qpat_x_assum `scoped_fits vs target ==> _`
    (fn th => qpat_assum `scoped_fits vs target`
      (CONJUNCTS_THEN2 assume_tac assume_tac o MATCH_MP th)) >>
  qpat_x_assum `scoped_fits vs A ==> _`
    (fn th => qpat_assum `scoped_fits vs A` (CONJUNCTS_THEN2 assume_tac assume_tac o MATCH_MP th)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  drule inliner_result_transport_laws >>
  disch_then (mp_tac o Q.SPECL [`C`,`A`,`target`] o CONJUNCT2 o
    BETA_RULE o Q.SPEC `vs`) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem function_inliner_loop_scoped_transport:
  !n C walk ist F.
    function_inliner_loop n C walk threshold ist = F /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv lo D C vs ist ==>
    (?k. inliner_scoped_site_inv lo D F vs k) /\
    (scoped_fits vs F ==> scoped_fits vs C /\ inliner_sim D vs C F)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] function_inliner_loop_scoped_transport_at))
QED
