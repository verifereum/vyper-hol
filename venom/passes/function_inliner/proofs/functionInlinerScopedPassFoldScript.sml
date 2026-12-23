Theory functionInlinerScopedPassFold
Ancestors
  functionInlinerScopedBoundary functionInlinerScopedTerminal
  functionInlinerScopedRoom functionInlinerScopedCountDefs
  functionInlinerScopedDecoderTransport functionInlinerPassEntry
  functionInlinerSiteRun functionInlinerSiteInv o2FunctionInlinerContract
  o2PtrRow o1PassContract o1PipelineCompose o1DretDesugarContract unitMemInv
  functionInlinerDefs functionInlinerRestoreDiscipline functionInlinerContract
  functionInlinerFirstSplice functionInlinerRemovalShape functionInlinerOrigin
  functionInlinerRemovalAgree
  fcgDefs fcgPostorder fcgCorrectnessProof cfgHelpers ctxLookupAgree
  venomInst relation list pair
  ptrDiscipline unitTransformDefs passSimulationDefs stateEquivProps ctxLookupAgreeHelpers
Overload scoped_room[local] =
  “\vs C. mem_inv
    (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    C vs”

Theorem inliner_o2_stage_inv_from_site:
  inliner_site_inv_at ShapeO2 D C vs ist /\
  inlined_allocas_fit vs C /\
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254) C vs ==>
  inliner_stage_inv_at ShapeO2 D C vs
Proof
  strip_tac >>
  `inliner_shape_ok_at ShapeO2 C` by fs[inliner_site_inv_at_def] >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inlined_allocas_fit_dload_headroom >>
  fs[inliner_site_inv_at_def, inliner_stage_inv_at_def, src_inv_of_def,
     inliner_ptr_row_at_def, inliner_code_pred_def] >>
  conj_tac >- (qexists_tac `lo` >> simp[]) >>
  fs[EVERY_MEM, inliner_fn_row_def] >> metis_tac[]
QED

Overload scoped_windows[local] =
  “\C. !f b a m k r.
    MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok f b a m k r”

Overload scoped_context_result[local] =
  “\C. !D vs threshold C'.
      C' = function_inliner_ctx threshold C /\
      o1_run_state_ok vs /\ dead_wf D /\
      inliner_stage_inv_at ShapeO2 D C vs /\ inliner_scoped_input_guard C /\
      inliner_o2_input_memory_ok_at F C vs /\ scoped_windows C /\
      inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\ scoped_room vs C' ==>
      ctx_sim D C C' vs vs /\ ?k. inliner_site_inv_at ShapeO2 D C' vs k”

Overload scoped_pass_result[local] =
  “\C. !D vs threshold C'.
    C' = function_inliner_ctx threshold C /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_stage_inv_at ShapeO2 D C vs /\
    (inliner_scoped_input_guard C /\ scoped_windows C) /\
    inliner_o2_input_memory_ok_at F C vs /\
    inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C' vs ==>
    ctx_sim D C C' vs vs /\ inliner_stage_inv_at ShapeO2 D C' vs”

Theorem inliner_o2_pass_from_scoped_context:
  scoped_windows C /\ scoped_context_result C ==> scoped_pass_result C
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `C' = function_inliner_ctx threshold C` SUBST_ALL_TAC >>
  `scoped_room vs (function_inliner_ctx threshold C)` by
    (fs[mem_inv_raw_reachable] >>
     simp[inl_scoped_headroom_at_def] >>
     rpt gen_tac >> strip_tac >>
     first_x_assum (drule_then strip_assume_tac) >>
     conj_tac >- decide_tac >> metis_tac[]) >>
  `mem_inv (\ctx fn i s. s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254)
     (function_inliner_ctx threshold C) vs` by
    (fs[mem_inv_raw_reachable] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`D`, `vs`, `threshold`,
    `function_inliner_ctx threshold C`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  drule_all_then ACCEPT_TAC inliner_o2_stage_inv_from_site
QED

Overload scoped_fits[local] =
  “\vs C. inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ scoped_room vs C”

Overload scoped_entry[local] =
  “!D C vs threshold.
    inliner_stage_inv_at ShapeO2 D C vs /\ inliner_scoped_input_guard C /\
    inliner_o2_input_memory_ok_at F C vs ==>
    ?walk ist lo.
      function_inliner_ctx threshold C =
        function_inliner_loop (LENGTH C.ctx_functions) C walk threshold ist /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
      inliner_scoped_site_inv_at ShapeO2 lo D C vs ist”

Overload scoped_output_site_inv[local] =
  “!lo D C vs ist. inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    o1_run_state_ok vs /\ scoped_fits vs C ==>
    inliner_site_inv_at ShapeO2 D C vs ist”

Overload scoped_loop[local] =
  “!n C walk threshold ist C' lo D vs.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\ scoped_windows C ==>
    (?k. inliner_scoped_site_inv_at ShapeO2 lo D C' vs k) /\
    (scoped_fits vs C' ==> scoped_fits vs C /\ ctx_sim D C C' vs vs)”

Theorem inliner_o2_context_from_scoped_loop:
  scoped_entry /\ scoped_windows C /\ scoped_loop /\ scoped_output_site_inv ==>
  scoped_context_result C
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `!D C vs threshold. _ ==> ?walk ist lo. _`
    (qspecl_then [`D`,`C`,`vs`,`threshold`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qx_choosel_then [`walk`,`ist`,`lo`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!n C walk threshold ist C' lo D vs. _ ==> _`
    (qspecl_then [`LENGTH C.ctx_functions`,`C`,`walk`,`threshold`,`ist`,
                  `C'`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `k` assume_tac) assume_tac) >>
  `inliner_shape_ok_at ShapeO2 C'` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inlined_allocas_fit_frames_fit >>
  `scoped_fits vs C'` by (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- metis_tac[] >>
  qexists_tac `k` >>
  qpat_x_assum `!lo D C vs ist. _ ==> inliner_site_inv_at _ _ _ _ _`
    (qspecl_then [`lo`,`D`,`C'`,`vs`,`k`] mp_tac) >>
  asm_rewrite_tac[]
QED

Overload scoped_round[local] =
  “!C walk threshold ist C' walk' ist' lo D vs.
    function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\ scoped_windows C ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    inliner_scoped_site_inv_at ShapeO2 lo D C' vs ist' /\
    (scoped_fits vs C' ==> scoped_fits vs C /\ ctx_sim D C C' vs vs)”

Triviality scoped_loop_refl:
  inliner_scoped_site_inv_at ShapeO2 lo D C vs ist ==>
  (?k. inliner_scoped_site_inv_at ShapeO2 lo D C vs k) /\
  ctx_sim D C C vs vs
Proof
  strip_tac >> conj_tac >- metis_tac[] >>
  simp[ctx_sim_def] >> rpt strip_tac >>
  qexists_tac `fuel` >>
  irule unit_result_rel_dead_result_rel >>
  `inliner_shape_ok_at ShapeO2 C` by fs[inliner_scoped_site_inv_at_def] >>
  `(?post. run_context fuel C vs = Halt post) \/
   (?tag post. run_context fuel C vs = Abort tag post)` by
    metis_tac[inl_context_result_cases_at] >>
  gvs[unit_result_rel_def, observable_equiv_refl]
QED

Theorem inliner_o2_loop_from_scoped_round:
  scoped_round ==> scoped_loop
Proof
  disch_tac >> Induct
  >- (simp_tac bool_ss [CONJUNCT1 function_inliner_loop_def] >>
      rpt gen_tac >> strip_tac >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) scoped_loop_refl >> asm_rewrite_tac[]) >>
  rpt gen_tac >>
  Cases_on `function_inliner_round C walk threshold ist`
  >- (qpat_assum `function_inliner_round _ _ _ _ = NONE`
        (fn th => simp_tac bool_ss [Once function_inliner_loop_def, th,
                                   optionTheory.option_case_def]) >>
      strip_tac >> qpat_x_assum `C = C'` (SUBST_ALL_TAC o SYM) >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) scoped_loop_refl >>
      asm_rewrite_tac[]) >>
  PairCases_on `x` >>
  rename1 `function_inliner_round C walk threshold ist = SOME (A,next,j)` >>
  qpat_assum `function_inliner_round _ _ _ _ = SOME _`
    (fn th => simp_tac bool_ss [Once function_inliner_loop_def, th,
             optionTheory.option_case_def, pairTheory.pair_case_thm]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!C walk threshold ist C' walk' ist' lo D vs. _ ==> _`
    (qspecl_then [`C`,`walk`,`threshold`,`ist`,`A`,`next`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `scoped_windows A` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`,`C'` |-> `A`,`walk'` |-> `next`,
                     `ist'` |-> `j`] (SPEC_ALL inl_scoped_round_decode_windows_at)) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `!C walk threshold ist C' lo D vs. _ ==> _`
    (qspecl_then [`A`,`next`,`threshold`,`j`,`C'`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  `scoped_fits vs A /\ ctx_sim D A C' vs vs` by metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C A vs vs` by metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED

Overload scoped_candidate[local] =
  “!C callee ist A j lo D vs.
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\ scoped_windows C /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    inline_candidate C (fcg_analyze C) callee ist = (A,j) ==>
    inliner_scoped_site_inv_at ShapeO2 lo D A vs j /\
    ~fcg_is_reachable (fcg_analyze A) callee.fn_name /\
    (ctx_has_dalloca A ==> ctx_has_dalloca (remove_function callee.fn_name A)) /\
    (!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze A) nm)) /\
    (scoped_fits vs A ==> scoped_fits vs C /\ ctx_sim D C A vs vs)”

Overload scoped_removal[local] =
  “!A name lo D vs j.
    inliner_scoped_site_inv_at ShapeO2 lo D A vs j /\
    ~fcg_is_reachable (fcg_analyze A) name /\
    (ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A)) ==>
    inliner_scoped_site_inv_at ShapeO2 lo D (remove_function name A) vs j /\
    (!fuel. run_context fuel (remove_function name A) vs = run_context fuel A vs) /\
    (scoped_fits vs (remove_function name A) ==> scoped_fits vs A)”

Theorem inliner_o2_round_from_candidate_removal:
  scoped_candidate /\ scoped_removal ==> scoped_round
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `function_inliner_round _ _ _ _ = SOME _` mp_tac >>
  simp_tac bool_ss [function_inliner_round_def, LET_THM] >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  simp_tac (srw_ss()) [] >>
  rename1 `select_inline_candidate C _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> simp_tac (srw_ss()) [] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >>
  rename1 `inline_candidate C _ _ _ = (A,j)` >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  `callee.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (simp[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER] >>
     drule select_inline_candidate_snapshot >>
     fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  qpat_x_assum `scoped_candidate`
    (qspecl_then [`C`,`callee`,`ist`,`A`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_removal` (qspecl_then [`A`,`name`,`lo`,`D`,`vs`,`j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok_at ShapeO2 A` by
    (qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D A vs j`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [inliner_scoped_site_inv_at_def])) >>
  `ctx_wf A` by drule_then ACCEPT_TAC inliner_shape_ctx_wf_at >>
  qpat_x_assum `remove_function name A = C'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `FILTER _ walk = walk'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `j = ist'` (SUBST_ALL_TAC o SYM) >>
  rpt conj_tac
  >- (simp[EVERY_MEM, MEM_FILTER] >>
      rpt strip_tac >>
      `fcg_is_reachable (fcg_analyze A) nm` by
        (qpat_assum `EVERY _ walk` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         metis_tac[]) >>
      metis_tac[remove_function_reachable_names])
  >- first_assum ACCEPT_TAC >>
  disch_tac >>
  `scoped_fits vs A` by metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C A vs vs` by metis_tac[] >>
  conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `ctx_sim D C A vs vs` mp_tac >>
  rewrite_tac[ctx_sim_def] >>
  asm_rewrite_tac[]
QED

Theorem inliner_o2_splice_ctx_sim:
  scoped_windows C /\ inl_site_layout C C' id ist ist' site /\
  inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ dead_wf D /\ o1_run_state_ok vs /\
  scoped_fits vs C' ==>
  ctx_sim D C C' vs vs
Proof
  strip_tac >> rewrite_tac[ctx_sim_def] >> rpt strip_tac >>
  `inl_target_result D C' vs (run_context fuel C vs)` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`, `r` |-> `run_context fuel C vs`]
       (SPEC_ALL inl_scoped_splice_result_at)) >> fs[]) >>
  fs[inl_target_result_def] >> metis_tac[]
QED

Triviality inliner_o2_reachable_edge:
  ctx_wf C /\ inliner_shape_ok_at ShapeO2 C /\
  fcg_is_reachable (fcg_analyze C) caller /\
  fcg_callee_edge (fcg_analyze C) caller callee ==>
  fcg_is_reachable (fcg_analyze C) callee
Proof
  strip_tac >>
  `fn_directly_calls C caller callee` by
    (irule fcg_analyze_callees_sound_proof >>
     fs[fcg_callee_edge_def, fmap_lookup_list_fcg_callees] >> metis_tac[]) >>
  fs[fn_directly_calls_def] >>
  `MEM func (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  drule_all_then strip_assume_tac inliner_root_invoke_at >>
  gvs[reachable_ctx_def, MEM_FILTER]
QED

Triviality inliner_o2_entry_walk_reachable:
  inliner_shape_ok_at ShapeO2 C /\ C.ctx_entry = SOME entry ==>
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm)
    (build_call_walk (fcg_analyze C) entry)
Proof
  strip_tac >> drule_then assume_tac inliner_shape_ctx_wf_at >>
  simp[EVERY_MEM, build_call_walk_eq_fcg_postorder, fcg_postorder_def] >>
  `!nm. RTC (fcg_callee_edge (fcg_analyze C)) entry nm ==>
        fcg_is_reachable (fcg_analyze C) nm` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac
     >- simp[fcg_analyze_entry_reachable] >>
     metis_tac[inliner_o2_reachable_edge]) >>
  rpt strip_tac >> drule dfs_post_walk_sound_thm >>
  rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> simp[]
QED

Overload initial_inline_state[local] =
  “\C. <| is_inline_count := 0; is_label_counter := 0;
    is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
      (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |>”

Overload scoped_entry_seed[local] =
  “!D C vs.
      inliner_stage_inv_at ShapeO2 D C vs /\ inliner_scoped_input_guard C /\
      inliner_o2_input_memory_ok_at F C vs ==>
      inliner_site_inv_at ShapeO2 D C vs (initial_inline_state C)”

Theorem inliner_o2_entry_from_seed:
  scoped_entry_seed ==> scoped_entry
Proof
  disch_tac >> rpt gen_tac >> strip_tac >>
  `inliner_site_inv_at ShapeO2 D C vs (initial_inline_state C)` by
    (first_x_assum (qspecl_then [`D`,`C`,`vs`] mp_tac) >> asm_rewrite_tac[]) >>
  drule_then (qx_choose_then `lo` assume_tac) inliner_site_inv_scoped_at >>
  qexistsl_tac [
    `case C.ctx_entry of NONE => [] | SOME entry => build_call_walk (fcg_analyze C) entry`,
    `initial_inline_state C`, `lo`] >>
  simp_tac bool_ss [function_inliner_ctx_def, LET_THM] >>
  conj_tac >- (Cases_on `C.ctx_entry` >> simp[] >>
    `inliner_shape_ok_at ShapeO2 C` by fs[inliner_stage_inv_at_def] >>
    drule_all_then ACCEPT_TAC inliner_o2_entry_walk_reachable) >>
  first_assum ACCEPT_TAC
QED

Overload scoped_layout[local] =
  “!C reach callee id ist fns j.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
    (fns = C.ctx_functions /\ j = ist) \/
    ?site. site.site_callee = callee /\
      inl_site_layout C (C with ctx_functions := fns) id ist j site”

Overload scoped_site_invariant[local] =
  “!C reach callee id ist fns j lo D vs.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at ShapeO2 lo D C vs ist ==>
    inliner_scoped_site_inv_at ShapeO2 lo D (C with ctx_functions := fns) vs j”

Overload scoped_site_fit_back[local] =
  “!C reach callee id ist fns j lo D vs.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    scoped_fits vs (C with ctx_functions := fns) ==>
    scoped_fits vs C”

Overload scoped_site[local] =
  “!C reach callee id ist fns j lo D vs.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    scoped_windows C ==>
    inliner_scoped_site_inv_at ShapeO2 lo D (C with ctx_functions := fns) vs j /\
    scoped_windows (C with ctx_functions := fns) /\
    (scoped_fits vs (C with ctx_functions := fns) ==>
      scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fns) vs vs)”

Theorem inliner_o2_site_from_layout_fit:
  scoped_layout /\ scoped_site_invariant /\ scoped_site_fit_back ==> scoped_site
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_site_invariant`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (mp_tac (Q.INST [`shape` |-> `ShapeO2`, `ist'` |-> `j`]
       (SPEC_ALL inl_scoped_site_decode_windows_at)) >> asm_rewrite_tac[]) >>
  disch_tac >>
  qpat_x_assum `scoped_site_fit_back`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  qpat_x_assum `scoped_layout`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 assume_tac assume_tac)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- (qpat_x_assum `fns = C.ctx_functions` SUBST_ALL_TAC >>
      simp_tac (srw_ss()) [] >> drule_then (ACCEPT_TAC o CONJUNCT2) scoped_loop_refl) >>
  qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D (C with ctx_functions := fns) vs j`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `ctx_wf (C with ctx_functions := fns)` by
    qpat_assum `inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns)`
      (ACCEPT_TAC o MATCH_MP inliner_shape_ctx_wf_at) >>
  mp_tac (Q.INST [`C'` |-> `C with ctx_functions := fns`, `ist'` |-> `j`]
    (SPEC_ALL inliner_o2_splice_ctx_sim)) >> asm_rewrite_tac[]
QED

Overload scoped_snapshot[local] =
  “!C callee ist fns j lo D vs.
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\ scoped_windows C /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    FOLDL (\(fs,k) site.
      inline_at_site (fcg_analyze C).fcg_reachable callee site.inst_id fs k)
      (C.ctx_functions,ist)
      (fcg_get_call_sites (fcg_analyze C) callee.fn_name) = (fns,j) ==>
    inliner_scoped_site_inv_at ShapeO2 lo D (C with ctx_functions := fns) vs j /\
    ~fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) callee.fn_name /\
    (ctx_has_dalloca (C with ctx_functions := fns) ==>
     ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns))) /\
    (!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze C) nm <=>
        fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
    (scoped_fits vs (C with ctx_functions := fns) ==>
     scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fns) vs vs)”

Theorem inliner_o2_candidate_from_snapshot:
  scoped_snapshot ==> scoped_candidate
Proof
  disch_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [inline_candidate_def, LET_THM] >> pairarg_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `FOLDL _ _ _ = _` (fn eq =>
    qpat_x_assum `(\(a,b). _) _ = _` (strip_assume_tac o
      SIMP_RULE bool_ss [eq, UNCURRY, PAIR_EQ])) >>
  qpat_x_assum `_ = A` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = j` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `scoped_snapshot`
    (qspecl_then [`C`,`callee`,`ist`,`fns'`,`ist'`,`lo`,`D`,`vs`] mp_tac) >>
  asm_rewrite_tac[]
QED

Overload snapshot_step[local] =
  “\reach callee (fs,k) site. inline_at_site reach callee site.inst_id fs k”

Overload snapshot_ready[local] =
  “\C reach callee ist sites.
    !pre site rest fs k.
      sites = pre ++ site::rest /\
      FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) pre = (fs,k) ==>
      MEM callee (functionInlinerContract$reachable_ctx
        (C with ctx_functions := fs)).ctx_functions /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze (C with ctx_functions := fs)) nm) reach”

Triviality inliner_o2_scoped_fold_sites:
  scoped_site ==>
  !sites C reach callee ist fns j lo D vs.
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\ scoped_windows C /\
    snapshot_ready C reach callee ist sites /\
    FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) sites = (fns,j) ==>
    inliner_scoped_site_inv_at ShapeO2 lo D (C with ctx_functions := fns) vs j /\
    scoped_windows (C with ctx_functions := fns) /\
    (scoped_fits vs (C with ctx_functions := fns) ==>
     scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fns) vs vs)
Proof
  disch_tac >> ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- (simp_tac (srw_ss()) [] >> rpt gen_tac >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
      disch_tac >> drule_then (ACCEPT_TAC o CONJUNCT2) scoped_loop_refl) >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `FOLDL _ _ (SNOC entry sites) = (fns,j)` >>
  Cases_on `FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) sites` >>
  rename1 `FOLDL _ _ sites = (fs,k)` >>
  `snapshot_ready C reach callee ist sites` by
    (qx_genl_tac [`pre`,`h`,`rest`,`rs`,`m`] >> strip_tac >>
     qpat_assum `snapshot_ready C reach callee ist (SNOC entry sites)`
       (qspecl_then [`pre`,`h`,`SNOC entry rest`,`rs`,`m`] mp_tac) >>
     impl_tac >- (conj_tac
       >- (PURE_REWRITE_TAC [GSYM SNOC_CONS, APPEND_SNOC] >>
           AP_TERM_TAC >> first_assum ACCEPT_TAC) >>
       first_assum ACCEPT_TAC) >>
     DISCH_THEN ACCEPT_TAC) >>
  qpat_x_assum `!C reach callee ist fns j lo D vs. _ ==> _`
    (qspecl_then [`C`,`reach`,`callee`,`ist`,`fs`,`k`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `snapshot_ready C reach callee ist (SNOC _ sites)`
    (qspecl_then [`sites`,`entry`,`[]`,`fs`,`k`] mp_tac) >>
  simp_tac bool_ss [SNOC_APPEND] >> asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qpat_assum `FOLDL _ _ sites = (fs,k)` (fn prefix =>
    qpat_x_assum `FOLDL _ _ (SNOC _ sites) = (fns,j)`
      (assume_tac o SIMP_RULE bool_ss [FOLDL_SNOC, UNCURRY, FST, SND, prefix])) >>
  qpat_x_assum `scoped_site`
    (qspecl_then [`C with ctx_functions := fs`,`reach`,`callee`,`entry.inst_id`,
      `k`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  simp_tac (srw_ss()) [] >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
  disch_tac >>
  `scoped_fits vs (C with ctx_functions := fs) /\
   ctx_sim D (C with ctx_functions := fs) (C with ctx_functions := fns) vs vs` by
    metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fs) vs vs` by
    metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED

Overload scoped_snapshot_calls[local] =
  “!C callee ist lo D vs.
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    snapshot_ready C (fcg_analyze C).fcg_reachable callee ist
      (fcg_get_call_sites (fcg_analyze C) callee.fn_name)”

Overload scoped_snapshot_prune[local] =
  “!C callee ist fns j lo D vs.
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    FOLDL (snapshot_step (fcg_analyze C).fcg_reachable callee)
      (C.ctx_functions,ist) (fcg_get_call_sites (fcg_analyze C) callee.fn_name) = (fns,j) ==>
    ~fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) callee.fn_name /\
    (ctx_has_dalloca (C with ctx_functions := fns) ==>
     ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns))) /\
    (!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze C) nm <=>
        fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm))”

Theorem inliner_o2_snapshot_from_scoped_sites:
  scoped_site /\ scoped_snapshot_calls /\ scoped_snapshot_prune ==> scoped_snapshot
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_snapshot_calls`
    (qspecl_then [`C`,`callee`,`ist`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  drule_then (qspec_then `fcg_get_call_sites (fcg_analyze C) callee.fn_name` mp_tac)
    inliner_o2_scoped_fold_sites >>
  disch_then (qspecl_then [`C`,`(fcg_analyze C).fcg_reachable`,`callee`,
    `ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_snapshot_prune`
    (qspecl_then [`C`,`callee`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[]
QED

Overload scoped_removal_inv_fit[local] =
  “!A name lo D vs j.
    inliner_scoped_site_inv_at ShapeO2 lo D A vs j /\
    ~fcg_is_reachable (fcg_analyze A) name /\
    (ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A)) ==>
    inliner_scoped_site_inv_at ShapeO2 lo D (remove_function name A) vs j /\
    (scoped_fits vs (remove_function name A) ==> scoped_fits vs A)”

Theorem inliner_o2_removal_from_inv_fit:
  scoped_removal_inv_fit ==> scoped_removal
Proof
  disch_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_removal_inv_fit`
    (qspecl_then [`A`,`name`,`lo`,`D`,`vs`,`j`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
  `inliner_shape_ok_at ShapeO2 A` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then assume_tac inliner_shape_ctx_wf_at >>
  drule_all_then strip_assume_tac remove_function_run_agreement >>
  gen_tac >> sym_tac >> irule run_context_ctx_agree >>
  conj_tac >- simp[remove_function_def] >> qexists_tac `R` >> asm_rewrite_tac[]
QED

Theorem inliner_o2_pass_from_scoped_sites:
  scoped_entry_seed /\ scoped_windows C /\ scoped_output_site_inv /\
  scoped_layout /\ scoped_site_invariant /\ scoped_site_fit_back /\
  scoped_snapshot_calls /\ scoped_snapshot_prune /\ scoped_removal_inv_fit ==>
  scoped_pass_result C
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `scoped_entry` by
    (mp_tac inliner_o2_entry_from_seed >> asm_rewrite_tac[]) >>
  `scoped_site` by
    (mp_tac inliner_o2_site_from_layout_fit >> asm_rewrite_tac[]) >>
  `scoped_snapshot` by
    (mp_tac inliner_o2_snapshot_from_scoped_sites >> asm_rewrite_tac[]) >>
  `scoped_candidate` by
    (mp_tac inliner_o2_candidate_from_snapshot >> asm_rewrite_tac[]) >>
  `scoped_removal` by
    (mp_tac inliner_o2_removal_from_inv_fit >> asm_rewrite_tac[]) >>
  `scoped_round` by
    (mp_tac inliner_o2_round_from_candidate_removal >> asm_rewrite_tac[]) >>
  `scoped_loop` by
    (mp_tac inliner_o2_loop_from_scoped_round >> asm_rewrite_tac[]) >>
  `scoped_context_result C` by
    (mp_tac (Q.INST [`C` |-> `C`] (SPEC_ALL inliner_o2_context_from_scoped_loop)) >> asm_rewrite_tac[]) >>
  mp_tac (SPEC_ALL inliner_o2_pass_from_scoped_context) >> asm_rewrite_tac[]
QED
