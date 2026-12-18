Theory functionInlinerRemovalShape
Ancestors
  o2FunctionInlinerContract functionInlinerSiteShape functionInlinerOrigin
  fcgReachableContext
  functionInlinerRemovalAgree functionInlinerSiteInv functionInlinerContract
  functionInlinerDefs fcgCorrectnessProof fcgDefs ctxLookupAgree
  venomWf venomInst o1PassContract o1FnScheduleDecompHelpers o1ComposeSupport
  ptrDiscipline list rich_list relation

Theorem mem_remove_function_names[local]:
  MEM nm (ctx_fn_names (remove_function name C)) <=>
  MEM nm (ctx_fn_names C) /\ nm <> name
Proof
  simp[ctx_fn_names_def, remove_function_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Theorem remove_function_names_distinct[local]:
  ctx_distinct_fn_names C ==> ctx_distinct_fn_names (remove_function name C)
Proof
  simp[ctx_distinct_fn_names_def, ctx_fn_names_def, remove_function_def] >>
  metis_tac[sublist_ALL_DISTINCT, MAP_SUBLIST, FILTER_sublist]
QED

Theorem remove_function_ctx_wf:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  ctx_wf (remove_function name C)
Proof
  strip_tac >>
  `ctx_has_entry C` by fs[ctx_wf_def] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [ctx_has_entry_def]) >>
  `fcg_is_reachable (fcg_analyze C) entry_name` by
    metis_tac[fcg_analyze_entry_reachable] >>
  simp[ctx_wf_def, ctx_has_entry_def, mem_remove_function_names] >>
  conj_tac >- metis_tac[ctx_wf_def, remove_function_names_distinct] >>
  qexists_tac `entry_name` >> simp[remove_function_def] >> metis_tac[]
QED

Theorem entry_path_remove_function[local]:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  !entry nm. fcg_path C entry nm ==> C.ctx_entry = SOME entry ==>
    fcg_path C entry nm /\ fcg_path (remove_function name C) entry nm
Proof
  strip_tac >> pure_rewrite_tac[fcg_path_def] >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >>
  simp[] >> rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `fn_directly_calls C src dst` >>
  `MEM src (ctx_fn_names C)` by
    (fs[fn_directly_calls_def, ctx_fn_names_def] >> metis_tac[lookup_function_mem]) >>
  `fcg_is_reachable (fcg_analyze C) src` by
    (irule fcg_analyze_reachable_complete_proof >> simp[fcg_path_def] >>
     metis_tac[]) >>
  `fn_directly_calls (remove_function name C) src dst` by
    (simp[fn_directly_calls_def, lookup_function_remove_function] >>
     fs[fn_directly_calls_def] >> metis_tac[]) >>
  metis_tac[RTC_RULES_RIGHT1]
QED

Theorem remove_function_path_reverse[local]:
  fcg_path (remove_function name C) src dst ==> fcg_path C src dst
Proof
  simp[fcg_path_def] >> strip_tac >>
  `!a b. fn_directly_calls (remove_function name C) a b ==>
         fn_directly_calls C a b` by
    (rpt gen_tac >> Cases_on `a = name` >>
     simp[fn_directly_calls_def, lookup_function_remove_function]) >>
  metis_tac[RTC_MONOTONE]
QED

Theorem remove_function_reachable_names:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  (fcg_is_reachable (fcg_analyze (remove_function name C)) nm <=>
   fcg_is_reachable (fcg_analyze C) nm)
Proof
  strip_tac >> `ctx_wf (remove_function name C)` by metis_tac[remove_function_ctx_wf] >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  eq_tac >> strip_tac
  >- (`MEM nm (ctx_fn_names C)` by
        metis_tac[fcg_analyze_reachable_in_context_proof, mem_remove_function_names] >>
      drule_all fcg_analyze_reachable_sound_proof >> strip_tac >>
      irule fcg_analyze_reachable_complete_proof >>
      metis_tac[remove_function_path_reverse]) >>
  `MEM nm (ctx_fn_names (remove_function name C))` by
    (simp[mem_remove_function_names] >> metis_tac[fcg_analyze_reachable_in_context_proof]) >>
  drule_all fcg_analyze_reachable_sound_proof >> strip_tac >>
  irule fcg_analyze_reachable_complete_proof >>
  metis_tac[entry_path_remove_function]
QED

Theorem reachable_ctx_remove_function:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  reachable_ctx (remove_function name C) = reachable_ctx C
Proof
  strip_tac >>
  `!nm. fcg_is_reachable (fcg_analyze (remove_function name C)) nm <=>
        fcg_is_reachable (fcg_analyze C) nm` by
    metis_tac[remove_function_reachable_names] >>
  simp[reachable_ctx_def] >> ONCE_REWRITE_TAC [remove_function_def] >>
  simp[venom_context_component_equality, FILTER_FILTER, FILTER_EQ] >>
  metis_tac[]
QED

Theorem remove_function_shape_transport_at:
  inliner_shape_ok_at shape C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  ctx_wf C /\ inliner_shape_ok_at shape (remove_function name C) /\
  reachable_ctx (remove_function name C) = reachable_ctx C /\
  (!ist. inliner_site_fresh C ist ==>
         inliner_site_fresh (remove_function name C) ist)
Proof
  strip_tac >>
  `ctx_wf C` by
    metis_tac[inliner_shape_ctx_wf_at] >>
  `reachable_ctx (remove_function name C) = reachable_ctx C` by
    metis_tac[reachable_ctx_remove_function] >>
  `ALL_DISTINCT (MAP (\fn. fn.fn_name) (remove_function name C).ctx_functions)` by
    (drule_all remove_function_ctx_wf >>
     simp[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  simp[] >> conj_tac
  >- (`ctx_inst_ids_distinct (remove_function name C)` by
        (simp[ctx_inst_ids_distinct_ir_ids, remove_function_def] >>
         irule namespace_filter_distinct >>
         Cases_on `shape` >> fs[inliner_shape_ok_at_def, inliner_shape_ok_def, ctx_inst_ids_distinct_ir_ids]) >>
      `EVERY wf_function (remove_function name C).ctx_functions` by
        (simp[remove_function_def] >> irule EVERY_FILTER_IMP >>
         metis_tac[inliner_shape_context_functions_at]) >>
      qpat_x_assum `inliner_shape_ok_at shape C` mp_tac >>
      Cases_on `shape` >> simp[inliner_shape_ok_at_def, inliner_shape_ok_def] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[inliner_site_fresh_def] >>
  simp[remove_function_def, EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
       EVERY_FILTER_IMP]
QED

Theorem remove_function_shape_transport:
  inliner_shape_ok C /\ ~fcg_is_reachable (fcg_analyze C) name ==>
  ctx_wf C /\ inliner_shape_ok (remove_function name C) /\
  reachable_ctx (remove_function name C) = reachable_ctx C /\
  (!ist. inliner_site_fresh C ist ==>
         inliner_site_fresh (remove_function name C) ist)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] remove_function_shape_transport_at))
QED

Theorem remove_function_has_dalloca_source:
  ctx_has_dalloca (remove_function name C) ==> ctx_has_dalloca C
Proof
  simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
  metis_tac[]
QED
