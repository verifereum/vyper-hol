Theory functionInlinerRoundReach
Ancestors
  functionInlinerDefs fcgCorrectnessProof fcgDefs ctxLookupAgree
  venomWf venomInst list rich_list relation

Theorem select_inline_candidate_mem_walk:
  !walk C g threshold name.
    select_inline_candidate C g threshold walk = SOME name ==> MEM name walk
Proof
  Induct >> simp[select_inline_candidate_def] >> rpt gen_tac >>
  Cases_on `lookup_function h C.ctx_functions` >> simp[]
  >- metis_tac[] >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem lookup_function_remove_function:
  lookup_function nm (remove_function name C).ctx_functions =
  if nm = name then NONE else lookup_function nm C.ctx_functions
Proof
  simp[remove_function_def, lookup_function_def] >>
  qspec_tac (`C.ctx_functions`, `fs`) >> Induct >> simp[FIND_thm] >>
  gen_tac >> Cases_on `h.fn_name = name` >> Cases_on `h.fn_name = nm` >>
  gvs[FIND_thm]
QED

Theorem mem_remove_function_names:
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

(* Each source of an edge on an entry path has a successful lookup.
   Completeness then rules out deleting that source, even if some
   terminal paths have dangling target names. *)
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

Theorem remove_function_preserves_reachable:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name /\
  fcg_is_reachable (fcg_analyze C) nm ==>
  fcg_is_reachable (fcg_analyze (remove_function name C)) nm
Proof
  strip_tac >>
  `ctx_wf (remove_function name C)` by metis_tac[remove_function_ctx_wf] >>
  `MEM nm (ctx_fn_names (remove_function name C))` by
    (simp[mem_remove_function_names] >> metis_tac[fcg_analyze_reachable_in_context_proof]) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  drule_all fcg_analyze_reachable_sound_proof >> strip_tac >>
  irule fcg_analyze_reachable_complete_proof >> simp[] >>
  metis_tac[entry_path_remove_function]
QED
