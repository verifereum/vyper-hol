Theory forInitialGuard
Ancestors vyperInterpreter vyperStatePreservation vyperState vyperAST list

Triviality storage_dynarray_source_some:
  storage_dynarray_source rv = SOME src ==>
  ?tr slot tyv n. src = rv /\ rv = PlaceR (StoragePlace tr slot (ArrayTV tyv (Dynamic n)))
Proof
  simp[storage_dynarray_source_def,AllCaseEqs()] >> metis_tac[]
QED

Triviality initial_array_guard:
  array_iterator_results cx ty rv st = (INL vs,t) ==>
  vs = [] \/ FST (for_index_in_bounds cx
    (if reread then OPTION_MAP (λa. (a,LENGTH vs)) (storage_dynarray_source rv) else NONE)
    (PRE (LENGTH vs)) t) = INL T
Proof
  Cases_on `reread` >> simp[for_index_in_bounds_def,return_def] >>
  Cases_on `storage_dynarray_source rv` >> simp[for_index_in_bounds_def,return_def] >>
  strip_tac >> drule_then strip_assume_tac storage_dynarray_source_some >> gvs[] >>
  drule_then SUBST_ALL_TAC array_iterator_results_state >>
  qpat_x_assum `array_iterator_results _ _ _ _ = _` mp_tac >>
  rewrite_tac[array_iterator_results_storage, LET_THM, ignore_bind_def, bind_def] >>
  rename1 `result_array_length cx place st` >>
  Cases_on `result_array_length cx place st` >> Cases_on `q` >>
  simp[] >> Cases_on `compatible_bound (Dynamic n) x` >>
  simp[check_def,vyperStateTheory.assert_def,bind_def,return_def,raise_def] >>
  strip_tac >> gvs[return_def,LENGTH_GENLIST] >> Cases_on `x` >> simp[]
QED

Theorem eval_iterator_initial_guard:
  eval_iterator cx it s = (INL (src,vs),t) ==>
  vs = [] \/ ?st. FST (for_index_in_bounds cx
    (if reread then OPTION_MAP (λa. (a,LENGTH vs)) src else NONE)
    (PRE (LENGTH vs)) st) = INL T
Proof
  Cases_on `it` >> simp[Once evaluate_def,bind_def,return_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[for_index_in_bounds_def,return_def] >>
  drule_then (qspec_then `reread` mp_tac) initial_array_guard >>
  strip_tac >> simp[] >> disj2_tac >> qexists_tac `t` >> first_assum ACCEPT_TAC
QED

Theorem forall_initial_guard:
  (!cur vs. (vs = [] \/ ?st. FST (for_index_in_bounds cx cur (PRE (LENGTH vs)) st) = INL T)
            ==> P vs) <=> !vs. P vs
Proof
  EQ_TAC >> rpt strip_tac >> simp[] >>
  first_x_assum (qspecl_then [`NONE`,`vs`] mp_tac) >>
  simp[for_index_in_bounds_def,return_def]
QED
