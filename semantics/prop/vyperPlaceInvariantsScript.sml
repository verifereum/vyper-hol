Theory vyperPlaceInvariants
Ancestors
  vyperArray vyperState vyperValueOperation pred_set rich_list list sum

Triviality evaluate_subscripts_append_dyn_index:
  !path tv a vs i.
    evaluate_subscripts tv a path = INL (ArrayV (DynArrayV vs)) ==>
    evaluate_subscripts tv a (path ++ [ValueSubscript (IntV i)]) =
    evaluate_subscripts tv (ArrayV (DynArrayV vs)) [ValueSubscript (IntV i)]
Proof
  Induct >- simp[evaluate_subscripts_def, array_index_def] >>
  qx_gen_tac `sb` >> Cases_on `sb` >>
  TRY (rename1 `ValueSubscript ix` >> Cases_on `ix`) >>
  rpt gen_tac >> Cases_on `a` >>
  simp[Once evaluate_subscripts_def, Once (GSYM listTheory.APPEND)] >>
  strip_tac >> gvs[AllCaseEqs()] >>
  rename1 `evaluate_subscripts _ (ArrayV (DynArrayV vs)) [ValueSubscript (IntV query)]` >>
  first_x_assum drule >> disch_then (qspec_then `query` assume_tac) >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [evaluate_subscripts_def])) >>
  simp[] >> Cases_on `0 <= query` >> Cases_on `oEL (Num query) vs` >>
  gvs[evaluate_subscripts_def, array_index_def]
QED

Theorem pop_readable_paths_proper_subset:
  evaluate_subscripts tv old_val path = INL (ArrayV (DynArrayV vs)) /\
  vs <> [] /\
  assign_subscripts tv old_val path (Replace (ArrayV (DynArrayV (FRONT vs)))) =
    INL updated ==>
  {k | ISL (evaluate_subscripts tv updated k)} PSUBSET
  {k | ISL (evaluate_subscripts tv old_val k)}
Proof
  strip_tac >>
  simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >> conj_tac
  >- (gen_tac >> Cases_on `evaluate_subscripts tv old_val x` >> simp[] >>
      `?err. evaluate_subscripts tv updated x = INR err`
        suffices_by (strip_tac >> simp[]) >>
      irule assign_subscripts_replace_dead >>
      metis_tac[evaluate_subscripts_front_dead]) >>
  qexists_tac `path ++ [ValueSubscript (IntV &(LENGTH vs - 1))]` >>
  drule assign_subscripts_replace_read >> strip_tac >>
  imp_res_tac evaluate_subscripts_append_dyn_index >>
  simp[evaluate_subscripts_def, array_index_def, oEL_THM, LENGTH_FRONT] >>
  Cases_on `vs` >> gvs[]
QED
