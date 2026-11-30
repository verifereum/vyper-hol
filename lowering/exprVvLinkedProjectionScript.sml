(* Forget the extra immutable-frame obligations of linked value simulations. *)
Theory exprVvLinkedProjection
Ancestors
  bodySimFullMainWidenedScratch gasOutcomeFullBindMods
  bodyFullPostsMods bodySimFull bodyPtrDefs bodyFullShadowBodyInv loweringPosts
  compileEnv vyperState option

Theorem immutable_holds_mods_imp[local]:
  immutable_holds_mods cenv cx t tv w es s ==>
  immutable_holds cenv cx t tv w es s
Proof
  simp[immutable_holds_mods_def, immutable_holds_def,
       optionTheory.IS_SOME_EXISTS] >> metis_tac[]
QED

Theorem vv_holds_mods_imp[local]:
  vv_holds_mods cenv cx t tv vv es s ==> vv_holds cenv cx t tv vv es s
Proof
  Cases_on `vv` >> simp[vv_holds_mods_def] >>
  IF_CASES_TAC >> simp[vv_holds_def] >> metis_tac[immutable_holds_mods_imp]
QED

Theorem vv_place_ptr_mods_imp[local]:
  vv_place_ptr_mods cenv cx es s tv vv ==> vv_place_ptr cenv cx es s tv vv
Proof
  Cases_on `vv` >> Cases_on `tv` >> simp[vv_place_ptr_mods_def] >>
  rename1 `vv_place_ptr cenv cx es s (PlaceR place) (LocatedValue _ _)` >>
  Cases_on `place` >>
  simp[vv_place_ptr_mods_def, vv_place_ptr_def]
QED

Theorem vv_post_mods_imp:
  vv_post_mods H ctx func cenv cx e es sa sb s0 ee tv vv s ==>
  vv_post H ctx func cenv cx e es sa sb s0 ee tv vv s
Proof
  simp[vv_post_mods_def, vv_post_def] >> strip_tac >>
  simp[vv_holds_mods_imp, vv_place_ptr_mods_imp] >> first_assum ACCEPT_TAC
QED

Theorem expr_vv_sim_full_mods_imp:
  expr_vv_sim_full_mods cfg cenv cx ty e es ==> expr_vv_sim_full cfg cenv cx ty e es
Proof
  PairCases_on `cfg` >>
  simp[expr_vv_sim_full_mods_def, expr_vv_sim_full_def,
       dead_lo_ok_mods_def, dead_lo_ok_def, ghost_inv_at_mods_def,
       ghost_inv_at_def, stmt_state_rel_frame_conj_wide, SF CONJ_ss] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
  simp[] >> rpt gen_tac >>
  disch_then (qx_choose_then `tv` strip_assume_tac) >>
  qexists_tac `tv` >> simp[vv_post_mods_imp] >> rpt strip_tac >>
  first_assum (drule_all_then strip_assume_tac) >> simp[]
QED
