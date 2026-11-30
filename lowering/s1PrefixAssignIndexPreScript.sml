(* Transport allocation and index entry facts to the singleton prefix judgment. *)
Theory s1PrefixAssignIndexPre
Ancestors
  bodyFullPredsMods bodyInvCodeProps contractInvContextProps bodySim
  targetPlaceSim targetPlaceSimCasesBase allocLimits supportedExprs list

Theorem body_inv_target_indices_pre_from_alloc:
  !bt tops ctx cenv cx env.
    body_inv tops ctx cenv cx /\ alloc_limits_target cenv bt /\
    (!e es. MEM e (target_indices bt) /\ expr_sim_inv_mods [(NONE,tops)] cenv cx env es ==>
      expr_body_pre_mods [(NONE,tops)] cenv cx env e es) ==>
    target_indices_pre cenv cx env bt
Proof
  rpt gen_tac >> strip_tac >>
  `cenv.ce_module = NONE /\ cenv.ce_modules = [(NONE,tops)]` by
    fs[body_inv_split_def,cenv_module_pins_def] >>
  `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` by
    (drule body_inv_contract >> metis_tac[contract_inv_singleton_source_modules]) >>
  `immutable_section_layout_mods [(NONE,tops)] cenv` by
    (drule body_inv_unit_immutable_layout >> simp[]) >>
  `target_indices_pre_mods [(NONE,tops)] cenv cx env bt`
    suffices_by simp[target_indices_pre_mods_singleton] >>
  qpat_x_assum `!e es. _ ==> expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `alloc_limits_target cenv bt` mp_tac >>
  qid_spec_tac `bt` >> recInduct base_assignment_target_induct >>
  simp[target_indices_pre_mods_def, target_indices_def, alloc_limits_expr_def] >>
  metis_tac[]
QED
