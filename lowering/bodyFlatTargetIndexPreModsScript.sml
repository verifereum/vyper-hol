Theory bodyFlatTargetIndexPreMods
Ancestors
  targetPlaceSim targetPlaceSimCasesBase targetPlaceLive
  exprSimHypsDefs allocLimits supportedExprs supportedExprTraverse list

Theorem target_widths_indices[local]:
  !bt. byte_widths_target bt <=> EVERY byte_widths_expr (target_indices bt)
Proof
  recInduct base_assignment_target_induct >>
  simp[byte_widths_expr_def, target_indices_def]
QED

Theorem target_widths_from_flat_checks:
  alloc_limits_target cenv bt /\
  ~supported_target_exists (\e. ~is_extcode e /\ ~byte_widths_expr e) bt ==>
  byte_widths_target bt
Proof
  strip_tac >>
  drule_then assume_tac alloc_limits_target_indices_not_extcode >>
  simp[target_widths_indices, EVERY_MEM] >> qx_gen_tac `ix` >> strip_tac >>
  `~is_extcode ix` by fs[EVERY_MEM] >> CCONTR_TAC >>
  qpat_x_assum `~supported_target_exists _ _` mp_tac >>
  simp[supported_target_exists_indices, EXISTS_MEM] >>
  qexists_tac `ix` >> simp[] >>
  irule supported_expr_exists_root >> simp[]
QED

Theorem target_indices_pre_mods_from_flat_checks:
  alloc_limits_target cenv bt /\
  ~supported_target_exists (\e. ~is_extcode e /\ ~byte_widths_expr e) bt /\
  (byte_widths_target bt ==>
     !ix st. MEM ix (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env st ==>
             expr_body_pre_mods mods cenv cx env ix st) ==>
  target_indices_pre_mods mods cenv cx env bt
Proof
  strip_tac >>
  drule_all_then assume_tac target_widths_from_flat_checks >>
  `!ix st. MEM ix (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env st ==>
          expr_body_pre_mods mods cenv cx env ix st` by metis_tac[] >>
  qpat_x_assum `!ix st. MEM ix (target_indices bt) /\ _ ==> _` mp_tac >>
  qpat_x_assum `alloc_limits_target cenv bt` mp_tac >>
  POP_ASSUM_LIST kall_tac >> qid_spec_tac `bt` >>
  recInduct base_assignment_target_induct >>
  simp[target_indices_pre_mods_def, target_indices_def, alloc_limits_expr_def] >>
  metis_tac[]
QED
