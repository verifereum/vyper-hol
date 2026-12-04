Theory bodyFlatTargetIndexPreMods
Ancestors
  targetPlaceSim targetPlaceSimCasesBase targetPlaceLive
  exprSimHypsDefs allocLimits supportedExprs supportedExprTraverse list

(* Establish widths while folding the index preconditions: the callback
   for each prefix is available once that prefix has the required widths. *)
Theorem target_indices_pre_mods_from_flat_checks:
  alloc_limits_target cenv bt /\
  ~supported_target_exists (\e. ~is_extcode e /\ ~byte_widths_expr e) bt /\
  (byte_widths_target bt ==>
     !ix st. MEM ix (target_indices bt) /\ expr_sim_inv_mods mods cenv cx env st ==>
             expr_body_pre_mods mods cenv cx env ix st) ==>
  target_indices_pre_mods mods cenv cx env bt
Proof
  strip_tac >>
  `EVERY byte_widths_expr (target_indices bt)` by
    (drule_then assume_tac alloc_limits_target_indices_not_extcode >>
     simp[EVERY_MEM] >> qx_gen_tac `ix` >> strip_tac >>
     `~is_extcode ix` by fs[EVERY_MEM] >> CCONTR_TAC >>
     qpat_x_assum `~supported_target_exists _ _` mp_tac >>
     simp[supported_target_exists_indices, EXISTS_MEM] >>
     qexists_tac `ix` >> simp[] >>
     irule supported_expr_exists_root >> simp[]) >>
  `!t. alloc_limits_target cenv t /\
       EVERY byte_widths_expr (target_indices t) /\
       (byte_widths_target t ==>
        !ix st. MEM ix (target_indices t) /\ expr_sim_inv_mods mods cenv cx env st ==>
                expr_body_pre_mods mods cenv cx env ix st) ==>
       byte_widths_target t /\ target_indices_pre_mods mods cenv cx env t` by
    (POP_ASSUM_LIST kall_tac >> recInduct base_assignment_target_induct >>
     simp[byte_widths_expr_def, target_indices_pre_mods_def, target_indices_def,
          alloc_limits_expr_def]) >>
  first_x_assum (qspec_then `bt` mp_tac) >> simp[]
QED
