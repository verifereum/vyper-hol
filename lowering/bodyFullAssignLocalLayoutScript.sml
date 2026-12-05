(* Positive physical size of a typed local assignment destination. *)
Theory bodyFullAssignLocalLayout
Ancestors
  exprBodyPreProps internalReturnMemoryMem[qualified] exprSimHypsDefs
  vyperTypeSystem vyperTypeEnv vyperTypeArgFits vyperTypeInvariants[qualified]
  valueEncodingProps finite_map

Theorem expr_sim_inv_mods_memory_bytes_pos:
  expr_sim_inv_mods mods cenv cx env es /\ assignable_type env.type_defs ty ==>
  0 < type_memory_bytes cenv ty
Proof
  strip_tac >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  `type_memory_bytes cenv ty = type_memory_size tv` by
    (drule internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >> simp[]) >>
  simp[] >> irule (cj 1 type_memory_size_pos) >>
  metis_tac[assignable_type_slot_size_pos]
QED

Theorem assign_local_memory_bytes_pos_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Assign (BaseTarget (NameTarget id)) e) = SOME env' /\
  FLOOKUP env.var_types id = SOME ty ==>
  0 < type_memory_bytes cenv ty
Proof
  strip_tac >>
  `assignable_type env.type_defs ty` by
    (qpat_x_assum `type_stmt _ _ _ = _` mp_tac >>
     simp[Once type_stmt_def, atarget_accepts_def] >>
     Cases_on `type_place_target env (NameTarget id)` >> gvs[] >>
     rename1 `type_place_target _ _ = SOME vt` >> Cases_on `vt` >>
     gvs[type_place_target_NameTarget] >>
     metis_tac[type_widens_to_assignable_type]) >>
  drule_all_then ACCEPT_TAC expr_sim_inv_mods_memory_bytes_pos
QED
