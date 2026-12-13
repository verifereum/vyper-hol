(* Positive physical sizes of the typed locals in a tuple assignment. *)
Theory bodyFullTupleLocalLayout
Ancestors
  vyperTypeArgFits[qualified]
  bodyFullAssignLocalLayout[qualified] exprSimHypsDefs
  vyperTypeSystem vyperTypeEnv list finite_map

Theorem assign_tuple_locals_bytes_pos_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty
    (Assign (TupleTarget (MAP (BaseTarget o NameTarget) ids)) e) = SOME env' ==>
  EVERY (\id. !ty. FLOOKUP env.var_types id = SOME ty ==>
                   0 < type_memory_bytes cenv ty) ids
Proof
  strip_tac >>
  `?tys. LIST_REL (\tgt ty. well_typed_atarget env tgt ty)
           (MAP (BaseTarget o NameTarget) ids) tys /\
         assignable_type env.type_defs (TupleT tys)` by
    (gvs[Once type_stmt_def, AllCaseEqs()] >>
     drule_all vyperTypeArgFitsTheory.atarget_accepts_well_typed_atarget >>
     simp[well_typed_atarget_def] >> metis_tac[]) >>
  `EVERY (assignable_type env.type_defs) tys` by fs[assignable_type_def] >>
  rw[EVERY_EL] >>
  `n < LENGTH tys /\
   well_typed_atarget env (BaseTarget (NameTarget (EL n ids))) (EL n tys)` by
    (qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[LIST_REL_EL_EQN] >>
     strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> simp[EL_MAP]) >>
  `ty = EL n tys` by
    fs[well_typed_atarget_def, well_typed_target_def, type_place_target_NameTarget] >>
  `assignable_type env.type_defs ty` by metis_tac[EVERY_EL] >>
  drule_all_then ACCEPT_TAC bodyFullAssignLocalLayoutTheory.expr_sim_inv_mods_memory_bytes_pos
QED
