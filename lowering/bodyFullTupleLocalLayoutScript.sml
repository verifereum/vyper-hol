(* Positive physical sizes of the typed locals in a tuple assignment. *)
Theory bodyFullTupleLocalLayout
Ancestors
  exprBodyPreProps internalReturnMemoryMem[qualified] exprSimHypsDefs
  vyperTypeSystem vyperTypeEnv vyperTypeInvariants[qualified]
  valueEncodingProps list finite_map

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
    (qpat_x_assum `type_stmt _ _ _ = _` mp_tac >>
     simp[Once type_stmt_def, atarget_accepts_def, well_typed_atarget_def,
          AllCaseEqs()] >> metis_tac[]) >>
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `EVERY (assignable_type (get_tenv cx)) tys` by fs[assignable_type_def] >>
  rw[EVERY_EL] >>
  `n < LENGTH tys /\
   well_typed_atarget env (BaseTarget (NameTarget (EL n ids))) (EL n tys)` by
    (qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[LIST_REL_EL_EQN] >>
     strip_tac >> first_x_assum (qspec_then `n` mp_tac) >> simp[EL_MAP]) >>
  `ty = EL n tys` by
    fs[well_typed_atarget_def, well_typed_target_def, type_place_target_NameTarget] >>
  `assignable_type (get_tenv cx) ty` by metis_tac[EVERY_EL] >>
  `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
    metis_tac[assignable_type_well_formed, well_formed_type_def,
              optionTheory.IS_SOME_EXISTS] >>
  `type_memory_bytes cenv ty = type_memory_size tv` by
    (drule internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >> simp[]) >>
  simp[] >> irule (cj 1 type_memory_size_pos) >>
  metis_tac[assignable_type_slot_size_pos]
QED
