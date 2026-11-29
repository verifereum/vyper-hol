(* Source typing and base operand transport at a linked mapping suffix. *)
Theory bodyFullTargetMappingInput
Ancestors
  bodyFullIfExpSourceTyping exprBopSimProps exprSimWordArgs targetSubscriptSplit
  targetPlaceSim loweringPosts exprLowering vyperTypeEnv vyperTypeSystem
  vyperInterpreter vyperState
  exprSimHypsDefs[qualified]

Theorem target_mapping_linked_source_cut:
  target_pre_mods mods cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME (HashMapT kt vt) /\
  type_place_target env (SubscriptTarget bt e) = SOME et /\
  expr_sim_inv_mods mods cenv cx env mid1 /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  bind (eval_expr cx e) (read_result cx)
    (mid1 with gas_obs := gs) = (INL v,mid2) /\
  target_post H ctx func cenv cx es sa sm s0 mid1 pv
    (HashMapT kt vt) rb t1 /\
  expr_post H ctx func cenv cx e mid1 sm sn t1 mid2 v iop t2 ==>
  et = vt /\ expr_type e = kt /\ hashmap_key_type kt /\
  (?tv. evaluate_type (get_tenv cx) kt = SOME tv /\ value_has_type tv v) /\
  ?tr base_slot bop loc.
    pv = HashMapRef tr base_slot kt vt /\
    rb = (bop,loc,SOME (MapPT kt vt)) /\
    loc = SOME (slot_loc tr) /\
    eval_operand bop t2 = SOME base_slot
Proof
  strip_tac >>
  `et = vt /\ expr_type e = kt /\ hashmap_key_type kt` by
    gvs[type_place_target_SubscriptTarget, subscript_vtype_def, AllCaseEqs()] >>
  simp[] >>
  conj_tac
  >- (`expr_body_pre_mods mods cenv cx env e (mid1 with gas_obs := gs)` by
        fs[target_pre_mods_def, target_indices_pre_mods_def] >>
      metis_tac[ifexp_linked_read_typed]) >>
  `!l. FST rb <> Label l` by
    metis_tac[target_subscript_typed_base_not_label_mods] >>
  drule_then assume_tac expr_post_frame >>
  PairCases_on `rb` >>
  qpat_x_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[target_post_def] >> Cases_on `pv` >> simp[place_ptr_rel_def]
  >- (rename1 `PlaceR p` >> Cases_on `p` >> simp[place_ptr_rel_def]) >>
  strip_tac >> gvs[value_type_place_def] >>
  irule exprBopSimPropsTheory.eval_operand_frame >> simp[] >>
  qexistsl_tac [`sm`, `t1`] >> fs[wb_frame_def]
QED
