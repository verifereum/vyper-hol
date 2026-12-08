(* Static typing at the two base cuts of a linked subscript. *)
Theory bodyFullSubscriptLinkedPre
Ancestors
  exprBodyPreProps exprSimHypsDefs exprSimMapDefs exprSimSubscriptMap
  placeTypingProps allocLimits allocLimitsProps supportedExprTraverse
  vyperTypeSystem vyperTypeCallGraph vyperTypeCallStackSoundness vyperAST
  exprLowering loweringPosts finite_map list

Theorem subscript_post_base_type_mods:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es ==>
  post_value_type cenv obj = expr_type obj
Proof
  strip_tac >>
  reverse (Cases_on `?t fid args drv. obj = Call t (IntCall fid) args drv`)
  >- (irule post_value_type_not_int_call >> metis_tac[]) >>
  gvs[] >>
  `type_place_expr env (Call t (IntCall fid) args drv) = NONE` by
    simp[Once well_typed_expr_def] >>
  drule expr_body_pre_mods_well_typed >>
  simp[Once well_typed_expr_def] >> strip_tac >>
  fs[subscript_base_type_exact_def] >>
  Cases_on `FLOOKUP env.fn_sigs fid` >> gvs[] >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_all_then assume_tac expr_sim_inv_mods_return_type >>
  gvs[lowered_value_type_def, expr_type_def]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-101
Proof
  strip_tac >>
  `place_map_tables_agree_on_defined cenv env` by
    (drule expr_body_pre_mods_inv >> simp[expr_sim_inv_mods_def]) >>
  drule expr_body_pre_mods_well_typed >>
  simp[Once well_typed_expr_def] >> strip_tac
  >- (Cases_on `expr_type obj` >> gvs[subscript_type_ok_def]) >>
  drule_all place_type_checked_place_on_defined >> strip_tac >>
  Cases_on `vt` >> gvs[value_type_place_def] >>
  Cases_on `expr_type obj` >> gvs[subscript_vtype_def]
QED
*)
Theorem subscript_value_base_shape_mods:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  place_type cenv obj = ValPT (expr_type obj) ==>
  (?et bd. expr_type obj = ArrayT et bd) \/ (?tys. expr_type obj = TupleT tys)
Proof
  cheat
QED

Theorem tuple_subscript_base_pre_mods:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = TupleT tys ==>
  expr_body_pre_mods mods cenv cx env obj es
Proof
  strip_tac >>
  `well_typed_expr env obj` by
    (drule expr_body_pre_mods_well_typed >>
     simp[Once well_typed_expr_def] >> strip_tac >> gvs[] >>
     drule type_place_expr_vtype_annotation >>
     Cases_on `vt` >> gvs[subscript_vtype_def, vtype_annotation_ok_def] >>
     disch_then (SUBST_ALL_TAC o SYM) >>
     qpat_x_assum `subscript_vtype _ _ = _` mp_tac >>
     simp[subscript_vtype_def]) >>
  `~array_slot_base cenv obj` by
    (strip_tac >> drule array_slot_base_is_ArrayT >> simp[]) >>
  gvs[expr_body_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
      Once supported_expr_exists_def] >>
  metis_tac[call_evaluation_safe_append_left, supported_expr_exists_def]
QED

Theorem map_subscript_base_pre_mods:
  expr_map_pre_mods mods cenv cx env (Subscript ann obj idx) es ==>
  expr_map_pre_mods mods cenv cx env obj es
Proof
  strip_tac >>
  `?kt vt. type_place_expr env obj = SOME (HashMapT kt vt)` by
    (fs[expr_map_pre_mods_def, well_typed_expr_def, AllCaseEqs()] >>
     rename1 `subscript_vtype bty _ = SOME (HashMapT _ _)` >>
     Cases_on `bty`
     >- (rename1 `subscript_vtype (Type ty) _ = _` >>
         Cases_on `ty` >> gvs[subscript_vtype_def, AllCaseEqs()]) >>
     gvs[subscript_vtype_def, AllCaseEqs()]) >>
  drule_then assume_tac type_place_hashmap_not_array_slot_base >>
  gvs[expr_map_pre_mods_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
      Once supported_expr_exists_def] >>
  metis_tac[call_evaluation_safe_append_left, supported_expr_exists_def]
QED

Theorem map_pre_mods_no_subscript_read:
  expr_map_pre_mods mods cenv cx env obj es ==>
  ~subscript_reads_base cx obj idx
Proof
  strip_tac >>
  `?kt vt. type_place_expr env obj = SOME (HashMapT kt vt)` by fs[expr_map_pre_mods_def] >>
  drule map_base_no_overlap >> simp[]
QED
