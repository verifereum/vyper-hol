(* Borrowed tuple bytes: pointer evaluation is distinct from writes. *)
Theory tuplePlaceBorrow
Ancestors
  supportedExprTraverse
  tuplePlaceSnapshot tuplePlaceSource supportedTargets bodySimAugPlaceScopes
  vyperPlaceFrames vyperInterpreter vyperState vyperMisc vyperValue
  vyperScopePreservation vyperPlaceStatePreservation exprSimSource loweringPosts
  targetPlaceLive vyperTypeSystem vyperTypeEnv vyperSubscriptOverlap vyperAST
  vyperLocalAccessFrame vyperValueOperation finite_map list pair
  exprSimAttributeFields exprSimHypsDefs valueEncoding valueEncodingDefs
  exprSimProps tuplePlaceGeometry

Theorem tuple_place_supported_target_scopes:
  !bt tops cx es res ee.
    EVERY (supported_expr tops) (target_indices bt) /\
    EVERY (\e. ~supported_expr_exists expr_effect_root e) (target_indices bt) /\
    eval_base_place cx bt es = (res,ee) ==> ee.scopes = es.scopes
Proof
  measureInduct_on `base_assignment_target_size bt` >> Cases_on `bt` >> rpt gen_tac
  >- (simp[Once eval_base_place_eqs, Once evaluate_def, get_scopes_def, bind_def, ignore_bind_def,
           type_check_def, assert_def, return_def, raise_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[])
  >- (PairCases_on `p` >> simp[Once eval_base_place_eqs, Once evaluate_def] >>
      metis_tac[lookup_global_scopes])
  >- (qpat_x_assum `!y. _` (qspec_then `b` mp_tac) >>
      simp[vyperASTTheory.expr_size_def] >> strip_tac >> rpt strip_tac >>
      qpat_x_assum `eval_base_place _ (SubscriptTarget _ _) _ = _` mp_tac >>
      simp[Once eval_base_place_eqs, Once evaluate_def, bind_def, AllCaseEqs(), return_def, raise_def] >>
      strip_tac >> gvs[supportedExprsTheory.target_indices_def] >>
      imp_res_tac read_result_state >> imp_res_tac extend_place_state >>
      imp_res_tac (REWRITE_RULE [expr_has_effect_def]
        targetPureSourceFrameTheory.effect_free_source_projection) >>
      fs[evaluation_state_component_equality] >>
      rpt (qpat_x_assum `_ = _ with storage_trace := _` (fn th => ONCE_REWRITE_TAC [th])) >>
      gvs[] >> metis_tac[])
  >> (qpat_x_assum `!y. _` (qspec_then `b` mp_tac) >>
      simp[vyperASTTheory.expr_size_def] >> strip_tac >> rpt strip_tac >>
      qpat_x_assum `eval_base_place _ (AttributeTarget _ _) _ = _` mp_tac >>
      simp[Once eval_base_place_eqs, Once evaluate_def, bind_def, AllCaseEqs(), return_def, raise_def] >>
      strip_tac >> gvs[supportedExprsTheory.target_indices_def] >>
      imp_res_tac extend_place_state >>
      rpt (qpat_x_assum `_ = _ with storage_trace := _` (fn th => ONCE_REWRITE_TAC [th])) >>
      gvs[] >> metis_tac[])
QED

Theorem tuple_place_borrowed_tuple_path:
  local_val_at cenv cx n k (TupleTV tvs) (ArrayV (TupleV vs)) ==>
  ?src. local_path_at cenv cx n k src /\
        evaluated_memory_layout src = evaluated_memory_layout (TupleTV tvs)
Proof
  simp[local_val_at_def] >> metis_tac[]
QED

(* A tuple borrowed inside an array has a whole-tuple sibling window.
   This checks layout arithmetic, not arbitrary typed target separation. *)
Theorem tuple_place_nested_borrow_layout_probe:
  let etv = ArrayTV (BaseTV (UintT 256)) (Fixed 1) in
  let tv = TupleTV [etv; etv] in
    mem_path_offset (ArrayTV tv (Fixed 2))
      [ValueSubscript (IntV 0)] = SOME (0,tv) /\
    mem_path_offset (ArrayTV tv (Fixed 2))
      [ValueSubscript (IntV 1)] = SOME (64,tv) /\
    type_memory_size tv = 64 /\
    0 + type_memory_size tv <= 64
Proof
  EVAL_TAC >> simp[]
QED
