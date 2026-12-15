(* Source certificates at the two gas-marked cuts of a no-copy subscript. *)
Theory bodyFullSubscriptLocalCutOrigin
Ancestors
  bodyFullSubscriptReturnedLocal vyperEvalExprPreservesScopesDom vyperEvalScopesProgress
  exprSimSubscriptArraySource exprSimSource exprSimHypsDefs
  vyperTypeEvalSoundness vyperTypeEvalProofs vyperTypeEvalStoragePreservation
  vyperTypeStatePreservation vyperTypeExprSoundness vyperPlaceResultTyping
  vyperImmutableMetadataFrame vyperStatePreservation vyperState
  vyperPlaceTyping vyperValueOperation list
  bodyFullSubscriptCutTyping exprBodyPreTypingProps
  exprBodyPreCallSafetyProps

Theorem subscript_local_cut_returned_paths:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs1) = (INL (PlaceR (MemoryPlace id path)),mid) /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs2) = (INL key,fin) ==>
  typed_scope_transition es fin /\ state_well_typed fin /\
  state_well_typed es /\
  ?initial v0. lookup_scopes id es.scopes = SOME initial /\
    evaluate_subscripts initial.type initial.value path = INL v0 /\
    !cap etv vs i.
      bd = Dynamic cap /\ key = IntV i /\ 0 <= i /\ Num i < LENGTH vs /\
      runtime_place_typed cx fin (MemoryPlace id path) (ArrayTV etv (Dynamic cap)) /\
      read_result cx (PlaceR (MemoryPlace id path)) fin = (INL (ArrayV (DynArrayV vs)),fin) ==>
      (?v1. evaluate_subscripts initial.type initial.value
               (path ++ [ValueSubscript (IntV i)]) = INL v1) /\
      live_memory_result fin (PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV i)])))
Proof
  strip_tac >>
  drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  drule_then assume_tac expr_body_pre_mods_call_evaluation_safe >>
  drule_all_then strip_assume_tac array_subscript_children_source_typing >>
  `state_well_typed es` by fs[runtime_consistent_def] >>
  drule_all_then strip_assume_tac marked_eval_initial_memory_path >>
  drule_all_then strip_assume_tac marked_eval_source_typing >>
  dxrule vyperStatePreservationTheory.bind_split >>
  disch_then (strip_assume_tac o SRULE [sumTheory.sum_distinct]) >>
  drule read_result_state >> disch_then (SUBST_ALL_TAC o SYM) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes /\ scopes_progress es.scopes mid.scopes` by
    (qpat_assum `eval_expr cx obj _ = _` (fn th =>
       mp_tac (MATCH_MP eval_expr_preserves_scopes_dom th) >>
       mp_tac (MATCH_MP (cj 1 eval_scopes_progress) th)) >> simp[]) >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes /\ scopes_progress mid.scopes fin.scopes` by
    (qpat_assum `eval_expr cx idx _ = _` (fn th =>
       mp_tac (MATCH_MP eval_expr_preserves_scopes_dom th) >>
       mp_tac (MATCH_MP (cj 1 eval_scopes_progress) th)) >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM fin.scopes /\ scopes_progress es.scopes fin.scopes` by
    metis_tac[scopes_progress_trans] >>
  qpat_x_assum `eval_expr cx obj _ = _` kall_tac >>
  drule_all_then strip_assume_tac marked_eval_source_typing >>
  `state_well_typed fin` by fs[runtime_consistent_def] >>
  `typed_scope_transition es fin` by metis_tac[typed_scope_transition_trans] >>
  simp[] >>
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum `runtime_place_typed _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [runtime_place_typed_memory]) >>
  `evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV vs))` by
    (qpat_x_assum `read_result cx (PlaceR (MemoryPlace id path)) fin = _` mp_tac >>
     simp[read_result_def, read_place_def, get_scopes_def, bind_def,
          lift_option_type_def, lift_sum_def] >>
     Cases_on `evaluate_subscripts entry.type entry.value path` >> simp[return_def, raise_def]) >>
  `evaluate_subscripts (ArrayTV etv (Dynamic cap)) (ArrayV (DynArrayV vs))
      [ValueSubscript (IntV i)] = INL (EL (Num i) vs)` by
    simp[evaluate_subscripts_def, array_index_def, listTheory.oEL_THM] >>
  `select_result cx (ArrayT et (Dynamic cap)) (PlaceR (MemoryPlace id path))
     (ValueSubscript (IntV i)) fin =
     (INL (PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV i)]))),fin)` by
    (drule_all select_memory_result >> simp[bind_def, lift_sum_def, return_def]) >>
  drule transported_typed_result_extend_live >>
  simp[live_memory_result_def] >> strip_tac >> gvs[] >>
  `?old rv. lookup_scopes id es.scopes = SOME old /\
             evaluate_subscripts old.type old.value
               (path ++ [ValueSubscript (IntV i)]) = INL rv` by
    (irule subscript_original_path_live >>
     qpat_assum `lookup_scopes id fin.scopes = SOME entry` (irule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  metis_tac[optionTheory.SOME_11]
QED
