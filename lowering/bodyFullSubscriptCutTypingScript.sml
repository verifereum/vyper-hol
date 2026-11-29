(* Semantic typing at the separately gas-marked subscript cuts. *)
Theory bodyFullSubscriptCutTyping
Ancestors
  exprSimSubscriptArraySource vyperTypeCallStackSoundness vyperTypeCallGraph
  vyperTypeEvalSoundness vyperTypeEvalStoragePreservation vyperTypeInvariants
  vyperTypeSystem vyperTypeExprSoundness vyperTypeEvalProofs
  bodyFullSubscriptReturnedLocal bodyFullSubscriptPopTraceRead

Theorem array_subscript_children_source_typing:
  runtime_consistent env cx es /\ well_typed_expr env (Subscript ann obj idx) /\
  expr_type obj = ArrayT et bd /\
  call_evaluation_safe cx (int_calls_expr (Subscript ann obj idx)) ==>
  well_typed_expr env obj /\ well_typed_expr env idx /\
  call_evaluation_safe cx (int_calls_expr obj) /\
  call_evaluation_safe cx (int_calls_expr idx)
Proof
  strip_tac >>
  `call_evaluation_safe cx (int_calls_expr obj) /\
   call_evaluation_safe cx (int_calls_expr idx)` by
    (qpat_x_assum `call_evaluation_safe _ _` mp_tac >> simp[int_calls_expr_def] >>
     metis_tac[call_evaluation_safe_append_left, call_evaluation_safe_append_right]) >>
  qpat_x_assum `well_typed_expr _ (Subscript _ _ _)` mp_tac >>
  simp[Once well_typed_expr_def] >> strip_tac >> simp[] >>
  drule type_place_expr_vtype_annotation >> simp[] >>
  Cases_on `vt` >> gvs[vtype_annotation_ok_def] >> strip_tac >> gvs[] >>
  irule type_place_expr_context_value_typed >>
  conj_tac >- (qexists `ArrayT et bd` >> simp[]) >>
  qexists `cx` >> fs[runtime_consistent_def, env_consistent_def]
QED

Theorem marked_eval_source_typing:
  runtime_consistent env cx es /\ functions_well_typed cx /\
  well_typed_expr env e /\ call_evaluation_safe cx (int_calls_expr e) /\
  eval_expr cx e (es with gas_obs := gs) = (INL pv,st') ==>
  runtime_consistent env cx st' /\ typed_scope_transition es st' /\
  eval_result_typed (env,cx,st') pv (Type (expr_type e)) /\ live_memory_result st' pv
Proof
  strip_tac >>
  `runtime_consistent env cx (es with gas_obs := gs)` by
    fs[runtime_consistent_def] >>
  drule_all eval_expr_success_storage_facts >> strip_tac >> simp[] >>
  irule typed_scope_transition_trans >>
  qexists `es with gas_obs := gs` >> simp[typed_scope_transition_scopes] >>
  irule (cj 2 (cj 5 eval_scc_type_sound_mutual)) >>
  fs[runtime_consistent_def] >>
  qexistsl [`cx`,`e`,`env`,`INL pv`] >> simp[]
QED

Theorem marked_eval_initial_memory_path:
  runtime_consistent env cx es /\ functions_well_typed cx /\
  popped_keys_indexed es.scopes /\ well_typed_expr env e /\
  call_evaluation_safe cx (int_calls_expr e) /\
  eval_expr cx e (es with gas_obs := gs) = (INL (PlaceR (MemoryPlace id p)),mid) ==>
  ?initial v. lookup_scopes id es.scopes = SOME initial /\
              evaluate_subscripts initial.type initial.value p = INL v
Proof
  strip_tac >>
  qspec_then `es` mp_tac subscript_returned_local_live_from_extension >>
  (impl_tac >- (fs[runtime_consistent_def] >>
                metis_tac[subscript_pop_read_extension_live])) >>
  disch_then (mp_tac o cj 5) >> disch_then irule >>
  qpat_assum `eval_expr cx e _ = _` (irule_at Any) >>
  qexists `env` >> fs[runtime_consistent_def, typed_scope_transition_scopes]
QED
