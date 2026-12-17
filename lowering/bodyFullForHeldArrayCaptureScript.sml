(* Source-side capture at the reached expression cut of a held array iterator. *)
Theory bodyFullForHeldArrayCapture
Ancestors
  bodyFullForExprCut[qualified] vyperStorageFootprint vyperState
  exprSimHypsDefs bodyInvSplit vyperInterpreter vyperAST vyperTypeInvariants
  vyperBareGlobalName targetPlaceSim alist
  vyperTypeContract[qualified,ignore_grammar]
  vyperTypeSystem[qualified,ignore_grammar]
  forNestedArrayCapture[qualified] forImmutableIteratorRoot
  bodySimStmtFacts[qualified] bodyFullAssignAttrStorageSource[qualified]
  vyperTypeValues[qualified]

(* Specialize replay to the empty tail, leaving the universal replay intact
   for the continuation. *)
Theorem for_held_array_reached_eval:
  storage_trace_domain cx st0 em.storage_trace /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
       for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e
         (es,sa,s0,G0,tn0) (vv,se) H rv em G tn u) /\
  expr_body_pre_mods mods c cx env e es /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
          (INL rv,em with gas_obs := tail)) ==>
  expr_body_pre_mods mods c cx env e (es with gas_obs := obs) /\
  eval_expr cx e (es with gas_obs := obs) = (INL rv,em)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- fs[expr_body_pre_mods_def] >>
  `valid_horizon cx st0 (storage_trace_horizon em.storage_trace)
     em.storage_trace` by fs[storage_trace_domain_def] >>
  `em.gas_obs = []` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (drule_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE [bodyFullForExprCutTheory.for_array_expr_endpoint_def]))) >>
  drule_all_then ACCEPT_TAC (cj 1 bodyFullForExprCutTheory.for_array_replay_empty)
QED

Theorem for_held_array_source_type:
  expr_body_pre_mods mods c cx env e es /\
  eval_expr cx e (es with gas_obs := obs) = (INL rv,em) /\
  expr_type e = ArrayT sty bd ==>
  ?stv. evaluate_type (get_tenv cx) sty = SOME stv
Proof
  strip_tac >>
  drule_all bodyFullAssignAttrStorageSourceTheory.assign_attr_rhs_typed_mods >>
  simp[] >>
  disch_then (qx_choose_then `tv` strip_assume_tac o CONJUNCT2) >>
  drule_then (qx_choose_then `stv` strip_assume_tac)
    vyperTypeValuesTheory.evaluate_type_ArrayT_cases >>
  qexists_tac `stv` >> first_assum ACCEPT_TAC
QED

(* A held immutable iterator either copied an array or retains a selected
   path, with both the declared-path and the runtime-path reads available. *)
Theorem for_held_immutable_capture:
  contract_inv mods exps ctx c cx /\
  expr_body_pre_mods mods c cx env e es /\
  expr_body_pre_mods mods c cx env e (es with gas_obs := obs) /\
  eval_expr cx e (es with gas_obs := obs) = (INL rv,em) /\
  expr_type e = ArrayT typ bd /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  loop_iterator_place e = SOME tgt /\
  target_root tgt = TopLevelNameTarget (src,name) /\
  ALOOKUP mods src = SOME ts /\
  is_immutable_decl name ts /\
  ~supported_expr_exists (const_name_root_mods mods) e ==>
  (?av. rv = Value (ArrayV av)) \/
  (?path attrs rest rt root av pav.
     rv = PlaceR (ImmutablePlace src name path) /\
     runtime_place_typed cx em (ImmutablePlace src name path) (ArrayTV tyv bd) /\
     vyperTypeSystem$place_access tgt [] = (TopLevelNameTarget (src,name),attrs) /\
     path = MAP AttrSubscript attrs ++ rest /\
     lookup_immutable cx em src name = SOME (rt,root) /\
     evaluate_subscripts rt root (MAP AttrSubscript attrs) = INL (ArrayV pav) /\
     evaluate_subscripts rt root path = INL (ArrayV av) /\
     expr_sim_inv_mods mods c cx env em /\
     ~cx_const_name_mods mods (src,name) /\
     evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME (ArrayTV tyv bd))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac immutable_iterator_decl_supported >>
  drule_at_then (Pat `eval_expr _ _ _ = _`) drule_all
    forNestedArrayCaptureTheory.nested_array_capture_cases_mods >>
  disch_then (qx_choose_then `elem`
    (CONJUNCTS_THEN2 assume_tac (qspec_then `ts` mp_tac))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o CONJUNCT2) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `av` assume_tac)
    (qx_choosel_then [`path`,`attrs`,`rest`,`rt`,`root`,`av`,`pav`]
       (map_every assume_tac o CONJUNCTS)))
  >- (disj1_tac >> qexists_tac `av` >> first_assum ACCEPT_TAC) >>
  drule_all_then assume_tac iterator_root_not_constant >>
  drule_all_then assume_tac bodySimStmtFactsTheory.expr_body_pre_eval_result_mods >>
  `evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME (ArrayTV tyv bd)` by
    (drule_at_then (Pat `eval_expr _ _ _ = _`) drule_all
       bodyFullAssignAttrStorageSourceTheory.assign_attr_rhs_typed_mods >>
     simp[] >> strip_tac >>
     qpat_assum `evaluate_type (get_tenv cx) (ArrayT typ bd) = SOME _`
       (strip_assume_tac o MATCH_MP vyperTypeValuesTheory.evaluate_type_ArrayT_cases) >>
     fs[]) >>
  `elem = tyv` by fs[] >> pop_assum SUBST_ALL_TAC >>
  disj2_tac >> qexistsl [`path`,`attrs`,`rest`,`rt`,`root`,`av`,`pav`] >> fs[]
QED
