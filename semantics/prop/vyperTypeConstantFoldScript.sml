(*
 * Soundness of the checker's constants fold against deployment.
 *
 * TOP-LEVEL:
 * - constant_value_eval_expr
 * - constants_fold_evaluate_module_constants
 * - check_contract_evaluate_all_constants
 * - contract_namespaces_ok_constants_order
 * - type_env_all_modules_PERM, type_env_all_modules_constants_order
 *
 * Helper:
 * - get_tenv_constant_context, get_tenv_sources
 * - evaluate_builtin_constant_context, evaluate_type_builtin_constant_context
 * - constant_length_result_array_length, merge_constants_immutables
 * - constants_fold_module_constants_env
 *)

Theory vyperTypeConstantFold
Ancestors
  list finite_map alist option pair sorting
  vyperAST vyperValue vyperState vyperContext vyperInterpreter
  vyperTypeContract vyperTypeConstantCells vyperTypeInvariants
  vyperTypeSystem vyperTypeValues vyperTypeExprSoundness
  vyperTypeInitialState vyperTyping vyperMisc vyperPlaceResultTyping
  vyperTypeContractStaticMaps vyperTypeBuiltins vyperConstantFoldReplay
  vyperTypeArgFits

(* ===== Context independence of constant builtins ===== *)

Theorem get_tenv_constant_context:
  get_tenv (constant_context mods) = type_env_all_modules mods
Proof
  simp[get_tenv_def, constant_context_def]
QED

(* Helper: the constant builtins read the context only through get_tenv, and
   never the accounts. *)
Theorem evaluate_builtin_constant_context:
  !bt cx mods acc ty tys vs.
  constant_builtin bt /\ get_tenv cx = type_env_all_modules mods ==>
  evaluate_builtin cx acc ty bt tys vs =
  evaluate_builtin (constant_context mods) empty_accounts ty bt tys vs
Proof
  rpt gen_tac >> Cases_on `bt` >>
  simp[constant_builtin_def, evaluate_builtin_def, get_tenv_constant_context] >>
  rename1 `constant_builtin (Acc op)` >> Cases_on `op` >>
  simp[constant_builtin_def, evaluate_account_op_def]
QED

Theorem evaluate_type_builtin_constant_context:
  !tb cx mods typ tys vs.
  constant_type_builtin tb /\ get_tenv cx = type_env_all_modules mods ==>
  evaluate_type_builtin cx tb typ tys vs =
  evaluate_type_builtin (constant_context mods) tb typ tys vs
Proof
  rpt gen_tac >> Cases_on `tb` >> simp[constant_type_builtin_def] >>
  Cases_on `vs` >>
  simp[evaluate_type_builtin_def, get_tenv_constant_context]
QED

Theorem constant_length_result_array_length:
  !v n cx st.
  constant_length v = SOME n ==>
  result_array_length cx (Value v) st = (INL n, st)
Proof
  rpt gen_tac >> Cases_on `v` >>
  simp[constant_length_def, result_array_length_def, read_result_def,
       bind_def, return_def] >>
  rename1 `ArrayV av` >> Cases_on `av` >>
  simp[constant_length_def, result_array_length_def, read_result_def,
       bind_def, return_def]
QED

Definition constant_result_shape_def:
  constant_result_shape pv <=>
    (?v. pv = Value v) \/
    (?src id path. pv = PlaceR (ImmutablePlace src id path))
End

Theorem constant_result_length:
  constant_result_shape pv /\ read_result cx pv st = (INL v,st) /\
  constant_length v = SOME n ==>
  result_array_length cx pv st = (INL n,st)
Proof
  rw[constant_result_shape_def] >>
  gvs[result_array_length_def, bind_def, read_result_def, return_def] >>
  Cases_on `v` >> gvs[constant_length_def, return_def] >>
  rename1 `constant_length (ArrayV av)` >> Cases_on `av` >> gvs[constant_length_def, return_def]
QED

Theorem constant_result_selection:
  constant_result_shape pv /\
  eval_result_typed (env,cx,st) pv (Type ty) /\
  read_result cx pv st = (INL v,st) /\
  env.type_defs = get_tenv cx /\
  evaluate_type env.type_defs ty = SOME tv /\
  subscript_type tv sb = SOME etv /\
  evaluate_type env.type_defs result_ty = SOME etv /\
  evaluate_subscripts tv v [sb] = INL w ==>
  ?out. select_result cx ty pv sb st = (INL out,st) /\
    constant_result_shape out /\
    eval_result_typed (env,cx,st) out (Type result_ty) /\
    read_result cx out st = (INL w,st)
Proof
  rw[constant_result_shape_def]
  >- (qexists `Value w` >>
      gvs[eval_result_typed_def, read_result_def, return_def] >>
      simp[select_result_def, bind_def, lift_option_type_def, lift_sum_def,
           return_def, read_result_def] >>
      irule vyperPlaceStatePreservationTheory.evaluate_subscripts_type >>
      qexistsl [`v`,`[sb]`,`tv`] >> simp[subscripts_type_def] >>
      metis_tac[evaluate_type_well_formed_type_value]) >>
  qexists `PlaceR (ImmutablePlace src id (path ++ [sb]))` >>
  gvs[eval_result_typed_def, runtime_place_typed_def] >>
  `read_place cx (ImmutablePlace src id path) st = (INL v,st)` by
    gvs[read_result_def] >>
  conj_tac
  >- simp[select_result_def, extend_place_def, ignore_bind_def, record_storage_event_def, bind_def, ignore_bind_def,
          lift_sum_def, return_def, extend_memory_place_def] >>
  `well_formed_type_value etv` by
    metis_tac[evaluate_type_well_formed_type_value] >>
  gvs[place_type_value_def, read_result_def, read_place_def,
      bind_def, lift_option_type_def, lift_sum_def, return_def,
      AllCaseEqs()] >>
  gvs[get_immutables_def, get_address_immutables_def, bind_def,
      lift_option_type_def, return_def, raise_def, AllCaseEqs()] >>
  gvs[option_CASE_rator, sum_CASE_rator, return_def, raise_def, AllCaseEqs()] >>
  conj_tac
  >- (drule vyperPlaceResultTypingTheory.subscripts_type_append >>
      disch_then (qspec_then `[sb]` mp_tac) >> simp[subscripts_type_def]) >>
  drule_all evaluate_subscripts_append >> simp[]
QED

Theorem constant_immutable_read_inv:
  read_result cx (PlaceR (ImmutablePlace src id path)) st = (INL v,st') ==>
  st' = st /\
  ?imms tv root.
    ALOOKUP st.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables src imms) id = SOME (tv,root) /\
    evaluate_subscripts tv root path = INL v
Proof
  simp[read_result_def, read_place_def, get_immutables_def,
       get_address_immutables_def, bind_def, lift_option_type_def,
       lift_sum_def, return_def, raise_def] >>
  strip_tac >>
  gvs[option_CASE_rator, sum_CASE_rator, return_def, raise_def, AllCaseEqs()] >>
  PairCases_on `tva` >> gvs[]
QED

Theorem constant_result_length_inv:
  constant_result_shape pv /\
  result_array_length cx pv st = (INL n,st') ==>
  st' = st /\ ?v. read_result cx pv st = (INL v,st) /\
    constant_length v = SOME n
Proof
  strip_tac >> fs[constant_result_shape_def]
  >- gvs[result_array_length_def, read_result_def, bind_def, return_def,
         value_CASE_rator, array_value_CASE_rator, raise_def,
         constant_length_def, AllCaseEqs()] >>
  gvs[result_array_length_def, read_result_def, bind_def,
      sum_CASE_rator, AllCaseEqs()] >>
  qpat_assum `read_place _ _ _ = _` mp_tac >>
  drule vyperPlaceTypingTheory.read_place_preserves_state >>
  strip_tac >> simp[] >> strip_tac >>
  gvs[value_CASE_rator, array_value_CASE_rator, return_def, raise_def,
      constant_length_def, AllCaseEqs()]
QED

Theorem constant_result_selection_inv:
  constant_result_shape pv /\
  eval_result_typed (env,cx,st) pv (Type ty) /\
  evaluate_type env.type_defs ty = SOME tv /\
  env.type_defs = get_tenv cx /\
  select_result cx ty pv sb st = (INL out,st1) /\
  read_result cx out st1 = (INL w,st2) ==>
  st1 = st /\ st2 = st /\
  ?v. read_result cx pv st = (INL v,st) /\
    evaluate_subscripts tv v [sb] = INL w
Proof
  strip_tac >> fs[constant_result_shape_def]
  >- gvs[select_result_def, read_result_def, eval_result_typed_def,
         bind_def, lift_option_type_def, lift_sum_def, return_def,
         option_CASE_rator, sum_CASE_rator, raise_def, AllCaseEqs()] >>
  gvs[eval_result_typed_def, runtime_place_typed_def] >>
  gvs[select_result_def, extend_place_def, ignore_bind_def, record_storage_event_def, extend_memory_place_def,
      bind_def, ignore_bind_def, lift_sum_def, return_def,
      sum_CASE_rator, AllCaseEqs()] >>
  gvs[place_type_value_def, read_result_def, read_place_def,
      bind_def, lift_option_type_def, lift_sum_def, return_def,
      AllCaseEqs()] >>
  gvs[get_immutables_def, get_address_immutables_def, bind_def,
      lift_option_type_def, return_def, raise_def, AllCaseEqs()] >>
  gvs[option_CASE_rator, sum_CASE_rator, return_def, raise_def, AllCaseEqs()] >>
  drule_all evaluate_subscripts_append >>
  disch_then (qspec_then `[sb]` mp_tac) >> simp[]
QED

Theorem constant_result_selection_base[local]:
  constant_result_shape pv /\
  select_result cx ty pv sb st = (INL out,st') ==>
  st' = st /\ constant_result_shape out /\
  ?v. read_result cx pv st = (INL v,st)
Proof
  strip_tac >> fs[constant_result_shape_def]
  >- gvs[select_result_def, read_result_def, constant_result_shape_def,
         bind_def, lift_option_type_def, lift_sum_def, return_def,
         option_CASE_rator, sum_CASE_rator, raise_def, AllCaseEqs()] >>
  gvs[select_result_def, extend_place_def, ignore_bind_def, record_storage_event_def, extend_memory_place_def,
      bind_def, ignore_bind_def, lift_sum_def, return_def,
      sum_CASE_rator, AllCaseEqs()] >>
  drule place_type_value_state >>
  strip_tac >> gvs[] >>
  drule vyperPlaceTypingTheory.read_place_preserves_state >>
  strip_tac >> gvs[read_result_def, constant_result_shape_def, raise_def]
QED

(* Transport observations through a common read value rather than equating
   Value and ImmutablePlace representations.  These interfaces deliberately
   describe successful observations only. *)
Theorem constant_result_length_transport:
  constant_result_shape p /\ constant_result_shape q /\
  read_result cx p st = (INL v,st) /\
  read_result cx q st = (INL v,st) /\
  result_array_length cx p st = (INL n,st') ==>
  st' = st /\ result_array_length cx q st = (INL n,st)
Proof
  strip_tac >> drule_all constant_result_length_inv >>
  strip_tac >> gvs[] >> irule constant_result_length >> simp[]
QED

Theorem constant_result_selection_transport:
  constant_result_shape p /\ constant_result_shape q /\
  eval_result_typed (env,cx,st) p (Type ty) /\
  eval_result_typed (env,cx,st) q (Type ty) /\
  read_result cx p st = (INL v,st) /\
  read_result cx q st = (INL v,st) /\
  env.type_defs = get_tenv cx /\
  evaluate_type env.type_defs ty = SOME tv /\
  subscript_type tv sb = SOME etv /\
  evaluate_type env.type_defs result_ty = SOME etv /\
  select_result cx ty p sb st = (INL out,st1) /\
  read_result cx out st1 = (INL w,st2) ==>
  st1 = st /\ st2 = st /\
  ?out'. select_result cx ty q sb st = (INL out',st) /\
    constant_result_shape out' /\
    eval_result_typed (env,cx,st) out' (Type result_ty) /\
    read_result cx out' st = (INL w,st)
Proof
  strip_tac >> drule_all constant_result_selection_inv >>
  strip_tac >> gvs[] >> irule constant_result_selection >>
  simp[] >> metis_tac[]
QED

(* ===== Expression soundness ===== *)

Theorem get_tenv_sources:
  ALOOKUP cx.sources cx.txn.target = SOME mods ==>
  get_tenv cx = type_env_all_modules mods
Proof
  simp[get_tenv_def]
QED

Theorem checked_constant_name_result[local]:
  check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist) checker_addr mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALOOKUP am.immutables cx.txn.target = SOME imms /\
  deployment_constant_cells_typed (type_env_all_modules mods)
    cx.txn.target mods am /\
  well_typed_expr (artifact_env artifact mods current_src)
    (TopLevelName ann (src,id)) /\
  constant_expr mods (TopLevelName ann (src,id)) /\
  constant_value mods imms (TopLevelName ann (src,id)) = SOME v ==>
  ?pv. eval_expr cx (TopLevelName ann (src,id)) (initial_state am sc) =
         (INL pv,initial_state am sc) /\
    eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
      pv (Type ann) /\
    read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
    value_runtime_typed (artifact_env artifact mods current_src) ann v /\
    constant_result_shape pv
Proof
  rw[constant_expr_def, declared_constant_def] >>
  `ann = ty` by (irule checked_constant_declared_type >> metis_tac[]) >>
  gvs[constant_value_def, AllCaseEqs()] >>
  PairCases_on `z` >> gvs[] >>
  `evaluate_type (type_env_all_modules mods) ann = SOME z0 /\
   value_has_type z0 z1` by
    (gvs[deployment_constant_cells_typed_def] >> metis_tac[]) >>
  qexists `PlaceR (ImmutablePlace src id [])` >>
  simp[Once evaluate_def, lookup_global_def, ignore_bind_def, record_storage_event_def, get_module_code_def,
       get_tenv_def, get_immutables_def, get_address_immutables_def,
       bind_def, return_def, lift_option_type_def, initial_state_def,
       eval_result_typed_def, runtime_place_typed_def, place_type_value_def,
       read_result_def, read_place_def, lift_sum_def, subscripts_type_def,
       evaluate_subscripts_def, value_runtime_typed_def, artifact_env_def,
       constant_result_shape_def] >>
  metis_tac[evaluate_type_well_formed_type_value]
QED

Theorem constant_values_runtime_types[local]:
  !es vs. LIST_REL (\e v. value_runtime_typed env (expr_type e) v) es vs ==>
  exprs_runtime_typed env es vs
Proof
  Induct >> Cases_on `vs` >>
  gvs[exprs_runtime_typed_def, value_runtime_typed_def] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  qexists `tv::tvs` >> simp[]
QED

Theorem constant_struct_value_typed[local]:
  well_typed_expr env (StructLit ty sid kes) /\
  LIST_REL (\e v. value_runtime_typed env (expr_type e) v)
    (MAP SND kes) vs ==>
  value_runtime_typed env ty (StructV (ZIP (MAP FST kes,vs)))
Proof
  strip_tac >> drule constant_values_runtime_types >>
  rw[exprs_runtime_typed_def, value_runtime_typed_def] >>
  gvs[well_typed_expr_def, well_formed_type_def, IS_SOME_EXISTS] >>
  metis_tac[vyperTypeEvalCaseProofsTheory.struct_lit_value_has_type]
QED

Theorem checked_constant_decl_typed[local]:
  check_contract mode layouts target mods = SOME artifact /\
  ALOOKUP mods src = SOME ts /\
  MEM (VariableDecl vis (Constant e gb) id ty init) ts ==>
  assignable_type (type_env_all_modules mods) ty /\
  well_typed_expr (artifact_env artifact mods src) e /\
  expr_type e = ty /\ constant_expr mods e
Proof
  rpt strip_tac >> drule check_contract_toplevel_decl_MEM_checked >>
  disch_then drule >> disch_then drule >> simp[check_toplevel_decl_def]
QED

Theorem constant_place_expr_well_typed:
  check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist) checker_addr mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods ==>
  !e vt. constant_expr mods e /\
    type_place_expr (artifact_env artifact mods current_src) e = SOME vt ==>
    ?ty. vt = Type ty /\
      well_typed_expr (artifact_env artifact mods current_src) e /\
      well_formed_type (type_env_all_modules mods) ty
Proof
  strip_tac >>
  (* Explicit mutual principle: pinned HOL#2115 breaks generic Induct. *)
  ho_match_mp_tac
    (expr_induction |> Q.SPEC `P` |> Q.SPEC `\_. T` |> SIMP_RULE (srw_ss()) []) >>
  rw[constant_expr_def] >> fs[Once well_typed_expr_def]
  >- (PairCases_on `p` >>
      gvs[constant_expr_def, declared_constant_def] >>
      `contract_namespaces_ok F mods` by
        metis_tac[check_contract_runtime_namespaces] >>
      `ALOOKUP mods p0 = SOME tls` by
        (irule ALOOKUP_ALL_DISTINCT_MEM >> gvs[contract_namespaces_ok_def]) >>
      `assignable_type (type_env_all_modules mods) ty` by
        metis_tac[checked_constant_decl_typed] >>
      `FLOOKUP artifact.cta_toplevel_vtypes (p0,p1) = SOME (Type ty)` by
        (irule vyperTypeContractStaticMapsTheory.check_contract_bare_global_toplevel_vtype >> metis_tac[]) >>
      gvs[artifact_env_def, vtype_annotation_ok_def, well_typed_expr_def] >>
      Cases_on `t` >> gvs[assignable_type_def] >>
      Cases_on `FLOOKUP (type_env_all_modules mods) p` >>
      gvs[] >> Cases_on `x` >> gvs[])
  >- (Cases_on `type_place_expr (artifact_env artifact mods current_src) e` >>
      gvs[] >> rename1 `type_place_expr _ e = SOME (Type base_ty)` >>
      Cases_on `base_ty` >>
      gvs[subscript_vtype_def, vtype_annotation_ok_def, well_typed_expr_def,
          subscript_type_ok_def, AllCaseEqs(), artifact_env_def] >>
      gvs[well_formed_type_def, IS_SOME_EXISTS] >>
      metis_tac[evaluate_type_ArrayT_cases, evaluate_type_tuple_member])
QED

Theorem constant_subscript_base_well_typed:
  check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist) checker_addr mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  constant_expr mods e /\
  well_typed_expr (artifact_env artifact mods current_src) (Subscript ty e ix) ==>
  well_typed_expr (artifact_env artifact mods current_src) e
Proof
  strip_tac >>
  qpat_x_assum `well_typed_expr _ (Subscript _ _ _)` mp_tac >>
  simp[Once well_typed_expr_def] >> metis_tac[constant_place_expr_well_typed]
QED

(* Checked constant folding agrees with resolution and explicit reads. *)
Theorem constant_subscript_type_ok:
  well_typed_expr env (Subscript ty e1 e2) /\
  well_typed_expr env e1 ==>
  subscript_type_ok (expr_type e1) e2 ty
Proof
  strip_tac >>
  qpat_x_assum `well_typed_expr _ (Subscript _ _ _)` mp_tac >>
  simp[Once well_typed_expr_def] >> strip_tac >>
  drule vyperTypeEvalCaseProofsTheory.type_place_expr_annotation_ok_stmt >> strip_tac >>
  Cases_on `vt` >> gvs[vtype_annotation_ok_def, subscript_vtype_def] >>
  Cases_on `expr_type e1` >>
  gvs[subscript_vtype_def, subscript_type_ok_def] >>
  metis_tac[vyperTypeExprResultTheory.well_typed_expr_not_hashmap_place]
QED

Theorem constant_subscript_index_matches:
  subscript_type_ok ct ie ty /\ constant_value mods imms ie = SOME idx ==>
  vyperTypeExprResult$subscript_index_matches ct ie idx
Proof
  Cases_on `ct` >>
  simp[vyperTypeExprResultTheory.subscript_index_matches_def] >>
  rpt strip_tac >>
  gvs[vyperTypeExprResultTheory.subscript_type_ok_tuple] >>
  gvs[Once constant_value_def, vyperValueOperationTheory.evaluate_literal_def]
QED

Theorem constant_subscript_runtime_type[local]:
  subscript_type_ok ct ie ty /\
  vyperTypeExprResult$subscript_index_matches ct ie idx /\
  evaluate_type tenv ct = SOME tv /\
  subscript_type tv (ValueSubscript idx) = SOME etv ==>
  evaluate_type tenv ty = SOME etv
Proof
  Cases_on `ct` >> simp[subscript_type_ok_def] >> rpt strip_tac >>
  gvs[vyperTypeExprResultTheory.subscript_index_matches_def,
      subscript_vtype_def, AllCaseEqs()]
  >~ [`evaluate_type _ (TupleT _) = SOME _`]
  >- (drule_all_then strip_assume_tac evaluate_type_tuple_member >>
      gvs[subscript_type_def]) >>
  Cases_on `idx` >>
  gvs[Once evaluate_type_def, subscript_type_def, AllCaseEqs()]
QED

Theorem constant_subscript_selected_typed:
  subscript_type_ok ct ie ty /\
  vyperTypeExprResult$subscript_index_matches ct ie idx /\
  evaluate_type env.type_defs ct = SOME tv /\ value_has_type tv base_value /\
  evaluate_subscripts tv base_value [ValueSubscript idx] = INL selected ==>
  ?etv. evaluate_type env.type_defs ty = SOME etv /\
    subscript_type tv (ValueSubscript idx) = SOME etv /\
    value_has_type etv selected
Proof
  rpt strip_tac >>
  `well_formed_type_value tv` by
    metis_tac[vyperTypingTheory.evaluate_type_well_formed] >>
  drule_at (Pat `evaluate_subscripts _ _ _ = _`)
    vyperPlaceStatePreservationTheory.evaluate_subscripts_declared_type_exists >>
  disch_then (qspec_then `tv` mp_tac) >> simp[] >> strip_tac >>
  gvs[subscripts_type_def, AllCaseEqs()] >>
  drule_all constant_subscript_runtime_type >> strip_tac >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem constant_attribute_selected_typed:
  attribute_type env.type_defs ct id = SOME ty /\
  evaluate_type env.type_defs ct = SOME tv /\ value_has_type tv base_value /\
  evaluate_subscripts tv base_value [AttrSubscript id] = INL selected ==>
  ?etv. evaluate_type env.type_defs ty = SOME etv /\
    subscript_type tv (AttrSubscript id) = SOME etv /\
    value_has_type etv selected
Proof
  rpt strip_tac >> drule_all attribute_type_runtime_step >> strip_tac >>
  `well_formed_type_value tv` by
    metis_tac[vyperTypingTheory.evaluate_type_well_formed] >>
  `subscripts_type tv [AttrSubscript id] = SOME field_tv` by
    simp[subscripts_type_def] >>
  drule_at (Pat `evaluate_subscripts _ _ _ = _`)
    vyperPlaceStatePreservationTheory.evaluate_subscripts_type_metadata >>
  disch_then (qspec_then `tv` mp_tac) >> simp[] >>
  metis_tac[]
QED

Theorem constant_context_well_typed[local]:
  context_well_typed (constant_context mods)
Proof
  simp[context_well_typed_def, constant_context_def,
       empty_evaluation_context_def] >> EVAL_TAC
QED

Theorem constant_empty_accounts_well_typed[local]:
  accounts_well_typed empty_accounts
Proof
  rw[accounts_well_typed_def, account_well_typed_def] >> EVAL_TAC
QED

Theorem constant_builtin_success_typed[local]:
  constant_builtin bt /\ bt <> Len /\
  well_typed_builtin_app ty bt ts /\
  get_tenv cx = type_env_all_modules mods /\
  MAP (evaluate_type (get_tenv cx)) ts = MAP SOME tvs /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  LIST_REL value_has_type tvs vs /\
  evaluate_builtin cx acc ty bt ts vs = INL v ==>
  value_has_type tv v
Proof
  strip_tac >>
  `evaluate_builtin (constant_context mods) empty_accounts ty bt ts vs = INL v` by
    metis_tac[evaluate_builtin_constant_context] >>
  drule_at (Pat `evaluate_builtin _ _ _ _ _ _ = _`)
    vyperTypeBuiltinsTheory.well_typed_builtin_app_success_type >>
  disch_then (qspecl_then [`tvs`, `tv`] mp_tac) >>
  simp[get_tenv_constant_context, constant_context_well_typed,
       constant_empty_accounts_well_typed] >> gvs[]
QED

Theorem constant_type_builtin_success_typed[local]:
  constant_type_builtin tb /\
  type_builtin_result_ok (get_tenv cx) tb result_ty target_ty ts /\
  well_typed_type_builtin_args tb target_ty ts /\
  evaluate_type (get_tenv cx) result_ty = SOME result_tv /\
  evaluate_type_builtin cx tb target_ty ts vs = INL v ==>
  value_has_type result_tv v
Proof
  Cases_on `tb` >> simp[constant_type_builtin_def] >>
  rw[type_builtin_result_ok_def, well_typed_type_builtin_args_def,
     evaluate_type_builtin_def, AllCaseEqs()] >>
  gvs[LENGTH_EQ_NUM_compute]
  >- (drule vyperTypeDefaultsTheory.default_value_has_type_thm >> simp[])
  >- metis_tac[vyperTypeConversionsTheory.evaluate_max_value_well_typed]
  >- metis_tac[vyperTypeConversionsTheory.evaluate_max_value_well_typed]
  >- metis_tac[vyperTypeConversionsTheory.evaluate_min_value_well_typed]
  >- metis_tac[vyperTypeConversionsTheory.evaluate_min_value_well_typed] >>
  Cases_on `vs` >>
  gvs[evaluate_type_def, evaluate_type_builtin_def,
      within_int_bound_def, value_has_type_def]
QED

Theorem constant_len_success_typed[local]:
  well_typed_builtin_app ty Len [arg_ty] /\
  evaluate_type env.type_defs ty = SOME tv /\
  evaluate_type env.type_defs arg_ty = SOME arg_tv /\
  value_has_type arg_tv v /\ constant_length v = SOME n ==>
  value_has_type tv (IntV (&n))
Proof
  strip_tac >>
  `result_array_length cx (Value v) st = (INL n,st)` by
    metis_tac[constant_length_result_array_length] >>
  drule_at (Pat `result_array_length _ _ _ = _`)
    vyperTypeBuiltinsTheory.Len_builtin_sound >>
  simp[value_result_typed_def] >> disch_then drule_all >> simp[]
QED

Definition constant_machine_immutables_def:
  constant_machine_immutables am addr =
    case ALOOKUP am.immutables addr of NONE => [] | SOME imms => imms
End

(* Constant folding runs without the outcome oracle, so a precompile's
   success check passes without consuming anything. *)
Theorem precompile_call_success_initial_state:
  precompile_call_success bt vs (initial_state am sc) =
  return () (initial_state am sc)
Proof
  simp[precompile_call_success_def, initial_state_def]
QED

Theorem constant_builtin_not_self_codesize[local]:
  constant_builtin bt ==> ~is_self_codesize bt es
Proof
  Cases_on `bt` >> simp[constant_builtin_def, is_self_codesize_def] >>
  rename1 `constant_builtin (Acc op)` >> Cases_on `op` >>
  simp[constant_builtin_def, is_self_codesize_def]
QED

Theorem constant_conditional_result[local]:
  constant_result_shape pv /\ eval_result_typed (env,cx,st) pv (Type ty) /\
  read_result cx pv st = (INL v,st) ==>
  conditional_result cx pv st = (INL (Value v),st)
Proof
  rw[constant_result_shape_def] >>
  gvs[eval_result_typed_def, runtime_place_typed_def, conditional_result_def,
      read_result_def, bind_def, return_def]
QED

Theorem constant_value_eval_expr_shape[local]:
  (!mods imms e v cx am sc artifact current_src mode checker_layouts checker_addr.
     constant_value mods imms e = SOME v /\
     check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist) checker_addr mods = SOME artifact /\
     ALOOKUP cx.sources cx.txn.target = SOME mods /\
     constant_machine_immutables am cx.txn.target = imms /\
     deployment_constant_cells_typed (type_env_all_modules mods)
       cx.txn.target mods am /\
     well_typed_expr (artifact_env artifact mods current_src) e /\
     constant_expr mods e ==>
     ?pv. eval_expr cx e (initial_state am sc) = (INL pv,initial_state am sc) /\
       eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
         pv (Type (expr_type e)) /\
       read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
       value_runtime_typed (artifact_env artifact mods current_src) (expr_type e) v /\
       constant_result_shape pv) /\
  (!mods imms es vs cx am sc artifact current_src mode checker_layouts checker_addr.
     constant_values mods imms es = SOME vs /\
     check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist) checker_addr mods = SOME artifact /\
     ALOOKUP cx.sources cx.txn.target = SOME mods /\
     constant_machine_immutables am cx.txn.target = imms /\
     deployment_constant_cells_typed (type_env_all_modules mods)
       cx.txn.target mods am /\
     well_typed_exprs (artifact_env artifact mods current_src) es /\
     EVERY (constant_expr mods) es ==>
     eval_exprs cx es (initial_state am sc) = (INL vs,initial_state am sc) /\
     LIST_REL (\e v. value_runtime_typed (artifact_env artifact mods current_src)
       (expr_type e) v) es vs /\
     LIST_REL (\e v. ?pv.
       eval_expr cx e (initial_state am sc) = (INL pv,initial_state am sc) /\
       read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
       constant_result_shape pv) es vs)
Proof
  ho_match_mp_tac constant_value_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`TopLevelName`] >- (
    Cases_on `ALOOKUP am.immutables cx.txn.target`
    >- gvs[constant_machine_immutables_def, constant_value_def,
           get_source_immutables_def, AllCaseEqs()] >>
    gvs[constant_machine_immutables_def] >> simp[expr_type_def] >>
    irule checked_constant_name_result >> metis_tac[])
  >~ [`Literal`] >- (
    gvs[constant_value_def, well_typed_expr_def] >>
    qexists `Value (evaluate_literal l)` >>
    simp[Once evaluate_def, return_def, read_result_def,
         eval_result_typed_def, value_runtime_typed_def, constant_result_shape_def] >>
    gvs[expr_type_def, well_formed_type_def, IS_SOME_EXISTS] >>
    metis_tac[well_typed_literal_sound])
  >~ [`FlagMember`] >- (
    gvs[constant_value_def, AllCaseEqs()] >>
    rename1 `lookup_flag fid ts = SOME members` >>
    rename1 `INDEX_OF mid members = SOME ix` >>
    drule lookup_flag_SOME_MEM_FlagDecl >> strip_tac >>
    `FLOOKUP (type_env_all_modules mods) (src,fid) =
       SOME (FlagArgs (LENGTH members))` by
      metis_tac[flag_decl_type_env_all_modules, check_contract_runtime_namespaces] >>
    qexists `Value (FlagV (2 ** ix))` >>
    fs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def,
       return_def, read_result_def, expr_type_def, eval_result_typed_def,
       value_runtime_typed_def, constant_result_shape_def, artifact_env_def] >>
    gvs[well_typed_expr_def, well_formed_type_def, evaluate_type_def,
        value_has_type_def, INDEX_OF_eq_SOME] >>
    irule bitTheory.TWOEXP_MONO >> simp[])
  >~ [`IfExp`] >- (
    rename1 `constant_value mods _ (IfExp ty cond yes no) = SOME v` >>
    qpat_x_assum `well_typed_expr _ (IfExp _ _ _ _)` mp_tac >>
    simp[Once well_typed_expr_def] >> strip_tac >>
    gvs[constant_value_def, constant_expr_def, AllCaseEqs()] >>
    rpt (first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
      simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac)) >>
    gvs[] >>
    qmatch_goalsub_rename_tac `read_result cx _ _ = (INL result,_)` >>
    qexists `Value result` >>
    simp[Once evaluate_def, bind_def, switch_BoolV_def, expr_type_def,
         eval_result_typed_def, constant_result_shape_def, read_result_def, return_def] >>
    gvs[value_runtime_typed_def] >>
    rename1 `(if expr_type arm = ty then conditional_result cx _ else _) _ = _` >>
    (conj_tac
     >- (Cases_on `expr_type arm = ty` >> simp[bind_def, return_def] >>
         irule constant_conditional_result >> simp[] >>
         qexistsl_tac [`artifact_env artifact mods current_src`, `expr_type arm`] >> fs[])
     >- (rename1 `value_has_type arm_tv result` >>
         qpat_x_assum `value_has_type arm_tv result` mp_tac >>
         qpat_x_assum `evaluate_type _ (expr_type arm) = SOME arm_tv` mp_tac >>
         qpat_x_assum `type_widens_to _ (expr_type arm) ty` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> metis_tac[type_widens_to_value_has_type])))
  >~ [`StructLit`] >- (
    rename1 `constant_value mods _ (StructLit ty sid kes) = SOME _` >>
    gvs[constant_value_def, constant_expr_def, AllCaseEqs()] >>
    `well_typed_exprs (artifact_env artifact mods current_src) (MAP SND kes)` by
      (irule vyperTypeEvalCaseProofsTheory.well_typed_named_exprs_MAP_SND_stmt >> gvs[well_typed_expr_def]) >>
    `EVERY (constant_expr mods) (MAP SND kes)` by fs[EVERY_MEM] >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >>
    disch_then (qspec_then `sc` strip_assume_tac) >>
    `value_runtime_typed (artifact_env artifact mods current_src) ty
       (StructV (ZIP (MAP FST kes,vs)))` by
      (irule constant_struct_value_typed >> metis_tac[]) >>
    qexists `Value (StructV (ZIP (MAP FST kes,vs)))` >>
    PairCases_on `sid` >>
    simp[Once evaluate_def, bind_def, return_def, read_result_def,
         expr_type_def, eval_result_typed_def, constant_result_shape_def] >>
    gvs[value_runtime_typed_def])
  >~ [`Subscript`] >- (
    rename1 `constant_value mods _ (Subscript ty e ix) = SOME v` >>
    `well_typed_expr (artifact_env artifact mods current_src) e` by
      (irule constant_subscript_base_well_typed >> metis_tac[constant_expr_def]) >>
    `subscript_type_ok (expr_type e) ix ty` by
      metis_tac[constant_subscript_type_ok] >>
    gvs[constant_value_def, constant_expr_def, AllCaseEqs()] >>
    `well_typed_expr (artifact_env artifact mods current_src) ix` by
      gvs[Once well_typed_expr_def] >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    rename1 `constant_value mods _ e = SOME arr` >>
    rename1 `constant_value mods _ ix = SOME index` >>
    rename1 `evaluate_type _ (expr_type e) = SOME arr_tv` >>
    `get_tenv cx = type_env_all_modules mods` by metis_tac[get_tenv_sources] >>
    `value_has_type arr_tv arr` by gvs[value_runtime_typed_def, artifact_env_def] >>
    `vyperTypeExprResult$subscript_index_matches (expr_type e) ix index` by
      metis_tac[constant_subscript_index_matches] >>
    `evaluate_type (artifact_env artifact mods current_src).type_defs
       (expr_type e) = SOME arr_tv` by simp[artifact_env_def] >>
    drule_all constant_subscript_selected_typed >> strip_tac >>
    `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
      simp[artifact_env_def] >>
    Cases_on `subscript_reads_base cx e ix`
    >- (`constant_result_shape (Value arr)` by simp[constant_result_shape_def] >>
        `eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
           (Value arr) (Type (expr_type e))` by simp[eval_result_typed_def] >>
        `read_result cx (Value arr) (initial_state am sc) =
           (INL arr,initial_state am sc)` by simp[read_result_def, return_def] >>
        qpat_x_assum `constant_result_shape pv'` kall_tac >>
        drule_all constant_result_selection >> strip_tac >>
        qexists `out` >>
        simp[Once evaluate_def, bind_def, return_def, expr_type_def, value_runtime_typed_def] >>
        metis_tac[]) >>
    drule_all constant_result_selection >> strip_tac >>
    qexists `out` >>
    simp[Once evaluate_def, bind_def, return_def, expr_type_def, value_runtime_typed_def] >>
    metis_tac[])
  >~ [`Attribute`] >- (
    rename1 `constant_value mods _ (Attribute ty e id) = SOME v` >>
    gvs[constant_value_def, constant_expr_def, AllCaseEqs()] >>
    `well_typed_expr (artifact_env artifact mods current_src) e /\
     attribute_type (artifact_env artifact mods current_src).type_defs
       (expr_type e) id = SOME ty` by
      gvs[Once well_typed_expr_def, attribute_type_ok_def] >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    gvs[value_runtime_typed_def] >>
    `evaluate_subscripts tv v' [AttrSubscript id] = INL v` by
      (Cases_on `v'` >> gvs[vyperValueOperationTheory.evaluate_attribute_def,
                              evaluate_subscripts_def, AllCaseEqs()]) >>
    drule_all constant_attribute_selected_typed >> strip_tac >>
    `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
      simp[artifact_env_def, get_tenv_def] >>
    drule_all constant_result_selection >> strip_tac >>
    qexists `out` >>
    simp[Once evaluate_def, bind_def, expr_type_def, value_runtime_typed_def] >>
    metis_tac[])
  >~ [`Builtin`] >- (
    `well_typed_exprs (artifact_env artifact mods current_src) es /\
     well_typed_builtin_app ty bt (MAP expr_type es) /\
     well_formed_type (artifact_env artifact mods current_src).type_defs ty` by
      gvs[Once well_typed_expr_def] >>
    gvs[constant_value_def, constant_expr_def, AllCaseEqs()] >>
    `EVERY (constant_expr mods) es` by fs[EVERY_MEM] >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    `get_tenv cx = type_env_all_modules mods` by metis_tac[get_tenv_sources] >>
    gvs[] >>
    simp[is_self_codesize_def, constant_builtin_def] >>
    (all_tac >>~- ([`constant_length _ = SOME _`],
      drule_all constant_result_length >> strip_tac >>
      gvs[value_runtime_typed_def] >>
      `evaluate_type (artifact_env artifact mods current_src).type_defs ty = SOME (BaseTV (UintT 256))` by
        (gvs[well_typed_builtin_app_def] >> simp[evaluate_type_def]) >>
      `value_has_type (BaseTV (UintT 256)) (IntV (&n))` by
        (irule constant_len_success_typed >> metis_tac[]) >>
      qexists `Value (IntV (&n))` >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
           assert_def, return_def, expr_type_def,
           eval_result_typed_def, read_result_def, constant_result_shape_def,
           value_runtime_typed_def])) >>
    `exprs_runtime_typed (artifact_env artifact mods current_src) es vs` by
      metis_tac[constant_values_runtime_types] >>
    gvs[exprs_runtime_typed_def] >>
    `?tv. evaluate_type (artifact_env artifact mods current_src).type_defs ty = SOME tv` by
      gvs[well_formed_type_def, IS_SOME_EXISTS] >>
    `evaluate_builtin cx (initial_state am sc).accounts ty bt (MAP expr_type es) vs = INL v` by
      metis_tac[evaluate_builtin_constant_context] >>
    `bt <> Env MsgGas` by (strip_tac >> gvs[evaluate_builtin_def, AllCaseEqs()]) >>
    `value_has_type tv v` by
      (drule_at (Pat `evaluate_builtin cx _ _ _ _ _ = _`)
         constant_builtin_success_typed >>
       disch_then (qspecl_then [`tvs`,`tv`,`mods`] mp_tac) >>
       simp[artifact_env_def, MAP_MAP_o] >> impl_tac
       >- (gvs[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP, artifact_env_def] >> metis_tac[]) >>
       simp[]) >>
    `code_slice_source bt es = NONE` by
      (Cases_on `code_slice_source bt es` >> simp[] >>
       rename1 `_ = SOME p` >> PairCases_on `p` >>
       gvs[code_slice_source_SOME, constant_builtin_def]) >>
    qexists `Value v` >>
    simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
         lift_sum_def, get_accounts_def, return_def, expr_type_def, eval_result_typed_def,
         read_result_def, value_runtime_typed_def, constant_result_shape_def,
         precompile_call_success_initial_state] >>
    IF_CASES_TAC
    >- metis_tac[constant_builtin_not_self_codesize]
    >- (simp[return_def, precompile_call_success_initial_state] >> metis_tac[]))
  >~ [`TypeBuiltin`] >- (
    rename1 `constant_value mods _ (TypeBuiltin ty tb typ es) = SOME v` >>
    `well_typed_exprs (artifact_env artifact mods current_src) es /\
     well_formed_type (artifact_env artifact mods current_src).type_defs ty /\
     type_builtin_result_ok (artifact_env artifact mods current_src).type_defs
       tb ty typ (MAP expr_type es) /\
     well_typed_type_builtin_args tb typ (MAP expr_type es)` by
      gvs[Once well_typed_expr_def] >>
    gvs[constant_value_def, constant_expr_def, AllCaseEqs()] >>
    `EVERY (constant_expr mods) es` by fs[EVERY_MEM] >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    `get_tenv cx = type_env_all_modules mods` by metis_tac[get_tenv_sources] >>
    `evaluate_type_builtin cx tb typ (MAP expr_type es) vs = INL v` by
      metis_tac[evaluate_type_builtin_constant_context] >>
    `?tv. evaluate_type (artifact_env artifact mods current_src).type_defs ty = SOME tv` by
      gvs[well_formed_type_def, IS_SOME_EXISTS] >>
    `value_has_type tv v` by
      (drule_at (Pat `evaluate_type_builtin _ _ _ _ _ = _`)
         constant_type_builtin_success_typed >>
       disch_then (qspecl_then [`ty`,`tv`] mp_tac) >>
       gvs[artifact_env_def, get_tenv_constant_context]) >>
    qexists `Value v` >>
    simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
         lift_sum_def, return_def, expr_type_def, eval_result_typed_def,
         read_result_def, value_runtime_typed_def, constant_result_shape_def] >>
    metis_tac[])
  >~ [`constant_values _ _ []`] >- gvs[constant_value_def, Once evaluate_def, return_def]
  >~ [`LIST_REL _ [] _`] >- gvs[constant_value_def]
  >>~- ([`constant_values _ _ (e::es)`],
    gvs[constant_value_def, well_typed_expr_def, AllCaseEqs()] >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> disch_then (qspec_then `sc` strip_assume_tac) >>
    simp[Once evaluate_def, bind_def, return_def] >> metis_tac[]) >>
  gvs[constant_value_def]
QED
Theorem constant_value_eval_expr_checked:
  (!mods imms e v cx am sc artifact current_src mode checker_layouts checker_addr.
     constant_value mods imms e = SOME v /\
     check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist)
       checker_addr mods = SOME artifact /\
     ALOOKUP cx.sources cx.txn.target = SOME mods /\
     constant_machine_immutables am cx.txn.target = imms /\
     deployment_constant_cells_typed (type_env_all_modules mods)
       cx.txn.target mods am /\
     well_typed_expr (artifact_env artifact mods current_src) e /\
     constant_expr mods e ==>
     ?pv. eval_expr cx e (initial_state am sc) = (INL pv,initial_state am sc) /\
       eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
         pv (Type (expr_type e)) /\
       read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
       value_runtime_typed (artifact_env artifact mods current_src) (expr_type e) v) /\
  (!mods imms es vs cx am sc artifact current_src mode checker_layouts checker_addr.
     constant_values mods imms es = SOME vs /\
     check_contract mode (checker_layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist)
       checker_addr mods = SOME artifact /\
     ALOOKUP cx.sources cx.txn.target = SOME mods /\
     constant_machine_immutables am cx.txn.target = imms /\
     deployment_constant_cells_typed (type_env_all_modules mods)
       cx.txn.target mods am /\
     well_typed_exprs (artifact_env artifact mods current_src) es /\
     EVERY (constant_expr mods) es ==>
     eval_exprs cx es (initial_state am sc) = (INL vs,initial_state am sc) /\
     LIST_REL (\e v. value_runtime_typed (artifact_env artifact mods current_src)
       (expr_type e) v) es vs)
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all (cj 1 constant_value_eval_expr_shape) >> metis_tac[]) >>
  drule_all (cj 2 constant_value_eval_expr_shape) >> simp[]
QED


Theorem constant_value_eval_expr:
  (!mods imms e v cx am sc artifact current_src.
     constant_value mods imms e = SOME v /\
     check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
     ALOOKUP cx.sources cx.txn.target = SOME mods /\
     constant_machine_immutables am cx.txn.target = imms /\
     deployment_constant_cells_typed (type_env_all_modules mods)
       cx.txn.target mods am /\
     well_typed_expr (artifact_env artifact mods current_src) e /\
     constant_expr mods e ==>
     ?pv. eval_expr cx e (initial_state am sc) = (INL pv,initial_state am sc) /\
       eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
         pv (Type (expr_type e)) /\
       read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
       value_runtime_typed (artifact_env artifact mods current_src) (expr_type e) v) /\
  (!mods imms es vs cx am sc artifact current_src.
     constant_values mods imms es = SOME vs /\
     check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
     ALOOKUP cx.sources cx.txn.target = SOME mods /\
     constant_machine_immutables am cx.txn.target = imms /\
     deployment_constant_cells_typed (type_env_all_modules mods)
       cx.txn.target mods am /\
     well_typed_exprs (artifact_env artifact mods current_src) es /\
     EVERY (constant_expr mods) es ==>
     eval_exprs cx es (initial_state am sc) = (INL vs,initial_state am sc) /\
     LIST_REL (\e v. value_runtime_typed (artifact_env artifact mods current_src)
       (expr_type e) v) es vs)
Proof
  conj_tac >> rpt gen_tac >> strip_tac
  >- (drule_all (cj 1 constant_value_eval_expr_shape) >> metis_tac[]) >>
  drule_all (cj 2 constant_value_eval_expr_shape) >> simp[]
QED

Theorem constant_value_eval_expr_observation:
  constant_value mods imms e = SOME v /\
  check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  constant_machine_immutables am cx.txn.target = imms /\
  deployment_constant_cells_typed (type_env_all_modules mods)
    cx.txn.target mods am /\
  well_typed_expr (artifact_env artifact mods current_src) e /\
  constant_expr mods e ==>
  ?pv. eval_expr cx e (initial_state am sc) = (INL pv,initial_state am sc) /\
    eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
      pv (Type (expr_type e)) /\
    read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
    value_runtime_typed (artifact_env artifact mods current_src) (expr_type e) v /\
    constant_result_shape pv
Proof
  metis_tac[cj 1 constant_value_eval_expr_shape]
QED

(* ===== Fold soundness ===== *)

Theorem merge_constants_immutables:
  ALOOKUP am.immutables addr = SOME imms ==>
  ALOOKUP (merge_constants addr src cenv am).immutables addr =
    SOME (merge_constant_imms src cenv imms)
Proof
  simp[merge_constants_def, merge_constant_imms_def]
QED

Theorem constant_fold_resolved_typed[local]:
  check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am /\
  well_typed_expr (artifact_env artifact mods current_src) e /\ constant_expr mods e /\
  constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v /\
  eval_expr cx e (initial_state am sc) = (INL pv,initial_state am sc) ==>
  eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
    pv (Type (expr_type e))
Proof
  strip_tac >> drule (cj 1 constant_value_eval_expr) >>
  disch_then (qspecl_then [`cx`,`am`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`sc`,`current_src`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem constant_exprs_MEM_typed[local]:
  !es. well_typed_exprs env es ==> !e. MEM e es ==> well_typed_expr env e
Proof
  Induct >> simp[well_typed_expr_def] >> metis_tac[]
QED

Theorem constant_eval_exprs_cons_success[local]:
  eval_exprs cx (h::es) st = (INL vs,st') ==>
  ?pv s1 v s2 tail.
    eval_expr cx h st = (INL pv,s1) /\
    read_result cx pv s1 = (INL v,s2) /\
    eval_exprs cx es s2 = (INL tail,st') /\ vs = v::tail
Proof
  pure_once_rewrite_tac [evaluate_def] >>
  simp_tac std_ss [bind_def, return_def] >>
  simp_tac std_ss [AllCaseEqs()] >>
  rpt strip_tac >> rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem constant_eval_exprs_fold_lift[local]:
  !es vs st'.
    (!e pv next. MEM e es /\ eval_expr cx e st = (INL pv,next) ==>
       next = st /\
       !v. read_result cx pv st = (INL v,st) ==>
         constant_value mods imms e = SOME v) /\
    eval_exprs cx es st = (INL vs,st') ==>
    st' = st /\ constant_values mods imms es = SOME vs
Proof
  Induct_on `es` >> rpt gen_tac >> strip_tac
  >- gvs[Once evaluate_def, return_def, constant_value_def] >>
  drule constant_eval_exprs_cons_success >>
  disch_then (qx_choosel_then [`pv`,`s1`,`v`,`s2`,`tail`] strip_assume_tac) >>
  `s1 = st` by metis_tac[MEM] >>
  qpat_x_assum `s1 = st` SUBST_ALL_TAC >>
  drule read_result_state >> disch_then SUBST_ALL_TAC >>
  `constant_value mods imms h = SOME v` by metis_tac[MEM] >>
  `st' = st /\ constant_values mods imms es = SOME tail` by metis_tac[MEM] >>
  qpat_x_assum `!e pv next. _` kall_tac >>
  gvs[constant_value_def]
QED

Definition no_ifexp_expr_def:
  no_ifexp_expr (Name ty id) = T /\
  no_ifexp_expr (TopLevelName ty ns) = T /\
  no_ifexp_expr (FlagMember ty ns id) = T /\
  no_ifexp_expr (Literal ty l) = T /\
  no_ifexp_expr (IfExp ty a b c) = F /\
  no_ifexp_expr (StructLit ty ns fs) = no_ifexp_fields fs /\
  no_ifexp_expr (Subscript ty a b) = (no_ifexp_expr a /\ no_ifexp_expr b) /\
  no_ifexp_expr (Attribute ty a id) = no_ifexp_expr a /\
  no_ifexp_expr (Builtin ty bi es) = no_ifexp_exprs es /\
  no_ifexp_expr (TypeBuiltin ty bi t es) = no_ifexp_exprs es /\
  no_ifexp_expr (Pop ty tgt) = no_ifexp_btarget tgt /\
  no_ifexp_expr (Call ty ct es d) = (no_ifexp_exprs es /\ no_ifexp_opt d) /\
  no_ifexp_btarget (NameTarget id) = T /\
  no_ifexp_btarget (TopLevelNameTarget ns) = T /\
  no_ifexp_btarget (SubscriptTarget tgt e) =
    (no_ifexp_btarget tgt /\ no_ifexp_expr e) /\
  no_ifexp_btarget (AttributeTarget tgt id) = no_ifexp_btarget tgt /\
  no_ifexp_exprs [] = T /\
  no_ifexp_exprs (e::es) = (no_ifexp_expr e /\ no_ifexp_exprs es) /\
  no_ifexp_opt NONE = T /\
  no_ifexp_opt (SOME e) = no_ifexp_expr e /\
  no_ifexp_fields [] = T /\
  no_ifexp_fields ((id,e)::fs) = (no_ifexp_expr e /\ no_ifexp_fields fs)
Termination
  qexists_tac `measure (\(x : expr + base_assignment_target + expr list +
      expr option + (identifier # expr) list).
    case x of
      INL e => expr_size e
    | INR (INL t) => base_assignment_target_size t
    | INR (INR (INL es)) => list_size expr_size es
    | INR (INR (INR (INL opt))) => option_size expr_size opt
    | INR (INR (INR (INR fs))) =>
        list_size (pair_size (list_size char_size) expr_size) fs)` >>
  conj_tac >- MATCH_ACCEPT_TAC prim_recTheory.WF_measure >>
  PURE_REWRITE_TAC [prim_recTheory.measure_thm, sumTheory.sum_case_def,
                    pairTheory.pair_case_def] >>
  simp[expr_size_def, list_size_def, basicSizeTheory.pair_size_def,
       basicSizeTheory.option_size_def, bnfPrelimsTheory.option_size_map,
       bnfPrelimsTheory.pair_size_map, list_size_map, SF ETA_ss]
End

Theorem no_ifexp_exprs_every[local,simp]:
  no_ifexp_exprs es = EVERY no_ifexp_expr es
Proof
  Induct_on `es` >> simp[no_ifexp_expr_def]
QED

Theorem no_ifexp_fields_every[local,simp]:
  no_ifexp_fields fields = EVERY no_ifexp_expr (MAP SND fields)
Proof
  Induct_on `fields` >> simp[no_ifexp_expr_def, FORALL_PROD]
QED

Theorem constant_eval_non_ifexp_fold_agreement[local]:
  !mods e. constant_expr mods e /\ no_ifexp_expr e ==>
  !cx am sc artifact current_src pv st'.
    check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
    ALOOKUP cx.sources cx.txn.target = SOME mods /\
    deployment_constant_cells_typed (type_env_all_modules mods)
      cx.txn.target mods am /\
    well_typed_expr (artifact_env artifact mods current_src) e /\
    eval_expr cx e (initial_state am sc) = (INL pv,st') ==>
    st' = initial_state am sc /\ constant_result_shape pv /\
    !v. read_result cx pv st' = (INL v,st') ==>
      constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v
Proof
  recInduct constant_expr_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[constant_expr_def, no_ifexp_expr_def]
  >~ [`TopLevelName`] >-
    (strip_tac >> rpt gen_tac >> strip_tac >>
     fs[declared_constant_def] >>
     drule check_contract_runtime_namespaces >> strip_tac >>
     `ALOOKUP mods src = SOME tls` by
       (irule ALOOKUP_ALL_DISTINCT_MEM >> gvs[contract_namespaces_ok_def]) >>
     `find_var_decl_by_name id tls = NONE` by
       (irule find_var_decl_by_name_NONE_Constant >>
        metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys]) >>
     gvs[Once evaluate_def, lookup_global_def, get_module_code_def,
         get_tenv_def, get_immutables_def, get_address_immutables_def,
         bind_def, lift_option_type_def, return_def, raise_def,
         option_CASE_rator, AllCaseEqs()] >>
     simp[constant_result_shape_def] >> rpt strip_tac >>
     drule constant_immutable_read_inv >> strip_tac >>
     gvs[initial_state_def, evaluate_subscripts_def,
         constant_machine_immutables_def, constant_value_def])
  >~ [`Literal`] >-
    (rpt gen_tac >> strip_tac >>
     gvs[Once evaluate_def, return_def, constant_result_shape_def,
         read_result_def, constant_value_def])
  >~ [`FlagMember`] >-
    (rpt gen_tac >> strip_tac >>
     rename1 `eval_expr cx (FlagMember _ ns mid) _ = _` >>
     PairCases_on `ns` >>
     Cases_on `ALOOKUP mods ns0`
     >- gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, raise_def] >>
     rename1 `ALOOKUP mods ns0 = SOME ts` >>
     Cases_on `lookup_flag ns1 ts`
     >- gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, raise_def] >>
     rename1 `lookup_flag ns1 ts = SOME members` >>
     Cases_on `INDEX_OF mid members` >>
     gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, return_def,
         raise_def, constant_result_shape_def, read_result_def, constant_value_def])
  >~ [`StructLit`] >-
    (strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     `well_typed_exprs (artifact_env artifact mods current_src) (MAP SND kes)` by
       (irule vyperTypeEvalCaseProofsTheory.well_typed_named_exprs_MAP_SND_stmt >> gvs[well_typed_expr_def]) >>
     `!e pv next. MEM e (MAP SND kes) /\
        eval_expr cx e (initial_state am sc) = (INL pv,next) ==>
        next = initial_state am sc /\
        !v. read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) ==>
          constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v` by
       (fs[EVERY_MEM] >> metis_tac[constant_exprs_MEM_typed]) >>
     qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
     rename1 `eval_expr cx (StructLit _ ns kes) _ = _ ==> _` >>
     PairCases_on `ns` >>
     simp[Once evaluate_def, bind_def, return_def] >> strip_tac >>
     gvs[sum_CASE_rator, AllCaseEqs()] >>
     drule_all constant_eval_exprs_fold_lift >> strip_tac >>
     gvs[return_def, constant_result_shape_def, read_result_def, constant_value_def])
  >~ [`Attribute`] >-
    (strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     `well_typed_expr (artifact_env artifact mods current_src) e` by
       gvs[Once well_typed_expr_def] >>
     qpat_x_assum `eval_expr _ (Attribute _ _ _) _ = _` mp_tac >>
     simp[Once evaluate_def, bind_def] >> strip_tac >>
     gvs[sum_CASE_rator, AllCaseEqs()] >>
     first_x_assum drule_all >> strip_tac >>
     drule_all constant_result_selection_base >> strip_tac >> gvs[] >>
     `constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v` by
       metis_tac[] >>
     `eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
        res (Type (expr_type e))` by
       (irule constant_fold_resolved_typed >> metis_tac[]) >>
     `?tv. evaluate_type (artifact_env artifact mods current_src).type_defs
        (expr_type e) = SOME tv` by gvs[eval_result_typed_def] >>
     `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
       simp[artifact_env_def, get_tenv_def] >>
     simp[] >> rpt strip_tac >>
     drule_all constant_result_selection_inv >> strip_tac >>
     gvs[constant_value_def] >> Cases_on `v` >>
     gvs[evaluate_subscripts_def, vyperValueOperationTheory.evaluate_attribute_def,
         AllCaseEqs()])
  >~ [`Subscript`] >-
    (strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     `well_typed_expr (artifact_env artifact mods current_src) e1` by
       (drule_all constant_subscript_base_well_typed >> simp[]) >>
     `well_typed_expr (artifact_env artifact mods current_src) e2` by
       gvs[Once well_typed_expr_def] >>
     qpat_x_assum `eval_expr _ (Subscript _ _ _) _ = _` mp_tac >>
     simp[Once evaluate_def, bind_def] >> strip_tac >>
     gvs[sum_CASE_rator, AllCaseEqs()] >>
     first_x_assum drule_all >> strip_tac >> gvs[] >>
     Cases_on `subscript_reads_base cx e1 e2`
     >- (gvs[bind_def, return_def, AllCaseEqs()] >>
         rev_drule read_result_state >> disch_then SUBST_ALL_TAC >> gvs[] >>
         first_x_assum drule_all >> strip_tac >> gvs[] >>
         drule read_result_state >> disch_then SUBST_ALL_TAC >> gvs[] >>
         rename1 `read_result cx idx _ = (INL idx_value,_)` >>
         rename1 `select_result cx _ (Value base_value) _ _ = _` >>
         `constant_result_shape (Value base_value)` by simp[constant_result_shape_def] >>
         drule_all constant_result_selection_base >> strip_tac >> gvs[] >>
         rpt strip_tac >>
         Cases_on `evaluate_type (get_tenv cx) (expr_type e1)`
         >- gvs[select_result_def, bind_def, lift_option_type_def, raise_def] >>
         rename1 `evaluate_type _ _ = SOME base_ty` >>
         Cases_on `evaluate_subscripts base_ty base_value [ValueSubscript idx_value]` >>
         qpat_x_assum `select_result _ _ (Value _) _ _ = _` mp_tac >>
         simp[select_result_def, bind_def, lift_option_type_def,
              lift_sum_def, return_def, raise_def] >> strip_tac >> gvs[] >>
         ntac 2 (qpat_x_assum `read_result cx (Value _) _ = _` mp_tac >>
                 simp[read_result_def, return_def] >> strip_tac >> gvs[]) >>
         gvs[constant_value_def, evaluate_subscripts_def, get_tenv_def, AllCaseEqs()]) >>
     gvs[return_def] >>
     first_x_assum drule_all >> strip_tac >> gvs[] >>
     drule read_result_state >> disch_then SUBST_ALL_TAC >>
     drule_all constant_result_selection_base >> strip_tac >> gvs[] >>
     `eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
        res (Type (expr_type e1))` by
       (irule constant_fold_resolved_typed >> metis_tac[]) >>
     `?tv. evaluate_type (artifact_env artifact mods current_src).type_defs
        (expr_type e1) = SOME tv` by gvs[eval_result_typed_def] >>
     `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
       simp[artifact_env_def, get_tenv_def] >>
     rpt strip_tac >> drule_all constant_result_selection_inv >> strip_tac >>
     gvs[constant_value_def, evaluate_subscripts_def, get_tenv_def, AllCaseEqs()])
  >~ [`Builtin`] >-
    (strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     rename1 `eval_expr _ (Builtin ty bt es) _ = _` >>
     `well_typed_exprs (artifact_env artifact mods current_src) es` by
       gvs[Once well_typed_expr_def] >>
     Cases_on `bt = Len`
     >- (gvs[return_def, raise_def] >>
       qpat_x_assum `eval_expr _ (Builtin _ _ _) _ = _` mp_tac >>
       simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
            assert_def, return_def] >> strip_tac >>
       gvs[sum_CASE_rator, AllCaseEqs()] >>
       `?e. es = [e]` by
         gvs[builtin_args_length_ok_def, LENGTH_EQ_NUM_compute] >>
       gvs[well_typed_expr_def] >>
       first_x_assum drule_all >> strip_tac >> gvs[] >>
       drule_all constant_result_length_inv >> strip_tac >> gvs[] >>
       gvs[constant_result_shape_def, read_result_def, return_def, constant_value_def]) >>
     `!e pv next. MEM e es /\
        eval_expr cx e (initial_state am sc) = (INL pv,next) ==>
        next = initial_state am sc /\
        !v. read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) ==>
          constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v` by
       (fs[EVERY_MEM] >> metis_tac[constant_exprs_MEM_typed]) >>
     `bt <> Env MsgGas` by (strip_tac >> gvs[constant_builtin_def]) >>
     `code_slice_source bt es = NONE` by
       (Cases_on `code_slice_source bt es` >> simp[] >>
        rename1 `_ = SOME p` >> PairCases_on `p` >>
        gvs[code_slice_source_SOME, constant_builtin_def]) >>
     qpat_x_assum `eval_expr _ (Builtin _ _ _) _ = _` mp_tac >>
     simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
          lift_sum_def, get_accounts_def, return_def] >> strip_tac >>
     gvs[sum_CASE_rator, AllCaseEqs()] >>
     drule_all constant_eval_exprs_fold_lift >> strip_tac >>
     gvs[return_def, raise_def, constant_result_shape_def, read_result_def,
         precompile_call_success_initial_state] >>
     `~is_self_codesize bt es` by simp[constant_builtin_not_self_codesize] >>
     (gvs[return_def, raise_def] >>
     Cases_on `evaluate_builtin cx (initial_state am sc).accounts
                          ty bt (MAP expr_type es) vs` >>
     gvs[return_def, raise_def, AllCaseEqs()] >>
     `get_tenv cx = type_env_all_modules mods` by simp[get_tenv_def] >>
     rename1 `evaluate_builtin cx _ ty bt (MAP expr_type es) vs = INL bv` >>
     `evaluate_builtin (constant_context mods) empty_accounts ty bt (MAP expr_type es) vs = INL bv` by
       metis_tac[evaluate_builtin_constant_context] >>
     gvs[constant_value_def, precompile_call_success_initial_state] >>
     qpat_x_assum `return () _ = (INL (),_)` mp_tac >>
     simp[return_def] >> strip_tac))
  >~ [`TypeBuiltin`] >-
    (strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
     rename1 `eval_expr _ (TypeBuiltin _ tb arg_ty es) _ = _` >>
     `well_typed_exprs (artifact_env artifact mods current_src) es` by
       gvs[Once well_typed_expr_def] >>
     `!e pv next. MEM e es /\
        eval_expr cx e (initial_state am sc) = (INL pv,next) ==>
        next = initial_state am sc /\
        !v. read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) ==>
          constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v` by
       (fs[EVERY_MEM] >> metis_tac[constant_exprs_MEM_typed]) >>
     qpat_x_assum `eval_expr _ (TypeBuiltin _ _ _ _) _ = _` mp_tac >>
     simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
          lift_sum_def, return_def] >> strip_tac >>
     gvs[sum_CASE_rator, AllCaseEqs()] >>
     drule_all constant_eval_exprs_fold_lift >> strip_tac >>
     gvs[return_def, raise_def, constant_result_shape_def, read_result_def] >>
     `get_tenv cx = type_env_all_modules mods` by simp[get_tenv_def] >>
     rename1 `evaluate_type_builtin cx tb arg_ty (MAP expr_type es) vs = INL tbv` >>
     `evaluate_type_builtin (constant_context mods) tb arg_ty (MAP expr_type es) vs = INL tbv` by
       metis_tac[evaluate_type_builtin_constant_context] >>
     gvs[constant_value_def])
QED

val constant_fold_agreement_tac =
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum `IS_SOME (constant_value _ _ _)`
    (strip_assume_tac o REWRITE_RULE [IS_SOME_EXISTS]) >>
  qpat_assum `constant_value _ _ _ = SOME _` (fn eq =>
    let
      val (_, args) = strip_comb (lhs (concl eq))
      val folded = rand (rhs (concl eq))
    in
      qspecl_then [`cx`, `am`, `sc`, `artifact`, `current_src`,
        `F`, `cx.layouts`, `cx.txn.target`] mp_tac
        (SPECL (args @ [folded]) (cj 1 constant_value_eval_expr_shape))
    end) >>
  impl_tac >- simp[constant_expr_def] >> strip_tac >> gvs[];

Theorem constant_eval_expr_fold_agreement[local]:
  !mods e. constant_expr mods e ==>
  !cx am sc artifact current_src pv st'.
    check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
    ALOOKUP cx.sources cx.txn.target = SOME mods /\
    deployment_constant_cells_typed (type_env_all_modules mods)
      cx.txn.target mods am /\
    well_typed_expr (artifact_env artifact mods current_src) e /\
    eval_expr cx e (initial_state am sc) = (INL pv,st') /\
    (no_ifexp_expr e \/
     IS_SOME (constant_value mods (constant_machine_immutables am cx.txn.target) e)) ==>
    st' = initial_state am sc /\ constant_result_shape pv /\
    !v. read_result cx pv st' = (INL v,st') ==>
      constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (drule_all constant_eval_non_ifexp_fold_agreement >> simp[]) >>
  constant_fold_agreement_tac
QED

Theorem constant_eval_expr_read_fold_agreement:
  check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am /\
  well_typed_expr (artifact_env artifact mods current_src) e /\ constant_expr mods e /\
  (do pv <- eval_expr cx e; read_result cx pv od) (initial_state am sc) = (INL v,st') /\
  (no_ifexp_expr e \/
   IS_SOME (constant_value mods (constant_machine_immutables am cx.txn.target) e)) ==>
  st' = initial_state am sc /\
  constant_value mods (constant_machine_immutables am cx.txn.target) e = SOME v
Proof
  strip_tac >> gvs[bind_def, sum_CASE_rator, AllCaseEqs()] >>
  rename1 `eval_expr cx e (initial_state am sc) = (INL pv,next)` >>
  drule constant_eval_expr_fold_agreement >>
  disch_then (qspecl_then [`cx`,`am`,`sc`,`artifact`,`current_src`,`pv`,`next`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >> gvs[] >>
  drule read_result_state >> strip_tac >> gvs[]
QED

Theorem constant_eval_exprs_fold_agreement:
  check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am /\
  well_typed_exprs (artifact_env artifact mods current_src) es /\
  EVERY (constant_expr mods) es /\
  eval_exprs cx es (initial_state am sc) = (INL vs,st') /\
  EVERY (\e. no_ifexp_expr e \/
           IS_SOME (constant_value mods (constant_machine_immutables am cx.txn.target) e)) es ==>
  st' = initial_state am sc /\
  constant_values mods (constant_machine_immutables am cx.txn.target) es = SOME vs
Proof
  strip_tac >> irule constant_eval_exprs_fold_lift >> qexists `cx` >>
  conj_tac >- (rpt gen_tac >> strip_tac >>
    `constant_expr mods e /\
     well_typed_expr (artifact_env artifact mods current_src) e` by
      metis_tac[EVERY_MEM, constant_exprs_MEM_typed] >>
    drule constant_eval_expr_fold_agreement >>
    disch_then (qspecl_then [`cx`,`am`,`sc`,`artifact`,`current_src`,`pv`,`next`] mp_tac) >>
    impl_tac >- fs[EVERY_MEM] >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem constant_eval_exprs_result_typed[local]:
  !es vs st'.
    (!e pv next. MEM e es /\ eval_expr cx e st = (INL pv,next) ==>
       next = st /\
       ?v. read_result cx pv st = (INL v,st) /\ value_runtime_typed env (expr_type e) v) /\
    eval_exprs cx es st = (INL vs,st') ==>
    st' = st /\ LIST_REL (\e v. value_runtime_typed env (expr_type e) v) es vs
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- gvs[Once evaluate_def, return_def] >>
  drule constant_eval_exprs_cons_success >>
  disch_then (qx_choosel_then [`pv`,`s1`,`v`,`s2`,`tail`] strip_assume_tac) >>
  `s1 = st` by metis_tac[MEM] >> gvs[] >>
  drule read_result_state >> disch_then SUBST_ALL_TAC >>
  `value_runtime_typed env (expr_type h) v` by metis_tac[MEM, PAIR_EQ, sumTheory.INL_11] >>
  metis_tac[MEM, LIST_REL_def]
QED

Theorem constant_select_step[local]:
  constant_result_shape pv /\ eval_result_typed (env,cx,st) pv (Type ty) /\
  env.type_defs = get_tenv cx /\ read_result cx pv st = (INL v,st) /\
  select_result cx ty pv sb st = (INL out,st') ==>
  ?tv w. evaluate_type env.type_defs ty = SOME tv /\
    evaluate_subscripts tv v [sb] = INL w
Proof
  rw[constant_result_shape_def] >>
  gvs[eval_result_typed_def, runtime_place_typed_def, select_result_def,
      extend_place_def, read_result_def, bind_def, ignore_bind_def,
      lift_option_type_def, lift_sum_def, return_def, raise_def,
      sum_CASE_rator, AllCaseEqs()]
QED

Theorem constant_eval_subscript_index[local]:
  subscript_type_ok ct ie ty /\
  eval_expr cx ie st = (INL pv,st') /\ read_result cx pv st' = (INL v,st'') ==>
  vyperTypeExprResult$subscript_index_matches ct ie v
Proof
  Cases_on `ct` >> simp[vyperTypeExprResultTheory.subscript_index_matches_def] >>
  rpt strip_tac >> gvs[vyperTypeExprResultTheory.subscript_type_ok_tuple] >>
  gvs[Once evaluate_def, read_result_def, return_def,
      vyperValueOperationTheory.evaluate_literal_def]
QED

Theorem constant_eval_result_typed[local]:
  !mods e. constant_expr mods e ==>
  !cx am sc artifact current_src pv st'.
    check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
    ALOOKUP cx.sources cx.txn.target = SOME mods /\
    deployment_constant_cells_typed (type_env_all_modules mods)
      cx.txn.target mods am /\
    well_typed_expr (artifact_env artifact mods current_src) e /\
    eval_expr cx e (initial_state am sc) = (INL pv,st') ==>
    st' = initial_state am sc /\ constant_result_shape pv /\
    eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
      pv (Type (expr_type e)) /\
    ?v. read_result cx pv (initial_state am sc) = (INL v,initial_state am sc) /\
        value_runtime_typed (artifact_env artifact mods current_src) (expr_type e) v
Proof
  let
    val constant_eval_members_tac =
      rpt gen_tac >> strip_tac >> rename1 `MEM item _` >>
      `constant_expr mods item` by fs[EVERY_MEM] >>
      `well_typed_expr (artifact_env artifact mods current_src) item` by
        (drule constant_exprs_MEM_typed >> disch_then drule >> simp[]) >>
      qpat_x_assum `!e. MEM e _ ==> _` (qspec_then `item` mp_tac) >>
      simp[] >> disch_then drule_all >> simp[]
  in
    recInduct constant_expr_ind >> rpt conj_tac >> rpt gen_tac >>
    simp[constant_expr_def]
    >~ [`TopLevelName`] >- (
      strip_tac >> rpt gen_tac >> strip_tac >> gvs[declared_constant_def] >>
      rename1 `eval_expr cx (TopLevelName ann (src,id)) _ = _` >>
      `ann = ty` by (drule_all checked_constant_declared_type >> simp[]) >>
      `contract_namespaces_ok F mods` by metis_tac[check_contract_runtime_namespaces] >>
      `ALOOKUP mods src = SOME tls` by
        (irule ALOOKUP_ALL_DISTINCT_MEM >> gvs[contract_namespaces_ok_def]) >>
      `find_var_decl_by_name id tls = NONE` by
        (irule find_var_decl_by_name_NONE_Constant >>
         metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys]) >>
      gvs[Once evaluate_def, lookup_global_def, get_module_code_def,
          get_tenv_def, get_immutables_def, get_address_immutables_def,
          bind_def, lift_option_type_def, return_def, raise_def,
          option_CASE_rator, AllCaseEqs(), initial_state_def] >>
      rename1 `FLOOKUP (get_source_immutables src imms) id = SOME cell` >>
      PairCases_on `cell` >> gvs[] >>
      rename1 `FLOOKUP (get_source_immutables src imms) id = SOME (tv,root)` >>
      `evaluate_type (type_env_all_modules mods) ann = SOME tv /\ value_has_type tv root` by
        (qpat_x_assum `deployment_constant_cells_typed _ _ _ _` mp_tac >>
         simp[deployment_constant_cells_typed_def] >> disch_then drule_all >> simp[]) >>
      simp[initial_state_def, constant_result_shape_def, expr_type_def,
           eval_result_typed_def, runtime_place_typed_def, place_type_value_def,
           read_result_def, read_place_def, get_immutables_def, get_address_immutables_def,
           bind_def, lift_option_type_def, return_def, lift_sum_def,
           evaluate_subscripts_def, subscripts_type_def, artifact_env_def,
           value_runtime_typed_def] >> metis_tac[evaluate_type_well_formed_type_value])
    >~ [`Literal`] >- (
      rpt gen_tac >> strip_tac >>
      gvs[Once evaluate_def, return_def, Once well_typed_expr_def, expr_type_def,
          read_result_def, constant_result_shape_def, eval_result_typed_def,
          value_runtime_typed_def, well_formed_type_def, IS_SOME_EXISTS] >>
      metis_tac[well_typed_literal_sound])
    >~ [`FlagMember`] >- (
      rpt gen_tac >> strip_tac >>
      rename1 `eval_expr cx (FlagMember ann ns mid) _ = _` >>
      PairCases_on `ns` >>
      Cases_on `ALOOKUP mods ns0`
      >- gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, raise_def] >>
      rename1 `ALOOKUP mods ns0 = SOME ts` >>
      Cases_on `lookup_flag ns1 ts`
      >- gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, raise_def] >>
      rename1 `lookup_flag ns1 ts = SOME members` >>
      Cases_on `INDEX_OF mid members`
      >- gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, raise_def] >>
      rename1 `INDEX_OF mid members = SOME ix` >>
      drule lookup_flag_SOME_MEM_FlagDecl >> strip_tac >>
      `FLOOKUP (type_env_all_modules mods) (ns0,ns1) =
         SOME (FlagArgs (LENGTH members))` by
        metis_tac[flag_decl_type_env_all_modules, check_contract_runtime_namespaces] >>
      gvs[Once evaluate_def, lookup_flag_mem_def, get_module_code_def, return_def,
          read_result_def, expr_type_def, eval_result_typed_def, value_runtime_typed_def,
          constant_result_shape_def, artifact_env_def, well_typed_expr_def,
          well_formed_type_def, evaluate_type_def, value_has_type_def, INDEX_OF_eq_SOME] >>
      simp[bitTheory.TWOEXP_MONO])
    >~ [`IfExp`] >- suspend "ifexp"
    >~ [`Attribute`] >- (
      rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
      qpat_x_assum `eval_expr _ (Attribute _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, sum_CASE_rator, AllCaseEqs()] >> strip_tac >>
      gvs[Once well_typed_expr_def, attribute_type_ok_def] >>
      first_x_assum drule_all >> strip_tac >> gvs[] >>
      `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
        simp[artifact_env_def, get_tenv_sources] >>
      drule_all constant_select_step >> strip_tac >>
      rename1 `evaluate_subscripts tv root [AttrSubscript id] = INL _` >>
      `value_has_type tv root` by
        (qpat_x_assum `value_runtime_typed _ _ root` mp_tac >> simp[value_runtime_typed_def]) >>
      drule_all constant_attribute_selected_typed >> strip_tac >>
      drule_all constant_result_selection >>
      gvs[expr_type_def, value_runtime_typed_def])
    >~ [`Subscript`] >- (
      rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
      rename1 `eval_expr cx (Subscript ty array_expr ix) _ = _` >>
      `well_typed_expr (artifact_env artifact mods current_src) array_expr` by
        (drule_all constant_subscript_base_well_typed >> simp[]) >>
      `subscript_type_ok (expr_type array_expr) ix ty` by
        (drule_all constant_subscript_type_ok >> simp[]) >>
      `well_typed_expr (artifact_env artifact mods current_src) ix` by
        fs[Once well_typed_expr_def] >>
      `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
        simp[artifact_env_def, get_tenv_sources] >>
      qpat_x_assum `eval_expr _ (Subscript _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, sum_CASE_rator, COND_RATOR, return_def, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      rpt (first_x_assum drule_all >> strip_tac >> gvs[]) >>
      drule_all constant_eval_subscript_index >> strip_tac
      >| [rename1 `select_result cx _ (Value root) _ _ = _` >>
          `constant_result_shape (Value root) /\
           eval_result_typed (artifact_env artifact mods current_src,cx,initial_state am sc)
             (Value root) (Type (expr_type array_expr)) /\
           read_result cx (Value root) (initial_state am sc) = (INL root,initial_state am sc)` by
            gvs[constant_result_shape_def, eval_result_typed_def, value_runtime_typed_def,
                read_result_def, return_def], all_tac] >>
      drule_all constant_select_step >> strip_tac >>
      rename1 `evaluate_subscripts tv root [ValueSubscript index] = INL _` >>
      `value_has_type tv root` by
        (qpat_x_assum `value_runtime_typed _ _ root` mp_tac >> simp[value_runtime_typed_def]) >>
      drule_all constant_subscript_selected_typed >> strip_tac >>
      drule_all constant_result_selection >>
      gvs[expr_type_def, value_runtime_typed_def])
    >~ [`StructLit`] >- (
      rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
      rename1 `eval_expr _ (StructLit ty sid kes) _ = _` >>
      `well_typed_exprs (artifact_env artifact mods current_src) (MAP SND kes)` by
        (irule vyperTypeEvalCaseProofsTheory.well_typed_named_exprs_MAP_SND_stmt >>
         gvs[Once well_typed_expr_def]) >>
      qpat_x_assum `eval_expr _ (StructLit _ _ _) _ = _` mp_tac >>
      PairCases_on `sid` >>
      simp[Once evaluate_def, bind_def, sum_CASE_rator, return_def, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      drule_at (Pat `eval_exprs _ _ _ = _`) constant_eval_exprs_result_typed >>
      disch_then (qspec_then `artifact_env artifact mods current_src` mp_tac) >>
      (impl_tac >- constant_eval_members_tac) >> strip_tac >>
      drule_all constant_struct_value_typed >>
      gvs[expr_type_def, constant_result_shape_def, read_result_def, return_def,
          value_runtime_typed_def, eval_result_typed_def])
    >~ [`Builtin`] >- (
      rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
      rename1 `eval_expr cx (Builtin ty bt es) _ = _` >>
      `bt <> Env MsgGas /\ code_slice_source bt es = NONE /\ ~is_self_codesize bt es` by
        (conj_tac >- (strip_tac >> gvs[constant_builtin_def]) >>
         conj_tac >- (Cases_on `code_slice_source bt es` >> gvs[] >>
           rename1 `_ = SOME p` >> PairCases_on `p` >>
           gvs[code_slice_source_SOME, constant_builtin_def]) >>
         simp[constant_builtin_not_self_codesize]) >>
      Cases_on `bt = Len`
      >- (gvs[] >> qpat_x_assum `eval_expr _ (Builtin _ Len _) _ = _` mp_tac >>
          simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
               return_def, raise_def, sum_CASE_rator, AllCaseEqs()] >> strip_tac >> gvs[] >>
          `?e. es = [e]` by
            (Cases_on `es` >> gvs[builtin_args_length_ok_def] >> Cases_on `t` >> gvs[]) >>
          gvs[Once well_typed_expr_def] >>
          `well_typed_expr (artifact_env artifact mods current_src) e` by
            (drule constant_exprs_MEM_typed >> simp[]) >>
          first_x_assum drule_all >> strip_tac >> gvs[] >>
          drule_all constant_result_length_inv >> strip_tac >> gvs[] >>
          gvs[expr_type_def, value_runtime_typed_def, eval_result_typed_def,
              constant_result_shape_def, read_result_def, return_def, well_formed_type_def, IS_SOME_EXISTS] >>
          metis_tac[constant_len_success_typed]) >>
      qpat_x_assum `eval_expr _ (Builtin _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
           lift_sum_def, get_accounts_def, return_def, raise_def, sum_CASE_rator, AllCaseEqs()] >>
      disch_then strip_assume_tac >> gvs[Once well_typed_expr_def] >>
      drule_at (Pat `eval_exprs _ _ _ = _`) constant_eval_exprs_result_typed >>
      disch_then (qspec_then `artifact_env artifact mods current_src` mp_tac) >>
      (impl_tac >- constant_eval_members_tac) >> strip_tac >>
      gvs[precompile_call_success_initial_state, return_def] >>
      drule constant_values_runtime_types >> strip_tac >>
      qpat_x_assum `exprs_runtime_typed _ _ _` mp_tac >>
      rewrite_tac[exprs_runtime_typed_def] >> strip_tac >>
      rename1 `LIST_REL value_has_type tvs vs` >>
      `get_tenv cx = type_env_all_modules mods` by simp[get_tenv_sources] >>
      `MAP (evaluate_type (get_tenv cx)) (MAP expr_type es) = MAP SOME tvs` by
        gvs[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP, artifact_env_def] >>
      `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
        gvs[well_formed_type_def, IS_SOME_EXISTS, artifact_env_def] >>
      drule_all constant_builtin_success_typed >> strip_tac >>
      gvs[expr_type_def, constant_result_shape_def, read_result_def, return_def,
          value_runtime_typed_def, eval_result_typed_def, artifact_env_def])
    >~ [`TypeBuiltin`] >- (
      rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
      qpat_x_assum `eval_expr _ (TypeBuiltin _ _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def, assert_def,
           return_def, raise_def, lift_sum_def] >> strip_tac >>
      gvs[sum_CASE_rator, AllCaseEqs(), raise_def, return_def, Once well_typed_expr_def] >>
      drule_at (Pat `eval_exprs _ _ _ = _`) constant_eval_exprs_result_typed >>
      disch_then (qspec_then `artifact_env artifact mods current_src` mp_tac) >>
      (impl_tac >- constant_eval_members_tac) >> strip_tac >>
      rename1 `well_formed_type _ ty` >>
      `(artifact_env artifact mods current_src).type_defs = get_tenv cx` by
        simp[artifact_env_def, get_tenv_sources] >>
      `?tv. evaluate_type (get_tenv cx) ty = SOME tv` by
        gvs[well_formed_type_def, IS_SOME_EXISTS] >>
      gvs[return_def] >>
      drule_all constant_type_builtin_success_typed >> strip_tac >>
      gvs[expr_type_def, constant_result_shape_def, read_result_def, return_def,
          value_runtime_typed_def, eval_result_typed_def])
  end
QED

Resume constant_eval_result_typed[ifexp]:
  markerLib.RESUME_TAC >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
  qpat_x_assum `eval_expr _ (IfExp _ _ _ _) _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, switch_BoolV_def] >> strip_tac >>
  gvs[bind_def, sum_CASE_rator, COND_RATOR, AllCaseEqs(), raise_def, Once well_typed_expr_def] >>
  rpt (first_x_assum drule_all >> strip_tac >> gvs[])
  >>~- ([`conditional_result cx chosen _ = (INL _,_)`],
    rename1 `conditional_result cx chosen _ = (INL _,_)` >>
    drule_all (Q.INST [`pv` |-> `chosen`] constant_conditional_result) >>
    gvs[constant_result_shape_def, expr_type_def, read_result_def, return_def,
        value_runtime_typed_def, eval_result_typed_def]) >>
  rename1 `~(expr_type arm = ty)` >>
  gvs[sum_CASE_rator, return_def, constant_result_shape_def, expr_type_def,
      read_result_def, value_runtime_typed_def, eval_result_typed_def] >>
  rename1 `value_has_type arm_tv result` >>
  qpat_x_assum `value_has_type arm_tv result` mp_tac >>
  qpat_x_assum `evaluate_type _ (expr_type arm) = SOME arm_tv` mp_tac >>
  qpat_x_assum `type_widens_to _ (expr_type arm) ty` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> metis_tac[type_widens_to_value_has_type]
QED
Finalise constant_eval_result_typed[local]

Theorem constant_eval_expr_read_typed:
  check_contract F cx.layouts cx.txn.target mods = SOME artifact /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am /\
  well_typed_expr (artifact_env artifact mods current_src) e /\ constant_expr mods e /\
  (do pv <- eval_expr cx e; read_result cx pv od) (initial_state am sc) = (INL v,st') ==>
  value_runtime_typed (artifact_env artifact mods current_src) (expr_type e) v
Proof
  strip_tac >> gvs[bind_def, sum_CASE_rator, AllCaseEqs()] >>
  drule_all constant_eval_result_typed >> strip_tac >> gvs[]
QED

Theorem constants_fold_module_constants_env:
  !mods imms src ts acc.
  !cenv cx am full artifact mode layouts addr.
    constants_fold_module mods imms src ts acc = SOME cenv /\
    check_contract mode (layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist)
      addr mods = SOME artifact /\
    ALOOKUP mods src = SOME full /\ EVERY (\tl. MEM tl full) ts /\
    ALOOKUP cx.sources cx.txn.target = SOME mods /\
    ALOOKUP am.immutables cx.txn.target = SOME imms /\
    deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am /\
    constant_fmap_declared_typed (type_env_all_modules mods) full acc ==>
    constants_env cx am cx.txn.target src ts acc = SOME cenv /\
    constant_fmap_declared_typed (type_env_all_modules mods) full cenv
Proof
  ho_match_mp_tac constants_fold_module_ind >>
  rw[constants_fold_module_def, constants_env_def, constants_env_trace_def] >>
  gvs[AllCaseEqs()]
  >>~- ([`constant_value mods (merge_constant_imms src acc imms) e = SOME v`],
    drule_all checked_constant_decl_typed >> strip_tac >>
    `contract_namespaces_ok F mods` by metis_tac[check_contract_runtime_namespaces] >>
    `deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods
       (merge_constants cx.txn.target src acc am)` by
      (irule merge_constants_preserves_constant_cells_typed >> metis_tac[]) >>
    `ALOOKUP (merge_constants cx.txn.target src acc am).immutables cx.txn.target =
       SOME (merge_constant_imms src acc imms)` by simp[merge_constants_immutables] >>
    `constant_machine_immutables
       (merge_constants cx.txn.target src acc am) cx.txn.target =
       merge_constant_imms src acc imms` by
      simp[constant_machine_immutables_def] >>
    drule_all (cj 1 constant_value_eval_expr_checked) >>
    disch_then (qspec_then `[FEMPTY]` strip_assume_tac) >>
    `value_has_type tv v` by gvs[value_runtime_typed_def, artifact_env_def] >>
    `constant_fmap_declared_typed (type_env_all_modules mods) full
       (acc |+ (id,(tv,v)))` by
      (irule constant_fmap_declared_typed_update >> metis_tac[]) >>
    first_x_assum (qspecl_then [`cx`,`am`] mp_tac) >>
    simp[] >> disch_then drule_all >> strip_tac >>
    simp[Once constants_env_trace_def, get_tenv_def, bind_def] >>
    Cases_on `constants_env_trace cx am cx.txn.target src ts (acc |+ (id,(tv,v)))` >>
    gvs[]) >>
  metis_tac[]
QED

(* TOP-LEVEL: when the checker's fold succeeds, so does deployment's, leaving
   the same immutables for the contract. *)
Theorem constants_fold_evaluate_module_constants:
  !rest imms am imms' cx artifact mode layouts addr.
    constants_fold mods imms rest = SOME imms' /\
    check_contract mode (layouts : ('checker_addr, ((num option # string), num) alist # ((num option # string), num) alist) alist)
      addr mods = SOME artifact /\
    EVERY (\m. MEM m mods) rest /\
    ALOOKUP cx.sources cx.txn.target = SOME mods /\
    ALOOKUP am.immutables cx.txn.target = SOME imms /\
    deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am ==>
    ?am_c.
      evaluate_module_constants cx am cx.txn.target rest = SOME am_c /\
      ALOOKUP am_c.immutables cx.txn.target = SOME imms' /\
      deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am_c
Proof
  Induct >- simp[constants_fold_def, evaluate_module_constants_def,
                evaluate_module_constants_trace_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  rw[constants_fold_def, evaluate_module_constants_def] >> gvs[AllCaseEqs()] >>
  `contract_namespaces_ok F mods` by metis_tac[check_contract_runtime_namespaces] >>
  `ALOOKUP mods h0 = SOME h1` by
    (irule ALOOKUP_ALL_DISTINCT_MEM >> gvs[contract_namespaces_ok_def]) >>
  `constants_env (set_current_module cx h0) am cx.txn.target h0 h1 FEMPTY = SOME cenv /\
   constant_fmap_declared_typed (type_env_all_modules mods) h1 cenv` by
    (drule constants_fold_module_constants_env >>
     disch_then (qspec_then `set_current_module cx h0` mp_tac) >>
     simp[set_current_module_def, EVERY_MEM] >> disch_then drule_all >> simp[]) >>
  `deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods
     (merge_constants cx.txn.target h0 cenv am)` by
    (irule merge_constants_preserves_constant_cells_typed >> metis_tac[]) >>
  `ALOOKUP (merge_constants cx.txn.target h0 cenv am).immutables cx.txn.target =
     SOME (merge_constant_imms h0 cenv imms)` by simp[merge_constants_immutables] >>
  simp[] >> first_x_assum drule_all >> strip_tac >>
  qexists `am_c` >> simp[] >>
  qpat_x_assum `constants_env _ _ _ _ _ _ = _` mp_tac >>
  qpat_x_assum `evaluate_module_constants _ _ _ _ = _` mp_tac >>
  simp[constants_env_def, evaluate_module_constants_def] >>
  Cases_on `constants_env_trace (set_current_module cx h0) am cx.txn.target h0 h1 FEMPTY` >>
  Cases_on `evaluate_module_constants_trace cx (merge_constants cx.txn.target h0 cenv am) cx.txn.target rest` >>
  simp[Once evaluate_module_constants_trace_def] >> rpt strip_tac >> gvs[]
QED

(* TOP-LEVEL: for a checked contract the deployment constants fold succeeds
   from the immutables load_contract installs, in any context whose contract
   code is mods. *)
Theorem check_contract_evaluate_all_constants:
  check_contract in_deploy layouts addr mods = SOME art /\
  initial_immutables (type_env_all_modules mods) mods = SOME imms /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  ALOOKUP am.immutables cx.txn.target = SOME imms ==>
  IS_SOME (evaluate_all_constants cx am cx.txn.target mods)
Proof
  strip_tac >>
  `contract_constants_ok mods` by
    (qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
     simp[check_contract_def] >> rw[]) >>
  gvs[contract_constants_ok_def, IS_SOME_EXISTS, evaluate_all_constants_def] >>
  `deployment_constant_cells_typed (type_env_all_modules mods) cx.txn.target mods am` by
    (rw[deployment_constant_cells_typed_def] >>
     drule_all checked_initial_immutables_constant_absent >> gvs[]) >>
  drule_at (Pat `check_contract _ _ _ _ = _`) constants_fold_evaluate_module_constants >>
  disch_then (qspec_then `constants_order mods` mp_tac) >>
  simp[EVERY_MEM, MEM_constants_order] >> disch_then drule_all >> metis_tac[]
QED

(* ===== Namespace preservation under module reordering ===== *)

Theorem type_env_for_module_other_source[local]:
  src <> src' ==>
  FLOOKUP (type_env_for_module src ts) (src',id) = NONE
Proof
  Induct_on `ts` >- simp[type_env_for_module_def] >>
  Cases_on `h` >> simp[type_env_for_module_def, FLOOKUP_UPDATE]
QED

Theorem FLOOKUP_type_env_all_modules:
  !mods src id.
  ALL_DISTINCT (MAP FST mods) ==>
  FLOOKUP (type_env_all_modules mods) (src,id) =
    case ALOOKUP mods src of
      NONE => NONE
    | SOME ts => FLOOKUP (type_env_for_module src ts) (src,id)
Proof
  Induct >- simp[type_env_all_modules_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> strip_tac >>
  Cases_on `h0 = src` >>
  gvs[type_env_all_modules_def, FLOOKUP_FUNION, GSYM ALOOKUP_NONE,
      type_env_for_module_other_source] >>
  CASE_TAC >> simp[]
QED

Theorem type_env_all_modules_PERM:
  PERM mods mods' /\ ALL_DISTINCT (MAP FST mods) ==>
  type_env_all_modules mods = type_env_all_modules mods'
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP FST mods')` by
    metis_tac[ALL_DISTINCT_PERM, PERM_MAP] >>
  `ALOOKUP mods = ALOOKUP mods'` by
    (drule_all alist_to_fmap_PERM >> strip_tac >>
     metis_tac[ALOOKUP_EQ_FLOOKUP]) >>
  simp[fmap_eq_flookup, FORALL_PROD, FLOOKUP_type_env_all_modules]
QED

Theorem type_env_all_modules_constants_order:
  ALL_DISTINCT (MAP FST mods) ==>
  type_env_all_modules (constants_order mods) = type_env_all_modules mods
Proof
  strip_tac >> irule EQ_SYM >> irule type_env_all_modules_PERM >>
  simp[] >> once_rewrite_tac[PERM_SYM] >> simp[PERM_constants_order]
QED

Theorem ALL_DISTINCT_contract_keys_constants_order[local]:
  ALL_DISTINCT (contract_keys f (constants_order mods)) <=>
  ALL_DISTINCT (contract_keys f mods)
Proof
  irule ALL_DISTINCT_PERM >> simp[contract_keys_def] >>
  irule PERM_FLAT >> irule PERM_MAP >> simp[PERM_constants_order]
QED

Theorem contract_namespaces_ok_constants_order:
  contract_namespaces_ok b (constants_order mods) <=> contract_namespaces_ok b mods
Proof
  `ALL_DISTINCT (MAP FST (constants_order mods)) <=> ALL_DISTINCT (MAP FST mods)` by (
    irule ALL_DISTINCT_PERM >> irule PERM_MAP >> simp[PERM_constants_order]) >>
  `IS_SOME (ALOOKUP (constants_order mods) NONE) <=>
    IS_SOME (ALOOKUP mods NONE)` by
    simp[IS_SOME_EQ_NOT_NONE, ALOOKUP_NONE, MEM_MAP, MEM_constants_order] >>
  Cases_on `ALL_DISTINCT (MAP FST mods)` >>
  simp[contract_namespaces_ok_def, ALL_DISTINCT_contract_keys_constants_order,
       type_env_all_modules_constants_order,
       MATCH_MP PERM_EVERY (SPEC_ALL PERM_constants_order)]
QED

Theorem constants_fold_module_reference_independence[local]:
  !mods ref src ts refacc.
    !out a b acc.
    constants_fold_module mods ref src ts refacc = SOME out /\
    (!vis e gb id ty init. MEM (VariableDecl vis (Constant e gb) id ty init) ts ==>
       constant_expr mods e) /\
    (!id. declared_constant mods src id ==>
       FLOOKUP (get_source_immutables src ref) id = NONE) /\
    FDOM refacc SUBSET FDOM acc /\
    (!s. s <> src /\ IS_SOME (ALOOKUP mods s) ==>
       get_source_immutables s a = get_source_immutables s b) ==>
    constants_fold_module mods a src ts acc =
    constants_fold_module mods b src ts acc
Proof
  ho_match_mp_tac constants_fold_module_ind >>
  rw[constants_fold_module_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [AllCaseEqs()]) >> gvs[] >>
  `constant_expr mods e` by metis_tac[] >>
  `constant_value mods (merge_constant_imms src acc a) e =
   constant_value mods (merge_constant_imms src acc b) e` by
    (irule (cj 1 constant_value_reference_congruence) >>
     reverse conj_tac >- simp[] >>
     qexistsl [`merge_constant_imms src refacc ref`,`v`] >> simp[] >>
     rpt gen_tac >> strip_tac >>
     rename1 `declared_constant mods s query` >>
     Cases_on `s = src` >>
     gvs[merge_constant_imms_def, get_source_immutables_set_same,
         get_source_immutables_set_other, FLOOKUP_FUNION]
     >- (Cases_on `FLOOKUP refacc query` >> gvs[] >>
         `query IN FDOM acc` by metis_tac[pred_setTheory.SUBSET_DEF, flookup_thm] >>
         Cases_on `FLOOKUP acc query` >> gvs[FLOOKUP_DEF]) >>
     `IS_SOME (ALOOKUP mods s)` by
       (gvs[declared_constant_def] >>
        Cases_on `ALOOKUP mods s` >> gvs[ALOOKUP_FAILS] >> metis_tac[]) >>
     simp[]) >>
  simp[] >> Cases_on `constant_value mods (merge_constant_imms src acc b) e` >>
  simp[] >> first_x_assum irule >> simp[] >>
  conj_tac >- metis_tac[] >>
  fs[pred_setTheory.SUBSET_DEF]
QED

Theorem constants_fold_module_reference[local]:
  !rest init final src ts.
    constants_fold mods init rest = SOME final /\
    ALL_DISTINCT (MAP FST rest) /\ MEM (src,ts) rest ==>
    ?ref out.
      constants_fold_module mods ref src ts FEMPTY = SOME out /\
      get_source_immutables src ref = get_source_immutables src init
Proof
  Induct >- simp[] >>
  gen_tac >> gen_tac >> gen_tac >> gen_tac >>
  Cases_on `h` >> rename1 `(headsrc,headts)` >>
  simp[constants_fold_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]
  >- metis_tac[] >>
  `headsrc <> src` by
    (strip_tac >> gvs[] >>
     fs[MEM_MAP, pairTheory.EXISTS_PROD] >> metis_tac[]) >>
  first_x_assum drule_all >> strip_tac >>
  qexistsl [`ref`,`out`] >>
  gvs[merge_constant_imms_def, get_source_immutables_set_other]
QED

(* For a checked contract, folding module src's constants does not read src's
   own immutables slot: a constant initializer names only declared constants
   (constant_expr), an earlier same-module constant is in acc, which
   merge_constant_imms puts over the slot, and a forward reference fails the
   contract_constants_ok fold.  Other modules' slots are read as given. *)
Theorem constants_fold_module_imms_independent:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  (!s. s <> src /\ IS_SOME (ALOOKUP mods s) ==>
       get_source_immutables s imms' = get_source_immutables s imms) ==>
  constants_fold_module mods imms' src ts FEMPTY =
  constants_fold_module mods imms src ts FEMPTY
Proof
  strip_tac >>
  `contract_constants_ok mods` by
    (qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
     simp[check_contract_def] >> rw[]) >>
  `contract_namespaces_ok F mods` by
    metis_tac[check_contract_runtime_namespaces] >>
  `ALL_DISTINCT (MAP FST (constants_order mods))` by
    (fs[contract_namespaces_ok_def] >>
     metis_tac[ALL_DISTINCT_PERM, PERM_MAP, PERM_constants_order]) >>
  `MEM (src,ts) (constants_order mods)` by
    metis_tac[MEM_constants_order, ALOOKUP_MEM] >>
  Cases_on `initial_immutables (type_env_all_modules mods) mods` >>
  gvs[contract_constants_ok_def, IS_SOME_EXISTS] >>
  drule_all constants_fold_module_reference >> strip_tac >>
  irule constants_fold_module_reference_independence >>
  conj_tac >- gvs[IS_SOME_EXISTS] >>
  conj_tac >- metis_tac[checked_constant_decl_typed] >>
  qexistsl [`out`,`ref`,`FEMPTY`] >> simp[] >>
  rpt strip_tac >>
  gvs[declared_constant_def] >>
  drule_all checked_initial_immutables_constant_absent >> simp[]
QED
