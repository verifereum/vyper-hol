Theory vyperPlaceResultTyping
Ancestors
  list option pair finite_map vyperState vyperTyping vyperTypeExprResult
  vyperPlaceTyping vyperPlaceInvariants vyperTypeInvariants
  vyperTypeStatePreservation vyperPlaceStatePreservation vyperInterpreter vyperArray
  vyperScopePreservation vyperPlaceFrames vyperStatePreservation vyperTypeEnv
  vyperTypeValues vyperTypeSystem vyperTypeExprSoundness
  vyperCallOutcomeFrame vyperCallOutcome[ignore_grammar]
  vyperTypeCallStackSoundness vyperTypeCallGraph vyperTypeCallGraphSoundness
  vyperTypeStmtResult vyperCreateFrame vyperEvalExprPreservesScopesDom
Libs
  wordsLib

Theorem evaluate_subscripts_typed_leaf_path:
  !path tv a v.
    value_has_type tv a /\ well_formed_type_value tv /\
    evaluate_subscripts tv a path = INL v /\ leaf_type tv path <> NoneTV ==>
    subscripts_type tv path = SOME (leaf_type tv path)
Proof
  `!path tv ptv. subscripts_type tv path = SOME ptv ==> leaf_type tv path = ptv`
    suffices_by metis_tac[evaluate_subscripts_declared_type_exists] >>
  Induct >> simp[subscripts_type_def, leaf_type_def] >>
  gen_tac >> Cases_on `h`
  >- (rename1 `ValueSubscript key` >> Cases_on `key` >> Cases >>
      simp[subscript_type_def, leaf_type_def, AllCaseEqs()] >> metis_tac[]) >>
  Cases >> simp[subscript_type_def, leaf_type_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem eval_result_typed_place[simp]:
  eval_result_typed (env,cx,st) (PlaceR p) (Type ty) <=>
  ?tv. evaluate_type env.type_defs ty = SOME tv /\ runtime_place_typed cx st p tv
Proof
  simp[eval_result_typed_def]
QED

Theorem eval_result_typed_place_not_mapping[simp]:
  ~eval_result_typed (env,cx,st) (PlaceR p) (HashMapT kt vt)
Proof
  simp[eval_result_typed_def]
QED

Theorem eval_result_typed_value[simp]:
  eval_result_typed (env,cx,st) (Value v) (Type ty) <=>
  ?tv. evaluate_type env.type_defs ty = SOME tv /\ value_has_type tv v
Proof
  simp[eval_result_typed_def]
QED

Theorem eval_result_typed_mapping[simp]:
  eval_result_typed (env,cx,st) (HashMapRef tr slot kt vt) (HashMapT kt' vt') <=>
  kt = kt' /\ vt = vt'
Proof
  simp[eval_result_typed_def]
QED

(* Proof-only alias: all declared paths, including tuple indices. *)
Definition memory_eval_path_def:
  memory_eval_path tv path <=> ?ptv. subscripts_type tv path = SOME ptv
End

Theorem evaluate_subscripts_append:
  !path tv ptv a v suffix.
    subscripts_type tv path = SOME ptv /\
    evaluate_subscripts tv a path = INL v ==>
    evaluate_subscripts tv a (path ++ suffix) =
    evaluate_subscripts ptv v suffix
Proof
  Induct >> simp[subscripts_type_def, evaluate_subscripts_def] >>
  rpt gen_tac >> strip_tac >>
  gvs[subscripts_type_def, AllCaseEqs()] >>
  drule evaluate_subscripts_cons_typed >>
  disch_then (fn th =>
    qspecl_then [`path`,`a`] assume_tac th >>
    qspecl_then [`path ++ suffix`,`a`] assume_tac th) >>
  Cases_on `evaluate_subscripts tv a [h]` >> gvs[] >>
  first_x_assum drule_all >> simp[]
QED

Theorem subscripts_type_append:
  !prefix tv ptv rest.
    subscripts_type tv prefix = SOME ptv ==>
    subscripts_type tv (prefix ++ rest) = subscripts_type ptv rest
Proof
  Induct >> simp[subscripts_type_def] >> rpt strip_tac >>
  gvs[subscripts_type_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem memory_eval_path_append:
  !prefix tv rest ptv.
    subscripts_type tv prefix = SOME ptv ==>
    (memory_eval_path tv (prefix ++ rest) <=>
     memory_eval_path tv prefix /\ memory_eval_path ptv rest)
Proof
  rpt strip_tac >> simp[memory_eval_path_def] >>
  drule subscripts_type_append >> simp[]
QED

(* Typechecks the actual twelve predicate slots without changing soundness. *)
Theorem array_set_result_shape:
  array_set_index tv av i child = INL result ==> ?av'. result = ArrayV av'
Proof
  Cases_on `av` >> simp[vyperValueOperationTheory.array_set_index_def,
    AllCaseEqs()] >> rpt strip_tac >> gvs[]
QED

Theorem selected_snapshot_pop_typed:
  well_formed_type_value htv /\ value_has_type htv snapshot /\
  evaluate_subscripts htv snapshot suffix = INL arr /\
  pop_element arr = INL shortened /\
  assign_subscripts htv snapshot suffix (Replace shortened) = INL updated ==>
  value_has_type htv updated
Proof
  rpt strip_tac >> drule_all vyperLookupTheory.assign_subscripts_pop_replace >> strip_tac >>
  irule vyperAssignPreservesTypeTheory.assign_subscripts_preserves_type >>
  simp[] >> qexistsl_tac [`snapshot`,`PopOp`,`suffix`] >> simp[]
QED

Definition entry_pop_trace_def:
  (entry_pop_trace entry [] final <=> final = entry) /\
  (entry_pop_trace entry ((source,popPath)::events) final <=>
    source = entry /\ ?next. entry_pop_step entry popPath next /\
      entry_pop_trace next events final)
End

Definition entry_pop_event_valid_def:
  entry_pop_event_valid (entry,popPath) <=>
    value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
    ?etv n arr.
      subscripts_type entry.type popPath = SOME (ArrayTV etv (Dynamic n)) /\
      evaluate_subscripts entry.type entry.value popPath = INL arr /\
      value_has_type (ArrayTV etv (Dynamic n)) arr
End

Definition entry_pop_trace_valid_def:
  entry_pop_trace_valid events <=> EVERY entry_pop_event_valid events
End

Theorem entry_pop_trace_empty[simp]:
  entry_pop_trace entry [] final <=> final = entry
Proof
  simp[entry_pop_trace_def]
QED

Theorem entry_pop_trace_valid_empty[simp]:
  entry_pop_trace_valid []
Proof
  simp[entry_pop_trace_valid_def]
QED

Theorem entry_pop_trace_valid_append[simp]:
  entry_pop_trace_valid (xs ++ ys) <=>
  entry_pop_trace_valid xs /\ entry_pop_trace_valid ys
Proof
  simp[entry_pop_trace_valid_def, EVERY_APPEND]
QED

Theorem entry_pop_trace_metadata:
  !events entry final. entry_pop_trace entry events final ==>
  final.type = entry.type /\ final.assignable = entry.assignable
Proof
  Induct >- simp[entry_pop_trace_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[entry_pop_trace_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[entry_pop_step_metadata]
QED

Theorem entry_pop_trace_valid_cons[simp]:
  entry_pop_trace_valid ((entry,path)::events) <=>
  entry_pop_event_valid (entry,path) /\ entry_pop_trace_valid events
Proof
  simp[entry_pop_trace_valid_def]
QED

Definition entry_events_def:
  (entry_events id [] = []) /\
  (entry_events id ((name,ev)::events) =
    if name = id then ev :: entry_events id events
    else entry_events id events)
End

Theorem scope_pop_step_lookup:
  scope_pop_step sc (id,(source,path)) sc' ==>
  lookup_scopes id sc = SOME source /\
  ?next. lookup_scopes id sc' = SOME next /\ entry_pop_step source path next
Proof
  simp[scope_pop_step_def] >> rpt strip_tac >> gvs[] >>
  drule vyperLookupTheory.find_containing_scope_lookup >> strip_tac >>
  drule vyperLookupTheory.find_containing_scope_pre_none >> strip_tac >>
  qexists_tac `next` >>
  rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  simp[vyperLookupTheory.lookup_scopes_update]
QED

Theorem scope_pop_step_lookup_other:
  scope_pop_step sc (name,(source,path)) sc' /\ name <> id ==>
  lookup_scopes id sc' = lookup_scopes id sc
Proof
  simp[scope_pop_step_def] >> rpt strip_tac >> gvs[] >>
  drule vyperLookupTheory.find_containing_scope_structure >> strip_tac >>
  gvs[] >> rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  simp[vyperLookupTheory.lookup_scopes_update_other]
QED

Theorem scope_pop_trace_lookup:
  !events sc final id entry.
    scope_pop_trace sc events final /\ lookup_scopes id sc = SOME entry ==>
    ?entry'. lookup_scopes id final = SOME entry' /\
      entry_pop_trace entry (entry_events id events) entry'
Proof
  Induct >- simp[scope_pop_trace_def, entry_events_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[scope_pop_trace_def] >> rpt strip_tac >>
  Cases_on `h0 = id`
  >- (gvs[entry_events_def] >> drule scope_pop_step_lookup >> strip_tac >>
      gvs[] >> first_x_assum drule >> disch_then drule >> strip_tac >>
      qexists_tac `entry'` >> simp[entry_pop_trace_def] >> metis_tac[]) >>
  simp[entry_events_def] >>
  drule_all scope_pop_step_lookup_other >> strip_tac >>
  first_x_assum irule >> metis_tac[]
QED

Theorem pop_memory_read_typed_trace:
  state_well_typed st /\
  (!entry arr. lookup_scopes id st.scopes = SOME entry /\
     evaluate_subscripts entry.type entry.value path = INL arr ==>
     ?etv n. subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic n)) /\
       value_has_type (ArrayTV etv (Dynamic n)) arr) /\
  pop_place cx (MemoryPlace id path) st = (res,st') ==>
  ?events. scope_pop_trace st.scopes events st'.scopes /\
    EVERY (\ev. entry_pop_event_valid (SND ev)) events
Proof
  rpt strip_tac >> drule pop_memory_scope_trace_events >> strip_tac
  >- (qexists_tac `[]` >> gvs[]) >>
  drule vyperLookupTheory.find_containing_scope_lookup >> strip_tac >>
  `value_has_type source.type source.value /\ well_formed_type_value source.type` by
    (irule vyperTypeEnvTheory.scope_well_typed_lookup_scopes >>
     goal_assum drule >> gvs[state_well_typed_def]) >>
  qexists_tac `[(id,(source,path))]` >>
  simp[entry_pop_event_valid_def] >> metis_tac[]
QED

Theorem entry_events_valid:
  !events id. EVERY (\ev. entry_pop_event_valid (SND ev)) events ==>
    entry_pop_trace_valid (entry_events id events)
Proof
  Induct >> simp[entry_events_def, entry_pop_trace_valid_def] >>
  qx_gen_tac `h` >> PairCases_on `h` >>
  simp[entry_events_def, entry_pop_trace_valid_def] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  metis_tac[entry_pop_trace_valid_def]
QED

Theorem typed_scope_trace_append:
  scope_pop_trace sc xs middle /\
  EVERY (\ev. entry_pop_event_valid (SND ev)) xs /\
  scope_pop_trace middle ys final /\
  EVERY (\ev. entry_pop_event_valid (SND ev)) ys ==>
  scope_pop_trace sc (xs ++ ys) final /\
  EVERY (\ev. entry_pop_event_valid (SND ev)) (xs ++ ys)
Proof
  metis_tac[scope_pop_trace_append, EVERY_APPEND]
QED

(* Delayed global roots are typed without loading their contents. *)
Theorem lookup_global_toplevel_ready:
  FLOOKUP env.toplevel_vtypes (src,id) = SOME vt /\
  env_consistent env cx st ==>
  ?pv observations. lookup_global cx src id st =
         (INL pv,st with storage_trace := observations) /\
       eval_result_typed (env,cx,st) pv vt
Proof
  strip_tac >> Cases_on `vt`
  >- (Cases_on `FLOOKUP env.bare_globals (src,id)`
      >- (drule_all env_consistent_toplevel_storage_static >> strip_tac >>
          gvs[IS_SOME_EXISTS] >>
          `env.type_defs = get_tenv cx` by
            gvs[env_consistent_def, env_context_consistent_def] >>
          simp[lookup_global_def, ignore_bind_def, record_storage_event_def, bind_def, lift_option_type_def,
               return_def, runtime_place_typed_storage] >>
          qexists_tac `st.storage_trace ++ [StorageRoot is_transient x' x]` >>
          simp[] >> irule evaluate_type_well_formed_type_value >>
          goal_assum drule >>
          gvs[env_consistent_def, env_context_consistent_def,
              well_formed_vtype_def] >> metis_tac[]) >>
      drule_all env_consistent_bare_global_find_NONE >> strip_tac >> gvs[] >>
      `?imms root a. get_immutables cx src st = (INL imms,st) /\
         FLOOKUP imms id = SOME (root,a) /\
         evaluate_type env.type_defs t = SOME root` by
        (`env.type_defs = get_tenv cx` by
           gvs[env_consistent_def, env_context_consistent_def] >>
         qpat_x_assum `env_consistent _ _ _` mp_tac >>
         simp[NoAsms, env_consistent_def, env_immutables_consistent_def,
              IS_SOME_EXISTS] >> strip_tac >>
         qpat_x_assum `!src id ty. _ ==> ?v. _` drule >> strip_tac >>
         PairCases_on `x` >>
         qpat_x_assum `!src id ty tv v. _ ==> _` drule_all >> strip_tac >>
         Cases_on `ALOOKUP st.immutables cx.txn.target` >>
         gvs[get_source_immutables_def, get_immutables_def,
             get_address_immutables_def, bind_def, return_def,
             lift_option_type_def] >>
         metis_tac[]) >>
      `well_formed_type_value root` by
        (irule evaluate_type_well_formed_type_value >> goal_assum drule >>
         gvs[env_consistent_def, env_context_consistent_def,
             well_formed_vtype_def] >> metis_tac[]) >>
      qexists_tac `PlaceR (ImmutablePlace src id [])` >>
      simp[lookup_global_def, ignore_bind_def, record_storage_event_def, bind_def, lift_option_type_def,
           return_def, runtime_place_typed_immutable, subscripts_type_def] >>
      qexists_tac `st.storage_trace` >> simp[]) >>
  drule_all env_consistent_toplevel_hashmap_static >> strip_tac >>
  gvs[IS_SOME_EXISTS] >>
  simp[lookup_global_def, ignore_bind_def, record_storage_event_def, bind_def, lift_option_type_def,
       return_def, eval_result_typed_def] >>
  qexists_tac `st.storage_trace` >> simp[]
QED

Theorem type_place_target_global_lookup:
  type_place_target env (TopLevelNameTarget (src,id)) = SOME vt /\
  env_consistent env cx st ==>
  FLOOKUP env.toplevel_vtypes (src,id) = SOME vt
Proof
  simp[type_place_target_TopLevelNameTarget] >> rpt strip_tac >> gvs[] >>
  gvs[env_consistent_def, env_context_consistent_def] >>
  qpat_x_assum `!src id ty. FLOOKUP env.bare_global_assignable _ = _ ==> _`
    drule >> strip_tac >> simp[]
QED

Theorem lookup_global_target_no_type_error:
  type_place_target env (TopLevelNameTarget (src,id)) = SOME vt /\
  env_consistent env cx st /\
  lookup_global cx src id st = (res,st') ==>
  no_type_error_result res
Proof
  strip_tac >> drule_all type_place_target_global_lookup >> strip_tac >>
  drule_all lookup_global_toplevel_ready >> strip_tac >>
  gvs[no_type_error_result_def]
QED

Theorem runtime_place_typed_storage_trace[simp]:
  runtime_place_typed cx (st with storage_trace := observations) p tv <=>
  runtime_place_typed cx st p tv
Proof
  Cases_on `p` >>
  simp[runtime_place_typed_storage, runtime_place_typed_memory,
       runtime_place_typed_immutable] >>
  simp[get_immutables_def, get_address_immutables_def, bind_def,
       lift_option_type_def, return_def, raise_def, AllCaseEqs()] >>
  Cases_on `ALOOKUP st.immutables cx.txn.target` >> simp[return_def, raise_def]
QED

Theorem eval_result_typed_storage_trace[simp]:
  eval_result_typed (env,cx,st with storage_trace := observations) pv vt <=>
  eval_result_typed (env,cx,st) pv vt
Proof
  Cases_on `vt` >> Cases_on `pv` >> simp[eval_result_typed_def]
QED

Theorem lookup_global_target_success_typed:
  type_place_target env (TopLevelNameTarget (src,id)) = SOME vt /\
  env_consistent env cx st /\
  lookup_global cx src id st = (INL pv,st') ==>
  eval_result_typed (env,cx,st') pv vt
Proof
  strip_tac >> drule_all type_place_target_global_lookup >> strip_tac >>
  drule_all lookup_global_toplevel_ready >> strip_tac >> gvs[]
QED

Theorem type_place_expr_global_lookup:
  type_place_expr env (TopLevelName ann (src,id)) = SOME vt ==>
  FLOOKUP env.toplevel_vtypes (src,id) = SOME vt
Proof
  simp[well_typed_expr_def, vtype_annotation_ok_def, AllCaseEqs()] >>
  rpt strip_tac >> simp[]
QED

Theorem lookup_global_expr_no_type_error:
  type_place_expr env (TopLevelName ann (src,id)) = SOME vt /\
  env_consistent env cx st /\
  lookup_global cx src id st = (res,st') ==>
  no_type_error_result res
Proof
  strip_tac >> drule type_place_expr_global_lookup >> strip_tac >>
  drule_all lookup_global_toplevel_ready >> strip_tac >>
  gvs[no_type_error_result_def]
QED

Theorem lookup_global_expr_success_typed:
  type_place_expr env (TopLevelName ann (src,id)) = SOME vt /\
  env_consistent env cx st /\
  lookup_global cx src id st = (INL pv,st') ==>
  eval_result_typed (env,cx,st') pv vt
Proof
  strip_tac >> drule type_place_expr_global_lookup >> strip_tac >>
  drule_all lookup_global_toplevel_ready >> strip_tac >> gvs[]
QED

Theorem well_typed_global_place_type:
  well_typed_expr env (TopLevelName ann (src,id)) /\
  env_consistent env cx st ==>
  type_place_expr env (TopLevelName ann (src,id)) = SOME (Type ann)
Proof
  simp[Once well_typed_expr_def] >> strip_tac >>
  TRY (drule_all env_consistent_bare_global_find_NONE >> strip_tac) >>
  simp[well_typed_expr_def, vtype_annotation_ok_def]
QED

Theorem lookup_global_ordinary_success_typed:
  well_typed_expr env (TopLevelName ann (src,id)) /\
  env_consistent env cx st /\
  lookup_global cx src id st = (INL pv,st') ==>
  eval_result_typed (env,cx,st') pv (Type ann)
Proof
  strip_tac >> drule_all well_typed_global_place_type >> strip_tac >>
  drule_all lookup_global_expr_success_typed >> simp[]
QED

(* Targets can only produce a location or an unresolved mapping, never an
   ordinary expression value.  This operational fact is independent of typing. *)
Theorem lookup_global_result_shape:
  lookup_global cx src id st = (INL pv,st') ==>
  (?p. pv = PlaceR p) \/
  (?tr slot kt vt. pv = HashMapRef tr slot kt vt)
Proof
  simp[lookup_global_def, ignore_bind_def, record_storage_event_def, bind_def, lift_option_type_def,
       return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[vyperMiscTheory.option_CASE_rator, vyperMiscTheory.prod_CASE_rator, var_decl_info_CASE_rator,
      bind_def, lift_option_type_def, return_def, raise_def, AllCaseEqs()]
QED

Theorem extend_place_result_shape:
  extend_place cx pv sb st = (INL out,st') ==>
  (?p. out = PlaceR p) \/
  (?tr slot kt vt. out = HashMapRef tr slot kt vt)
Proof
  Cases_on `pv` >> Cases_on `sb` >>
  simp[oneline extend_place_def, ignore_bind_def, record_storage_event_def, bind_def, ignore_bind_def,
       lift_option_type_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[bind_def, return_def, raise_def, lift_sum_def,
      value_type_CASE_rator, place_CASE_rator, vyperMiscTheory.sum_CASE_rator,
      vyperMiscTheory.option_CASE_rator, AllCaseEqs()]
QED

Theorem eval_base_place_result_shape:
  !bt st pv st'. eval_base_place cx bt st = (INL pv,st') ==>
  (?p. pv = PlaceR p) \/
  (?tr slot kt vt. pv = HashMapRef tr slot kt vt)
Proof
  Cases >> rpt gen_tac >>
  simp[Once eval_base_place_eqs, bind_def, get_scopes_def, lift_option_type_def,
       ignore_bind_def, type_check_def, assert_def, check_def,
       return_def, raise_def, vyperMiscTheory.prod_CASE_rator, AllCaseEqs()] >>
  rpt strip_tac >>
  gvs[bind_def, ignore_bind_def, type_check_def, assert_def, check_def,
      return_def, raise_def, AllCaseEqs()] >>
  all_tac >~ [`eval_base_place cx (TopLevelNameTarget pair) st = _`]
  >- (PairCases_on `pair` >> gvs[Once eval_base_place_eqs] >>
      metis_tac[lookup_global_result_shape]) >>
  metis_tac[extend_place_result_shape]
QED

Theorem extend_place_place_success_shape:
  extend_place cx (PlaceR p) sb st = (INL out,st') ==>
  ?q. out = PlaceR q
Proof
  Cases_on `p` >>
  simp[extend_place_def, ignore_bind_def, record_storage_event_def, bind_def, ignore_bind_def, return_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem attribute_type_runtime_step:
  attribute_type tenv ty id = SOME field_ty /\
  evaluate_type tenv ty = SOME tv ==>
  ?field_tv. evaluate_type tenv field_ty = SOME field_tv /\
             subscript_type tv (AttrSubscript id) = SOME field_tv
Proof
  strip_tac >>
  `?fields. tv = StructTV fields` by
    (Cases_on `ty` >> gvs[attribute_type_def,
      vyperValueTheory.evaluate_type_def, AllCaseEqs()]) >>
  gvs[] >> drule_all attribute_type_evaluates >>
  simp[subscript_type_def]
QED

Theorem extend_place_attribute_success_typed:
  eval_result_typed (env,cx,st) (PlaceR p) (Type ty) /\
  attribute_type env.type_defs ty id = SOME field_ty /\
  extend_place cx (PlaceR p) (AttrSubscript id) st = (INL out,st') ==>
  eval_result_typed (env,cx,st') out (Type field_ty)
Proof
  simp[eval_result_typed_place] >> rpt strip_tac >>
  drule_all attribute_type_runtime_step >> strip_tac >>
  drule extend_place_place_success_shape >> strip_tac >> gvs[] >>
  simp[eval_result_typed_place] >>
  drule_all extend_place_typed >> simp[]
QED

Theorem subscript_type_value_shape[local]:
  subscript_type tv (ValueSubscript x) = SOME etv /\ value_has_type tv a ==>
  ?i av. x = IntV i /\ a = ArrayV av /\
    ((?bd. tv = ArrayTV etv bd) \/ (?tvs. tv = TupleTV tvs))
Proof
  Cases_on `tv` >> Cases_on `x` >> simp[subscript_type_def] >>
  rpt strip_tac >> Cases_on `a` >> gvs[value_has_type_inv]
QED

Theorem subscript_type_attribute_shape[local]:
  subscript_type tv (AttrSubscript id) = SOME etv /\ value_has_type tv a ==>
  ?fields vals v. tv = StructTV fields /\ a = StructV vals /\
    ALOOKUP fields id = SOME etv /\ ALOOKUP vals id = SOME v /\
    value_has_type etv v
Proof
  Cases_on `tv` >> simp[subscript_type_def] >> rpt strip_tac >>
  Cases_on `a` >> gvs[value_has_type_inv] >>
  TRY (rename1 `value_has_type (StructTV _) (ArrayV av)` >>
       Cases_on `av` >> gvs[value_has_type_inv] >> NO_TAC) >>
  `?v. ALOOKUP l' id = SOME v` by
    (Cases_on `ALOOKUP l' id` >> gvs[] >>
     drule_all struct_has_type_alookup_none >> simp[]) >>
  drule_all vyperAssignPreservesTypeTheory.struct_field_has_type >>
  strip_tac >> gvs[]
QED

Theorem evaluate_subscripts_typed_error:
  !path tv mtv a ptv err.
  (mtv = tv \/ mtv = NoneTV) /\
  value_has_type tv a /\ well_formed_type_value tv /\
  subscripts_type tv path = SOME ptv /\
  evaluate_subscripts mtv a path = INR err ==>
  !msg. err <> TypeError msg
Proof
  Induct >> simp[evaluate_subscripts_def, subscripts_type_def] >>
  gen_tac >> Cases_on `h`
  >- (rpt gen_tac >> strip_tac >>
      gvs[subscripts_type_def, AllCaseEqs()] >>
      drule_all subscript_type_value_shape >> strip_tac >>
      gvs[evaluate_subscripts_def, AllCaseEqs()] >>
      `well_formed_type_value etv` by metis_tac[subscript_type_well_formed] >>
      `value_has_type etv v'` by metis_tac[array_index_type_metadata] >>
      first_x_assum irule >> goal_assum (drule_at Any) >>
      goal_assum (drule_at Any) >> gvs[subscript_type_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  gvs[subscripts_type_def, AllCaseEqs()] >>
  drule_all subscript_type_attribute_shape >> strip_tac >>
  gvs[evaluate_subscripts_def, AllCaseEqs()] >>
  `well_formed_type_value etv` by metis_tac[subscript_type_well_formed] >>
  first_x_assum irule >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem read_place_typed_error:
  state_well_typed st /\ runtime_place_typed cx st p tv /\
  read_place cx p st = (INR err,st') ==>
  !msg. err <> Error (TypeError msg)
Proof
  Cases_on `p`
  >- (simp[read_place_def] >> rpt strip_tac >>
      drule read_storage_slot_error >> strip_tac >> gvs[])
  >- (simp[runtime_place_typed_memory] >> rpt strip_tac >>
      gvs[read_place_def, bind_def, get_scopes_def, lift_option_type_def,
          lift_sum_def, vyperMiscTheory.sum_CASE_rator,
          return_def, raise_def, AllCaseEqs()] >>
      `value_has_type entry.type entry.value /\ well_formed_type_value entry.type` by
        metis_tac[state_well_typed_def, lookup_scopes_well_typed_value_has_type,
                  lookup_scopes_well_typed_type] >>
      drule_at (Pat `evaluate_subscripts _ _ _ = _`) evaluate_subscripts_typed_error >>
      simp[] >> metis_tac[]) >>
  simp[runtime_place_typed_immutable] >> rpt strip_tac >>
  gvs[read_place_def, bind_def, lift_option_type_def, lift_sum_def,
      vyperMiscTheory.sum_CASE_rator, return_def, raise_def, AllCaseEqs()] >>
  drule_all get_immutables_success_typed >> strip_tac >>
  drule_at (Pat `evaluate_subscripts _ _ _ = _`) evaluate_subscripts_typed_error >>
  simp[] >> metis_tac[]
QED

Theorem read_nonmemory_place_success_type:
  (!id path. p <> MemoryPlace id path) /\ state_well_typed st /\
  runtime_place_typed cx st p tv /\ read_place cx p st = (INL v,st') ==>
  value_has_type tv v
Proof
  Cases_on `p`
  >- (simp[runtime_place_typed_storage, read_place_def] >>
      metis_tac[read_storage_slot_success_type])
  >- simp[] >>
  rw[runtime_place_typed_immutable, read_place_def, bind_def,
     lift_option_type_def, lift_sum_def, return_def, raise_def,
     vyperMiscTheory.sum_CASE_rator, AllCaseEqs()] >>
  gvs[return_def] >> drule_all get_immutables_success_typed >> strip_tac >>
  irule evaluate_subscripts_type >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >> simp[] >> goal_assum (drule_at Any) >> simp[]
QED

Theorem read_place_live_typed:
  state_well_typed st /\ runtime_place_typed cx st p tv /\
  read_place cx p st = (res,st') ==>
  st' = st /\ no_type_error_result res /\
  (case res of INL v => value_has_type tv v | INR _ => T)
Proof
  rpt strip_tac
  >- metis_tac[read_place_preserves_state]
  >- (Cases_on `res` >> simp[no_type_error_result_def] >>
      metis_tac[read_place_typed_error]) >>
  Cases_on `res` >> simp[] >>
  Cases_on `p`
  >- metis_tac[read_nonmemory_place_success_type, place_distinct]
  >- (rename1 `read_place cx (MemoryPlace id path) st = _` >>
      gvs[runtime_place_typed_memory, read_place_def, get_scopes_def,
          bind_def, lift_option_type_def, lift_sum_def, return_def, raise_def,
          AllCaseEqs()] >>
      `value_has_type entry.type entry.value /\ well_formed_type_value entry.type` by
        metis_tac[state_well_typed_def, lookup_scopes_well_typed_value_has_type,
                  lookup_scopes_well_typed_type] >>
      Cases_on `evaluate_subscripts entry.type entry.value path` >>
      gvs[return_def, raise_def] >>
      drule_all evaluate_subscripts_type >> simp[]) >>
  metis_tac[read_nonmemory_place_success_type, place_distinct]
QED

Theorem typed_scope_trace_memory_read:
  scope_pop_trace st.scopes events st'.scopes /\
  EVERY (\ev. entry_pop_event_valid (SND ev)) events /\
  state_well_typed st' /\ lookup_scopes id st.scopes = SOME entry /\
  subscripts_type entry.type path = SOME tv /\
  lookup_scopes id st'.scopes = SOME entry' /\
  evaluate_subscripts entry'.type entry'.value path = INL v ==>
  read_place cx (MemoryPlace id path) st' = (INL v,st') /\
  value_has_type tv v
Proof
  rpt strip_tac >> drule_all scope_pop_trace_lookup >> strip_tac >> gvs[] >>
  drule entry_pop_trace_metadata >> strip_tac >> gvs[] >>
  simp[read_place_def, get_scopes_def, bind_def, lift_option_type_def,
       lift_sum_def, return_def] >>
  `value_has_type entry'.type entry'.value /\ well_formed_type_value entry'.type` by
    (irule scope_well_typed_lookup_scopes >> goal_assum drule >>
     gvs[state_well_typed_def]) >>
  metis_tac[evaluate_subscripts_type]
QED

Theorem memory_dynamic_array_authoritative_read:
  state_well_typed st /\
  runtime_place_typed cx st (MemoryPlace id path) (ArrayTV etv (Dynamic n)) /\
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL arr ==>
  subscripts_type entry.type path = SOME (ArrayTV etv (Dynamic n)) /\
  value_has_type (ArrayTV etv (Dynamic n)) arr
Proof
  simp[runtime_place_typed_memory] >> rpt strip_tac >> gvs[] >>
  `value_has_type entry.type entry.value /\ well_formed_type_value entry.type` by
    metis_tac[state_well_typed_def, lookup_scopes_well_typed_value_has_type,
              lookup_scopes_well_typed_type] >>
  metis_tac[evaluate_subscripts_type]
QED

Theorem struct_field_slot_exists:
  !fields id tv. ALOOKUP fields id = SOME tv ==>
  ?off. struct_field_slot fields id = SOME (off,tv)
Proof
  Induct >> simp[struct_field_slot_def] >> Cases_on `h` >>
  rpt gen_tac >> simp[struct_field_slot_def] >>
  Cases_on `q = id` >> simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >> simp[]
QED

Theorem extend_storage_place_attribute_ready:
  subscript_type tv (AttrSubscript id) = SOME etv ==>
  ?p. extend_storage_place cx tr slot tv (AttrSubscript id) st = (INL p,st)
Proof
  Cases_on `tv` >> simp[subscript_type_def] >> strip_tac >>
  drule struct_field_slot_exists >> strip_tac >>
  simp[extend_storage_place_def, bind_def, lift_option_type_def, return_def]
QED

Theorem evaluate_subscripts_attribute_ready:
  value_has_type tv v /\ subscript_type tv (AttrSubscript id) = SOME etv ==>
  ?w. evaluate_subscripts tv v [AttrSubscript id] = INL w
Proof
  strip_tac >> drule_all subscript_type_attribute_shape >> strip_tac >>
  gvs[evaluate_subscripts_def]
QED

(* C4.1.2.7: complete public-boundary witness, no operational changes. *)
Definition sparse_public_cx_def:
  sparse_public_cx = empty_evaluation_context with stk := [(NONE,"f")]
End
Definition sparse_public_env_def:
  sparse_public_env = <|
    current_src := NONE;
    var_types := FEMPTY |+ ("x",TupleT [ArrayT (BaseT BoolT) (Fixed 1)])
                        |+ ("y",BaseT BoolT);
    var_assignable := FEMPTY |+ ("y",T);
    bare_globals := FEMPTY; bare_global_assignable := FEMPTY;
    toplevel_vtypes := FEMPTY; type_defs := FEMPTY;
    fn_sigs := FEMPTY; flag_members := FEMPTY |>
End

Definition sparse_public_state_def:
  sparse_public_state = empty_state with scopes :=
    [FEMPTY |+ ("x",<| type := TupleTV [ArrayTV (BaseTV BoolT) (Fixed 1)];
      value := ArrayV (TupleV [ArrayV (SArrayV [])]); assignable := T |> )
    |+ ("y",<| type := BaseTV BoolT; value := BoolV F;
                assignable := T |>)]
End

Definition sparse_public_stmt_def:
  sparse_public_stmt = Assign (BaseTarget (NameTarget "y"))
    (Subscript (BaseT BoolT)
      (Subscript (ArrayT (BaseT BoolT) (Fixed 1))
        (Name (TupleT [ArrayT (BaseT BoolT) (Fixed 1)]) "x")
        (Literal (BaseT (UintT 256)) (IntL 0)))
      (Literal (BaseT (UintT 256)) (IntL 0)))
End

Theorem sparse_public_source_typing:
  type_stmt sparse_public_env NoneT sparse_public_stmt = SOME sparse_public_env
Proof
  EVAL_TAC >> simp[]
QED

Theorem sparse_public_env_consistent:
  env_consistent sparse_public_env sparse_public_cx sparse_public_state
Proof
  simp[sparse_public_cx_def, sparse_public_env_def, sparse_public_state_def, empty_state_def,
       vyperContextTheory.empty_evaluation_context_def,
       vyperContextTheory.empty_call_txn_def, vyperContextTheory.get_tenv_def,
       vyperContextTheory.get_module_code_def, vyperContextTheory.current_module_def,
       env_consistent_def, env_context_consistent_def,
       fn_sigs_consistent_def, fn_sigs_declared_complete_def,
       toplevel_vtypes_complete_def, bare_globals_complete_def,
       bare_global_assignable_complete_def, flag_members_complete_def,
       env_scopes_consistent_def, env_immutables_consistent_def,
       lookup_scopes_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> EVAL_TAC >> simp[]
QED

Theorem sparse_public_state_typed:
  state_well_typed sparse_public_state
Proof
  simp[sparse_public_state_def, empty_state_def, state_well_typed_def,
       scope_well_typed_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> EVAL_TAC >> simp[]
QED

Theorem sparse_public_context_typed:
  context_well_typed sparse_public_cx
Proof
  EVAL_TAC
QED

Theorem sparse_public_accounts_typed:
  accounts_well_typed sparse_public_state.accounts
Proof
  simp[sparse_public_state_def, empty_state_def, accounts_well_typed_def,
       account_well_typed_def, vfmStateTheory.lookup_account_def,
       vfmStateTheory.empty_accounts_def, vfmStateTheory.empty_account_state_def]
QED

Theorem sparse_public_functions_typed:
  functions_well_typed sparse_public_cx
Proof
  simp[sparse_public_cx_def, functions_well_typed_def,
       vyperContextTheory.empty_evaluation_context_def,
       vyperContextTheory.get_module_code_def,
       lookup_callable_function_def, lookup_function_def]
QED

Theorem sparse_public_call_safe:
  call_evaluation_safe sparse_public_cx (int_calls_stmt sparse_public_stmt)
Proof
  simp[call_evaluation_safe_def, sparse_public_cx_def,
       vyperContextTheory.empty_evaluation_context_def] >>
  qexists `[]` >>
  simp[call_stack_follows_def, functions_follow_call_graph_def,
       vyperContextTheory.get_module_code_def, lookup_callable_function_def,
       lookup_function_def, calls_follow_call_graph_def,
       sparse_public_stmt_def, int_calls_stmt_def, int_calls_expr_def,
       int_calls_atarget_def, relationTheory.irreflexive_def] >>
  gen_tac >> strip_tac >>
  drule relationTheory.TC_CASES1_E >> simp[call_edge_rel_def]
QED

(* Concrete repaired regression, not universal public soundness. Historical
   falsification source/evidence is archived under documentation/history/. *)
Definition sparse_public_repaired_after_def:
  sparse_public_repaired_after = sparse_public_state
End

Theorem sparse_public_repaired_execution:
  eval_stmt sparse_public_cx sparse_public_stmt sparse_public_state =
    (INL (),sparse_public_repaired_after)
Proof
  EVAL_TAC >>
  simp[select_result_def, extend_place_def, place_type_value_def,
       get_place_def, read_result_def, read_place_def, write_place_def,
       bind_def, ignore_bind_def, get_scopes_def, set_scopes_def,
       lift_sum_def, lift_option_type_def, replace_memory_entry_def,
       return_def, raise_def] >>
  rpt (CHANGED_TAC EVAL_TAC ORELSE
       CHANGED_TAC (simp[FUPDATE_EQ, return_def, raise_def]))
QED

Theorem sparse_public_repaired_post_typed:
  state_well_typed sparse_public_repaired_after
Proof
  simp[sparse_public_repaired_after_def, sparse_public_state_typed]
QED

Theorem sparse_public_repaired_regression:
  type_stmt sparse_public_env NoneT sparse_public_stmt = SOME sparse_public_env /\
  env_consistent sparse_public_env sparse_public_cx sparse_public_state /\
  state_well_typed sparse_public_state /\
  context_well_typed sparse_public_cx /\
  accounts_well_typed sparse_public_state.accounts /\
  functions_well_typed sparse_public_cx /\
  call_evaluation_safe sparse_public_cx (int_calls_stmt sparse_public_stmt) /\
  eval_stmt sparse_public_cx sparse_public_stmt sparse_public_state =
    (INL (),sparse_public_repaired_after) /\
  state_well_typed sparse_public_repaired_after
Proof
  simp[sparse_public_source_typing, sparse_public_env_consistent,
       sparse_public_state_typed, sparse_public_context_typed,
       sparse_public_accounts_typed, sparse_public_functions_typed,
       sparse_public_call_safe, sparse_public_repaired_execution,
       sparse_public_repaired_post_typed]
QED

(* Non-pop errors cannot be repaired by unrelated historical values. *)
Theorem classified_nonpop_history_regressions:
  evaluate_subscripts (BaseTV BoolT) (BoolV F)
    [ValueSubscript (IntV 0)] =
      INR (TypeError "evaluate_subscripts type") /\
  evaluate_subscripts (ArrayTV (BaseTV BoolT) (Fixed 1))
    (ArrayV (SArrayV [])) [ValueSubscript (IntV 1)] =
      INR (RuntimeError "evaluate_subscripts array_index") /\
  evaluate_subscripts (ArrayTV (BaseTV BoolT) (Dynamic 1))
    (ArrayV (DynArrayV [])) [ValueSubscript (IntV (-1))] =
      INR (RuntimeError "evaluate_subscripts array_index") /\
  evaluate_subscripts (ArrayTV (BaseTV BoolT) (Dynamic 1))
    (ArrayV (DynArrayV [])) [AttrSubscript "f"] =
      INR (TypeError "evaluate_subscripts")
Proof
  EVAL_TAC
QED
