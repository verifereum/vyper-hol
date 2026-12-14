Theory bodyFullSubscriptLocalViewSource
Ancestors
  exprSimSubscriptArraySource exprBodyPreProps exprBodyPreTypingProps
  exprBodyPreCallSafetyProps exprSimSource vyperTypeEvalStoragePreservation
  vyperTypeEvalCaseProofs vyperPlaceResultTyping vyperTypeCallStackSoundness
  vyperStatePreservation vyperTypeSystem vyperTypeValues vyperTypeInvariants
  exprSimHypsDefs vyperTypeCallGraph vyperState vyperTypeExprSoundness
  bodySimStmtFacts exprSimSubscriptArrayOrigin exprSimIfExp
  vyperLocalAccessFrame vyperCallFrame vyperStatePreservation
  vyperInterpreter vyperLookup vyperAST vyperMisc pair allocLimits
  vyperFixedShapePath vyperPlaceTyping vyperPlaceStatePreservation vyperTypeEvalProofs
  constSubstCorrect vyperTypeEnv vyperSubscriptOverlap bodyFullSubscriptCutTyping
  targetOverlapAccess

(* The local view uses the base's source typing. *)
Theorem subscript_local_view_source:
  expr_body_pre_mods mods ce cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\
  eval_expr cx obj (es with gas_obs := gs1) = (INL (PlaceR p),mid) /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs2) = (INL key,fin) ==>
  expr_sim_inv_mods mods ce cx env mid /\
  live_memory_result mid (PlaceR p) /\
  ?tv. evaluate_type (get_tenv cx) (expr_type obj) = SOME tv /\
       runtime_place_typed cx mid p tv
Proof
  strip_tac >>
  `expr_sim_inv_mods mods ce cx env (es with gas_obs := gs1)` by
    (simp[] >> metis_tac[expr_body_pre_mods_inv]) >>
  `expr_body_pre_mods mods ce cx env (Subscript ann obj idx) (es with gas_obs := gs1)` by
    fs[expr_body_pre_mods_def] >>
  drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  `env_consistent env cx (es with gas_obs := gs1)` by metis_tac[expr_sim_inv_mods_env] >>
  `env.type_defs = get_tenv cx` by metis_tac[env_consistent_type_defs_get_tenv] >>
  `well_typed_expr env obj` by
    (qpat_assum `well_typed_expr env (Subscript _ _ _)` mp_tac >>
     simp[NoAsms, Once well_typed_expr_def] >> strip_tac >>
     drule type_place_expr_vtype_annotation >> simp[] >>
     Cases_on `vt` >> gvs[vtype_annotation_ok_def] >>
     strip_tac >> gvs[] >> irule type_place_expr_context_value_typed >>
     conj_tac >- (qexists `ArrayT et bd` >> simp[]) >>
     qexists `cx` >> fs[env_consistent_def]) >>
  `call_evaluation_safe cx (int_calls_expr obj)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (Subscript _ _ _) (es with gas_obs := gs1)`
       (mp_tac o MATCH_MP expr_body_pre_mods_call_evaluation_safe) >>
     simp[int_calls_expr_def] >> metis_tac[call_evaluation_safe_append_left]) >>
  conj_tac
  >- (irule expr_sim_inv_mods_eval_result >> qexists_tac `obj` >>
      qexistsl [`es with gas_obs := gs1`,`INL (PlaceR p)`] >> simp[]) >>
  drule_all_then strip_assume_tac eval_expr_success_storage_facts >>
  qpat_x_assum `eval_result_typed _ _ _` mp_tac >>
  simp[]
QED

Theorem select_memory_spine[local]:
  select_result cx ty raw sb es = (INL (PlaceR (MemoryPlace id path)),fin) ==>
  ?pre. raw = PlaceR (MemoryPlace id pre) /\ path = pre ++ [sb]
Proof
  strip_tac >> drule select_result_memory_origin >> strip_tac >>
  gvs[select_result_def, extend_place_def, bind_def, ignore_bind_def,
      extend_memory_place_def, return_def, AllCaseEqs()]
QED

Theorem eval_memory_spine[local]:
  eval_expr cx e es = (INL (PlaceR (MemoryPlace id path)),fin) ==>
  ((?ann. e = Name ann id /\ path = []) \/
   (?ann obj idx pre mid key. e = Subscript ann obj idx /\
      eval_expr cx obj es = (INL (PlaceR (MemoryPlace id pre)),mid) /\
      path = pre ++ [ValueSubscript key]) \/
   (?ann obj fld pre mid. e = Attribute ann obj fld /\
      eval_expr cx obj es = (INL (PlaceR (MemoryPlace id pre)),mid) /\
      path = pre ++ [AttrSubscript fld]) \/
   (?ann c left right raw mid arm.
      e = IfExp ann c left right /\ (arm = left \/ arm = right) /\
      eval_expr cx c es = (INL raw,mid) /\
      eval_expr cx arm mid = (INL (PlaceR (MemoryPlace id path)),fin)))
Proof
  Cases_on `e`
  >- simp[Once evaluate_def, bind_def, get_scopes_def, type_check_def,
           assert_def, ignore_bind_def, return_def, raise_def, AllCaseEqs()]
  >- (PairCases_on `p` >> simp[Once evaluate_def, lookup_global_not_memory])
  >- (PairCases_on `p` >>
      simp[Once evaluate_def, lookup_flag_mem_def, bind_def, option_CASE_rator,
           lift_option_type_def, return_def, raise_def, AllCaseEqs()])
  >- suspend "ifexp"
  >- simp[Once evaluate_def, return_def]
  >- (PairCases_on `p` >> simp[Once evaluate_def, bind_def, return_def, AllCaseEqs()])
  >- suspend "subscript"
  >- suspend "attribute"
  >- simp[Once evaluate_def, bind_def, ignore_bind_def, return_def, AllCaseEqs()]
  >- simp[Once evaluate_def, bind_def, ignore_bind_def, return_def, AllCaseEqs()]
  >- suspend "pop"
  >> suspend "call"
QED

Resume eval_memory_spine[ifexp]:
  simp[Once evaluate_def, bind_def, AllCaseEqs()] >> rpt strip_tac >>
  qpat_x_assum `switch_BoolV _ _ _ _ _ = _` mp_tac >>
  simp[switch_BoolV_def, bind_def, return_def, raise_def, COND_RATOR,
       AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  imp_res_tac read_result_state >> gvs[] >>
  drule ifexp_conditional_result_shape >> strip_tac >>
  imp_res_tac conditional_result_state >> gvs[] >>
  metis_tac[]
QED

Resume eval_memory_spine[subscript]:
  simp[Once evaluate_def, bind_def, AllCaseEqs()] >> rpt strip_tac >>
  drule select_memory_spine >> strip_tac >> gvs[] >>
  qpat_x_assum `(if subscript_reads_base _ _ _ then _ else _) _ = _` mp_tac >>
  IF_CASES_TAC >> simp[bind_def, return_def, AllCaseEqs()] >>
  strip_tac >> metis_tac[]
QED

Resume eval_memory_spine[attribute]:
  simp[Once evaluate_def, bind_def, AllCaseEqs()] >> rpt strip_tac >>
  drule select_memory_spine >> strip_tac >> metis_tac[]
QED

Resume eval_memory_spine[pop]:
  simp[Once evaluate_def, bind_def, AllCaseEqs()] >> rpt strip_tac >>
  rename1 `pop_place cx bp _ = _` >> Cases_on `bp`
  >- (rename1 `StoragePlace tr slot tv` >> Cases_on `tv` >>
      gvs[pop_place_def, bind_def, ignore_bind_def, return_def, raise_def,
          AllCaseEqs()] >>
      rename1 `ArrayTV et bd` >> Cases_on `bd` >>
      gvs[pop_place_def, bind_def, ignore_bind_def, return_def, raise_def,
          AllCaseEqs()]) >>
  gvs[pop_place_def, bind_def, ignore_bind_def, return_def, raise_def,
      UNCURRY, AllCaseEqs()]
QED

Resume eval_memory_spine[call]:
  rename1 `Call ann call_target call_args call_default` >> Cases_on `call_target` >>
  simp[Once evaluate_def, bind_def, ignore_bind_def, return_def, raise_def,
       AllCaseEqs()] >> rpt strip_tac
  >~ [`IntCall _ _`]
  >- (rename1 `IntCall _ nsid` >> PairCases_on `nsid` >>
      gvs[Once evaluate_def, bind_def, ignore_bind_def, return_def,
          raise_def, UNCURRY, AllCaseEqs()])
  >~ [`eval_send`]
  >- (drule eval_send_success_value >> simp[])
  >~ [`eval_ext_call`]
  >- (drule eval_ext_call_success_value >> simp[])
  >~ [`eval_raw_call`]
  >- (drule eval_raw_call_success_value >> simp[])
  >~ [`eval_raw_call`]
  >- (drule eval_raw_call_success_value >> simp[])
  >> drule eval_create_operands_success_value >> simp[]
QED
Finalise eval_memory_spine[local]

Theorem memory_path_annotation[local]:
  runtime_consistent env cx es /\ functions_well_typed cx /\
  well_typed_expr env e /\ call_evaluation_safe cx (int_calls_expr e) /\
  eval_expr cx e es = (INL (PlaceR (MemoryPlace id path)),fin) /\
  FLOOKUP env.var_types id = SOME root_ty /\
  evaluate_type (get_tenv cx) root_ty = SOME root ==>
  ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
       subscripts_type root path = SOME tv
Proof
  strip_tac >>
  drule_all eval_expr_success_storage_facts >>
  simp[eval_result_typed_def, runtime_place_typed_memory,
       runtime_consistent_def] >>
  strip_tac >>
  `env.type_defs = get_tenv cx` by metis_tac[env_consistent_type_defs_get_tenv] >>
  `evaluate_type (get_tenv cx) root_ty = SOME entry.type` by
    (qpat_assum `env_consistent env cx fin`
       (strip_assume_tac o REWRITE_RULE [env_consistent_def, env_scopes_consistent_def]) >>
     qpat_assum `!i ty en. FLOOKUP env.var_types i = SOME ty /\ _ ==> _`
       (qspecl_then [`id`,`root_ty`,`entry`] mp_tac) >> simp[]) >>
  gvs[]
QED

Theorem memory_fixed_shape_snoc[local]:
  fixed_shape_path root pre /\ subscripts_type root pre = SOME tv /\
  subscripts_type root (pre ++ [sb]) = SOME tv' /\
  (~(?et n. tv = ArrayTV et (Dynamic n))) ==>
  fixed_shape_path root (pre ++ [sb])
Proof
  simp[fixed_shape_path_append, fixed_shape_path_def, subscripts_type_append,
       subscripts_type_def, AllCaseEqs(), SF CONJ_ss] >> metis_tac[]
QED

Theorem memory_fixed_shape_spine[local]:
  !e env cx es id path fin root_ty root.
    runtime_consistent env cx es /\ functions_well_typed cx /\
    well_typed_expr env e /\ call_evaluation_safe cx (int_calls_expr e) /\
    eval_expr cx e es = (INL (PlaceR (MemoryPlace id path)),fin) /\
    FLOOKUP env.var_types id = SOME root_ty /\
    evaluate_type (get_tenv cx) root_ty = SOME root /\
    ~base_through_dynarray e ==>
    fixed_shape_path root path
Proof
  measureInduct_on `expr_size e` >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac memory_path_annotation >>
  drule eval_memory_spine >> strip_tac >> gvs[fixed_shape_path_def]
  >- suspend "subscript"
  >- suspend "attribute"
  >> suspend "ifexp"
QED

Resume memory_fixed_shape_spine[subscript]:
  `well_typed_expr env obj` by
    (qpat_assum `well_typed_expr env (Subscript _ _ _)` mp_tac >>
     simp[NoAsms, Once well_typed_expr_def] >>
     metis_tac[type_place_expr_not_memory]) >>
  `call_evaluation_safe cx (int_calls_expr obj)` by
    (qpat_assum `call_evaluation_safe cx (int_calls_expr (Subscript _ _ _))` mp_tac >>
     simp[NoAsms, int_calls_expr_def] >> metis_tac[call_evaluation_safe_append_left]) >>
  `~base_through_dynarray obj /\ ~(?et n. expr_type obj = ArrayT et (Dynamic n))` by
    (Cases_on `expr_type obj` >> gvs[base_through_dynarray_def] >>
     rename1 `expr_type obj = ArrayT _ bd` >> Cases_on `bd` >> gvs[]) >>
  `fixed_shape_path root pre` by
    (first_x_assum (qspec_then `obj` mp_tac) >> simp[expr_size_def] >> metis_tac[]) >>
  qpat_x_assum `eval_expr cx (Subscript _ _ _) _ = _` kall_tac >>
  drule_all_then strip_assume_tac memory_path_annotation >>
  irule memory_fixed_shape_snoc >>
  rpt (goal_assum (drule_at Any)) >>
  Cases_on `expr_type obj` >>
  gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs()]
QED

Resume memory_fixed_shape_spine[attribute]:
  `well_typed_expr env obj` by fs[cj 8 well_typed_expr_def] >>
  `call_evaluation_safe cx (int_calls_expr obj) /\ ~base_through_dynarray obj` by
    fs[int_calls_expr_def, base_through_dynarray_def] >>
  `fixed_shape_path root pre` by
    (first_x_assum (qspec_then `obj` mp_tac) >> simp[expr_size_def] >> metis_tac[]) >>
  qpat_x_assum `eval_expr cx (Attribute _ _ _) _ = _` kall_tac >>
  drule_all_then strip_assume_tac memory_path_annotation >>
  irule memory_fixed_shape_snoc >>
  rpt (goal_assum (drule_at Any)) >>
  Cases_on `tv'` >>
  gvs[subscripts_type_append, subscripts_type_def, subscript_type_def]
QED

Resume memory_fixed_shape_spine[ifexp]:
  markerLib.RESUME_TAC >> gvs[base_through_dynarray_def] >>
  qpat_x_assum `well_typed_expr env (IfExp _ _ _ _)` mp_tac >>
  simp[NoAsms, Once well_typed_expr_def] >> strip_tac >>
  qpat_x_assum `call_evaluation_safe cx (int_calls_expr (IfExp _ _ _ _))` mp_tac >>
  simp[NoAsms, int_calls_expr_def] >> strip_tac >>
  ntac 2 (imp_res_tac call_evaluation_safe_append_left) >>
  imp_res_tac call_evaluation_safe_append_right >>
  `runtime_consistent env cx mid` by
    (irule eval_expr_preserves_runtime_consistent >>
     conj_tac >- simp[] >> qexistsl [`c`,`INL raw`,`es`] >> simp[]) >>
  qpat_x_assum `eval_expr cx (IfExp _ _ _ _) _ = _` kall_tac >>
  rename1 `eval_expr cx branch mid = (INL (PlaceR (MemoryPlace id path)),fin)` >>
  first_x_assum (qspec_then `branch` mp_tac) >>
  gvs[expr_size_def] >> metis_tac[]
QED
Finalise memory_fixed_shape_spine[local]

Theorem subscript_nonoverlap_local_unwritten[local]:
  eval_expr cx obj es = (INL (PlaceR (MemoryPlace id path)),mid) /\
  is_ArrayT (expr_type obj) /\ base_through_dynarray obj /\
  ~subscript_reads_base cx obj idx ==>
  ~MEM (WriteAcc (LocalRef id)) (accesses_expr idx)
Proof
  strip_tac >>
  `!mods accs. MEM (ReadAcc (LocalRef id)) accs ==>
     MEM (LocalRef id) (nonconstant_reads mods accs)` by
    (recInduct nonconstant_reads_ind >> rw[nonconstant_reads_def] >>
     rpt (CASE_TAC >> gvs[]) >> metis_tac[]) >>
  `!mods. MEM (LocalRef id) (nonconstant_reads mods (expr_accesses mods obj))` by
    (gen_tac >> first_x_assum irule >> simp[expr_accesses_def] >>
     metis_tac[eval_expr_memory_access]) >>
  strip_tac >>
  qabbrev_tac `mods = case ALOOKUP cx.sources cx.txn.target of NONE => [] | SOME ms => ms` >>
  qabbrev_tac `reads = nonconstant_reads mods (expr_accesses mods obj)` >>
  `MEM (LocalRef id) reads` by simp[Abbr `reads`] >>
  `reads <> []` by (CCONTR_TAC >> fs[]) >>
  `MEM (WriteAcc (LocalRef id)) (expr_accesses mods idx)` by simp[expr_accesses_def] >>
  `any_written reads (expr_accesses mods idx)` by
    (simp[any_written_MEM] >> qexists_tac `LocalRef id` >> simp[]) >>
  fs[subscript_reads_base_def, subscript_overlap_def, Abbr `mods`, Abbr `reads`] >> metis_tac[]
QED

Theorem subscript_local_path_after_index:
  expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es /\
  expr_type obj = ArrayT et bd /\ ~subscript_reads_base cx obj idx /\
  eval_expr cx obj (es with gas_obs := gs1) =
    (INL (PlaceR (MemoryPlace id path)),mid) /\
  bind (eval_expr cx idx) (read_result cx) (mid with gas_obs := gs2) =
    (INL key,fin) /\
  lookup_scopes id mid.scopes = SOME entry ==>
  state_well_typed fin /\ live_memory_result fin (PlaceR (MemoryPlace id path)) /\
  ?entry'. lookup_scopes id fin.scopes = SOME entry' /\ entry'.type = entry.type
Proof
  strip_tac >>
  drule_then strip_assume_tac expr_body_pre_mods_runtime_typing >>
  drule_then assume_tac expr_body_pre_mods_call_evaluation_safe >>
  drule_all_then strip_assume_tac array_subscript_children_source_typing >>
  drule_all_then strip_assume_tac marked_eval_source_typing >>
  dxrule bind_split >> disch_then (strip_assume_tac o SRULE [sumTheory.sum_distinct]) >>
  drule read_result_state >> disch_then (SUBST_ALL_TAC o SYM) >>
  `runtime_consistent env cx fin` by
    (qpat_x_assum `eval_expr cx obj _ = _` kall_tac >>
     drule_all marked_eval_source_typing >> simp[]) >>
  `env_scopes_consistent env cx mid /\ env_scopes_consistent env cx fin /\
   state_well_typed fin` by fs[runtime_consistent_def, env_consistent_def] >>
  `?root_ty. FLOOKUP env.var_types id = SOME root_ty` by
    metis_tac[env_scopes_consistent_def, optionTheory.IS_SOME_EXISTS] >>
  `evaluate_type (get_tenv cx) root_ty = SOME entry.type` by
    metis_tac[env_scopes_consistent_def] >>
  `?entry'. lookup_scopes id fin.scopes = SOME entry' /\ entry'.type = entry.type` by
    metis_tac[env_scopes_consistent_def, optionTheory.IS_SOME_EXISTS, optionTheory.SOME_11] >>
  simp[] >>
  Cases_on `base_through_dynarray obj`
  >- (`~MEM (WriteAcc (LocalRef id)) (accesses_expr idx)` by
        (irule subscript_nonoverlap_local_unwritten >>
         goal_assum (drule_at (Pat `eval_expr cx obj _ = _`)) >>
         simp[is_ArrayT_def]) >>
      drule_all eval_expr_unwritten_local >> fs[live_memory_result_def]) >>
  `runtime_consistent env cx (es with gas_obs := gs1)` by
    fs[runtime_consistent_def] >>
  `fixed_shape_path entry.type path` by
    (irule memory_fixed_shape_spine >>
     goal_assum (drule_at (Pat `eval_expr cx obj _ = _`)) >>
     goal_assum (drule_at (Pat `evaluate_type _ root_ty = _`)) >> qexists_tac `env` >> simp[]) >>
  `value_has_type entry'.type entry'.value /\ well_formed_type_value entry'.type` by
    (irule scope_well_typed_lookup_scopes >> fs[state_well_typed_def] >>
     metis_tac[]) >>
  fs[live_memory_result_def] >> metis_tac[fixed_shape_path_live]
QED
