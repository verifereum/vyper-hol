(*
 * Expression simulation: compile_subscript_map_case, a case of exprSimPlaces on its
 * own so it can be proved apart (see the comment on the theorem).
 *)

Theory exprSimSubscriptMap
Ancestors
  exprSimMapDefs exprSimSource exprSimHypsDefs list exprSimHyps exprSimPop exprSimAttribute exprSimTuple exprSimPopStorage
  exprSimArrayIndex exprSimDefs gasContext gasSummary gasSummaryCompose gasExemptCert vyperState
  exprLowering placeTypingProps vyperAST vyperTypeSystem vyperTypeCallGraph
  vyperTypeCallStackSoundness supportedExprTraverse allocLimits
  vyperCallOutcomeStorage vyperEvalOutcomeSuffix vyperTypeInvariants
  vyperTypeEvalSoundness vyperTypeExprResult vyperRuntimeAccounts
  vyperExprNoControl vyperPlaceInvariants vyperTypeExprSoundness
  vyperTypeStoragePreservation vyperTypeEvalCaseProofs[qualified] vyperTypeArgFits[qualified]
  exprSimMapKey exprOperandVar exprSimWordArgs
  vyperStorageLayoutSafety vyperStorageBackend vyperHashMapStorage accountsRelProps
  vyperTypeValues vyperLookupStorage
  exprSimTopLevelProps compileEnv loweringStateRelDefs finite_map
  fragGasPath fragGasMode vyperInterpreter
  vyperTypeEnv vyperStoragePlaceProvenance exprLoweringProps
  exprSimSubscriptArraySource exprBodyPreProps
  gasOutcome loweringPosts context venomState stmtSimProps
  gasStorage vyperStorageTrace vyperStorageFootprint aggregateCountedOutcome
  exprSimPopNestedBase[qualified] targetLocalLive[qualified] popTargetPre[qualified]
  exprSimPopNestedLocalPost[qualified] exprSimPopNestedLocalRun[qualified]
  exprSimCalldataSlice[qualified] exprSimPopNestedLocalSuffix[qualified]
  exprSimPopNestedLocalSource[qualified] exprSimPopNestedLocalHandoff[qualified]
  targetPlaceSim[qualified] targetPlaceSimCases[qualified] targetPlaceSimCasesBase[qualified]
  exprSimBopBytestring[qualified] exprSimConvertBytes[qualified] targetSubscriptMapping[qualified]
Libs
  monadsyntax

val () = monadsyntax.enable_monad "vyper_evaluation";
val _ = overload_on ("bind", ``vyperState$bind``);
val _ = overload_on ("return", ``vyperState$return``);
val _ = overload_on ("ignore_bind", ``vyperState$ignore_bind``);

Theorem mapping_leaf_storage_valid:
  evaluate_type (get_tenv cx) typ = SOME tv /\
  MEM (tr,slot,tv) (FST H) /\
  storage_well_formed_on cx es (FST H) ==>
  slots_in_range (get_storage cx es tr) (w2n slot) tv /\
  storage_read_live H tr (get_storage cx es tr) slot tv
Proof
  strip_tac >> conj_tac
  >- (fs[storage_well_formed_on_def] >> metis_tac[]) >>
  irule observed_storage_region_read_live >> first_assum ACCEPT_TAC
QED

Theorem mapping_leaf_nonoverflow:
  MEM (tr,slot,tv) (FST H) /\ regions_consistent (FST H) ==>
  w2n slot + type_slot_size tv <= dimword (:256)
Proof
  simp[regions_consistent_def] >> metis_tac[]
QED

Theorem mapping_leaf_storage_holds:
  evaluate_type (get_tenv cx) typ = SOME tv /\
  MEM (tr,slot,tv) (FST H) /\
  storage_well_formed_on cx es (FST H) /\ regions_consistent (FST H) /\
  stmt_state_rel H ctx func cenv cx es s ==>
  storage_holds cx tr typ (PlaceR (StoragePlace tr slot tv)) slot es s
Proof
  strip_tac >> drule_all mapping_leaf_storage_valid >> strip_tac >>
  `w2n slot + type_slot_size tv <= dimword (:256)` by
    (drule_all mapping_leaf_nonoverflow >> simp[]) >>
  `storage_range_agree (get_storage cx es tr)
    (if tr then contract_transient s else contract_storage s) slot tv` by
    (irule (INST_TYPE [alpha |-> ``:256``] storage_range_agree_of_live) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`H`, `tr`] >> simp[] >> Cases_on `tr` >>
     gvs[stmt_state_rel_def, state_rel_def, storage_rel_def,
         transient_rel_def, vyperStorageBackendTheory.get_storage_def,
         vfmStateTheory.lookup_account_def]) >>
  drule evaluate_type_well_formed_type_value >> strip_tac >>
  drule_all decode_value_from_slots_in_range >> strip_tac >>
  simp[storage_holds_def, read_result_def, read_place_def,
       read_storage_slot_def, bind_def, lift_option_def, return_def,
       get_storage_backend_eq]
QED

Theorem mapping_leaf_vv_holds:
  evaluate_type (get_tenv cx) typ = SOME tv /\
  MEM (tr,slot,tv) (FST H) /\
  storage_well_formed_on cx es (FST H) /\ regions_consistent (FST H) /\
  stmt_state_rel H ctx func cenv cx es s /\
  p.ptr_location = slot_loc tr /\
  eval_operand p.ptr_operand s = SOME slot ==>
  vv_holds cenv cx typ (PlaceR (StoragePlace tr slot tv))
    (LocatedValue typ p) es s
Proof
  strip_tac >> drule_all mapping_leaf_storage_holds >> strip_tac >>
  Cases_on `tr` >> gvs[vv_holds_def, slot_loc_def]
QED

(* A mapping base is annotated NoneT, so no subscript of it overlaps: the
   source reads no base and the lowering copies none. *)
Theorem map_base_no_overlap:
  type_place_expr env obj = SOME (HashMapT kt vt) ==>
  !cenv idx cx.
    ~copies_subscript_base cenv obj idx /\ ~subscript_reads_base cx obj idx
Proof
  strip_tac >> drule type_place_expr_vtype_annotation >>
  simp[vtype_annotation_ok_def] >> strip_tac >>
  simp[exprLoweringTheory.copies_subscript_base_def,
       vyperInterpreterTheory.subscript_reads_base_def,
       vyperSubscriptOverlapTheory.subscript_overlap_def]
QED

(* Counted source sequencing keeps the observation stream available to both
   operands; in particular the index is forced only after the base succeeds. *)
Theorem subscript_result_base_admissible:
  (!ex. A (INR ex) ==> expr_map_res_ok (INR ex)) /\
  gas_admissible (eval_expr cx (Subscript ann obj idx)) A es ==>
  gas_admissible (eval_expr cx obj) expr_map_res_ok es
Proof
  simp[gas_admissible_def] >> rpt strip_tac >>
  Cases_on `res` >- simp[expr_map_res_ok_def] >>
  rename1 `INR ex` >>
  first_x_assum irule >>
  qpat_x_assum `!gs res ee. _ ==> _` (qspec_then `gs` mp_tac) >>
  disch_then (qspecl_then [`INR ex`, `ee`] mp_tac) >>
  gvs[Once evaluate_def, bind_def]
QED

Theorem subscript_result_index_admissible:
  ~subscript_reads_base cx obj idx ==>
  (!ex. A (INR ex) ==> expr_map_res_ok (INR ex)) /\
  gas_admissible (eval_expr cx (Subscript ann obj idx)) A es /\
  gas_marked_exec memory (ctx, func) (eval_expr cx obj)
    (es, s0) marks (INL tv) mid (OK t) ==>
  gas_admissible (bind (eval_expr cx idx) (read_result cx))
    expr_res_ok (mid with gas_obs := [])
Proof
  disch_tac >>
  simp[gas_admissible_def, gas_marked_exec_def] >> rpt strip_tac >>
  Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `INR ex` >>
  `expr_map_res_ok (INR ex : eval_result + exception)` suffices_by
    simp[expr_map_res_ok_def, expr_res_ok_def] >>
  first_x_assum irule >>
  qpat_x_assum `!gs res ee. _ ==> _`
    (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
  qpat_assum `~subscript_reads_base _ _ _` (fn th =>
    rewrite_tac[MATCH_MP eval_expr_subscript_bind th]) >>
  disch_then (qspecl_then [`INR ex`, `ee`] mp_tac) >>
  gvs[bind_def]
QED

Theorem subscript_map_base_admissible:
  gas_admissible (eval_expr cx (Subscript ann obj idx)) expr_map_res_ok es ==>
  gas_admissible (eval_expr cx obj) expr_map_res_ok es
Proof
  strip_tac >> irule subscript_result_base_admissible >>
  qexists `expr_map_res_ok` >> simp[] >>
  qexistsl_tac [`ann`, `idx`] >> simp[]
QED

Theorem subscript_map_index_admissible:
  ~subscript_reads_base cx obj idx /\
  gas_admissible (eval_expr cx (Subscript ann obj idx)) expr_map_res_ok es /\
  gas_marked_exec memory (ctx, func) (eval_expr cx obj)
    (es, s0) marks (INL tv) mid (OK t) ==>
  gas_admissible (bind (eval_expr cx idx) (read_result cx))
    expr_res_ok (mid with gas_obs := [])
Proof
  strip_tac >>
  qpat_assum `~subscript_reads_base _ _ _`
    (irule o MATCH_MP subscript_result_index_admissible) >>
  goal_assum (drule_at Any) >> qexists `expr_map_res_ok` >> simp[] >>
  qexists `ann` >> simp[]
QED

Theorem subscript_result_predicates_exceptions:
  (!ex. expr_map_res_ok (INR ex) ==> expr_map_res_ok (INR ex)) /\
  (!ex. expr_vv_res_ok (INR ex) ==> expr_map_res_ok (INR ex))
Proof
  simp[expr_vv_res_ok_def, expr_map_res_ok_def]
QED

(* A counted continuation, including its exemption origin, may follow a
   completed result-valued source prefix. *)
Theorem gas_outcome_result_prefix:
  gas_marked_exec memory (ctx, func)
    (a : evaluation_state -> eval_result evaluation_result)
    (es, s0) left (INL v) mid (OK t) /\
  gas_outcome memory tops (ctx, func) cx st0 (k v)
    (mid with gas_obs := [], t) Q R ==>
  gas_outcome memory tops (ctx, func) cx st0 (bind a k) (es, s0) Q R
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
  disch_then (qx_choose_then `right` (DISJ_CASES_THEN mp_tac))
  >- (strip_tac >> qexists_tac `left ++ right` >> disj1_tac >>
      irule gasStorageTheory.gas_bad_storage_at_bind_right >>
      metis_tac[]) >>
  disch_then (DISJ_CASES_THEN mp_tac)
  >- (rewrite_tac[gas_summary_at_def] >>
      disch_then (qx_choose_then `out` (qx_choose_then `fin`
        (qx_choose_then `r` (CONJUNCTS_THEN2 assume_tac assume_tac)))) >>
      qexists_tac `left ++ right` >> disj2_tac >> disj1_tac >>
      rewrite_tac[gas_summary_at_def] >>
      qexistsl_tac [`out`, `fin`, `r`] >>
      conj_tac >- (irule gas_marked_exec_bind_normal >>
                    goal_assum drule >> simp[]) >>
      first_assum ACCEPT_TAC) >>
  strip_tac >>
  rename1 `gas_exempt_cert _ _ _ _ _ right (err, ef) (callee, tf)` >>
  qexists_tac `left ++ right` >> disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ef`, `callee`, `tf`] >>
  rewrite_tac[ignore_bind_def, vyperStateTheory.bind_assoc] >>
  irule gas_exempt_cert_bind_result >>
  qexistsl_tac [`mid`, `t`, `v`] >>
  simp[GSYM ignore_bind_def]
QED

Theorem gas_outcome_bind_result:
  gas_outcome memory tops (ctx, func) cx st0
    (a : evaluation_state -> eval_result evaluation_result) (es, s0)
    (\H res ee t. ?v. res = INL v /\ P H v ee t)
    (\H res ee r. ?ex. res = INR ex /\ R H (INR ex) ee r) /\
  (!v mid t. (!H. valid_horizon cx st0 H mid.storage_trace ==>
                P H v (mid with gas_obs := []) t) ==>
     gas_outcome memory tops (ctx, func) cx st0 (k v)
       (mid with gas_obs := [], t) Q R) /\
  (!v. storage_trace_frame (k v)) ==>
  gas_outcome memory tops (ctx, func) cx st0 (bind a k) (es, s0) Q R
Proof
  strip_tac >>
  qpat_x_assum `gas_outcome _ _ _ _ _ a _ _ _`
    (mp_tac o BETA_RULE o REWRITE_RULE [gasOutcomeTheory.gas_outcome_def]) >>
  disch_then (qx_choose_then `marks` (DISJ_CASES_THEN mp_tac))
  >- (strip_tac >> rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
      qexists_tac `marks` >> disj1_tac >>
      irule gasStorageTheory.gas_bad_storage_at_bind_left >> simp[]) >>
  disch_then (DISJ_CASES_THEN mp_tac)
  >- (rewrite_tac[gas_summary_at_def] >> BETA_TAC >>
      disch_then (qx_choose_then `res` (qx_choose_then `mid`
        (qx_choose_then `r` (CONJUNCTS_THEN2 assume_tac mp_tac)))) >>
      reverse (Cases_on `vyperStorageFootprint$storage_trace_domain cx st0 mid.storage_trace`)
      >- (disch_then kall_tac >> rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
          qexists_tac `marks` >> disj1_tac >>
          irule gasStorageTheory.gas_bad_storage_at_bind_left >> simp[] >>
          irule gasStorageTheory.gas_bad_storage_at_counted_prefix >>
          metis_tac[]) >>
      `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
         mid.storage_trace` by
        fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
      disch_then (DISJ_CASES_THEN strip_assume_tac)
      >- (qpat_x_assum `!H. _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
          first_assum (drule_then strip_assume_tac) >> gvs[] >>
          irule gas_outcome_result_prefix >>
          qexistsl_tac [`marks`, `mid`, `t`, `v`] >> simp[] >>
          first_x_assum irule >> metis_tac[]) >>
      qpat_x_assum `!H. _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
      first_assum (drule_then strip_assume_tac) >> gvs[] >>
      rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
      qexists_tac `marks` >> disj2_tac >> disj1_tac >>
      rewrite_tac[gas_summary_at_def] >>
      qexistsl_tac [`INR ex`, `mid`, `r`] >>
      conj_tac >- (irule gas_marked_exec_bind_exception >> simp[]) >>
      BETA_TAC >> simp[] >> metis_tac[]) >>
  strip_tac >>
  rename1 `gas_exempt_cert _ _ _ _ _ marks (err, ef) (callee, tf)` >>
  rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
  qexists_tac `marks` >> disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ef`, `callee`, `tf`] >>
  rewrite_tac[ignore_bind_def, vyperStateTheory.bind_assoc] >>
  irule gas_exempt_cert_error_result >> simp[]
QED

Theorem gas_outcome_bind_result_exec:
  gas_outcome memory tops (ctx, func) cx st0
    (a : evaluation_state -> eval_result evaluation_result) (es, s0) P Exit /\
  (!H res ee t. P H res ee t ==> ?v. res = INL v) /\
  (!H res ee r. Exit H res ee r ==> ?ex. res = INR ex /\ R H (INR ex) ee r) /\
  (!marks v mid t.
     gas_marked_exec memory (ctx, func) a (es, s0) marks (INL v) mid (OK t) /\
     (!H. valid_horizon cx st0 H mid.storage_trace ==>
        P H (INL v) (mid with gas_obs := []) t) ==>
     gas_outcome memory tops (ctx, func) cx st0 (k v)
       (mid with gas_obs := [], t) Q R) /\
  (!v. storage_trace_frame (k v)) ==>
  gas_outcome memory tops (ctx, func) cx st0 (bind a k) (es, s0) Q R
Proof
  strip_tac >> match_mp_tac counted_outcome_bind_exec >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >>
      pure_rewrite_tac[ignore_bind_def, bind_assoc] >>
      irule gas_exempt_cert_bind_result >>
      qexistsl_tac [`mid`, `t`, `v`] >>
      simp[GSYM ignore_bind_def])
  >- (rpt strip_tac >>
      pure_rewrite_tac[ignore_bind_def, bind_assoc] >>
      irule gas_exempt_cert_error_result >>
      simp[GSYM ignore_bind_def]) >>
  first_assum ACCEPT_TAC
QED

Theorem int_calls_subscript_operands:
  !nocalls ann obj idx.
    (nocalls ==> int_calls_expr (Subscript ann obj idx) = []) ==>
    (nocalls ==> int_calls_expr obj = []) /\
    (nocalls ==> int_calls_expr idx = [])
Proof
  simp[int_calls_expr_def]
QED

Theorem expr_map_pre_subscript_base:
  !cenv cx env ann obj idx es.
    expr_map_pre cenv cx env (Subscript ann obj idx) es ==>
    expr_map_pre cenv cx env obj es
Proof
  rpt gen_tac >> strip_tac >>
  `?kt vt. type_place_expr env obj = SOME (HashMapT kt vt)` by
    (fs[expr_map_pre_def, well_typed_expr_def, AllCaseEqs()] >>
     rename1 `subscript_vtype bty _ = SOME (HashMapT _ _)` >>
     Cases_on `bty`
     >- (rename1 `subscript_vtype (Type ty) _ = _` >>
         Cases_on `ty` >> gvs[subscript_vtype_def, AllCaseEqs()]) >>
     gvs[subscript_vtype_def, AllCaseEqs()]) >>
  drule_then assume_tac allocLimitsPropsTheory.type_place_hashmap_not_array_slot_base >>
  gvs[expr_map_pre_def, byte_widths_expr_def, alloc_limits_expr_def,
      int_calls_expr_def, expr_has_evm_run_thm, EVERY_APPEND,
      Once supported_expr_exists_def] >>
  conj_tac >- metis_tac[call_evaluation_safe_append_left] >>
  rpt strip_tac >>
  TRY (qpat_x_assum `~supported_expr_exists (const_name_root _) (Subscript _ _ _)`
         mp_tac >>
       simp[Once supported_expr_exists_def] >> NO_TAC) >>
  qpat_x_assum `!target. supported_expr_exists _ (Subscript _ _ _) ==> _` irule >>
  simp[Once supported_expr_exists_def]
QED

Theorem expr_subscript_pre_index_mods:
  !mods cenv cx env ann obj idx es es'.
    (expr_body_pre_mods mods cenv cx env (Subscript ann obj idx) es \/
     expr_map_pre_mods mods cenv cx env (Subscript ann obj idx) es) /\
    expr_sim_inv_mods mods cenv cx env es' ==>
    expr_body_pre_mods mods cenv cx env idx es'
Proof
  rpt gen_tac >>
  simp[expr_body_pre_mods_def, expr_map_pre_mods_def, well_typed_expr_def,
       byte_widths_expr_def, alloc_limits_expr_def, int_calls_expr_def,
       expr_has_evm_run_thm, EVERY_APPEND, supported_expr_exists_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(), supported_expr_exists_def] >>
  metis_tac[call_evaluation_safe_append_right]
QED

Theorem expr_subscript_pre_index:
  !cenv cx env ann obj idx es es'.
    (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
     expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
    expr_sim_inv cenv cx env es' ==>
    expr_body_pre cenv cx env idx es'
Proof
  rpt gen_tac >> strip_tac >>
  `expr_body_pre_mods [(NONE,cx_tops cx)] cenv cx env idx es'` by
    (irule expr_subscript_pre_index_mods >>
     fs[expr_body_pre_split_def, expr_map_pre_split_def, expr_sim_inv_split_def] >>
     qexistsl_tac [`ann`, `es`, `obj`] >> simp[]) >>
  fs[expr_body_pre_split_def, expr_map_pre_split_def, int_calls_expr_def,
     EVERY_APPEND, Once supported_expr_exists_def] >>
  metis_tac[]
QED

Theorem expr_body_pre_map_subscript_base:
  !cenv cx env ann obj idx kt vt es.
    expr_body_pre cenv cx env (Subscript ann obj idx) es /\
    place_type cenv obj = MapPT kt vt ==>
    expr_map_pre cenv cx env obj es
Proof
  rpt gen_tac >> strip_tac >>
  `place_map_tables_agree_on_defined cenv env /\
   (!nsid ty. FLOOKUP env.bare_globals nsid = SOME ty ==>
              cenv.ce_hashmap_info nsid = NONE)` by
    gvs[expr_body_pre_split_def, expr_sim_inv_def] >>
  gvs[expr_body_pre_split_def, expr_body_pre_mods_def, Once well_typed_expr_def,
      byte_widths_expr_def, alloc_limits_expr_def, int_calls_expr_def,
      expr_has_evm_run_thm, EVERY_APPEND]
  >>
  (* the value-typed base contradicts the map place type, slot base or not *)
  TRY (drule_all place_type_well_typed_on_defined >> simp[] >> NO_TAC) >>
  drule_all place_type_checked_place_on_defined >> strip_tac >>
  rename1 `type_place_expr env obj = SOME bty` >>
  Cases_on `bty` >> gvs[value_type_place_def] >>
  drule_then assume_tac allocLimitsPropsTheory.type_place_hashmap_not_array_slot_base >> gvs[] >>
  simp[expr_map_pre_split_def, expr_map_pre_mods_def] >>
  gvs[supported_expr_exists_def] >>
  metis_tac[call_evaluation_safe_append_left]
QED

(* Storage preservation accepts both value and place typing.  A mapping
   base uses the latter, not well_typed_expr. *)

Theorem expr_map_pre_eval_result:
  !cenv cx env e es res es'.
    expr_map_pre cenv cx env e es /\ eval_expr cx e es = (res, es') ==>
    expr_sim_inv cenv cx env es' /\ no_type_error_result res /\
    !vt tv. type_place_expr env e = SOME vt /\ res = INL tv ==>
            eval_result_typed (env,cx,es') tv vt
Proof
  rpt gen_tac >> strip_tac >>
  `IS_SOME es'.outcomes` by
    (irule eval_expr_outcomes_some >>
     gvs[expr_map_pre_def, expr_sim_inv_def] >> metis_tac[]) >>
  qpat_x_assum `expr_map_pre _ _ _ _ _` mp_tac >>
  simp[expr_map_pre_def, expr_sim_inv_def] >> strip_tac >>
  drule_all eval_expr_popped_keys_indexed >> strip_tac >>
  qspecl_then [`cx`, `e`] (mp_tac o CONJUNCT1)
    (cj 5 eval_scc_type_sound_mutual) >>
  disch_then (qspecl_then [`env`, `es`, `res`, `es'`] mp_tac) >>
  (impl_tac >- gvs[]) >> strip_tac >>
  `outcomes_accounts_typed es'.outcomes` by
    (rw[outcomes_accounts_typed_def] >>
     drule (cj 5 eval_outcome_suffix_mutual) >> strip_tac >>
     drule_then irule outcome_suffix_EVERY >>
     gvs[outcomes_accounts_typed_def]) >>
  rename1 `type_place_expr env e = SOME (HashMapT kt vty)` >>
  qpat_x_assum `!vt. type_place_expr env e = SOME vt ==> _`
    (qspec_then `HashMapT kt vty` mp_tac) >>
  simp[] >> Cases_on `res` >> gvs[] >> metis_tac[]
QED

Theorem expr_map_pre_res_ok:
  !cenv cx env e es res es'.
    expr_map_pre cenv cx env e es /\ eval_expr cx e es = (res, es') ==>
    expr_map_res_ok res
Proof
  rpt strip_tac >> drule_all expr_map_pre_eval_result >> strip_tac >>
  Cases_on `res` >> gvs[expr_map_res_ok_def] >>
  drule (cj 1 eval_expr_no_control) >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[no_control_exc_def, no_type_error_result_def]
  >~ [`Error err`] >- (Cases_on `err` >> gvs[])
QED

Theorem expr_map_pre_checked_type:
  expr_map_pre cenv cx env obj es /\
  place_type cenv obj = MapPT kt vt ==>
  type_place_expr env obj = SOME (HashMapT kt vt)
Proof
  strip_tac >>
  `place_map_tables_agree_on_defined cenv env /\
   ?bkt bvt. type_place_expr env obj = SOME (HashMapT bkt bvt)` by
    gvs[expr_map_pre_def, expr_sim_inv_def] >>
  drule_all place_type_checked_place_on_defined >>
  simp[value_type_place_def] >> strip_tac >> gvs[]
QED

Theorem mapping_subscript_index_pre:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt /\
  eval_expr cx obj es = (INL bres, em) ==>
  expr_map_pre cenv cx env obj es /\
  expr_sim_inv cenv cx env em /\
  expr_body_pre cenv cx env idx em
Proof
  strip_tac >>
  `expr_map_pre cenv cx env obj es` by
    metis_tac[expr_body_pre_map_subscript_base, expr_map_pre_subscript_base] >>
  drule_all expr_map_pre_eval_result >> strip_tac >>
  simp[] >> irule expr_subscript_pre_index >>
  simp[] >> qexistsl_tac [`ann`, `es`, `obj`] >> simp[]
QED

Theorem expr_map_pre_gas_obs[simp]:
  expr_map_pre cenv cx env e (es with gas_obs := gs) <=>
  expr_map_pre cenv cx env e es
Proof
  simp[expr_map_pre_def]
QED

Theorem mapping_subscript_marked_index_pre:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt /\
  gas_marked_exec memory (ctx, func) (eval_expr cx obj)
    (es, s0) marks (INL tv) mid (OK t) ==>
  expr_body_pre cenv cx env idx (mid with gas_obs := []) /\
  ?s u. eval_expr cx obj s = (INL tv, u)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `eval_expr cx obj
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL tv, mid with gas_obs := [])` by
    (qpat_x_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     simp[gas_marked_exec_def] >>
     disch_then (CONJUNCTS_THEN2 (qspec_then `[]` mp_tac) kall_tac) >>
     simp[]) >>
  conj_tac
  >- (drule_at (Pat `eval_expr _ _ _ = _`) (cj 3 mapping_subscript_index_pre) >>
      simp[] >> disch_then irule >>
      conj_tac >- (goal_assum (drule_at Any)) >>
      qexists `ann` >> simp[]) >>
  metis_tac[]
QED

Theorem mapping_declared_key_evaluates[local]:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt ==>
  ?tv. evaluate_type (get_tenv cx) kt = SOME tv
Proof
  strip_tac >>
  `expr_map_pre cenv cx env obj es` by
    metis_tac[expr_body_pre_map_subscript_base, expr_map_pre_subscript_base] >>
  drule_all expr_map_pre_checked_type >> strip_tac >>
  `env_consistent env cx es` by
    fs[expr_map_pre_def, expr_sim_inv_def] >>
  drule_all vyperTypeEvalCaseProofsTheory.type_place_expr_well_formed_vtype_stmt >>
  simp[well_formed_vtype_def, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
  `env.type_defs = get_tenv cx` by
    fs[vyperTypeInvariantsTheory.env_consistent_def,
       vyperTypeInvariantsTheory.env_context_consistent_def] >>
  simp[]
QED

Theorem mapping_subscript_key_type:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt ==>
  arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt
Proof
  strip_tac >>
  `expr_map_pre cenv cx env obj es` by
    metis_tac[expr_body_pre_map_subscript_base, expr_map_pre_subscript_base] >>
  drule_all expr_map_pre_checked_type >> strip_tac >>
  gvs[expr_body_pre_split_def, expr_body_pre_mods_def, expr_map_pre_def, Once well_typed_expr_def,
      subscript_vtype_def, AllCaseEqs()] >>
  `place_map_tables_agree_on_defined cenv env /\
   (!nsid ty. FLOOKUP env.bare_globals nsid = SOME ty ==>
              cenv.ce_hashmap_info nsid = NONE)` by
    gvs[expr_sim_inv_def] >>
  drule_all place_type_well_typed_on_defined >> simp[]
QED

Theorem mapping_subscript_key_typed:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt /\
  eval_expr cx obj es = (INL bres,em) /\
  (do ir <- eval_expr cx idx; read_result cx ir od) em = (INL kv,en) ==>
  expr_sim_inv cenv cx env en /\ arg_type_fits (expr_type idx) kt /\
  hashmap_key_type kt /\
  ?tv. evaluate_type (get_tenv cx) kt = SOME tv /\ value_has_type tv kv
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `expr_body_pre cenv cx env idx em` by
    metis_tac[mapping_subscript_index_pre] >>
  `arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt` by
    metis_tac[mapping_subscript_key_type] >>
  drule_all expr_body_pre_eval >> strip_tac >>
  drule_all mapping_declared_key_evaluates >> strip_tac >>
  gvs[vyperTypeExprResultTheory.expr_result_typed_def,
      vyperTypeExprSoundnessTheory.expr_runtime_typed_def,
      vyperTypeExprSoundnessTheory.value_runtime_typed_def,
      vyperTypeInvariantsTheory.value_result_typed_def] >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_sim_inv_def, vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >>
  metis_tac[cj 1 vyperTypeArgFitsTheory.arg_type_fits_value_has_type]
QED

Theorem mapping_subscript_marked_success:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt /\
  gas_marked_exec memory (ctx,func) (eval_expr cx obj)
    (es,s0) left (INL bres) mid (OK t) /\
  gas_marked_exec memory (ctx,func)
    (bind (eval_expr cx idx) (read_result cx))
    (mid with gas_obs := [],t) right (INL kv) fin (OK u) ==>
  expr_sim_inv cenv cx env (fin with gas_obs := []) /\
  arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\
  (?tv. evaluate_type (get_tenv cx) kt = SOME tv /\ value_has_type tv kv) /\
  MAP FDOM es.scopes = MAP FDOM mid.scopes /\
  MAP FDOM mid.scopes = MAP FDOM fin.scopes
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `expr_body_pre cenv cx env idx (mid with gas_obs := [])` by
    (drule_all mapping_subscript_marked_index_pre >> simp[]) >>
  `arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt` by
    (drule_all mapping_subscript_key_type >> simp[]) >>
  `bind (eval_expr cx idx) (read_result cx)
     (mid with gas_obs := gas_explicit right t.vs_gas_readings) =
     (INL kv,fin with gas_obs := [])` by
    (qpat_assum `gas_marked_exec _ _ (bind _ _) _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >>
     disch_then (CONJUNCTS_THEN2 (qspec_then `[]` mp_tac) kall_tac) >> simp[]) >>
  `expr_body_pre cenv cx env idx
     (mid with gas_obs := gas_explicit right t.vs_gas_readings)` by
    (qpat_x_assum `expr_body_pre _ _ _ idx _` mp_tac >> simp[]) >>
  drule_at (Pat `bind _ _ _ = _`)
    (SRULE [SF ETA_ss] exprSimSourceTheory.expr_body_pre_eval) >>
  disch_then (qspecl_then [`cenv`, `env`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by
    (drule (SRULE [SF ETA_ss] exprBopSimPropsTheory.bop_marked_scopes_dom) >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `gas_marked_exec _ _ (eval_expr _ _) _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >>
     disch_then (CONJUNCTS_THEN2 (qspec_then `[]` mp_tac) kall_tac) >>
     simp[] >> disch_then (mp_tac o MATCH_MP vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom) >> simp[]) >>
  drule_all mapping_declared_key_evaluates >> strip_tac >>
  gvs[vyperTypeExprResultTheory.expr_result_typed_def,
      vyperTypeExprSoundnessTheory.expr_runtime_typed_def,
      vyperTypeExprSoundnessTheory.value_runtime_typed_def,
      vyperTypeInvariantsTheory.value_result_typed_def] >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_sim_inv_def, vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >>
  metis_tac[cj 1 vyperTypeArgFitsTheory.arg_type_fits_value_has_type]
QED

Theorem mapping_subscript_selection_success:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt ==>
  ?tv ee'. ee' = ee with storage_trace := ee'.storage_trace /\
  !tail.
    select_result cx (expr_type obj) (HashMapRef tr slot kt vt)
      (ValueSubscript kv) (ee with gas_obs := tail) =
    (INL tv,ee' with gas_obs := tail)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `expr_map_pre cenv cx env obj es` by
    metis_tac[expr_body_pre_map_subscript_base, expr_map_pre_subscript_base] >>
  drule_all expr_map_pre_checked_type >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_map_pre_def, expr_sim_inv_def,
        vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >>
  `~well_typed_expr env obj` by
    (strip_tac >>
     `place_map_tables_agree_on_defined cenv env /\
      (!nsid ty. FLOOKUP env.bare_globals nsid = SOME ty ==>
                 cenv.ce_hashmap_info nsid = NONE)` by
       gvs[expr_map_pre_def, expr_sim_inv_def] >>
     drule_all place_type_well_typed_on_defined >> simp[]) >>
  Cases_on `vt`
  >- (rename1 `MapPT kt (Type leaf)` >>
      `ann = leaf /\ well_formed_type env.type_defs leaf` by
        (gvs[expr_body_pre_split_def, expr_body_pre_mods_def, expr_map_pre_def, well_typed_expr_def,
             subscript_vtype_def, AllCaseEqs()]) >>
      gvs[well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
      rename1 `evaluate_type (get_tenv cx) leaf = SOME leaf_tv` >>
      qexistsl_tac
        [`PlaceR (StoragePlace tr (hashmap_slot slot (encode_hashmap_key kt kv)) leaf_tv)`,
         `ee with storage_trace := ee.storage_trace ++
           [StorageRoot tr (w2n (hashmap_slot slot (encode_hashmap_key kt kv))) leaf_tv]`] >>
      qpat_assum `evaluate_type _ leaf = SOME leaf_tv`
        (fn th => simp[MATCH_MP select_result_hashmap_leaf th])) >>
  rename1 `MapPT kt (HashMapT next_key next_value)` >>
  qexistsl_tac
    [`HashMapRef tr (hashmap_slot slot (encode_hashmap_key kt kv)) next_key next_value`, `ee`] >>
  simp[vyperHashMapStorageTheory.select_result_hashmap_nested]
QED

Theorem forced_then_outcome_exec:
  gas_outcome memory tops (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s0)
    (\H res ee t. ?v. res = INL v /\ P H v ee t)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r) /\
  (!marks v mid t.
    gas_marked_exec memory (ctx,func)
      (bind (eval_expr cx e) (read_result cx)) (es,s0)
      marks (INL v) mid (OK t) /\
    valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      P H v (mid with gas_obs := []) t) ==>
    ?res ee' r.
      (!tail. k v (mid with gas_obs := tail) =
              (res,ee' with gas_obs := tail)) /\
      gas_marked_path memory ctx func t 0 r /\
      ((?t'. r = OK t' /\
        !H. valid_horizon cx st0 H ee'.storage_trace ==>
          Q H res (ee' with gas_obs := []) t') \/
       (exit_result r /\
        !H. valid_horizon cx st0 H ee'.storage_trace ==>
          R H res (ee' with gas_obs := []) r))) /\
  (!H ex ee r. expr_exit (INR ex : value + exception) r /\
             halt_exit H cx ee (INR ex : value + exception) r ==>
             R H (INR ex) ee r) /\
  (!v. storage_trace_frame (k v)) ==>
  gas_outcome memory tops (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx)) k) (es,s0) Q R
Proof
  strip_tac >>
  match_mp_tac (Q.SPECL
    [`\H res ee t. ?v. res = INL v /\ P H v ee t`,
     `\H res ee r. expr_exit res r /\ halt_exit H cx ee res r`]
    (Q.GENL [`P`, `Exit`] counted_outcome_bind_exec)) >>
  BETA_TAC >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (rpt strip_tac >> gvs[] >> metis_tac[])
  >- (rpt strip_tac >> Cases_on `res`
      >- fs[expr_exit_def] >>
      gvs[] >> metis_tac[])
  >- (map_every qx_gen_tac [`marks`, `v`, `mid`, `t`] >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
        (assume_tac o SIMP_RULE (srw_ss()) []) >>
      reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
      >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
          irule gas_bad_storage_at_initial >> simp[]) >>
      `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
         mid.storage_trace` by fs[storage_trace_domain_def] >>
      qpat_x_assum `!marks v mid t. _`
        (qspecl_then [`marks`, `v`, `mid`, `t`] mp_tac) >>
      (impl_tac >- simp[]) >> strip_tac >>
      `gas_marked_exec memory (ctx,func) (k v)
         (mid with gas_obs := [],t) [] res ee' r` by
        fs[gas_marked_exec_def] >>
      rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >>
      disj2_tac >> disj1_tac >> rewrite_tac[gas_summary_at_def] >>
      qexistsl_tac [`res`, `ee'`, `r`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      fs[])
  >- (rpt strip_tac >>
      ONCE_REWRITE_TAC [ignore_bind_def] >>
      ONCE_REWRITE_TAC [bind_assoc] >>
      irule gas_exempt_cert_bind_value >>
      qexistsl_tac [`mid`, `t`, `v`] >> simp[GSYM ignore_bind_def])
  >- (rpt strip_tac >>
      ONCE_REWRITE_TAC [ignore_bind_def] >>
      ONCE_REWRITE_TAC [bind_assoc] >>
      irule gas_exempt_cert_error_value >> simp[GSYM ignore_bind_def]) >>
  first_assum ACCEPT_TAC
QED

Theorem gas_outcome_conseq:
  gas_outcome memory tops p cx st0 source start Q R /\
  (!H res ee t. Q H res ee t ==> Q' H res ee t) /\
  (!H res ee r. R H res ee r ==> R' H res ee r) ==>
  gas_outcome memory tops p cx st0 source start Q' R'
Proof
  PairCases_on `p` >> PairCases_on `start` >>
  pure_rewrite_tac[gas_outcome_def, gas_summary_at_def] >>
  metis_tac[]
QED

Triviality lower_mapping_key_routes:
  lower_mapping_key compile_expr cenv kt idx sm = (hashed,sp) ==>
  (?key sn. lower_value compile_expr cenv (expr_type idx) idx sm = (key,sn) /\
    (if is_bytestring_type kt then compile_keccak256_key key F sn
     else (key,sn)) = (hashed,sp)) \/
  (is_bytestring_type kt /\
   ?h. bytestring_literal_hash idx = SOME h /\ hashed = Lit h /\ sp = sm)
Proof
  Cases_on `is_bytestring_type kt` >> simp[lower_mapping_key_def] >>
  Cases_on `bytestring_literal_hash idx` >>
  Cases_on `lower_value compile_expr cenv (expr_type idx) idx sm` >>
  gvs[comp_bind_def, comp_return_def, compile_bytestring_hash_def,
      compile_keccak256_key_def]
QED

Triviality mapping_key_runtime_extends:
  lower_value compile_expr cenv (expr_type idx) idx sm = (key,sn) /\
  (if is_bytestring_type kt then compile_keccak256_key key F sn
   else (key,sn)) = (hashed,sp) ==>
  cs_extends sm sn /\ sm.cs_next_var <= sn.cs_next_var /\
  sm.cs_next_id <= sn.cs_next_id /\ cs_extends sn sp
Proof
  strip_tac >> drule (cj 2 compile_expr_grows) >> simp[] >>
  Cases_on `is_bytestring_type kt` >> gvs[cs_extends_refl] >>
  qspecl_then [`key`, `F`, `sn`] mp_tac ci_mono_compile_keccak256_key >>
  simp[ci_mono_def]
QED

Triviality mapping_literal_key:
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt /\
  eval_expr cx obj es = (INL bres,em) /\
  is_bytestring_type kt /\ bytestring_literal_hash idx = SOME h ==>
  ?kv. (!s. bind (eval_expr cx idx) (read_result cx) s = (INL kv,s)) /\
    expr_sim_inv cenv cx env em /\ arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\
    (?tv. evaluate_type (get_tenv cx) kt = SOME tv /\ value_has_type tv kv) /\
    h = encode_hashmap_key kt kv
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `kv` assume_tac)) >>
  qexists_tac `kv` >>
  qpat_x_assum `(!es. bind _ _ es = _) /\ _` (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qpat_assum `!s. bind _ _ s = _` (qspec_then `em` assume_tac) >>
  drule_all (SRULE [SF ETA_ss] mapping_subscript_key_typed) >> strip_tac >> simp[] >>
  qpat_x_assum `is_bytestring_type _`
    (strip_assume_tac o REWRITE_RULE [exprSimConvertBytesTheory.bytestring_type_cases]) >>
  qpat_x_assum `(?bs. _) \/ (?str. _)` strip_assume_tac >>
  gvs[vyperValueTheory.evaluate_type_def, vyperTypingTheory.value_has_type_def,
      vyperStorageTheory.encode_hashmap_key_def, vyperMiscTheory.n2w_o_ORD_eq,
      byteTheory.word_of_bytes_be_def]
QED

(* With a literal key the counted path starts immediately after the base. *)
Triviality mapping_literal_suffix_horizons:
  compile_mapping_subscript bop (Lit h) sm = (slot,sb) /\
  (!x. bop = Var x ==> not_fresh_at sm x) /\
  eval_operand bop t = SOME base_slot /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sm /\
  fn_has_code sm sb func /\ ~t.vs_halted /\
  t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  valid_horizon cx st0 Hm m.storage_trace /\
  (!H. valid_horizon cx st0 H m.storage_trace ==> stmt_state_rel H ctx func cenv cx m t) ==>
  ?u. gas_marked_path F ctx func t 0 (OK u) /\
      eval_operand slot u = SOME (hashmap_slot base_slot h) /\
      (!H. valid_horizon cx st0 H m.storage_trace ==> stmt_state_rel H ctx func cenv cx m u) /\
      wb_frame cenv m m sm t u /\ pure_frame cenv func m sm t u /\
      u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts
Proof
  strip_tac >>
  `eval_operand (Lit h) t = SOME h` by simp[eval_operand_def] >>
  `stmt_state_rel Hm ctx func cenv cx m t` by simp[] >>
  drule_all (SRULE [] (Q.INST [`key` |-> `Lit h`, `H` |-> `Hm`]
    compile_mapping_subscript_frame)) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sm sb) t = OK raw` >>
  drule_all targetSubscriptMappingTheory.target_mapping_run_path >> strip_tac >>
  `!H. valid_horizon cx st0 H m.storage_trace ==> stmt_state_rel H ctx func cenv cx m raw` by
    (gen_tac >> strip_tac >>
     `stmt_state_rel H ctx func cenv cx m t` by simp[] >>
     drule_all (SRULE [] (Q.INST [`key` |-> `Lit h`]
       compile_mapping_subscript_frame)) >> strip_tac >> gvs[]) >>
  qexists_tac `raw with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  simp[stmt_state_rel_inst_idx, instIdxIndepTheory.eval_op_inst_idx] >>
  qpat_x_assum `wb_frame _ _ _ _ _ _` mp_tac >>
  simp[loweringPostsTheory.wb_frame_def, lookup_var_def] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

Triviality mapping_subscript_frames:
  stmt_state_rel H ctx func cenv cx es s0 /\ local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  wb_frame cenv es em sa s0 t /\ wb_frame cenv em ef sm t out /\
  (~expr_has_effect obj ==> pure_frame cenv func es sa s0 t) /\
  (~expr_has_effect idx ==> pure_frame cenv func em sm t out) ==>
  wb_frame cenv es ef sa s0 out /\
  (~expr_has_effect (Subscript ann obj idx) ==> pure_frame cenv func es sa s0 out)
Proof
  strip_tac >>
  `MAP FDOM es.scopes = MAP FDOM em.scopes` by
    (qpat_assum `wb_frame cenv es _ _ _ _`
       (strip_assume_tac o REWRITE_RULE
          [loweringPostsTheory.wb_frame_def, loweringPostsTheory.locals_kept_def]) >>
     simp[]) >>
  conj_tac >- (drule_all exprSimWordArgsTheory.wb_frame_trans >> simp[]) >>
  simp[loweringPostsTheory.expr_has_effect_thm] >> strip_tac >>
  match_mp_tac exprSimPropsTheory.pure_frame_trans >>
  qexistsl_tac [`em`, `sm`, `t`] >>
  fs[loweringPostsTheory.wb_frame_def]
QED

Theorem compile_mapping_subscript_outcome:
  expr_map_case nocalls ctx func cenv cx obj /\
  (!s tv t. eval_expr cx obj s = (INL tv,t) ==>
            expr_sim_case nocalls ctx func cenv cx idx) /\
  (expr_body_pre cenv cx env (Subscript ann obj idx) es \/
   expr_map_pre cenv cx env (Subscript ann obj idx) es) /\
  place_type cenv obj = MapPT kt vt /\
  (nocalls ==> int_calls_expr (Subscript ann obj idx) = []) /\
  compile_expr cenv ty (Subscript ann obj idx) sa = (vv,sb) /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\
    storage_well_formed_on cx es (FST H)) /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
  gas_admissible (eval_expr cx (Subscript ann obj idx)) A es /\
  (!ex. A (INR ex) ==> expr_map_res_ok (INR ex)) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (eval_expr cx (Subscript ann obj idx)) (es,s0)
    (\H res ee t. ?tr base_slot kv tv tp p ef.
       res = INL tv /\
       storage_mapping_region cx tr base_slot (HashMapT kt vt) /\
       select_result cx (expr_type obj) (HashMapRef tr base_slot kt vt)
         (ValueSubscript kv) ef = (INL tv,ee) /\
       valid_horizon cx st0 H ee.storage_trace /\
       storage_well_formed_on cx ee (FST H) /\
       arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\
       (?key_ty. evaluate_type (get_tenv cx) kt = SOME key_ty /\
                 value_has_type key_ty kv) /\
       expr_sim_inv cenv cx env ee /\ vv = LocatedValue tp p /\
       p.ptr_location = slot_loc tr /\
       eval_operand p.ptr_operand t =
         SOME (hashmap_slot base_slot (encode_hashmap_key kt kv)) /\
       stmt_state_rel H ctx func cenv cx ee t /\ wb_frame cenv es ee sa s0 t /\
       (~expr_has_effect (Subscript ann obj idx) ==>
          pure_frame cenv func es sa s0 t) /\
       t.vs_current_bb = sb.cs_current_bb /\
       t.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac strip_assume_tac))) >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[evaluate_storage_trace_frame]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[storage_trace_domain_def]) >>
  `stmt_state_rel H0 ctx func cenv cx es s0` by simp[] >>
  `expr_map_pre cenv cx env obj es` by
    metis_tac[expr_body_pre_map_subscript_base, expr_map_pre_subscript_base] >>
  `type_place_expr env obj = SOME (HashMapT kt vt)` by
    (drule_all expr_map_pre_checked_type >> simp[]) >>
  qpat_assum `type_place_expr _ obj = _`
    (strip_assume_tac o Q.SPECL [`cenv`, `idx`, `cx`] o
     MATCH_MP map_base_no_overlap) >>
  drule_all compile_expr_mapping_subscript_parts >> strip_tac >>
  drule lower_mapping_key_routes >> disch_then assume_tac >>
  `cs_extends sa sm /\ sa.cs_next_var <= sm.cs_next_var /\
   sa.cs_next_id <= sm.cs_next_id` by
    (drule (cj 1 compile_expr_grows) >> simp[]) >>
  `cs_extends sp sb` by
    (qspecl_then [`vv_operand bvv`, `hashed`, `sp`] mp_tac
       ci_mono_compile_mapping_subscript >> simp[ci_mono_def]) >>
  `cs_extends sm sb` by
    (qpat_assum `(?key sn. _) \/ _` strip_assume_tac
     >- (drule_all mapping_key_runtime_extends >>
         metis_tac[cs_extends_trans]) >>
     gvs[]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> simp[]) >>
  qpat_assum `compile_expr _ _ obj _ = _`
    (mp_then Any mp_tac (cj 1 exprOperandVarTheory.compiler_compile_var)) >>
  simp[] >> disch_then assume_tac >>
  `type_place_expr env obj = SOME (HashMapT kt vt)` by
    (drule_all expr_map_pre_checked_type >> simp[]) >>
  drule_all compile_mapping_operand_not_label >> disch_then assume_tac >>
  `gas_admissible (eval_expr cx obj) expr_map_res_ok es` by
    (irule subscript_result_base_admissible >>
     qexistsl_tac [`A`, `ann`, `idx`] >> simp[]) >>
  `nocalls ==> int_calls_expr obj = []` by
    metis_tac[int_calls_subscript_operands] >>
  `expr_map_sim ctx func cenv cx ty obj es` by
    (qpat_x_assum `expr_map_case _ _ _ _ _ _` mp_tac >>
     simp[expr_map_case_def] >> disch_then irule >> simp[] >>
     qexists `env` >> simp[]) >>
  qpat_x_assum `expr_map_sim _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_map_sim_def] >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `bvv`, `s0`] mp_tac) >>
  (impl_tac >- simp[]) >>
  qpat_assum `~subscript_reads_base _ _ _` (fn th =>
    rewrite_tac[MATCH_MP eval_expr_subscript_bind th]) >>
  disch_then (mp_then Any match_mp_tac gas_outcome_bind_result_exec) >>
  conj_tac
  >- (rpt gen_tac >> simp[] >> rpt strip_tac >> simp[]) >>
  conj_tac
  >- (rpt gen_tac >> Cases_on `res` >> simp[expr_exit_def]) >>
  reverse conj_tac
  >- simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
           storage_trace_frame_read_result, storage_trace_frame_select] >>
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >>
      simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
           storage_trace_frame_read_result, storage_trace_frame_select]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  BETA_TAC >> pure_rewrite_tac[sumTheory.INL_11] >> strip_tac >>
  rename1 `v = HashMapRef tr base_slot bkt bvt` >>
  `wb_frame cenv es (mid with gas_obs := []) sa s0 t` by
    (pure_rewrite_tac[loweringPostsTheory.wb_frame_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!x w. not_fresh_at sa x /\ _ ==> _` kall_tac >>
  qpat_x_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _` kall_tac >>
  qpat_x_assum `!aid off sz. _ ==> mem_bytes_at _ _ t.vs_memory = _` kall_tac >>
  qpat_x_assum `locals_kept cenv es (mid with gas_obs := []) s0 t` kall_tac >>
  `expr_body_pre cenv cx env idx (mid with gas_obs := []) /\
   ?s u. eval_expr cx obj s = (INL v,u)` by
    (drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)
       mapping_subscript_marked_index_pre >>
     disch_then irule >> simp[] >>
     qexists `ann` >> simp[]) >>
  `expr_sim_case nocalls ctx func cenv cx idx` by metis_tac[] >>
  `eval_expr cx obj
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL v, mid with gas_obs := [])` by
    (qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >>
     disch_then (CONJUNCTS_THEN2 (qspec_then `[]` mp_tac) kall_tac) >> simp[]) >>
  `type_place_expr env obj = SOME (HashMapT kt vt)` by
    (drule_all expr_map_pre_checked_type >> simp[]) >>
  `bkt = kt /\ bvt = vt` by
    (qpat_assum `eval_expr _ _ (_ with gas_obs := _) = _`
       (mp_then Any mp_tac expr_map_pre_eval_result) >>
     disch_then (qspecl_then [`cenv`, `env`] mp_tac) >>
     simp[] >> strip_tac >>
     first_x_assum (qspec_then `HashMapT kt vt` mp_tac) >>
     simp[eval_result_typed_def]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx (mid with gas_obs := []) t /\
     storage_well_formed_on cx (mid with gas_obs := []) (FST H)` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     BETA_TAC >> strip_tac >> gvs[]) >>
  `~t.vs_halted` by
    (qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     drule gas_marked_path_exec >> strip_tac >>
     drule gas_path_normal >> simp[]) >>
  qpat_x_assum `(?key sn. _) \/ _` strip_assume_tac
  >- (
  drule_all mapping_key_runtime_extends >> strip_tac >>
  `fn_has_code sm sn func /\ fn_has_code sn sb func /\ fn_has_code sp sb func` by
    (imp_res_tac cs_extends_trans >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  drule exprOperandVarTheory.compile_lower_value_var >>
  simp[] >> disch_then assume_tac >>
  `gas_admissible (bind (eval_expr cx idx) (read_result cx))
     expr_res_ok (mid with gas_obs := [])` by
    (qpat_assum `~subscript_reads_base _ _ _`
       (irule o MATCH_MP subscript_result_index_admissible) >>
     goal_assum (drule_at Any) >>
     qexistsl_tac [`A`, `ann`] >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> simp[]) >>
  `~t.vs_halted` by
    (qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     drule gas_marked_path_exec >> strip_tac >>
     drule gas_path_normal >> simp[]) >>
  `nocalls ==> int_calls_expr idx = []` by
    metis_tac[int_calls_subscript_operands] >>
  `expr_body_pre cenv cx env idx mid` by
    (qpat_assum `expr_body_pre cenv cx env idx (mid with gas_obs := [])`
       (ACCEPT_TAC o REWRITE_RULE [expr_body_pre_gas_obs])) >>
  `expr_sim ctx func cenv cx (expr_type idx) idx (mid with gas_obs := [])` by
    (qpat_x_assum `expr_sim_case _ _ _ _ _ _` mp_tac >>
     simp[expr_sim_case_def] >> disch_then irule >> simp[] >>
     qexists `env` >>
     qpat_x_assum `expr_body_pre _ _ _ idx (mid with gas_obs := [])` mp_tac >> simp[]) >>
  qpat_x_assum `expr_sim _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_def] >>
  disch_then (qspecl_then [`st0`, `sm`, `sn`, `key`, `t`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then assume_tac >>
  qmatch_goalsub_abbrev_tac `gas_outcome _ _ _ _ _ _ (start,t)` >>
  match_mp_tac (BETA_RULE (Q.SPEC
    `\H kv ee u. expr_post H ctx func cenv cx idx
       (mid with gas_obs := []) sm sn t ee kv key u /\
       u.vs_current_bb = sn.cs_current_bb /\
       u.vs_inst_idx = LENGTH sn.cs_current_insts`
    (Q.GEN `P` forced_then_outcome_exec))) >>
  conj_tac >- (simp[Abbr `start`] >> first_assum ACCEPT_TAC) >>
  reverse conj_tac
  >- (simp[storage_trace_frame_select] >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      rpt gen_tac >> Cases_on `ex` >> Cases_on `r` >>
      simp[expr_exit_def, halt_exit_def] >>
      rename1 `Error err` >> Cases_on `err` >>
      simp[expr_exit_def, halt_exit_def]) >>
  simp[Abbr `start`] >>
  map_every qx_gen_tac [`imarks`, `kv`, `fin`, `it`] >> strip_tac >>
  `expr_sim_inv cenv cx env (fin with gas_obs := []) /\
   arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\
   (?key_ty. evaluate_type (get_tenv cx) kt = SOME key_ty /\
             value_has_type key_ty kv) /\
   MAP FDOM es.scopes = MAP FDOM mid.scopes /\
   MAP FDOM mid.scopes = MAP FDOM fin.scopes` by
    (drule_all mapping_subscript_marked_success >> simp[]) >>
  `?selected selected_state. selected_state = fin with storage_trace := selected_state.storage_trace /\
   !tail.
     select_result cx (expr_type obj) (HashMapRef tr base_slot kt vt)
       (ValueSubscript kv) (fin with gas_obs := tail) =
     (INL selected,selected_state with gas_obs := tail)` by
    (irule mapping_subscript_selection_success >>
     qexistsl_tac [`ann`, `cenv`, `env`, `es`, `idx`] >> simp[]) >>

  `fn_has_code sn sb func` by metis_tac[fragExecTheory.fn_has_code_split] >>
  `~it.vs_halted` by
    (qpat_assum `gas_marked_exec _ _ _ _ imarks _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     drule gas_marked_path_exec >> strip_tac >>
     drule gas_path_normal >> simp[]) >>
  `eval_operand (vv_operand bvv) t = SOME base_slot` by
    gvs[contextTheory.vv_operand_def] >>
  `bind (eval_expr cx idx) (read_result cx)
     (mid with gas_obs := gas_explicit imarks t.vs_gas_readings) =
     (INL kv,fin with gas_obs := [])` by
    (qpat_assum `gas_marked_exec _ _ _ _ imarks _ _ _` mp_tac >>
     pure_rewrite_tac[gas_marked_exec_def] >>
     disch_then (CONJUNCTS_THEN2 (qspec_then `[]` mp_tac) kall_tac) >> simp[]) >>
  `!H. valid_horizon cx st0 H fin.storage_trace ==>
     expr_post H ctx func cenv cx idx (mid with gas_obs := []) sm sn t
       (fin with gas_obs := []) kv key it /\
     stmt_state_rel H ctx func cenv cx (mid with gas_obs := []) t` by
    (gen_tac >> disch_tac >>
     `valid_horizon cx st0 H mid.storage_trace` by
       (qpat_assum `vyperState$bind _ _ _ = _`
          (mp_then (Pos (el 2)) mp_tac valid_horizon_frame) >>
        simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
             storage_trace_frame_read_result]) >>
     conj_tac
     >- (qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> _`
           (qspec_then `H` mp_tac) >>
         (impl_tac >- first_assum ACCEPT_TAC) >>
         BETA_TAC >> strip_tac >> gvs[]) >>
     simp[]) >>
  `expr_body_pre cenv cx env idx
     (mid with gas_obs := gas_explicit imarks t.vs_gas_readings)` by
    (qpat_assum `expr_body_pre cenv cx env idx mid`
       (fn th => simp[expr_body_pre_gas_obs, th])) >>
  `?actual_tv. evaluate_type (get_tenv cx) (expr_type idx) = SOME actual_tv /\
     value_has_type actual_tv kv` by
    (drule_all (SRULE [SF ETA_ss] expr_body_pre_eval) >> strip_tac >>
     fs[vyperTypeExprResultTheory.expr_result_typed_def,
        vyperTypeExprSoundnessTheory.expr_runtime_typed_def,
        vyperTypeInvariantsTheory.value_result_typed_def,
        expr_sim_inv_def, vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >> metis_tac[]) >>
  drule_all arg_type_fits_hashmap_key >> strip_tac >>
  `?out. gas_marked_path F ctx func it 0 (OK out) /\
     eval_operand slot out = SOME (hashmap_slot base_slot (encode_hashmap_key kt kv)) /\
     (!H. valid_horizon cx st0 H fin.storage_trace ==>
       stmt_state_rel H ctx func cenv cx (fin with gas_obs := []) out) /\
     wb_frame cenv (mid with gas_obs := []) (fin with gas_obs := []) sm t out /\
     (~expr_has_effect idx ==>
        pure_frame cenv func (mid with gas_obs := []) sm t out) /\
     out.vs_current_bb = sb.cs_current_bb /\
     out.vs_inst_idx = LENGTH sb.cs_current_insts` by
    (simp[] >>
     qpat_assum `!v. encode_hashmap_key (expr_type idx) v = encode_hashmap_key kt v`
       (fn eq => match_mp_tac (REWRITE_RULE [eq] (SRULE [] (Q.INST
       [`en` |-> `fin with gas_obs := []`,
        `em` |-> `mid with gas_obs := []`,
        `H0` |-> `storage_trace_horizon fin.storage_trace`,
        `base_op` |-> `vv_operand bvv`, `tv` |-> `actual_tv`,
        `kt` |-> `expr_type idx`]
       (INST_TYPE [alpha |-> ``:256``]
          compile_mapping_index_success_tail_horizons))))) >>
     fs[] >> metis_tac[]) >>
  `wb_frame cenv es (fin with gas_obs := []) sa s0 out` by
    (irule (Q.INST [`H` |-> `H0`]
       (INST_TYPE [alpha |-> ``:256``] exprSimWordArgsTheory.wb_frame_trans)) >>
     qpat_assum `wb_frame cenv es (mid with gas_obs := []) sa s0 t`
       (irule_at Any) >>
     qpat_assum `wb_frame cenv (mid with gas_obs := []) _ sm t out`
       (irule_at Any) >>
     qpat_assum `stmt_state_rel H0 _ _ _ _ es s0` (irule_at Any) >> simp[]) >>
  `~expr_has_effect (Subscript ann obj idx) ==> pure_frame cenv func es sa s0 out` by
    (rewrite_tac[loweringPostsTheory.expr_has_effect_thm, DE_MORGAN_THM] >>
     strip_tac >>
     `pure_frame cenv func es sa s0 t` by
       (qpat_x_assum `~expr_has_effect obj ==> _` mp_tac >> simp[]) >>
     `pure_frame cenv func (mid with gas_obs := []) sm t out` by
       (qpat_x_assum `~expr_has_effect idx ==> _` mp_tac >> simp[]) >>
     `!aid b. FLOOKUP t.vs_allocas aid = SOME b ==>
              FLOOKUP out.vs_allocas aid = SOME b` by
       (qpat_assum `wb_frame cenv _ _ sm t out` mp_tac >>
        pure_rewrite_tac[loweringPostsTheory.wb_frame_def] >>
        strip_tac >> first_assum ACCEPT_TAC) >>
     `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
            lookup_var x t = SOME w` by
       (qpat_assum `wb_frame cenv es _ sa s0 t` mp_tac >>
        pure_rewrite_tac[loweringPostsTheory.wb_frame_def] >>
        strip_tac >> first_assum ACCEPT_TAC) >>
     match_mp_tac exprSimPropsTheory.pure_frame_trans >>
     qexistsl_tac [`mid with gas_obs := []`, `sm`, `t`] >> simp[]) >>
  `storage_mapping_region cx tr base_slot (HashMapT kt vt)` by
    (qpat_x_assum `storage_mapping_region _ _ _ _` mp_tac >> simp[]) >>
  qexistsl_tac [`INL selected`, `selected_state`, `OK out`] >>
  conj_tac >- simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  disj1_tac >> qexists_tac `out` >> simp[] >> rpt strip_tac >>
  `select_result cx (expr_type obj) (HashMapRef tr base_slot kt vt)
     (ValueSubscript kv) (fin with gas_obs := []) =
     (INL selected,selected_state with gas_obs := [])` by simp[] >>
  `valid_horizon cx st0 H fin.storage_trace` by
    (qpat_assum `select_result _ _ _ _ _ = _`
       (mp_then (Pos (el 2)) mp_tac valid_horizon_frame) >>
     simp[storage_trace_frame_select]) >>
  `stmt_state_rel H ctx func cenv cx (fin with gas_obs := []) out /\
   storage_well_formed_on cx (fin with gas_obs := []) (FST H)` by
    (conj_tac >- simp[] >>
     `expr_post H ctx func cenv cx idx (mid with gas_obs := []) sm sn t
       (fin with gas_obs := []) kv key it` by simp[] >>
     fs[loweringPostsTheory.expr_post_def]) >>
  qexistsl_tac [`tr`, `base_slot`, `kv`, `fin with gas_obs := []`] >>
  simp[contextTheory.mk_ptr_def, contextTheory.vv_location_def] >>
  qpat_x_assum `selected_state = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  fs[loweringPostsTheory.wb_frame_def, loweringPostsTheory.locals_kept_def,
     loweringPostsTheory.popped_kept_def, storage_well_formed_on_def,
     boolTheory.FORALL_BOOL, vyperStorageBackendTheory.get_storage_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `?kv. (!st. bind (eval_expr cx idx) (read_result cx) st = (INL kv,st)) /\
    expr_sim_inv cenv cx env (mid with gas_obs := []) /\
    arg_type_fits (expr_type idx) kt /\ hashmap_key_type kt /\
    (?tv. evaluate_type (get_tenv cx) kt = SOME tv /\ value_has_type tv kv) /\
    h = encode_hashmap_key kt kv` by
    (irule mapping_literal_key >>
     qpat_assum `eval_expr _ obj (_ with gas_obs := _) = _` (irule_at Any) >>
     qexistsl_tac [`vt`, `ann`] >> simp[]) >>
  map_every (fn pat => qpat_x_assum pat SUBST_ALL_TAC)
    [`sp = sm`, `hashed = Lit h`, `bkt = kt`, `bvt = vt`,
     `v = HashMapRef tr base_slot kt vt`] >>
  `?selected selected_state. selected_state = mid with storage_trace := selected_state.storage_trace /\
    !tail. select_result cx (expr_type obj) (HashMapRef tr base_slot kt vt)
        (ValueSubscript kv) (mid with gas_obs := tail) =
        (INL selected,selected_state with gas_obs := tail)` by
    (irule mapping_subscript_selection_success >>
     qexistsl_tac [`ann`, `cenv`, `env`, `es`, `idx`] >> simp[]) >>
  `!tail. bind (bind (eval_expr cx idx) (read_result cx))
      (\k. select_result cx (expr_type obj) (HashMapRef tr base_slot kt vt)
        (ValueSubscript k)) (mid with gas_obs := tail) =
      (INL selected,selected_state with gas_obs := tail)` by simp[bind_def] >>
  rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >>
  reverse (Cases_on `storage_trace_domain cx st0 selected_state.storage_trace`)
  >- (disj1_tac >> simp[gas_bad_storage_at_def]) >>
  `eval_operand (vv_operand bvv) t = SOME base_slot` by
    simp[contextTheory.vv_operand_def] >>
  `?out. gas_marked_path F ctx func t 0 (OK out) /\
      eval_operand slot out = SOME (hashmap_slot base_slot h) /\
      (!H. valid_horizon cx st0 H mid.storage_trace ==>
         stmt_state_rel H ctx func cenv cx (mid with gas_obs := []) out) /\
      wb_frame cenv (mid with gas_obs := []) (mid with gas_obs := []) sm t out /\
      pure_frame cenv func (mid with gas_obs := []) sm t out /\
      out.vs_current_bb = sb.cs_current_bb /\ out.vs_inst_idx = LENGTH sb.cs_current_insts` by
    (simp[NoAsms] >> irule (SRULE [] (Q.INST
       [`m` |-> `mid with gas_obs := []`] mapping_literal_suffix_horizons)) >>
     qpat_assum `compile_mapping_subscript _ _ _ = _` (irule_at Any) >>
     qpat_assum `valid_horizon _ _ (storage_trace_horizon _) mid.storage_trace` (irule_at Any) >>
     simp[] >> gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> fs[]) >>
  `~expr_has_effect idx ==> pure_frame cenv func (mid with gas_obs := []) sm t out` by simp[] >>
  drule_all mapping_subscript_frames >> strip_tac >>
  disj2_tac >> disj1_tac >> rewrite_tac[gas_summary_at_def] >>
  qexistsl_tac [`INL selected`, `selected_state`, `OK out`] >>
  conj_tac >- simp[gas_marked_exec_def] >>
  disj1_tac >> qexists_tac `out` >> simp[] >> rpt strip_tac >>
  `select_result cx (expr_type obj) (HashMapRef tr base_slot kt vt)
     (ValueSubscript kv) (mid with gas_obs := []) =
     (INL selected,selected_state with gas_obs := [])` by simp[] >>
  `valid_horizon cx st0 H mid.storage_trace` by
    (qpat_assum `select_result _ _ _ _ _ = _`
       (mp_then (Pos (el 2)) mp_tac valid_horizon_frame) >>
     simp[storage_trace_frame_select]) >>
  `stmt_state_rel H ctx func cenv cx (mid with gas_obs := []) out /\
   storage_well_formed_on cx (mid with gas_obs := []) (FST H)` by simp[] >>
  qexistsl_tac [`tr`, `base_slot`, `kv`, `mid with gas_obs := []`] >>
  simp[contextTheory.mk_ptr_def, contextTheory.vv_location_def] >>
  qpat_x_assum `selected_state = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  fs[loweringPostsTheory.wb_frame_def, loweringPostsTheory.locals_kept_def,
     loweringPostsTheory.popped_kept_def, storage_well_formed_on_def,
     boolTheory.FORALL_BOOL, vyperStorageBackendTheory.get_storage_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem toplevel_storage_ce_vars_decl:
  storage_vars_rel cenv cx /\ transient_vars_rel cenv cx /\
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (d,id_str) /\
  lookup_var_slot_from_layout cx (var_decl_transient d) src id_str = SOME slot ==>
  FLOOKUP cenv.ce_module_vars (src,id) =
    SOME (if var_decl_transient d then TransientLoc (n2w slot)
          else StorageLoc (n2w slot))
Proof
  strip_tac >> Cases_on `var_decl_transient d` >>
  gvs[storage_vars_rel_def, transient_vars_rel_def] >>
  first_x_assum irule >> simp[]
QED

Theorem toplevel_mapping_marked_exec:
  get_module_code cx src = SOME ts /\
  find_var_decl_by_name id ts = SOME (HashMapVarDecl tr kt vt,id_str) /\
  lookup_var_slot_from_layout cx tr src id_str = SOME slot /\ ~s0.vs_halted ==>
  gas_marked_exec F (ctx,func) (eval_expr cx (TopLevelName ann (src,id)))
    (es,s0) [] (INL (HashMapRef tr (n2w slot) kt vt)) es (OK s0)
Proof
  strip_tac >>
  simp[gas_marked_exec_def, gas_marked_path_def, gas_path_rules,
       Once evaluate_def, lookup_global_def, bind_def, lift_option_type_def,
       return_def, raise_def, LET_THM]
QED

Theorem compile_toplevel_map_sim:
  expr_map_pre cenv cx env (TopLevelName ann (src,id)) es ==>
  expr_map_sim ctx func cenv cx ty (TopLevelName ann (src,id)) es
Proof
  strip_tac >>
  `env_consistent env cx es /\
   ?kt vt. FLOOKUP env.toplevel_vtypes (src,id) = SOME (HashMapT kt vt)` by
    gvs[expr_map_pre_def, expr_sim_inv_def, well_typed_expr_def,
        AllCaseEqs()] >>
  drule_all env_consistent_toplevel_hashmap_static >> strip_tac >>
  gvs[optionTheory.IS_SOME_EXISTS] >>
  rename1 `lookup_var_slot_from_layout cx tr src id_str = SOME slot` >>
  drule_all lookup_global_mapping >> strip_tac >>
  `storage_mapping_region cx tr (n2w slot) (HashMapT kt vt)` by
    (irule lookup_global_mapping_region >> qexistsl [`src`, `es`, `es`, `id`] >>
     simp[]) >>
  rw[expr_map_sim_def] >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[evaluate_storage_trace_frame]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[storage_trace_domain_def]) >>
  `stmt_state_rel H0 ctx func cenv cx es s0` by simp[] >>
  `storage_vars_rel cenv cx /\ transient_vars_rel cenv cx` by
    (qpat_assum `stmt_state_rel H0 _ _ _ _ _ _` mp_tac >>
     pure_rewrite_tac[stmt_state_rel_def, state_rel_def] >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  fs[] >>
  drule_at (Pat `find_var_decl_by_name _ _ = _`) toplevel_storage_ce_vars_decl >>
  simp[var_decl_transient_def] >> disch_then drule_all >> strip_tac >>
  `compile_expr cenv ty (TopLevelName ann (src,id)) sa =
     (LocatedValue ann (mk_ptr (Lit (n2w slot))
        (if tr then LocTransient else LocStorage)),sa)` by
    (Cases_on `tr` >> gvs[compile_expr_def, vyperASTTheory.expr_type_def]) >>
  gvs[] >>
  rewrite_tac[gas_outcome_def] >> qexists `[]` >> disj2_tac >> disj1_tac >>
  rewrite_tac[gas_summary_at_def] >>
  qexistsl [`INL (HashMapRef tr (n2w slot) kt vt)`, `es`, `OK s0`] >>
  conj_tac >- (irule toplevel_mapping_marked_exec >> simp[]) >>
  disj1_tac >> qexists_tac `s0` >> simp[] >> rpt strip_tac >>
  `stmt_state_rel H ctx func cenv cx es s0 /\
   storage_well_formed_on cx es (FST H)` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx (es with gas_obs := []) s0` by
    (drule msg_gas_state_frame >>
     disch_then (qspecl_then [`s0.vs_gas_readings`, `s0.vs_inst_idx`, `[]`] mp_tac) >>
     simp_tac std_ss (#rewrs (TypeBase.simpls_of ``:venom_state``))) >>
  fs[slot_loc_def, mk_ptr_def, eval_operand_def,
       storage_well_formed_on_def, boolTheory.FORALL_BOOL,
       vyperStorageBackendTheory.get_storage_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* A top-level mapping variable: compile_expr lowers it to a pointer
   literal holding the mapping's declared slot (env_consistent's hashmap
   clause, lookup_global_mapping_region), and the source lookup returns the
   HashMapRef at that slot. *)
Theorem compile_toplevel_map_case:
  !nocalls ctx func cenv cx ty id.
    expr_map_case nocalls ctx func cenv cx (TopLevelName ty id)
Proof
  rpt gen_tac >> PairCases_on `id` >>
  rw[expr_map_case_def] >>
  irule compile_toplevel_map_sim >> goal_assum (drule_at Any)
QED

(* A mapping that is a value of a mapping (m[a] for m : HashMap[K,
   HashMap[...]]): the base's slot, the key lowered after it, and
   compile_mapping_subscript's SHA3 over the two (in a fresh 64-byte
   buffer) against hashmap_slot slot (encode_hashmap_key kt kv), with
   compile_keccak256_key for a bytes or string key. *)
Theorem compile_subscript_map_map_case:
  !nocalls ctx func cenv cx ann obj idx.
    expr_map_case nocalls ctx func cenv cx obj /\
    (!s tv t. eval_expr cx obj s = (INL tv, t) ==>
              expr_sim_case nocalls ctx func cenv cx idx) ==>
    expr_map_case nocalls ctx func cenv cx (Subscript ann obj idx)
Proof
  rpt gen_tac >> strip_tac >>
  rw[expr_map_case_def, expr_map_sim_def] >>
  `expr_map_pre cenv cx env obj es` by
    (drule_all expr_map_pre_subscript_base >> simp[]) >>
  `?kt vt. type_place_expr env obj = SOME (HashMapT kt vt)` by
    fs[expr_map_pre_def] >>
  `place_map_tables_agree_on_defined cenv env` by
    fs[expr_map_pre_def, expr_sim_inv_def] >>
  `place_type cenv obj = MapPT kt vt` by
    (drule_all place_type_checked_place_on_defined >> simp[value_type_place_def]) >>
  irule gas_outcome_conseq >>
  irule_at (Pos last) compile_mapping_subscript_outcome >>
  simp[] >>
  qexistsl_tac [`vv`, `vt`, `ty`, `sb`, `sa`, `nocalls`, `kt`, `env`, `cenv`, `expr_map_res_ok`] >>
  simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `?ikt ivt. vt = HashMapT ikt ivt` by
    (qpat_x_assum `expr_map_pre _ _ _ (Subscript _ _ _) _` mp_tac >>
     simp[expr_map_pre_def, Once well_typed_expr_def] >>
     Cases_on `vt` >> simp[subscript_vtype_def, AllCaseEqs()]) >>
  gvs[vyperHashMapStorageTheory.select_result_hashmap_nested] >>
  drule storage_mapping_region_step >> disch_then (qspec_then `kv` assume_tac) >>
  simp[] >>
  qpat_x_assum `wb_frame _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[loweringPostsTheory.wb_frame_def] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC

QED

(* With every smaller expression simulating, an expression naming a
   mapping simulates: its keys are smaller. *)
Theorem expr_map_case_below:
  !obj cenv ctx func cx.
    expr_sim_below cenv (expr_size obj) ==>
    expr_map_case T ctx func cenv cx obj
Proof
  measureInduct_on `expr_size obj` >> rpt strip_tac >>
  Cases_on `obj`
  >~ [`TopLevelName`] >- simp[compile_toplevel_map_case]
  >~ [`Subscript _ _ _`]
  >- (rename1 `Subscript ann obj0 idx` >>
      irule compile_subscript_map_map_case >> conj_tac
      >- (rpt strip_tac >>
          `expr_ok cenv idx` by
            (fs[expr_sim_below_def] >> first_x_assum irule >>
             simp[expr_size_def]) >>
          gvs[expr_ok_case]) >>
      first_x_assum irule >> simp[expr_size_def] >>
      irule expr_sim_below_mono >>
      qexists_tac `expr_size (Subscript ann obj0 idx)` >>
      simp[expr_size_def]) >>
  irule expr_map_case_other >> simp[]
QED

(* A leaf selection records its actual hashed region. The final horizon
   covers that observation, supplying the leaf's bounds and liveness. *)
Theorem compile_subscript_map_case:
  !nocalls ctx func cenv cx ann obj idx kt vt.
    expr_map_case nocalls ctx func cenv cx obj /\
    (!s tv t. eval_expr cx obj s = (INL tv, t) ==>
              expr_sim_case nocalls ctx func cenv cx idx) /\
    place_type cenv obj = MapPT kt vt ==>
    expr_vv_case nocalls ctx func cenv cx (Subscript ann obj idx)
Proof
  rpt gen_tac >> strip_tac >>
  rw[expr_vv_case_def, expr_vv_sim_def] >>
  irule gas_outcome_conseq >>
  irule_at (Pos last) compile_mapping_subscript_outcome >> simp[] >>
  qexistsl_tac [`vv`, `vt`, `ty`, `sb`, `sa`, `nocalls`, `kt`, `env`, `cenv`, `expr_vv_res_ok`] >>
  simp[subscript_result_predicates_exceptions] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  `expr_map_pre cenv cx env obj es` by
    (drule_all expr_body_pre_map_subscript_base >> simp[]) >>
  `type_place_expr env obj = SOME (HashMapT kt vt)` by
    (drule_all expr_map_pre_checked_type >> simp[]) >>
  qpat_assum `type_place_expr _ obj = _`
    (strip_assume_tac o Q.SPECL [`cenv`, `idx`, `cx`] o
     MATCH_MP map_base_no_overlap) >>
  `~well_typed_expr env obj` by
    (metis_tac[well_typed_expr_not_hashmap_place]) >>
  `vt = Type ann` by
    (qpat_x_assum `expr_body_pre _ _ _ (Subscript _ _ _) _` mp_tac >>
     simp[expr_body_pre_split_def, expr_body_pre_mods_def, Once well_typed_expr_def] >>
     Cases_on `vt` >> simp[subscript_vtype_def, AllCaseEqs()]) >>
  `tp = ann` by
    (drule_all compile_expr_mapping_subscript_parts >>
     strip_tac >> gvs[]) >>
  gvs[] >>
  Cases_on `evaluate_type (get_tenv cx) ann` >>
  qpat_x_assum `select_result _ _ _ _ _ = _` mp_tac >>
  simp[select_result_def, extend_place_def, lift_option_type_def,
       lift_option_def, ignore_bind_def, bind_def, return_def, raise_def,
       record_storage_event_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  rename1 `evaluate_type (get_tenv cx) ann = SOME tvt` >>
  `MEM (tr,hashmap_slot base_slot (encode_hashmap_key kt kv),tvt) (FST H) /\
   regions_consistent (FST H)` by
    (fs[valid_horizon_def, storage_observations_ok_def,
        storage_trace_regions_def, EVERY_APPEND, EVERY_MEM]) >>
  drule_all mapping_leaf_storage_valid >> strip_tac >>
  drule_all (SRULE [] (Q.INST
    [`es` |-> `ef with storage_trace := ef.storage_trace ++
      [StorageRoot tr
        (w2n (hashmap_slot base_slot (encode_hashmap_key kt kv))) tvt]`]
    mapping_leaf_vv_holds)) >> strip_tac >>
  simp[vv_post_def, expr_type_def, vv_at_def, vv_place_ptr_def,
       contextTheory.mk_ptr_def, eval_operand_def] >>
  conj_tac >- (Cases_on `tr` >> gvs[slot_loc_def]) >>
  conj_tac >- (rpt strip_tac >> Cases_on `tr` >> gvs[slot_loc_def]) >>
  qpat_x_assum `wb_frame _ _ _ _ _ _` mp_tac >>
  pure_rewrite_tac[loweringPostsTheory.wb_frame_def] >>
  strip_tac >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC, Cases_on `tr` >> gvs[slot_loc_def, vv_place_ptr_def] >> NO_TAC]

QED
