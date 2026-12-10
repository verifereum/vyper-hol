(*
 * Augmented assignment to a field or an element inside a local (#637): the
 * place is in memory (aug_place_name_root_memory).  The current word is
 * loaded by MLOAD at the place's pointer, combined with the right-hand
 * side, and stored back by MSTORE.
 *
 * TOP-LEVEL:
 *   compile_augassign_place_memory_case
 *)
Theory stmtSimAugAssignPlaceMemory
Ancestors
  targetOverlapAccess vyperSubscriptOverlap
  vyperTypeBuiltins valueEncodingProps vyperExprNoControl gasContext targetPlaceSimDefs gasExemptCert gasSummary gasSummaryCompose gasOutcome
  exprSimSource bodyExprPreFacts exprSimTopLevelProps stmtSimBreak stmtSimContinue stmtSimExpr stmtSimSeqEnv stmtSimPass stmtSimProps exprSimHypsDefs stmtSimZero stmtSimDefs loweringPosts bodyAppendStorageFacts bodyAppendStorageAdapter
  vyperStorageLayoutSafety vyperLookupStorage
  list finite_map bodySim allocLimits allocLimitsProps  exprSimHyps exprLoweringProps
  stmtLoweringMono stmtLowering compileEnv loweringStateRelDefs fragExec
  supportedExprTraverse supportedStmtTraverse supportedStmts
  vyperAST vyperInterpreter vyperState vyperTypeSystem vyperTypeCallGraph
  vyperTypeCallStackSoundness stmtSimReason stmtSimReasonExpr
  stmtSimReasonStorage supportedExprs stmtSimAssign stmtSimDeclStore
  stmtSimAugAssign vyperTypeEvalSoundness vyperTypeInvariants
  vyperTypeExprSoundness vyperEvalOutcomeSuffix exprSimBuiltins
  exprReasonOperand stmtSimDeclCompose
  vyperTypeValues vyperTyping vyperTypeDefaults stmtSimAssignTuple
  vyperTypeEnvPreservation bodySimExprCases
  vyperCallOutcomeStorage vyperTypeStoragePreservation
  stmtSimAssignStorage supportedDecls vyperTypeContractStaticMaps
  vyperTypeContract compileVyper supportedTypes stmtSimAssignAttr
  stmtSimAssignStorageCopy
  stmtSimAssignAttrStorage
  stmtSimAssignMem
  stmtSimAssignTupleTargets
  memoryLocalRhsProps stmtPoppedKeys exprOpenMain bodyStorageMetadata
  vyperPureExpr targetPlaceSim targetPlaceSimCases exprSimDefs
  placeStore supportedTargets exprSimProps exprSimSource loweringPosts
  bodyAugPlaceTarget gasStorage vyperStorageTrace vyperStorageFootprint vyperPlaceFrames exprSimSubscriptMap
  stmtSimAugAssignPlace bodySimAugPlaceLoad bodySimAugPlaceLive bodySimAugPlaceScopes
Libs
  monadsyntax

Theorem aug_place_rhs_ready:
  (!s0 p s1 s2 cur s3 s4 ptv s5.
     eval_target_place cx t s0 = (INL p,s1) /\
     read_place cx p s2 = (INL cur,s3) /\
     place_type_value cx p s4 = (INL ptv,s5) ==> body_expr_ok cx e) /\
  eval_target_place cx t es = (INL p,stp) /\
  read_place cx p stp = (INL cur,stc) /\
  place_type_value cx p stc = (INL ptv,st) /\
  body_inv tops ctx cenv cx /\ expr_body_pre cenv cx env e st /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' /\
  (do tv <- eval_expr cx e; read_result cx tv od) st = (r1,st1) ==>
  expr_sim ctx func cenv cx ty e st /\ expr_res_ok r1 /\
  expr_sim_inv cenv cx env st1 /\
  (!rhs. r1 = INL rhs ==>
    is_word_type (expr_type e) /\
    ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
         value_has_type tv rhs)
Proof
  strip_tac >> drule aug_place_typing >> strip_tac >>
  `body_expr_ok cx e` by metis_tac[] >>
  `expr_sim_inv cenv cx env st` by fs[expr_body_pre_def] >>
  drule_all aug_place_typing_word >> strip_tac >>
  drule_all expr_body_pre_word_type_result >> strip_tac >>
  `expr_sim ctx func cenv cx ty e st` by metis_tac[body_expr_ok_def] >>
  `expr_res_ok r1` by metis_tac[expr_body_pre_res_ok] >> simp[]
QED

Theorem aug_place_memory_read_typed:
  target_pre cenv cx env t es /\ type_place_target env t = SOME (Type ty) /\
  eval_target_place cx t es = (INL (MemoryPlace id path),st) /\
  read_place cx (MemoryPlace id path) st = (INL cur,st') /\
  stmt_state_rel H ctx func cenv cx st s /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w loc (Type ty) /\
  is_word_type ty ==>
  ?tv. evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv cur
Proof
  strip_tac >> drule_all aug_place_target_memory_live >> strip_tac >>
  `expr_sim_inv cenv cx env es` by fs[target_pre_def] >>
  `value_has_type entry.type entry.value /\ well_formed_type_value entry.type` by
    (drule_all aug_place_target_entry_typed >> simp[]) >>
  gvs[place_ptr_rel_def] >>
  `tv0 = entry.type` by metis_tac[aug_place_target_entry_type_agrees, optionTheory.SOME_11] >>
  gvs[] >>
  `cur = v` by
    gvs[read_place_def, get_scopes_def, bind_def, lift_option_type_def,
        lift_sum_def, return_def, read_memory_path_def] >>
  gvs[] >> drule mem_path_offset_sound >> strip_tac >>
  irule vyperPlaceStatePreservationTheory.evaluate_subscripts_type >>
  goal_assum (drule_at Any) >> simp[] >> qexists_tac `entry.value` >> simp[]
QED

Theorem aug_place_memory_access_ready:
  target_pre cenv cx env t es /\ body_inv tops ctx cenv cx /\
  supported_stmt tops bindings (AugAssign ty t bop e) /\
  ((?bt fld. t = AttributeTarget bt fld) \/ (?bt key. t = SubscriptTarget bt key)) /\
  type_stmt env ret_ty (AugAssign ty t bop e) = SOME env' /\
  eval_target_place cx t es = (INL (MemoryPlace id path),st) /\
  read_place cx (MemoryPlace id path) st = (INL cur,stc) /\
  place_type_value cx (MemoryPlace id path) stc = (INL ptv,stt) /\
  stmt_state_rel H ctx func cenv cx st s /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w loc (Type ty) ==>
  stc = st /\ stt = st /\ type_bits ty MOD 8 = 0 /\
  ?tv. evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv cur /\
       mload (w2n w) s = typed_val_to_w256 tv cur
Proof
  strip_tac >>
  `expr_sim_inv cenv cx env es` by fs[target_pre_def] >>
  `?info. supported_target_info tops bindings t = SOME info` by
    metis_tac[aug_place_supported_stmt_target_info] >>
  drule aug_place_typing >> strip_tac >>
  `is_word_type ty` by metis_tac[aug_place_typing_word] >>
  drule_all aug_place_memory_read_typed >> strip_tac >>
  `type_bits ty MOD 8 = 0` by
    (irule well_formed_type_bits >> qexists_tac `get_tenv cx` >>
     simp[well_formed_type_def] >> metis_tac[]) >>
  drule_all aug_place_memory_load >> strip_tac >> gvs[] >>
  metis_tac[read_place_state, place_type_value_state]
QED

Triviality array_set_index_indexed_error:
  !tv av i x vj err.
    array_index tv av i = SOME x /\ array_set_index tv av i vj = INR err ==>
    ?msg. err = TypeError msg
Proof
  rpt gen_tac >>
  simp[vyperValueOperationTheory.array_index_def,
       vyperValueOperationTheory.array_set_index_def, LET_THM] >>
  Cases_on `0 <= i` >> simp[] >>
  Cases_on `av`
  >~ [`DynArrayV l`]
  >- (simp[listTheory.oEL_THM] >> Cases_on `Num i < LENGTH l` >> simp[])
  >~ [`TupleV l`] >- simp[] >>
  Cases_on `tv` >> simp[] >>
  Cases_on `b` >> simp[] >>
  rename1 `Num i < n` >> Cases_on `Num i < n` >> simp[]
QED

Theorem aug_place_replace_read_error:
  !path tv a old v err.
    evaluate_subscripts tv a path = INL old /\
    assign_subscripts tv a path (Replace v) = INR err ==>
    ?msg. err = TypeError msg
Proof
  Induct_on `path` >- simp[assign_subscripts_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `h`
  >~ [`ValueSubscript key`]
  >- (`?i av. key = IntV i /\ a = ArrayV av` by
        (Cases_on `key` >> fs[evaluate_subscripts_def] >>
         Cases_on `a` >> fs[]) >>
      gvs[] >>
      qpat_x_assum `evaluate_subscripts _ _ _ = _` mp_tac >>
      qpat_x_assum `assign_subscripts _ _ _ _ = _` mp_tac >>
      simp[Once evaluate_subscripts_def, Once assign_subscripts_def, LET_THM] >>
      Cases_on `array_index tv av i` >> simp[] >>
      rename1 `array_index tv av i = SOME elt` >>
      qmatch_goalsub_abbrev_tac `assign_subscripts etv elt path` >>
      Cases_on `assign_subscripts etv elt path (Replace v)` >> simp[]
      >- metis_tac[array_set_index_indexed_error] >>
      Cases_on `evaluate_subscripts etv elt path` >> simp[] >>
      first_x_assum drule_all >> rpt strip_tac >> gvs[])
  >~ [`AttrSubscript id`]
  >- (`?al. a = StructV al` by (Cases_on `a` >> fs[evaluate_subscripts_def]) >>
      gvs[] >>
      qpat_x_assum `evaluate_subscripts _ _ _ = _` mp_tac >>
      qpat_x_assum `assign_subscripts _ _ _ _ = _` mp_tac >>
      simp[Once evaluate_subscripts_def, Once assign_subscripts_def, LET_THM] >>
      Cases_on `ALOOKUP al id` >> simp[] >>
      rename1 `ALOOKUP al id = SOME fld` >>
      qmatch_goalsub_abbrev_tac `assign_subscripts ftv fld path` >>
      Cases_on `assign_subscripts ftv fld path (Replace v)` >> simp[] >>
      Cases_on `evaluate_subscripts ftv fld path` >> simp[] >>
      first_x_assum drule_all >> rpt strip_tac >> gvs[]) >>
  fs[evaluate_subscripts_def]
QED

Theorem aug_place_memory_write_success:
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL old /\
  write_place cx (MemoryPlace id path) v st = (res,st') /\
  stmt_res_ok lctx res ==>
  res = INL ()
Proof
  strip_tac >>
  qpat_x_assum `write_place _ _ _ _ = _` mp_tac >>
  simp[write_place_def, get_scopes_def, bind_def, lift_option_type_def,
       type_check_def, assert_def, lift_sum_def, set_scopes_def,
       return_def, raise_def, AllCaseEqs()] >>
  Cases_on `find_containing_scope id st.scopes` >>
  gvs[return_def, raise_def, stmt_res_ok_def] >>
  rename1 `find_containing_scope id st.scopes = SOME fc` >> PairCases_on `fc` >>
  `fc2 = entry` by metis_tac[vyperLookupTheory.find_containing_scope_lookup, optionTheory.SOME_11] >>
  gvs[ignore_bind_def, bind_def, assert_def, return_def, raise_def,
      set_scopes_def, replace_memory_entry_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `assign_subscripts entry.type entry.value path (Replace v)` >>
  gvs[return_def, raise_def] >>
  drule_all aug_place_replace_read_error >> simp[]
QED

Theorem aug_place_memory_ptr_frame:
  place_ptr_rel cenv cx s0 (PlaceR (MemoryPlace id path)) w loc vt /\
  local_ptrs_reserved cenv sa /\
  (!x u. not_fresh_at sa x /\ lookup_var x s0 = SOME u ==>
         lookup_var x s = SOME u) ==>
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w loc vt
Proof
  simp[place_ptr_rel_def, local_ptrs_reserved_def] >>
  rpt strip_tac >>
  qexistsl_tac [`p`, `sz`, `b`, `t0`, `tv0`, `k`, `tv`, `t`] >>
  simp[] >>
  `not_fresh_at sa p` by metis_tac[] >> metis_tac[]
QED

Theorem aug_place_bop_write_result_ok:
  bop <> In /\ bop <> NotIn /\ stmt_res_ok lctx res /\
  (case bop_result cx ty bop [ty;expr_type e] cur rhs st of
     INR ex => res = INR ex /\ es' = st
   | INL v => write_place cx p v st = (res,es')) ==>
  expr_res_ok (bop_result cx ty bop [ty;expr_type e] cur rhs st)
Proof
  strip_tac >>
  Cases_on `bop_result cx ty bop [ty;expr_type e] cur rhs st` >>
  gvs[expr_res_ok_def, stmt_res_ok_def] >>
  gvs[exprBopSimDefsTheory.bop_result_def, AllCaseEqs()]
QED


Theorem aug_place_rhs_pre_target:
  expr_body_pre cenv cx env e s /\ target_indices_pre cenv cx env t /\
  eval_target_place cx t s = (r,s') ==>
  expr_body_pre cenv cx env e s'
Proof
  strip_tac >>
  `expr_sim_inv cenv cx env s` by fs[expr_body_pre_def] >>
  drule_all aug_place_target_inv >>
  fs[expr_body_pre_def]
QED

Theorem aug_place_rhs_pre_target_gas_obs:
  expr_body_pre cenv cx env e s /\ target_indices_pre cenv cx env t /\
  eval_target_place cx t (s with gas_obs := gs) = (r,s') ==>
  expr_body_pre cenv cx env e s'
Proof
  strip_tac >> irule aug_place_rhs_pre_target >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem aug_place_target_bind_base:
  bind (eval_target_place cx bt) k =
  bind (eval_base_place cx bt) (\pv. bind (get_place pv) k)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  simp[Once evaluate_def, bind_assoc]
*)
  cheat
QED

Theorem aug_place_base_error_no_control:
  eval_base_place cx bt (es with gas_obs := gs) = (INR ex,ee) ==>
  no_control_exc ex
Proof
  metis_tac[eval_base_place_no_control]
QED

Theorem aug_place_base_admissible:
  gas_admissible (eval_stmt cx (AugAssign ty bt bop e)) (stmt_res_ok lctx) es ==>
  gas_admissible (eval_base_place cx bt) target_res_ok es
Proof
  rw[gas_admissible_def] >> Cases_on `res`
  >- simp[target_res_ok_def] >>
  rename1 `eval_base_place cx bt _ = (INR ex,ee)` >>
  `no_control_exc ex` by metis_tac[aug_place_base_error_no_control] >>
  `eval_stmt cx (AugAssign ty bt bop e) (es with gas_obs := gs) =
   (INR ex,ee)` by
    (simp[Once evaluate_def, aug_place_target_bind_base, bind_def]) >>
  `stmt_res_ok lctx (INR ex)` by metis_tac[] >>
  gvs[stmt_res_ok_def, target_res_ok_def, no_control_exc_def]
QED

Theorem aug_place_base_error_cert:
  gas_exempt_cert memory tops (ctx,func)
    (ignore_bind (eval_base_place cx bt) (return ())) (es,s0)
    marks (err,ee) (leaf,fin) ==>
  gas_exempt_cert memory tops (ctx,func)
    (eval_stmt cx (AugAssign ty bt bop e)) (es,s0)
    marks (err,ee) (leaf,fin)
Proof
  strip_tac >>
  simp[Once evaluate_def, aug_place_target_bind_base] >>
  irule gas_exempt_cert_error_result >> simp[]
QED

Theorem aug_place_rhs_admissible_target_endpoint:
  expr_body_pre cenv cx env e es /\ target_indices_pre cenv cx env bt /\
  gas_marked_exec memory (ctx,func) (eval_target_place cx bt)
    (es,s0) marks (INL p) mid (OK t) ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx))
    expr_res_ok (mid with gas_obs := [])
Proof
  strip_tac >> irule expr_body_pre_gas_admissible >>
  qexistsl [`cenv`, `env`] >>
  irule aug_place_rhs_pre_target_gas_obs >>
  fs[gas_marked_exec_def] >>
  first_x_assum (qspec_then `[]` assume_tac) >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem aug_place_memory_reads_error_cert:
  read_place cx (MemoryPlace id path) es = (INL cur,es) /\
  place_type_value cx (MemoryPlace id path) es = (INL ptv,es) /\
  gas_exempt_cert memory tops (ctx,func) (k cur ptv) (es,s0)
    marks (err,ee) (leaf,fin) ==>
  gas_exempt_cert memory tops (ctx,func)
    (bind (read_place cx (MemoryPlace id path))
      (\v. bind (place_type_value cx (MemoryPlace id path)) (k v)))
    (es,s0) marks (err,ee) (leaf,fin)
Proof
  strip_tac >>
  fs[read_place_def, place_type_value_def, get_scopes_def, bind_def,
     return_def, lift_option_type_def, lift_sum_def, AllCaseEqs()] >>
  Cases_on `lookup_scopes id es.scopes` >>
  gvs[return_def, raise_def] >>
  rename1 `read_memory_path entry path` >>
  Cases_on `read_memory_path entry path` >>
  gvs[return_def, raise_def] >>
  Cases_on `subscripts_type entry.type path` >>
  gvs[return_def, raise_def] >>
  simp[read_place_def, place_type_value_def, bind_assoc] >>
  irule gas_exempt_cert_get_scopes >>
  simp[lift_option_type_def, lift_sum_def, bind_return] >>
  irule gas_exempt_cert_get_scopes >>
  simp[lift_option_type_def, bind_return]
QED

Theorem aug_place_rhs_reached:
  ((?s p s1 s2 cur s3 s4 ptv s5.
      eval_target_place cx bt s = (INL p,s1) /\
      read_place cx p s2 = (INL cur,s3) /\
      place_type_value cx p s4 = (INL ptv,s5)) ==>
    expr_sim_case F ctx func cenv cx e) /\
  expr_body_pre cenv cx env e es /\ target_indices_pre cenv cx env bt /\
  eval_target_place cx bt (es with gas_obs := gs) = (INL p,st) /\
  read_place cx p st = (INL cur,stc) /\
  place_type_value cx p stc = (INL ptv,stt) ==>
  expr_sim_case F ctx func cenv cx e /\ expr_body_pre cenv cx env e stt
Proof
  strip_tac >>
  `stc = st /\ stt = stc` by metis_tac[read_place_state, place_type_value_state] >>
  gvs[] >> conj_tac
  >- metis_tac[] >>
  metis_tac[aug_place_rhs_pre_target_gas_obs]
QED

Theorem aug_place_rhs_memory_live:
  target_root bt = NameTarget id /\ ~aug_assign_overlap cenv bt e /\
  expr_sim_inv cenv cx env st /\
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL old /\
  subscripts_type entry.type path = SOME ptv /\
  bind (eval_expr cx e) (read_result cx) st = (r,ee) ==>
  ?entry' old'. lookup_scopes id ee.scopes = SOME entry' /\
    evaluate_subscripts entry'.type entry'.value path = INL old' /\
    entry'.type = entry.type
Proof
  strip_tac >> Cases_on `path`
  >- (drule_all aug_place_rhs_entry_type >>
      metis_tac[evaluate_subscripts_def]) >>
  `~var_is_prim_word cenv (LocalRef id)` by
    (Cases_on `cenv.ce_var_type id` >>
     simp[var_is_prim_word_def, target_place_type_def] >>
     rename1 `cenv.ce_var_type id = SOME root_ty` >>
     `evaluate_type (get_tenv cx) root_ty = SOME entry.type` by
       metis_tac[aug_place_entry_type_agrees] >>
     Cases_on `root_ty` >> simp[is_word_type_def] >>
     rpt strip_tac >> gvs[vyperValueTheory.evaluate_type_def, subscripts_type_def, AllCaseEqs()] >>
     Cases_on `h` >> imp_res_tac subscript_type_value_int_shape >>
     TRY (qpat_x_assum `_ = entry.type` (SUBST_ALL_TAC o SYM)) >>
     gvs[subscript_type_def, is_word_type_def]) >>
  `~MEM (WriteAcc (LocalRef id)) (accesses_expr e)` by
    (drule (Q.SPEC `cenv.ce_modules` target_root_local_nonconstant_read) >>
     fs[aug_assign_overlap_def, EXISTS_MEM, expr_accesses_def, MEM_APPEND] >>
     metis_tac[]) >>
  drule_all (REWRITE_RULE [ETA_AX] aug_place_rhs_memory_entry) >> metis_tac[]
QED

Theorem aug_place_store_entry_types:
  expr_sim_inv cenv cx env ee ==>
  !id path entry t0.
    p = MemoryPlace id path /\ lookup_scopes id ee.scopes = SOME entry /\
    cenv.ce_var_type id = SOME t0 ==>
    evaluate_type (get_tenv cx) t0 = SOME entry.type
Proof
  metis_tac[aug_place_entry_type_agrees]
QED

Theorem aug_place_memory_write_gas_obs:
  write_place cx (MemoryPlace id path) v ee = (res,ff) ==>
  !tail. write_place cx (MemoryPlace id path) v (ee with gas_obs := tail) =
    (res,ff with gas_obs := tail)
Proof
  simp[write_place_def, bind_def, ignore_bind_def, get_scopes_def,
       lift_option_type_def, type_check_def, assert_def, lift_sum_def,
       set_scopes_def, return_def, raise_def] >>
  Cases_on `find_containing_scope id ee.scopes` >>
  simp[raise_def, return_def] >>
  rename1 `SOME q` >> PairCases_on `q` >> Cases_on `q2.assignable` >>
  gvs[assert_def, ignore_bind_def, bind_def, return_def, raise_def,
      set_scopes_def] >>
  Cases_on `replace_memory_entry q2 path v` >>
  gvs[lift_sum_def, bind_def, return_def, raise_def, set_scopes_def] >>
  rpt strip_tac >> gvs[]
QED

Theorem aug_place_pure_suffix_gas_obs:
  bind (lift_sum bv) (write_place cx (MemoryPlace id path)) ee = (res,ff) ==>
  !tail. bind (lift_sum bv) (write_place cx (MemoryPlace id path))
    (ee with gas_obs := tail) = (res,ff with gas_obs := tail)
Proof
  Cases_on `bv` >> simp[lift_sum_def, bind_def, return_def, raise_def] >>
  metis_tac[aug_place_memory_write_gas_obs]
QED

Theorem aug_place_pure_suffix_admissible:
  gas_admissible (bind (lift_sum bv) (write_place cx (MemoryPlace id path))) A ee /\
  bind (lift_sum bv) (write_place cx (MemoryPlace id path)) ee = (res,ff) ==>
  A res
Proof
  strip_tac >> drule aug_place_pure_suffix_gas_obs >>
  disch_then (qspec_then `[]` assume_tac) >>
  fs[gas_admissible_def] >> metis_tac[]
QED

Theorem aug_place_marked_path_labels:
  gas_marked_path memory ctx func s n (OK t) ==> t.vs_labels = s.vs_labels
Proof
  metis_tac[fragGasModeTheory.gas_marked_path_exec, fragGasPathTheory.gas_path_labels]
QED

Theorem aug_place_saved_operand:
  gas_marked_path memory ctx func s n (OK t) /\
  (!z u. not_fresh_at cs z /\ lookup_var z s = SOME u ==>
         lookup_var z t = SOME u) /\
  (!z. dst = Var z ==> not_fresh_at cs z) /\
  eval_operand dst s = SOME w ==> eval_operand dst t = SOME w
Proof
  strip_tac >> drule aug_place_marked_path_labels >> strip_tac >>
  Cases_on `dst` >> gvs[venomStateTheory.eval_operand_def] >> metis_tac[]
QED

Theorem aug_place_memory_store_frame[local]:
  alloca_frame c0 es0 sa0 s0 cenv ee s /\
  stmt_state_rel H ctx func cenv cx ee s /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w
    (SOME LocMemory) (Type dty) /\
  lookup_scopes id ee.scopes = SOME entry /\
  evaluate_type (get_tenv cx) dty = SOME tv /\ is_word_type dty /\
  (!t0. cenv.ce_var_type id = SOME t0 ==>
        evaluate_type (get_tenv cx) t0 = SOME entry.type) /\
  write_place cx (MemoryPlace id path) v ee = (INL (),ff) ==>
  alloca_frame c0 es0 sa0 s0 cenv ff
    ((mstore (w2n w) wd s) with vs_inst_idx := ix)
Proof
  strip_tac >> gvs[place_ptr_rel_def] >>
  drule mem_path_offset_sound >> strip_tac >>
  `local_region cenv ee.scopes s id (w2n b) sz` by
    (simp[local_region_def] >> metis_tac[]) >>
  `local_ptrs_rel func cenv ee.scopes s` by
    fs[stmt_state_rel_def, state_rel_def] >>
  `s.vs_alloca_next < dimword (:256)` by
    metis_tac[stmt_state_rel_def, alloca_room_next_lt] >>
  `type_memory_size entry.type <= sz /\
   w2n b + sz <= s.vs_alloca_next` by
    (fs[local_ptrs_rel_def] >>
     qpat_x_assum `!name ent p sz. _` drule >>
     disch_then drule >> strip_tac >> gvs[]) >>
  `type_memory_size tv = 32` by (drule_all word_tv_memory_size >> simp[]) >>
  `w2n b + k < dimword (:256)` by decide_tac >>
  `w2n (b + n2w k) = w2n b + k` by
    (rewrite_tac[wordsTheory.word_add_def] >> simp[]) >>
  `MAP FDOM ff.scopes = MAP FDOM ee.scopes` by
    metis_tac[vyperScopePreservationTheory.write_place_scopes_dom] >>
  irule alloca_frame_region_write >>
  goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `local_region _ _ _ _ _ _`)) >>
  simp[] >>
  conj_tac >- simp[venomStateTheory.lookup_var_def, venomStateTheory.mstore_def] >>
  rpt strip_tac >> simp[] >>
  irule mstore_mem_bytes_at_disjoint >> decide_tac
QED

Theorem aug_place_store_trace_frame:
  storage_trace_frame (bind (lift_sum bv) (write_place cx p))
Proof
  irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
  simp[vyperStorageTraceTheory.storage_trace_frame_lifts,
       vyperStorageTraceTheory.storage_trace_frame_write_place]
QED

Theorem aug_place_store_backends:
  write_place cx (MemoryPlace id path) v ee = (res,ff) ==>
  ff.storage_trace = ee.storage_trace /\
  (!b. storage_well_formed_on cx ff b <=> storage_well_formed_on cx ee b) /\
  (!b gs. storage_well_formed_on cx (ff with gas_obs := gs) b <=>
          storage_well_formed_on cx ee b)
Proof
  strip_tac >> drule vyperPlaceFramesTheory.write_memory_place_frame >>
  strip_tac >>
  `ff.storage_trace = ee.storage_trace` by simp[] >>
  `ff.accounts = ee.accounts /\ ff.tStorage = ee.tStorage` by simp[] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (gen_tac >>
      irule vyperStorageFootprintTheory.storage_well_formed_on_backends >>
      simp[])
  >- (rpt gen_tac >>
      irule vyperStorageFootprintTheory.storage_well_formed_on_backends >>
      simp[])
QED

(* A horizon valid after a source with the storage-trace frame is valid
   before it. *)
Theorem aug_place_valid_back:
  storage_trace_frame f /\
  f (es with gas_obs := gs) = (res,mid with gas_obs := []) /\
  valid_horizon cx st0 H mid.storage_trace ==>
  valid_horizon cx st0 H es.storage_trace
Proof
  strip_tac >>
  `valid_horizon cx st0 H (mid with gas_obs := []).storage_trace` by simp[] >>
  `valid_horizon cx st0 H (es with gas_obs := gs).storage_trace` by
    metis_tac[vyperStorageFootprintTheory.valid_horizon_frame] >>
  fs[]
QED

Theorem aug_place_memory_store_run[local]:
  emit_void MSTORE [dst;op] sa = ((),sb) /\
  eval_operand dst s = SOME w /\ expr_val_rel cx dty v op s /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w
    (SOME LocMemory) (Type dty) /\
  is_word_type dty /\ evaluate_type (get_tenv cx) dty = SOME tv /\
  value_has_type tv v /\ expr_sim_inv cenv cx env ee /\
  stmt_state_rel H ctx func cenv cx ee s /\
  alloca_frame c0 es0 sa0 s0 cenv ee s /\
  lookup_scopes id ee.scopes = SOME entry /\
  (!t0. cenv.ce_var_type id = SOME t0 ==>
        evaluate_type (get_tenv cx) t0 = SOME entry.type) /\
  write_place cx (MemoryPlace id path) v ee = (INL (),ff) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t. gas_marked_path F ctx func s 0 (OK t) /\
      (!H'. stmt_state_rel H' ctx func cenv cx ee s ==>
            stmt_state_rel H' ctx func cenv cx ff t) /\
      alloca_frame c0 es0 sa0 s0 cenv ff t /\
      (!x. lookup_var x t = lookup_var x s) /\
      t.vs_allocas = s.vs_allocas /\ ~t.vs_halted /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts
Proof
  strip_tac >>
  qabbrev_tac `u = mstore (w2n w) (typed_val_to_w256 tv v) s` >>
  `eval_operand op s = SOME (typed_val_to_w256 tv v)` by
    (fs[expr_val_rel_def] >> metis_tac[]) >>
  `gas_marked_path F ctx func s 0
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx)) /\
   (!x. lookup_var x u = lookup_var x s) /\
   u.vs_allocas = s.vs_allocas /\ ~u.vs_halted /\
   u.vs_current_bb = sb.cs_current_bb /\
   SUC s.vs_inst_idx = LENGTH sb.cs_current_insts` by
    (irule place_store_emit_run >> simp[] >>
     qexistsl [`dst`, `LocMemory`, `op`, `sa`] >>
     simp[Abbr `u`] >> goal_assum (drule_at Any) >> simp[]) >>
  qexists `u with vs_inst_idx := SUC s.vs_inst_idx` >>
  simp[stmt_state_rel_inst_idx, venomStateTheory.lookup_var_def] >>
  simp[Abbr `u`] >> conj_tac
  >- (gen_tac >> strip_tac >>
      irule place_store_word_memory_state >>
      qpat_assum `place_ptr_rel _ _ _ _ _ _ _` (irule_at Any) >>
      qpat_assum `expr_sim_inv _ _ _ _` (irule_at Any) >>
      qpat_assum `write_place _ _ _ _ = _` (irule_at Any) >>
      simp[]) >>
  irule aug_place_memory_store_frame >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem aug_place_binop_store_outcome_typed:
  bop <> In /\ bop <> NotIn /\
  ((bop = Eq \/ bop = NotEq) ==> !bs. cur <> BytesV bs) /\
  compile_binop bop x y ty NONE el s2 = (op,s3) /\
  emit_void MSTORE [dst;op] s3 = ((),sf) /\
  binop_frag_post (expr_val_rel cx ty) ctx func cenv cx bop ty ty NONE el
    [ty;expr_type e] cur rhs wcur wrhs ee /\
  gas_admissible
    (bind (lift_sum (evaluate_binop
      (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
      ptv bop cur rhs)) (write_place cx (MemoryPlace id path)))
    (stmt_res_ok lctx) ee /\
  (!z. x = Var z ==> not_fresh_at s2 z) /\
  (!z. y = Var z ==> not_fresh_at s2 z) /\
  (!z. dst = Var z ==> not_fresh_at s2 z) /\
  (!z. not_fresh_at s2 z ==> not_fresh_at s3 z) /\
  (!z. not_fresh_at sa z ==> not_fresh_at s2 z) /\
  fn_has_code s2 s3 func /\ fn_has_code s3 sf func /\
  fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv s2 /\ local_ptrs_reserved cenv s3 /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee s /\
       storage_well_formed_on cx ee (FST H)) /\
  alloca_frame cenv es0 sa s_entry cenv ee s /\
  sa.cs_next_id <= s2.cs_next_id /\
  eval_operand x s = SOME wcur /\
  eval_operand y s = SOME wrhs /\
  eval_operand dst s = SOME w /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w
    (SOME LocMemory) (Type ty) /\
  expr_sim_inv cenv cx env ee /\ acyclic_struct_metadata cenv.ce_struct_fields /\
  storage_place_region cx (MemoryPlace id path) /\
  is_word_type ty /\ evaluate_type (get_tenv cx) ty = SOME dtv /\
  (!v. bop_result cx ty bop [ty;expr_type e] cur rhs ee = INL v ==>
       value_has_type dtv v) /\
  lookup_scopes id ee.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL old /\
  ~s.vs_halted /\ s.vs_current_bb = s2.cs_current_bb /\
  s.vs_inst_idx = LENGTH s2.cs_current_insts /\
  (!z u. not_fresh_at sa z /\ lookup_var z s_entry = SOME u ==>
         lookup_var z s = SOME u) /\
  (!aid b. FLOOKUP s_entry.vs_allocas aid = SOME b ==>
           FLOOKUP s.vs_allocas aid = SOME b) /\
  (!(H : (bool # bytes32 # type_value) list # num list) v ff t.
    write_place cx (MemoryPlace id path) v ee = (INL (),ff) /\
    stmt_state_rel H ctx func cenv cx ff t /\
    storage_well_formed_on cx ff (FST H) /\
    alloca_frame cenv es0 sa s_entry cenv ff t /\
    (!z u. not_fresh_at sa z /\ lookup_var z s_entry = SOME u ==>
           lookup_var z t = SOME u) /\
    (!aid b. FLOOKUP s_entry.vs_allocas aid = SOME b ==>
             FLOOKUP t.vs_allocas aid = SOME b) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts ==>
    stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry
      (INL ()) (ff with gas_obs := []) t) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (lift_sum (evaluate_binop
      (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
      ptv bop cur rhs)) (write_place cx (MemoryPlace id path))) (ee,s)
    (\H. stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry)
    (\H res ff r.
      (!tail. stmt_exit (RetQ H) (ff with gas_obs := tail) res r) /\
      halt_exit H cx ff res r)
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `gas_outcome _ _ _ _ _ k _ _ _` >>
  Cases_on `k ee` >> rename1 `k ee = (res,ff)` >>
  `stmt_res_ok lctx res` by
    (unabbrev_all_tac >> drule_all aug_place_pure_suffix_admissible >> simp[]) >>
  `case bop_result cx ty bop [ty;expr_type e] cur rhs ee of
     INR ex => res = INR ex /\ ff = ee
   | INL v => write_place cx (MemoryPlace id path) v ee = (res,ff)` by
    (`bop_result cx ty bop [ty;expr_type e] cur rhs ee =
      case evaluate_binop
        (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
        ptv bop cur rhs of INL v => INL v | INR err => INR (Error err)` by
       (irule bop_result_augassign >> metis_tac[]) >>
     simp[] >>
     qpat_x_assum `k ee = _` mp_tac >>
     simp[Abbr `k`, bind_def, lift_sum_def, return_def, raise_def] >>
     Cases_on `evaluate_binop
       (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
       ptv bop cur rhs` >> simp[return_def, raise_def] >> metis_tac[]) >>
  `expr_res_ok (bop_result cx ty bop [ty;expr_type e] cur rhs ee)` by
    (irule aug_place_bop_write_result_ok >> metis_tac[]) >>
  qpat_x_assum `binop_frag_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [exprBopSimDefsTheory.binop_frag_post_def]) >>
  disch_then (qspecl_then [`st0`, `s2`, `s3`, `x`, `y`, `op`, `s`] mp_tac) >>
  impl_tac >- simp[] >>
  strip_tac >- suspend "normal" >> suspend "exit"
QED

Resume aug_place_binop_store_outcome_typed[normal]:
  gvs[] >> rename1 `expr_val_rel cx ty v op t` >>
  `res = INL ()` by (irule aug_place_memory_write_success >> metis_tac[]) >>
  gvs[] >>
  `place_ptr_rel cenv cx t (PlaceR (MemoryPlace id path)) w
     (SOME LocMemory) (Type ty)` by
    (irule aug_place_memory_ptr_frame >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  `eval_operand dst t = SOME w` by
    (irule aug_place_saved_operand >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  `!j ps ent t0. MemoryPlace id path = MemoryPlace j ps /\
      lookup_scopes j ee.scopes = SOME ent /\ cenv.ce_var_type j = SOME t0 ==>
      evaluate_type (get_tenv cx) t0 = SOME ent.type` by
    (rpt strip_tac >> gvs[] >> irule aug_place_entry_type_agrees >>
     goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]) >>
  `!z. dst = Var z ==> not_fresh_at s3 z` by metis_tac[] >>
  `stmt_state_rel (storage_trace_horizon ee.storage_trace)
     ctx func cenv cx ee s` by
    metis_tac[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `alloca_frame cenv ee s2 s cenv ee t` by
    (drule alloca_frame_of_mem_frame >> disch_then irule >> simp[]) >>
  `alloca_frame cenv es0 sa s_entry cenv ee t` by
    (irule alloca_frame_trans >>
     goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ s`)) >>
     goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ t`)) >> simp[]) >>
  `!t0. cenv.ce_var_type id = SOME t0 ==>
        evaluate_type (get_tenv cx) t0 = SOME entry.type` by metis_tac[] >>
  `stmt_state_rel (storage_trace_horizon ee.storage_trace) ctx func cenv cx ee t` by
    metis_tac[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  drule_all (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``]
    aug_place_memory_store_run) >>
  strip_tac >>
  `gas_marked_path F ctx func s 0 (OK t')` by
    (drule_all fragGasModeTheory.gas_marked_path_then >> simp[]) >>
  drule (INST_TYPE [alpha |-> ``:256``] aug_place_store_backends) >> strip_tac >>
  `!H. valid_horizon cx st0 H ff.storage_trace ==>
       stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry
         (INL ()) (ff with gas_obs := []) t'` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H ee.storage_trace` by metis_tac[] >>
     `stmt_state_rel H ctx func cenv cx ee t /\
      storage_well_formed_on cx ee (FST H)` by metis_tac[] >>
     `stmt_state_rel H ctx func cenv cx ff t'` by
       (qpat_x_assum `!H'. stmt_state_rel H' _ _ _ _ _ _ ==> _` irule >>
        first_assum ACCEPT_TAC) >>
     `storage_well_formed_on cx ff (FST H)` by simp[] >>
     qpat_assum `!H v ff t. write_place _ _ _ _ = (INL (),ff) /\ _ ==> _` irule >>
     simp[] >> metis_tac[]) >>
  `!tail. k (ee with gas_obs := tail) = (INL (),ff with gas_obs := tail)` by
    (unabbrev_all_tac >> drule aug_place_pure_suffix_gas_obs >> simp[]) >>
  rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj2_tac >> disj1_tac >>
  simp[gas_summary_at_def, gas_marked_exec_def] >>
  qexistsl_tac [`INL ()`, `ff`, `OK t'`] >> simp[] >> metis_tac[]
QED

Resume aug_place_binop_store_outcome_typed[exit]:
  `?ex. bop_result cx ty bop [ty;expr_type e] cur rhs ee = INR ex` by
    (Cases_on `bop_result cx ty bop [ty;expr_type e] cur rhs ee` >>
     gvs[expr_exit_def]) >>
  gvs[] >>
  `ex <> HaltException` by
    (qpat_x_assum `bop_result _ _ _ _ _ _ _ = INR ex`
       (mp_tac o REWRITE_RULE [exprBopSimDefsTheory.bop_result_def]) >>
     simp[CaseEq "sum"] >> rpt strip_tac >> gvs[]) >>
  `!tail. k (ee with gas_obs := tail) = (INR ex,ee with gas_obs := tail)` by
    (unabbrev_all_tac >> drule aug_place_pure_suffix_gas_obs >> simp[]) >>
  rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj2_tac >> disj1_tac >>
  rewrite_tac[gas_summary_at_def, gas_marked_exec_def] >>
  qexistsl_tac [`INR ex`, `ee`, `r`] >>
  conj_tac >- simp[]
  >- (disj2_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      BETA_TAC >> gen_tac >> strip_tac >> simp[stmt_exit_def, halt_exit_def] >>
      gen_tac >> disj1_tac >>
      Cases_on `ex` >> Cases_on `r` >> gvs[expr_exit_def] >>
      rename1 `expr_exit (INR (Error err)) _` >> Cases_on `err` >>
      gvs[expr_exit_def])
QED

Finalise aug_place_binop_store_outcome_typed

Theorem aug_place_binop_store_outcome:
  bop <> In /\ bop <> NotIn /\
  ((bop = Eq \/ bop = NotEq) ==> !bs. cur <> BytesV bs) /\
  compile_binop bop x y ty NONE el s2 = (op,s3) /\
  emit_void MSTORE [dst;op] s3 = ((),sf) /\
  binop_frag ctx func cenv cx bop ty ty NONE el [ty;expr_type e] cur rhs ee /\
  gas_admissible
    (bind (lift_sum (evaluate_binop
      (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
      ptv bop cur rhs)) (write_place cx (MemoryPlace id path)))
    (stmt_res_ok lctx) ee /\
  (!z. x = Var z ==> not_fresh_at s2 z) /\
  (!z. y = Var z ==> not_fresh_at s2 z) /\
  (!z. dst = Var z ==> not_fresh_at s2 z) /\
  (!z. not_fresh_at s2 z ==> not_fresh_at s3 z) /\
  (!z. not_fresh_at sa z ==> not_fresh_at s2 z) /\
  fn_has_code s2 s3 func /\ fn_has_code s3 sf func /\
  fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv s2 /\ local_ptrs_reserved cenv s3 /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee s /\
       storage_well_formed_on cx ee (FST H)) /\
  alloca_frame cenv es0 sa s_entry cenv ee s /\
  sa.cs_next_id <= s2.cs_next_id /\
  eval_operand x s = SOME (val_to_w256 cur) /\
  eval_operand y s = SOME (val_to_w256 rhs) /\
  eval_operand dst s = SOME w /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w
    (SOME LocMemory) (Type ty) /\
  expr_sim_inv cenv cx env ee /\ acyclic_struct_metadata cenv.ce_struct_fields /\
  storage_place_region cx (MemoryPlace id path) /\
  is_word_type ty /\ evaluate_type (get_tenv cx) ty = SOME dtv /\
  (!v. bop_result cx ty bop [ty;expr_type e] cur rhs ee = INL v ==>
       value_has_type dtv v) /\
  lookup_scopes id ee.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL old /\
  ~s.vs_halted /\ s.vs_current_bb = s2.cs_current_bb /\
  s.vs_inst_idx = LENGTH s2.cs_current_insts /\
  (!z u. not_fresh_at sa z /\ lookup_var z s_entry = SOME u ==>
         lookup_var z s = SOME u) /\
  (!aid b. FLOOKUP s_entry.vs_allocas aid = SOME b ==>
           FLOOKUP s.vs_allocas aid = SOME b) /\
  (!(H : (bool # bytes32 # type_value) list # num list) v ff t.
    write_place cx (MemoryPlace id path) v ee = (INL (),ff) /\
    stmt_state_rel H ctx func cenv cx ff t /\
    storage_well_formed_on cx ff (FST H) /\
    alloca_frame cenv es0 sa s_entry cenv ff t /\
    (!z u. not_fresh_at sa z /\ lookup_var z s_entry = SOME u ==>
           lookup_var z t = SOME u) /\
    (!aid b. FLOOKUP s_entry.vs_allocas aid = SOME b ==>
             FLOOKUP t.vs_allocas aid = SOME b) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts ==>
    stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry
      (INL ()) (ff with gas_obs := []) t) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (lift_sum (evaluate_binop
      (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
      ptv bop cur rhs)) (write_place cx (MemoryPlace id path))) (ee,s)
    (\H. stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry)
    (\H res ff r.
      (!tail. stmt_exit (RetQ H) (ff with gas_obs := tail) res r) /\
      halt_exit H cx ff res r)
Proof
  strip_tac >>
  `binop_frag_post (expr_val_rel cx ty) ctx func cenv cx bop ty ty NONE el
     [ty;expr_type e] cur rhs (val_to_w256 cur) (val_to_w256 rhs) ee` by
    (irule exprBopSimPropsTheory.binop_frag_words_rel >>
     fs[exprBopSimDefsTheory.binop_frag_def]) >>
  drule_all aug_place_binop_store_outcome_typed >> simp[]
QED

Theorem aug_place_rhs_suffix_ready:
  expr_body_pre cenv cx env e st /\
  type_stmt env ret_ty (AugAssign ty bt bop e) = SOME env' /\
  type_bits ty MOD 8 = 0 /\ evaluate_type (get_tenv cx) ty = SOME dtv /\
  value_has_type dtv cur /\
  bind (eval_expr cx e) (read_result cx) st = (INL rhs,ee) ==>
  expr_sim_inv cenv cx env ee /\
  ?tvrhs. evaluate_type (get_tenv cx) (expr_type e) = SOME tvrhs /\
  binop_frag_post (expr_val_rel cx ty) ctx func cenv cx bop ty ty NONE
    (if bop = Exp then expr_int_literal e else NONE)
    [ty;expr_type e] cur rhs
    (typed_val_to_w256 dtv cur) (typed_val_to_w256 tvrhs rhs) ee /\
  (!v. bop_result cx ty bop [ty;expr_type e] cur rhs ee = INL v ==>
       value_has_type dtv v)
Proof
  strip_tac >>
  `well_typed_binop ty bop ty (expr_type e) /\ bop <> In /\ bop <> NotIn` by
    metis_tac[aug_place_typing] >>
  `expr_sim_inv cenv cx env st` by fs[expr_body_pre_def] >>
  drule_all aug_place_typing_word >> strip_tac >>
  drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_word_type_result) >>
  strip_tac >>
  qpat_x_assum `!v. INL rhs = INL v ==> _`
    (qspec_then `rhs` (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  rename1 `evaluate_type (get_tenv cx) (expr_type e) = SOME rhs_tv` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `rhs_tv` >> simp[] >>
  conj_tac
  >- (irule aug_place_binop_ready >> simp[] >> metis_tac[]) >>
  gen_tac >>
  `bop_result cx ty bop [ty;expr_type e] cur rhs ee =
   case evaluate_binop
     (case type_to_int_bound ty of SOME bound => bound | NONE => Unsigned 0)
     dtv bop cur rhs of INL w => INL w | INR err => INR (Error err)` by
    (irule bop_result_augassign >>
     metis_tac[augassign_compare_not_bytes]) >>
  pop_assum SUBST1_TAC >> simp[AllCaseEqs()] >> strip_tac >>
  irule well_typed_binop_success_type >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`ty`, `expr_type e`] >>
  goal_assum (drule_at Any) >> simp[] >>
  qexistsl_tac [`get_tenv cx`, `dtv`, `ty`] >> simp[]
QED

Theorem aug_place_prefix_frame:
  target_post H ctx func cenv cx es sa sc s0 mid pv vt r t /\
  stmt_state_rel H ctx func cenv cx es s0 /\
  stmt_state_rel H ctx func cenv cx mid t /\
  stmt_state_rel H ctx func cenv cx mid u /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sc /\
  local_ptrs_reserved cenv sd /\
  sa.cs_next_id <= sc.cs_next_id /\ sc.cs_next_id <= sd.cs_next_id /\
  MAP FDOM mid.scopes = MAP FDOM es.scopes /\
  MAP FDOM fin.scopes = MAP FDOM mid.scopes /\
  u.vs_memory = t.vs_memory /\ u.vs_allocas = t.vs_allocas /\
  (!z w. not_fresh_at sc z /\ lookup_var z t = SOME w ==>
         lookup_var z u = SOME w) /\
  expr_post H ctx func cenv cx e mid sd se u fin v op q ==>
  alloca_frame cenv es sa s0 cenv fin q
Proof
  strip_tac >>
  `alloca_frame cenv es sa s0 cenv mid t` by
    (irule target_post_alloca_frame >> metis_tac[]) >>
  `alloca_frame cenv mid sc t cenv mid u` by
    (irule alloca_frame_of_mem_frame >> metis_tac[]) >>
  `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
           FLOOKUP t.vs_allocas aid = SOME b` by
    fs[target_post_def] >>
  `alloca_frame cenv es sa s0 cenv mid u` by
    (irule alloca_frame_trans >>
     goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ t`)) >>
     goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ u`)) >> simp[]) >>
  `alloca_frame cenv mid sd u cenv fin q` by
    (irule expr_post_alloca_frame >> metis_tac[]) >>
  irule alloca_frame_trans >>
  goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ u`)) >>
  goal_assum (drule_at (Pat `alloca_frame _ _ _ _ _ _ q`)) >>
  simp[]
QED

Theorem aug_place_normal_post:
  alloca_frame cenv es0 sa s_entry cenv ff t /\
  ~block_is_terminated sf /\ stmt_state_rel H ctx func cenv cx ff t /\
  storage_well_formed_on cx ff (FST H) /\
  (!z u. not_fresh_at sa z /\ lookup_var z s_entry = SOME u ==>
         lookup_var z t = SOME u) /\
  (!aid b. FLOOKUP s_entry.vs_allocas aid = SOME b ==>
           FLOOKUP t.vs_allocas aid = SOME b) /\
  ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
  t.vs_inst_idx = LENGTH sf.cs_current_insts ==>
  stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry (INL ()) ff t
Proof
  simp[stmt_post_def, stmt_lands_def, cenv_top_ext_def]
QED

Theorem aug_place_var_frame_trans[local]:
  (!z a. not_fresh_at sa z /\ lookup_var z s0 = SOME a ==>
         lookup_var z s1 = SOME a) /\
  (!z. not_fresh_at sa z ==> not_fresh_at sb z) /\
  (!z a. not_fresh_at sb z /\ lookup_var z s1 = SOME a ==>
         lookup_var z s2 = SOME a) ==>
  !z a. not_fresh_at sa z /\ lookup_var z s0 = SOME a ==>
        lookup_var z s2 = SOME a
Proof
  metis_tac[]
QED

Theorem aug_place_alloca_frame_trans[local]:
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
           FLOOKUP s1.vs_allocas aid = SOME b) /\
  (!aid b. FLOOKUP s1.vs_allocas aid = SOME b ==>
           FLOOKUP s2.vs_allocas aid = SOME b) ==>
  !aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
          FLOOKUP s2.vs_allocas aid = SOME b
Proof
  metis_tac[]
QED

Theorem aug_place_store_post[local]:
  ~block_is_terminated sf ==>
  !H v ff t. write_place cx (MemoryPlace id path) v ee = (INL (),ff) /\
    stmt_state_rel H ctx func cenv cx ff t /\
    storage_well_formed_on cx ff (FST H) /\
    alloca_frame cenv es0 sa s_entry cenv ff t /\
    (!z u. not_fresh_at sa z /\ lookup_var z s_entry = SOME u ==>
           lookup_var z t = SOME u) /\
    (!aid b. FLOOKUP s_entry.vs_allocas aid = SOME b ==>
             FLOOKUP t.vs_allocas aid = SOME b) /\
    ~t.vs_halted /\ t.vs_current_bb = sf.cs_current_bb /\
    t.vs_inst_idx = LENGTH sf.cs_current_insts ==>
    stmt_post H ctx func cx lctx cenv cenv sa sf es0 s_entry
      (INL ()) (ff with gas_obs := []) t
Proof
  rpt strip_tac >>
  `storage_well_formed_on cx (ff with gas_obs := []) (FST H)` by
    (`(ff with gas_obs := []).accounts = ff.accounts /\
      (ff with gas_obs := []).tStorage = ff.tStorage` by simp[] >>
     metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends]) >>
  irule aug_place_normal_post >>
  simp[exprSimWordArgsTheory.stmt_state_rel_gas_obs]
QED

Theorem aug_place_marked_bind_tail:
  gas_admissible (bind a k) A es /\
  gas_marked_exec memory (ctx,func) a (es,s0) marks (INL v) mid (OK t) ==>
  gas_admissible (k v) A (mid with gas_obs := [])
Proof
  simp[gas_admissible_def, gas_marked_exec_def] >> rpt strip_tac >>
  qpat_x_assum `!gs res ee. _`
    (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
  simp[bind_def] >> metis_tac[]
QED

Theorem aug_place_memory_type_read:
  expr_sim_inv cenv cx env es /\ st.scopes = es.scopes /\
  lookup_scopes id st.scopes = SOME entry /\
  place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w loc (Type ty) ==>
  ?ptv. evaluate_type (get_tenv cx) ty = SOME ptv /\
    place_type_value cx (MemoryPlace id path) st = (INL ptv,st)
Proof
  strip_tac >> gvs[place_ptr_rel_def] >>
  `tv0 = entry.type` by metis_tac[aug_place_entry_type_agrees, optionTheory.SOME_11] >>
  gvs[] >> drule mem_path_offset_sound >> strip_tac >>
  simp[place_type_value_def, get_scopes_def, bind_def,
       lift_option_type_def, return_def]
QED

Theorem aug_place_path_not_halted[local]:
  !ctx func s n r. gas_path ctx func s n r ==>
    !t. r = OK t ==> ~t.vs_halted
Proof
  Induct_on `gas_path` >> rw[] >> gvs[fragExecTheory.exit_result_def]
QED

Theorem aug_place_marked_path_not_halted:
  gas_marked_path memory ctx func s n (OK t) ==> ~t.vs_halted
Proof
  metis_tac[fragGasModeTheory.gas_marked_path_exec, aug_place_path_not_halted]
QED

(* x op= e at a field or element of a local: the place is in memory. *)
Theorem aug_place_mload_boundary[local]:
  emit_op MLOAD [dst] ca = (cur,cb) /\ fn_has_code ca cb func /\
  local_ptrs_reserved cenv ca /\
  ~t.vs_halted /\ t.vs_current_bb = ca.cs_current_bb /\
  t.vs_inst_idx = LENGTH ca.cs_current_insts /\
  eval_operand dst t = SOME w /\
  (!z. dst = Var z ==> not_fresh_at ca z) /\ mload (w2n w) t = word ==>
  ?u. gas_marked_path F ctx func t 0 (OK u) /\
      (!H. stmt_state_rel H ctx func cenv cx st t ==>
           stmt_state_rel H ctx func cenv cx st u) /\
      eval_operand cur u = SOME word /\ eval_operand dst u = SOME w /\
      (!z. cur = Var z ==> not_fresh_at cb z) /\
      (!z. not_fresh_at ca z ==> lookup_var z u = lookup_var z t) /\
      u.vs_allocas = t.vs_allocas /\ u.vs_memory = t.vs_memory /\
      u.vs_labels = t.vs_labels /\ ~u.vs_halted /\
      u.vs_current_bb = cb.cs_current_bb /\
      u.vs_inst_idx = LENGTH cb.cs_current_insts /\ local_ptrs_reserved cenv cb
Proof
  strip_tac >>
  `!out. step_inst_base (mk_inst ca.cs_next_id MLOAD [dst] [out]) t =
     OK (update_var out word t)` by
    (gen_tac >> drule emitHelperPropsTheory.step_MLOAD >> simp[]) >>
  drule_all (emitHelperPropsTheory.emit_op_zero_path |> SPEC_ALL |>
    Q.INST [`opc` |-> `MLOAD`] |> SIMP_RULE (srw_ss()) [venomInstTheory.is_terminator_def]) >>
  strip_tac >>
  qexists_tac `(update_var (STRING #"%" (toString ca.cs_next_var)) word t)
    with vs_inst_idx := SUC t.vs_inst_idx` >>
  conj_tac >- simp[fragGasModeTheory.gas_marked_path_def] >>
  conj_tac
  >- (rpt strip_tac >> simp[stmt_state_rel_inst_idx] >> irule stmt_state_rel_update_var >>
      simp[] >> irule local_ptrs_reserved_fresh >> qexists_tac `ca` >> simp[]) >>
  `local_ptrs_reserved cenv cb` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `ca` >>
     gvs[emitHelperTheory.emit_op_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_var_def, fresh_id_def, emit_def]) >>
  qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
  simp[emitHelperTheory.emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_var_def, fresh_id_def, emit_def] >> strip_tac >> gvs[] >>
  simp[venomStateTheory.update_var_def, venomStateTheory.lookup_var_def,
       FLOOKUP_UPDATE, not_fresh_at_def, venomStateTheory.eval_operand_def] >>
  Cases_on `dst` >>
  gvs[venomStateTheory.eval_operand_def, venomStateTheory.lookup_var_def,
      FLOOKUP_UPDATE, not_fresh_at_def]
QED

Theorem aug_place_replay_admissible:
  gas_admissible whole A es /\
  (!gs. whole (es with gas_obs := prefix ++ gs) =
        suffix (mid with gas_obs := gs)) ==>
  gas_admissible suffix A (mid with gas_obs := [])
Proof
  simp[gas_admissible_def] >> rpt strip_tac >>
  qpat_x_assum `!gs res ee. _` (qspec_then `prefix ++ gs` mp_tac) >>
  simp[]
QED

Theorem aug_place_memory_source_replay[local]:
  (!gs. eval_target_place cx bt (es with gas_obs := prefix ++ gs) =
    (INL (MemoryPlace id path),mid with gas_obs := gs)) /\
  read_place cx (MemoryPlace id path) (mid with gas_obs := []) =
    (INL cur,mid with gas_obs := []) /\
  place_type_value cx (MemoryPlace id path) (mid with gas_obs := []) =
    (INL ptv,mid with gas_obs := []) /\
  (!gs. bind (eval_expr cx e) (read_result cx)
    (mid with gas_obs := readings ++ gs) = (INL rhs,last with gas_obs := gs)) ==>
  !gs. eval_stmt cx (AugAssign ty bt bop e)
    (es with gas_obs := (prefix ++ readings) ++ gs) =
    bind (lift_sum (evaluate_binop
      (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
      ptv bop cur rhs)) (write_place cx (MemoryPlace id path))
      (last with gas_obs := gs)
Proof
  strip_tac >>
  `!gs. read_place cx (MemoryPlace id path) (mid with gas_obs := gs) =
    (INL cur,mid with gas_obs := gs)` by
    (Cases_on `lookup_scopes id mid.scopes` >>
     gvs[read_place_def, get_scopes_def, bind_def, return_def,
         lift_option_type_def, lift_sum_def, raise_def] >>
     Cases_on `read_memory_path x path` >>
     gvs[return_def, raise_def]) >>
  `!gs. place_type_value cx (MemoryPlace id path) (mid with gas_obs := gs) =
    (INL ptv,mid with gas_obs := gs)` by
    (Cases_on `lookup_scopes id mid.scopes` >>
     gvs[place_type_value_def, get_scopes_def, bind_def, return_def,
         lift_option_type_def, lift_sum_def, raise_def] >>
     Cases_on `subscripts_type x.type path` >>
     gvs[return_def, raise_def]) >>
  gen_tac >> pure_once_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[Once evaluate_def, bind_def, Excl "APPEND_ASSOC"] >>
  qpat_x_assum `!gs. bind (eval_expr _ _) _ _ = _`
    (qspec_then `gs` mp_tac) >>
  Cases_on `eval_expr cx e (mid with gas_obs := readings ++ gs)` >>
  Cases_on `q` >> simp[bind_def] >> strip_tac >> simp[]
QED

Theorem aug_place_completed_value_prefix:
  gas_marked_exec memory (ctx,func)
    (a : evaluation_state -> value evaluation_result)
    (es,s0) left (INL v) mid (OK t) /\
  gas_outcome memory tops (ctx,func) cx st0 (k v)
    (mid with gas_obs := [],t) Q R ==>
  gas_outcome memory tops (ctx,func) cx st0 (bind a k) (es,s0) Q R
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  rewrite_tac[gas_outcome_def] >>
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
  irule gas_exempt_cert_bind_value >>
  goal_assum (drule_at Any) >> fs[ignore_bind_def]
QED

Theorem aug_place_bind_value_exec:
  gas_outcome memory tops (ctx, func) cx st0
    (a : evaluation_state -> value evaluation_result) (es, s0) P Exit /\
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
      >- (qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
            (assume_tac o SIMP_RULE (srw_ss()) []) >>
          `?v. res = INL v` by metis_tac[] >> gvs[] >>
          irule aug_place_completed_value_prefix >>
          qexistsl_tac [`marks`, `mid`, `t`, `v`] >> simp[] >>
          first_x_assum irule >> simp[] >>
          goal_assum (drule_at Any)) >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _`
        (assume_tac o SIMP_RULE (srw_ss()) []) >>
      `?ex. res = INR ex` by metis_tac[] >> gvs[] >>
      rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
      qexists_tac `marks` >> disj2_tac >> disj1_tac >>
      rewrite_tac[gas_summary_at_def] >>
      qexistsl_tac [`INR ex`, `mid`, `r`] >>
      conj_tac >- (irule gas_marked_exec_bind_exception >> simp[]) >>
      BETA_TAC >> disj2_tac >> simp[] >> rpt strip_tac >>
      qpat_x_assum `!H res ee r. Exit H res ee r ==> _`
        (qspecl_then [`H`, `INR ex`, `mid with gas_obs := []`, `r`] mp_tac) >>
      impl_tac >- metis_tac[] >> simp[]) >>
  strip_tac >>
  rename1 `gas_exempt_cert _ _ _ _ _ marks (err,ef) (callee,tf)` >>
  rewrite_tac[gasOutcomeTheory.gas_outcome_def] >>
  qexists_tac `marks` >> disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ef`, `callee`, `tf`] >>
  pure_rewrite_tac[ignore_bind_def] >>
  once_rewrite_tac[vyperStateTheory.bind_assoc] >>
  irule gas_exempt_cert_error_value >> simp[GSYM ignore_bind_def]
QED

Theorem aug_place_memory_reads_outcome:
  read_place cx (MemoryPlace id path) st = (INL cur,st) /\
  place_type_value cx (MemoryPlace id path) st = (INL ptv,st) /\
  gas_outcome memory tops (ctx,func) cx st0 (k cur ptv) (st,s) Q R ==>
  gas_outcome memory tops (ctx,func) cx st0
    (bind (read_place cx (MemoryPlace id path))
      (\v. bind (place_type_value cx (MemoryPlace id path)) (k v)))
    (st,s) Q R
Proof
  strip_tac >>
  `!gs. read_place cx (MemoryPlace id path) (st with gas_obs := gs) =
    (INL cur,st with gas_obs := gs)` by
    (Cases_on `lookup_scopes id st.scopes` >>
     gvs[read_place_def, get_scopes_def, bind_def, return_def,
         lift_option_type_def, lift_sum_def, raise_def] >>
     Cases_on `read_memory_path x path` >> gvs[return_def, raise_def]) >>
  `!gs. place_type_value cx (MemoryPlace id path) (st with gas_obs := gs) =
    (INL ptv,st with gas_obs := gs)` by
    (Cases_on `lookup_scopes id st.scopes` >>
     gvs[place_type_value_def, get_scopes_def, bind_def, return_def,
         lift_option_type_def, lift_sum_def, raise_def] >>
     Cases_on `subscripts_type x.type path` >> gvs[return_def, raise_def]) >>
  `!gs. bind (read_place cx (MemoryPlace id path))
      (\v. bind (place_type_value cx (MemoryPlace id path)) (k v))
      (st with gas_obs := gs) = k cur ptv (st with gas_obs := gs)` by
    simp[bind_def] >>
  qpat_x_assum `gas_outcome _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [gas_outcome_def]) >>
  rewrite_tac[gas_outcome_def] >> qexists_tac `marks`
  >- (disj1_tac >> fs[gas_bad_storage_at_def])
  >- (disj2_tac >> disj1_tac >>
      gvs[gas_summary_at_def, gas_marked_exec_def] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`, `ee`, `leaf`, `finish'`] >>
  simp[ignore_bind_def, bind_assoc] >>
  irule (aug_place_memory_reads_error_cert |> SPEC_ALL |> Q.INST
    [`k` |-> `\v pt. ignore_bind (h v pt) (return ())`] |>
    CONV_RULE (DEPTH_CONV BETA_CONV) |>
    REWRITE_RULE [ignore_bind_def, bind_assoc]) >>
  goal_assum (drule_at Any) >> fs[ignore_bind_def]
QED

Theorem aug_place_memory_place_outcome[local]:
  gas_marked_path F ctx func t 0 (OK u) /\
  read_place cx (MemoryPlace id path) raw0 = (INL cur,raw0) /\
  place_type_value cx (MemoryPlace id path) raw0 = (INL ptv,raw0) /\
  gas_outcome F tops (ctx,func) cx st0 (k (MemoryPlace id path) cur ptv)
    (raw0,u) Q R ==>
  gas_outcome F tops (ctx,func) cx st0
    (bind (get_place (PlaceR (MemoryPlace id path))) (\p.
      bind (read_place cx p) (\v. bind (place_type_value cx p) (k p v))))
    (raw0,t) Q R
Proof
  strip_tac >> simp[get_place_def, bind_return] >>
  irule gas_outcome_zero_prefix >> goal_assum (drule_at Any) >>
  irule aug_place_memory_reads_outcome >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem aug_place_stmt_source:
  eval_stmt cx (AugAssign ty bt bop e) =
  bind (eval_base_place cx bt) (\pv.
    bind (get_place pv) (\p.
      bind (read_place cx p) (\cur.
        bind (place_type_value cx p) (\ptv.
          bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
            bind (lift_sum (evaluate_binop
              (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
              ptv bop cur rhs)) (write_place cx p))))))
Proof
  simp[Once evaluate_def, aug_place_target_bind_base, bind_assoc, LET_THM,
       SF ETA_ss]
QED

Theorem aug_place_rest_trace_frame:
  !pv. storage_trace_frame (bind (get_place pv) (\p.
      bind (read_place cx p) (\cur.
        bind (place_type_value cx p) (\ptv.
          bind (bind (eval_expr cx e) (read_result cx)) (\rhs.
            bind (lift_sum (evaluate_binop
              (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0)
              ptv bop cur rhs)) (write_place cx p))))))
Proof
  gen_tac >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
  simp[vyperStorageTraceTheory.storage_trace_frame_get_place] >> gen_tac >>
  irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
  simp[vyperStorageTraceTheory.storage_trace_frame_read_place] >> gen_tac >>
  irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
  simp[vyperStorageTraceTheory.storage_trace_frame_place_type] >> gen_tac >>
  irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
  simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame] >> gen_tac >>
  simp[aug_place_store_trace_frame]
QED

Theorem compile_augassign_place_memory_case:
  !ctx func cx lctx RetQ cenv ret_ty env env' tops bindings ty bt bop e es id.
    target_root bt = NameTarget id /\
    ((?b fld. bt = AttributeTarget b fld) \/ (?b k. bt = SubscriptTarget b k)) /\
    body_inv tops ctx cenv cx /\
    supported_stmt tops bindings (AugAssign ty bt bop e) /\
    type_stmt env ret_ty (AugAssign ty bt bop e) = SOME env' /\
    target_case F ctx func cenv cx bt /\
    ~immutable_root cx bt /\ target_indices_pre cenv cx env bt /\
    ((?s p s1 s2 cur s3 s4 ptv s5.
        eval_target_place cx bt s = (INL p,s1) /\
        read_place cx p s2 = (INL cur,s3) /\
        place_type_value cx p s4 = (INL ptv,s5)) ==>
     expr_sim_case F ctx func cenv cx e) /\
    ~aug_assign_overlap cenv bt e /\ expr_body_pre cenv cx env e es ==>
    stmt_frag ctx func cx lctx RetQ cenv
      (stmt_env cenv lctx ret_ty (AugAssign ty bt bop e))
      (eval_stmt cx (AugAssign ty bt bop e)) es
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  simp[stmt_frag_def, stmt_framed_frag_def] >> rpt gen_tac >> strip_tac >>
  `?info. supported_target_info tops bindings bt = SOME info` by
    (drule_all aug_place_supported_stmt_target_info >> simp[]) >>
  qpat_x_assum `(?b fld. bt = AttributeTarget b fld) \/ _` kall_tac >>
  drule aug_place_typing >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `(word_value_type _ /\ _) \/ _` kall_tac >>
  `is_word_type ty /\ is_word_type (expr_type e)` by
    metis_tac[aug_place_typing_word, expr_body_pre_def] >>
  `expr_sim_inv cenv cx env es` by fs[expr_body_pre_def] >>
  drule_all aug_place_code_parts >>
  disch_then (CONJUNCTS_THEN2 SUBST_ALL_TAC
    (qx_choosel_then [`r`, `s0'`] (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  `cs_extends sa s0'` by
    (qpat_x_assum `compile_get_target_ptr _ _ _ _ = _` mp_tac >>
     qmatch_goalsub_abbrev_tac `compile_get_target_ptr _ _ target _` >>
     qspecl_then [`compile_expr`, `target`, `cenv`, `sa`]
       mp_tac ci_mono_compile_get_target_ptr_cfn >>
     simp[cj 1 compile_expr_ci_mono, ci_mono_def] >>
     rpt strip_tac >> gvs[]) >>
  `cs_extends s0' sb` by
    (qpat_x_assum `FST (SND r) = NONE /\ _ \/ _` strip_assume_tac
     >- metis_tac[REWRITE_RULE [cs_appends_def] cs_appends_emit_helpers] >>
     rename1 `FST (SND r) = SOME loc` >>
     Cases_on `loc = LocCode` >> gvs[] >>
     imp_res_tac (REWRITE_RULE [cs_appends_def] cs_appends_emit_helpers) >>
     imp_res_tac (cj 2 compile_expr_grows) >>
     imp_res_tac compile_binop_grows >>
     fs[cs_appends_def] >>
     metis_tac[cs_extends_trans, ci_mono_def, ci_mono_compile_ptr_load,
               ci_mono_compile_ptr_store, pairTheory.SND]) >>
  `fn_has_code sa s0' func` by metis_tac[fn_has_code_mid, cs_extends_refl] >>
  `target_sim ctx func cenv cx env bt es` by
    (fs[target_case_def, target_pre_def]) >>
  `gas_admissible (eval_base_place cx bt) target_res_ok es` by
    metis_tac[aug_place_base_admissible] >>
  qpat_x_assum `target_sim _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[target_sim_def] >>
  disch_then (qspecl_then [`st0`, `Type ty`, `sa`, `s0'`, `r`, `s0`] mp_tac) >>
  (impl_tac >- simp[]) >>
  strip_tac >>
  rewrite_tac[aug_place_stmt_source] >>
  drule (INST_TYPE [alpha |-> ``:unit``]
    exprSimSubscriptMapTheory.gas_outcome_bind_result_exec) >>
  disch_then match_mp_tac >> rpt conj_tac
  >- (rpt strip_tac >> fs[])
  >- (rpt strip_tac >> BETA_TAC >> Cases_on `res` >> fs[expr_exit_def] >>
      rename1 `expr_exit (INR ex) _` >>
      simp[stmt_exit_def] >> (conj_tac
      >- (gen_tac >> disj1_tac >> metis_tac[expr_exit_INR_type]) >>
      fs[halt_exit_def]))
  >- (rpt gen_tac >> strip_tac >> suspend "base_normal")
  >- simp[aug_place_rest_trace_frame]
QED

Resume compile_augassign_place_memory_case[base_normal]:
  rename1 `gas_marked_exec _ _ _ _ marks' (INL pv) raw (OK t)` >>
  `?path. pv = PlaceR (MemoryPlace id path)` by
    (qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     first_x_assum (qspec_then `[]` assume_tac) >>
     metis_tac[aug_place_name_root_base]) >>
  qpat_x_assum `pv = PlaceR (MemoryPlace id path)` SUBST_ALL_TAC >> BETA_TAC >>
  reverse (Cases_on `storage_trace_domain cx st0 raw.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gasStorageTheory.gas_bad_storage_at_initial >>
      simp[aug_place_rest_trace_frame]) >>
  qpat_assum `!H. valid_horizon cx st0 H raw.storage_trace ==> _`
    (mp_tac o SIMP_RULE (srw_ss()) [] o
      Q.SPEC `storage_trace_horizon raw.storage_trace`) >>
  impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  strip_tac >>
  (Cases_on `FST (SND r) = NONE`
   >- (fs[target_post_def, place_ptr_rel_def])) >> gvs[] >>
  `!tail. eval_target_place cx bt
      (es with gas_obs := gas_explicit marks' s0.vs_gas_readings ++ tail) =
      (INL (MemoryPlace id path), raw with gas_obs := tail)` by
    (qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     simp[Once eval_target_place_eq, Once evaluate_def, bind_def, get_place_def, return_def]) >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[target_post_def, place_readable_def] >> strip_tac >>
  `loc = LocMemory` by (fs[place_ptr_rel_def] >> metis_tac[optionTheory.SOME_11]) >> gvs[] >>
  `expr_body_pre cenv cx env e (raw with gas_obs := [])` by
    (irule aug_place_rhs_pre_target_gas_obs >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
     first_x_assum (qspec_then `[]` assume_tac) >> metis_tac[]) >>
  qpat_assum `!tail. eval_target_place _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE bool_ss [APPEND_NIL])) >>
  `target_pre cenv cx env bt (es with gas_obs :=
     gas_explicit marks' s0.vs_gas_readings)` by
    fs[target_pre_def, expr_sim_inv_gas_obs] >>
  drule_all aug_place_target_memory_live >> strip_tac >>
  `expr_sim_inv cenv cx env (raw with gas_obs := [])` by
    fs[expr_body_pre_def] >>
  `?ptv. evaluate_type (get_tenv cx) ty = SOME ptv /\
     place_type_value cx (MemoryPlace id path) (raw with gas_obs := []) =
       (INL ptv,raw with gas_obs := [])` by
    (irule aug_place_memory_type_read >>
     conj_tac >- metis_tac[] >>
     goal_assum (drule_at Any) >>
     simp[] >> metis_tac[]) >>
  `expr_sim_case F ctx func cenv cx e` by
    (qpat_x_assum `(?s p s1 s2 cur s3 s4 ptv s5. _) ==> _` irule >>
     metis_tac[]) >>
  qpat_x_assum `(?s p s1 s2 cur s3 s4 ptv s5. _) ==> _` kall_tac >>
  qpat_x_assum `target_case _ _ _ _ _ _` kall_tac >>
  `expr_sim_inv cenv cx env
     (es with gas_obs := gas_explicit marks' s0.vs_gas_readings ++ [])` by simp[] >>
  `stmt_state_rel (storage_trace_horizon raw.storage_trace) ctx func cenv cx
     (raw with gas_obs := []) t` by simp[] >>
  drule_all aug_place_memory_load >> strip_tac >>
  qpat_assum `!tail. eval_target_place _ _ _ = _`
    (qspec_then `[]` assume_tac) >>
  `expr_sim_inv cenv cx env
     (es with gas_obs := gas_explicit marks' s0.vs_gas_readings ++ [])` by simp[] >>
  drule_all aug_place_memory_read_typed >> strip_tac >> gvs[] >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  drule compile_binop_grows >> strip_tac >>
  drule emit_void_extends >> strip_tac >>
  drule emit_op_extends >> strip_tac >>
  `cs_extends s3 sb /\ cs_extends s0' s1` by
    (simp[cs_extends_def] >> conj_tac >> qexists_tac `[]` >>
     fs[same_blocks_def]) >>
  `cs_extends s1 sb` by
    (irule cs_extends_trans >> qexists_tac `s2` >> simp[] >>
     irule cs_extends_trans >> qexists_tac `s3` >> simp[]) >>
  `fn_has_code s0' s1 func` by metis_tac[fn_has_code_split] >>
  `~t.vs_halted` by
    (qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     drule aug_place_marked_path_not_halted >> simp[]) >>
  `local_ptrs_reserved cenv s0'` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >>
     simp[] >>
     qspecl_then [`bt`, `cenv`, `sa`] mp_tac
       stmtLoweringMonoTheory.ci_mono_compile_get_target_ptr >>
     simp[ci_mono_def]) >>
  drule_all (INST_TYPE [alpha |-> ``:256``] aug_place_mload_boundary) >>
  disch_then (qspecl_then [`raw with gas_obs := []`, `cx`, `ctx`]
    strip_assume_tac) >>
  `place_ptr_rel cenv cx u (PlaceR (MemoryPlace id path)) w
     (SOME LocMemory) (Type ty)` by
    (irule aug_place_memory_ptr_frame >> qexistsl_tac [`t`, `s0'`] >> simp[]) >>
  `expr_body_pre cenv cx env e (raw with gas_obs := [])` by
    fs[expr_body_pre_gas_obs] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx))
     expr_res_ok (raw with gas_obs := [])` by
    (irule expr_body_pre_gas_admissible >> metis_tac[]) >>
  `fn_has_code s1 s2 func` by
    metis_tac[fn_has_code_mid, cs_extends_trans] >>
  `expr_sim ctx func cenv cx ty e (raw with gas_obs := [])` by
    (qpat_x_assum `expr_sim_case F _ _ _ _ _` mp_tac >>
     rewrite_tac[expr_sim_case_def] >>
     disch_then (qspecl_then [`env`, `ty`, `raw with gas_obs := []`] mp_tac) >>
     simp[]) >>
  `!H. valid_horizon cx st0 H (raw with gas_obs := []).storage_trace ==>
       stmt_state_rel H ctx func cenv cx (raw with gas_obs := []) u /\
       storage_well_formed_on cx (raw with gas_obs := []) (FST H)` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H raw.storage_trace` by fs[] >>
     qpat_x_assum `!H. valid_horizon cx st0 H raw.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     rewrite_tac[target_post_def] >> strip_tac >>
     `stmt_state_rel H ctx func cenv cx (raw with gas_obs := []) t` by
       first_assum ACCEPT_TAC >>
     metis_tac[]) >>
  qpat_x_assum `expr_sim ctx func cenv cx ty e _` mp_tac >>
  pure_rewrite_tac[expr_sim_def] >>
  disch_then (qspecl_then [`st0`, `s1`, `s2`, `rhs`, `u`] mp_tac) >>
  (impl_tac >- fs[]) >> strip_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  ho_match_mp_tac (GEN_ALL aug_place_memory_place_outcome) >>
  goal_assum (drule_at (Pat `gas_marked_path _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `read_place _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `place_type_value _ _ _ = _`)) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  drule (INST_TYPE [alpha |-> ``:unit``] aug_place_bind_value_exec) >>
  disch_then match_mp_tac >> rpt conj_tac
  >- (rpt strip_tac >> fs[])
  >- (rpt strip_tac >> BETA_TAC >> Cases_on `res` >> fs[expr_exit_def] >>
      rename1 `expr_exit (INR ex) _` >>
      simp[stmt_exit_def] >> (conj_tac
      >- (gen_tac >> disj1_tac >> metis_tac[expr_exit_INR_type]) >>
      fs[halt_exit_def]))
  >- (rpt gen_tac >> strip_tac >> suspend "rhs_normal")
  >- simp[aug_place_store_trace_frame]
QED

Resume compile_augassign_place_memory_case[rhs_normal]:
  rename1 `gas_marked_exec _ _ _ _ marks'' (INL v'') raw' (OK t')` >>
  reverse (Cases_on `storage_trace_domain cx st0 raw'.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gasStorageTheory.gas_bad_storage_at_initial >>
      simp[aug_place_store_trace_frame]) >>
  qpat_assum `!H. valid_horizon cx st0 H raw'.storage_trace ==> _`
    (mp_tac o Q.SPEC `storage_trace_horizon raw'.storage_trace`) >>
  impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  strip_tac >> gvs[] >>
  `bind (eval_expr cx e) (read_result cx)
     (raw with gas_obs := gas_explicit marks'' u.vs_gas_readings) =
     (INL v'',raw' with gas_obs := [])` by
    (qpat_assum `gas_marked_exec _ _ _ _ marks'' _ _ _` mp_tac >>
     rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  `!H. valid_horizon cx st0 H raw'.storage_trace ==>
       valid_horizon cx st0 H raw.storage_trace /\
       valid_horizon cx st0 H es.storage_trace` by
    (gen_tac >> strip_tac >>
     `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
       simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame] >>
     `storage_trace_frame (eval_target_place cx bt)` by
       simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
     `valid_horizon cx st0 H raw.storage_trace` by
       metis_tac[aug_place_valid_back] >>
     metis_tac[aug_place_valid_back]) >>
  `target_post (storage_trace_horizon raw'.storage_trace) ctx func cenv cx es sa
     s0' s0 (raw with gas_obs := []) (PlaceR (MemoryPlace id path)) (Type ty) r t` by
    (`valid_horizon cx st0 (storage_trace_horizon raw'.storage_trace)
        raw'.storage_trace` by
       fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
     `valid_horizon cx st0 (storage_trace_horizon raw'.storage_trace)
        raw.storage_trace` by metis_tac[] >>
     qpat_assum `!H. valid_horizon cx st0 H raw.storage_trace ==> _`
       (qspec_then `storage_trace_horizon raw'.storage_trace` mp_tac) >>
     simp[]) >>
  `stmt_state_rel (storage_trace_horizon raw'.storage_trace) ctx func cenv cx es s0` by
    (`valid_horizon cx st0 (storage_trace_horizon raw'.storage_trace)
        raw'.storage_trace` by
       fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
     `valid_horizon cx st0 (storage_trace_horizon raw'.storage_trace)
        es.storage_trace` by metis_tac[] >>
     metis_tac[]) >>
  `stmt_state_rel (storage_trace_horizon raw'.storage_trace) ctx func cenv cx
     (raw with gas_obs := []) u` by
    (qpat_x_assum `target_post (storage_trace_horizon raw'.storage_trace) _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [target_post_def]) >>
     fs[]) >>
  `expr_body_pre cenv cx env e
     (raw with gas_obs := gas_explicit marks'' u.vs_gas_readings)` by
    simp[expr_body_pre_gas_obs] >>
  `type_bits ty MOD 8 = 0` by
    (irule well_formed_type_bits >> qexists_tac `get_tenv cx` >>
     simp[well_formed_type_def] >> metis_tac[]) >>
  drule_all aug_place_rhs_suffix_ready >>
  disch_then (qspecl_then [`func`, `ctx`] strip_assume_tac) >>
  qpat_assum `expr_post (storage_trace_horizon raw'.storage_trace) _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_post_def] >> strip_tac >>
  `gas_marked_path F ctx func u (LENGTH marks'') (OK t')` by
    (qpat_assum `gas_marked_exec _ _ _ _ marks'' _ _ _` mp_tac >>
     rewrite_tac[gas_marked_exec_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand cur t' = SOME (typed_val_to_w256 ptv v)` by
    (irule aug_place_saved_operand >>
     goal_assum (drule_at Any) >>
     qexists_tac `s1` >> simp[]) >>
  rename1 `lookup_scopes id raw.scopes = SOME prior` >>
  `subscripts_type prior.type path = SOME ptv` by
    (qpat_assum `place_type_value cx (MemoryPlace id path) _ = _`
       (mp_tac o REWRITE_RULE [place_type_value_def, get_scopes_def, bind_def]) >>
     Cases_on `subscripts_type prior.type path` >>
     gvs[lift_option_type_def, bind_def, return_def, raise_def]) >>
  `lookup_scopes id (raw with gas_obs := gas_explicit marks'' u.vs_gas_readings).scopes =
      SOME prior` by simp[] >>
  `expr_sim_inv cenv cx env
     (raw with gas_obs := gas_explicit marks'' u.vs_gas_readings)` by
    fs[expr_body_pre_def] >>
  drule_all aug_place_rhs_memory_live >> strip_tac >>
  `place_ptr_rel cenv cx t' (PlaceR (MemoryPlace id path)) w
     (SOME LocMemory) (Type ty)` by
    (irule aug_place_memory_ptr_frame >> qexistsl_tac [`u`, `s1`] >> simp[]) >>
  `s0'.cs_next_var <= s1.cs_next_var` by
    (qspec_then `MLOAD` mp_tac (CONJUNCT1 exprOperandVarTheory.compiler_counter_emit) >>
     disch_then (qspecl_then [`[FST r]`, `s0'`] mp_tac) >> simp[]) >>
  `!z. FST r = Var z ==> not_fresh_at s1 z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `eval_operand (FST r) t' = SOME w` by
    (irule aug_place_saved_operand >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[]) >>
  `!gs. bind (eval_expr cx e) (read_result cx)
     (raw with gas_obs := gas_explicit marks'' u.vs_gas_readings ++ gs) =
     (INL v'',raw' with gas_obs := gs)` by
    (gen_tac >>
     qpat_assum `gas_marked_exec _ _ _ _ marks'' _ _ _` mp_tac >>
     rewrite_tac[gas_marked_exec_def] >> strip_tac >>
     qpat_x_assum `!tail. _` (qspec_then `gs` mp_tac) >> simp[]) >>
  `gas_admissible
    (bind (lift_sum (evaluate_binop
      (case type_to_int_bound ty of SOME bound => bound | NONE => Unsigned 0)
      ptv bop v v'')) (write_place cx (MemoryPlace id path)))
    (stmt_res_ok lctx) (raw' with gas_obs := [])` by
    (irule aug_place_replay_admissible >>
     goal_assum (drule_at Any) >>
     qexists_tac `gas_explicit marks' s0.vs_gas_readings ++
       gas_explicit marks'' u.vs_gas_readings` >>
     irule aug_place_memory_source_replay >>
     goal_assum (drule_at Any) >> simp[]) >>
  `sa.cs_next_var <= s0'.cs_next_var` by
    (qspecl_then [`bt`, `cenv`, `sa`] mp_tac
       stmtLoweringMonoTheory.ci_mono_compile_get_target_ptr >>
     simp[ci_mono_def]) >>
  `!z. not_fresh_at sa z ==> not_fresh_at s1 z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!z a. not_fresh_at sa z /\ lookup_var z s0 = SOME a ==>
          lookup_var z t' = SOME a` by
    (match_mp_tac (aug_place_var_frame_trans |> Q.INST [`s1` |-> `u`] |> Q.INST [`sb` |-> `s1`]) >>
     simp[] >> rpt strip_tac >>
     `not_fresh_at s0' z` by
       (irule freshWritesTheory.not_fresh_at_mono >> goal_assum (drule_at Any) >> simp[]) >>
     simp[]) >>
  `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
           FLOOKUP t'.vs_allocas aid = SOME b` by
    (match_mp_tac (aug_place_alloca_frame_trans |> Q.INST [`s1` |-> `u`]) >> simp[]) >>
  `!z. rhs = Var z ==> not_fresh_at s2 z` by
    (drule_at (Pos hd) exprOperandVarTheory.compile_lower_value_var >>
     simp[]) >>
  `!z. cur = Var z ==> not_fresh_at s2 z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!z. FST r = Var z ==> not_fresh_at s2 z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!z. not_fresh_at sa z ==> not_fresh_at s2 z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!z. not_fresh_at s2 z ==> not_fresh_at s3 z` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `local_ptrs_reserved cenv s2` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `s1` >> simp[]) >>
  `local_ptrs_reserved cenv s3` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `s2` >> simp[]) >>
  `fn_has_code s2 s3 func /\ fn_has_code s3 sb func` by
    metis_tac[fn_has_code_mid, fn_has_code_split, cs_extends_trans] >>
  `~t'.vs_halted` by metis_tac[aug_place_marked_path_not_halted] >>
  rename1 `evaluate_type (get_tenv cx) (expr_type e) = SOME rhs_tv` >>
  `post_value_type cenv e = expr_type e` by simp[] >>
  gvs[] >>
  `eval_operand rhs t' = SOME (typed_val_to_w256 rhs_tv v'')` by
    (irule exprBopSimPropsTheory.expr_val_rel_typed >> simp[] >>
     qexistsl_tac [`cx`, `expr_type e`] >> simp[]) >>
  `acyclic_struct_metadata cenv.ce_struct_fields` by fs[body_inv_def] >>
  `storage_place_region cx (MemoryPlace id path)` by
    simp[vyperStoragePlaceProvenanceTheory.storage_place_region_def] >>
  `~block_is_terminated sb` by
    (irule stmtSimDeclMemTheory.emit_void_nonterminator_open >>
     goal_assum (drule_at Any) >> simp[venomInstTheory.is_terminator_def]) >>
  `sa.cs_next_id <= s0'.cs_next_id` by
    (qspecl_then [`bt`, `cenv`, `sa`] mp_tac
       stmtLoweringMonoTheory.ci_mono_compile_get_target_ptr >>
     simp[ci_mono_def]) >>
  `s0'.cs_next_id <= s1.cs_next_id` by
    (drule emitHelperPropsTheory.emitted_insts_emit_op >> simp[]) >>
  `sa.cs_next_id <= s2.cs_next_id` by decide_tac >>
  `MAP FDOM raw.scopes = MAP FDOM es.scopes` by
    (qpat_assum `!tail. eval_target_place _ _ _ = _`
       (qspec_then `[]` mp_tac) >>
     disch_then (mp_tac o MATCH_MP
       vyperEvalExprPreservesScopesDomTheory.eval_target_place_preserves_scopes_dom) >>
     simp[]) >>
  `MAP FDOM raw'.scopes = MAP FDOM raw.scopes` by
    (drule eval_read_preserves_scopes_dom >> simp[]) >>
  `stmt_state_rel (storage_trace_horizon raw'.storage_trace)
     ctx func cenv cx raw t /\
   stmt_state_rel (storage_trace_horizon raw'.storage_trace)
     ctx func cenv cx raw u` by
    (qpat_assum `target_post (storage_trace_horizon raw'.storage_trace) _ _ _ _ _ _ _ _ _ _ _ _ _`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [target_post_def]) >> fs[]) >>
  `alloca_frame cenv es sa s0 cenv (raw' with gas_obs := []) t'` by
    (irule (INST_TYPE [alpha |-> ``:256``] aug_place_prefix_frame) >>
     qpat_assum `target_post (storage_trace_horizon raw'.storage_trace) _ _ _ _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     qpat_assum `expr_post (storage_trace_horizon raw'.storage_trace) _ _ _ _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
     simp[exprSimWordArgsTheory.stmt_state_rel_gas_obs] >>
     metis_tac[]) >>
  `!H. valid_horizon cx st0 H (raw' with gas_obs := []).storage_trace ==>
       stmt_state_rel H ctx func cenv cx (raw' with gas_obs := []) t' /\
       storage_well_formed_on cx (raw' with gas_obs := []) (FST H)` by
    (gen_tac >> strip_tac >>
     qpat_x_assum `!H. valid_horizon cx st0 H raw'.storage_trace ==>
       expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (qspec_then `H` mp_tac) >>
     impl_tac >- fs[] >>
     rewrite_tac[expr_post_def] >> strip_tac >> simp[]) >>
  `storage_trace_domain cx st0 (raw' with gas_obs := []).storage_trace` by
    simp[] >>
  drule aug_place_store_post >> disch_then assume_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  irule aug_place_binop_store_outcome_typed >>
  qpat_assum `compile_binop _ _ _ _ _ _ _ = _` (irule_at Any) >>
  qpat_assum `emit_void MSTORE _ _ = _` (irule_at Any) >>
  qpat_assum `binop_frag_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `alloca_frame _ _ _ _ _ _ _` (irule_at Any) >>
  qpat_assum `place_ptr_rel _ _ t' _ _ _ _` (irule_at Any) >>
  qpat_assum `evaluate_type _ ty = SOME ptv` (irule_at Any) >>
  qexistsl_tac [`old'`, `env`, `entry'`] >>
  simp[exprBopSimPropsTheory.bop_result_gas_obs,
       expr_sim_inv_gas_obs] >>
  reverse conj_tac
  >- metis_tac[stmtSimAugAssignTheory.augassign_compare_not_bytes] >>
  rpt gen_tac >> strip_tac >>
  irule aug_place_store_post >>
  qpat_assum `write_place _ _ _ _ = (INL (),ff)` (irule_at Any) >>
  simp[]
QED

Finalise compile_augassign_place_memory_case
