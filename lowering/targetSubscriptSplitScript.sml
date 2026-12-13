(*
 * The cases of target_subscript_case (targetSubscriptCase), by the
 * target's root and its indices.
 *
 * TOP-LEVEL:
 *   target_subscript_shared_case — a storage root, any indices, or a
 *                          local root whose indices pop nothing.  A storage
 *                          place stays in range and live after effectful
 *                          indices by horizon-observed provenance
 *                          (targetSubscriptStorage.eval_base_place_storage_ready),
 *                          from the finite storage horizon (valid_horizon,
 *                          storage_well_formed_on in target_post);
 *                          no slot-separation premise
 *   target_subscript_local_pop_case — a local root with an index that pops
 *)

Theory targetSubscriptSplit
Ancestors
  targetLocalLive targetPlaceLive targetSubscriptMemory targetSubscriptStorage targetSubscriptContinuation
  targetPlaceSimCasesBase exprReasonOperand exprSimPopNestedLocalHandoff
  exprSimFieldLayout exprSafeOperandBuiltins exprSafeOperand exprSimBopBytestring
  exprSimSource evalNoHalt
  targetPlaceSimDefs
  stmtSimProps gasOutcome gasStorage gasSummary gasSummaryCompose gasContext gasExemptCert
  vyperStorageFootprint vyperStorageTrace
  fragGasMode fragGasPath
  exprSimProps exprBopSimProps
  exprSimHypsDefs
  exprSimDefs
  loweringPosts
  list rich_list finite_map pair vyperMisc
  fragExec  exprSimHyps exprSimBuffer exprSimAttributeFields
  freshWrites stmtLoweringMono targetPlaceSim supportedExprTraverse
  exprLowering exprLoweringProps emitHelper emitHelperProps compileEnv loweringStateRelDefs
  valueEncoding vyperAST vyperInterpreter vyperCallOutcomeFrame vyperState vyperValue
  vyperTypeSystem vyperTypeCallGraph vyperTypeEnv vyperTypeInvariants
  vyperTypeExprSoundness vyperPlaceFrames vyperEvalMisc vyperPureExpr
  vyperScopePreservation vyperStatePreservation vyperCreateFrame
  vyperEvalExprPreservesScopesDom
  vyperPlaceResultTyping typedMemoryCopy[qualified]
  venomState venomInst
Libs
  pairLib

Theorem target_post_index_frame:
  target_post H ctx func cenv cx es sa sm s0 es1 pv vt rb t /\
  expr_post H ctx func cenv cx e es1 sm sn t es2 v ix u /\
  stmt_state_rel H ctx func cenv cx es s0 /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  place_readable cx es2 pv /\
  sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\
  sa.cs_next_id <= sm.cs_next_id /\ (!l. FST rb <> Label l) ==>
  target_post H ctx func cenv cx es sa sn s0 es2 pv vt rb u
Proof
  simp[target_post_def, expr_post_def] >> strip_tac >>
  `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
    metis_tac[not_fresh_at_mono] >>
  `!x. not_fresh_at sm x ==> not_fresh_at sn x` by
    metis_tac[not_fresh_at_mono] >>
  simp[] >> rpt conj_tac
  >- (qexists `w` >> conj_tac
      >- (irule eval_operand_frame >> simp[] >> qexistsl [`sm`, `t`] >> simp[]) >>
      irule target_place_ptr_values_frame >> qexistsl [`t`, `sm`] >> simp[])
  >- (rpt strip_tac >>
      `local_ptrs_rel func cenv es.scopes s0` by
        fs[stmt_state_rel_def, state_rel_def] >>
      `!n b sz'. local_region cenv es1.scopes t n b sz' ==>
                  off + sz <= b \/ b + sz' <= off` by
        (rpt strip_tac >>
         qpat_x_assum `!n b sz'. local_region cenv es.scopes s0 _ _ _ ==> _` irule >>
         qexists `n` >> irule local_region_frame >>
         conj_tac >- (qexists `func` >> simp[]) >>
         qexistsl [`sa`, `es1.scopes`, `t`] >> simp[]) >>
      `FLOOKUP t.vs_allocas aid = SOME (off,sz)` by metis_tac[] >>
      `aid < sm.cs_next_id` by decide_tac >> metis_tac[]) >>
  irule locals_kept_trans >> qexistsl [`es1`, `sa`, `t`] >> simp[]
QED

Theorem target_subscript_index_sim:
  target_pre cenv cx env (SubscriptTarget bt e) es /\
  eval_base_place cx bt es = (INL pv,es1) /\
  (nocalls ==> int_calls_target (SubscriptTarget bt e) = []) /\
  ((?s p s1. eval_base_place cx bt s = (INL p,s1)) ==>
    expr_sim_case nocalls ctx func cenv cx e /\
    expr_vv_case nocalls ctx func cenv cx e) ==>
  expr_sim ctx func cenv cx ty e es1 /\
  expr_vv_sim ctx func cenv cx ty e es1
Proof
  strip_tac >>
  `target_pre cenv cx env bt es` by metis_tac[target_pre_sub] >>
  `expr_sim_inv cenv cx env es1` by metis_tac[eval_base_place_sim_inv] >>
  `expr_body_pre cenv cx env e es1` by
    fs[target_pre_def, target_indices_pre_def] >>
  `expr_sim_case nocalls ctx func cenv cx e /\
   expr_vv_case nocalls ctx func cenv cx e` by metis_tac[] >>
  gvs[expr_sim_case_def, expr_vv_case_def, int_calls_expr_def] >>
  metis_tac[]
QED

Theorem target_subscript_index_frame[local]:
  storage_trace_frame (bind (eval_expr cx e) (read_result cx)) /\
  storage_trace_frame (bind (bind (eval_expr cx e) (read_result cx))
    (\key. extend_place cx pv (ValueSubscript key)))
Proof
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  simp[] >> irule storage_trace_frame_bind_all >>
  simp[storage_trace_frame_extend_place]
QED

Theorem target_subscript_index_valid_prefix[local]:
  gas_marked_exec memory (ctx,func) (bind (eval_expr cx e) (read_result cx))
    (es,s0) marks res ee r /\
  valid_horizon cx st0 H ee.storage_trace ==>
  valid_horizon cx st0 H es.storage_trace
Proof
  metis_tac[gas_marked_exec_valid_prefix, target_subscript_index_frame]
QED

Theorem target_subscript_base_valid_prefix[local]:
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) marks res mid r /\
  valid_horizon cx st0 H mid.storage_trace ==>
  valid_horizon cx st0 H es.storage_trace
Proof
  metis_tac[gas_marked_exec_valid_prefix, evaluate_storage_trace_frame]
QED

(* The counted index keeps the original source computation and error post.
   Readability is a source preservation premise, supplied separately by the
   local no-Pop or unrestricted storage readability boundary. *)
Theorem target_index_outcome_halt:
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 es1 pv vt rb t /\
     stmt_state_rel H ctx func cenv cx es s0) /\
  expr_sim ctx func cenv cx (expr_type e) e es1 /\
  lower_value compile_expr cenv (expr_type e) e sm = (ix,sn) /\
  fn_has_code sm sn func /\ fn_inst_ids_distinct func /\
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es1 /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (!gs v ee. bind (eval_expr cx e) (read_result cx)
       (es1 with gas_obs := gs) = (INL v,ee) ==> place_readable cx ee pv) /\
  sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\
  sa.cs_next_id <= sm.cs_next_id /\ (!l. FST rb <> Label l) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (es1,t)
    (\H res ee u. ?v. res = INL v /\
       target_post H ctx func cenv cx es sa sn s0 ee pv vt rb u /\
       expr_post H ctx func cenv cx e es1 sm sn t ee v ix u /\
       u.vs_current_bb = sn.cs_current_bb /\
       u.vs_inst_idx = LENGTH sn.cs_current_insts)
    (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r))
Proof
  strip_tac >>
  qpat_x_assum `expr_sim _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_def] >>
  disch_then (qspecl_then [`st0`, `sm`, `sn`, `ix`, `t`] mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _` drule >>
      simp[target_post_def]) >>
  rewrite_tac[gas_outcome_def, gas_summary_at_def] >> BETA_TAC >> strip_tac
  >- (qexists `marks` >> disj1_tac >> first_assum ACCEPT_TAC)
  >- (qexists `marks` >> disj2_tac >> disj1_tac >> gvs[] >>
      qexistsl [`res`, `es_end`, `OK t'`] >> simp[] >> disj1_tac >>
      rpt strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H es_end.storage_trace ==> _`
        (drule_then strip_assume_tac) >> gvs[] >>
      `valid_horizon cx st0 H es1.storage_trace` by
        metis_tac[target_subscript_index_valid_prefix] >>
      qpat_x_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
        (drule_then strip_assume_tac) >>
      `place_readable cx (es_end with gas_obs := []) pv` by
        (qpat_x_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
         simp[gas_marked_exec_def] >> strip_tac >>
         first_x_assum (qspec_then `[]` mp_tac) >>
         metis_tac[]) >>
      drule_all target_post_index_frame >> simp[])
  >- (qexists `marks` >> disj2_tac >> disj1_tac >>
      qexistsl [`res`, `es_end`, `r`] >> simp[] >> disj2_tac >>
      rpt strip_tac >>
      qpat_x_assum `!H. _ ==> expr_exit _ _ /\ _` (qspec_then `H` mp_tac) >>
      simp[halt_exit_def, halt_rel_def, accounts_rel_def]) >>
  qexists `marks` >> disj2_tac >> disj2_tac >> metis_tac[]
QED

Theorem target_index_outcome:
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 es1 pv vt rb t /\
     stmt_state_rel H ctx func cenv cx es s0) /\
  expr_sim ctx func cenv cx (expr_type e) e es1 /\
  lower_value compile_expr cenv (expr_type e) e sm = (ix,sn) /\
  fn_has_code sm sn func /\ fn_inst_ids_distinct func /\
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es1 /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (!gs v ee. bind (eval_expr cx e) (read_result cx)
       (es1 with gas_obs := gs) = (INL v,ee) ==> place_readable cx ee pv) /\
  sa.cs_next_var <= sm.cs_next_var /\ sm.cs_next_var <= sn.cs_next_var /\
  sa.cs_next_id <= sm.cs_next_id /\ (!l. FST rb <> Label l) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (es1,t)
    (\H res ee u. ?v. res = INL v /\
       target_post H ctx func cenv cx es sa sn s0 ee pv vt rb u /\
       expr_post H ctx func cenv cx e es1 sm sn t ee v ix u /\
       u.vs_current_bb = sn.cs_current_bb /\
       u.vs_inst_idx = LENGTH sn.cs_current_insts)
    (\H res ee r. expr_exit res r)
Proof
  ACCEPT_TAC (Q.INST [`keep_halt` |-> `F`] target_index_outcome_halt |> SRULE [])
QED

Theorem target_subscript_base_exempt_cert:
  gas_exempt_cert memory tops (ctx, func)
    (ignore_bind (eval_base_place cx bt) (return ()))
    (es, s0) marks (err, ee) (leaf, sf) ==>
  gas_exempt_cert memory tops (ctx, func)
    (ignore_bind (eval_base_place cx (SubscriptTarget bt e)) (return ()))
    (es, s0) marks (err, ee) (leaf, sf)
Proof
  strip_tac >> once_rewrite_tac[Once eval_base_place_eqs, evaluate_def] >>
  rewrite_tac[ignore_bind_def, bind_assoc] >>
  irule gas_exempt_cert_error_result >> simp[ignore_bind_def]
QED

Theorem target_subscript_index_exempt_cert:
  gas_marked_exec memory (ctx, func) (eval_base_place cx bt)
    (es, s0) left (INL pv) mid (OK t) /\
  gas_exempt_cert memory tops (ctx, func)
    (ignore_bind (bind (eval_expr cx e) (read_result cx)) (return ()))
    (mid with gas_obs := [], t) right (err, ee) (leaf, sf) ==>
  gas_exempt_cert memory tops (ctx, func)
    (ignore_bind (eval_base_place cx (SubscriptTarget bt e)) (return ()))
    (es, s0) (left ++ right) (err, ee) (leaf, sf)
Proof
  strip_tac >> once_rewrite_tac[cj 4 eval_base_place_eqs] >>
  rewrite_tac[ignore_bind_def, bind_assoc] >>
  irule gas_exempt_cert_bind_result >>
  goal_assum (drule_at Any) >> simp[] >>
  once_rewrite_tac[GSYM bind_assoc] >>
  pure_once_rewrite_tac[bind_assoc] >>
  irule gas_exempt_cert_error_value >> simp[ignore_bind_def, bind_assoc]
QED

(* Full-target admissibility projects to the base: every base exception
   propagates unchanged, and every base success is in target_res_ok. *)
Theorem target_subscript_base_admissible:
  gas_admissible (eval_base_place cx (SubscriptTarget bt e))
    target_res_ok es ==>
  gas_admissible (eval_base_place cx bt) target_res_ok es
Proof
  simp[gas_admissible_def] >> rpt strip_tac >>
  Cases_on `res` >- simp[target_res_ok_def] >>
  first_x_assum (qspec_then `gs` mp_tac) >>
  once_rewrite_tac[Once eval_base_place_eqs, evaluate_def] >> simp[bind_def] >>
  disch_then (qspecl_then [`INR y`, `ee`] mp_tac) >> simp[]
QED

Theorem target_subscript_index_admissible:
  gas_admissible (eval_base_place cx (SubscriptTarget bt e))
    target_res_ok es /\
  gas_marked_exec memory (ctx, func) (eval_base_place cx bt)
    (es, s0) marks (INL pv) mid (OK t) ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx))
    expr_res_ok (mid with gas_obs := [])
Proof
  simp[gas_admissible_def, gas_marked_exec_def] >> rpt strip_tac >>
  Cases_on `res` >- simp[expr_res_ok_def] >>
  qpat_x_assum `!gs res ee. _ ==> _`
    (qspec_then `gas_explicit marks s0.vs_gas_readings ++ gs` mp_tac) >>
  once_rewrite_tac[cj 4 eval_base_place_eqs] >>
  rewrite_tac[GSYM bind_assoc] >> simp[] >>
  disch_then (qspecl_then [`INR y`, `ee`] mp_tac) >>
  gvs[bind_def, target_res_ok_def, expr_res_ok_def]
QED

val trace_scopes_tac =
  rpt (qpat_x_assum `_ = _ with storage_trace := _`
    (fn th => assume_tac (SIMP_RULE (srw_ss()) []
      (AP_TERM ``\s:evaluation_state. s.scopes`` th)))) >> gvs[];

Theorem target_subscript_nopop_scopes_mutual:
  (!cx:evaluation_context. !s:stmt. T) /\
  (!cx:evaluation_context. !ss:stmt list. T) /\
  (!cx:evaluation_context. !it:iterator. T) /\
  (!cx:evaluation_context. !tv:type_value. !id:string. !body:stmt list.
    !cur:(eval_result # num) option. !vs:eval_result list. T) /\
  (!cx e st res st'.
    ~supported_expr_exists (\x. ?ty t. x = Pop ty t) e /\
    eval_expr cx e st = (res,st') ==> st'.scopes = st.scopes) /\
  (!cx es st res st'.
    ~supported_exprs_exists (\x. ?ty t. x = Pop ty t) es /\
    eval_exprs cx es st = (res,st') ==> st'.scopes = st.scopes) /\
  (!cx bt st res st'.
    ~supported_target_exists (\x. ?ty t. x = Pop ty t) bt /\
    eval_base_place cx bt st = (res,st') ==> st'.scopes = st.scopes) /\
  (!cx bt st res st'.
    ~supported_target_exists (\x. ?ty t. x = Pop ty t) bt /\
    eval_target_place cx bt st = (res,st') ==> st'.scopes = st.scopes) /\
  (!cx:evaluation_context. !g:assignment_target. !v:value. T) /\
  (!cx:evaluation_context. !gs:assignment_target list. !vs:value list. T)
Proof
  ho_match_mp_tac evaluate_ind >> rpt conj_tac >>
  simp[supported_expr_exists_def]
  >- (rpt strip_tac >>
      gvs[Once evaluate_def, bind_def, ignore_bind_def, get_scopes_def,
          type_check_def, assert_def, lift_option_type_def,
          return_def, raise_def, AllCaseEqs()])
  >- (rpt strip_tac >> gvs[Once evaluate_def] >>
      imp_res_tac lookup_global_scopes >> gvs[])
  >- (rpt strip_tac >> gvs[Once evaluate_def] >>
      imp_res_tac lookup_flag_mem_scopes >> gvs[])
  >- (rpt strip_tac >>
      gvs[Once evaluate_def, bind_def, ignore_bind_def,
          switch_BoolV_def, AllCaseEqs(), return_def, raise_def] >>
      gvs[COND_RATOR, AllCaseEqs(), bind_def, return_def, raise_def] >>
      imp_res_tac read_result_state >>
      imp_res_tac conditional_result_state >> gvs[] >> metis_tac[])
  >- (rpt strip_tac >> gvs[Once evaluate_def, return_def])
  >- (rpt strip_tac >>
      gvs[Once evaluate_def, bind_def, AllCaseEqs(), return_def] >>
      fs[supported_exprs_exists_every, supported_fields_exists_every, EXISTS_MAP] >>
      metis_tac[])
  >- (rpt strip_tac >>
      gvs[Once evaluate_def, bind_def, AllCaseEqs(), return_def, raise_def] >>
      gvs[COND_RATOR, AllCaseEqs(), bind_def, return_def] >>
      imp_res_tac read_result_state >> imp_res_tac select_result_state >>
      trace_scopes_tac >> metis_tac[])
  >- (rpt strip_tac >>
      gvs[Once evaluate_def, bind_def, AllCaseEqs(), return_def, raise_def] >>
      imp_res_tac select_result_state >> trace_scopes_tac >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `builtin_args_length_ok bt (LENGTH es)`
      >- (Cases_on `bt = Len` >> rpt gen_tac >> strip_tac >>
          Cases_on `bt = Env MsgGas` >>
          Cases_on `code_slice_source bt es`
          >>~- ([`code_slice_source bt es = SOME _`],
                rename1 `code_slice_source bt es = SOME p` >> PairCases_on `p` >>
                gvs[vyperInterpreterTheory.code_slice_source_SOME, type_check_def,
                    assert_def, return_def, raise_def] >>
                qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
                simp[Once evaluate_def, bind_def, ignore_bind_def,
                     type_check_def, assert_def, return_def, raise_def,
                     AllCaseEqs()] >>
                strip_tac >> gvs[] >>
                imp_res_tac precompile_call_success_state >>
                imp_res_tac lift_sum_state >> imp_res_tac get_accounts_state >>
                gvs[supported_expr_exists_def] >> res_tac >> res_tac >>
                rpt (qpat_x_assum `!x. _` kall_tac) >> metis_tac[]) >>
          (* the code-slice IHs are vacuous from here on *)
          rpt (qpat_x_assum `!s'' x t v. _` kall_tac) >>
          gvs[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
              assert_def, return_def, raise_def, AllCaseEqs()] >>
          imp_res_tac lift_option_type_state >>
          imp_res_tac result_array_length_state >>
          imp_res_tac next_gas_reading_state >>
          imp_res_tac precompile_call_success_state >>
          imp_res_tac lift_option_type_state >>
          imp_res_tac lift_sum_state >> imp_res_tac get_accounts_state >> gvs[] >>
          Cases_on `es` >>
          TRY (Cases_on `bt`) >> TRY (Cases_on `a`) >>
          TRY (Cases_on `is_self_addr h`) >>
          gvs[vyperContextTheory.builtin_args_length_ok_def,
              supported_expr_exists_def, vyperContextTheory.is_self_codesize_def,
              vyperContextTheory.evaluate_self_codesize_def] >>
          imp_res_tac lift_sum_state >> gvs[] >> metis_tac[])
      >> simp[Once evaluate_def, type_check_def, assert_def, bind_def,
              ignore_bind_def, raise_def])
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `type_builtin_args_length_ok tb (LENGTH es)` >>
      rpt gen_tac >> strip_tac >>
      gvs[Once evaluate_def, type_check_def, assert_def, bind_def,
          ignore_bind_def, return_def, raise_def, AllCaseEqs()] >>
      imp_res_tac lift_sum_state >> gvs[] >>
      first_x_assum drule >> simp[type_check_def, assert_def, return_def] >>
      metis_tac[])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >>
      Cases_on `LENGTH es = if has_gas then 3 else 2` >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
           assert_def, return_def, raise_def] >>
      first_x_assum (qspecl_then [`st`, `st`] mp_tac) >>
      simp[type_check_def, assert_def, return_def] >> strip_tac >>
      rpt CASE_TAC >> rpt strip_tac >> gvs[] >>
      first_x_assum drule >> strip_tac >> gvs[] >>
      drule eval_send_preserves_non_accounts >> strip_tac >> gvs[] >>
      metis_tac[])
  >- (rpt strip_tac >>
      fs[supported_exprs_exists_every, GSYM EVERY_NOT_EXISTS] >>
      `EVERY (\e. ~supported_expr_exists (\x. ?ty t. x = Pop ty t) e)
         (TAKE 1 es)` by metis_tac[EVERY_TAKE] >>
      `EVERY (\e. ~supported_expr_exists (\x. ?ty t. x = Pop ty t) e)
         (TAKE (LENGTH (FST (SND sig))) (DROP 1 es))` by
        metis_tac[EVERY_TAKE, EVERY_DROP] >>
      `EVERY (\e. ~supported_expr_exists (\x. ?ty t. x = Pop ty t) e)
         (DROP (LENGTH (FST (SND sig)) + 1) es)` by metis_tac[EVERY_DROP] >>
      qpat_x_assum `eval_expr cx (Call _ (ExtCall _ _ _ _) _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, AllCaseEqs(), return_def] >>
      strip_tac >> imp_res_tac eval_ext_call_preserves_non_accounts >>
      imp_res_tac read_results_state >> gvs[] >>
      rpt (qpat_x_assum `!a b c d e f. _` drule_all >> strip_tac) >>
      rpt (qpat_x_assum `!a b c. _` drule_all >> strip_tac) >>
      metis_tac[])
  >- suspend "IntCall"
  >- (rpt strip_tac >> qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, AllCaseEqs(), return_def,
           raise_def, type_check_def, assert_def, lift_option_type_def,
           option_CASE_rator] >>
      rpt strip_tac >> gvs[] >>
      imp_res_tac eval_raw_call_preserves_non_accounts >> gvs[] >> metis_tac[])
  >- (rpt strip_tac >> qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, AllCaseEqs(), return_def,
           raise_def, type_check_def, assert_def, lift_option_type_def,
           option_CASE_rator] >>
      rpt strip_tac >> gvs[] >>
      imp_res_tac eval_raw_call_preserves_non_accounts >> gvs[] >> metis_tac[])
  >- (rpt strip_tac >> qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, AllCaseEqs(), return_def,
           raise_def, check_def, type_check_def, assert_def, lift_option_def,
           lift_option_type_def, push_log_def, option_CASE_rator] >>
      strip_tac >> gvs[AllCaseEqs(), return_def, raise_def] >> metis_tac[])
  >- (rpt strip_tac >>
      gvs[Once evaluate_def, bind_def, ignore_bind_def, AllCaseEqs(), return_def,
          raise_def, check_def, type_check_def, assert_def,
          lift_option_type_def, option_CASE_rator] >> metis_tac[])
  >- (rpt strip_tac >> qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, AllCaseEqs(), return_def,
           raise_def, check_def, type_check_def, assert_def, lift_option_def,
           lift_option_type_def, get_accounts_def, option_CASE_rator] >>
      strip_tac >> gvs[AllCaseEqs(), return_def, raise_def] >>
      imp_res_tac transfer_value_scopes >> gvs[] >>
      Cases_on `cx.txn.created_in_tx` >>
      gvs[bind_def, ignore_bind_def, return_def, update_accounts_def,
          update_pending_deletions_def] >> metis_tac[])
  >- suspend "CreateTarget"
  >- simp[Once evaluate_def, return_def]
  >- (rpt strip_tac >>
      qpat_x_assum `eval_exprs cx (_::_) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, AllCaseEqs(), return_def] >>
      strip_tac >> imp_res_tac read_result_state >> gvs[] >> metis_tac[])
  >- (rpt strip_tac >>
      gvs[eval_base_place_eqs, bind_def, ignore_bind_def, get_scopes_def,
          type_check_def, assert_def, return_def, raise_def, AllCaseEqs()])
  >- (rpt strip_tac >> gvs[eval_base_place_eqs] >>
      imp_res_tac lookup_global_scopes >> gvs[])
  >- (rpt strip_tac >>
      qpat_x_assum `eval_base_place cx (AttributeTarget _ _) _ = _` mp_tac >>
      simp[eval_base_place_eqs, bind_def, AllCaseEqs()] >> strip_tac >>
      imp_res_tac extend_place_state >> trace_scopes_tac >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `eval_base_place cx (SubscriptTarget _ _) _ = _` mp_tac >>
      simp[eval_base_place_eqs, bind_def, AllCaseEqs()] >> strip_tac >>
      imp_res_tac read_result_state >> imp_res_tac extend_place_state >>
      trace_scopes_tac >> metis_tac[eval_base_place_success_ref])
  >- (rpt strip_tac >>
      qpat_x_assum `eval_target_place cx _ _ = _` mp_tac >>
      simp[eval_target_place_eq, bind_def, AllCaseEqs()] >> strip_tac >>
      imp_res_tac get_place_state >> gvs[] >> metis_tac[])
QED

Resume target_subscript_nopop_scopes_mutual[CreateTarget]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `~supported_exprs_exists (\x. ?ty t. x = Pop ty t)
      (create_operand_order kind has_salt es)` by
    (fs[supported_exprs_exists_every, GSYM EVERY_NOT_EXISTS] >>
     Cases_on `kind` >> Cases_on `es` >>
     gvs[vyperCreateTheory.create_operand_order_def, EVERY_TAKE, EVERY_DROP] >>
     rename1 `create_operand_order RawCreate _ (operand :: rest)` >>
     Cases_on `rest` >>
     gvs[vyperCreateTheory.create_operand_order_def, EVERY_TAKE, EVERY_DROP]) >>
  gvs[Once evaluate_def, bind_def, AllCaseEqs()] >>
  Cases_on `kind` >>
  gvs[vyperCreateTheory.eval_create_operands_def, bind_def, AllCaseEqs()] >>
  imp_res_tac check_create_blueprint_result_state >> gvs[] >>
  imp_res_tac eval_create_preserves_scopes_immutables >> gvs[]
  >> rpt (qpat_x_assum `!a b c d e f. _` drule_all >> strip_tac)
  >> rpt (qpat_x_assum `!a b c d e f g h i j. _` drule_all >> strip_tac)
  >> rpt (qpat_x_assum `!a b c. _` drule_all >> strip_tac)
  >> gvs[]
QED

Resume target_subscript_nopop_scopes_mutual[IntCall]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!s t s1 ts t1 s2 tup t2 s3 t3 s4 vs t4 s5 prev t5 s6 t6. _` kall_tac >>
  rule_assum_tac (SRULE [type_check_def, assert_def, lift_option_type_def,
                        option_CASE_rator, return_def, raise_def, AllCaseEqs()]) >>
  rpt strip_tac >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  (* the case split on the one hypothesis, not gvs over every assumption
     with AllCaseEqs(), which runs over the step budget *)
  simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, lift_option_type_def, option_CASE_rator,
       return_def, raise_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  imp_res_tac finally_set_scopes >>
  imp_res_tac (vyperLocalAccessFrameTheory.call_cleanup_scopes |>
    Q.INST [`is_view` |-> `mut = View \/ mut = Pure`] |>
    SRULE [unlock_if_nr_def]) >>
  imp_res_tac read_results_state >>
  gvs[get_scopes_def] >>
  rpt (qpat_x_assum `!a b c. _` drule_all >> strip_tac) >>
  gvs[return_def, push_function_def] >>
  qpat_x_assum `(if _ then _ else _) _ = _` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  rpt IF_CASES_TAC >>
  simp[bind_def, return_def, raise_def, AllCaseEqs()] >>
  rpt strip_tac >> Cases_on `cx.nonreentrant_slot` >>
  gvs[bind_def, return_def, raise_def, AllCaseEqs()] >>
  imp_res_tac acquire_nonreentrant_lock_scopes >>
  gvs[]
QED

Finalise target_subscript_nopop_scopes_mutual

Theorem target_subscript_nopop_expr_scopes:
  ~supported_expr_exists (\x. ?ty t. x = Pop ty t) e /\
  eval_expr cx e es = (res, ee) ==> ee.scopes = es.scopes
Proof
  metis_tac[cj 5 target_subscript_nopop_scopes_mutual]
QED

Theorem target_subscript_nopop_exprs_scopes:
  ~supported_exprs_exists (\x. ?ty t. x = Pop ty t) xs /\
  eval_exprs cx xs es = (res, ee) ==> ee.scopes = es.scopes
Proof
  metis_tac[cj 6 target_subscript_nopop_scopes_mutual]
QED

Theorem target_subscript_nopop_base_scopes:
  ~supported_target_exists (\x. ?ty t. x = Pop ty t) bt /\
  eval_base_place cx bt es = (res, ee) ==> ee.scopes = es.scopes
Proof
  metis_tac[cj 7 target_subscript_nopop_scopes_mutual]
QED

Theorem target_subscript_nopop_target_scopes:
  ~supported_target_exists (\x. ?ty t. x = Pop ty t) bt /\
  eval_target_place cx bt es = (res, ee) ==> ee.scopes = es.scopes
Proof
  metis_tac[cj 8 target_subscript_nopop_scopes_mutual]
QED

Theorem target_subscript_local_base_live:
  !bt cx es pv ee id.
    target_root bt = NameTarget id /\
    ~supported_target_exists (\x. ?ty t. x = Pop ty t) bt /\
    eval_base_place cx bt es = (INL pv,ee) ==>
    ?path entry v. pv = PlaceR (MemoryPlace id path) /\
      lookup_scopes id ee.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL v
Proof
  recInduct base_assignment_target_induct >> rpt conj_tac
  >- (rpt strip_tac >>
      gvs[target_root_def, Once eval_base_place_eqs, Once evaluate_def, bind_def, ignore_bind_def,
          get_scopes_def, type_check_def, assert_def, return_def,
          raise_def, AllCaseEqs(), optionTheory.IS_SOME_EXISTS] >>
      simp[evaluate_subscripts_def])
  >- simp[target_root_def]
  >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp[target_root_def, supported_expr_exists_def, Once eval_base_place_eqs, Once evaluate_def,
       bind_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  first_x_assum drule_all >> strip_tac >> gvs[]
  >- (drule_all target_subscript_nopop_expr_scopes >> strip_tac >>
      drule read_result_state >> strip_tac >> gvs[] >>
      drule_at (Pat `extend_place _ _ _ _ = _`)
        extend_place_memory_live >>
      simp[] >> strip_tac >> gvs[] >> metis_tac[])
  >> drule_all extend_place_memory_live >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem target_subscript_local_index_live:
  target_root bt = NameTarget id /\
  ~supported_target_exists (\x. ?ty t. x = Pop ty t) (SubscriptTarget bt e) /\
  eval_base_place cx bt es = (INL pv,mid) /\
  bind (eval_expr cx e) (read_result cx) mid = (res,ee) ==>
  ?path entry v. pv = PlaceR (MemoryPlace id path) /\
    lookup_scopes id ee.scopes = SOME entry /\
    evaluate_subscripts entry.type entry.value path = INL v
Proof
  simp[supported_expr_exists_def, bind_def, AllCaseEqs()] >>
  rpt strip_tac >>
  drule_all target_subscript_local_base_live >> strip_tac >>
  drule_all target_subscript_nopop_expr_scopes >> strip_tac >>
  imp_res_tac read_result_state >> gvs[] >> metis_tac[]
QED

Theorem target_subscript_pure_index_live:
  EVERY pure_expr (target_indices (SubscriptTarget bt e)) /\
  eval_base_place cx bt es = (INL pv,mid) /\
  bind (eval_expr cx e) (read_result cx) mid = (res,ee) ==>
  mid = es with storage_trace := mid.storage_trace /\
  ee = es with storage_trace := ee.storage_trace /\
  !st0 H. valid_horizon cx st0 H mid.storage_trace ==>
    nested_pop_result_live H cx ee pv
Proof
  simp[supportedExprsTheory.target_indices_def, EVERY_APPEND] >> strip_tac >>
  drule_all nested_pop_eval_base_pure_state >> strip_tac >>
  `ee = mid with storage_trace := ee.storage_trace` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[bind_def, AllCaseEqs()] >> rpt strip_tac >>
     imp_res_tac eval_expr_preserves_state >> imp_res_tac read_result_state >>
     fs[evaluation_state_component_equality]) >>
  `ee = es with storage_trace := ee.storage_trace` by
    fs[evaluation_state_component_equality] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  drule_all nested_pop_eval_base_live >>
  qpat_x_assum `ee = es with storage_trace := _`
    (fn th => once_rewrite_tac[th]) >>
  simp[]
QED

Theorem target_subscript_readable_trace[local,simp]:
  place_readable cx (es with storage_trace := tr) pv <=> place_readable cx es pv
Proof
  Cases_on `pv` >> simp[place_readable_def] >>
  Cases_on `p` >> simp[place_readable_def] >>
  simp[read_place_def, get_scopes_def, bind_def, lift_option_type_def,
       lift_sum_def, return_def, raise_def, AllCaseEqs()] >>
  Cases_on `lookup_scopes s es.scopes` >> simp[return_def, raise_def] >>
  Cases_on `read_memory_path x l` >> simp[return_def, raise_def]
QED

Theorem target_subscript_base_exception:
  gas_marked_exec memory (ctx, func) (eval_base_place cx bt)
    (es, s0) marks (INR exc) fin r ==>
  gas_marked_exec memory (ctx, func)
    (eval_base_place cx (SubscriptTarget bt e))
    (es, s0) marks (INR exc) fin r
Proof
  strip_tac >> once_rewrite_tac[Once eval_base_place_eqs, evaluate_def] >>
  irule gas_marked_exec_bind_exception >> simp[]
QED

Theorem target_subscript_extend_gas_obs:
  !cx pv key es gs.
    extend_place cx pv (ValueSubscript key) (es with gas_obs := gs) =
      (FST (extend_place cx pv (ValueSubscript key) es),
       SND (extend_place cx pv (ValueSubscript key) es) with gas_obs := gs)
Proof
  rpt gen_tac >> Cases_on `pv`
  >~ [`PlaceR p`]
  >- (Cases_on `p`
      >~ [`StoragePlace tr slot tv`]
      >- (Cases_on `tv` >> Cases_on `key` >>
          simp[extend_place_def, extend_storage_place_def, bind_def,
               ignore_bind_def, return_def, raise_def, check_def,
               lift_option_type_def, assert_def, resolve_array_element_def,
               get_storage_backend_def, get_accounts_def,
               get_transient_storage_def]
          >~ [`oEL (Num i) tvs`]
          >- (Cases_on `0 <= i /\ Num i < LENGTH tvs` >>
              Cases_on `oEL (Num i) tvs` >> simp[return_def, raise_def]) >>
          Cases_on `b` >> Cases_on `tr` >>
          simp[get_storage_backend_def, get_accounts_def,
               get_transient_storage_def, bind_def, return_def, assert_def,
               resolve_array_element_def] >>
          rpt IF_CASES_TAC >> simp[return_def, raise_def] >>
          Cases_on `t` >> simp[resolve_array_element_def, return_def]) >>
      simp[extend_place_def, place_type_value_def, read_place_def,
           get_scopes_def, get_immutables_def, get_address_immutables_def,
           bind_def, ignore_bind_def, return_def, raise_def,
           lift_option_type_def, lift_sum_def]
      >~ [`lookup_scopes _ es.scopes`]
      >- (rename1 `lookup_scopes id es.scopes` >>
          Cases_on `lookup_scopes id es.scopes` >>
          simp[return_def, raise_def] >>
          rename1 `subscripts_type entry.type path` >>
          Cases_on `subscripts_type entry.type path` >>
          simp[return_def, raise_def] >>
          Cases_on `read_memory_path entry path` >>
          simp[return_def, raise_def] >>
          rename1 `evaluate_subscripts tv v [ValueSubscript key]` >>
          Cases_on `evaluate_subscripts tv v [ValueSubscript key]` >>
          simp[return_def, raise_def]) >>
      rename1 `ALOOKUP es.immutables cx.txn.target` >>
      Cases_on `ALOOKUP es.immutables cx.txn.target` >>
      simp[return_def, raise_def] >>
      rename1 `FLOOKUP (get_source_immutables src imms) id` >>
      Cases_on `FLOOKUP (get_source_immutables src imms) id` >>
      simp[return_def, raise_def] >>
      rename1 `subscripts_type (FST tva) path` >>
      Cases_on `subscripts_type (FST tva) path` >>
      simp[return_def, raise_def] >>
      Cases_on `evaluate_subscripts (FST tva) (SND tva) path` >>
      simp[return_def, raise_def] >>
      rename1 `evaluate_subscripts tv v [ValueSubscript key]` >>
      Cases_on `evaluate_subscripts tv v [ValueSubscript key]` >>
      simp[return_def, raise_def]) >>
  simp[extend_place_def, raise_def, bind_def, return_def,
       lift_option_type_def] >>
  Cases_on `v` >> simp[bind_def, return_def] >>
  rename1 `evaluate_type (get_tenv cx) ty` >>
  Cases_on `evaluate_type (get_tenv cx) ty` >>
  simp[return_def, raise_def, ignore_bind_def, bind_def,
       record_storage_event_def]
QED

Theorem target_subscript_extend_summary_normal:
  extend_place cx pv (ValueSubscript key) es = (INL pv',es') /\
  gas_marked_path memory ctx func s 0 (OK u) /\
  Q (INL pv') (es' with gas_obs := []) u ==>
  gas_summary_at memory (ctx,func) [] (extend_place cx pv (ValueSubscript key))
    (es,s) Q (\res ee r. expr_exit res r)
Proof
  strip_tac >> simp[gas_summary_at_def] >>
  qexistsl [`INL pv'`, `es'`, `OK u`] >>
  simp[gas_marked_exec_def, target_subscript_extend_gas_obs]
QED

Theorem target_subscript_extend_summary_error:
  extend_place cx pv (ValueSubscript key) es = (INR err,es') /\
  gas_marked_path memory ctx func s 0 r /\
  exit_result r /\ expr_exit (INR err) r ==>
  gas_summary_at memory (ctx,func) [] (extend_place cx pv (ValueSubscript key))
    (es,s) Q (\res ee r. expr_exit res r)
Proof
  strip_tac >> simp[gas_summary_at_def] >>
  qexistsl [`INR err`, `es'`, `r`] >>
  simp[gas_marked_exec_def, target_subscript_extend_gas_obs] >>
  disj2_tac >> gvs[oneline expr_exit_def, AllCaseEqs()]
QED

(* A successful index is followed by a no-observation place extension.
   The continuation summary retains the exact source extension computation. *)
Theorem target_subscript_index_bind_outcome_halt:
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (mid,t)
    (\H res ee u. ?key. res = INL key /\ P H key ee u)
    (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r)) /\
  (!right key ee u.
    gas_marked_exec memory (ctx,func) (bind (eval_expr cx e) (read_result cx))
      (mid,t) right (INL key) ee (OK u) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       P H key (ee with gas_obs := []) u) ==>
    gas_outcome memory (cx_tops cx) (ctx,func) cx st0
      (extend_place cx pv (ValueSubscript key))
      (ee with gas_obs := [],u) Q (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r))) ==>
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid,t) Q (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r))
Proof
  strip_tac >>
  qpat_x_assum `gas_outcome _ _ _ _ _ (bind _ _) _ _ _`
    (mp_tac o BETA_RULE o REWRITE_RULE [gas_outcome_def]) >>
  disch_then (qx_choose_then `right` (DISJ_CASES_THEN mp_tac))
  >- (strip_tac >> rewrite_tac[gas_outcome_def] >>
      qexists `right` >> disj1_tac >>
      irule gas_bad_storage_at_bind_left >>
      simp[storage_trace_frame_extend_place]) >>
  disch_then (DISJ_CASES_THEN mp_tac)
  >- (rewrite_tac[gas_summary_at_def] >> BETA_TAC >>
      disch_then (qx_choosel_then [`res`, `fin`, `r`]
        (CONJUNCTS_THEN2 assume_tac mp_tac)) >>
      reverse (Cases_on `storage_trace_domain cx st0 fin.storage_trace`)
      >- (disch_then kall_tac >> rewrite_tac[gas_outcome_def] >>
          qexists `right` >> disj1_tac >>
          irule gas_bad_storage_at_bind_left >>
          simp[storage_trace_frame_extend_place] >>
          irule gas_bad_storage_at_counted_prefix >> metis_tac[]) >>
      `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace)
         fin.storage_trace` by fs[storage_trace_domain_def] >>
      strip_tac
      >- (`?key. res = INL key` by
            (qpat_x_assum `!H. valid_horizon _ _ H _ ==> ?key. _`
               (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
             simp[] >> metis_tac[]) >>
          gvs[] >>
          qpat_x_assum `!right key ee u. _` drule >>
          impl_tac >- simp[] >>
          rewrite_tac[gas_outcome_def] >>
          disch_then (qx_choose_then `right2` (DISJ_CASES_THEN mp_tac))
          >- (strip_tac >> qexists `right ++ right2` >> disj1_tac >>
              irule gas_bad_storage_at_bind_right >> simp[] >> metis_tac[]) >>
          disch_then (DISJ_CASES_THEN mp_tac)
          >- (rewrite_tac[gas_summary_at_def] >>
              disch_then (qx_choosel_then [`res2`, `fin2`, `r2`]
                (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
              qexists `right ++ right2` >> disj2_tac >> disj1_tac >>
              rewrite_tac[gas_summary_at_def] >>
              qexistsl [`res2`, `fin2`, `r2`] >>
              conj_tac
              >- (irule gas_marked_exec_bind_normal >>
                  goal_assum drule >> simp[]) >>
              first_assum ACCEPT_TAC) >>
          strip_tac >> qexists `right ++ right2` >> disj2_tac >> disj2_tac >>
          qexistsl [`err`, `ee`, `leaf`, `finish'`] >>
          rewrite_tac[ignore_bind_def] >> pure_once_rewrite_tac[bind_assoc] >>
          irule gas_exempt_cert_bind_value >>
          simp[GSYM ignore_bind_def] >> metis_tac[]) >>
      `?exc. res = INR exc` by
        (Cases_on `res` >> simp[] >>
         qpat_x_assum `!H. valid_horizon _ _ H _ ==> expr_exit _ _ /\ _`
           (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
         simp[expr_exit_def]) >>
      rewrite_tac[gas_outcome_def] >>
      qexists `right` >> disj2_tac >> disj1_tac >>
      rewrite_tac[gas_summary_at_def] >>
      gvs[] >> qexistsl [`INR exc`, `fin`, `r`] >> conj_tac
      >- (irule gas_marked_exec_bind_exception >> simp[]) >>
      disj2_tac >> simp[] >> rpt strip_tac >>
      qpat_x_assum `!H. _ ==> expr_exit _ _ /\ _` (qspec_then `H` mp_tac) >>
      simp[oneline expr_exit_def, halt_exit_def]) >>
  strip_tac >> rewrite_tac[gas_outcome_def] >>
  qexists `right` >> disj2_tac >> disj2_tac >>
  qexistsl [`err`, `ee`, `leaf`, `finish'`] >>
  rewrite_tac[ignore_bind_def] >> pure_once_rewrite_tac[bind_assoc] >>
  irule gas_exempt_cert_error_value >>
  simp[GSYM ignore_bind_def]
QED

Theorem target_subscript_index_bind_outcome:
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (mid,t)
    (\H res ee u. ?key. res = INL key /\ P H key ee u)
    (\H res ee r. expr_exit res r) /\
  (!right key ee u.
    gas_marked_exec memory (ctx,func) (bind (eval_expr cx e) (read_result cx))
      (mid,t) right (INL key) ee (OK u) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       P H key (ee with gas_obs := []) u) ==>
    gas_outcome memory (cx_tops cx) (ctx,func) cx st0
      (extend_place cx pv (ValueSubscript key))
      (ee with gas_obs := [],u) Q (\H res ee r. expr_exit res r)) ==>
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid,t) Q (\H res ee r. expr_exit res r)
Proof
  ACCEPT_TAC (Q.INST [`keep_halt` |-> `F`] target_subscript_index_bind_outcome_halt |> SRULE [])
QED

Theorem target_subscript_eval_split[local]:
  eval_base_place cx (SubscriptTarget bt e) =
  bind (eval_base_place cx bt)
    (\pv. bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
Proof
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [cj 4 eval_base_place_eqs])) >>
  rewrite_tac[GSYM bind_assoc]
QED

Theorem target_subscript_bind_outcome_halt:
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0 (eval_base_place cx bt) (es,s0)
    (\H res ee t. ?pv. res = INL pv /\ P H pv ee t)
    (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r)) /\
  (!left pv mid t.
    gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
      (es,s0) left (INL pv) mid (OK t) /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
       P H pv (mid with gas_obs := []) t) ==>
    gas_outcome memory (cx_tops cx) (ctx,func) cx st0
      (bind (bind (eval_expr cx e) (read_result cx))
        (\key. extend_place cx pv (ValueSubscript key)))
      (mid with gas_obs := [],t)
      Q
      (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r))) ==>
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0
    (eval_base_place cx (SubscriptTarget bt e)) (es,s0)
    Q
    (\H res ee r. expr_exit res r /\ (keep_halt ==> halt_exit H cx ee res r))
Proof
  strip_tac >> rewrite_tac[target_subscript_eval_split] >>
  qpat_x_assum `gas_outcome _ _ _ _ _ (eval_base_place _ _) _ _ _`
    (mp_tac o BETA_RULE o REWRITE_RULE [gas_outcome_def]) >>
  disch_then (qx_choose_then `left` (DISJ_CASES_THEN mp_tac))
  >- (strip_tac >> rewrite_tac[gas_outcome_def] >>
      qexists `left` >> disj1_tac >>
      irule gas_bad_storage_at_bind_left >>
      simp[target_subscript_index_frame]) >>
  disch_then (DISJ_CASES_THEN mp_tac)
  >- (rewrite_tac[gas_summary_at_def] >> BETA_TAC >>
      disch_then (qx_choosel_then [`res`, `fin`, `r`]
        (CONJUNCTS_THEN2 assume_tac mp_tac)) >>
      reverse (Cases_on `storage_trace_domain cx st0 fin.storage_trace`)
      >- (disch_then kall_tac >> rewrite_tac[gas_outcome_def] >>
          qexists `left` >> disj1_tac >>
          irule gas_bad_storage_at_bind_left >>
          simp[target_subscript_index_frame] >>
          irule gas_bad_storage_at_counted_prefix >> metis_tac[]) >>
      `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace)
         fin.storage_trace` by fs[storage_trace_domain_def] >>
      strip_tac
      >- (`?pv. res = INL pv` by
            (qpat_x_assum `!H. valid_horizon _ _ H _ ==> ?pv. _`
               (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
             simp[] >> metis_tac[]) >>
          gvs[] >>
          qpat_x_assum `!left pv mid t. _` drule >>
          impl_tac >- simp[] >>
          rewrite_tac[gas_outcome_def] >>
          disch_then (qx_choose_then `right` (DISJ_CASES_THEN mp_tac))
          >- (strip_tac >> qexists `left ++ right` >> disj1_tac >>
              irule gas_bad_storage_at_bind_right >> simp[] >> metis_tac[]) >>
          disch_then (DISJ_CASES_THEN mp_tac)
          >- (rewrite_tac[gas_summary_at_def] >>
              disch_then (qx_choosel_then [`res2`, `fin2`, `r2`]
                (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
              qexists `left ++ right` >> disj2_tac >> disj1_tac >>
              rewrite_tac[gas_summary_at_def] >>
              qexistsl [`res2`, `fin2`, `r2`] >>
              conj_tac
              >- (irule gas_marked_exec_bind_normal >>
                  goal_assum drule >> simp[]) >>
              first_assum ACCEPT_TAC) >>
          strip_tac >> qexists `left ++ right` >> disj2_tac >> disj2_tac >>
          qexistsl [`err`, `ee`, `leaf`, `finish'`] >>
          rewrite_tac[ignore_bind_def] >> pure_once_rewrite_tac[bind_assoc] >>
          irule gas_exempt_cert_bind_result >>
          simp[GSYM ignore_bind_def] >> metis_tac[]) >>
      `?exc. res = INR exc` by
        (Cases_on `res` >> simp[] >>
         qpat_x_assum `!H. valid_horizon _ _ H _ ==> expr_exit _ _ /\ _`
           (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
         simp[expr_exit_def]) >>
      rewrite_tac[gas_outcome_def] >>
      qexists `left` >> disj2_tac >> disj1_tac >>
      rewrite_tac[gas_summary_at_def] >>
      gvs[] >> qexistsl [`INR exc`, `fin`, `r`] >> conj_tac
      >- (irule gas_marked_exec_bind_exception >> simp[]) >>
      disj2_tac >> simp[] >> rpt strip_tac >>
      qpat_x_assum `!H. _ ==> expr_exit _ _ /\ _` (qspec_then `H` mp_tac) >>
      simp[oneline expr_exit_def, halt_exit_def]) >>
  strip_tac >> rewrite_tac[gas_outcome_def] >>
  qexists `left` >> disj2_tac >> disj2_tac >>
  qexistsl [`err`, `ee`, `leaf`, `finish'`] >>
  rewrite_tac[ignore_bind_def] >> pure_once_rewrite_tac[bind_assoc] >>
  irule gas_exempt_cert_error_result >>
  simp[GSYM ignore_bind_def]
QED

Theorem target_subscript_bind_outcome:
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0 (eval_base_place cx bt) (es,s0)
    (\H res ee t. ?pv. res = INL pv /\ P H pv ee t)
    (\H res ee r. expr_exit res r) /\
  (!left pv mid t.
    gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
      (es,s0) left (INL pv) mid (OK t) /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
       P H pv (mid with gas_obs := []) t) ==>
    gas_outcome memory (cx_tops cx) (ctx,func) cx st0
      (bind (bind (eval_expr cx e) (read_result cx))
        (\key. extend_place cx pv (ValueSubscript key)))
      (mid with gas_obs := [],t)
      Q
      (\H res ee r. expr_exit res r)) ==>
  gas_outcome memory (cx_tops cx) (ctx,func) cx st0
    (eval_base_place cx (SubscriptTarget bt e)) (es,s0)
    Q
    (\H res ee r. expr_exit res r)
Proof
  ACCEPT_TAC (Q.INST [`keep_halt` |-> `F`] target_subscript_bind_outcome_halt |> SRULE [])
QED

Theorem target_subscript_pre_gas_obs[simp]:
  target_pre cenv cx env bt (es with gas_obs := gs) <=>
  target_pre cenv cx env bt es
Proof
  simp[target_pre_def]
QED

Theorem target_subscript_marked_base_source:
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) ==>
  !tail. eval_base_place cx bt
    (es with gas_obs := gas_explicit left s0.vs_gas_readings ++ tail) =
      (INL pv, mid with gas_obs := tail)
Proof
  simp[gas_marked_exec_def]
QED

Theorem target_subscript_marked_index_sim:
  target_pre cenv cx env (SubscriptTarget bt e) es /\
  (nocalls ==> int_calls_target (SubscriptTarget bt e) = []) /\
  ((?s p s1. eval_base_place cx bt s = (INL p,s1)) ==>
    expr_sim_case nocalls ctx func cenv cx e /\
    expr_vv_case nocalls ctx func cenv cx e) /\
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) ==>
  expr_sim ctx func cenv cx ty e (mid with gas_obs := []) /\
  expr_vv_sim ctx func cenv cx ty e (mid with gas_obs := [])
Proof
  strip_tac >> drule target_subscript_marked_base_source >>
  disch_then (qspec_then `[]` assume_tac) >>
  irule target_subscript_index_sim >> goal_assum (drule_at Any) >> simp[] >>
  qexistsl [`env`, `nocalls`] >> simp[] >> first_assum ACCEPT_TAC
QED

Theorem target_subscript_marked_base_inv:
  target_pre cenv cx env bt es /\
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) ==>
  expr_sim_inv cenv cx env (mid with gas_obs := [])
Proof
  strip_tac >> drule target_subscript_marked_base_source >>
  disch_then (qspec_then `[]` assume_tac) >>
  irule eval_base_place_sim_inv >> goal_assum (drule_at Any) >> simp[]
QED

Theorem target_subscript_marked_base_domains:
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) ==>
  MAP FDOM es.scopes = MAP FDOM mid.scopes
Proof
  strip_tac >> drule target_subscript_marked_base_source >>
  disch_then (qspec_then `[]` mp_tac) >>
  disch_then (mp_tac o MATCH_MP eval_base_place_preserves_scopes_dom) >> simp[]
QED

Theorem target_subscript_marked_base_nonhalted:
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) ==> ~t.vs_halted
Proof
  simp[gas_marked_exec_def] >> strip_tac >>
  drule gas_marked_path_exec >> strip_tac >>
  metis_tac[gas_path_normal]
QED

Theorem target_subscript_readable_gas_obs[simp]:
  place_readable cx (es with gas_obs := gs) pv <=> place_readable cx es pv
Proof
  Cases_on `pv` >> simp[place_readable_def] >>
  Cases_on `p` >> simp[place_readable_def] >>
  simp[read_place_def, get_scopes_def, bind_def, lift_option_type_def,
       lift_sum_def, return_def, raise_def, AllCaseEqs()] >>
  Cases_on `lookup_scopes s es.scopes` >> simp[return_def, raise_def] >>
  Cases_on `read_memory_path x l` >> simp[return_def, raise_def]
QED

Theorem target_subscript_storage_index_readable:
  target_root bt = TopLevelNameTarget nsid /\
  eval_base_place cx bt es = (INL pv,mid) ==>
  place_readable cx fin pv
Proof
  strip_tac >> Cases_on `pv` >> simp[place_readable_def] >>
  Cases_on `p` >> simp[place_readable_def] >>
  drule stmtSimForArrayFrameTheory.eval_base_place_memory_root >>
  simp[place_access_target_root]
QED

Theorem target_subscript_index_readable:
  (!id. target_root bt = NameTarget id ==>
    ~supported_target_exists (\x. ?ty t. x = Pop ty t) (SubscriptTarget bt e)) /\
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  place_readable cx (mid with gas_obs := []) pv ==>
  !gs v ee. bind (eval_expr cx e) (read_result cx)
    (mid with gas_obs := gs) = (INL v,ee) ==>
    place_readable cx ee pv
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `(?id. target_root bt = NameTarget id) \/
   (?nsid. target_root bt = TopLevelNameTarget nsid)` by
    (qid_spec_tac `bt` >> recInduct base_assignment_target_induct >>
     simp[target_root_def]) >>
  drule target_subscript_marked_base_source >>
  disch_then (qspec_then `gs` assume_tac) >> gvs[]
  >- (drule_all target_subscript_local_index_live >> strip_tac >> gvs[] >>
      irule place_readable_memory_live >> metis_tac[]) >>
  irule target_subscript_storage_index_readable >>
  goal_assum (drule_at Any) >> metis_tac[]
QED

Theorem target_subscript_marked_index_readable:
  (!nsid. target_root bt = TopLevelNameTarget nsid ==>
    EVERY pure_expr (target_indices (SubscriptTarget bt e))) /\
  (!id. target_root bt = NameTarget id ==>
    ~supported_target_exists (\x. ?ty t. x = Pop ty t) (SubscriptTarget bt e)) /\
  gas_marked_exec memory (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  place_readable cx (mid with gas_obs := []) pv ==>
  !gs v ee. bind (eval_expr cx e) (read_result cx)
    (mid with gas_obs := gs) = (INL v,ee) ==>
    place_readable cx ee pv
Proof
  metis_tac[target_subscript_index_readable]
QED

Theorem target_subscript_base_not_label[local]:
  (!id. bt = NameTarget id ==> ?p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)) /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) ==>
  !l. FST rb <> Label l
Proof
  Cases_on `bt`
  >~ [`NameTarget id`]
  >- (simp[] >> strip_tac >>
      gvs[compile_get_target_ptr_def, compile_target_reference_def,
          comp_bind_def, comp_return_def])
  >~ [`TopLevelNameTarget nsid`]
  >- (simp[compile_get_target_ptr_def, compile_target_reference_def, LET_THM] >>
      Cases_on `FLOOKUP cenv.ce_module_vars nsid`
      >- (simp[comp_bind_def, comp_return_def] >> strip_tac >> gvs[]) >>
      Cases_on `x` >> simp[comp_bind_def, comp_return_def] >>
      strip_tac >> gvs[])
  >~ [`AttributeTarget bt fld`]
  >- (simp[compile_get_target_ptr_def, Once compile_target_reference_def,
           comp_bind_def, comp_return_def, LET_THM] >>
      rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def, LET_THM]) >>
      strip_tac >> gvs[] >>
      drule emit_op_safe_operand >> simp[safe_operand_def]) >>
  simp[compile_get_target_ptr_def, Once compile_target_reference_def,
       comp_bind_def, comp_return_def, LET_THM] >>
  rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def, LET_THM]) >>
  Cases_on `SND (SND result)` >> gvs[comp_bind_def, comp_return_def, LET_THM] >>
  TRY (rename1 `SND (SND result) = SOME pt` >> Cases_on `pt` >>
       gvs[comp_bind_def, comp_return_def, LET_THM]) >>
  TRY (rename1 `ValPT vt` >> Cases_on `vt` >>
       gvs[comp_bind_def, comp_return_def, LET_THM]) >>
  rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def, LET_THM]) >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac (cj 1 subscript_pop_not_label) >>
  imp_res_tac (cj 2 subscript_pop_not_label) >>
  gvs[compile_tuple_subscript_def] >>
  imp_res_tac emit_op_safe_operand >> gvs[safe_operand_def]
QED

Theorem target_subscript_typed_base_not_label:
  expr_sim_inv cenv cx env es /\
  type_place_target env bt = SOME bvt /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) ==>
  !l. FST rb <> Label l
Proof
  suspend "singleton"
QED

Theorem target_subscript_typed_base_not_label_mods:
  expr_sim_inv_mods mods cenv cx env es /\
  type_place_target env bt = SOME bvt /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) ==>
  !l. FST rb <> Label l
Proof
  strip_tac >> drule_at_then (Pat `compile_get_target_ptr _ _ _ _ = _`) irule
    target_subscript_base_not_label >>
  rpt strip_tac >> gvs[type_place_target_NameTarget, AllCaseEqs()] >>
  fs[expr_sim_inv_mods_def]
QED

Resume target_subscript_typed_base_not_label[singleton]:
  simp[expr_sim_inv_split_def] >> strip_tac >>
  drule_all_then ACCEPT_TAC target_subscript_typed_base_not_label_mods
QED
Finalise target_subscript_typed_base_not_label

Theorem target_subscript_index_source_diagnostic:
  expr_body_pre cenv cx env e s /\
  bind (eval_expr cx e) (read_result cx) s = (INL key,ee) ==>
  expr_sim_inv cenv cx env ee /\ expr_result_typed env e (Value key)
Proof
  strip_tac >>
  drule_all (CONV_RULE (DEPTH_CONV ETA_CONV) exprSimSourceTheory.expr_body_pre_eval) >>
  simp[]
QED

Theorem target_subscript_index_runtime_diagnostic:
  expr_body_pre cenv cx env e s /\
  bind (eval_expr cx e) (read_result cx) s = (INL key,ee) ==>
  ?itv. evaluate_type (get_tenv cx) (expr_type e) = SOME itv /\
    value_has_type itv key
Proof
  simp[bind_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  drule_all exprSimSourceTheory.expr_body_pre_runtime_typed >> strip_tac >>
  drule read_result_state >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem target_subscript_memory_array_ready:
  expr_sim_inv cenv cx env es /\
  target_post H ctx func cenv cx es0 sa sn s0 es
    (PlaceR (MemoryPlace id path)) bvt rb s /\
  subscript_vtype bvt ity = SOME vt /\
  lookup_scopes id es.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL v ==>
  ?av. v = ArrayV av
Proof
  strip_tac >>
  `stmt_state_rel H ctx func cenv cx es s /\
   ?w. place_ptr_rel cenv cx s (PlaceR (MemoryPlace id path)) w
      (FST (SND rb)) bvt` by (fs[target_post_def] >> metis_tac[]) >>
  Cases_on `bvt`
  >- (`?tv. evaluate_type (get_tenv cx) t = SOME tv` by fs[place_ptr_rel_def] >>
      drule_all place_ptr_rel_memory_current >> strip_tac >>
      Cases_on `t` >> gvs[subscript_vtype_def, AllCaseEqs()] >>
      gvs[evaluate_type_def, AllCaseEqs()] >>
      Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def]) >>
  gvs[place_ptr_rel_def]
QED

Theorem target_subscript_post_gas_obs[local]:
  target_post H ctx func cenv cx es0 sa sb s0 (es with gas_obs := gs) pv vt op u <=>
  target_post H ctx func cenv cx es0 sa sb s0 es pv vt op u
Proof
  `storage_well_formed_on cx (es with gas_obs := gs) (FST H) <=>
   storage_well_formed_on cx es (FST H)` by
    (irule storage_well_formed_on_backends >> simp[]) >>
  `locals_kept cenv es0 (es with gas_obs := gs) s0 u <=>
   locals_kept cenv es0 es s0 u` by
    simp[locals_kept_def, popped_kept_def] >>
  simp[target_post_def, stmt_state_rel_start_gas_obs]
QED

(* The place extension after the index, from (es,s).  Its end trace either
   leaves the storage domain (a bad-storage outcome) or has the horizon
   H0 = storage_trace_horizon of its end trace, at which the counted path
   is taken once (target_subscript_typed_normal_horizons) and transported
   to every horizon valid there. *)
Theorem target_subscript_typed_outcome[local]:
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     target_post H ctx func cenv cx es0 sa sn s0 es pv bvt rb s /\
     expr_post H ctx func cenv cx e ee sm sn t es key ix s) /\
  (!H tr slot tv. valid_horizon cx st0 H es.storage_trace /\
     pv = PlaceR (StoragePlace tr slot tv) ==>
     storage_read_live H tr (get_storage cx es tr) slot tv) /\
  subscript_vtype bvt e = SOME vt /\ (!ts. bvt <> Type (TupleT ts)) /\
  well_formed_vtype (get_tenv cx) vt /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME itv /\ value_has_type itv key /\
  expr_sim_inv cenv cx env es /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
    ?entry av. lookup_scopes id es.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
  (!tr slot tv. pv = PlaceR (StoragePlace tr slot tv) ==>
    w2n slot + type_slot_size tv <= dimword(:256) /\
    (!etv cnt. tv = ArrayTV etv (Dynamic cnt) ==>
       w2n (lookup_storage slot (get_storage cx es tr)) <= cnt)) /\
  target_subscript_suffix cenv e rb ix sn = (op,sb) /\
  fn_has_code sn sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sn /\ local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= sn.cs_next_var /\ sa.cs_next_id <= sn.cs_next_id /\
  MAP FDOM es0.scopes = MAP FDOM es.scopes /\
  ~s.vs_halted /\ s.vs_current_bb = sn.cs_current_bb /\
  s.vs_inst_idx = LENGTH sn.cs_current_insts /\
  (!x. ix = Var x ==> not_fresh_at sn x) /\
  (!l. ix <> Label l) /\ (!l. FST rb <> Label l) /\
  (!x. FST op = Var x ==> not_fresh_at sb x) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (extend_place cx pv (ValueSubscript key)) (es,s)
    (\H res es' u. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es0 sa sb s0 es' pv' vt op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res es' r. expr_exit res r /\ halt_exit H cx es' res r)
Proof
  strip_tac >>
  Cases_on `extend_place cx pv (ValueSubscript key) es` >>
  rename1 `extend_place cx pv (ValueSubscript key) es = (result,es')` >>
  rewrite_tac[gas_outcome_def] >> BETA_TAC >> qexists `[]` >>
  reverse (Cases_on `storage_trace_domain cx st0 es'.storage_trace`)
  >- (disj1_tac >>
      simp[gas_bad_storage_at_def, target_subscript_extend_gas_obs]) >>
  disj2_tac >> disj1_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es'.storage_trace)
     es'.storage_trace` by fs[storage_trace_domain_def] >>
  `!H. valid_horizon cx st0 H es'.storage_trace ==>
       valid_horizon cx st0 H es.storage_trace` by
    metis_tac[valid_horizon_frame, storage_trace_frame_extend_place] >>
  `!H. valid_horizon cx st0 H es'.storage_trace ==>
       target_post H ctx func cenv cx es0 sa sn s0 es pv bvt rb s` by
    metis_tac[] >>
  `!H tr slot tv. valid_horizon cx st0 H es'.storage_trace /\
     pv = PlaceR (StoragePlace tr slot tv) ==>
     storage_read_live H tr (get_storage cx es tr) slot tv` by
    metis_tac[] >>
  `expr_post (storage_trace_horizon es'.storage_trace)
     ctx func cenv cx e ee sm sn t es key ix s` by metis_tac[] >>
  Cases_on `result`
  >- (drule_all target_subscript_typed_normal_horizons >> strip_tac >>
      rewrite_tac[gas_summary_at_def] >>
      qexistsl [`INL x`, `es'`, `OK u`] >>
      simp[gas_marked_exec_def, target_subscript_extend_gas_obs,
           target_subscript_post_gas_obs]) >>
  `target_post (storage_trace_horizon es'.storage_trace)
     ctx func cenv cx es0 sa sn s0 es pv bvt rb s` by metis_tac[] >>
  `!tr slot tv. pv = PlaceR (StoragePlace tr slot tv) ==>
     storage_read_live (storage_trace_horizon es'.storage_trace)
       tr (get_storage cx es tr) slot tv /\
     w2n slot + type_slot_size tv <= dimword(:256) /\
     (!etv cnt. tv = ArrayTV etv (Dynamic cnt) ==>
        w2n (lookup_storage slot (get_storage cx es tr)) <= cnt)` by
    metis_tac[] >>
  `y <> HaltException` by
    (strip_tac >> gvs[] >> drule extend_place_nh >> simp[]) >>
  drule_all target_subscript_typed_error >>
  disch_then (CONJUNCTS_THEN2 strip_assume_tac kall_tac) >>
  rewrite_tac[gas_summary_at_def] >>
  qexistsl [`INR y`, `es'`, `r`] >>
  simp[gas_marked_exec_def, target_subscript_extend_gas_obs] >>
  qpat_x_assum `expr_exit (INR _) _` mp_tac >>
  Cases_on `r` >> simp[oneline expr_exit_def, exit_result_def, halt_exit_def, AllCaseEqs()] >>
  BasicProvers.every_case_tac >> simp[]
QED

Theorem target_subscript_source_readiness[local]:
  target_pre cenv cx env bt es0 /\
  expr_sim_inv cenv cx env es /\ expr_sim_inv cenv cx env fin /\
  (!id. target_root bt = NameTarget id ==>
    ~supported_target_exists (\x. ?ty t. x = Pop ty t) (SubscriptTarget bt e)) /\
  eval_base_place cx bt es = (INL pv,mid) /\
  bind (eval_expr cx e) (read_result cx) mid = (res,fin) /\
  target_post H ctx func cenv cx es0 sa sn s0 fin pv bvt rb s /\
  subscript_vtype bvt e = SOME vt /\
  valid_horizon cx st0 H mid.storage_trace ==>
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
    ?entry av. lookup_scopes id fin.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
  (!tr slot tv. pv = PlaceR (StoragePlace tr slot tv) ==>
    storage_read_live H tr (get_storage cx fin tr) slot tv /\
    w2n slot + type_slot_size tv <= dimword(:256) /\
    (!etv cnt. tv = ArrayTV etv (Dynamic cnt) ==>
       w2n (lookup_storage slot (get_storage cx fin tr)) <= cnt))
Proof
  strip_tac >>
  `(?id. target_root bt = NameTarget id) \/
   (?src id. target_root bt = TopLevelNameTarget (src,id))` by
    (qid_spec_tac `bt` >> recInduct base_assignment_target_induct >>
     simp[target_root_def] >> Cases_on `nsid` >> simp[])
  >- (`~supported_target_exists (\x. ?ty t. x = Pop ty t)
         (SubscriptTarget bt e)` by metis_tac[] >>
      drule_all target_subscript_local_index_live >> strip_tac >> gvs[] >>
      drule_all target_subscript_memory_array_ready >> strip_tac >>
      gvs[]) >>
  conj_tac
  >- (rpt strip_tac >> gvs[] >>
      drule stmtSimForArrayFrameTheory.eval_base_place_memory_root >>
      simp[place_access_target_root]) >>
  rpt gen_tac >> disch_tac >> gvs[] >>
  `storage_well_formed_on cx fin (FST H)` by fs[target_post_def] >>
  drule_all eval_base_place_storage_ready >> simp[]
QED

Theorem target_subscript_suffix_var:
  target_subscript_suffix cenv e rb ix sn = (op,sb) ==>
  !x. FST op = Var x ==> not_fresh_at sb x
Proof
  Cases_on `SND (SND rb)` >>
  simp[target_subscript_suffix_def, LET_THM, comp_bind_def, comp_return_def]
  >- (rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[] >>
      metis_tac[exprOperandVarTheory.compiler_subscript_ops_var]) >>
  Cases_on `x` >>
  simp[target_subscript_suffix_def, LET_THM, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[] >>
  metis_tac[exprOperandVarTheory.compiler_subscript_ops_var]
QED

Theorem target_subscript_vtype_well_formed:
  !tenv base_vt idx_ty result_vt.
    well_formed_vtype tenv base_vt /\
    subscript_vtype base_vt idx_ty = SOME result_vt ==>
    well_formed_vtype tenv result_vt
Proof
  ACCEPT_TAC vyperTypeEvalProofsTheory.subscript_vtype_well_formed_stmt
QED

Theorem target_subscript_target_well_formed[local]:
  !bt env cx st vt. env_consistent env cx st /\
    type_place_target env bt = SOME vt ==> well_formed_vtype env.type_defs vt
Proof
  recInduct base_assignment_target_induct >> rpt conj_tac >> BETA_TAC >> rpt gen_tac
  >- (simp[type_place_target_NameTarget] >> rpt strip_tac >> gvs[] >>
      gvs[env_consistent_def, env_scopes_consistent_def] >>
      first_x_assum drule >> strip_tac >>
      qpat_x_assum `!id ty entry. _ ==> evaluate_type _ _ = _`
        (drule_all_then assume_tac) >>
      fs[env_context_consistent_def, well_formed_vtype_def,
         well_formed_type_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[])
  >- (rename1 `TopLevelNameTarget nsid` >> PairCases_on `nsid` >>
      simp[type_place_target_TopLevelNameTarget] >>
      rpt strip_tac >> gvs[env_consistent_def, env_context_consistent_def] >>
      metis_tac[])
  >- (simp[type_place_target_SubscriptTarget] >> rpt strip_tac >>
      first_x_assum drule_all >> strip_tac >>
      metis_tac[target_subscript_vtype_well_formed]) >>
  simp[type_place_target_AttributeTarget] >> rpt strip_tac >> gvs[] >>
  first_x_assum drule_all >> strip_tac >>
  gvs[well_formed_vtype_def, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
  drule_all attribute_type_runtime_step >> strip_tac >> metis_tac[]
QED

Theorem target_subscript_pre_result_well_formed:
  target_pre cenv cx env bt es /\ type_place_target env bt = SOME vt ==>
  well_formed_vtype (get_tenv cx) vt
Proof
  strip_tac >>
  `env_consistent env cx es` by fs[target_pre_def, expr_sim_inv_def] >>
  drule_all target_subscript_target_well_formed >>
  fs[env_consistent_def, env_context_consistent_def]
QED

Theorem target_subscript_marked_nonhalted:
  gas_marked_exec memory (ctx,func) source (es,s0) marks res mid (OK t) ==>
  ~t.vs_halted
Proof
  simp[gas_marked_exec_def] >> strip_tac >>
  drule gas_marked_path_exec >> strip_tac >> metis_tac[gas_path_normal]
QED

Theorem target_subscript_continuation:
  target_pre cenv cx env (SubscriptTarget bt e) es /\
  (nocalls ==> int_calls_target (SubscriptTarget bt e) = []) /\
  ((?s p s1. eval_base_place cx bt s = (INL p,s1)) ==>
    expr_sim_case nocalls ctx func cenv cx e /\
    expr_vv_case nocalls ctx func cenv cx e) /\
  ((!id. target_root bt = NameTarget id ==>
     ~supported_target_exists (\x. ?ty t. x = Pop ty t) (SubscriptTarget bt e)) \/
   (?id. !gs key ee.
     bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) = (INL key,ee) ==>
     ?path entry v. pv = PlaceR (MemoryPlace id path) /\
       lookup_scopes id ee.scopes = SOME entry /\
       evaluate_subscripts entry.type entry.value path = INL v)) /\
  type_place_target env bt = SOME bvt /\
  subscript_vtype bvt e = SOME vt /\ (!ts. bvt <> Type (TupleT ts)) /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  lower_value compile_expr cenv (expr_type e) e sm = (ix,sn) /\
  target_subscript_suffix cenv e rb ix sn = (op,sb) /\
  ci_mono sa sm /\ ci_mono sm sn /\ ci_mono sn sb /\
  fn_has_code sm sn func /\ fn_has_code sn sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  gas_admissible (eval_base_place cx (SubscriptTarget bt e)) target_res_ok es /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t /\
     stmt_state_rel H ctx func cenv cx es s0) /\
  gas_marked_exec F (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid with gas_obs := [],t)
    (\H res ee u. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es sa sb s0 ee pv' vt op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[target_subscript_index_frame]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  `place_readable cx (mid with gas_obs := []) pv` by
    (qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       drule >> simp[target_post_def]) >>
  `expr_sim ctx func cenv cx (expr_type e) e (mid with gas_obs := []) /\
   expr_vv_sim ctx func cenv cx (expr_type e) e (mid with gas_obs := [])` by
    (irule target_subscript_marked_index_sim >> goal_assum (drule_at Any) >>
     qexistsl [`env`, `nocalls`] >> simp[] >> first_assum ACCEPT_TAC) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok
    (mid with gas_obs := [])` by
    (irule target_subscript_index_admissible >> goal_assum (drule_at Any) >> simp[]) >>
  `!gs v ee. bind (eval_expr cx e) (read_result cx)
    (mid with gas_obs := gs) = (INL v,ee) ==>
    place_readable cx ee pv` by
    (qpat_x_assum `_ \/ _` strip_assume_tac
     >- (rpt gen_tac >> strip_tac >>
         drule_at (Pat `gas_marked_exec _ _ _ _ _ _ _ _`)
           target_subscript_index_readable >>
         disch_then (qspec_then `e` irule) >> simp[] >>
         goal_assum (drule_at (Pat `bind (eval_expr _ _) _ _ = _`)) >>
         simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     rpt gen_tac >> strip_tac >>
     first_x_assum drule >> strip_tac >> gvs[] >>
     irule place_readable_memory_live >> metis_tac[]) >>
  `expr_sim_inv cenv cx env es` by fs[target_pre_def] >>
  `!l. FST rb <> Label l` by
    (drule_all target_subscript_typed_base_not_label >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    metis_tac[local_ptrs_reserved_next_var, ci_mono_def] >>
  `MAP FDOM es.scopes = MAP FDOM (mid with gas_obs := []).scopes` by
    (drule target_subscript_marked_base_domains >> simp[]) >>
  `~t.vs_halted` by metis_tac[target_subscript_marked_base_nonhalted] >>
  `gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (read_result cx)) (mid with gas_obs := [],t)
    (\H res ee u. ?key. res = INL key /\
      target_post H ctx func cenv cx es sa sn s0 ee pv bvt rb u /\
      expr_post H ctx func cenv cx e (mid with gas_obs := []) sm sn t ee key ix u /\
      u.vs_current_bb = sn.cs_current_bb /\
      u.vs_inst_idx = LENGTH sn.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)` by
    (irule (Q.INST [`keep_halt` |-> `T`] target_index_outcome_halt |> SRULE []) >> goal_assum (drule_at Any) >>
     gvs[ci_mono_def] >> first_assum ACCEPT_TAC) >>
  irule (Q.INST [`keep_halt` |-> `T`] target_subscript_index_bind_outcome_halt |> SRULE []) >>
  qexists `\H key ee u.
    target_post H ctx func cenv cx es sa sn s0 ee pv bvt rb u /\
    expr_post H ctx func cenv cx e (mid with gas_obs := []) sm sn t ee key ix u /\
    u.vs_current_bb = sn.cs_current_bb /\
    u.vs_inst_idx = LENGTH sn.cs_current_insts` >>
  pure_rewrite_tac[BETA_THM] >> reverse conj_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 ee.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >>
      simp[storage_trace_frame_extend_place]) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace)
     ee.storage_trace` by fs[storage_trace_domain_def] >>
  `u.vs_current_bb = sn.cs_current_bb /\
   u.vs_inst_idx = LENGTH sn.cs_current_insts` by metis_tac[] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     valid_horizon cx st0 H mid.storage_trace` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H (mid with gas_obs := []).storage_trace` by
       (irule target_subscript_index_valid_prefix >> metis_tac[]) >>
     fs[]) >>
  `bind (eval_expr cx e) (read_result cx)
    (mid with gas_obs := gas_explicit right t.vs_gas_readings) =
    (INL key, ee with gas_obs := [])` by
    (qpat_x_assum `gas_marked_exec _ _ (bind _ _) _ _ _ _ _` mp_tac >>
     simp[gas_marked_exec_def] >> strip_tac >>
     first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  drule target_subscript_marked_base_source >>
  disch_then (qspec_then `gas_explicit right t.vs_gas_readings` assume_tac) >>
  `target_pre cenv cx env bt es` by metis_tac[target_pre_sub] >>
  `expr_sim_inv cenv cx env (mid with gas_obs := gas_explicit right t.vs_gas_readings)` by
    (drule_at (Pat `eval_base_place _ _ _ = _`) eval_base_place_sim_inv >>
     simp[]) >>
  `expr_body_pre cenv cx env e (mid with gas_obs := gas_explicit right t.vs_gas_readings)` by
    fs[target_pre_def, target_indices_pre_def] >>
  drule_all target_subscript_index_source_diagnostic >> strip_tac >>
  drule_all target_subscript_index_runtime_diagnostic >> strip_tac >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     (!id path. pv = PlaceR (MemoryPlace id path) ==>
        ?entry av. lookup_scopes id (ee with gas_obs := []).scopes = SOME entry /\
          evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
     (!tr slot tv. pv = PlaceR (StoragePlace tr slot tv) ==>
        storage_read_live H tr (get_storage cx (ee with gas_obs := []) tr) slot tv /\
        w2n slot + type_slot_size tv <= dimword(:256) /\
        (!etv cnt. tv = ArrayTV etv (Dynamic cnt) ==>
          w2n (lookup_storage slot (get_storage cx (ee with gas_obs := []) tr)) <= cnt))` by
    (gen_tac >> strip_tac >>
     `target_post H ctx func cenv cx es sa sn s0 (ee with gas_obs := []) pv bvt rb u`
       by metis_tac[] >>
     `valid_horizon cx st0 H mid.storage_trace` by metis_tac[] >>
     qpat_x_assum `_ \/ _` strip_assume_tac
     >- (drule_at (Pat `eval_base_place _ _ _ = _`) target_subscript_source_readiness >>
         simp[] >> disch_then drule_all >> simp[]) >>
     qpat_x_assum `!gs key ee. _` drule >> strip_tac >> gvs[] >>
     `target_post H ctx func cenv cx es sa sn s0 (ee with gas_obs := [])
        (PlaceR (MemoryPlace id path)) bvt rb u` by metis_tac[] >>
     `?av. v = ArrayV av` by
       (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (mp_then (Pos (el 2)) mp_tac target_subscript_memory_array_ready) >>
        disch_then irule >> simp[] >> metis_tac[]) >> gvs[]) >>
  `(!id path. pv = PlaceR (MemoryPlace id path) ==>
      ?entry av. lookup_scopes id (ee with gas_obs := []).scopes = SOME entry /\
        evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
   (!tr slot tv. pv = PlaceR (StoragePlace tr slot tv) ==>
      w2n slot + type_slot_size tv <= dimword(:256) /\
      (!etv cnt. tv = ArrayTV etv (Dynamic cnt) ==>
        w2n (lookup_storage slot (get_storage cx (ee with gas_obs := []) tr)) <= cnt))` by
    metis_tac[] >>
  `!H. valid_horizon cx st0 H (ee with gas_obs := []).storage_trace ==>
     target_post H ctx func cenv cx es sa sn s0 (ee with gas_obs := []) pv bvt rb u /\
     expr_post H ctx func cenv cx e (mid with gas_obs := []) sm sn t
       (ee with gas_obs := []) key ix u` by
    (simp[] >> metis_tac[]) >>
  `!H tr slot tv. valid_horizon cx st0 H (ee with gas_obs := []).storage_trace /\
     pv = PlaceR (StoragePlace tr slot tv) ==>
     storage_read_live H tr (get_storage cx (ee with gas_obs := []) tr) slot tv` by
    (simp[] >> metis_tac[]) >>
  `local_ptrs_reserved cenv sn` by
    metis_tac[local_ptrs_reserved_next_var, ci_mono_def] >>
  `sa.cs_next_var <= sn.cs_next_var /\ sa.cs_next_id <= sn.cs_next_id` by
    (fs[ci_mono_def] >> decide_tac) >>
  `MAP FDOM es.scopes = MAP FDOM (ee with gas_obs := []).scopes` by
    (drule (CONV_RULE (DEPTH_CONV ETA_CONV) bop_marked_scopes_dom) >> simp[]) >>
  qpat_x_assum `!H. valid_horizon _ _ H (ee with gas_obs := []).storage_trace ==>
                  target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (mp_then (Pos hd) mp_tac target_subscript_typed_outcome) >>
  disch_then (drule_at (Pos hd)) >>
  disch_then irule >> simp[] >>
  `?env'. expr_sim_inv cenv cx env' ee` by (qexists `env` >> fs[]) >>
  `!x. ix = Var x ==> not_fresh_at sn x` by
    metis_tac[exprOperandVarTheory.compile_lower_value_var] >>
  `!x. FST op = Var x ==> not_fresh_at sb x` by
    (drule target_subscript_suffix_var >> simp[]) >>
  `~u.vs_halted` by (drule target_subscript_marked_nonhalted >> simp[]) >>
  `well_formed_vtype (get_tenv cx) vt` by
    (`well_formed_vtype (get_tenv cx) bvt` by
       metis_tac[target_subscript_pre_result_well_formed] >>
     metis_tac[target_subscript_vtype_well_formed]) >>
  simp[] >> reverse conj_tac >- metis_tac[] >>
  irule lower_compile_expr_not_label >>
  goal_assum (drule_at (Pat `lower_value`)) >>
  qexists_tac `env` >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          ?p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)` by
    (qpat_x_assum `expr_sim_inv _ _ env _`
       (strip_assume_tac o REWRITE_RULE[expr_sim_inv_def]) >>
     first_assum ACCEPT_TAC) >>
  simp[] >> fs[expr_body_pre_def]
QED

(* target_subscript_continuation for a local root whose indices may
   pop, when every successful run of the index (for any gas observations)
   leaves the base's place live in the local's value: x[y.pop()] = v, or a
   pop that leaves the base's element in place.  The local's memory still
   holds the place (locals_kept, local_ptrs_rel), so the base's pointer
   reads what the source reads. *)
Theorem target_subscript_local_live_continuation:
  target_pre cenv cx env (SubscriptTarget bt e) es /\
  (nocalls ==> int_calls_target (SubscriptTarget bt e) = []) /\
  ((?s p s1. eval_base_place cx bt s = (INL p,s1)) ==>
    expr_sim_case nocalls ctx func cenv cx e /\
    expr_vv_case nocalls ctx func cenv cx e) /\
  target_root bt = NameTarget id /\
  type_place_target env bt = SOME bvt /\
  subscript_vtype bvt e = SOME vt /\ (!ts. bvt <> Type (TupleT ts)) /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  lower_value compile_expr cenv (expr_type e) e sm = (ix,sn) /\
  target_subscript_suffix cenv e rb ix sn = (op,sb) /\
  ci_mono sa sm /\ ci_mono sm sn /\ ci_mono sn sb /\
  fn_has_code sm sn func /\ fn_has_code sn sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  gas_admissible (eval_base_place cx (SubscriptTarget bt e)) target_res_ok es /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t /\
     stmt_state_rel H ctx func cenv cx es s0) /\
  gas_marked_exec F (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  (!gs key ee. bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) =
     (INL key,ee) ==>
     ?path entry v. pv = PlaceR (MemoryPlace id path) /\
       lookup_scopes id ee.scopes = SOME entry /\
       evaluate_subscripts entry.type entry.value path = INL v) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid with gas_obs := [],t)
    (\H res ee u. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es sa sb s0 ee pv' vt op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >>
  drule_at (Pat `target_pre _ _ _ _ _`) target_subscript_continuation >>
  disch_then (drule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
  disch_then irule >> simp[] >> metis_tac[]
QED

(* target_subscript_continuation for a local root whose indices may
   pop: every successful run of the index leaves the base's place live
   (local_subscript_index_live). *)
Theorem target_subscript_local_pop_continuation:
  target_pre cenv cx env (SubscriptTarget bt e) es /\
  (nocalls ==> int_calls_target (SubscriptTarget bt e) = []) /\
  ((?s p s1. eval_base_place cx bt s = (INL p,s1)) ==>
    expr_sim_case nocalls ctx func cenv cx e /\
    expr_vv_case nocalls ctx func cenv cx e) /\
  target_root bt = NameTarget id /\
  type_place_target env bt = SOME bvt /\
  subscript_vtype bvt e = SOME vt /\ (!ts. bvt <> Type (TupleT ts)) /\
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  lower_value compile_expr cenv (expr_type e) e sm = (ix,sn) /\
  target_subscript_suffix cenv e rb ix sn = (op,sb) /\
  ci_mono sa sm /\ ci_mono sm sn /\ ci_mono sn sb /\
  fn_has_code sm sn func /\ fn_has_code sn sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  gas_admissible (eval_base_place cx (SubscriptTarget bt e)) target_res_ok es /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t /\
     stmt_state_rel H ctx func cenv cx es s0) /\
  gas_marked_exec F (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid with gas_obs := [],t)
    (\H res ee u. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es sa sb s0 ee pv' vt op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >>
  `!gs key ee.
    bind (eval_expr cx e) (read_result cx) (mid with gas_obs := gs) =
      (INL key,ee) ==>
    ?path entry v. pv = PlaceR (MemoryPlace id path) /\
      lookup_scopes id ee.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL v` by
    (rpt strip_tac >>
     drule target_subscript_marked_base_source >>
     disch_then (qspec_then `gs` assume_tac) >>
     qspecl_then [`cenv`, `cx`, `env`,
       `es with gas_obs := gas_explicit left s0.vs_gas_readings ++ gs`,
       `bt`, `e`, `bvt`, `id`, `pv`, `mid with gas_obs := gs`, `gs`, `key`,
       `ee`] mp_tac local_subscript_index_live >>
     impl_tac >- fs[target_pre_def] >> simp[]) >>
  drule_all target_subscript_local_live_continuation >> simp[]
QED

Theorem target_subscript_base_code[local]:
  compile_get_target_ptr compile_expr cenv bt sa = (rb,sm) /\
  compile_get_target_ptr compile_expr cenv (SubscriptTarget bt e) sa = (op,sb) /\
  fn_has_code sa sb func ==>
  ci_mono sa sm /\ fn_has_code sa sm func
Proof
  strip_tac >>
  `ci_mono sa sm` by metis_tac[ci_mono_compile_get_target_ptr, pairTheory.SND] >>
  `ci_mono sm sb` by
    (drule target_subscript_compile_decompose >> strip_tac >> gvs[]
     >- (drule_all target_subscript_compile_intervals >> strip_tac >>
         irule ci_mono_trans >> goal_assum (drule_at Any) >> simp[])
     >- metis_tac[ci_mono_compile_mapping_subscript, pairTheory.SND] >>
     qpat_x_assum `compile_tuple_subscript _ _ _ = _` mp_tac >>
     simp[compile_tuple_subscript_def] >>
     metis_tac[ci_mono_emit_op, pairTheory.SND]) >>
  gvs[ci_mono_def] >> drule_all fn_has_code_split >> simp[]
QED

(* A literal mapping key consumes no observations. The evaluated type rules
   out interpreting the literal as a different kind of mapping key. *)
Theorem target_subscript_literal_key[local]:
  expr_body_pre cenv cx env e m /\ is_bytestring_type (expr_type e) /\
  bytestring_literal_hash e = SOME h ==>
  ?key. (!gs. bind (eval_expr cx e) (read_result cx) (m with gas_obs := gs) =
                (INL key,m with gas_obs := gs)) /\
        h = encode_hashmap_key (expr_type e) key
Proof
  strip_tac >> drule comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `v` strip_assume_tac)) >>
  qpat_assum `!es. bind _ _ es = _` (qspec_then `m` assume_tac) >>
  drule_all target_subscript_index_runtime_diagnostic >> strip_tac >>
  qexists `v` >> simp[] >>
  qpat_x_assum `is_bytestring_type _`
    (strip_assume_tac o REWRITE_RULE [exprSimConvertBytesTheory.bytestring_type_cases]) >>
  gvs[evaluate_type_def, vyperTypingTheory.value_has_type_def,
      vyperStorageTheory.encode_hashmap_key_def, n2w_o_ORD_eq,
      byteTheory.word_of_bytes_be_def]
QED

Theorem target_subscript_mapping_base[local]:
  target_post H ctx func cenv cx es sa sm s0 m pv bvt rb t /\
  SND (SND rb) = SOME (MapPT kt vt) ==>
  bvt = HashMapT kt vt /\
  ?tr slot. pv = HashMapRef tr slot kt vt /\
    FST (SND rb) = SOME (slot_loc tr) /\ eval_operand (FST rb) t = SOME slot
Proof
  Cases_on `bvt` >> simp[target_post_def, value_type_place_def] >> strip_tac >>
  Cases_on `pv` >> gvs[place_ptr_rel_def] >>
  rename1 `place_ptr_rel _ _ _ (PlaceR p) _ _ _` >>
  Cases_on `p` >> gvs[place_ptr_rel_def]
QED

Theorem target_subscript_literal_mapping_outcome[local]:
  target_pre cenv cx env (SubscriptTarget bt e) es /\
  type_place_target env bt = SOME bvt /\
  subscript_vtype bvt e = SOME vt /\
  SND (SND rb) = SOME (MapPT kt mvt) /\ is_bytestring_type kt /\
  bytestring_literal_hash e = SOME h /\
  compile_mapping_subscript (FST rb) (Lit h) sm = (dst,sb) /\
  op = (dst,FST (SND rb),SOME (value_type_place mvt)) /\
  ci_mono sa sm /\ fn_has_code sm sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t) /\
  valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace /\
  gas_marked_exec F (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid with gas_obs := [],t)
    (\H res ee u. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es sa sb s0 ee pv' vt op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >> qabbrev_tac `m = mid with gas_obs := []` >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  drule_all target_subscript_mapping_base >> strip_tac >> gvs[subscript_vtype_def] >>
  `target_pre cenv cx env bt es` by metis_tac[target_pre_sub] >>
  `expr_sim_inv cenv cx env m` by
    (qunabbrev_tac `m` >> drule_all target_subscript_marked_base_inv >> simp[]) >>
  `expr_body_pre cenv cx env e m` by fs[target_pre_def, target_indices_pre_def] >>
  drule_all exprSimMapKeyTheory.arg_type_fits_hashmap_key >> strip_tac >>
  `is_bytestring_type (expr_type e)` by simp[] >>
  drule_all target_subscript_literal_key >> strip_tac >>
  qpat_x_assum `!v. encode_hashmap_key (expr_type e) v = _`
    (qspec_then `key` assume_tac) >>
  `h = encode_hashmap_key kt key` by metis_tac[] >>
  `well_formed_vtype (get_tenv cx) mvt` by
    (drule_all target_subscript_pre_result_well_formed >> simp[well_formed_vtype_def]) >>
  `?pv' out. extend_place cx (HashMapRef tr slot kt mvt)
               (ValueSubscript key) m = (INL pv',out)` by
    (Cases_on `mvt` >> gvs[well_formed_vtype_def, well_formed_type_def, optionTheory.IS_SOME_EXISTS]
     >- (drule extend_place_mapping_leaf >> simp[]) >>
     simp[extend_place_nested_mapping]) >>
  `!gs. bind (bind (eval_expr cx e) (read_result cx))
          (\k. extend_place cx (HashMapRef tr slot kt mvt) (ValueSubscript k))
          (m with gas_obs := gs) = (INL pv',out with gas_obs := gs)` by
    simp[bind_def, target_subscript_extend_gas_obs] >>
  rewrite_tac[gas_outcome_def] >> BETA_TAC >> qexists `[]` >>
  reverse (Cases_on `storage_trace_domain cx st0 out.storage_trace`)
  >- (disj1_tac >> simp[gas_bad_storage_at_def]) >>
  disj2_tac >> disj1_tac >>
  `valid_horizon cx st0 (storage_trace_horizon out.storage_trace) out.storage_trace` by
    (qpat_assum `storage_trace_domain cx st0 out.storage_trace`
       (ACCEPT_TAC o REWRITE_RULE [storage_trace_domain_def])) >>
  `!H. valid_horizon cx st0 H out.storage_trace ==>
       stmt_state_rel H ctx func cenv cx m t /\ storage_well_formed_on cx m (FST H)` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H m.storage_trace` by
       (irule (INST_TYPE [alpha |-> ``:eval_result``] valid_horizon_frame) >>
        qexistsl [`extend_place cx (HashMapRef tr slot kt mvt) (ValueSubscript key)`,
                  `INL pv'`, `out`] >> simp[storage_trace_frame_extend_place]) >>
     `valid_horizon cx st0 H mid.storage_trace` by fs[Abbr `m`] >>
     qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `H` mp_tac) >> simp[target_post_def]) >>
  `wb_frame cenv es m sa s0 t /\ (!x. FST rb = Var x ==> not_fresh_at sm x)` by
    (qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     simp[target_post_def, wb_frame_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `MAP FDOM es.scopes = MAP FDOM m.scopes /\ ~t.vs_halted` by
    (simp[Abbr `m`] >>
     drule target_subscript_marked_base_domains >>
     drule target_subscript_marked_base_nonhalted >> simp[]) >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `eval_operand (Lit h) t = SOME (encode_hashmap_key kt key)` by
    simp[eval_operand_def] >>
  drule_all (targetSubscriptMappingTheory.target_mapping_counted_suffix_horizons
             |> Q.INST [`keyop` |-> `Lit h`] |> SRULE []) >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  rewrite_tac[gas_summary_at_def] >>
  qexistsl [`INL pv'`, `out`, `OK u`] >>
  simp[gas_marked_exec_def, target_subscript_post_gas_obs]
QED

(* Tuple indices are evaluated by the source but need no index code. *)
Theorem target_subscript_tuple_literal:
  subscript_vtype (Type (TupleT tys)) e = SOME vt ==>
  ?n. 0 <= n /\ literal_int_index e = Num n /\ Num n < LENGTH tys /\
      vt = Type (EL (Num n) tys) /\
      (!es. bind (eval_expr cx e) (read_result cx) es = (INL (IntV n),es))
Proof
  simp[subscript_vtype_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  qexists `n` >> `ABS n = n` by simp[] >>
  simp[literal_int_index_def, Once evaluate_def, vyperValueOperationTheory.evaluate_literal_def,
       bind_def, read_result_def, return_def]
QED

(* Size agreement transports along the evaluated component types. *)
Theorem target_subscript_tuple_sizes[local]:
  !tys tvs.
    sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
    (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
      EVERY (\(fname, fty, sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
        sz = type_memory_size tv) fields) /\
    LIST_REL (\ty tv. evaluate_type (get_tenv cx) ty = SOME tv) tys tvs ==>
    MAP (elem_size_in_location cenv LocMemory) tys = MAP type_memory_size tvs /\
    (!tr. MAP (elem_size_in_location cenv (slot_loc tr)) tys = MAP type_slot_size tvs)
Proof
  Induct >> Cases_on `tvs` >> simp[] >> rpt gen_tac >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  rename1 `evaluate_type _ ty = SOME tv` >>
  `type_memory_bytes cenv ty = type_memory_size tv` by
    (irule typedMemoryCopyTheory.typed_copy_memory_size >> metis_tac[]) >>
  simp[elem_size_in_location_def, is_slot_addressed_def] >>
  Cases >> simp[slot_loc_def, is_slot_addressed_def, slot_count_of_memory_size]
QED

Theorem target_subscript_tuple_memory_step[local]:
  env_consistent env cx es /\ state_well_typed es /\
  (!name ty. FLOOKUP env.var_types name = SOME ty ==> cenv.ce_var_type name = SOME ty) /\
  stmt_state_rel H ctx func cenv cx es t /\
  place_ptr_rel cenv cx t (PlaceR (MemoryPlace id path)) w loc (Type (TupleT tys)) /\
  lookup_scopes id es.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL v /\
  evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
  evaluate_type (get_tenv cx) ty = SOME (EL (Num n) tvs) /\
  0 <= n /\ Num n < LENGTH tvs ==>
  extend_place cx (PlaceR (MemoryPlace id path)) (ValueSubscript (IntV n)) es =
    (INL (PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV n)]))),es) /\
  place_readable cx es (PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV n)]))) /\
  place_ptr_rel cenv cx t (PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV n)])))
    (w + n2w (SUM (TAKE (Num n) (MAP type_memory_size tvs)))) loc (Type ty)
Proof
  strip_tac >> drule_all place_ptr_rel_memory_current_typed >> strip_tac >>
  `?vs. v = ArrayV (TupleV vs) /\ LENGTH vs = LENGTH tvs` by
    (Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
     rename1 `ArrayV a` >> Cases_on `a` >>
     gvs[vyperTypingTheory.value_has_type_def, vyperTypingTheory.values_have_types_length]) >>
  `evaluate_subscripts (TupleTV tvs) (ArrayV (TupleV vs)) [ValueSubscript (IntV n)] =
     INL (EL (Num n) vs)` by
    simp[evaluate_subscripts_def, vyperValueOperationTheory.array_index_def, oEL_THM] >>
  `extend_place cx (PlaceR (MemoryPlace id path)) (ValueSubscript (IntV n)) es =
     (INL (PlaceR (MemoryPlace id (path ++ [ValueSubscript (IntV n)]))),es)` by
    (drule_all extend_place_memory_live_result >> simp[]) >>
  simp[] >> conj_tac
  >- (drule_all extend_place_memory_live >> strip_tac >>
      drule_all targetSubscriptMemoryTheory.place_readable_memory_live >> simp[]) >>
  irule place_ptr_rel_memory_step >> simp[] >>
  qexistsl [`TupleTV tvs`, `TupleT tys`] >>
  simp[mem_step_offset_def, valueEncodingProofsTheory.type_memory_size_list_sum, MAP_TAKE]
QED

Theorem target_subscript_tuple_place_step_core[local]:
  env_consistent env cx es /\ state_well_typed es /\
  (!name ty. FLOOKUP env.var_types name = SOME ty ==> cenv.ce_var_type name = SOME ty) /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    EVERY (\(fname, fty, sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  stmt_state_rel H ctx func cenv cx es t /\
  place_ptr_rel cenv cx t pv w loc (Type (TupleT tys)) /\
  well_formed_vtype (get_tenv cx) (Type (TupleT tys)) /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id es.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v) /\
  0 <= n /\ Num n < LENGTH tys ==>
  ?pv'. extend_place cx pv (ValueSubscript (IntV n)) es = (INL pv',es) /\
        place_readable cx es pv' /\
        place_ptr_rel cenv cx t pv'
          (w + n2w (SUM (TAKE (Num n)
            (MAP (elem_size_in_location cenv (case loc of SOME l => l | NONE => LocMemory)) tys))))
          loc (Type (EL (Num n) tys))
Proof
  strip_tac >>
  `?tv. evaluate_type (get_tenv cx) (TupleT tys) = SOME tv` by
    fs[well_formed_vtype_def, well_formed_type_def, optionTheory.IS_SOME_EXISTS] >>
  drule_all vyperTypeValuesTheory.evaluate_type_tuple_member >> strip_tac >> gvs[] >>
  drule vyperTypeValuesTheory.evaluate_type_TupleT_cases >> strip_tac >> gvs[] >>
  drule_all target_subscript_tuple_sizes >> strip_tac >>
  `(?tr. pv = PlaceR (StoragePlace tr w (TupleTV tvs)) /\ loc = SOME (slot_loc tr)) \/
   (?id path. pv = PlaceR (MemoryPlace id path) /\ loc = SOME LocMemory)` by
    (Cases_on `pv` >> fs[place_ptr_rel_def] >>
     rename1 `PlaceR pl` >> Cases_on `pl` >> fs[place_ptr_rel_def])
  >- (gvs[] >> simp[extend_place_def, extend_storage_place_def, check_def,
           vyperStateTheory.assert_def, ignore_bind_def,
           bind_def, lift_option_type_def, return_def, oEL_THM,
           place_readable_def, place_ptr_rel_def, tuple_prefix_slot_size_sum, MAP_TAKE]) >>
  gvs[] >> drule_all target_subscript_tuple_memory_step >> strip_tac >> simp[]
QED

Theorem target_subscript_tuple_place_step:
  expr_sim_inv cenv cx env es /\ stmt_state_rel H ctx func cenv cx es t /\
  place_ptr_rel cenv cx t pv w loc (Type (TupleT tys)) /\
  well_formed_vtype (get_tenv cx) (Type (TupleT tys)) /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id es.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v) /\
  0 <= n /\ Num n < LENGTH tys ==>
  ?pv'. extend_place cx pv (ValueSubscript (IntV n)) es = (INL pv',es) /\
        place_readable cx es pv' /\
        place_ptr_rel cenv cx t pv'
          (w + n2w (SUM (TAKE (Num n)
            (MAP (elem_size_in_location cenv (case loc of SOME l => l | NONE => LocMemory)) tys))))
          loc (Type (EL (Num n) tys))
Proof
  strip_tac >> irule target_subscript_tuple_place_step_core >>
  fs[expr_sim_inv_def] >> metis_tac[]
QED

Theorem target_subscript_tuple_place_step_mods:
  expr_sim_inv_mods mods cenv cx env es /\ stmt_state_rel H ctx func cenv cx es t /\
  place_ptr_rel cenv cx t pv w loc (Type (TupleT tys)) /\
  well_formed_vtype (get_tenv cx) (Type (TupleT tys)) /\
  (!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id es.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v) /\
  0 <= n /\ Num n < LENGTH tys ==>
  ?pv'. extend_place cx pv (ValueSubscript (IntV n)) es = (INL pv',es) /\
        place_readable cx es pv' /\
        place_ptr_rel cenv cx t pv'
          (w + n2w (SUM (TAKE (Num n)
            (MAP (elem_size_in_location cenv (case loc of SOME l => l | NONE => LocMemory)) tys))))
          loc (Type (EL (Num n) tys))
Proof
  strip_tac >> irule target_subscript_tuple_place_step_core >>
  fs[expr_sim_inv_mods_def] >> metis_tac[]
QED

Theorem target_subscript_tuple_base_live[local]:
  target_pre cenv cx env bt es /\ type_place_target env bt = SOME bvt /\
  gas_marked_exec F (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL (PlaceR (MemoryPlace id path))) mid (OK t) ==>
  ?entry v. lookup_scopes id mid.scopes = SOME entry /\
            evaluate_subscripts entry.type entry.value path = INL v
Proof
  strip_tac >> drule target_subscript_marked_base_source >>
  disch_then (qspec_then `[]` (assume_tac o SIMP_RULE std_ss [APPEND_NIL])) >>
  drule stmtSimForArrayFrameTheory.eval_base_place_memory_root >>
  rewrite_tac[place_access_target_root] >> strip_tac >>
  `target_pre cenv cx env bt (es with gas_obs := gas_explicit left s0.vs_gas_readings)` by simp[] >>
  drule_all local_base_place_live >> simp[]
QED

Theorem target_subscript_tuple_outcome[local]:
  target_pre cenv cx env bt es /\
  type_place_target env bt = SOME (Type (TupleT tys)) /\
  subscript_vtype (Type (TupleT tys)) e = SOME vt /\
  compile_tuple_subscript (FST rb)
    (SUM (TAKE (literal_int_index e)
      (MAP (elem_size_in_location cenv (case FST (SND rb) of SOME l => l | NONE => LocMemory)) tys)))
    sm = (dst,sb) /\
  op = (dst,FST (SND rb),OPTION_MAP ValPT (oEL (literal_int_index e) tys)) /\
  ci_mono sa sm /\ fn_has_code sm sb func /\ local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv (Type (TupleT tys)) rb t) /\
  valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace /\
  gas_marked_exec F (ctx,func) (eval_base_place cx bt)
    (es,s0) left (INL pv) mid (OK t) /\
  t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)))
    (mid with gas_obs := [],t)
    (\H res ee u. ?pv'. res = INL pv' /\
      target_post H ctx func cenv cx es sa sb s0 ee pv' vt op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >> drule target_subscript_tuple_literal >>
  disch_then (qspec_then `cx` strip_assume_tac) >>
  qabbrev_tac `m = mid with gas_obs := []` >>
  `expr_sim_inv cenv cx env m` by
    (qunabbrev_tac `m` >> drule_all target_subscript_marked_base_inv >> simp[]) >>
  drule_all target_subscript_pre_result_well_formed >> strip_tac >>
  `!id path. pv = PlaceR (MemoryPlace id path) ==>
     ?entry v. lookup_scopes id m.scopes = SOME entry /\
               evaluate_subscripts entry.type entry.value path = INL v` by
    (rpt strip_tac >> gvs[Abbr `m`] >> drule_all target_subscript_tuple_base_live >> simp[]) >>
  `!H. valid_horizon cx st0 H m.storage_trace ==>
    target_post H ctx func cenv cx es sa sm s0 m pv (Type (TupleT tys)) rb t` by
    fs[Abbr `m`] >>
  `target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
     es sa sm s0 m pv (Type (TupleT tys)) rb t` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (drule_then ACCEPT_TAC)) >>
  qpat_x_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [target_post_def]) >>
  drule_all target_subscript_tuple_place_step >> strip_tac >>
  `sa.cs_next_var <= sm.cs_next_var` by fs[ci_mono_def] >>
  `~t.vs_halted` by (drule target_subscript_marked_base_nonhalted >> simp[]) >>
  gvs[compile_tuple_subscript_def, oEL_THM, value_type_place_def] >>
  drule_all target_attr_add_path >> disch_then (qx_choose_then `u` strip_assume_tac) >>
  `!gs. bind (bind (eval_expr cx e) (read_result cx))
      (\key. extend_place cx pv (ValueSubscript key)) (m with gas_obs := gs) =
    (INL pv',m with gas_obs := gs)` by simp[bind_def, target_subscript_extend_gas_obs] >>
  simp[gas_outcome_def] >> qexists `[]` >> disj2_tac >> disj1_tac >>
  rewrite_tac[gas_summary_at_def] >> qexistsl [`INL pv'`, `m`, `OK u`] >>
  fs[gas_marked_exec_def, target_subscript_post_gas_obs, value_type_place_def]
QED

Theorem target_subscript_tuple_code[local]:
  compile_tuple_subscript arg off sm = (dst,sb) /\
  ci_mono sa sm /\ fn_has_code sa sb func ==> fn_has_code sm sb func
Proof
  rw[compile_tuple_subscript_def] >>
  `ci_mono sm sb` by metis_tac[ci_mono_emit_op, pairTheory.SND] >>
  fs[ci_mono_def] >> drule_all fn_has_code_split >> simp[]
QED

(* An element of an array or a mapping, with no local ancestor pop:
   the base's fragment, the index's (lower_value),
   then, by the base's place type, the slot of the key
   (compile_mapping_subscript, with compile_keccak256_key for a bytes or
   string key) or the bounds check and the element's pointer
   (compile_array_subscript).  What it takes:
   - the index runs after the base, so the base's target_post must survive
     its fragment: place_ptr_rel does (place_ptr_rel_vars_frame: the local
     pointers and the base's operand are not fresh at the index's start);
     place_readable does too, as without a pop the index leaves the source
     locals as they were (a call restores the caller's scopes);
   - for a storage root, capacity-based provenance keeps the captured
     region valid even when an index shrinks an ancestor.  The final
     source invariant supplies storage readiness, so the header the
     bounds check loads is one stmt_state_rel relates;
   - the bounds check: a source RuntimeError for an index out of range
     (evaluate_subscripts array_index for a local's place,
     resolve_array_element's checks for a storage one) against
     compile_array_subscript's ASSERT, which aborts, and an index in range
     against the length the loader reads (an MLOAD at the base's pointer,
     an SLOAD or TLOAD at its slot);
   - the mapping slot: compile_mapping_subscript's SHA3 over the slot and
     key words in a fresh 64-byte buffer against hashmap_slot slot
     (encode_hashmap_key kt kv).
   Given those, the element's place is at the base's pointer plus the
   element's offset (mem_step_offset) for a local, and at the element's
   slot for storage. *)
Theorem target_subscript_shared_case:
  !nocalls ctx func cenv cx bt e.
    target_case nocalls ctx func cenv cx bt /\
    ((?s pv s1. eval_base_place cx bt s = (INL pv, s1)) ==>
     expr_sim_case nocalls ctx func cenv cx e /\
     expr_vv_case nocalls ctx func cenv cx e) /\
    (!id. target_root bt = NameTarget id ==>
          ~supported_target_exists (\x. ?ty t. x = Pop ty t)
             (SubscriptTarget bt e)) ==>
    target_case nocalls ctx func cenv cx (SubscriptTarget bt e)
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[target_case_def, target_sim_def] >> rpt strip_tac >>
  `target_pre cenv cx env bt es` by metis_tac[target_pre_sub] >>
  `gas_admissible (eval_base_place cx bt) target_res_ok es` by
    metis_tac[target_subscript_base_admissible] >>
  `?bvt. type_place_target env bt = SOME bvt /\
          subscript_vtype bvt e = SOME vt` by
    fs[type_place_target_SubscriptTarget] >>
  drule target_subscript_compile_decompose >>
  disch_then (qx_choosel_then [`rb`, `sm`] (map_every assume_tac o CONJUNCTS)) >>
  `ci_mono sa sm /\ fn_has_code sa sm func` by
    (drule_all target_subscript_base_code >> simp[]) >>
  `gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_base_place cx bt) (es,s0)
    (\H res ee t. ?pv. res = INL pv /\
      target_post H ctx func cenv cx es sa sm s0 ee pv bvt rb t /\
      t.vs_current_bb = sm.cs_current_bb /\
      t.vs_inst_idx = LENGTH sm.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)` by
    (qpat_x_assum `target_case _ _ _ _ _ _` mp_tac >>
     simp[target_case_def, target_sim_def] >>
     disch_then (qspecl_then [`env`, `es`] mp_tac) >>
     impl_tac >- fs[int_calls_expr_def] >>
     disch_then irule >> simp[]) >>
  irule (Q.INST [`keep_halt` |-> `T`] target_subscript_bind_outcome_halt |> SRULE []) >>
  qexists `\H pv ee t. target_post H ctx func cenv cx es sa sm s0 ee pv bvt rb t /\
    t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts` >>
  reverse conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[target_subscript_index_frame]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  `t.vs_current_bb = sm.cs_current_bb /\
   t.vs_inst_idx = LENGTH sm.cs_current_insts` by
    (qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       drule >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t /\
     stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       metis_tac[target_subscript_base_valid_prefix] >>
     conj_tac
     >- (qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
           drule >> simp[]) >>
     qpat_x_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       drule >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `SND (SND rb) = SOME (value_type_place bvt)` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (drule_then (strip_assume_tac o REWRITE_RULE [target_post_def])) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `(?ix sn. _) \/ _` strip_assume_tac
  >- (`!ts. bvt <> Type (TupleT ts)` by (rpt strip_tac >> gvs[value_type_place_def]) >>
      drule_all target_subscript_compile_intervals >> strip_tac >>
      `fn_has_code sm sn func /\ fn_has_code sn sb func` by
        (drule_all target_subscript_interval_code >> simp[]) >>
      irule target_subscript_continuation >>
      rpt conj_tac >- fs[] >- fs[] >>
      qexistsl [`bt`, `bvt`, `env`, `ix`, `left`, `nocalls`, `rb`, `sm`, `sn`] >>
      simp[] >> first_assum ACCEPT_TAC)
  >- (`ci_mono sm sb` by metis_tac[ci_mono_compile_mapping_subscript, pairTheory.SND] >>
      `fn_has_code sm sb func` by (fs[ci_mono_def] >> drule_all fn_has_code_split >> simp[]) >>
      drule_all_then ACCEPT_TAC target_subscript_literal_mapping_outcome) >>
  `bvt = Type (TupleT tys)` by (Cases_on `bvt` >> fs[value_type_place_def]) >>
  gvs[] >>
  drule_all target_subscript_tuple_code >> strip_tac >>
  irule target_subscript_tuple_outcome >> simp[] >>
  qexistsl [`bt`, `env`, `left`, `rb`, `sm`, `tys`] >> simp[]
QED

(* A pop in a local target's index (x[len(y.pop()) - 1] = v): the index
   leaves the base's place live (local_subscript_index_live), so the
   local's memory still holds it. *)
Theorem target_subscript_local_pop_case:
  !nocalls ctx func cenv cx bt e id.
    target_case nocalls ctx func cenv cx bt /\
    ((?s pv s1. eval_base_place cx bt s = (INL pv, s1)) ==>
     expr_sim_case nocalls ctx func cenv cx e /\
     expr_vv_case nocalls ctx func cenv cx e) /\
    target_root bt = NameTarget id /\
    supported_target_exists (\x. ?ty t. x = Pop ty t) (SubscriptTarget bt e) ==>
    target_case nocalls ctx func cenv cx (SubscriptTarget bt e)
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[target_case_def, target_sim_def] >> rpt strip_tac >>
  `target_pre cenv cx env bt es` by metis_tac[target_pre_sub] >>
  `gas_admissible (eval_base_place cx bt) target_res_ok es` by
    metis_tac[target_subscript_base_admissible] >>
  `?bvt. type_place_target env bt = SOME bvt /\
          subscript_vtype bvt e = SOME vt` by
    fs[type_place_target_SubscriptTarget] >>
  drule target_subscript_compile_decompose >>
  disch_then (qx_choosel_then [`rb`, `sm`] (map_every assume_tac o CONJUNCTS)) >>
  `ci_mono sa sm /\ fn_has_code sa sm func` by
    (drule_all target_subscript_base_code >> simp[]) >>
  `gas_outcome F (cx_tops cx) (ctx,func) cx st0 (eval_base_place cx bt) (es,s0)
    (\H res ee t. ?pv. res = INL pv /\
      target_post H ctx func cenv cx es sa sm s0 ee pv bvt rb t /\
      t.vs_current_bb = sm.cs_current_bb /\
      t.vs_inst_idx = LENGTH sm.cs_current_insts)
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)` by
    (qpat_x_assum `target_case _ _ _ _ _ _` mp_tac >>
     simp[target_case_def, target_sim_def] >>
     disch_then (qspecl_then [`env`, `es`] mp_tac) >>
     impl_tac >- fs[int_calls_expr_def] >>
     disch_then irule >> simp[]) >>
  irule (Q.INST [`keep_halt` |-> `T`] target_subscript_bind_outcome_halt |> SRULE []) >>
  qexists `\H pv ee t. target_post H ctx func cenv cx es sa sm s0 ee pv bvt rb t /\
    t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts` >>
  reverse conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
  >- (rewrite_tac[gas_outcome_def] >> qexists `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >> simp[target_subscript_index_frame]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  `t.vs_current_bb = sm.cs_current_bb /\
   t.vs_inst_idx = LENGTH sm.cs_current_insts` by
    (qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       drule >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t /\
     stmt_state_rel H ctx func cenv cx es s0` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       metis_tac[target_subscript_base_valid_prefix] >>
     conj_tac
     >- (qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
           drule >> simp[]) >>
     qpat_x_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       drule >> simp[]) >>
  `?ty. bvt = Type ty` by
    (fs[target_pre_def] >> metis_tac[local_target_place_type]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     target_post H ctx func cenv cx es sa sm s0 (mid with gas_obs := []) pv bvt rb t` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `SND (SND rb) = SOME (ValPT ty)` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (drule_then (strip_assume_tac o REWRITE_RULE [target_post_def])) >>
     fs[value_type_place_def]) >>
  qpat_x_assum `(?ix sn. _) \/ _` strip_assume_tac
  >- (`!ts. bvt <> Type (TupleT ts)` by (rpt strip_tac >> gvs[]) >>
      drule_all target_subscript_compile_intervals >> strip_tac >>
      `fn_has_code sm sn func /\ fn_has_code sn sb func` by
        (drule_all target_subscript_interval_code >> simp[]) >>
      irule target_subscript_local_pop_continuation >>
      rpt conj_tac >- fs[] >- fs[] >>
      qexistsl [`bt`, `bvt`, `env`, `id`, `ix`, `left`, `nocalls`, `rb`, `sm`, `sn`] >>
      simp[] >> first_assum ACCEPT_TAC)
  >- fs[] >>
  gvs[] >>
  drule_all target_subscript_tuple_code >> strip_tac >>
  irule target_subscript_tuple_outcome >> simp[] >>
  qexistsl [`bt`, `env`, `left`, `rb`, `sm`, `tys`] >> simp[]
QED
