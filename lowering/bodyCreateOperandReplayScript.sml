Theory bodyCreateOperandReplay
Ancestors
  bodyFullPostsMods bodyFullPredsMods exprSimHypsDefs exprSimDefs
  gasContext vyperTypeEvalSoundness vyperTypeInvariants vyperExprNoControl
  gasOutcomeFullBindMods gasExemptCertMods vyperStorageTrace loweringHalt
  vyperInterpreter exprLowering vyperState vyperTypeExprSoundness
  vyperStorageFootprint bodySimStmtFacts exprBodyPreProps bodyFullPreds
  loweringPosts bodyMemoryDefs fragGasOriginPtrExec bodyFullIfExpReach
  fragExec exprSimSource gasOutcomeFull vyperTypeExprResult exprLoweringProps

Theorem expr_body_pre_mods_gas_admissible:
  expr_body_pre_mods mods cenv cx env e es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >> Cases_on `res` >> gvs[expr_res_ok_def] >>
  rename1 `INR exc` >>
  drule_at (Pat `bind _ _ _ = _`)
    (REWRITE_RULE [ETA_THM] eval_expr_read_type_sound) >>
  disch_then (qspec_then `env` mp_tac) >>
  impl_tac >- gvs[expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  strip_tac >>
  `no_control_exc exc` by
    (qpat_x_assum `bind _ _ _ = _` mp_tac >>
     simp[NoAsms, bind_def, AllCaseEqs()] >> strip_tac >>
     metis_tac[CONJUNCT1 eval_expr_no_control, read_result_no_control]) >>
  Cases_on `exc` >> gvs[no_control_exc_def, no_type_error_result_def] >>
  rename1 `Error err` >> Cases_on `err` >> gvs[]
QED

Theorem create_bind_operand_mods:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee G1 tn1 t. ?v. res = INL v /\ C H v ee G1 tn1 t)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z)) /\
  (!v. storage_trace_frame (next v)) /\
  (!marks v ee G1 tn1 t.
    (!tail. bind (eval_expr cx e) (read_result cx)
       (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
       (INL v, ee with gas_obs := tail)) /\
    storage_trace_domain cx st0 ee.storage_trace /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       C H v ee G1 tn1 t) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
         (s,G,tn) marks (OK t,G1,tn1)) ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
      (next v) (ee,t,G1,tn1) Q
      (\H (res:value + exception) ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
         (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z))) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (bind (eval_expr cx e) (read_result cx)) next) (es,s,G,tn) Q
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !z. r = Halt z ==> allocas_below_fmp z))
Proof
  strip_tac >> irule gas_outcome_full_mods_bind_all_path >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  simp[] >> qexists `\H res ee G1 tn1 t. ?v. res = INL v /\ C H v ee G1 tn1 t` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >> goal_assum (drule_at Any) >>
      simp[] >> rpt strip_tac >> Cases_on `res` >> fs[expr_exit_def] >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace`
    by fs[storage_trace_domain_def] >>
  Cases_on `res` >> fs[] >> metis_tac[]
QED

Theorem create_operand_replay_facts_mods:
  body_const_cells_agree mods cx env es /\ contract_inv mods exps ctx cenv cx /\
  MEM func ctx.ctx_functions /\ expr_body_pre_mods mods cenv cx env e es /\
  lower_value compile_expr cenv (expr_type e) e sa = (op,sb) /\
  return_buf_frame d cenv sa s /\
  (!fn i z. frag_reachable ctx func s fn i z ==> dalloca_fmp_headroom i z) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!tail. bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
    (INL v,ee with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) marks (OK t,G1,tn1)) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    expr_post H ctx func cenv cx e es sa sb s ee v op t /\
    s.vs_alloca_next <= t.vs_alloca_next) ==>
  ~t.vs_halted /\ return_buf_frame d cenv sb t /\
  (!fn i z. frag_reachable ctx func t fn i z ==> dalloca_fmp_headroom i z) /\
  body_const_cells_agree mods cx env ee /\
  expr_sim_inv_mods mods cenv cx env ee /\ expr_result_typed env e (Value v) /\
  (?a tv b a' v' b'. eval_expr cx e a = (INL tv,b) /\
                      read_result cx tv a' = (INL v',b')) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
       valid_horizon cx st0 H es.storage_trace)
Proof
  strip_tac >>
  qpat_assum `!tail. _ = _` (qspec_then `[]` (assume_tac o SIMP_RULE std_ss [listTheory.APPEND_NIL])) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace`
    by fs[storage_trace_domain_def] >>
  qpat_assum `!H. _ ==> gas_origin_ptr_path F _ _ _ _` (drule_then assume_tac) >>
  qpat_assum `!H. _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  conj_tac
  >- (drule gas_origin_ptr_path_exec >> simp[exit_result_def]) >>
  conj_tac
  >- (irule return_buf_frame_frame >>
      qpat_assum `return_buf_frame d cenv sa s` (irule_at Any) >>
      fs[expr_post_def] >>
      metis_tac[ci_mono_lower_value_compile_expr,ci_mono_def,pairTheory.SND]) >>
  conj_tac
  >- (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0`
        by metis_tac[body_inv_no_phi_mods] >>
      rpt strip_tac >> drule_all gas_origin_ptr_path_dalloca_fmp_headroom >> simp[]) >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  conj_tac
  >- (`body_const_cells_agree mods cx env (ee with gas_obs := [])` suffices_by simp[] >>
      irule body_const_cells_agree_expr_read >>
      goal_assum (drule_at Any) >> simp[] >>
      qexists `es with gas_obs := gas_explicit marks s.vs_gas_readings` >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e
      (es with gas_obs := gas_explicit marks s.vs_gas_readings)` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ _ _` mp_tac >>
     simp[NoAsms, expr_body_pre_mods_def,expr_sim_inv_mods_def] >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) >> strip_tac >>
  conj_tac
  >- (qpat_x_assum `expr_sim_inv_mods _ _ _ _ (ee with gas_obs := [])` mp_tac >>
      simp[NoAsms,expr_sim_inv_mods_def] >> strip_tac >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `!x. INL v = INL x ==> _` (qspec_then `v` mp_tac) >>
      simp[NoAsms,expr_result_typed_def,expr_runtime_typed_def,value_runtime_typed_def,
           value_result_typed_def]) >>
  conj_tac
  >- (drule (REWRITE_RULE [ETA_THM] eval_expr_read_INL) >> metis_tac[]) >>
  `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  drule_all storage_trace_frame_prefix >> simp[] >> metis_tac[valid_horizon_append]
QED
