(* The joint send suffix preserves the caller's frame and allocation history. *)
Theory bodyFullSendPost
Ancestors
  bodyFullSendTail bodyFullShared allocaHistory sendSourceFrame
  gasOutcomeFullCompose gasOutcomeFull staticWriteExit fragGasOriginPtr fragGasEmitCtrl
  exprSendPtr exprSimSend bodyPtrDefs exprLoweringProps loweringPosts
  loweringStateRelDefs localPtrsProps compileEnv venomMemProofs ghostPcTransportPtr
  venomExecProofs venomExecSemantics venomState venomInst list
  ptrDiscipline gasOriginGhostSitePlacement ghostSitePlacement
  bodyFullHashKeccakFixed[qualified,ignore_grammar]

Theorem send_tail_path_full[local]:
  expr_has_effect e /\
  emit_op CALL [gas; addr; value; args_buf; Lit 0w; ret_buf; Lit 0w] sm = (success,s3) /\
  emit_void ASSERT [success] s3 = (void,sb) /\ fn_has_code sm sb fn /\
  fn_inst_ids_distinct fn /\ alloca_history fn s /\
  ghost_sites_placed ctx G s /\
  local_ptrs_reserved cenv sm /\ sa.cs_next_var <= sm.cs_next_var /\
  (!H. valid_horizon cx st0 H es'.storage_trace ==>
     stmt_state_rel H ctx fn cenv cx es1 s /\
     storage_well_formed_on cx es' (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx es1 G tn s) /\
  wb_frame cenv es es1 sa s0 s /\
  (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
  (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
  ~s.vs_halted /\
  s.vs_current_bb = sm.cs_current_bb /\ s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  outcomes_accounts_typed es1.outcomes /\ accounts_runtime_well_typed es1.accounts /\
  op_taint tn args_buf = {} /\ op_taint tn ret_buf = {} /\
  op_taint tn gas = {} /\ op_taint tn addr = {} /\ op_taint tn value = {} /\
  eval_operand args_buf s = SOME arg_off /\ eval_operand ret_buf s = SOME ret_off /\
  eval_operand gas s = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr s = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand value s = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  (do tv <- eval_send cx has_gas (to_v::amount_v::gas_vs);
      read_result cx tv od) es1 = (res,es') /\
  post_value_type cenv e = expr_type e /\ expr_type e = NoneT ==>
  ?G' tn' r. !H. valid_horizon cx st0 H es'.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (r,G',tn') /\
    ((?z. r = OK z /\ res = INL NoneV /\
      expr_post H ctx fn cenv cx e es sa sb s0 es' NoneV (Lit 0w) z /\
      ghost_inv_at (DF H) lo d cenv cx es' G' tn' z /\
      ghost_kept_at lo cenv es1 sm G tn s G' tn' /\
      ctor_immutable_kept lo [] cenv cx s tn z tn' /\
      z.vs_current_bb = sb.cs_current_bb /\ z.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history fn z /\ z.vs_alloca_next = s.vs_alloca_next /\
      ghost_sites_placed ctx G' z /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp z)) \/
     (exit_result r /\ expr_exit res r /\ halt_exit H cx es' res r /\
      create_size_exit_ok ctx res r /\
      static_write_result_ok ctx res r /\
      static_write_request_agreement H cx.txn.target ctx es'.requests r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s)))
Proof
  strip_tac >>
  reverse (Cases_on `?H0. valid_horizon cx st0 H0 es'.storage_trace`)
  >- (qexistsl_tac [`G`,`tn`,`ARB`] >> metis_tac[]) >>
  pop_assum (qx_choose_then `H0` assume_tac) >>
  drule_all call_assert_code_lookup >> strip_tac >>
  drule_all send_tail_shape >> strip_tac >>
  `~not_fresh_at sm out /\ ~not_fresh_at sa out` by
    (gvs[not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  qabbrev_tac `inst = mk_inst sm.cs_next_id CALL
    [gas; addr; value; args_buf; Lit 0w; ret_buf; Lit 0w] [out]` >>
  `inst.inst_opcode = CALL /\ inst.inst_outputs = [out] /\
   inst.inst_operands = [gas; addr; value; args_buf; Lit 0w; ret_buf; Lit 0w] /\
   get_instruction bb s.vs_inst_idx = SOME inst /\
   get_instruction bb (SUC s.vs_inst_idx) =
     SOME (mk_inst (sm.cs_next_id + 1) ASSERT [Var out] []) /\
   lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    simp[Abbr `inst`,mk_inst_def] >>
  `es'.scopes = es1.scopes /\ es'.immutables = es1.immutables` by
    (drule eval_send_read >> strip_tac >>
     drule vyperCallOutcomeFrameTheory.eval_send_preserves_non_accounts >> simp[]) >>
  `!H. valid_horizon cx st0 H es'.storage_trace ==>
    stmt_state_rel H ctx fn cenv cx es1 s /\ stor_taint_ok_at (DF H) tn s` by
    (rpt strip_tac >> res_tac >> fs[ghost_inv_at_def]) >>
  `allocas_from lo s` by
    (res_tac >> fs[ghost_inv_at_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (qpat_assum `!H. valid_horizon _ _ H es'.storage_trace ==>
      stmt_state_rel H ctx fn cenv cx es1 s /\ stor_taint_ok_at (DF H) tn s`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)) >>
  drule_all send_read_checked_tail_full_uniform >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`]
    (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 assume_tac strip_assume_tac) strip_assume_tac))
  >- suspend "halt" >>
  gvs[] >- suspend "normal" >> suspend "failed"
QED

Resume send_tail_path_full[halt]:
  qabbrev_tac `stop = Abort ExHalt_abort (halt_state (set_returndata [] s))` >>
  qexistsl_tac [`G`,`tn`,`stop`] >>
  qx_gen_tac `H` >> strip_tac >>
  `stmt_state_rel H ctx fn cenv cx es1 s` by metis_tac[] >>
  `MEM fn ctx.ctx_functions` by
    (drule stateRelProjTheory.stmt_state_rel_alloca_room >>
     simp[alloca_room_def] >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  conj_tac >- (res_tac >> fs[Abbr `stop`]) >>
  disj2_tac >>
  `create_size_exit_ok ctx res stop` by
    (simp[createSizeExitTheory.create_size_exit_ok_def,Abbr `stop`] >>
     rpt strip_tac >>
     `lookup_block (halt_state (set_returndata [] s)).vs_current_bb fn.fn_blocks =
       SOME bb /\
       get_instruction bb (halt_state (set_returndata [] s)).vs_inst_idx =
       SOME inst` by simp[halt_state_def,set_returndata_def] >>
     `inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2` by simp[] >>
     metis_tac[createSizeExitTheory.oversized_create_abort_non_create_cursor]) >>
  `!here reached.
     ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions)) /\
     static_write_abort_at ctx stop here reached ==>
     res = INR (Error (RuntimeError "write in static context")) /\
     inst_create_size_ok here reached /\ es' = es1 /\
     reached.vs_requests = s.vs_requests` by
    (qx_genl_tac [`here`,`reached`] >> strip_tac >>
     `here = inst /\ s.vs_call_ctx.cc_static /\
      reached.vs_requests = s.vs_requests /\
      (!op. eval_operand op reached = eval_operand op s)` by
        (irule static_write_abort_at_cursor >>
         qexistsl_tac [`bb`,`ctx`,`fn`] >> fs[Abbr `stop`]) >>
     qpat_x_assum `here = inst` SUBST_ALL_TAC >>
     `cx.txn.is_static` by
       (drule stateRelProjTheory.stmt_state_rel_state_rel >>
        disch_then (strip_assume_tac o
          REWRITE_RULE [call_ctx_rel_def] o MATCH_MP stateRelProjTheory.state_rel_call_ctx_rel) >>
        fs[]) >>
     `vw <> 0w` by
       (qpat_assum `static_write_abort_at ctx stop inst reached`
          (mp_tac o REWRITE_RULE [static_write_abort_at_def]) >>
        simp[static_write_instruction_def,eval_operands_def,eval_operand_def]) >>
     qpat_x_assum `(do tv <- eval_send _ _ _; _ od) es1 = _` mp_tac >>
     simp[vyperInterpreterTheory.eval_send_def,vyperInterpreterTheory.frame_call_value_def,
          vyperStateTheory.bind_def,
          vyperStateTheory.ignore_bind_def,vyperStateTheory.type_check_def,
          vyperStateTheory.check_def,vyperStateTheory.assert_def,
          vyperStateTheory.lift_option_type_def,vyperStateTheory.return_def,
          wordsTheory.w2n_eq_0,venomRunBoundedTheory.inst_create_size_ok_def]) >>
  `static_write_result_ok ctx res stop` by
    (simp[static_write_result_ok_def] >> rpt strip_tac >> res_tac >> simp[]) >>
  `static_write_request_agreement H cx.txn.target ctx es'.requests stop` by
    (simp[static_write_request_agreement_def] >> rpt strip_tac >>
     res_tac >> fs[stmt_state_rel_def,state_rel_def]) >>
  qpat_x_assum `res = _ \/ res = _` strip_assume_tac >>
  simp[Abbr `stop`,fragExecTheory.exit_result_def,exprSimDefsTheory.expr_exit_def,
       exprSimDefsTheory.halt_exit_def]
QED

Resume send_tail_path_full[failed]:
  qmatch_asmsub_abbrev_tac `step_inst_base inst s = OK u` >>
  qexistsl_tac [`step_prov PG G inst u`,`step_taint inst s u tn`,
    `Abort Revert_abort (revert_state
      (set_returndata [] (u with vs_inst_idx := SUC s.vs_inst_idx)))`] >>
  rpt strip_tac >> res_tac >>
  gvs[fragExecTheory.exit_result_def,exprSimDefsTheory.expr_exit_def,
       exprSimDefsTheory.halt_exit_def] >>
  simp[createSizeExitTheory.create_size_exit_ok_def]
QED

Resume send_tail_path_full[normal]:
  qmatch_asmsub_abbrev_tac `step_inst_base inst s = OK u` >>
  `stmt_state_rel H0 ctx fn cenv cx es1 s` by metis_tac[] >>
  drule_all send_call_runtime_frame_buffers >> strip_tac >>
  `?n. t.vs_memory = s.vs_memory ++ REPLICATE n 0w` by
    (fs[Abbr `u`, update_var_def] >> metis_tac[]) >>
  `ghost_kept_at lo cenv es1 sm G tn s (step_prov PG G inst u)
     (step_taint inst s u tn)` by
    (irule callStepPtrTheory.call_ghost_kept_at >> metis_tac[]) >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_alloca_next = s.vs_alloca_next /\
   u.vs_allocas = s.vs_allocas` by
    (simp[Abbr `u`,update_var_def] >>
     qpat_assum `t = _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `alloca_history fn (u with vs_inst_idx := SUC (SUC s.vs_inst_idx))` by
    suspend "history" >>
  qexistsl_tac [`step_prov PG G inst u`,`step_taint inst s u tn`,
    `OK (u with vs_inst_idx := SUC (SUC s.vs_inst_idx))`] >>
  qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> state_rel _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==>
    storage_well_formed_on _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `stmt_state_rel H ctx fn cenv cx es1 s` by metis_tac[] >>
  conj_tac >- simp[] >>
  qabbrev_tac `z = u with vs_inst_idx := SUC (SUC s.vs_inst_idx)` >>
  `expr_post H ctx fn cenv cx e es sa sb s0 es' NoneV (Lit 0w) z` by
    (simp[Abbr `z`,Abbr `u`] >> irule send_tail_none_post >> simp[] >>
     conj_tac >- (qexists_tac `sm` >> simp[]) >>
     qexistsl_tac [`es1`,`s`] >>
     simp[] >> conj_tac >- (qexists_tac `n` >> simp[]) >>
     qpat_assum `t.vs_memory = _` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp z` by
    (qpat_assum `expr_post H ctx fn cenv cx e es sa sb s0 es' NoneV (Lit 0w) z`
       (ACCEPT_TAC o MATCH_MP
         bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o
         CONJUNCT1 o REWRITE_RULE[expr_post_def])) >>
  `ghost_inv_at (DF H) lo d cenv cx es' (step_prov PG G inst u)
      (step_taint inst s u tn) z` by
    (`ghost_inv_at (DF H) lo d cenv cx es' (step_prov PG G inst u)
        (step_taint inst s u tn) u` by
       (irule send_call_ghost_inv_buffers_at >> simp[] >>
        fs[local_ptrs_reserved_def] >> metis_tac[]) >>
     simp[Abbr `z`,ghostPcTransportPtrTheory.ghost_inv_at_inst_idx]) >>
  `ghost_sites_placed ctx (step_prov PG G inst u) z` by
    (simp[Abbr `z`] >> irule ghost_sites_placed_step_base_no_alloca >>
     qpat_assum `step_inst_base inst s = OK u` (irule_at Any) >> simp[]) >>
  `ctor_immutable_kept lo [] cenv cx s tn z (step_taint inst s u tn)` by
    (`(step_taint inst s u tn).t_mem = tn.t_mem` by
       (irule callStepPtrTheory.call_zero_region_memory_taint >> metis_tac[]) >>
     simp[ctor_immutable_kept_def, Abbr `z`, valueEncodingProofsTheory.mem_bytes_at_append_zero]) >>
  qexists_tac `z` >> simp[] >> fs[Abbr `z`]
QED

Resume send_tail_path_full[history]:
  qmatch_asmsub_abbrev_tac `eval_operand (Var out) u = SOME 1w` >>
  `alloca_inv s` by fs[stmt_state_rel_def] >>
  `alloca_history fn (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qspecl_then [`fn`,`s`,`bb`,`inst`,`u`] mp_tac alloca_history_base_step >>
     simp[is_terminator_def]) >>
  `alloca_inv (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule alloca_inv_fields >> qexists_tac `s` >> simp[]) >>
  `eval_operand (Var out) (u with vs_inst_idx := SUC s.vs_inst_idx) = SOME 1w` by
    fs[eval_operand_def,lookup_var_def] >>
  `step_inst_base (mk_inst (sm.cs_next_id + 1) ASSERT [Var out] [])
     (u with vs_inst_idx := SUC s.vs_inst_idx) =
     OK (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (simp[mk_inst_def] >> drule step_assert_behavior >> simp[]) >>
  qspecl_then [`fn`,`u with vs_inst_idx := SUC s.vs_inst_idx`,`bb`,
    `mk_inst (sm.cs_next_id + 1) ASSERT [Var out] []`,
    `u with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac alloca_history_base_step >>
  simp[mk_inst_def,is_terminator_def]
QED

Finalise send_tail_path_full[local]

Theorem send_tail_outcome_full:
  expr_has_effect e /\
  emit_op CALL [gas; addr; value; args_buf; Lit 0w; ret_buf; Lit 0w] sm = (success,s3) /\
  emit_void ASSERT [success] s3 = (void,sb) /\ fn_has_code sm sb fn /\
  fn_inst_ids_distinct fn /\ alloca_history fn s /\
  ghost_sites_placed ctx G s /\
  local_ptrs_reserved cenv sm /\ sa.cs_next_var <= sm.cs_next_var /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    stmt_state_rel H ctx fn cenv cx es1 s /\
    storage_well_formed_on cx es1 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es1 G tn s) /\
  wb_frame cenv es es1 sa s0 s /\
  (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
  (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
  ~s.vs_halted /\
  s.vs_current_bb = sm.cs_current_bb /\ s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  outcomes_accounts_typed es1.outcomes /\ accounts_runtime_well_typed es1.accounts /\
  op_taint tn args_buf = {} /\ op_taint tn ret_buf = {} /\
  op_taint tn gas = {} /\ op_taint tn addr = {} /\ op_taint tn value = {} /\
  eval_operand args_buf s = SOME arg_off /\ eval_operand ret_buf s = SOME ret_off /\
  eval_operand gas s = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr s = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand value s = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  post_value_type cenv e = expr_type e /\ expr_type e = NoneT /\ es1.gas_obs = [] ==>
  gas_outcome_full F (DF,lo,explicit,ctx,fn,PG) tops cx st0
    (do tv <- eval_send cx has_gas (to_v::amount_v::gas_vs); read_result cx tv od)
    (es1,s,G,tn)
    (\H res ee G' tn' z. res = INL NoneV /\
      expr_post H ctx fn cenv cx e es sa sb s0 ee NoneV (Lit 0w) z /\
      ghost_inv_at (DF H) lo d cenv cx ee G' tn' z /\
      ghost_kept_at lo cenv es1 sm G tn s G' tn' /\
      ctor_immutable_kept lo [] cenv cx s tn z tn' /\
      z.vs_current_bb = sb.cs_current_bb /\ z.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history fn z /\ z.vs_alloca_next = s.vs_alloca_next /\
      ghost_sites_placed ctx G' z /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp z))
    (\H res ee gt r. exprSimDefs$expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  qabbrev_tac `src = do tv <- eval_send cx has_gas (to_v::amount_v::gas_vs);
                       read_result cx tv od` >>
  Cases_on `src es1` >> rename1 `src es1 = (res,ee)` >>
  `ee.gas_obs = es1.gas_obs /\
   !gs. src (es1 with gas_obs := gs) = (res,ee with gas_obs := gs)` by
    (fs[Abbr `src`,SF ETA_ss] >>
     qspec_then `read_result cx` mp_tac (GEN_ALL send_bind_gas_frame) >>
     simp[vyperStateTheory.read_result_def,vyperStateTheory.return_def,SF ETA_ss] >>
     disch_then drule >> simp[]) >>
  `ee with gas_obs := [] = ee` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  `(do tv <- eval_send cx has_gas (to_v::amount_v::gas_vs);
       read_result cx tv od) es1 = (res,ee)` by fs[Abbr `src`] >>
  reverse (Cases_on `storage_trace_domain cx st0 ee.storage_trace`)
  >- (irule gas_outcome_full_bad_nil >> fs[Abbr `src`]) >>
  `storage_trace_frame src` by
    (simp[Abbr `src`] >>
     irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[vyperStorageTraceTheory.storage_trace_frame_send,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx fn cenv cx es1 s /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es1 G tn s` by
    (qx_gen_tac `H` >> strip_tac >>
     `valid_horizon cx st0 H es1.storage_trace` by
       metis_tac[vyperStorageFootprintTheory.valid_horizon_frame] >>
     qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     conj_tac >- first_assum ACCEPT_TAC >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     drule eval_send_read >> strip_tac >>
     irule vyperFiniteStoragePreservationTheory.eval_send_preserves_storage_well_formed_on >>
     conj_tac >- fs[vyperStorageFootprintTheory.valid_horizon_def] >>
     qexistsl_tac [`has_gas`,`r`,`es1`,`to_v::amount_v::gas_vs`] >> simp[]) >>
  drule_all send_tail_path_full >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  irule gas_outcome_full_intro >>
  qexistsl_tac [`G'`,`ee`,`[]`,`r`,`res`,`tn'`] >>
  simp[gasSummaryTheory.gas_explicit_def] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED
