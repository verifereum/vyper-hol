(* Compose the linked operand cut with Send's observation-free CALL/ASSERT tail. *)
Theory bodyFullSendSuffix
Ancestors
  bodyFullSendPost bodyFullTargetDefs[qualified]
  gasOutcomeFull gasOutcomeFullBindMods
  exprSimWordArgs exprSimSend exprSimDefs bodyPtrDefs loweringPosts
  exprSimMemDefs callStepPtr wordArgsPtr compileEnv vyperAST vyperInterpreter
  vyperStorageFootprint vyperState ptrDiscipline

Theorem send_tail_expr_outcome_linked:
  emit_op CALL [gas; addr; value; args_buf; Lit 0w; ret_buf; Lit 0w] sm = (success,s3) /\
  emit_void ASSERT [success] s3 = ((),sb) /\ fn_has_code sm sb fn /\
  fn_inst_ids_distinct fn /\ alloca_history fn s /\
  ghost_sites_placed ctx G s /\
  local_ptrs_reserved cenv sm /\ sa.cs_next_var <= sm.cs_next_var /\
  sa.cs_next_id <= sm.cs_next_id /\ local_ptrs_reserved cenv sa /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    stmt_state_rel H ctx fn cenv cx es1 s /\
    storage_well_formed_on cx es1 (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es1 G tn s /\
    stmt_state_rel H ctx fn cenv cx es s0) /\
  valid_horizon cx st0 (storage_trace_horizon es1.storage_trace) es1.storage_trace /\
  wb_frame cenv es es1 sa s0 s /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\ s0.vs_alloca_next <= s.vs_alloca_next /\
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
  LENGTH gas_vs = (if has_gas then 1 else 0) /\ es1.gas_obs = [] ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,fn,PG) cenv.ce_modules cx st0
    (bind (eval_send cx has_gas (to_v::amount_v::gas_vs)) (read_result cx))
    (es1,s,G,tn)
    (\H res ee G' tn' z. ?v. res = INL v /\
      expr_post H ctx fn cenv cx (Call NoneT (Send has_gas) args dflt)
        es sa sb s0 ee v (Lit 0w) z /\
      expr_store_bound cx NoneT v (Lit 0w) z /\
      z.vs_current_bb = sb.cs_current_bb /\ z.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history fn z /\ (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
      ghost_sites_placed ctx G' z /\
      s0.vs_alloca_next <= z.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx ee G' tn' z /\
      ptr_val_ok cx NoneT v (Lit 0w) G' tn' z /\
      (~is_word_type NoneT ==> ptr_buf_ok cenv (Call NoneT (Send has_gas) args dflt) (Lit 0w) G' z) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
      ctor_immutable_kept lo [] cenv cx s tn z tn')
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  strip_tac >>
  qabbrev_tac `e = Call NoneT (Send has_gas) args dflt` >>
  `expr_has_effect e /\ post_value_type cenv e = expr_type e /\ expr_type e = NoneT` by
    simp[Abbr `e`,expr_has_effect_thm,expr_type_def] >>
  mp_tac (Q.INST [`e` |-> `e`, `void` |-> `()`]
    (DISCH_ALL (Q.SPEC `cenv.ce_modules`
      (MATCH_MP bodyFullTargetDefsTheory.gas_outcome_full_mods_change_modules
        (UNDISCH (REWRITE_RULE [ETA_AX,gas_outcome_full_singleton_def]
          send_tail_outcome_full)))))) >>
  impl_tac >- simp[] >>
  strip_tac >>
  irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
  simp[expr_store_bound_none,ptr_val_ok_none] >>
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[] >> conj_tac
  >- (strip_tac >> irule ptr_buf_ok_zero_type >>
      simp[Abbr `e`,send_none_buffer_size]) >>
  `MAP finite_map$FDOM es.scopes = MAP finite_map$FDOM es1.scopes` by
    fs[wb_frame_def,locals_kept_def] >>
  irule (INST_TYPE [beta |-> ``:256``] ghost_kept_at_wb_trans) >> simp[] >> conj_tac
  >- (map_every qexists [`storage_trace_horizon es1.storage_trace`,`ctx`,`cx`,`fn`] >>
      qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
        (qspec_then `storage_trace_horizon es1.storage_trace` mp_tac) >> simp[]) >>
  map_every qexists [`G`,`es1`,`es1`,`s`,`sm`,`tn`] >> simp[]
QED
