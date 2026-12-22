(* A selected internal callee returning one stack word. *)
Theory bodySelectedWordReturnMods
Ancestors
  stmtSimReturn bodyFullPostsMods gasOutcomeFullCompose gasOutcomeFullBindMods bodyFullShared stateRelProj
  exprSimWordArgs gasShadowStmtEnv stmtLowering exprLowering compileEnv
  emitHelper emitHelperProps exprLoweringProps loweringStateRelDefs
  stmtSimDefs gasShadowCompileStmtHelpers gasShadowState vyperTypeSystem
  loweringPosts bodyInvSplit fragGasOriginPtr ptrDiscipline venomState
  venomExecSemantics vyperState list rich_list pair fragExec bodyFullShadowBodyInv
  vyperInterpreter vyperStorageFootprint bodyPtrDefs gasOutcome gasContext gasExplicitSites
  gasOutcomeFullMods gasOutcomeFull exprSimDefs gasShadow gasShadowCompileBase
  bodySelectedForcedReturnMods
Libs
  monadsyntax

Theorem word_return_immutable_frame[local]:
  immutable_frame_mods func cenv cx ee s ==>
  immutable_frame_mods func cenv cx (ee with <|scopes := []; gas_obs := tail|>)
    (return_unlock_state cenv s)
Proof
  `(return_unlock_state cenv s).vs_memory = s.vs_memory /\
   (return_unlock_state cenv s).vs_data_section = s.vs_data_section /\
   (return_unlock_state cenv s).vs_allocas = s.vs_allocas /\
   (return_unlock_state cenv s).vs_alloca_next = s.vs_alloca_next` by
    (qabbrev_tac `info = cenv.ce_nonreentrant` >> PairCases_on `info` >>
     Cases_on `info0` >> Cases_on `info2` >> Cases_on `info3` >>
     gvs[return_unlock_state_def, tstore_def, sstore_def]) >>
  simp[immutable_frame_mods_def, immutables_rel_mods_def,
       immutable_alloca_sep_mods_def, immutables_rel_def,
       immutable_alloca_sep_def, immutable_decl_sep_def, local_region_def,
       lookup_scopes_def] >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!src tops. ALOOKUP _ src = SOME tops ==> _ /\ _`
    (drule_then strip_assume_tac) >>
  Cases_on `cenv.ce_is_ctor` >> fs[] >> metis_tac[]
QED

val selected_unlock_taint =
  ``!(H : (bool # bytes32 # type_value) list # num list) D lo ce cx tf tn d ee G s.
      dead_lo_ok_mods H D lo ce cx /\
      ((FST ce.ce_nonreentrant /\ ~SND (SND (SND ce.ce_nonreentrant))) ==>
       FST (SND (SND ce.ce_nonreentrant))) /\
      tf.t_stor = tn.t_stor /\ tf.t_trans SUBSET tn.t_trans /\
      tf.t_imm = tn.t_imm /\ tf.t_mem = tn.t_mem /\
      ghost_inv_at_mods D lo d ce cx ee G tn s ==>
      stor_taint_ok_at D tf (return_unlock_state ce s) /\
      (!i. i < lo /\ i IN tf.t_mem ==>
         imm_section_dead_mods ce (mem_bytes_at 0 lo (return_unlock_state ce s).vs_memory) i)``;

Theorem word_return_reached_suffix[local]:
  ^selected_unlock_taint /\
  cenv.ce_return_pc = SOME (PtrVar (Var rpc) slot_size) /\
  cenv.ce_returns_count = 1 /\
  ((FST cenv.ce_nonreentrant /\ ~SND (SND (SND cenv.ce_nonreentrant))) ==>
    ~cx.txn.is_static /\ FST (SND (SND cenv.ce_nonreentrant))) /\
  is_word_type ty /\ evaluate_type (get_tenv cx) ty = SOME tv /\
  IS_SOME (type_stmt env ty (Return (SOME e))) /\
  (!H. dead_lo_ok_mods H (DF H) lo cenv cx) /\
  compile_return_unlock cenv sm = ((),su) /\
  emit_inst RET [op; Var rpc] [] su = ((),sb) /\
  fn_has_code sm su func /\ fn_has_code su sb func /\
  ret_pc_ok cenv sa s0 /\
  storage_trace_domain cx st0 mid.storage_trace /\ ~t.vs_halted /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post_mods H ctx func cenv cx e es sa sm s0 mid v op t /\
    ghost_inv_at_mods (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (post_value_type cenv e) v op G1 tn1 t /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts) ==>
  gas_outcome_full_mods retaint (DF, lo, explicit, ctx, func, PG)
    cenv.ce_modules cx st0 (raise (ReturnException v)) (mid,t,G1,tn1) Q
    (\H res ee gt r.
      (!tail. stmt_exit_ptr
        (\v ee gt r. intret_q H func cenv cx tv v ee r /\
          !ir u. r = IntRet ir u ==>
            immutable_frame_mods func cenv cx (ee with scopes := []) u /\
            stor_taint_ok_at (DF H) (SND gt) u /\
            (!i. i < lo /\ i IN (SND gt).t_mem ==>
              imm_section_dead_mods cenv (mem_bytes_at 0 lo u.vs_memory) i))
        (ee with gas_obs := tail) res gt r) /\
      (!ir u. r = IntRet ir u ==> ctor_immutable_kept lo [] cenv cx t tn1 u (SND gt)) /\
      halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==>
       !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==> allocas_below_fmp s))
Proof
  strip_tac >>
  qpat_assum `storage_trace_domain _ _ _` (assume_tac o REWRITE_RULE [storage_trace_domain_def]) >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  qhdtm_assum `expr_post_mods`
    (strip_assume_tac o REWRITE_RULE [expr_post_mods_def]) >>
  `eval_operand op t = SOME (typed_val_to_w256 tv v)` by
    (drule_all return_word_operand >> simp[]) >>
  `?pc. lookup_var rpc t = SOME pc` by
    (fs[ret_pc_ok_def, expr_post_def] >> metis_tac[]) >>
  `op_taint tn1 op = {} /\ op_taint tn1 (Var rpc) = {} /\ allocas_from lo t` by
    fs[ptr_val_ok_def, ghost_inv_at_mods_def] >>
  `((FST cenv.ce_nonreentrant /\ ~SND (SND (SND cenv.ce_nonreentrant))) ==>
    ~t.vs_call_ctx.cc_static)` by
    (fs[expr_post_def] >>
     drule stmt_state_rel_state_rel >> disch_then (mp_tac o MATCH_MP state_rel_call_ctx_rel) >>
     simp[call_ctx_rel_def]) >>
  drule_all return_word_suffix_origin_ptr_taint >>
  disch_then (qx_choosel_then [`Gf`, `tf`] strip_assume_tac o Q.INST [`tn` |-> `tn1`, `G` |-> `G1`] o SPEC_ALL) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >> simp[] >>
  qexistsl_tac [`Gf`, `mid`,
    `IntRet <|iret_values := [typed_val_to_w256 tv v]; iret_adopt_fmp := NONE|>
      (return_unlock_state cenv t)`, `INR (ReturnException v)`, `tf`] >>
  simp[raise_def, exit_result_def, halt_exit_def] >>
  rpt strip_tac
  >~ [`ctor_immutable_kept _ _ _ _ _ _ _ _`]
  >- simp[ctor_immutable_kept_def] >>
  simp[stmt_exit_ptr_def] >> disj2_tac >>
  conj_tac
  >- (irule intret_q_intro >> simp[result_rel_def] >>
      qexists_tac `t` >> simp[] >>
      conj_tac
      >- (`mid with <|scopes := []; gas_obs := tail|> =
           (mid with scopes := []) with gas_obs := tail` by simp[] >>
          pop_assum SUBST1_TAC >> REWRITE_TAC [state_rel_gas_obs] >>
          irule state_rel_scopes_nil >>
          qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
            (drule_then strip_assume_tac) >>
          fs[expr_post_mods_def, expr_post_def] >>
          drule_then ACCEPT_TAC stmt_state_rel_state_rel) >>
      drule_all intret_vals_match_word >> simp[]) >>
  conj_tac
  >- (simp[] >> drule_then (qspec_then `tail` mp_tac) word_return_immutable_frame >> simp[]) >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  `tf.t_stor = tn1.t_stor /\ tf.t_trans SUBSET tn1.t_trans /\ tf.t_imm = tn1.t_imm` by metis_tac[] >>
  conj_tac
  >- (qpat_assum `!H D lo ce cx tf tn d ee G s. _`
        (irule o cj 1) >>
      conj_tac >- metis_tac[] >>
      qpat_assum `ghost_inv_at_mods (DF H) _ _ _ _ _ _ _ _` (irule_at Any) >>
      qexists_tac `H` >> simp[]) >>
  fs[ghost_inv_at_mods_def]
QED

Theorem word_return_paired_cut[local]:
  cenv.ce_return_pc = SOME (PtrVar (Var rpc) slot_size) /\
  cenv.ce_returns_count = 1 /\ cenv.ce_return_buf = NONE /\
  is_word_type ty /\
  stmt_env cenv lctx ty (Return (SOME e)) sa = (ce',sb) /\
  stmt_env (gas_shadow_env T cenv) lctx ty (gas_shadow_stmt (Return (SOME e))) sha =
    (gas_shadow_env T ce',shb) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func ==>
  ?op sm shm.
    lower_value compile_expr cenv ty e sa = (op,sm) /\
    lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) sha = (op,shm) /\
    gas_shadow_state sm shm /\ fn_has_code sa sm func /\ fn_has_code sha shm shadow_func /\
    ?su. compile_return_unlock cenv sm = ((),su) /\
      emit_inst RET [op; Var rpc] [] su = ((),sb) /\
      fn_has_code sm su func /\ fn_has_code su sb func
Proof
  strip_tac >> drule_all return_word_compile_parts >> strip_tac >>
  `?shadow_op shm.
     lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) sha =
       (shadow_op,shm) /\ fn_has_code sha shm shadow_func` by
    (qpat_assum `stmt_env _ _ _ (gas_shadow_stmt _) _ = _`
       (assume_tac o REWRITE_RULE [gas_shadow_stmt_def, optionTheory.OPTION_MAP_DEF]) >>
     `(gas_shadow_env T cenv).ce_return_pc = SOME (PtrVar (Var rpc) slot_size) /\
      (gas_shadow_env T cenv).ce_returns_count = 1 /\
      (gas_shadow_env T cenv).ce_return_buf = NONE` by simp[gas_shadow_env_def] >>
     drule_all (Q.INST [`cenv` |-> `gas_shadow_env T cenv`] return_word_compile_parts) >>
     metis_tac[]) >>
  `op = shadow_op /\ gas_shadow_state sm shm` by
    (mp_tac (Q.INST [`sd` |-> `T`] gas_shadow_stmt_lower_value_env) >>
     rewrite_tac[gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`sa`,`sha`] mp_tac) >> simp[]) >>
  qpat_x_assum `op = shadow_op` SUBST_ALL_TAC >>
  qexistsl_tac [`shadow_op`,`sm`,`shm`] >> simp[]
QED

Theorem selected_word_return_frag_mods:
  ^selected_unlock_taint /\
  cenv.ce_return_pc = SOME (PtrVar (Var rpc) slot_size) /\
  cenv.ce_returns_count = 1 /\ cenv.ce_return_buf = NONE /\
  ((FST cenv.ce_nonreentrant /\ ~SND (SND (SND cenv.ce_nonreentrant))) ==>
    ~cx.txn.is_static /\ FST (SND (SND cenv.ce_nonreentrant))) /\
  is_word_type ty /\ evaluate_type (get_tenv cx) ty = SOME tv /\
  IS_SOME (type_stmt env ty (Return (SOME e))) /\
  expr_sim_full_mods retaint (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es ==>
  stmt_frag_full_mods retaint (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx lctx
    (\H v ee gt r. intret_q H func cenv cx tv v ee r /\
      !ir u. r = IntRet ir u ==>
        immutable_frame_mods func cenv cx (ee with scopes := []) u /\
        stor_taint_ok_at (DF H) (SND gt) u /\
        (!i. i < lo /\ i IN (SND gt).t_mem ==>
          imm_section_dead_mods cenv (mem_bytes_at 0 lo u.vs_memory) i))
    cenv (bodyPtrDefs$stmts_accesses cenv.ce_modules [Return (SOME e)]) (stmt_env cenv lctx ty (Return (SOME e)))
    (stmt_env (gas_shadow_env T cenv) lctx ty (Return (SOME (gas_shadow_expr e))))
    (eval_stmt cx (Return (SOME e))) es
Proof
  strip_tac >>
  irule (SIMP_RULE bool_ss [LET_THM] selected_forced_return_frag_mods) >>
  reverse conj_tac >- simp[] >>
  qexists `\sa sb sha shb op sm shm.
    ?su. compile_return_unlock cenv sm = ((),su) /\
         emit_inst RET [op; Var rpc] [] su = ((),sb) /\
         fn_has_code sm su func /\ fn_has_code su sb func` >>
  simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >> drule_all word_return_paired_cut >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule word_return_reached_suffix >>
  qpat_assum `emit_inst RET _ [] _ = _` (irule_at Any) >>
  qpat_assum `ret_pc_ok cenv sa s0` (irule_at Any) >>
  qpat_assum `IS_SOME (type_stmt env ty (Return (SOME e)))` (irule_at Any) >>
  qpat_assum `compile_return_unlock cenv sm = _` (irule_at Any) >>
  qpat_assum `cenv.ce_return_pc = SOME (PtrVar (Var rpc) _)` (irule_at Any) >>
  qexistsl_tac [`es`,`d`] >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (drule_then strip_assume_tac) >> simp[]
QED
