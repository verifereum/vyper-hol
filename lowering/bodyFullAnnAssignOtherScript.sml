(* Source-layout-equality preparation for the joint aggregate declaration. *)
Theory bodyFullAnnAssignOther
Ancestors
  valueEncodingTyping[qualified] vyperTypeValues[qualified]
  bodySim bodySimFull bodyFullPreds bodyFullAllocaFresh bodyFullUnwrap
  bodyFullShared bodyFullAnnAssignMemoryPost gasOutcomeFullCompose
  augAssignFullRhsSaved
  stmtSimDeclSource gasOutcomeFullStmts gasExemptCert vyperStorageTrace
  stmtLoweringMono allocLimits exprSimAggregateLayout bodyDeclCopyMemory
  annassignRelayoutSource memoryLocalRhsProps exprSimHyps exprSimHypsDefs
  stmtSimDeclTypedCode stmtSimDeclSourceSeparation externalNormalizePremises
  assignBasePtrBoundary stateRelProj exprOpenMain exprOpenTerminals
  exprOperandVar bodyPtrDefs exprSimMemDefs loweringPosts
  vyperTypeInvariants vyperTypeExprSoundness valueTypingMemoryProps
  compileEnv exprLowering stmtLowering vyperInterpreter vyperState
  vyperValue vyperAST finite_map list
  bodyInvSplit[qualified] bodyCopyEqualRhsTypeMods internalReturnMemoryMem
  exprBodyPreProps bodyInvExecutionProps bodyInvCodeProps
  bodyFullReturnBufAllocas gasOutcomeInitialDomainMods gasOutcomeFullZeroPrefixMods
  gasOutcomeFullBindMods gasExemptCertMods exprStmtOpenLanding
Libs monadsyntax

Theorem annassign_other_typed_layout:
  expr_body_pre_mods mods ce cx env e es /\ env.type_defs = get_tenv cx /\
  assignable_type (get_tenv cx) typ /\
  type_widens_to env.type_defs (expr_type e) typ /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME dtv /\
  ~is_word_type typ /\ ~is_bytestring_type typ /\ expr_type e <> typ /\
  lowered_value_type ce e = expr_type e /\
  type_memory_bytes ce typ < 2 ** 64 ==>
  ~is_word_type (expr_type e) /\ ~is_bytestring_type (expr_type e) /\
  post_value_type ce e = expr_type e /\
  type_memory_bytes ce (expr_type e) = type_memory_size stv /\
  type_memory_bytes ce typ = type_memory_size dtv /\
  0 < type_memory_size stv /\
  type_memory_size stv <= type_memory_size dtv /\
  type_memory_size stv < dimword (:256) /\
  (!gs v mid. bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gs) = (INL v,mid) ==>
    value_has_type stv v /\ value_has_type dtv v /\
    val_wf stv v /\ val_wf dtv v /\
    val_footprint stv v = type_memory_size stv)
Proof
  strip_tac >>
  `type_widens_to (get_tenv cx) (expr_type e) typ` by metis_tac[] >>
  `~is_word_type (expr_type e) /\ ~is_bytestring_type (expr_type e)` by
    metis_tac[normalize_return_source_kinds] >>
  `0 < type_memory_size stv` by metis_tac[normalize_return_source_positive] >>
  drule expr_body_pre_mods_inv >>
  disch_then (strip_assume_tac o MATCH_MP expr_sim_inv_mods_memory_layout) >>
  `type_memory_bytes ce (expr_type e) = type_memory_size stv /\
   type_memory_bytes ce typ = type_memory_size dtv` by simp[] >>
  `type_memory_bytes ce (expr_type e) <= type_memory_bytes ce typ` by
    fs[vyperTypeSystemTheory.type_widens_to_def, arg_type_fits_memory_bytes_mono] >>
  `type_memory_size stv <= type_memory_size dtv /\
   type_memory_size stv < dimword (:256)` by
    (fs[wordsTheory.dimword_def] >> decide_tac) >>
  simp[post_value_type_lowered] >> rpt gen_tac >> strip_tac >>
  `(expr_body_pre_mods mods ce cx env e (es with gas_obs := gs) <=>
    expr_body_pre_mods mods ce cx env e es)` by
    simp_tac (srw_ss()) [expr_body_pre_mods_def, expr_sim_inv_mods_def] >>
  `expr_body_pre_mods mods ce cx env e (es with gas_obs := gs)` by metis_tac[] >>
  `value_has_type stv v` by
    (drule_all copy_equal_rhs_type_mods >> simp[]) >>
  `value_has_type dtv v` by
    (drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> simp[]) >>
  `val_wf stv v` by
    (irule assignable_arg_val_wf >> simp[] >> qexistsl_tac [`typ`,`expr_type e`,`get_tenv cx`] >>
     fs[vyperTypeSystemTheory.type_widens_to_def]) >>
  `val_wf dtv v` by
    (irule (cj 1 valueEncodingTypingTheory.value_has_type_val_wf) >> simp[] >>
     drule_all vyperTypeValuesTheory.assignable_type_evaluate_no_inf >> simp[]) >>
  simp[] >>
  metis_tac[normalize_nonbytes_footprint]
QED

(* Adapt the actual nonbytes RHS, including a source in a live local, to
   the shared aggregate suffix.  Source and destination widths stay distinct. *)
Theorem annassign_other_typed_rhs_resources:
  lowered_value_type ce e = expr_type e /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME stv /\
  ~is_word_type (expr_type e) /\ ~is_bytestring_type (expr_type e) /\
  type_memory_bytes ce (expr_type e) = type_memory_size stv /\
  0 < type_memory_size stv /\ value_has_type stv v /\
  expr_post H ctx func ce cx e es sa sb s0 mid v op s /\
  ptr_val_ok cx (post_value_type ce e) v op G tn s /\
  ptr_buf_ok ce e op G s /\
  lower_value compile_expr ce (expr_type e) e sa = (op,sb) /\
  local_ptrs_reserved ce sa /\ fn_inst_ids_distinct func /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [p] /\
  not_local_ptr ce mid.scopes p /\
  (inst.inst_id < sa.cs_next_id \/ sb.cs_next_id <= inst.inst_id) /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (w2n dw,sz) /\
  type_memory_size dtv <= sz ==>
  ?xs sw.
    op = Var xs /\ lookup_var xs s = SOME sw /\ not_fresh_at sb xs /\
    ptr_covers G tn xs s (type_memory_size stv) /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory stv v (w2n sw) mem) /\
    w2n sw + type_memory_size stv < dimword (:256) /\
    (type_memory_size stv = 0 \/
      w2n sw + type_memory_size stv <= s.vs_alloca_next) /\
    expr_val_at ce cx (expr_type e) sa sb mid v (Var xs) s /\
    (w2n sw + type_memory_size stv <= w2n dw \/
     w2n dw + type_memory_size dtv <= w2n sw)
Proof
  strip_tac >>
  `post_value_type ce e = expr_type e` by metis_tac[post_value_type_lowered] >>
  `stmt_state_rel H ctx func ce cx mid s /\
   expr_val_at ce cx (expr_type e) sa sb mid v op s` by fs[expr_post_def] >>
  drule_all normalize_source_window >> strip_tac >> gvs[] >>
  `op_taint tn op = {}` by fs[ptr_val_ok_def] >>
  `?xs. op = Var xs /\ ptr_covers G tn xs s (type_memory_size stv)` by
    metis_tac[ptr_buf_ok_read_covers, arithmeticTheory.LESS_EQ_REFL] >>
  gvs[] >>
  `not_fresh_at sb xs` by metis_tac[compile_lower_value_var] >>
  `val_footprint stv v = type_memory_size stv` by
    metis_tac[normalize_nonbytes_footprint] >>
  `0 < val_footprint stv v` by simp[] >>
  `w2n w + type_memory_size stv <= w2n dw \/ w2n dw+sz <= w2n w` by
    metis_tac[expr_val_at_alloca_outside_interval_separate] >>
  qexists_tac `w` >>
  fs[venomStateTheory.eval_operand_def, ptr_val_ok_def, ptr_mem_ok_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_MONO_ADD_EQ]
QED

Theorem annassign_other_typed_full_execution:
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ expr_sim_inv_mods mods cenv cx env es /\
  FLOOKUP cenv.ce_vars id = NONE /\ lookup_scopes id es.scopes = NONE /\
  env.type_defs = get_tenv cx /\
  assignable_type (get_tenv cx) typ /\
  type_widens_to env.type_defs (expr_type e) typ /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME dtv /\
  stmt_exprs_ok cenv (AnnAssign id typ e) /\
  lowered_value_type cenv e = expr_type e /\
  ~is_word_type typ /\ expr_type e <> typ /\ ~is_bytestring_type typ /\
  ~(has_length_word typ /\ is_empty_value_expr e) /\
  (!sa ce r ty. declare_local cenv id typ sa = (ce,r) ==>
    (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\ expr_body_pre_mods mods ce cx env e es /\
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) ce cx ty e es /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) ce cx ty e es) ==>
  stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ cenv (bodyPtrDefs$stmts_accesses cenv.ce_modules [AnnAssign id typ e]) (stmt_env cenv lctx ret_ty (AnnAssign id typ e))
    (stmt_env (gas_shadow_env T cenv) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
    (eval_stmt cx (AnnAssign id typ e)) es
Proof
  strip_tac >>
  drule_then assume_tac contract_inv_alloca_locals >>
  rewrite_tac[stmt_frag_full_def] >>
  map_every qx_gen_tac [`st0`,`sa`,`sb`,`shadow_sa`,`shadow_sb`,`s0`,`G0`,`tn0`,`cenv'`] >>
  strip_tac >>
  qpat_assum `return_buf_frame d cenv sa s0` (fn frame =>
    qpat_assum `return_buf_sep d cenv es s0` (fn sep =>
      irule (MATCH_MP gas_outcome_full_mods_use_return_buf_allocas (CONJ frame sep)))) >>
  drule_all annassign_full_prefix_parts >>
  disch_then (qx_choosel_then
    [`r`,`shadow_r`,`p`,`sz`,`a`,`shadow_a`,`vv`,`sv`,`shadow_sv`,`op`,`b`,`shadow_b`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!sa ce r ty. declare_local _ _ _ _ = _ ==> _` drule >>
  disch_then (qspec_then `expr_type e` strip_assume_tac) >>
  `type_memory_bytes cenv typ < 2 ** 64` by
    (qpat_assum `stmt_exprs_ok cenv (AnnAssign id typ e)`
       (strip_assume_tac o PURE_REWRITE_RULE [stmt_exprs_ok_def, alloc_limits_stmt_def]) >>
     first_assum ACCEPT_TAC) >>
  drule_all declare_local_memory_types_mem >> strip_tac >>
  `lowered_value_type cenv' e = expr_type e /\
   type_memory_bytes cenv' typ < 2 ** 64` by fs[] >>
  drule annassign_other_typed_layout >>
  disch_then (qspecl_then [`typ`,`stv`,`dtv`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  suspend "prefix"
QED

Resume annassign_other_typed_full_execution[prefix]:
  markerLib.RESUME_TAC >> irule gas_outcome_full_mods_initial_domain >> simp[] >>
  conj_tac >- simp[evaluate_storage_trace_frame] >> strip_tac >>
  qpat_x_assum `if has_length_word typ /\ is_empty_value_expr e then _ else _`
    (mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  `sz < dimword (:256)` by
    (qpat_assum `sz = type_memory_bytes cenv typ` SUBST1_TAC >>
     qpat_assum `type_memory_bytes cenv typ < 2 ** 64` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[wordsTheory.dimword_def] >> decide_tac) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `contract_inv _ _ _ cenv _`
       (mp_then (Pat `contract_inv _ _ _ _ _`) mp_tac
          bodyFullIfExpReachTheory.body_inv_no_phi_mods) >>
     disch_then (qspec_then `func` mp_tac) >> simp[]) >>
  qspecl_then
    [`DF`,`lo`,`d`,`PG`,`ctx`,`shadow_ctx`,`func`,`shadow_func`,
     `cenv`,`cenv'`,`cx`,`es`,`id`,`typ`,`e`,`st0`,`sa`,`r`,`a`,`b`,
     `shadow_a`,`shadow_b`,`p`,`sz`,`op`,`s0`,`G0`,`tn0`,`lctx`]
    mp_tac annassign_full_alloc_rhs_prefix_kept >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`w`,`entry`,`Ga`,`tna`] (map_every assume_tac o CONJUNCTS)) >>
  `cenv'.ce_modules = cenv.ce_modules` by
    (qpat_assum `cenv' with <|ce_vars := _; ce_var_type := _;
      ce_dynarray_capacity := _|> = cenv` mp_tac >> simp[compile_env_component_equality]) >>
  suspend "compose"
QED

Resume annassign_other_typed_full_execution[compose]:
  markerLib.RESUME_TAC >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`Ga`,`entry`,`tna`] >> conj_tac >- simp[] >>
  qpat_assum `evaluate_type (get_tenv cx) typ = SOME dtv`
    (mp_then Any (qspecl_then [`id`,`e`] SUBST1_TAC) eval_annassign_action) >>
  irule gas_outcome_full_mods_bind_all_path >> BETA_TAC >> rpt conj_tac
  >~ [`!v. storage_trace_frame (new_variable _ _ v)`]
  >- simp[storage_trace_frame_new_variable]
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
          storage_trace_frame_read_result]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `childQ` >> reverse conj_tac
  >- (irule gas_outcome_full_mods_post_mono >> qexistsl_tac [`childQ`,`childR`] >>
      simp[Abbr `childR`] >> reverse conj_tac
      >- (qpat_assum `cenv'.ce_modules = cenv.ce_modules` (SUBST1_TAC o SYM) >>
          first_assum ACCEPT_TAC) >>
      qx_genl_tac [`H`,`res`,`ee`,`gt`,`exit`] >>
      Cases_on `res` >- simp[exprSimDefsTheory.expr_exit_def] >>
      strip_tac >> simp[] >>
      rename1 `expr_exit (INR exc) exit` >>
      conj_tac
      >- (qpat_assum `expr_exit (INR _) _` mp_tac >>
          simp[stmt_exit_ptr_def, GSYM (Q.INST_TYPE [`:'a` |-> `:value`]
            stmtSimPropsTheory.expr_exit_INR_type)]) >>
      qpat_assum `ctx_has_dalloca _ ==> _` mp_tac >>
      qpat_assum `halt_exit _ _ _ _ _` mp_tac >>
      qpat_assum `expr_exit (INR _) _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
      simp[exprSimDefsTheory.halt_exit_def] >> rpt strip_tac >> gvs[] >>
      qpat_assum `expr_exit (INR exc) (IntRet _ _)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      Cases_on `exc` >> simp[exprSimDefsTheory.expr_exit_def] >>
      rename1 `expr_exit (INR (Error err)) (IntRet _ _)` >>
      Cases_on `err` >> simp[exprSimDefsTheory.expr_exit_def]) >>
  suspend "continuation"
QED

Resume annassign_other_typed_full_execution[continuation]:
  markerLib.RESUME_TAC >>
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
      mid.storage_trace` by fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qunabbrev_tac `childQ` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ _ mid.storage_trace ==> ?x. _`
    (drule_then (qx_choose_then `v` (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `res = INL v` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `v` >> simp[] >>
  drule_all annassign_continuation_all_tails >> strip_tac >>
  qabbrev_tac `out = mid with scopes :=
    (sc |+ (id,<|assignable := T; type := dtv; value := v|>))::rest` >>
  `out.gas_obs = []` by simp[Abbr `out`] >>
  `new_variable id dtv v mid = (INL (),out)` by
    (qpat_assum `!tail. new_variable _ _ _ _ = _`
      (qspec_then `mid.gas_obs` mp_tac) >> simp_tac (srw_ss()) [Abbr `out`]) >>
  `mid with gas_obs := [] = mid` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gas_explicit marks entry.vs_gas_readings) = (INL v,mid)` by
    (qpat_assum `!tail. bind (eval_expr cx e) (read_result cx) _ = _`
       (qspec_then `[]` (fn replay =>
          qpat_assum `mid with gas_obs := [] = mid`
            (fn clear => ACCEPT_TAC (REWRITE_RULE [APPEND_NIL,clear] replay))))) >>
  qpat_assum `!gs v mid. bind _ _ _ = _ ==> _` (drule_then strip_assume_tac) >>
  suspend "suffix_inputs"
QED

Resume annassign_other_typed_full_execution[suffix_inputs]:
  markerLib.RESUME_TAC >>
  `sz = type_memory_size dtv` by
    metis_tac[] >>
  qpat_x_assum `sz = type_memory_size dtv` (fn eq =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> PURE_REWRITE_TAC [eq]) >>
  `~block_is_terminated a` by
    (irule emit_inst_nonterminator_open >>
     qpat_assum `emit_inst ALLOCA _ _ _ = _` (irule_at Any) >>
     simp[venomInstTheory.is_terminator_def]) >>
  `gas_path ctx func entry (LENGTH marks) (OK t)` by
    (qpat_assum `!H. valid_horizon _ _ _ mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _`
       (drule_then (irule_at Any o MATCH_MP bodyFullIfExpReachTheory.gas_origin_ptr_path_erase))) >>
  `~block_is_terminated b` by
    (irule gas_path_open_landing >> qexistsl_tac [`ctx`,`func`,`LENGTH marks`,`entry`,`a`] >>
     simp[fragFuelTheory.at_point_def] >> qexists_tac `t` >> simp[]) >>
  qpat_assum `contract_inv _ _ _ cenv' _`
    (assume_tac o MATCH_MP contract_inv_acyclic_struct_metadata) >>
  `~block_is_terminated sb` by
    (irule compile_assign_value_typed_open >>
     qpat_assum `compile_assign_value cenv' _ _ op _ _ _ _ _ b = ((),sb)` (irule_at Any) >>
     simp[]) >>
  `a.cs_next_id <= b.cs_next_id` by
    (qpat_assum `lower_value compile_expr cenv' (expr_type e) e a = _`
       (mp_then Any mp_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >> simp[]) >>
  `sa.cs_next_id < b.cs_next_id /\ sa.cs_next_id <= b.cs_next_id` by
    (qpat_assum `sa.cs_next_id < a.cs_next_id` mp_tac >>
     qpat_assum `a.cs_next_id <= b.cs_next_id` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  `b.cs_next_var <= sb.cs_next_var` by
    (qpat_assum `compile_assign_value cenv' _ _ op _ _ _ _ _ b = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >>
     metis_tac[cj 1 ci_mono_stmt_helpers,exprLoweringPropsTheory.ci_mono_def,pairTheory.SND]) >>
  `type_widens_to (get_tenv cx) (expr_type e) typ` by
    (qpat_assum `env.type_defs = get_tenv cx` (fn eq =>
      qpat_assum `type_widens_to env.type_defs _ _` (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  `ptr_buf_ok cenv' e op G1 t` by
    (qpat_assum `post_value_type cenv' e = expr_type e` (fn eq =>
      qpat_assum `~is_word_type (post_value_type cenv' e) ==> ptr_buf_ok cenv' e op G1 t`
        (irule o PURE_REWRITE_RULE [eq])) >> first_assum ACCEPT_TAC) >>
  `?xs sw.
      op = Var xs /\ lookup_var xs t = SOME sw /\ not_fresh_at b xs /\
      ptr_covers G1 tn1 xs t (type_memory_size stv) /\
      (!mem. mem_agree_outside tn1.t_mem t.vs_memory mem ==>
        val_in_memory stv v (w2n sw) mem) /\
      w2n sw + type_memory_size stv < dimword (:256) /\
      (type_memory_size stv = 0 \/ w2n sw + type_memory_size stv <= t.vs_alloca_next) /\
      expr_val_at cenv' cx (expr_type e) a b mid v (Var xs) t /\
      (w2n sw + type_memory_size stv <= w2n w \/
        w2n w + type_memory_size dtv <= w2n sw)`
  suffices_by (disch_then (qx_choosel_then [`xs`,`sw`] (map_every assume_tac o CONJUNCTS)) >>
    suspend "suffix") >>
  irule (INST_TYPE [alpha |-> ``:256``] annassign_other_typed_rhs_resources) >>
  simp[] >>
  qexistsl_tac [`storage_trace_horizon mid.storage_trace`,`ctx`,`es`,`func`,
    `mk_inst sa.cs_next_id ALLOCA [Lit (n2w (type_memory_size dtv))] [p]`,
    `p`,`entry`,`type_memory_size dtv`] >>
  simp[venomInstTheory.mk_inst_def] >>
  qpat_assum `mid.scopes = sc::rest` (fn eq =>
    qpat_assum `not_local_ptr cenv' mid.scopes p` (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))
QED

Resume annassign_other_typed_full_execution[suffix]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `op = Var xs` (fn eq =>
    RULE_ASSUM_TAC (PURE_REWRITE_RULE [eq]) >> PURE_REWRITE_TAC [eq]) >>
  qpat_assum `expr_body_pre_mods mods cenv' cx env e es`
    (assume_tac o MATCH_MP expr_body_pre_mods_inv) >>
  qpat_assum `expr_sim_inv_mods mods cenv' cx env es`
    (strip_assume_tac o MATCH_MP expr_sim_inv_mods_memory_layout) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by
    (qpat_assum `ghost_inv_at _ lo d cenv' cx mid G1 tn1 t`
       (strip_assume_tac o PURE_REWRITE_RULE [ghost_inv_at_def]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv' cx mid t` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [expr_post_def]) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [
    `ce` |-> `cenv'`, `old` |-> `cenv`, `sf` |-> `sb`, `s` |-> `t`,
    `G` |-> `G1`, `tn` |-> `tn1`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
    `dw` |-> `w`, `dty` |-> `typ`, `sty` |-> `expr_type e`, `sz` |-> `type_memory_size dtv`,
    `n` |-> `type_memory_size stv`, `src_loc` |-> `vv_location vv`,
    `start` |-> `a`, `H0` |-> `storage_trace_horizon mid.storage_trace`,
    `inst` |-> `mk_inst sa.cs_next_id ALLOCA [Lit (n2w (type_memory_size dtv))] [p]`]
    annassign_memory_full_suffix_post) >>
  (impl_tac >- suspend "suffix_premises") >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "pure"
QED

Resume annassign_other_typed_full_execution[suffix_premises]:
  markerLib.RESUME_TAC >> simp[Abbr `out`,venomInstTheory.mk_inst_def] >>
  conj_tac
  >- (qpat_assum `type_memory_size dtv = type_memory_bytes cenv typ`
        (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> ?v'. INL v = INL v' /\ _`
        (drule_then mp_tac) >>
      simp[NoAsms,expr_post_def] >> strip_tac >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!aid off len i. FLOOKUP s0.vs_allocas _ = _ /\ _ ==> i IN tn0.t_mem`
    mp_tac >> POP_ASSUM_LIST (K all_tac) >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Resume annassign_other_typed_full_execution[pure]:
  markerLib.RESUME_TAC >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gu`,`out`,`INL ()`,`u`,`tu`] >>
  conj_tac >- first_assum MATCH_ACCEPT_TAC >>
  gen_tac >> disch_tac >> conj_tac >- first_assum MATCH_ACCEPT_TAC >>
  `out with gas_obs := [] = out` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `!H. valid_horizon cx st0 H out.storage_trace ==> _` drule >>
  simp[arithmeticTheory.ADD_COMM] >> strip_tac >>
  `return_buf_sep d cenv' out u` by
    (`MAP FDOM (sc::rest) = MAP FDOM es.scopes` by
       (qpat_assum `mid.scopes = sc::rest` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     irule annassign_memory_return_buf_sep >>
     qpat_assum `FLOOKUP cenv'.ce_vars id = SOME (PtrVar (Var p) (type_memory_size dtv))`
       (irule_at Any) >>
     qpat_assum `FLOOKUP u.vs_allocas _ = SOME (w2n w,_)` (irule_at Any) >>
     qexistsl_tac [`st0`,`sc`,`sa`,`s0`,`rest`,`cenv`,`func`,`es`,
       `<|assignable := T; type := dtv; value := v|>`,`cx`,`ctx`] >>
     simp[Abbr `out`]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (`alloca_inv t` by
        (qpat_assum `stmt_state_rel (storage_trace_horizon mid.storage_trace)
            ctx func cenv' cx mid t`
           (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)) >>
      qpat_assum `compile_assign_value cenv' _ _ _ _ _ _ _ _ b = ((),sb)`
        (mp_then Any mp_tac ghost_sites_placed_compile_assign_value) >>
      disch_then (fn th =>
        qpat_assum `!D. gas_origin_ptr_path F _ (t,G1,tn1) [] (OK u,Gu,tu)`
          (qspec_then `DF H` (mp_then Any mp_tac th))) >>
      disch_then (fn th => qpat_assum `contract_inv mods exps ctx cenv cx`
        (mp_then Any mp_tac th)) >>
      disch_then (fn th => qpat_assum `stmt_lands lctx sb (INL ()) u`
        (mp_then Any mp_tac th)) >>
      asm_rewrite_tac[]) >>
  conj_tac
  >- (qpat_assum `!aid off len i. FLOOKUP s0.vs_allocas _ = _ /\ _ /\ _ /\ _ /\ _ /\
         i IN tu.t_mem ==> i IN tn0.t_mem` mp_tac >>
      POP_ASSUM_LIST (K all_tac) >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  irule annassign_ctor_immutable_kept >>
  map_every (fn pat => qpat_assum pat (irule_at Any))
    [`ctor_immutable_kept lo [] cenv cx s0 tn0 entry tna`,
     `ctor_immutable_kept lo (expr_accesses cenv'.ce_modules e) cenv' cx entry tna t tn1`,
     `ctor_immutable_kept lo [] cenv' cx t tn1 u tu`] >> simp[]
QED

Finalise annassign_other_typed_full_execution
