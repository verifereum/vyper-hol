(* Joint AnnAssign: physical layout of a widened aggregate RHS. *)
Theory bodyFullAnnAssignWidened
Ancestors
  bodyInvCodeProps bodyInvSplit bodyInvExecutionProps exprBodyPreProps
  assignRelayoutCaller annassignRelayoutSource annassignRelayoutFrag annassignRelayoutPost
  augAssignFullRhsSaved
  bodySimFull bodyPtrDefs exprSimSource exprSimHypsDefs gasOutcomeFullCompose
  loweringPosts exprLoweringProps exprOperandVar assignBasePtrBoundary
  externalReturnBounds exprSimAggregateChildren representationCleanPtr
  vyperTypeSystem vyperTypeInvariants vyperInterpreter vyperState
  compileEnv venomState venomMemDefs words arithmetic
  bodyFullShared bodyFullAnnAssignMemoryPost bodySim bodyExprPreFacts
  stmtSimDeclSource stmtSimDeclCompose stmtSimProps gasOutcomeFullStmts
  gasExemptCert vyperStorageTrace bodyMemoryDefs stmtLoweringMono freshWrites
  emitHelperProps fragExec allocaHistory typedMemoryCopy bodyDeclCopyMemory exprLowering stmtLowering
  immutableDeployAssignRanges annassignRelayoutContinue exprOpenTerminals
  bodyAnnAssignRhsTypingMods bodyCopyReadPhysicalTypeMods internalReturnMemoryMem
  exprSimIfExpCompat logArgumentTypeEval vyperTypeEvalCaseProofs
  vyperTypeArgFits valueTypingMemoryProps
  bodyFullReturnBufAllocas gasOutcomeInitialDomainMods gasOutcomeFullZeroPrefixMods
  gasOutcomeFullBindMods gasExemptCertMods

(* Classify the physical type with the linked expression invariant, then
   use the same type to describe each successful read. *)
Theorem annassign_widened_full_layout:
  expr_body_pre_mods mods ce cx env e es /\
  type_widens_to env.type_defs (expr_type e) typ /\ ~is_word_type typ /\
  ~(lowered_value_type ce e = expr_type e \/
    is_bytestring_type (expr_type e) /\
    is_bytestring_type (lowered_value_type ce e) /\
    arg_type_fits (lowered_value_type ce e) (expr_type e)) /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  type_memory_bytes ce typ < 2 ** 64 /\
  supported_expr tops e /\ ce.ce_func_return_type = build_func_return_type_mods mods /\
  contract_inv mods exps ctx ce cx /\ module_body_inv mods ce.ce_module tops ce cx ==>
  ?stv.
    ~is_bytestring_type typ /\
    ~is_word_type (lowered_value_type ce e) /\
    ~is_bytestring_type (lowered_value_type ce e) /\
    post_value_type ce e = lowered_value_type ce e /\
    lowered_value_type ce e <> expr_type e /\ lowered_value_type ce e <> typ /\
    type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e) /\
    type_widens_to (get_tenv cx) (lowered_value_type ce e) typ /\
    evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv /\
    type_memory_bytes ce (lowered_value_type ce e) = type_memory_size stv /\
    type_memory_bytes ce typ = type_memory_size tyv /\
    type_memory_size stv <= type_memory_size tyv /\
    0 < type_memory_size stv /\ type_memory_size stv < dimword (:256) /\
    (!gs v mid. bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gs) = (INL v,mid) ==>
      value_has_type stv v /\ value_has_type tyv v /\
      val_wf stv v /\ val_wf tyv v /\
      val_footprint stv v = type_memory_size stv)
Proof
  strip_tac >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_then assume_tac expr_sim_inv_mods_env >>
  drule_then assume_tac env_consistent_type_defs_get_tenv >>
  drule_then strip_assume_tac expr_sim_inv_mods_memory_layout >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    (irule copy_lowered_fits_mods >> qexistsl_tac [`cx`,`env`,`es`,`mods`] >> simp[]) >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e)` by
    (drule_all checked_expr_type_well_formed >> fs[type_widens_to_def]) >>
  `~is_word_type (expr_type e)` by metis_tac[return_source_word_widens_eq] >>
  `~is_bytestring_type (expr_type e)` by
    metis_tac[compileEnvTheory.arg_type_fits_bytestring_source] >>
  `~is_word_type (lowered_value_type ce e) /\
   ~is_bytestring_type (lowered_value_type ce e)` by
    metis_tac[return_source_word_widens_eq,type_widens_from_bytestring] >>
  `post_value_type ce e = lowered_value_type ce e` by
    (`?ty fid args drv. e = Call ty (IntCall fid) args drv` by
       (qspecl_then [`ce`,`e`,`env`] mp_tac ifexp_lowered_type_classify >>
        impl_tac
        >- (simp[] >> conj_tac
            >- (rpt strip_tac >> simp[well_formed_type_def] >>
                metis_tac[env_consistent_var_type_evaluates]) >>
            metis_tac[expr_sim_inv_mods_return_type]) >>
        strip_tac >> fs[]) >>
     gvs[vyperASTTheory.expr_type_def]) >>
  `type_widens_to (get_tenv cx) (lowered_value_type ce e) typ` by
    metis_tac[type_widens_to_trans] >>
  `lowered_value_type ce e <> typ` by metis_tac[type_widens_to_antisym] >>
  `~is_bytestring_type typ` by
    (qpat_assum `type_widens_to _ (expr_type e) typ` mp_tac >>
     pure_rewrite_tac[type_widens_to_def] >>
     metis_tac[compileEnvTheory.arg_type_fits_bytestring_source]) >>
  drule annassign_rhs_post_type_mods >> simp[] >> strip_tac >>
  rename1 `evaluate_type _ (lowered_value_type ce e) = SOME stv` >>
  `0 < type_memory_size stv` by metis_tac[strict_widening_source_positive] >>
  `type_memory_bytes ce typ = type_memory_size tyv` by simp[] >>
  `type_memory_bytes ce (lowered_value_type ce e) <= type_memory_bytes ce typ` by
    fs[type_widens_to_def,arg_type_fits_memory_bytes_mono] >>
  `type_memory_size stv < dimword (:256)` by
    (simp[dimword_def] >> decide_tac) >>
  `lowered_value_type ce e <> expr_type e` by metis_tac[] >>
  qexists_tac `stv` >> simp[] >> rpt strip_tac >>
  `evaluate_type (get_tenv cx) (post_value_type ce e) = SOME stv` by simp[] >>
  `value_has_type stv v` by (drule_all annassign_rhs_read_type_mods >> simp[]) >>
  `value_has_type tyv v` by (drule_all type_widens_to_value_has_type >> simp[]) >>
  simp[value_has_type_memory_wf] >> metis_tac[nonbytes_evaluated_val_footprint]
QED

(* The strict physical layout supplies a real pointer variable and robust
   source encoding; the declaration's reserved allocation is disjoint. *)
Theorem annassign_widened_full_source:
  expr_post H ctx func ce cx e es sa sb s0 mid v op s /\
  post_value_type ce e = sty /\ sty <> expr_type e /\
  type_widens_to (get_tenv cx) sty (expr_type e) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\ ~is_word_type sty /\
  val_footprint stv v = type_memory_size stv /\ 0 < type_memory_size stv /\
  ptr_val_ok cx sty v op G tn s /\
  FLOOKUP s0.vs_allocas aid = SOME (w2n dw,sz) /\ aid < sa.cs_next_id /\
  type_memory_size dtv <= sz /\ not_fresh_at sa p /\ lookup_var p s0 = SOME dw ==>
  ?xs sw.
    op = Var xs /\ lookup_var xs s = SOME sw /\ lookup_var p s = SOME dw /\
    FLOOKUP s.vs_allocas aid = SOME (w2n dw,sz) /\
    ptr_covers G tn xs s (type_memory_size stv) /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory stv v (w2n sw) mem) /\
    w2n sw + type_memory_size stv < dimword (:256) /\
    w2n dw + type_memory_size dtv < dimword (:256) /\
    w2n sw + type_memory_size stv <= s.vs_alloca_next /\
    (w2n sw + type_memory_size stv <= w2n dw \/
     w2n dw + type_memory_size dtv <= w2n sw) /\
    expr_val_at ce cx sty sa sb mid v (Var xs) s
Proof
  strip_tac >>
  `?sw. eval_operand op s = SOME sw /\
    val_in_memory stv v (w2n sw) s.vs_memory /\ lookup_var p s = SOME dw /\
    FLOOKUP s.vs_allocas aid = SOME (w2n dw,sz) /\
    w2n sw + type_memory_size stv < dimword (:256) /\
    w2n dw + type_memory_size dtv < dimword (:256) /\
    (w2n sw + type_memory_size stv <= w2n dw \/
     w2n dw + type_memory_size dtv <= w2n sw)` by
    (irule expr_post_reserved_destination_source >> simp[] >>
     goal_assum (drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     simp[]) >>
  `expr_val_at ce cx sty sa sb mid v op s /\
   stmt_state_rel H ctx func ce cx mid s` by fs[expr_post_def] >>
  `?xs. op = Var xs /\ ptr_covers G tn xs s (type_memory_size stv)` by
    (irule ptr_val_ok_read_covers >> simp[] >>
     goal_assum (drule_at (Pat `ptr_val_ok _ _ _ _ _ _ _`)) >> simp[]) >>
  `w2n sw + type_memory_size stv <= s.vs_alloca_next` by
    (drule_all expr_val_at_frontier >> strip_tac >> gvs[]) >>
  qexistsl_tac [`xs`, `sw`] >> gvs[venomStateTheory.eval_operand_def] >>
  fs[ptr_val_ok_def, ptr_mem_ok_def, venomStateTheory.eval_operand_def] >>
  metis_tac[]
QED

(* Enrich only the successful RHS post.  The supplied post, including its
   allocation/taint frame, and the complete exceptional post are retained. *)
Theorem annassign_widened_full_rhs_source:
  gas_outcome_full (DF,lo,explicit,ctx,func,PG) tops cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,t0,G0,tn0) Q R /\
  post_value_type ce e = sty /\ sty <> expr_type e /\
  type_widens_to (get_tenv cx) sty (expr_type e) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\ ~is_word_type sty /\
  0 < type_memory_size stv /\
  (!gs v mid. bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := gs) = (INL v,mid) ==>
    value_has_type dtv v /\ val_wf dtv v /\
    val_footprint stv v = type_memory_size stv) /\
  FLOOKUP t0.vs_allocas aid = SOME (w2n dw,sz) /\ aid < a.cs_next_id /\
  type_memory_size dtv <= sz /\ not_fresh_at a p /\ lookup_var p t0 = SOME dw /\
  (!H v mid G tn t. Q H (INL v) mid G tn t ==>
    expr_post H ctx func ce cx e es a b t0 mid v op t /\
    ptr_val_ok cx sty v op G tn t) ==>
  gas_outcome_full (DF,lo,explicit,ctx,func,PG) tops cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,t0,G0,tn0)
    (\H res mid G tn t. Q H res mid G tn t /\
      !v. res = INL v ==> value_has_type dtv v /\ val_wf dtv v /\
        ?xs sw.
          op = Var xs /\ lookup_var xs t = SOME sw /\ lookup_var p t = SOME dw /\
          FLOOKUP t.vs_allocas aid = SOME (w2n dw,sz) /\
          ptr_covers G tn xs t (type_memory_size stv) /\
          (!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==>
            val_in_memory stv v (w2n sw) mem) /\
          w2n sw + type_memory_size stv < dimword (:256) /\
          w2n dw + type_memory_size dtv < dimword (:256) /\
          w2n sw + type_memory_size stv <= t.vs_alloca_next /\
          (w2n sw + type_memory_size stv <= w2n dw \/
           w2n dw + type_memory_size dtv <= w2n sw) /\
          expr_val_at ce cx sty a b mid v (Var xs) t) R
Proof
  strip_tac >> irule gas_outcome_full_post_source >>
  qpat_assum `gas_outcome_full _ _ _ _ _ _ _ _` (irule_at Any) >>
  simp[] >> rpt strip_tac >> gvs[] >>
  `value_has_type dtv v /\ val_wf dtv v /\
   val_footprint stv v = type_memory_size stv` by
    (qpat_x_assum `!gs v mid. _` irule >>
     qexists_tac `xs` >>
     qpat_x_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >> simp[]) >>
  simp[] >>
  qpat_x_assum `!H v mid G tn t. _` drule_all >> strip_tac >>
  drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
    (SRULE [ADD_COMM] annassign_widened_full_source) >>
  simp[] >> disch_then drule_all >> simp[]
QED

(* The two implementation callbacks are literal contracts.  The common
   allocation/RHS prefix is a theorem dependency, never an assumption. *)
Theorem annassign_widened_full_execution:
  (contract_inv mods exps ctx old cx /\
     module_body_inv mods old.ce_module tops old cx) /\ supported_expr tops e /\
  type_widens_to env.type_defs (expr_type e) typ /\
  ~is_word_type typ /\ evaluate_type (get_tenv cx) typ = SOME tyv /\
  type_memory_bytes old typ < 2 ** 64 /\
  FLOOKUP old.ce_vars id = NONE /\ lookup_scopes id es.scopes = NONE /\
  (!sa ce r. declare_local old id typ sa = (ce,r) ==>
    (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\ expr_body_pre_mods mods ce cx env e es /\
    expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      ce cx (expr_type e) e es /\
    ~(lowered_value_type ce e = expr_type e \/
      is_bytestring_type (expr_type e) /\
      is_bytestring_type (lowered_value_type ce e) /\
      arg_type_fits (lowered_value_type ce e) (expr_type e))) ==>
  stmt_frag_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cx lctx RetQ old
    (stmt_env old lctx ret_ty (AnnAssign id typ e))
    (stmt_env (gas_shadow_env T old) lctx ret_ty (gas_shadow_stmt (AnnAssign id typ e)))
    (eval_stmt cx (AnnAssign id typ e)) es
Proof
  strip_tac >>
  rewrite_tac[stmt_frag_full_def] >>
  map_every qx_gen_tac [`st0`,`sa`,`sf`,`shadow_sa`,`shadow_sf`,`s0`,`G0`,`tn0`,`ce`] >>
  strip_tac >>
  qpat_assum `return_buf_frame d old sa s0` (fn frame =>
    qpat_assum `return_buf_sep d old es s0` (fn sep =>
      irule (MATCH_MP gas_outcome_full_mods_use_return_buf_allocas
        (CONJ frame sep)))) >>
  drule_then assume_tac contract_inv_alloca_locals >>
  drule_all annassign_full_prefix_parts >> strip_tac >>
  qpat_x_assum `!sa ce r. declare_local _ _ _ _ = _ ==> _` (drule_then
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all declare_local_memory_types_mem >> strip_tac >>
  `ce.ce_func_return_type = build_func_return_type_mods mods` by
    (irule contract_inv_return_types >> goal_assum (drule_at Any)) >>
  `type_memory_bytes ce typ < 2 ** 64` by fs[] >>
  drule_all annassign_widened_full_layout >> strip_tac >>
  `~(has_length_word typ /\ is_empty_value_expr e)` by
    (qpat_x_assum `~is_bytestring_type (lowered_value_type ce e)` mp_tac >>
     qpat_x_assum `lowered_value_type ce e <> expr_type e` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `e` >>
     simp[is_empty_value_expr_def,lowered_value_type_def]
     >~ [`Builtin ety builtin args`]
     >- (Cases_on `builtin` >> simp[is_empty_value_expr_def,lowered_value_type_def])
     >~ [`TypeBuiltin ety builtin ts args`]
     >- (Cases_on `builtin` >> simp[is_empty_value_expr_def,lowered_value_type_def])
     >> rename1 `Literal ety lit` >> Cases_on `lit` >>
     simp[is_empty_value_expr_def,lowered_value_type_def] >> Cases_on `ety` >>
     simp[lowered_value_type_def] >> qmatch_goalsub_rename_tac `Literal (BaseT bty) _` >> Cases_on `bty` >>
     simp[lowered_value_type_def] >> qmatch_goalsub_rename_tac `Literal (BaseT (BytesT bnd)) _` >> Cases_on `bnd` >>
     simp[lowered_value_type_def,is_bytestring_type_def]) >>
  gnvs[] >> suspend "prefix"
QED

Resume annassign_widened_full_execution[prefix]:
  markerLib.RESUME_TAC >> irule gas_outcome_full_mods_initial_domain >> simp[] >> conj_tac
  >- simp[vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  strip_tac >>
  qpat_x_assum `unwrap_value _ _ _ = _ /\ _`
    (map_every assume_tac o CONJUNCTS) >>
  `type_memory_bytes old typ < dimword (:256)` by simp[dimword_def] >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `contract_inv _ _ _ old _`
       (mp_then (Pat `contract_inv _ _ _ _ _`) mp_tac
          bodyFullIfExpReachTheory.body_inv_no_phi_mods) >>
     disch_then (qspec_then `func` mp_tac) >> simp[]) >>
  mp_tac (Q.SPECL
    [`DF`,`lo`,`d`,`PG`,`ctx`,`shadow_ctx`,`func`,`shadow_func`,`old`,`ce`,
     `cx`,`es`,`id`,`typ`,`e`,`st0`,`sa`,`r`,`a`,`b`,`shadow_a`,`shadow_b`,
     `p`,`type_memory_bytes old typ`,`op`,`s0`,`G0`,`tn0`,`lctx`]
    annassign_full_alloc_rhs_prefix) >>
  (impl_tac >- (simp[] >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`w`,`entry`,`Ga`,`tna`] (map_every assume_tac o CONJUNCTS)) >>
  `ce.ce_modules = old.ce_modules` by
    (qpat_assum `ce with <|ce_vars := _; ce_var_type := _;
      ce_dynarray_capacity := _|> = old` mp_tac >> simp[compile_env_component_equality]) >>
  suspend "source"
QED

Resume annassign_widened_full_execution[source]:
  markerLib.RESUME_TAC >>
  irule gas_outcome_full_mods_zero_prefix >> qexistsl_tac [`Ga`,`entry`,`tna`] >>
  conj_tac >- simp[] >>
  qpat_assum `evaluate_type (get_tenv cx) typ = SOME tyv`
    (mp_then Any (qspecl_then [`id`,`e`] SUBST1_TAC) eval_annassign_action) >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >~ [`!v. storage_trace_frame (new_variable _ _ v)`]
  >- simp[storage_trace_frame_new_variable]
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[storage_trace_frame_bind_all,evaluate_storage_trace_frame,
          storage_trace_frame_read_result]
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[]) >>
  qexists_tac `childQ` >> reverse conj_tac
  >- (irule gas_outcome_full_mods_post_mono >> qexistsl_tac [`childQ`,`childR`] >>
      simp[Abbr `childR`] >> reverse conj_tac
      >- (qpat_assum `ce.ce_modules = old.ce_modules` (SUBST1_TAC o SYM) >>
          first_assum ACCEPT_TAC) >>
      qx_genl_tac [`H`,`res`,`ee`,`gt`,`exit`] >>
      Cases_on `res` >- simp[exprSimDefsTheory.expr_exit_def] >>
      strip_tac >> simp[] >>
      irule augassign_expr_exit_to_stmt_exit >>
      simp[] >> metis_tac[stmtSimPropsTheory.expr_exit_INR_type,
                         haltExitProjTheory.halt_exit_INR_type]) >>
  suspend "continuation"
QED

Resume annassign_widened_full_execution[continuation]:
  markerLib.RESUME_TAC >>
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  qpat_assum `storage_trace_domain cx st0 mid.storage_trace`
    (assume_tac o REWRITE_RULE [vyperStorageFootprintTheory.storage_trace_domain_def]) >>
  qunabbrev_tac `childQ` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
    (drule_then (qx_choose_then `x` (map_every assume_tac o CONJUNCTS))) >>
  qpat_x_assum `res = INL x` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `x` >> simp[] >>
  drule_all annassign_continuation_all_tails >> strip_tac >>
  qabbrev_tac `out = mid with scopes :=
    (sc |+ (id,<|assignable := T; type := tyv; value := x; popped := []|>))::rest` >>
  `out.gas_obs = []` by simp[Abbr `out`] >>
  `new_variable id tyv x mid = (INL (),out)` by
    (qpat_assum `!tail. new_variable _ _ _ _ = _`
      (qspec_then `mid.gas_obs` mp_tac) >>
     simp_tac (srw_ss()) [Abbr `out`]) >>
  `mid with gas_obs := [] = mid` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gas_explicit marks entry.vs_gas_readings) = (INL x,mid)` by
    (qpat_assum `!tail. bind (eval_expr cx e) (read_result cx)
       (es with gas_obs := _ ++ tail) = (INL x,mid with gas_obs := tail)`
       (qspec_then `[]` (fn replay =>
          qpat_assum `mid with gas_obs := [] = mid`
            (fn clear => ACCEPT_TAC (REWRITE_RULE [listTheory.APPEND_NIL,clear] replay))))) >>
  qpat_assum `!gs v mid. _` (drule_then strip_assume_tac) >>
  `?xs sw. op = Var xs /\ lookup_var xs t = SOME sw /\ lookup_var p t = SOME w /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,type_memory_size tyv) /\
    ptr_covers G1 tn1 xs t (type_memory_size stv) /\
    (!mem. mem_agree_outside tn1.t_mem t.vs_memory mem ==>
      val_in_memory stv x (w2n sw) mem) /\
    w2n sw + type_memory_size stv < dimword (:256) /\
    w2n w + type_memory_size tyv < dimword (:256) /\
    w2n sw + type_memory_size stv <= t.vs_alloca_next /\
    (w2n sw + type_memory_size stv <= w2n w \/
     w2n w + type_memory_size tyv <= w2n sw) /\
    expr_val_at ce cx (lowered_value_type old e) a b mid x (Var xs) t`
  suffices_by (disch_then (qx_choosel_then [`xs`,`sw`]
    (map_every assume_tac o CONJUNCTS)) >> suspend "suffix_inputs") >>
  irule (INST_TYPE [alpha |-> ``:256``] annassign_widened_full_source) >> simp[] >>
  conj_tac >- (qpat_assum `post_value_type ce e = _` (fn tag =>
    qpat_assum `ptr_val_ok cx (post_value_type ce e) _ _ _ _ _`
      (ACCEPT_TAC o REWRITE_RULE [tag]))) >>
  qexistsl_tac [`storage_trace_horizon mid.storage_trace`,`ctx`,`e`,`es`,`func`,`entry`] >>
  simp[]
QED

Resume annassign_widened_full_execution[suffix_inputs]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `op = Var xs` SUBST_ALL_TAC >>
  drule_then assume_tac expr_body_pre_mods_inv >>
  drule_then assume_tac expr_body_pre_mods_well_typed >>
  drule_then strip_assume_tac expr_sim_inv_mods_memory_layout >>
  qpat_assum `contract_inv _ _ _ ce _`
    (assume_tac o MATCH_MP contract_inv_acyclic_struct_metadata) >>
  `(vv_location vv = NONE \/ vv_location vv = SOME LocMemory) /\
    ~block_is_terminated sv`
  suffices_by (disch_then (map_every assume_tac o CONJUNCTS) >> suspend "open_suffix") >>
  `?ty fid args drv. e = Call ty (IntCall fid) args drv` by
    (drule_then assume_tac expr_sim_inv_mods_env >>
     drule_then assume_tac env_consistent_type_defs_get_tenv >>
     qspecl_then [`ce`,`e`,`env`] mp_tac ifexp_lowered_type_classify >>
     (impl_tac >- (simp[] >> conj_tac
        >- (rpt strip_tac >> simp[well_formed_type_def] >>
            metis_tac[env_consistent_var_type_evaluates]) >>
        metis_tac[expr_sim_inv_mods_return_type])) >>
     simp[]) >>
  qpat_assum `compile_expr ce (expr_type e) e a = (vv,sv)` mp_tac >>
  qpat_x_assum `e = Call _ _ _ _` SUBST_ALL_TAC >>
  simp_tac (srw_ss()) [Once compile_expr_def, LET_THM] >>
  disch_then (fn call => conj_tac >-
    ACCEPT_TAC (MATCH_MP annassignRelayoutCodeTheory.internal_call_location_cases call) >>
    ACCEPT_TAC (MATCH_MP compile_intcall_open call))
QED

Resume annassign_widened_full_execution[open_suffix]:
  markerLib.RESUME_TAC >>
  `~block_is_terminated sf` by
    (`~block_is_terminated b` by (drule_all unwrap_value_open >> simp[]) >>
     irule compile_assign_memory_relayout_open >>
     goal_assum (drule_at (Pat `compile_assign_value _ _ _ _ _ _ _ _ _ _ = _`)) >> simp[]) >>
  `not_fresh_at b xs` by
    (qpat_assum `lower_value compile_expr ce (expr_type e) e a = (Var xs,b)`
       (mp_then Any mp_tac compile_lower_value_var) >> simp[]) >>
  `a.cs_next_id <= b.cs_next_id` by
    (qpat_assum `lower_value compile_expr ce (expr_type e) e a = _`
       (mp_then Any mp_tac (cj 2 compile_expr_grows)) >> simp[]) >>
  `b.cs_next_var <= sf.cs_next_var` by
    (qpat_assum `compile_assign_value ce _ _ _ _ _ _ _ _ b = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >>
     metis_tac[cj 1 ci_mono_stmt_helpers,ci_mono_def,pairTheory.SND]) >>
  `sa.cs_next_id < b.cs_next_id /\ sa.cs_next_id <= b.cs_next_id` by
    (qpat_assum `sa.cs_next_id < a.cs_next_id` mp_tac >>
     qpat_assum `a.cs_next_id <= b.cs_next_id` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  suspend "suffix"
QED

Resume annassign_widened_full_execution[suffix]:
  markerLib.RESUME_TAC >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func ce cx mid t` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [
    `s` |-> `t`, `G` |-> `G1`, `tn` |-> `tn1`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
    `v` |-> `x`, `dw` |-> `w`, `dty` |-> `typ`, `dtv` |-> `tyv`,
    `sty` |-> `lowered_value_type old e`, `sz` |-> `type_memory_size tyv`,
    `n` |-> `type_memory_size stv`, `src_loc` |-> `vv_location vv`,
    `start` |-> `a`, `H0` |-> `storage_trace_horizon mid.storage_trace`,
    `inst` |-> `mk_inst sa.cs_next_id ALLOCA
         [Lit (n2w (type_memory_size tyv))] [p]`]
    annassign_memory_full_suffix_post) >>
  (impl_tac >- (simp[Abbr `out`,venomInstTheory.mk_inst_def] >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- (qpat_assum `type_memory_bytes old typ = type_memory_size tyv`
      (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
    conj_tac >- (rpt strip_tac >>
      qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _` drule >>
      disch_then (qx_choose_then `v` (strip_assume_tac o REWRITE_RULE [expr_post_def])) >>
      gvs[]) >>
    qpat_assum `!aid off len i. FLOOKUP s0.vs_allocas _ = _ /\ _ ==> i IN tn0.t_mem`
      mp_tac >> POP_ASSUM_LIST (K all_tac) >> metis_tac[ADD_COMM])) >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "pure"
QED

Resume annassign_widened_full_execution[pure]:
  markerLib.RESUME_TAC >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`Gu`,`out`,`INL ()`,`u`,`tu`] >>
  conj_tac >- first_assum MATCH_ACCEPT_TAC >>
  gen_tac >> disch_tac >> conj_tac >- first_assum MATCH_ACCEPT_TAC >>
  `out with gas_obs := [] = out` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `!H. valid_horizon cx st0 H out.storage_trace ==> _` drule >>
  simp[ADD_COMM] >> strip_tac >>
  `return_buf_sep d ce out u` by
    (`MAP FDOM (sc::rest) = MAP FDOM es.scopes` by
       (qpat_assum `mid.scopes = sc::rest` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
     irule annassign_memory_return_buf_sep >>
     qpat_assum `FLOOKUP ce.ce_vars id = SOME (PtrVar (Var p) (type_memory_size tyv))`
       (irule_at Any) >>
     qpat_assum `FLOOKUP u.vs_allocas _ = SOME (w2n w,_)` (irule_at Any) >>
     qexistsl_tac [`st0`,`sc`,`sa`,`s0`,`rest`,`old`,`func`,`es`,
       `<|assignable := T; type := tyv; value := x; popped := []|>`,`cx`,`ctx`] >>
     simp[Abbr `out`]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!aid off len i. FLOOKUP s0.vs_allocas _ = _ /\ _ /\ _ /\ _ /\ _ /\
    i IN tu.t_mem ==> i IN tn0.t_mem` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> metis_tac[ADD_COMM]
QED

Finalise annassign_widened_full_execution
