(* Break, continue and no-reason raise use only their real compiler action
 * to construct the execution path.  The shadow action remains arbitrary.
 *)
Theory bodyFullExitActions
Ancestors
  bodyFullShared bodyFullHashKeccakFixed bodyFullPreds bodySimFull gasOutcomeFullCompose
  gasOutcomeFull fragGasEmitCtrl fragGasOriginPtr fragGasOrigin
  gasShadowState gasShadow bodyPtrDefs bodyMemoryDefs
  stmtSimProps stmtSimDefs exprSimDefs
  loweringPosts gasExemptCert fragGasPathPtr fragExec ptrDiscipline gasContext
  emitHelper emitHelperProps exprLoweringProps stmtLowering exprLowering
  compileEnv allocaHistory vyperStorageFootprint vyperStorageTrace
  vyperInterpreter vyperState vyperValue venomExecSemantics venomInst
  venomState list staticWriteExit bodyFullAllocaFresh fragGasOriginPtrLoop stmtReasonMemory
  createSizeExit memSafeRun gasEvents gasCount contextCodegenRel codegenRel unitTransformDefs ptrSafeRun
Libs
  monadsyntax horizonTypeLib

Theorem compile_loop_jump_frag_full_action:
  !DF lo d ctx shadow_ctx PG func shadow_func cx lctx RetQ cenv ty st es shadow_action.
    (st = Break \/ st = Continue) ==>
    stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [st]) (stmt_env cenv lctx ty st) shadow_action
      (eval_stmt cx st) es
Proof
  rpt gen_tac >>
  disch_then (DISJ_CASES_THEN SUBST_ALL_TAC) >> (
  pure_rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `lctx`
  >- (gvs[gas_admissible_def] >>
      first_x_assum (qspec_then `es.gas_obs` mp_tac) >>
      simp[Once evaluate_def, raise_def, stmt_res_ok_def]) >>
  rename1 `InLoop ex inc` >>
  qmatch_goalsub_abbrev_tac `eval_stmt cx st` >>
  qabbrev_tac `lbl = if st = Break then ex else inc` >>
  qabbrev_tac `exc = if st = Break then BreakException
                     else ContinueException` >>
  `eval_stmt cx st = raise exc` by
    (gvs[Abbr `exc`, Abbr `st`] >> simp[FUN_EQ_THM, Once evaluate_def]) >>
  `cenv' = cenv /\ emit_inst JMP [Label lbl] [] sa = ((), sb)` by
    (qpat_x_assum `stmt_env _ _ _ _ sa = _` mp_tac >>
     gvs[Abbr `lbl`, Abbr `st`] >>
     simp[stmt_env_def, declare_stmt_local_def, comp_ignore_bind_def,
          comp_bind_def, compile_stmt_def, comp_return_def] >>
     pairarg_tac >> simp[]) >>
  drule emit_inst_extends >> strip_tac >>
  `return_buf_frame d cenv sb s0` by
    (irule return_buf_frame_frame >> qexistsl_tac [`cenv`, `s0`, `sa`] >>
     simp[]) >>
  `alloca_history func (jump_to lbl s0)` by
    (irule alloca_history_jump >> simp[jump_to_def] >> metis_tac[]) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G0`, `es`, `INR exc`, `jump_to lbl s0`, `tn0`] >>
  simp[raise_def] >> qx_gen_tac `H` >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `allocas_from lo s0` by fs[ghost_inv_at_def] >>
  conj_tac >- (irule emit_jmp_origin_ptr >> simp[] >> metis_tac[]) >>
  `stmt_state_rel H ctx func cenv cx (es with gas_obs := []) (jump_to lbl s0)`
    by (simp[stmt_state_rel_jump_to] >> drule msg_gas_state_frame >>
        disch_then (qspecl_then [`s0.vs_gas_readings`, `s0.vs_inst_idx`, `[]`]
          mp_tac) >>
        simp[NoAsms]) >>
  `storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (`(es with gas_obs := []).accounts = es.accounts /\
      (es with gas_obs := []).tStorage = es.tStorage` by simp[] >>
     metis_tac[storage_well_formed_on_backends]) >>
  `alloca_frame cenv es sa s0 cenv (es with gas_obs := []) (jump_to lbl s0)`
    by (irule alloca_frame_same >> simp[jump_to_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp (jump_to lbl s0)` by
    metis_tac[stmt_state_rel_allocas_below_fmp] >>
  qexists_tac `cenv` >>
  simp[stmt_lands_def, cenv_top_ext_refl, ghost_inv_at_jump_to,
       return_buf_frame_jump_to, return_buf_sep_jump, return_buf_sep_gas_obs] >>
  gvs[Abbr `lbl`, Abbr `exc`, Abbr `st`, jump_to_def, lookup_var_def,
      ctor_immutable_kept_def] >>
  fs[ghost_sites_placed_def] >> first_assum ACCEPT_TAC)
QED

Theorem compile_empty_revert_origin_ptr:
  compile_empty_revert sa = ((),sb) /\ fn_has_code sa sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  stmt_state_rel (H:(bool # bytes32 # type_value) list # num list)
    ctx func cenv cx es s /\ alloca_history func s /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?u G' tn'. !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (Abort Revert_abort u,G',tn')
Proof
  simp[compile_empty_revert_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  rename1 `compile_alloc_buffer 0 sa = (buf,sm)` >>
  `cs_extends sa sm /\ cs_extends sm sb` by
    metis_tac[ci_mono_compile_alloc_buffer, ci_mono_emit_inst, ci_mono_def, pairTheory.SND] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by metis_tac[fn_has_code_split] >>
  `0 < dimword (:256)` by simp[wordsTheory.dimword_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    metis_tac[stmt_state_rel_allocas_below_fmp] >>
  drule_all (horizonTypeLib.at_horizon (REWRITE_RULE []
      (Q.INST [`retaint` |-> `F`] alloc_buffer_origin_ptr_path_exact))) >>
  disch_then (qspecl_then [`tn`,`explicit`,`PG`,`G`] strip_assume_tac) >>
  rename1 `buf.buf_operand = Var p` >>
  rename1 `lookup_var p t = SOME w` >>
  `eval_operand (Var p) t = SOME w /\ op_taint tn' (Var p) = {} /\ ~t.vs_halted` by
    (simp[eval_operand_def] >> fs[ptr_covers_def, venom_state_component_equality]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (`stmt_state_rel H ctx func cenv cx es t` by
       (qpat_assum `!H'. stmt_state_rel H' _ _ _ _ _ s ==> _` irule >> first_assum ACCEPT_TAC) >>
     qpat_assum `stmt_state_rel H ctx func cenv cx es t`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_allocas_below_fmp)) >>
  qpat_x_assum `buf.buf_operand = Var p` SUBST_ALL_TAC >>
  qexistsl_tac [`revert_state (set_returndata [] t)`,`G'`,`tn'`] >>
  gen_tac >> irule gas_origin_ptr_path_trans >>
  qexistsl_tac [`G'`,`t`,`tn'`] >> simp[] >>
  drule emit_inst_extends >> strip_tac >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb t.vs_inst_idx = SOME (mk_inst sm.cs_next_id REVERT [Var p; Lit 0w] [])` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  irule exit_inst_origin_ptr >> simp[exit_result_def] >>
  qexists_tac `mk_inst sm.cs_next_id REVERT [Var p; Lit 0w] []` >>
  simp[step_inst_non_invoke, step_revert_eq, mk_inst_def, exit_result_def,
       gas_events_step_def, gas_count_step_def, mem_safe_step_non_invoke,
       inst_mem_below_frontier_def, inst_dload_in_section_def,
       source_memory_write_ranges_def, source_memory_read_ranges_def,
       memory_range_of_operands_def, eval_operand_def, ptr_inst_ok_def,
       access_ok_def, taint_ok_def] >>
  fs[mk_inst_def] >>
  gen_tac >> Cases_on `op = Var p` >> Cases_on `op = Lit 0w` >> gvs[op_taint_def]
QED

Theorem compile_raise_frag_full_action:
  !DF lo d ctx shadow_ctx PG func shadow_func cx lctx RetQ cenv ty rk es shadow_action.
    (rk = RaiseBare \/ rk = RaiseUnreachable) ==>
    stmt_frag_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cx lctx RetQ cenv
      (bodyPtrDefs$stmts_accesses cenv.ce_modules [Raise rk]) (stmt_env cenv lctx ty (Raise rk)) shadow_action
      (eval_stmt cx (Raise rk)) es
Proof
  rpt gen_tac >>
  disch_then (DISJ_CASES_THEN SUBST_ALL_TAC) >> (
  pure_rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >> strip_tac)
  >- suspend "bare" >>
  qpat_x_assum `stmt_env _ _ _ _ sa = _` mp_tac >>
  simp[stmt_env_def, declare_stmt_local_def, compile_stmt_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  qmatch_goalsub_abbrev_tac `emit_inst opc ops [] sa` >>
  Cases_on `emit_inst opc ops [] sa` >> rename1 `_ = (u, sm)` >>
  Cases_on `u` >> simp[] >> strip_tac >> gvs[] >>
  fs[markerTheory.Abbrev_def] >>
  qmatch_goalsub_abbrev_tac `eval_stmt cx (Raise rk)` >>
  `?msg. !st. eval_stmt cx (Raise rk) st = (INR (AssertException msg), st) /\
              (opc = INVALID ==> msg = "UNREACHABLE")` by
    simp[Abbr `rk`, Once evaluate_def, raise_def] >>
  `?a t. step_inst_base (mk_inst sa.cs_next_id opc ops []) s0 = Abort a t /\
         expr_exit (INR (AssertException msg) : unit + exception) (Abort a t)` by
    (gvs[expr_exit_def] >> metis_tac[step_revert_zero, step_invalid]) >>
  `create_size_exit_ok ctx (INR (AssertException msg) : unit + exception) (Abort a t)` by
    (irule emit_abort_create_size_exit_ok >>
     qexistsl_tac [`func`, `opc`, `ops`, `s0`, `sa`, `sb`] >> simp[]) >>
  irule gas_outcome_full_mods_exit >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G0`, `es`, `Abort a t`, `INR (AssertException msg)`, `tn0`] >>
  simp[exit_result_def] >> qx_gen_tac `H` >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `allocas_from lo s0` by fs[ghost_inv_at_def] >>
  conj_tac >- (irule emit_abort_origin_ptr >> simp[] >> metis_tac[]) >>
  mp_tac (DISCH_ALL (Q.ISPECL
    [`INR (AssertException msg) : unit + exception`,
     `H : (bool # bytes32 # type_value) list # num list`,
     `cx.txn.target`, `es.requests`]
    (UNDISCH (Q.INST [`a` |-> `a`, `t` |-> `t`, `func` |-> `func`,
    `s` |-> `s0`, `sa` |-> `sa`, `sb` |-> `sb`,
      `opc` |-> `opc`, `ops` |-> `ops`, `ctx` |-> `ctx`] emit_abort_exit_facts)))) >>
  (impl_tac >- simp[]) >>
  strip_tac >> gvs[stmt_exit_ptr_def, halt_exit_def]
QED

Resume compile_raise_frag_full_action[bare]:
  `!st. eval_stmt cx (Raise RaiseBare) st = (INR (AssertException ""), st)` by
    simp[Once evaluate_def, raise_def] >>
  reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
  >- (irule gas_outcome_full_mods_bad_nil >> simp[]) >>
  `compile_empty_revert sa = ((),sb)` by
    (qpat_x_assum `stmt_env _ _ _ _ sa = _` mp_tac >>
     simp[stmt_env_def, declare_stmt_local_def, compile_stmt_def, comp_bind_def,
          comp_ignore_bind_def, comp_return_def] >>
     Cases_on `compile_empty_revert sa` >> simp[oneTheory.one]) >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then strip_assume_tac) >>
  `allocas_from lo s0 /\ lo <= s0.vs_alloca_next` by fs[ghost_inv_at_def] >>
  drule_all compile_empty_revert_origin_ptr >>
  disch_then (qspecl_then [`tn0`,`gas_explicit_sites ctx shadow_ctx`,`PG`,`G0`] strip_assume_tac) >>
  irule gas_outcome_full_mods_exit >> simp[exit_result_def] >>
  qexistsl_tac [`G'`,`es`,`Abort Revert_abort u`,`INR (AssertException "")`,`tn'`] >>
  simp[exit_result_def, create_size_exit_ok_def, static_write_exit_non_exhalt,
       stmt_exit_ptr_def, halt_exit_def, expr_exit_def]
QED

Finalise compile_raise_frag_full_action
