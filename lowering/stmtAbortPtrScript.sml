(*
 * Pointer-checked aborts with no data: REVERT 0 0 and INVALID, and the
 * bare and unreachable raise, the twin of stmtSimRaise's compile_raise_frag
 * over stmt_frag_ptr.
 *
 * TOP-LEVEL:
 *   ptr_inst_ok_abort_zero    -- REVERT 0 0 and INVALID pass the check
 *   emit_abort_zero_path_ptr  -- such an emitted abort is a checked path
 *   compile_raise_frag_ptr    -- raise with no reason
 *)
Theory stmtAbortPtr
Ancestors
  bodyPtrDefs fragGasPathPtr gasCount stmtSimDefs stmtSimProps exprSimDefs loweringPosts
  fragExec fragFuel stmtLowering compileEnv emitHelper emitHelperProps
  ptrSafeRun ptrDiscipline codegenRel contextCodegenRel
  abiBuiltinAllocation allocationPtr fragGasSeqPtr fragExecPtr stmtSimDeclPath
  exprLoweringProps stmtReasonMemory vyperStorageFootprint
  vyperInterpreter vyperState venomInst venomState venomExecSemantics
Libs
  monadsyntax

(* REVERT 0 0 and INVALID read and write no memory and take no tainted
   operand, and their step aborts. *)
Theorem ptr_inst_ok_abort_zero:
  !D fuel ctx fn G tn s id opc ops.
    ((opc = REVERT /\ ops = [Lit 0w; Lit 0w]) \/ (opc = INVALID /\ ops = [])) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
    ptr_inst_ok D 0 fuel ctx fn G tn (mk_inst id opc ops []) s
Proof
  rpt strip_tac >> gvs[]
  >- (qspecl_then [`id`, `s`] strip_assume_tac step_revert_zero >>
      gvs[mk_inst_def, ptr_inst_ok_def, step_inst_non_invoke] >>
      simp[access_ok_def, taint_ok_def, allocas_from_def, op_taint_def,
           source_memory_write_ranges_def, source_memory_read_ranges_def,
           memory_range_of_operands_def, eval_operand_def] >>
      metis_tac[op_taint_def]) >>
  qspecl_then [`id`, `s`] strip_assume_tac step_invalid >>
  gvs[mk_inst_def, ptr_inst_ok_def, step_inst_non_invoke] >>
  simp[access_ok_def, taint_ok_def, allocas_from_def,
       source_memory_write_ranges_def, source_memory_read_ranges_def]
QED

(* emit_abort_zero_path with the pointer check: the ghost stays. *)
Theorem emit_abort_zero_path_ptr:
  emit_inst opc ops [] sa = ((), sb) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted /\
  opc <> INVOKE /\ opc <> GAS /\
  ptr_inst_ok D 0 0 ctx func G tn (mk_inst sa.cs_next_id opc ops []) s /\
  step_inst_base (mk_inst sa.cs_next_id opc ops []) s = Abort a t ==>
  gas_path_ptr F D 0 ctx func PG G tn s 0 G tn (Abort a t)
Proof
  strip_tac >> drule emit_inst_extends >> strip_tac >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb (LENGTH sa.cs_current_insts) =
    SOME (mk_inst sa.cs_next_id opc ops [])` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  irule (cj 3 gas_path_ptr_rules) >> simp[exit_result_def] >>
  rewrite_tac[gas_path_ptr_edge_def] >> simp[] >>
  qexists_tac `0` >>
  simp[step_inst_non_invoke, mk_inst_def, gas_count_step_def,
       exit_result_def, ptr_safe_step_def] >>
  gvs[mk_inst_def]
QED

Theorem compile_empty_revert_ptr_path[local]:
  compile_empty_revert sa = ((),sb) /\ fn_has_code sa sb func /\
  stmt_state_rel H ctx func cenv cx es s /\ ~ctx_has_dalloca ctx /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?G' tn' t. !D. gas_path_ptr F D 0 ctx func PG G tn s 0 G' tn' (Abort Revert_abort t)
Proof
  simp[compile_empty_revert_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  rename1 `compile_alloc_buffer 0 sa = (buf,sm)` >>
  `ci_mono sa sm /\ ci_mono sm sb` by
    (conj_tac
     >- (qpat_assum `compile_alloc_buffer 0 sa = _` (fn code =>
           SUBST1_TAC (SYM (REWRITE_RULE [pairTheory.SND] (Q.AP_TERM `SND` code)))) >>
         MATCH_ACCEPT_TAC ci_mono_compile_alloc_buffer) >>
     qpat_assum `emit_inst REVERT _ [] sm = _` (fn code =>
       SUBST1_TAC (SYM (REWRITE_RULE [pairTheory.SND] (Q.AP_TERM `SND` code)))) >>
     MATCH_ACCEPT_TAC ci_mono_emit_inst) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[ci_mono_def, fn_has_code_split] >>
  drule abi_builtin_alloc_buffer_shape >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emit_op_extends >> strip_tac >>
  qabbrev_tac `p = STRING #"%" (toString sa.cs_next_var)` >>
  qabbrev_tac `A = mk_inst sa.cs_next_id ALLOCA [Lit 0w] [p]` >>
  `sm.cs_current_insts = sa.cs_current_insts ++ [A] /\
    sm.cs_current_bb = sa.cs_current_bb` by
    fs[Abbr `A`, Abbr `p`, same_blocks_def] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME A` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `MEM A (fn_insts func)` by
    (irule lookup_block_get_instruction_fn_insts >>
     qexistsl_tac [`bb`, `s.vs_inst_idx`, `sa.cs_current_bb`] >> simp[]) >>
  `not_local_ptr cenv es.scopes p` by
    (simp[Abbr `p`] >> irule local_ptrs_reserved_fresh >> qexists_tac `sa` >> simp[]) >>
  `A.inst_opcode = ALLOCA /\ A.inst_operands = [Lit (n2w 0)] /\ A.inst_outputs = [p] /\
    0 < dimword (:256)` by simp[Abbr `A`, mk_inst_def, wordsTheory.dimword_def] >>
  drule_all for_alloca_state >> strip_tac >>
  rename1 `step_inst_base A s = OK raw` >>
  qabbrev_tac `u = raw with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `Gu = step_prov PG G A raw` >>
  qabbrev_tac `tu = step_taint A s raw tn` >>
  `ptr_covers Gu tu p raw 0` by
    (mp_tac (Q.SPECL [`ctx`,`func`,`cenv`,`cx`,`es`,`s`,`sa.cs_next_id`,`0`,`p`,
       `raw`,`PG`,`G`,`tn`] alloca_step_ptr_covers) >>
     fs[Abbr `Gu`, Abbr `tu`, Abbr `A`]) >>
  `!D. ptr_inst_ok D 0 0 ctx func G tn A s` by
    simp[Abbr `A`, ptr_inst_ok_alloca] >>
  `!D. gas_path_ptr_edge F D 0 ctx func PG G tn s 0 Gu tu (OK u)` by
    (gen_tac >> mp_tac (Q.INST [`i` |-> `A`, `fn` |-> `func`,
        `u` |-> `raw`, `lo` |-> `0`] (Q.INST [`retaint` |-> `F`] straight_line_ptr_edge)) >>
     simp[Abbr `u`, Abbr `Gu`, Abbr `tu`, is_terminator_def]) >>
  `eval_operand (Var p) u = SOME w /\ op_taint tu (Var p) = {}` by
    (conj_tac >- fs[Abbr `u`, eval_operand_def, lookup_var_def] >>
     fs[ptr_covers_def]) >>
  `step_inst_base (mk_inst sm.cs_next_id REVERT [Var p; Lit 0w] []) u =
    Abort Revert_abort (revert_state (set_returndata [] u))` by
    simp[stmtReasonMemoryTheory.step_revert_eq, eval_operand_def] >>
  `!D. gas_path_ptr F D 0 ctx func PG Gu tu u 0 Gu tu
        (Abort Revert_abort (revert_state (set_returndata [] u)))` by
    (gen_tac >> irule emit_abort_zero_path_ptr >>
     conj_tac >- simp[Abbr `u`] >>
     qexistsl_tac [`REVERT`,`[Var p; Lit 0w]`,`sm`,`sb`] >>
     simp[] >>
     conj_tac >- simp[Abbr `u`] >>
     gvs[ptr_inst_ok_def, step_inst_non_invoke, mk_inst_def, access_ok_def,
         taint_ok_def, allocas_from_def, source_memory_write_ranges_def,
         source_memory_read_ranges_def, memory_range_of_operands_def, eval_operand_def] >>
     conj_tac >- simp[Abbr `u`, arithmeticTheory.ADD1] >>
     gen_tac >> Cases_on `op = Var p` >> Cases_on `op = Lit 0w` >>
     fs[op_taint_def]) >>
  qexistsl_tac [`Gu`,`tu`,`revert_state (set_returndata [] u)`] >> gen_tac >>
  qpat_assum `!D. gas_path_ptr_edge F D 0 ctx func PG G tn s 0 Gu tu (OK u)`
    (qspec_then `D` (mp_then Any mp_tac (cj 2 gas_path_ptr_rules))) >> simp[]
QED

(* compile_raise_frag with the pointer check. *)
Theorem compile_raise_frag_ptr:
  !d ctx PG func cx lctx RetQ cenv ty rk es.
    (rk = RaiseBare \/ rk = RaiseUnreachable) ==>
    stmt_frag_ptr d ctx PG func cx lctx RetQ cenv
      (stmt_env cenv lctx ty (Raise rk)) (eval_stmt cx (Raise rk)) es
Proof
  rpt gen_tac >> strip_tac >>
  simp[stmt_frag_ptr_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `stmt_env _ _ _ _ _ = _` mp_tac >>
  simp[stmt_env_def, declare_stmt_local_def, compile_stmt_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def]
  >- (Cases_on `compile_empty_revert sa` >> simp[oneTheory.one] >> strip_tac >> gvs[] >>
      reverse (Cases_on `storage_trace_domain cx st0 es.storage_trace`)
      >- (rewrite_tac[gas_outcome_ptr_def] >> qexists_tac `[]` >> disj1_tac >>
          irule gasStorageTheory.gas_bad_storage_at_initial >>
          simp[vyperStorageTraceTheory.evaluate_storage_trace_frame]) >>
      `stmt_state_rel (storage_trace_horizon es.storage_trace) ctx func cenv cx es s0` by
        (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> _`
           (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
         fs[storage_trace_domain_def]) >>
      drule_all compile_empty_revert_ptr_path >> strip_tac >>
      qpat_assum `!tn PG G. ?G' tn' t. !D. gas_path_ptr F D _ _ _ PG G tn _ _ G' tn' _`
        (qspecl_then [`tn0`,`PG`,`G0`] strip_assume_tac) >>
      rewrite_tac[gas_outcome_ptr_def] >> qexists_tac `[]` >>
      disj2_tac >> disj1_tac >>
      simp[gas_summary_ptr_at_def, Once evaluate_def, raise_def] >>
      qexistsl_tac [`INR (AssertException "")`,`es`,`G'`,`tn'`,`Abort Revert_abort t`] >>
      simp[exit_result_def, stmt_exit_ptr_def, halt_exit_def, expr_exit_def]) >>
  qmatch_goalsub_abbrev_tac `emit_inst opc ops [] sa` >>
  Cases_on `emit_inst opc ops [] sa` >> rename1 `_ = (u, sm)` >>
  Cases_on `u` >> simp[] >> strip_tac >> gvs[] >>
  rewrite_tac[gas_outcome_ptr_def] >> qexists_tac `[]` >>
  disj2_tac >> disj1_tac >>
  simp[gas_summary_ptr_at_def, Once evaluate_def, raise_def] >>
  qmatch_goalsub_abbrev_tac `AssertException msg` >>
  qexistsl_tac [`INR (AssertException msg)`, `es`, `G0`, `tn0`] >>
  fs[markerTheory.Abbrev_def] >>
  `?a t. step_inst_base (mk_inst sa.cs_next_id opc ops []) s0 = Abort a t /\
         expr_exit (INR (AssertException msg) : unit + exception) (Abort a t)` by
    (simp[expr_exit_def] >> metis_tac[step_revert_zero, step_invalid]) >>
  qexists_tac `Abort a t` >>
  `!D. gas_path_ptr F D 0 ctx func PG G0 tn0 s0 0 G0 tn0 (Abort a t)` by
    (gen_tac >> irule emit_abort_zero_path_ptr >> simp[] >>
     qexistsl_tac [`opc`, `ops`, `sa`, `sb`] >> simp[] >>
     irule ptr_inst_ok_abort_zero >> simp[]) >>
  simp[exit_result_def, stmt_exit_ptr_def, halt_exit_def] >> gvs[]
QED

