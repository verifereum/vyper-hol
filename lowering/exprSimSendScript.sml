(*
 * Expression simulation: send (#636, Calls row 2)
 *
 * send(to, value[, gas=g]) lowers its word operands with lower_value, left
 * to right (lower_word_args at each operand's own type), then allocates
 * two empty buffers for CALL and asserts the success word. The result is
 * StackValue NoneT (Lit 0w). In
 * oracle mode the CALL takes the same outcome as the source's eval_send
 * (extCallOracleStep's send_call_oracle_step): on success both adopt it and
 * state_rel holds after, on failure the source raises "send failed" and
 * the ASSERT of the 0w success word aborts.  In a static frame, nonzero
 * value instead faults at CALL after all operands run.  expr_sim_inv's
 * outcomes_accounts_typed rules out the source's
 * "call outcome accounts" error, which Venom does not make.  The NoneV
 * result occupies no bytes, so expr_val_at holds of it wherever Lit 0w
 * points.
 *
 * TOP-LEVEL:
 *   compile_send_case — send's expr_sim_case and expr_vv_case from its
 *     operands' exprs_case, for compile_expr_sim and the body simulation;
 *     compile_send_case_sim, expr_vv_ok of send, follows
 *
 * Helpers:
 *   compile_expr_call, compile_expr_send, compile_expr_send_stack — the
 *     compile side
 *   eval_expr_send_cases, eval_send_value, eval_send_read,
 *     eval_expr_send_value,
 *     take_call_outcome_typed,
 *     eval_send_outcome_typed, address_typed_dest, uint256_typed_dest — the
 *     source side
 *   expr_body_pre_send_arg, send_pre_types, typed_args_ready_inv — the
 *     operands
 *   send_tail_shape, send_tail_frag, expr_post_none_intro — the CALL and
 *     the ASSERT
 *)

Theory exprSimSend
Ancestors
  exprSimSource
  exprSimHypsDefs
  exprSimDefs exprSimStack
  loweringPosts
  allocLimits
  list pair vyperMisc fragExec loweringSlice  exprSimHyps exprSimWordArgs
  gasOutcome gasSummary gasSummaryCompose gasExemptCert fragGasPath fragGasMode
  vyperStorageFootprint vyperStorageTrace vyperFiniteStoragePreservation
  exprSimPrecompiles exprSimOperators exprSimOperands exprSimAccounts
  exprSimAlloc exprSimHashBoundary
  loweringHalt
  extCallOracleStep exprCallbackContracts exprCallBounds exprLowering builtinSystem
  exprLoweringProps emitHelper compileEnv loweringStateRelDefs localPtrsProps valueEncoding valueEncodingDefs
  memoryValueFrame valueEncodingProofs
  vyperAST vyperInterpreter vyperCallOutcomeFrame vyperCallOutcomeProps vyperCallFrame vyperState vyperValue vyperTyping
  vyperTypeSystem vyperTypeCallGraph vyperCallOutcome extCallOracle
  vyperRuntimeAccounts vyperTypeInvariants vyperEvalExprPreservesScopesDom
  venomCallOracleDefs venomExecSemantics venomInst venomState
Libs
  pairLib

(* ===== The compile side ===== *)

Theorem compile_expr_call:
  !cenv ty ann target args dflt st.
    compile_expr cenv ty (Call ann target args dflt) st =
    compile_call compile_expr cenv ann ty target args dflt st
Proof
  rpt gen_tac >>
  simp[Once (CONJUNCT1 compile_expr_raw_def), compile_expr_body_def,
       expr_type_def, compile_call_child_calls] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED

Theorem compile_expr_send_stack:
  !cenv ty ann has_gas args dflt sa vv sb.
    compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa = (vv, sb) ==>
    vv = StackValue ann (Lit 0w)
Proof
  rpt gen_tac >> simp[compile_expr_call, compile_call_def] >>
  BasicProvers.every_case_tac >> rpt (pairarg_tac >> gvs[])
QED

Theorem compile_expr_send:
  !cenv ty ann has_gas args dflt sa vv sb.
    MAP expr_type args =
      BaseT AddressT :: BaseT (UintT 256) ::
      (if has_gas then [BaseT (UintT 256)] else []) /\
    compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa = (vv, sb) ==>
    ?addr_op val_op gas_op sm.
      lower_word_args cenv expr_type args sa =
        ([addr_op; val_op] ++ (if has_gas then [gas_op] else []), sm) /\
      (~has_gas ==> gas_op = Lit 0w) /\
      compile_send addr_op val_op gas_op sm = ((), sb)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_expr _ _ _ _ = _` mp_tac >>
  simp[compile_expr_call, compile_call_def] >>
  `LENGTH args = if has_gas then 3 else 2` by
    (`LENGTH (MAP expr_type args) = if has_gas then 3 else 2` by
       (asm_rewrite_tac[] >> Cases_on `has_gas` >> simp[]) >>
     fs[]) >>
  `?a v gs. args = a::v::gs /\ LENGTH gs = (if has_gas then 1 else 0)` by
    (Cases_on `has_gas` >> gvs[LENGTH_EQ_NUM_compute]) >>
  gvs[] >>
  `gs = [] \/ ?g. gs = [g]` by
    (Cases_on `gs` >> gvs[] >> Cases_on `t` >> gvs[AllCaseEqs()]) >>
  gvs[lower_word_args_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  Cases_on `has_gas` >> gvs[oneTheory.one]
QED

Theorem send_tail_shape:
  emit_op CALL ops sm = (success, s3) /\ emit_void ASSERT [success] s3 = (u, sb) ==>
  ?out. success = Var out /\ out = STRING #"%" (toString sm.cs_next_var) /\
    sb.cs_blocks = sm.cs_blocks /\ sb.cs_current_bb = sm.cs_current_bb /\
    sb.cs_next_var = sm.cs_next_var + 1 /\
    sb.cs_current_insts = sm.cs_current_insts ++
      [mk_inst sm.cs_next_id CALL ops [out];
       mk_inst (sm.cs_next_id + 1) ASSERT [Var out] []] /\
    cs_extends sm sb
Proof
  simp[emit_op_def, emit_void_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  strip_tac >> gvs[] >>
  simp[cs_extends_def, rich_listTheory.IS_PREFIX_APPEND]
QED

Theorem compile_send_buffer_tail:
  compile_send addr_op val_op gas_op st = ((),sb) ==>
  ?args_buf sa ret_buf sr success sc.
    compile_alloc_buffer 0 st = (args_buf,sa) /\
    compile_alloc_buffer 0 sa = (ret_buf,sr) /\
    emit_op CALL [gas_op; addr_op; val_op; args_buf.buf_operand; Lit 0w;
                  ret_buf.buf_operand; Lit 0w] sr = (success,sc) /\
    emit_void ASSERT [success] sc = ((),sb)
Proof
  Cases_on `compile_alloc_buffer 0 st` >>
  rename1 `compile_alloc_buffer 0 st = (args_buf,sa)` >>
  Cases_on `compile_alloc_buffer 0 sa` >>
  rename1 `compile_alloc_buffer 0 sa = (ret_buf,sr)` >>
  Cases_on `emit_op CALL [gas_op;addr_op;val_op;args_buf.buf_operand;Lit 0w;
                         ret_buf.buf_operand;Lit 0w] sr` >>
  simp[compile_send_def, comp_bind_def, pairTheory.UNCURRY, LET_THM]
QED

Theorem compile_send_mono:
  compile_send addr_op val_op gas_op st = ((),sb) ==> ci_mono st sb
Proof
  strip_tac >> drule compile_send_buffer_tail >> strip_tac >>
  qpat_assum `compile_alloc_buffer 0 st = _` (fn th =>
    assume_tac (REWRITE_RULE [th, pairTheory.SND]
      (Q.SPECL [`0`,`st`] ci_mono_compile_alloc_buffer))) >>
  qpat_assum `compile_alloc_buffer 0 sa = _` (fn th =>
    assume_tac (REWRITE_RULE [th, pairTheory.SND]
      (Q.SPECL [`0`,`sa`] ci_mono_compile_alloc_buffer))) >>
  qpat_assum `emit_op CALL _ sr = _` (fn th =>
    assume_tac (REWRITE_RULE [th, pairTheory.SND] (Q.SPECL [`CALL`,
    `[gas_op;addr_op;val_op;args_buf.buf_operand;Lit 0w;ret_buf.buf_operand;Lit 0w]`,
    `sr`] ci_mono_emit_op))) >>
  qpat_assum `emit_void ASSERT _ sc = _` (fn th =>
    assume_tac (REWRITE_RULE [th, pairTheory.SND]
      (Q.SPECL [`ASSERT`,`[success]`,`sc`] ci_mono_emit_void))) >>
  irule ci_mono_trans >> qexists_tac `sc` >> asm_rewrite_tac[] >>
  irule ci_mono_trans >> qexists_tac `sr` >> asm_rewrite_tac[] >>
  irule ci_mono_trans >> qexists_tac `sa` >> asm_rewrite_tac[]
QED

(* ===== The source side ===== *)

Theorem eval_expr_send_cases:
  !cx ann has_gas args dflt es res es'.
    LENGTH args = (if has_gas then 3 else 2) /\
    (do r <- eval_expr cx (Call ann (Send has_gas) args dflt);
        read_result cx r od) es = (res, es') ==>
    (?exc. eval_exprs cx args es = (INR exc, es') /\ res = INR exc) \/
    ?vs es1. eval_exprs cx args es = (INL vs, es1) /\
             (do tv <- eval_send cx has_gas vs; read_result cx tv od) es1 =
               (res, es')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `bind _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, return_def, raise_def] >>
  Cases_on `eval_exprs cx args es` >>
  rename1 `eval_exprs cx args es = (rr, es1)` >>
  Cases_on `rr` >> simp[]
QED

Theorem eval_send_value:
  !cx has_gas vs st tv st'.
    eval_send cx has_gas vs st = (INL tv, st') ==> ?v. tv = Value v
Proof
  rpt strip_tac >> drule eval_send_success_value >> simp[]
QED

(* Reading send's result: send returns a value, which reads as itself. *)

Theorem eval_send_read:
  !cx has_gas vs st res st'.
    (do tv <- eval_send cx has_gas vs; read_result cx tv od) st =
      (res, st') ==>
    ?r. eval_send cx has_gas vs st = (r, st') /\
        (!v. r = INL (Value v) ==> res = INL v) /\
        (!exc. r = INR exc ==> res = INR exc)
Proof
  rpt gen_tac >>
  Cases_on `eval_send cx has_gas vs st` >>
  rename1 `eval_send _ _ _ _ = (rr, st1)` >>
  Cases_on `rr` >> simp[bind_def] >> strip_tac >> gvs[] >>
  drule eval_send_value >> strip_tac >> gvs[read_result_def, return_def]
QED

Theorem eval_expr_send_value:
  !cx ann has_gas args dflt es tv es'.
    eval_expr cx (Call ann (Send has_gas) args dflt) es = (INL tv, es') ==>
    ?v. tv = Value v
Proof
  rpt gen_tac >>
  simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, return_def, raise_def] >>
  Cases_on `eval_exprs cx args es` >>
  rename1 `eval_exprs cx args es = (rr, es1)` >>
  Cases_on `rr` >> rw[] >> drule eval_send_value >> simp[]
QED

(* take_call_outcome raises "call outcome accounts" only for a successful
   outcome whose accounts are not runtime well typed: not one of the
   remaining outcomes, by outcomes_accounts_typed, nor a computed
   precompile's, which keeps the current accounts. *)

Theorem take_call_outcome_typed:
  !target cd vo st gas_cap.
    outcomes_accounts_typed st.outcomes /\
    accounts_runtime_well_typed st.accounts ==>
    FST (take_call_outcome gas_cap target cd vo st) <>
      INR (Error (RuntimeError "call outcome accounts"))
Proof
  rpt gen_tac >> strip_tac >>
  simp[take_call_outcome_def, take_request_outcome_def] >> Cases_on `st.outcomes` >> simp[] >>
  rename1 `st.outcomes = SOME os` >> Cases_on `os` >> simp[] >>
  pairarg_tac >> simp[] >> rw[] >>
  gvs[outcomes_accounts_typed_def, take_outcome_def] >>
  Cases_on `computed_precompile (call_outcome_request target cd vo st)` >>
  gvs[AllCaseEqs(), failed_outcome_def, call_outcome_request_def]
QED

Theorem eval_send_outcome_typed:
  !cx has_gas to_v amount_v gas_vs es res es' os a n.
    es.outcomes = SOME os /\ outcomes_accounts_typed es.outcomes /\
    accounts_runtime_well_typed es.accounts /\
    dest_AddressV to_v = SOME a /\ dest_NumV amount_v = SOME n /\
    LENGTH gas_vs = (if has_gas then 1 else 0) /\
    eval_send cx has_gas (to_v :: amount_v :: gas_vs) es = (res, es') ==>
    res <> INR (Error (RuntimeError "call outcome accounts"))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `eval_send _ _ _ _ = _` mp_tac >>
  simp[eval_send_def, bind_def, ignore_bind_def, type_check_def, assert_def,
       check_def, lift_option_type_def, vyperStateTheory.return_def] >>
  Cases_on `frame_call_value cx (SOME n) es` >>
  rename1 `frame_call_value _ _ _ = (fv, es0)` >>
  drule frame_call_value_state >> disch_then SUBST_ALL_TAC >>
  reverse (Cases_on `fv`) >> simp[]
  >- (qpat_x_assum `frame_call_value _ _ _ = _` mp_tac >>
      rw[frame_call_value_def, ignore_bind_def, bind_def, check_def,
         assert_def, vyperStateTheory.return_def, raise_def] >>
      Cases_on `n = 0` >> gvs[]) >>
  rename1 `frame_call_value _ _ _ = (INL vo, _)` >>
  qabbrev_tac `gas_cap = SOME (case OPTION_BIND
    (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of NONE => 0 | SOME g => g)` >>
  Cases_on `take_call_outcome gas_cap a [] vo es` >>
  qmatch_asmsub_rename_tac `take_call_outcome _ _ _ _ _ = (tr, es1)` >>
  drule_all take_call_outcome_typed >>
  disch_then (qspecl_then [`a`, `[]`, `vo`, `gas_cap`] mp_tac) >>
  Cases_on `tr` >> simp[]
  >- (rename1 `INL x` >> PairCases_on `x` >> simp[] >> rpt strip_tac >>
      Cases_on `x1.co_success` >>
      gvs[bind_def, ignore_bind_def, assert_def, raise_def,
          adopt_call_outcome_equation, vyperStateTheory.return_def]) >>
  rw[] >> gvs[bind_def]
QED

Theorem address_typed_dest:
  !v. value_has_type (BaseTV AddressT) v ==>
      dest_AddressV v = SOME (w2w (typed_val_to_w256 (BaseTV AddressT) v))
Proof
  Cases >> simp[value_has_type_def, dest_AddressV_def] >>
  rw[address_word_w2w]
QED

Theorem uint256_typed_dest:
  !v. value_has_type (BaseTV (UintT 256)) v ==>
      dest_NumV v = SOME (w2n (typed_val_to_w256 (BaseTV (UintT 256)) v))
Proof
  Cases >> simp[value_has_type_def, dest_NumV_def, typed_val_to_w256_def,
                val_to_w256_def] >>
  strip_tac >> conj_tac >- intLib.COOPER_TAC >>
  `?m. i = &m` by (qexists_tac `Num i` >> intLib.COOPER_TAC) >>
  gvs[integer_wordTheory.i2w_pos, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
      wordsTheory.dimword_def]
QED

(* ===== The operands ===== *)

Theorem expr_body_pre_send_arg:
  !cenv cx env ann has_gas args dflt e es es'.
    expr_body_pre cenv cx env (Call ann (Send has_gas) args dflt) es /\
    MEM e args /\ expr_sim_inv cenv cx env es' ==>
    expr_body_pre cenv cx env e es'
Proof
  rw[expr_body_pre_def, well_typed_expr_def, int_calls_expr_def,
     byte_widths_expr_def, alloc_limits_expr_def,
     supportedExprTraverseTheory.supported_expr_exists_def,
     supportedExprTraverseTheory.supported_exprs_exists_every,
     listTheory.EXISTS_MEM] >>
  imp_res_tac int_calls_exprs_every_mem >>
  gvs[supportedExprTraverseTheory.expr_has_evm_run_thm, listTheory.EXISTS_MEM] >>
  metis_tac[well_typed_exprs_member, byte_widths_exprs_mem,
            alloc_limits_exprs_mem, call_evaluation_safe_exprs_mem]
QED

Theorem send_pre_types:
  expr_body_pre cenv cx env (Call ann (Send has_gas) args dflt) es ==>
  ann = NoneT /\
  MAP expr_type args =
    [BaseT AddressT; BaseT (UintT 256)] ++
    (if has_gas then [BaseT (UintT 256)] else []) /\
  LENGTH args = (if has_gas then 3 else 2) /\
  EVERY (\e. is_word_type (expr_type e)) args
Proof
  simp[expr_body_pre_def, well_typed_expr_def] >> strip_tac >>
  `LENGTH (MAP expr_type args) = (if has_gas then 3 else 2)` by
    (asm_rewrite_tac[] >> Cases_on `has_gas` >> simp[]) >>
  fs[] >> simp[EVERY_MEM] >> rpt strip_tac >>
  `MEM (expr_type e) (MAP expr_type args)` by (simp[MEM_MAP] >> metis_tac[]) >>
  pop_assum mp_tac >> asm_rewrite_tac[] >>
  Cases_on `has_gas` >> rw[] >> simp[is_word_type_def]
QED

(* The invariant of typed_args_ready holds after all the operands. *)
Theorem typed_args_ready_inv:
  !args es vs es' ctx.
    typed_args_ready ctx func cenv cx arg_ty Inv args /\ Inv es /\
    eval_exprs cx args es = (INL vs, es') ==>
    Inv es'
Proof
  Induct >- simp[eval_exprs_nil] >>
  rpt gen_tac >> strip_tac >>
  drule_all typed_args_cons_cases >> strip_tac >> gvs[] >>
  Cases_on `rr` >> gvs[] >>
  first_x_assum irule >>
  metis_tac[typed_args_ready_tail]
QED

(* ===== The CALL and the ASSERT ===== *)

Theorem expr_post_none_intro:
  expr_has_effect e /\
  post_value_type cenv e = expr_type e /\
  expr_type e = NoneT /\ stmt_state_rel H ctx func cenv cx es' s /\
  storage_well_formed_on cx es' (FST H) /\
  wb_frame cenv es es' sa s0 s ==>
  expr_post H ctx func cenv cx e es sa sb s0 es' NoneV (Lit 0w) s
Proof
  strip_tac >>
  fs[expr_post_def, expr_val_rel_def, expr_val_at_def, wb_frame_def,
       eval_operand_def, vyperValueTheory.evaluate_type_def,
       is_word_type_def, val_in_memory_def, val_wf_def, val_footprint_def,
       type_memory_size_def] >>
  rpt conj_tac >> metis_tac[]
QED

(* The ASSERT of the success word the CALL just bound. *)

Theorem send_assert_ok:
  !id x w s.
    w <> 0w ==>
    step_inst_base (mk_inst id ASSERT [Var x] []) (update_var x w s) =
      OK (update_var x w s)
Proof
  rpt strip_tac >> irule assert_true_correct >>
  simp[eval_operand_def, lookup_var_def, update_var_def,
       finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem send_assert_fail:
  !id x s.
    step_inst_base (mk_inst id ASSERT [Var x] []) (update_var x 0w s) =
      Abort Revert_abort (revert_state (set_returndata [] (update_var x 0w s)))
Proof
  rpt strip_tac >> irule assert_false_correct >>
  simp[eval_operand_def, lookup_var_def, update_var_def,
       finite_mapTheory.FLOOKUP_UPDATE]
QED

Theorem empty_return_write_memory:
  (write_memory_with_expansion off [] s).vs_memory =
  s.vs_memory ++ REPLICATE (off - LENGTH s.vs_memory) 0w
Proof
  simp[write_memory_with_expansion_def, TAKE_DROP] >>
  IF_CASES_TAC >> fs[]
QED

(* Empty call windows give the same request at either offset. The return
   writer can extend the byte list even when it writes zero bytes. *)
Theorem call_empty_windows[local]:
  eval_operand gas_op s = SOME gw /\
  eval_operand addr_op s = SOME aw /\
  eval_operand val_op s = SOME vw /\
  eval_operand args_buf s = SOME arg_off /\
  eval_operand ret_buf s = SOME ret_off ==>
  !id out. step_inst_base (mk_inst id CALL
    [gas_op;addr_op;val_op;args_buf;Lit 0w;ret_buf;Lit 0w] [out]) s =
  case step_inst_base (mk_inst id CALL
    [gas_op;addr_op;val_op;Lit 0w;Lit 0w;Lit 0w;Lit 0w] [out]) s of
  | OK u => OK (u with vs_memory :=
      s.vs_memory ++ REPLICATE (w2n ret_off - LENGTH s.vs_memory) 0w)
  | r => r
Proof
  strip_tac >> rpt gen_tac >>
  simp[step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def] >>
  IF_CASES_TAC >> simp[exec_ext_call_def, venom_call_request_def, read_memory_def] >>
  IF_CASES_TAC >>
  simp[empty_return_write_memory, update_var_def, venom_state_component_equality]
QED

Theorem send_state_rel_append_zero[local]:
  state_rel H func cenv cx es s ==>
  state_rel H func cenv cx es
    (s with vs_memory := s.vs_memory ++ REPLICATE n 0w)
Proof
  strip_tac >>
  qabbrev_tac `t = s with vs_memory := s.vs_memory ++ REPLICATE n 0w` >>
  `local_ptrs_rel func cenv es.scopes t` by
    (irule local_ptrs_rel_frame >> qexists_tac `s` >>
     qpat_assum `state_rel _ _ _ _ _ s`
       (strip_assume_tac o REWRITE_RULE [state_rel_def]) >>
     qpat_assum `local_ptrs_rel _ _ _ s` (irule_at Any) >>
     simp[Abbr `t`, lookup_var_def] >>
     rpt strip_tac >> gvs[] >>
     mp_tac (Q.SPECL [`entry.type`,`entry.value`,`w2n (w:bytes32)`,`s.vs_memory`,
       `s.vs_memory ++ REPLICATE n 0w`] memory_value_rel_mem_agree) >>
     asm_simp_tac (srw_ss()) [mem_bytes_at_append_zero]) >>
  `!src. immutables_rel cenv cx.txn.target src cenv.ce_is_ctor es s ==>
         immutables_rel cenv cx.txn.target src cenv.ce_is_ctor es t` by
    (rpt strip_tac >> irule immutables_rel_mem_agree >> qexists_tac `s` >>
     simp[Abbr `t`, mem_bytes_at_append_zero]) >>
  qpat_x_assum `state_rel _ _ _ _ _ s` mp_tac >>
  fs[state_rel_def, Abbr `t`, storage_rel_def, transient_rel_def,
       contract_storage_def, contract_transient_def, accounts_rel_def, logs_rel_def] >>
  metis_tac[]
QED

Theorem wb_frame_zero_pad_tail:
  wb_frame cenv es es' sa s0 t /\ sa.cs_next_var <= sm.cs_next_var /\
  (!x w. not_fresh_at sm x /\ lookup_var x t = SOME w ==> lookup_var x u = SOME w) /\
  (!aid entry. FLOOKUP t.vs_allocas aid = SOME entry ==> FLOOKUP u.vs_allocas aid = SOME entry) /\
  (?n. u.vs_memory = t.vs_memory ++ REPLICATE n 0w) ==>
  wb_frame cenv es es' sa s0 u
Proof
  strip_tac >>
  `wb_frame cenv es es' sa s0 (u with vs_memory := t.vs_memory)` by
    (irule wb_frame_readonly_tail >> qexistsl_tac [`sm`,`t`] >>
     fs[lookup_var_def]) >>
  pop_assum mp_tac >>
  simp[wb_frame_def, locals_kept_def, lookup_var_def, mem_bytes_at_append_zero] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem send_call_read_step:
  stmt_state_rel H ctx func cenv cx es1 t /\
  outcomes_accounts_typed es1.outcomes /\
  accounts_runtime_well_typed es1.accounts /\
  eval_operand gas_op t = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr_op t = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand val_op t = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  (do tv <- eval_send cx has_gas (to_v :: amount_v :: gas_vs);
      read_result cx tv od) es1 = (res, es') ==>
  ?t'. t' = t with <| vs_outcomes := t'.vs_outcomes;
                       vs_requests := t'.vs_requests;
                       vs_accounts := t'.vs_accounts;
                       vs_transient := t'.vs_transient;
                       vs_logs := t'.vs_logs;
                       vs_pending_deletions := t'.vs_pending_deletions;
                       vs_returndata := t'.vs_returndata |> /\
    (((res = INR (Error (RuntimeError "write in static context")) \/
       res = INR (Error (RuntimeError "take_call_outcome"))) /\
      step_inst_base (mk_inst id CALL
        [gas_op;addr_op;val_op;Lit 0w;Lit 0w;Lit 0w;Lit 0w] [out]) t =
        Abort ExHalt_abort (halt_state (set_returndata [] t))) \/
     (res = INL NoneV /\
      step_inst_base (mk_inst id CALL
        [gas_op;addr_op;val_op;Lit 0w;Lit 0w;Lit 0w;Lit 0w] [out]) t =
        OK (update_var out 1w t') /\ state_rel H func cenv cx es' t') \/
     (res = INR (Error (RuntimeError "send failed")) /\
      step_inst_base (mk_inst id CALL
        [gas_op;addr_op;val_op;Lit 0w;Lit 0w;Lit 0w;Lit 0w] [out]) t =
        OK (update_var out 0w t')))
Proof
  strip_tac >> drule eval_send_read >> strip_tac >>
  `state_rel H func cenv cx es1 t` by fs[stmt_state_rel_def] >>
  `es1.outcomes = SOME t.vs_outcomes` by fs[state_rel_def] >>
  `r <> INR (Error (RuntimeError "call outcome accounts"))` by
    (drule_all eval_send_outcome_typed >> simp[]) >>
  drule_all (send_call_oracle_step |> SPEC_ALL |>
    Q.INST [`inst` |-> `mk_inst id CALL
      [gas_op;addr_op;val_op;Lit 0w;Lit 0w;Lit 0w;Lit 0w] [out]`] |>
    SRULE [mk_inst_def]) >>
  disch_then (qspecl_then [`out`, `id`] strip_assume_tac) >>
  gvs[mk_inst_def]
  >- (qexists_tac `t` >> simp[])
  >- (qexists_tac `t` >> simp[]) >>
  metis_tac[]
QED

Theorem send_call_read_step_buffers:
  stmt_state_rel H ctx func cenv cx es1 t /\
  outcomes_accounts_typed es1.outcomes /\
  accounts_runtime_well_typed es1.accounts /\
  eval_operand gas_op t = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr_op t = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand val_op t = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  eval_operand args_buf t = SOME arg_off /\ eval_operand ret_buf t = SOME ret_off /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  (do tv <- eval_send cx has_gas (to_v :: amount_v :: gas_vs);
      read_result cx tv od) es1 = (res, es') ==>
  ?t'. t' = t with <| vs_outcomes := t'.vs_outcomes;
                       vs_requests := t'.vs_requests;
                       vs_accounts := t'.vs_accounts;
                       vs_transient := t'.vs_transient;
                       vs_logs := t'.vs_logs;
                       vs_pending_deletions := t'.vs_pending_deletions;
                       vs_returndata := t'.vs_returndata;
                       vs_memory := t'.vs_memory |> /\
    (?n. t'.vs_memory = t.vs_memory ++ REPLICATE n 0w) /\
    (((res = INR (Error (RuntimeError "write in static context")) \/
       res = INR (Error (RuntimeError "take_call_outcome"))) /\
      step_inst_base (mk_inst id CALL
        [gas_op;addr_op;val_op;args_buf;Lit 0w;ret_buf;Lit 0w] [out]) t =
        Abort ExHalt_abort (halt_state (set_returndata [] t))) \/
     (res = INL NoneV /\
      step_inst_base (mk_inst id CALL
        [gas_op;addr_op;val_op;args_buf;Lit 0w;ret_buf;Lit 0w] [out]) t =
        OK (update_var out 1w t') /\ state_rel H func cenv cx es' t') \/
     (res = INR (Error (RuntimeError "send failed")) /\
      step_inst_base (mk_inst id CALL
        [gas_op;addr_op;val_op;args_buf;Lit 0w;ret_buf;Lit 0w] [out]) t =
        OK (update_var out 0w t')))
Proof
  strip_tac >>
  mp_tac (Q.INST [`s` |-> `t`] call_empty_windows) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`id`, `out`] (fn th => ONCE_REWRITE_TAC [th])) >>
  drule_all send_call_read_step >>
  disch_then (qspecl_then [`out`, `id`] strip_assume_tac) >>
  gvs[]
  >- (qexists_tac `t` >> simp[])
  >- (qexists_tac `t` >> simp[]) >>
  qabbrev_tac `n = w2n ret_off - LENGTH t.vs_memory` >>
  qexists_tac `t' with vs_memory := t'.vs_memory ++ REPLICATE n 0w` >>
  `t'.vs_memory = t.vs_memory` by
    (qpat_x_assum `t' = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  qpat_assum `t' = t with <|vs_transient := _; vs_returndata := _;
    vs_accounts := _; vs_logs := _; vs_outcomes := _; vs_requests := _;
    vs_pending_deletions := _|>`
    (strip_assume_tac o SRULE [venom_state_component_equality]) >>
  simp[Abbr `n`, update_var_def, venom_state_component_equality] >>
  rpt conj_tac >>
  FIRST [
    qexists_tac `w2n (ret_off:bytes32) - LENGTH t.vs_memory` >> simp[],
    qpat_assum `t'.vs_memory = t.vs_memory` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
    irule send_state_rel_append_zero >> first_assum ACCEPT_TAC
  ]
QED


Theorem send_tail_frag:
  expr_has_effect e /\
  emit_op CALL [gas_op; addr_op; val_op; Lit 0w; Lit 0w; Lit 0w; Lit 0w]
    sm = (success, s3) /\
  emit_void ASSERT [success] s3 = (u, sb) /\
  local_ptrs_reserved cenv sm /\ sa.cs_next_var <= sm.cs_next_var /\
  stmt_state_rel H ctx func cenv cx es1 t /\ wb_frame cenv es es1 sa s0 t /\
  storage_well_formed_on cx es' (FST H) /\
  outcomes_accounts_typed es1.outcomes /\
  accounts_runtime_well_typed es1.accounts /\
  eval_operand gas_op t = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr_op t = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand val_op t = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  (do tv <- eval_send cx has_gas (to_v :: amount_v :: gas_vs);
      read_result cx tv od) es1 = (res, es') /\
  post_value_type cenv e = expr_type e /\ expr_type e = NoneT ==>
  frag_exec ctx sm sb (\s. s = t)
    (\s. ?v. res = INL v /\
             expr_post H ctx func cenv cx e es sa sb s0 es' v (Lit 0w) s)
    (expr_exit res)
Proof
  strip_tac >> drule_all send_tail_shape >> strip_tac >>
  `~not_fresh_at sm out` by gvs[not_fresh_at_def] >>
  `emitted_insts sm sb =
     [mk_inst sm.cs_next_id CALL
        [gas_op; addr_op; val_op; Lit 0w; Lit 0w; Lit 0w; Lit 0w] [out];
      mk_inst (sm.cs_next_id + 1) ASSERT [Var out] []]` by
    fs[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  drule_all send_call_read_step >>
  disch_then (qspecl_then [`out`, `sm.cs_next_id`] strip_assume_tac) >>
  rename1 `s' = t with <| vs_outcomes := _; vs_requests := _;
    vs_accounts := _; vs_transient := _; vs_logs := _;
    vs_pending_deletions := _; vs_returndata := _ |>` >>
  `s'.vs_allocas = t.vs_allocas /\ s'.vs_alloca_next = t.vs_alloca_next /\
   s'.vs_memory = t.vs_memory /\ s'.vs_vars = t.vs_vars /\
   s'.vs_labels = t.vs_labels` by
    (qpat_x_assum `s' = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  irule frag_exec_run_inst_seq >>
  simp[rich_listTheory.IS_PREFIX_APPEND, mk_inst_def, is_terminator_def] >>
  rpt strip_tac >>
  gvs[run_inst_seq_def, SRULE [mk_inst_def] send_assert_ok,
      SRULE [mk_inst_def] send_assert_fail, expr_exit_def, mk_inst_def] >>
  irule expr_post_none_intro >> simp[stmt_state_rel_inst_idx] >>
  rpt conj_tac >~ [`stmt_state_rel _ _ _ _ _ _ (update_var _ _ _)`]
  >- (irule stmt_state_rel_update_var >> conj_tac
      >- (irule fresh_not_local_ptr >> qexists_tac `sm` >> fs[]) >>
      `es'.scopes = es1.scopes /\ es'.immutables = es1.immutables` by
            (drule eval_send_read >> strip_tac >>
             drule eval_send_preserves_non_accounts >> simp[]) >>
          `immutable_alloca_sep func cenv cx es' s'` by
            (irule immutable_alloca_sep_fields >> qexistsl_tac [`t`, `es1`] >>
             gvs[stmt_state_rel_def] >>
             rpt strip_tac >> qexists_tac `id` >>
             gvs[local_region_def, lookup_var_def]) >>
          `immutable_base_zero cenv s'` by
            (irule immutable_base_zero_frame >> qexists_tac `t` >>
             fs[stmt_state_rel_def, lookup_var_def]) >>
          irule stmt_state_rel_allocas_frame >> simp[] >>
          conj_tac
          >- (rpt gen_tac >> strip_tac >>
              irule immutable_alloca_sep_fields >> qexistsl_tac [`t`, `es1`] >>
              gvs[stmt_state_rel_def] >>
              rpt strip_tac >> qexists_tac `id` >>
              gvs[local_region_def, lookup_var_def])
          >- (qexistsl_tac [`es1`, `t`] >> simp[] >>
              qpat_x_assum `s' = _ with <|vs_transient := _; vs_returndata := _;
            vs_accounts := _; vs_logs := _; vs_outcomes := _; vs_requests := _;
            vs_pending_deletions := _|>`
            (fn th => once_rewrite_tac[th]) >> simp[])) >>
  `wb_frame cenv es es' sa s0 t` by
    (`es'.scopes = es1.scopes` by
       (drule eval_send_read >> strip_tac >>
        drule eval_send_preserves_non_accounts >> simp[]) >>
     qpat_x_assum `wb_frame cenv es es1 sa s0 t` mp_tac >>
     pure_rewrite_tac[wb_frame_def, locals_kept_def] >>
     qpat_x_assum `es'.scopes = es1.scopes` (fn th => pure_rewrite_tac[th]) >>
     disch_then ACCEPT_TAC) >>
  irule wb_frame_readonly_tail >>
  qexists_tac `sm` >>
  qpat_assum `wb_frame cenv es es' sa s0 t` (irule_at Any) >>
  simp[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rw[] >> gvs[not_fresh_at_def] >> metis_tac[]
QED

(* ===== Counted gas: the CALL and the ASSERT as a gas path ===== *)

(* The oracle's take and adopt never read or write the gas observations. *)
Theorem adopt_call_outcome_gas_obs[local]:
  adopt_call_outcome rq outcome (st with gas_obs := tail) =
  (FST (adopt_call_outcome rq outcome st),
   SND (adopt_call_outcome rq outcome st) with gas_obs := tail)
Proof
  rw[adopt_call_outcome_equation]
QED

Theorem frame_call_value_gas_obs[local]:
  frame_call_value cx value_opt (st with gas_obs := tail) =
  (FST (frame_call_value cx value_opt st),
   SND (frame_call_value cx value_opt st) with gas_obs := tail)
Proof
  rw[frame_call_value_def, ignore_bind_def, bind_def, check_def, assert_def,
     return_def] >>
  IF_CASES_TAC >> simp[]
QED

(* send never reads or writes the gas observations. *)
Theorem eval_send_gas_obs[local]:
  !cx has_gas vs st r st'.
    eval_send cx has_gas vs st = (r, st') ==>
    !tail. eval_send cx has_gas vs (st with gas_obs := tail) =
             (r, st' with gas_obs := tail)
Proof
  Cases_on `vs` >- simp[eval_send_def, raise_def] >>
  Cases_on `t` >- simp[eval_send_def, raise_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  rename1 `eval_send _ _ (to_v :: amount_v :: gas_vs) st` >>
  pop_assum mp_tac >>
  simp[eval_send_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, return_def, raise_def, lift_option_type_def] >>
  Cases_on `LENGTH gas_vs = if has_gas then 1 else 0` >> simp[] >>
  Cases_on `dest_AddressV to_v` >> simp[return_def, raise_def] >>
  rename1 `dest_AddressV to_v = SOME toAddr` >>
  Cases_on `dest_NumV amount_v` >> simp[return_def, raise_def] >>
  rename1 `dest_NumV amount_v = SOME amount` >>
  simp[frame_call_value_gas_obs] >>
  Cases_on `frame_call_value cx (SOME amount) st` >>
  rename1 `frame_call_value _ _ _ = (fres, st1)` >>
  Cases_on `fres` >> simp[] >>
  rename1 `_ = (INL value_opt, st1)` >>
  Cases_on `st1.outcomes` >> simp[]
  >- (simp[bind_def, ignore_bind_def, get_accounts_def,
           get_transient_storage_def, lift_option_def, return_def] >>
      Cases_on `run_ext_call cx.txn.target toAddr [] value_opt
                  (forwarded_gas 0 (ext_call_kwarg EKGas [EKGas] gas_vs))
                  st1.accounts st1.tStorage (vyper_to_tx_params cx.txn)` >>
      simp[raise_def, return_def] >>
      rename1 `_ = SOME res` >> PairCases_on `res` >>
      simp[check_def, assert_def, update_accounts_def, update_pending_deletions_def, update_transient_def,
           append_logs_def, return_def, raise_def, record_storage_backend_def,
           record_storage_event_def, bind_def, ignore_bind_def] >>
      Cases_on `res0` >> simp[] >>
      strip_tac >> gvs[evaluation_state_component_equality]) >>
  simp[bind_def, ignore_bind_def, take_call_outcome_gas_obs] >>
  Cases_on `take_call_outcome
    (SOME (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
       NONE => 0 | SOME g => g)) toAddr [] value_opt st1` >>
  rename1 `take_call_outcome _ _ _ _ _ = (tres, st2)` >>
  Cases_on `tres` >> simp[] >>
  rename1 `_ = (INL ro, st2)` >> PairCases_on `ro` >>
  simp[bind_def, ignore_bind_def, check_def, assert_def, return_def,
       raise_def, adopt_call_outcome_gas_obs] >>
  Cases_on `ro1.co_success` >> simp[] >>
  Cases_on `adopt_call_outcome ro0 ro1 st2` >>
  rename1 `adopt_call_outcome _ _ _ = (ares, st3)` >>
  `ares = INL ()` by
    (drule adopt_call_outcome_frame >> disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  gvs[]
QED

Theorem send_read_gas_obs[local]:
  bind (eval_send cx has_gas vs) (read_result cx) st = (res, st') ==>
  !tail. bind (eval_send cx has_gas vs) (read_result cx)
           (st with gas_obs := tail) = (res, st' with gas_obs := tail)
Proof
  rpt strip_tac >>
  Cases_on `eval_send cx has_gas vs st` >>
  drule eval_send_gas_obs >> disch_then (qspec_then `tail` assume_tac) >>
  Cases_on `q` >> gvs[bind_def] >>
  drule eval_send_value >> strip_tac >> gvs[read_result_def, return_def]
QED

Theorem eval_expr_send_read_action[local]:
  LENGTH args = (if has_gas then 3 else 2) ==>
  bind (eval_expr cx (Call ann (Send has_gas) args dflt)) (read_result cx) =
  bind (eval_exprs cx args) (\vs. bind (eval_send cx has_gas vs) (read_result cx))
Proof
  strip_tac >> pure_rewrite_tac[FUN_EQ_THM] >> gen_tac >>
  Cases_on `bind (eval_expr cx (Call ann (Send has_gas) args dflt))
              (read_result cx) x` >>
  drule_all (CONV_RULE (DEPTH_CONV ETA_CONV) eval_expr_send_cases) >>
  strip_tac >> gvs[bind_def]
QED

Theorem send_tail_path[local]:
  expr_has_effect e /\
  emit_op CALL [gas_op; addr_op; val_op; args_buf; Lit 0w; ret_buf; Lit 0w]
    sm = (success, s3) /\
  emit_void ASSERT [success] s3 = (u, sb) /\
  local_ptrs_reserved cenv sm /\ sa.cs_next_var <= sm.cs_next_var /\
  fn_has_code sm sb func /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es1 t /\
     storage_well_formed_on cx es1 (FST H)) /\
  valid_horizon cx st0 H0 es1.storage_trace /\
  wb_frame cenv es es1 sa s0 t /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\
  outcomes_accounts_typed es1.outcomes /\
  accounts_runtime_well_typed es1.accounts /\
  eval_operand gas_op t = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr_op t = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand val_op t = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  eval_operand args_buf t = SOME arg_off /\ eval_operand ret_buf t = SOME ret_off /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  (do tv <- eval_send cx has_gas (to_v :: amount_v :: gas_vs);
      read_result cx tv od) es1 = (res, es') /\
  post_value_type cenv e = expr_type e /\ expr_type e = NoneT ==>
  ?n r. gas_marked_path F ctx func t n r /\
    ((?w. r = OK w /\
          (?v. res = INL v /\
               !H. valid_horizon cx st0 H es'.storage_trace ==>
                 expr_post H ctx func cenv cx e es sa sb s0 es' v (Lit 0w) w) /\
          w.vs_current_bb = sb.cs_current_bb /\
          w.vs_inst_idx = LENGTH sb.cs_current_insts) \/
     (exit_result r /\ expr_exit res r))
Proof
  strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
    (qspec_then `H0` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  drule_all send_tail_shape >> strip_tac >>
  `~not_fresh_at sm out` by gvs[not_fresh_at_def] >>
  `emitted_insts sm sb =
     [mk_inst sm.cs_next_id CALL
        [gas_op; addr_op; val_op; args_buf; Lit 0w; ret_buf; Lit 0w] [out];
      mk_inst (sm.cs_next_id + 1) ASSERT [Var out] []]` by
    fs[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  mp_tac (Q.INST [`H` |-> `H0`, `id` |-> `sm.cs_next_id`]
    (INST_TYPE [alpha |-> ``:256``] send_call_read_step_buffers)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `s' = t with <| vs_outcomes := _; vs_requests := _;
    vs_accounts := _; vs_transient := _; vs_logs := _;
    vs_pending_deletions := _; vs_returndata := _; vs_memory := _ |>` >>
  `s'.vs_allocas = t.vs_allocas /\ s'.vs_alloca_next = t.vs_alloca_next /\
   s'.vs_vars = t.vs_vars /\
   s'.vs_labels = t.vs_labels` by
    (qpat_assum `s' = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  `LENGTH t.vs_memory <= LENGTH s'.vs_memory` by simp[] >>
  qspecl_then [`ctx`, `func`, `sm`, `sb`, `t`,
    `\w. ?v. res = INL v /\
            !H. valid_horizon cx st0 H es'.storage_trace ==>
              expr_post H ctx func cenv cx e es sa sb s0 es' v (Lit 0w) w`,
    `expr_exit res`] mp_tac run_inst_seq_gas_path >>
  BETA_TAC >> reverse impl_tac >- (disch_then ACCEPT_TAC) >>
  simp[rich_listTheory.IS_PREFIX_APPEND, mk_inst_def, is_terminator_def] >>
  gvs[run_inst_seq_def, SRULE [mk_inst_def] send_assert_ok,
      SRULE [mk_inst_def] send_assert_fail, expr_exit_def, mk_inst_def] >>
  `!(H1:(bool # bytes32 # type_value) list # num list).
     stmt_state_rel H1 ctx func cenv cx es1 t ==>
     state_rel H1 func cenv cx es' s'` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`H` |-> `H1`, `res` |-> `INL NoneV`,
       `out` |-> `STRING #"%" (toString sm.cs_next_var)`, `id` |-> `sm.cs_next_id`]
       (INST_TYPE [alpha |-> ``:256``] send_call_read_step_buffers)) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     gvs[mk_inst_def] >>
     `t' = s'` by
       (qpat_x_assum `update_var _ _ _ = update_var _ _ _` mp_tac >>
        qpat_x_assum `t' = _` (fn th => ONCE_REWRITE_TAC [th]) >>
        qpat_x_assum `s' = _` (fn th => ONCE_REWRITE_TAC [th]) >>
        simp[update_var_def, venom_state_component_equality]) >>
     pop_assum SUBST_ALL_TAC >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  `valid_horizon cx st0 H es1.storage_trace` by
    (drule eval_send_read >> strip_tac >>
     drule_at (Pos (el 2)) vyperStorageFootprintTheory.valid_horizon_frame >>
     disch_then irule >>
     simp[vyperStorageTraceTheory.storage_trace_frame_send]) >>
  qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
    (qspec_then `H` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `state_rel H func cenv cx es' s'` by
    (qpat_x_assum `!H1. stmt_state_rel H1 _ _ _ _ _ _ ==> _`
       (qspec_then `H` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  `storage_well_formed_on cx es' (FST H)` by
    (drule eval_send_read >> strip_tac >>
     drule_at (Pat `eval_send _ _ _ _ = _`)
       vyperFiniteStoragePreservationTheory.eval_send_preserves_storage_well_formed_on >>
     disch_then irule >>
     fs[vyperStorageFootprintTheory.valid_horizon_def]) >>
  irule expr_post_none_intro >> simp[stmt_state_rel_inst_idx] >>
  rpt conj_tac >~ [`stmt_state_rel _ _ _ _ _ _ (update_var _ _ _)`]
  >- (irule stmt_state_rel_update_var >> conj_tac
      >- (irule fresh_not_local_ptr >> qexists_tac `sm` >> fs[])
      >- (`es'.scopes = es1.scopes /\ es'.immutables = es1.immutables` by
            (drule eval_send_read >> strip_tac >>
             drule eval_send_preserves_non_accounts >> simp[]) >>
          `immutable_alloca_sep func cenv cx es' s'` by
            (irule immutable_alloca_sep_fields >> qexistsl_tac [`t`, `es1`] >>
             gvs[stmt_state_rel_def] >>
             rpt strip_tac >> qexists_tac `id` >>
             gvs[local_region_def, lookup_var_def]) >>
          `immutable_base_zero cenv s'` by
            (irule immutable_base_zero_frame >> qexists_tac `t` >>
             fs[stmt_state_rel_def, lookup_var_def]) >>
          irule stmt_state_rel_allocas_frame >> simp[] >>
          conj_tac
          >- (rpt strip_tac >>
              irule immutable_alloca_sep_fields >> qexistsl_tac [`t`, `es1`] >>
              gvs[stmt_state_rel_def] >>
              rpt strip_tac >> qexists_tac `id` >>
              qpat_assum `s' = _`
                (fn th => ONCE_REWRITE_TAC [th]) >>
              gvs[local_region_def, lookup_var_def])
          >- (qexistsl_tac [`es1`, `t`] >> simp[] >>
              qpat_x_assum `s' = _`
                (fn th => once_rewrite_tac[th]) >> simp[]))) >>
  `wb_frame cenv es es' sa s0 t` by
    (`es'.scopes = es1.scopes` by
       (drule eval_send_read >> strip_tac >>
        drule eval_send_preserves_non_accounts >> simp[]) >>
     qpat_x_assum `wb_frame cenv es es1 sa s0 t` mp_tac >>
     pure_rewrite_tac[wb_frame_def, locals_kept_def] >>
     qpat_x_assum `es'.scopes = es1.scopes` (fn th => pure_rewrite_tac[th]) >>
     disch_then ACCEPT_TAC) >>
  irule wb_frame_zero_pad_tail >>
  qexists_tac `sm` >>
  qpat_assum `wb_frame cenv es es' sa s0 t` (irule_at Any) >>
  simp[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rw[] >> gvs[not_fresh_at_def] >> metis_tac[]
QED

Theorem send_tail_summary[local]:
  expr_has_effect e /\
  emit_op CALL [gas_op; addr_op; val_op; args_buf; Lit 0w; ret_buf; Lit 0w]
    sm = (success, s3) /\
  emit_void ASSERT [success] s3 = (u, sb) /\
  local_ptrs_reserved cenv sm /\ sa.cs_next_var <= sm.cs_next_var /\
  fn_has_code sm sb func /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es1 t /\
     storage_well_formed_on cx es1 (FST H)) /\
  valid_horizon cx st0 H0 es1.storage_trace /\
  wb_frame cenv es es1 sa s0 t /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\ es1.gas_obs = [] /\
  outcomes_accounts_typed es1.outcomes /\
  accounts_runtime_well_typed es1.accounts /\
  eval_operand gas_op t = SOME gw /\
  w2n gw = (case OPTION_BIND (ext_call_kwarg EKGas [EKGas] gas_vs) dest_NumV of
               NONE => 0 | SOME g => g) /\
  eval_operand addr_op t = SOME aw /\ dest_AddressV to_v = SOME (w2w aw) /\
  eval_operand val_op t = SOME vw /\ dest_NumV amount_v = SOME (w2n vw) /\
  eval_operand args_buf t = SOME arg_off /\ eval_operand ret_buf t = SOME ret_off /\
  LENGTH gas_vs = (if has_gas then 1 else 0) /\
  bind (eval_send cx has_gas (to_v :: amount_v :: gas_vs)) (read_result cx)
    es1 = (res, es') /\
  post_value_type cenv e = expr_type e /\ expr_type e = NoneT ==>
  ?marks. gas_summary_at F (ctx,func) marks
    (bind (eval_send cx has_gas (to_v :: amount_v :: gas_vs)) (read_result cx))
    (es1, t)
    (\res ee t. !H. valid_horizon cx st0 H ee.storage_trace ==>
       ?v. res = INL v /\
       expr_post H ctx func cenv cx e es sa sb s0 ee v (Lit 0w) t /\
       t.vs_current_bb = sb.cs_current_bb /\
       t.vs_inst_idx = LENGTH sb.cs_current_insts)
    (\res ee r. !H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >>
  `(do tv <- eval_send cx has_gas (to_v :: amount_v :: gas_vs);
       read_result cx tv od) es1 = (res, es')` by
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> first_assum ACCEPT_TAC) >>
  `res <> INR HaltException` by
    (qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     mp_tac (Q.INST [`H` |-> `H0`, `out` |-> `""`, `id` |-> `sm.cs_next_id`]
       (INST_TYPE [alpha |-> ``:256``] send_call_read_step_buffers)) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     gvs[]) >>
  drule_all send_tail_path >> strip_tac >>
  drule send_read_gas_obs >> strip_tac >>
  `es1 with gas_obs := [] = es1` by
    simp[evaluation_state_component_equality] >>
  `es' with gas_obs := [] = es'` by
    (qpat_assum `!tail. _` (qspec_then `[]` mp_tac) >>
     qpat_assum `es1 with gas_obs := [] = es1` (fn th => rewrite_tac[th]) >>
     strip_tac >>
     `(res, es' with gas_obs := []) = (res, es')` by metis_tac[] >>
     fs[]) >>
  qexists_tac `REPLICATE n F` >> rewrite_tac[gas_summary_at_def] >>
  qexistsl_tac [`res`, `es'`, `r`] >>
  rewrite_tac[gas_marked_exec_def, rich_listTheory.LENGTH_REPLICATE,
              gas_explicit_replicate_false, APPEND] >>
  BETA_TAC >> pop_assum SUBST1_TAC >> conj_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
  gvs[halt_exit_def] >> metis_tac[]
QED

(* ===== send ===== *)

Theorem send_buffer_path[local]:
  compile_alloc_buffer 0 st = (buf,sb) /\ fn_has_code st sb func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv st /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  (P:(bool # bytes32 # type_value) list # num list -> bool) H0 /\
  (!H. P H ==> stmt_state_rel H ctx func cenv cx es s) ==>
  ?u w. gas_marked_path F ctx func s 0 (OK u) /\
    (!H. P H ==> stmt_state_rel H ctx func cenv cx es u) /\
    eval_operand buf.buf_operand u = SOME w /\
    (?p. buf.buf_operand = Var p /\ not_fresh_at sb p) /\
    (!x. not_fresh_at st x ==> lookup_var x u = lookup_var x s) /\
    (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
    u.vs_memory = s.vs_memory /\ u.vs_labels = s.vs_labels /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts
Proof
  strip_tac >>
  drule_all buffer_alloc_code >> simp[] >> strip_tac >>
  `!H. P H ==> ?v w. run_inst_seq (emitted_insts st sb) s = OK v /\
      stmt_state_rel H ctx func cenv cx es v /\
      eval_operand buf.buf_operand v = SOME w /\
      v.vs_memory = s.vs_memory /\
      (!x. not_fresh_at st x ==> lookup_var x v = lookup_var x s) /\
      (!aid b. FLOOKUP s.vs_allocas aid = SOME b ==> FLOOKUP v.vs_allocas aid = SOME b) /\
      (?p. buf.buf_operand = Var p /\ not_fresh_at sb p)` by
    (rpt strip_tac >>
     `stmt_state_rel (H:(bool # bytes32 # type_value) list # num list)
        ctx func cenv cx es s` by metis_tac[] >>
     drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`) literal_alloc_buffer_run >>
     disch_then (qspecl_then [`st`, `sb`, `buf`, `0`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  qpat_assum `!H. P H ==> ?v w. _` (qspec_then `H0` (fn th =>
    qpat_assum `P H0` (strip_assume_tac o MATCH_MP th))) >>
  `v.vs_labels = s.vs_labels` by metis_tac[hash_alloc_buffer_labels] >>
  drule compile_alloc_buffer_insts >> simp[] >> strip_tac >>
  `emitted_insts st sb =
    [mk_inst st.cs_next_id ALLOCA [Lit 0w] [STRING #"%" (toString st.cs_next_var)]]` by
    simp[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  `gas_marked_path F ctx func s 0 (OK (v with vs_inst_idx := LENGTH sb.cs_current_insts)) /\
   ~v.vs_halted /\ v.vs_current_bb = sb.cs_current_bb` by
    (mp_tac (Q.INST [`sa` |-> `st`, `insts` |-> `emitted_insts st sb`, `t` |-> `v`]
       hash_run_path) >> simp[mk_inst_def, is_terminator_def]) >>
  qexistsl_tac [`v with vs_inst_idx := LENGTH sb.cs_current_insts`, `w`] >>
  gvs[lookup_var_def, eval_operand_def, stmt_state_rel_inst_idx] >>
  rpt strip_tac >>
  qpat_assum `!H. P H ==> ?v w. _` (qspec_then `H` (fn th =>
    qpat_assum `P H` (strip_assume_tac o MATCH_MP th))) >>
  gvs[]
QED

Theorem send_alloc_summary_prefix[local]:
  gas_marked_path F ctx func s 0 (OK t) /\
  gas_summary_at F (ctx,func) marks source (es,t) Q R ==>
  gas_summary_at F (ctx,func) marks source (es,s) Q R
Proof
  strip_tac >> drule gas_marked_path_ok_suffix >> simp[] >> strip_tac >>
  qpat_x_assum `gas_summary_at _ _ _ _ _ _ _`
    (qx_choosel_then [`res`, `es_end`, `r`]
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) o
     REWRITE_RULE [gas_summary_at_def, gas_marked_exec_def]) >>
  rewrite_tac[gas_summary_at_def, gas_marked_exec_def] >>
  qexistsl_tac [`res`, `es_end`, `r`] >>
  qpat_assum `t.vs_gas_readings = s.vs_gas_readings`
    (fn th => fs[th]) >>
  drule_all gas_marked_path_then >> simp[]
QED

Theorem send_alloc_operand[local]:
  t.vs_labels = s.vs_labels /\
  (!x. not_fresh_at st x ==> lookup_var x t = lookup_var x s) /\
  (!x. op = Var x ==> not_fresh_at st x) ==>
  eval_operand op t = eval_operand op s
Proof
  Cases_on `op` >> simp[eval_operand_def]
QED

Theorem lower_value_send:
  lower_value compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa =
    (op, sb) ==>
  op = Lit 0w /\
  compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa =
    (StackValue ann (Lit 0w), sb)
Proof
  simp[lower_value_def, comp_bind_def] >>
  Cases_on `compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa` >>
  drule compile_expr_send_stack >>
  simp[unwrap_value_def, comp_return_def] >> rw[] >> gvs[]
QED

Theorem send_expr_sim:
  expr_body_pre cenv cx env (Call ann (Send has_gas) args dflt) es /\
  (!arg_ty. typed_args_ready ctx func cenv cx arg_ty (expr_sim_inv cenv cx env) args) ==>
  expr_sim ctx func cenv cx ty (Call ann (Send has_gas) args dflt) es
Proof
  strip_tac >> drule send_pre_types >> strip_tac >>
  `expr_sim_inv cenv cx env es` by gvs[expr_body_pre_def] >>
  `!e s. MEM e args /\ expr_sim_inv cenv cx env s ==>
         expr_body_pre cenv cx env e s /\ is_word_type (expr_type e)` by
    (rpt strip_tac >- metis_tac[expr_body_pre_send_arg] >>
     gvs[EVERY_MEM]) >>
  `wb_args_shape cenv expr_type args` by metis_tac[typed_stack_args_shape] >>
  qpat_x_assum `!arg_ty. _` (qspec_then `expr_type` assume_tac) >>
  rewrite_tac[expr_sim_def] >> rpt gen_tac >> strip_tac >>
  drule lower_value_send >> strip_tac >> gvs[] >>
  drule_all compile_expr_send >> strip_tac >>
  drule_all lower_word_args_shape_ready >> strip_tac >>
  `cs_extends sm sb` by
    (drule compile_send_mono >> simp[ci_mono_def]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[fn_has_code_mid, cs_extends_refl] >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `!es gs. expr_sim_inv cenv cx env es ==>
           expr_sim_inv cenv cx env (es with gas_obs := gs)` by simp[] >>
  drule_all exprSimPrecompilesTheory.lower_typed_args_sim >> strip_tac >>
  drule_then (fn th => rewrite_tac[th]) eval_expr_send_read_action >>
  irule exprSimPrecompilesTheory.eval_exprs_suffix >> rpt conj_tac
  >~ [`storage_trace_frame _`]
  >- (rw[] >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[vyperStorageTraceTheory.storage_trace_frame_send,
           vyperStorageTraceTheory.storage_trace_frame_read_result])
  >~ [`wb_args_exit (INR _) _`] >- simp[wb_args_exit_def, halt_exit_def] >>
  qexists_tac `\H vs ee t. typed_args_post H ctx func cenv cx es sa s0 ee args
                 ([addr_op; val_op] ++ (if has_gas then [gas_op] else []))
                 vs t /\ t.vs_current_bb = sm.cs_current_bb /\
                 t.vs_inst_idx = LENGTH sm.cs_current_insts` >>
  BETA_TAC >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  rename1 `valid_horizon cx st0 H0 ee.storage_trace` >>
  `!(H:(bool # bytes32 # type_value) list # num list). valid_horizon cx st0 H ee.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee t /\
       storage_well_formed_on cx ee (FST H)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     rewrite_tac[typed_args_post_def] >> rpt strip_tac >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> typed_args_post _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H0` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `expr_sim_inv cenv cx env (es with gas_obs := gs)` by simp[] >>
  `expr_sim_inv cenv cx env ee` by metis_tac[typed_args_ready_inv] >>
  `LIST_REL (\e v. ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
                        value_has_type tv v) args vs` by
    (irule stack_args_values_typed_body >>
     qexistsl_tac [`cenv`, `env`, `es with gas_obs := gs`, `ee`] >>
     simp[] >> metis_tac[]) >>
  gvs[typed_args_post_def] >>
  `LENGTH vs = LENGTH args` by metis_tac[LIST_REL_LENGTH] >>
  `?to_v amount_v gas_vs. vs = to_v :: amount_v :: gas_vs /\
     LENGTH gas_vs = (if has_gas then 1 else 0)` by
    (Cases_on `has_gas` >> gvs[LENGTH_EQ_NUM_compute]) >>
  `?a v ga. args = a::v::ga` by
    (Cases_on `has_gas` >> gvs[LENGTH_EQ_NUM_compute]) >>
  gvs[vyperValueTheory.evaluate_type_def] >>
  `accounts_runtime_well_typed ee.accounts` by
    (qpat_assum `expr_sim_inv cenv cx env ee` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[expr_sim_inv_def,
       vyperTypeExtCallCoreTheory.accounts_runtime_well_typed_accounts_well_typed]) >>
  `outcomes_accounts_typed ee.outcomes` by gvs[expr_sim_inv_def] >>
  Cases_on `bind (eval_send cx has_gas (to_v :: amount_v :: gas_vs))
              (read_result cx) ee` >>
  rename1 `_ = (sres, es')` >>
  drule compile_send_buffer_tail >>
  disch_then (qx_choosel_then [`arg_buf`, `sm1`, `ret_buf`, `sm2`, `success`, `sc`]
    strip_assume_tac) >>
  qpat_assum `compile_alloc_buffer 0 sm = _` (fn th =>
    assume_tac (REWRITE_RULE [th, pairTheory.SND]
      (Q.SPECL [`0`,`sm`] ci_mono_compile_alloc_buffer))) >>
  qpat_assum `compile_alloc_buffer 0 sm1 = _` (fn th =>
    assume_tac (REWRITE_RULE [th, pairTheory.SND]
      (Q.SPECL [`0`,`sm1`] ci_mono_compile_alloc_buffer))) >>
  `cs_extends sm2 sb` by (drule_all send_tail_shape >> simp[]) >>
  fs[ci_mono_def] >>
  `fn_has_code sm sm1 func /\ fn_has_code sm1 sm2 func /\
   fn_has_code sm2 sb func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  `local_ptrs_reserved cenv sm1 /\ local_ptrs_reserved cenv sm2` by
    metis_tac[local_ptrs_reserved_next_var] >>
  mp_tac (Q.INST [`st` |-> `sm`, `sb` |-> `sm1`, `s` |-> `t`,
      `buf` |-> `arg_buf`, `es` |-> `ee`,
      `P` |-> `\H. valid_horizon cx st0 H ee.storage_trace`] send_buffer_path) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`t1`, `arg_off`] strip_assume_tac) >>
  mp_tac (Q.INST [`st` |-> `sm1`, `sb` |-> `sm2`, `s` |-> `t1`,
      `buf` |-> `ret_buf`, `es` |-> `ee`,
      `P` |-> `\H. valid_horizon cx st0 H ee.storage_trace`] send_buffer_path) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`t2`, `ret_off`] strip_assume_tac) >>
  `gas_marked_path F ctx func t 0 (OK t2)` by
    (drule_all gas_marked_path_then >> simp[]) >>
  `wb_frame cenv es ee sa s0 t1` by
    (irule wb_frame_readonly_tail >> qexistsl_tac [`sm`, `t`] >>
     simp[] >> metis_tac[]) >>
  `wb_frame cenv es ee sa s0 t2` by
    (irule wb_frame_readonly_tail >> qexistsl_tac [`sm1`, `t1`] >>
     simp[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `eval_operand arg_buf.buf_operand t2 = SOME arg_off` by
    (qsuff_tac `eval_operand arg_buf.buf_operand t2 =
        eval_operand arg_buf.buf_operand t1` >- simp[] >>
     mp_tac (Q.INST [`st` |-> `sm1`, `s` |-> `t1`, `t` |-> `t2`,
         `op` |-> `arg_buf.buf_operand`] send_alloc_operand) >> simp[]) >>
  `!op. (!x. op = Var x ==> not_fresh_at sm x) ==>
     eval_operand op t2 = eval_operand op t` by
    (rpt strip_tac >>
     `eval_operand op t1 = eval_operand op t` by
       (mp_tac (Q.INST [`st` |-> `sm`, `s` |-> `t`, `t` |-> `t1`]
          send_alloc_operand) >> simp[]) >>
     `eval_operand op t2 = eval_operand op t1` by
       (mp_tac (Q.INST [`st` |-> `sm1`, `s` |-> `t1`, `t` |-> `t2`]
          send_alloc_operand) >>
        simp[] >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
     simp[]) >>
  `(!x. addr_op = Var x ==> not_fresh_at sm x) /\
    (!x. val_op = Var x ==> not_fresh_at sm x) /\
    (!x. gas_op = Var x ==> not_fresh_at sm x)` by
    (Cases_on `has_gas` >> gvs[]) >>
  `eval_operand addr_op t2 = eval_operand addr_op t /\
    eval_operand val_op t2 = eval_operand val_op t /\
    eval_operand gas_op t2 = eval_operand gas_op t` by simp[] >>
  qmatch_goalsub_abbrev_tac `gas_summary_at F (ctx,func) _ action (ee,t) Q R` >>
  `?marks. gas_summary_at F (ctx,func) marks action (ee,t2) Q R`
    suffices_by (strip_tac >> qexists_tac `marks` >>
      irule send_alloc_summary_prefix >> qexists_tac `t2` >> simp[]) >>
  unabbrev_all_tac >>
  irule send_tail_summary >> simp[expr_type_def, loweringPostsTheory.expr_has_effect_thm] >>
  qpat_assum `valid_horizon cx st0 H0 ee.storage_trace` (irule_at Any) >>
  qpat_assum `emit_op _ _ _ = _` (irule_at Any) >>
  qpat_assum `emit_void _ _ _ = _` (irule_at Any) >>
  `sa.cs_next_var <= sm2.cs_next_var` by metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  imp_res_tac address_typed_dest >>
  imp_res_tac uint256_typed_dest >>
  Cases_on `has_gas` >>
  gvs[LENGTH_EQ_NUM_compute, ext_call_kwarg_def, eval_operand_def, evaluate_type_def] >>
  imp_res_tac uint256_typed_dest >> simp[]
QED

(* TOP-LEVEL *)
Theorem compile_send_case:
  !nocalls ctx func cenv cx ann has_gas args dflt.
    exprs_case nocalls ctx func cenv cx args ==>
    expr_sim_case nocalls ctx func cenv cx (Call ann (Send has_gas) args dflt) /\
    expr_vv_case nocalls ctx func cenv cx (Call ann (Send has_gas) args dflt)
Proof
  rpt gen_tac >> strip_tac >>
  `expr_vv_case nocalls ctx func cenv cx (Call ann (Send has_gas) args dflt)`
    suffices_by simp[expr_sim_case_of_vv] >>
  rewrite_tac[expr_vv_case_def] >> rpt strip_tac >>
  drule send_pre_types >> strip_tac >>
  irule expr_vv_sim_stack >> rpt conj_tac
  >- (gen_tac >>
      Cases_on `compile_expr cenv ty (Call ann (Send has_gas) args dflt) sa` >>
      drule compile_expr_send_stack >> simp[])
  >- metis_tac[eval_expr_send_value] >>
  irule send_expr_sim >> qexists_tac `env` >> simp[] >> gen_tac >>
  irule typed_args_ready_of_case >> qexists_tac `nocalls` >> simp[] >>
  rpt gen_tac >> strip_tac >> rpt conj_tac
  >- metis_tac[expr_body_pre_send_arg]
  >- (rw[] >> gvs[int_calls_expr_def] >> metis_tac[int_calls_exprs_mem]) >>
  gvs[EVERY_MEM]
QED

Theorem compile_send_case_sim:
  !cenv ann has_gas args dflt.
    expr_sim_below cenv (expr_size (Call ann (Send has_gas) args dflt)) ==>
    expr_vv_ok cenv (Call ann (Send has_gas) args dflt)
Proof
  rpt strip_tac >> simp[expr_vv_ok_case] >> rpt gen_tac >>
  `exprs_case T ctx func cenv cx args` by
    (irule exprs_case_below >> irule expr_sim_below_mono >>
     goal_assum (drule_at Any) >> simp[expr_size_def]) >>
  metis_tac[compile_send_case]
QED
