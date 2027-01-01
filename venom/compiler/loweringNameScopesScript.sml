Theory loweringNameScopes
Ancestors
  stmtLowering exprLowering exprCallBounds moduleLowering compileVyper context compileEnv emitHelper loweringShapeDefs loweringShapeRules
  irSupply venomInst vyperAST finite_map list ASCIInumbers loweringOutputFreshness
  vyperCompiler exprSimHypsDefs compileUnit listZipProps

val decimal_name = ``\v. ?n:num. v = STRING #"%" (toString n)``;

val decimal_locals = ``\ce.
  !key v bytes. FLOOKUP ce.ce_vars key = SOME (PtrVar (Var v) bytes) ==>
    ^decimal_name v``;

val decimal_state = ``\st. EVERY (\i. EVERY ^decimal_name (inst_ir_vars i))
  (state_insts st)``;

Theorem declare_local_decimal_names:
  ^decimal_locals ce ==> ^decimal_locals (FST (declare_local ce id ty st))
Proof
  BETA_TAC >> Cases_on `ce.ce_alloca_locals` >>
  simp[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def,
    FLOOKUP_UPDATE] >> rpt strip_tac >>
  gvs[AllCaseEqs(), ASCIInumbersTheory.toString_inj] >> metis_tac[]
QED

Theorem declare_stmt_local_decimal_names:
  ^decimal_locals ce ==> ^decimal_locals (FST (declare_stmt_local ce stmt st))
Proof
  Cases_on `stmt` >>
  simp[declare_stmt_local_def, comp_return_def] >>
  MATCH_ACCEPT_TAC (BETA_RULE declare_local_decimal_names)
QED

Theorem emit_local_alloca_decimal_names:
  ^decimal_locals ce /\ ^decimal_state st ==>
  ^decimal_state (SND (emit_local_alloca ce id st))
Proof
  BETA_TAC >> strip_tac >>
  Cases_on `FLOOKUP ce.ce_vars id` >>
  simp[emit_local_alloca_def, comp_return_def] >>
  Cases_on `x` >> simp[comp_return_def] >>
  rename1 `FLOOKUP ce.ce_vars id = SOME (PtrVar opnd bytes)` >>
  Cases_on `opnd` >> simp[comp_return_def] >>
  fs[emit_inst_eq, state_insts_def, all_blocks_def, FLAT_APPEND,
    mk_inst_def, inst_ir_vars_def, inst_uses_def, operand_vars_def,
    operand_var_def] >>
  metis_tac[]
QED

val decimal_operand = ``\opnd. !v. opnd = Var v ==> ^decimal_name v``;

Triviality decimal_locals_update:
  ^decimal_locals ce /\ ^decimal_operand opnd ==>
  ^decimal_locals (ce with ce_vars := ce.ce_vars |+ (name, PtrVar opnd bytes))
Proof
  BETA_TAC >> simp[FLOOKUP_UPDATE] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem register_abi_arg_decimal_names:
  ^decimal_locals ce ==>
  ^decimal_locals
    (FST (compile_register_abi_arg ce name prim dyn info sz off opc hi adj st))
Proof
  strip_tac >>
  simp[compile_register_abi_arg_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def] >>
  ntac 4 (pairarg_tac >> simp[]) >>
  `^decimal_operand buf.buf_operand` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     simp[compile_alloc_buffer_def, emit_op_eq, comp_bind_def, comp_return_def] >>
     strip_tac >> gvs[ASCIInumbersTheory.toString_inj]) >>
  mp_tac (BETA_RULE (Q.INST [`opnd` |-> `buf.buf_operand`, `bytes` |-> `sz`]
    decimal_locals_update)) >>
  impl_tac >- (conj_tac >> fs[]) >> simp[]
QED

Theorem register_args_decimal_names:
  (!args ce off st. ^decimal_locals ce ==>
    ^decimal_locals (FST (compile_register_positional_args ce args off st))) /\
  (!args ce off sz st. ^decimal_locals ce ==>
    ^decimal_locals (FST (compile_register_constructor_args ce args off sz st)))
Proof
  BETA_TAC >> conj_tac >> Induct >>
  simp[compile_register_positional_args_def, compile_register_constructor_args_def,
    comp_return_def] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >> rpt gen_tac >>
  simp[compile_register_positional_args_def, compile_register_constructor_args_def] >>
  rpt (CASE_TAC >> gvs[]) >>
  simp[comp_bind_def, pairTheory.UNCURRY] >>
  metis_tac[BETA_RULE register_abi_arg_decimal_names]
QED

Theorem register_kwarg_vars_decimal_names:
  !args ce.
    ^decimal_locals ce /\ EVERY (\(_,opnd,_,_). ^decimal_operand opnd) args ==>
    ^decimal_locals (compile_register_kwarg_vars ce args)
Proof
  BETA_TAC >> Induct >> simp[compile_register_kwarg_vars_def] >>
  qx_gen_tac `arg` >> PairCases_on `arg` >>
  simp[compile_register_kwarg_vars_def] >>
  metis_tac[BETA_RULE decimal_locals_update]
QED

Theorem allocate_args_decimal_names:
  !args vars off.
    (!key v bytes. FLOOKUP vars key = SOME (PtrVar (Var v) bytes) ==>
      ^decimal_name v) ==>
    !key v bytes.
      FLOOKUP (FST (allocate_args sft args off vars)) key =
        SOME (PtrVar (Var v) bytes) ==> ^decimal_name v
Proof
  BETA_TAC >> Induct >> simp[allocate_args_def] >>
  PairCases >> rpt gen_tac >> strip_tac >> simp[allocate_args_def] >>
  qpat_x_assum `!vars off. _ ==> _`
    (qspecl_then [`vars |+ (h0,MemLoc off (type_mem_bytes sft h1))`,
                  `off + type_mem_bytes sft h1`] mp_tac) >>
  impl_tac >- (simp[FLOOKUP_UPDATE] >> rpt strip_tac >>
    gvs[AllCaseEqs()] >> metis_tac[]) >>
  simp[]
QED

Triviality alloc_buffer_decimal_operand:
  ^decimal_operand (FST (compile_alloc_buffer bytes st)).buf_operand
Proof
  simp[compile_alloc_buffer_def, emit_op_eq, comp_bind_def, comp_return_def,
    ASCIInumbersTheory.toString_inj]
QED

Theorem create_kwarg_allocas_decimal_names:
  !args st. EVERY (\(_,opnd,_,_). ^decimal_operand opnd)
    (FST (compile_create_kwarg_allocas ce args st))
Proof
  BETA_TAC >> Induct >> simp[compile_create_kwarg_allocas_def, comp_return_def] >>
  PairCases >> gen_tac >>
  simp[compile_create_kwarg_allocas_def, comp_bind_def, comp_return_def,
    pairTheory.UNCURRY] >>
  MATCH_ACCEPT_TAC (BETA_RULE alloc_buffer_decimal_operand)
QED

Theorem internal_param_decls_decimal_names:
  !params idx st.
    EVERY (\(_,_,opnd). ^decimal_operand opnd)
      (FST (FST (compile_internal_param_decls params idx st)))
Proof
  BETA_TAC >> Induct >>
  simp[compile_internal_param_decls_def, comp_return_def] >>
  PairCases >> rpt gen_tac >>
  simp[compile_internal_param_decls_def, comp_bind_def, comp_return_def,
    emit_op_eq, pairTheory.UNCURRY, ASCIInumbersTheory.toString_inj]
QED

Theorem materialize_internal_params_decimal_names:
  !params ce st.
    ^decimal_locals ce /\ EVERY (\(_,_,opnd). ^decimal_operand opnd) params ==>
    ^decimal_locals (FST (materialize_internal_params ce params st))
Proof
  BETA_TAC >> Induct >> simp[materialize_internal_params_def, comp_return_def] >>
  PairCases >> rpt gen_tac >> simp[materialize_internal_params_def] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `h1` >> Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  TRY (Cases_on `x` >> simp[]) >>
  simp[comp_bind_def, comp_ignore_bind_def, pairTheory.UNCURRY, emit_op_eq] >>
  qmatch_goalsub_abbrev_tac `materialize_internal_params next_env params next_state` >>
  qpat_x_assum `!ce:compile_env. !st:compile_state. _`
    (qspecl_then [`next_env`, `next_state`] match_mp_tac) >>
  UNABBREV_ALL_TAC >>
  fs[FLOOKUP_UPDATE] >> rpt strip_tac >>
  gvs[AllCaseEqs(), ASCIInumbersTheory.toString_inj] >> metis_tac[]
QED

val decimal_action = ``\(post : 'a -> bool) (m : compile_state -> 'a # compile_state).
  !st. ^decimal_state st ==> post (FST (m st)) /\ ^decimal_state (SND (m st))``;

Theorem decimal_action_bind:
  (?P. ^decimal_action P m /\ (!x. P x ==> ^(inst [alpha |-> beta] decimal_action) Q (k x))) ==>
  ^(inst [alpha |-> beta] decimal_action) Q (comp_bind m k)
Proof
  BETA_TAC >> rpt strip_tac >>
  first_x_assum (qspec_then `st` mp_tac) >>
  Cases_on `m st` >> gvs[comp_bind_def] >> metis_tac[]
QED

Triviality decimal_instruction:
  EVERY ^decimal_operand ops /\ EVERY ^decimal_name outs ==>
  EVERY ^decimal_name (inst_ir_vars (mk_inst id opc ops outs))
Proof
  simp[inst_ir_vars_def, mk_inst_def, inst_uses_def, EVERY_APPEND,
       EVERY_MEM, MEM_operand_vars_eq_Var] >>
  metis_tac[]
QED

val decimal_unit_action = inst [alpha |-> ``:unit``] decimal_action;
val decimal_operand_action = inst [alpha |-> ``:operand``] decimal_action;

Theorem decimal_emit_inst:
  EVERY ^decimal_operand ops /\ EVERY ^decimal_name outs ==>
  ^decimal_unit_action (\_. T) (emit_inst opc ops outs)
Proof
  simp[emit_inst_eq, state_insts_def, all_blocks_def, FLAT_APPEND] >>
  metis_tac[BETA_RULE decimal_instruction]
QED

Theorem decimal_emit_op:
  EVERY ^decimal_operand ops ==>
  ^decimal_operand_action ^decimal_operand (emit_op opc ops)
Proof
  simp[emit_op_eq, state_insts_def, all_blocks_def, FLAT_APPEND] >>
  rpt strip_tac >> irule (BETA_RULE decimal_instruction) >> simp[]
QED

Theorem decimal_emit_void:
  EVERY ^decimal_operand ops ==> ^decimal_unit_action (\_. T) (emit_void opc ops)
Proof
  simp[emit_void_eq, state_insts_def, all_blocks_def, FLAT_APPEND] >>
  rpt strip_tac >> irule (BETA_RULE decimal_instruction) >> simp[]
QED

val decimal_value = ``\vv.
  case vv of
    StackValue _ opnd => ^decimal_operand opnd
  | LocatedValue _ p =>
      ^decimal_operand p.ptr_operand /\ EVERY ^decimal_operand p.ptr_refs /\
      (!b. p.ptr_buf = SOME b ==> ^decimal_operand b.buf_operand)``;
val decimal_value_action = inst [alpha |-> ``:vyper_value``] decimal_action;

Theorem decimal_named_value:
  ^decimal_locals ce ==>
  ^decimal_value_action ^decimal_value (compile_name_vv ce ty name)
Proof
  BETA_TAC >> strip_tac >> Cases_on `FLOOKUP ce.ce_vars name` >>
  TRY (Cases_on `x`) >>
  simp[compile_name_vv_def, comp_bind_def, comp_ignore_bind_def,
       emit_inst_eq, comp_return_def, mk_ptr_def, state_insts_def,
       all_blocks_def, FLAT_APPEND, inst_ir_vars_def, inst_uses_def,
       operand_vars_def, mk_inst_def] >>
  metis_tac[]
QED

Theorem decimal_fresh_vars:
  !n. ^(inst [alpha |-> ``:string list``] decimal_action) (EVERY ^decimal_name) (fresh_vars n)
Proof
  BETA_TAC >> Induct >> simp[fresh_vars_def, comp_return_def] >>
  ho_match_mp_tac (BETA_RULE decimal_action_bind) >>
  exists_tac decimal_name >> BETA_TAC >> conj_tac
  >- simp[fresh_var_def, state_insts_def, all_blocks_def] >>
  gen_tac >> disch_tac >>
  ho_match_mp_tac (BETA_RULE decimal_action_bind) >>
  qexists_tac `EVERY ^decimal_name` >> BETA_TAC >> conj_tac
  >- first_assum ACCEPT_TAC >>
  simp[comp_return_def]
QED

Triviality declare_stmt_local_insts:
  state_insts (SND (declare_stmt_local ce stmt st)) = state_insts st
Proof
  Cases_on `stmt` >>
  simp[declare_stmt_local_def, comp_return_def] >>
  Cases_on `ce.ce_alloca_locals` >>
  simp[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def,
       state_insts_def, all_blocks_def]
QED

Theorem compile_stmts_decimal_step:
  (!ce stmt st. ^decimal_locals ce /\ ^decimal_state st ==>
    ^decimal_state (SND (compile_stmt ce lc ty stmt st))) ==>
  !stmts ce st. ^decimal_locals ce /\ ^decimal_state st ==>
    ^decimal_state (SND (compile_stmts ce lc ty stmts st))
Proof
  BETA_TAC >> disch_tac >> Induct >> simp[compile_stmt_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  simp[compile_stmt_def, comp_bind_def, comp_get_def] >>
  Cases_on `block_is_terminated st` >> simp[comp_return_def] >>
  simp[comp_ignore_bind_def, comp_bind_def] >>
  mp_tac (Q.INST [`stmt` |-> `h`] declare_stmt_local_insts) >>
  mp_tac (BETA_RULE (Q.INST [`stmt` |-> `h`] declare_stmt_local_decimal_names)) >>
  Cases_on `declare_stmt_local ce h st` >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!ce stmt st. _` (qspecl_then [`q`, `h`, `r`] mp_tac) >>
  Cases_on `compile_stmt q lc ty h r` >> simp[] >>
  metis_tac[]
QED

val decimal_env = ``\ce.
  ^decimal_locals ce /\
  (!key v bytes. FLOOKUP ce.ce_module_vars key = SOME (PtrVar (Var v) bytes) ==>
    ^decimal_name v) /\
  (!v bytes. ce.ce_return_buf = SOME (PtrVar (Var v) bytes) ==> ^decimal_name v) /\
  (!v bytes. ce.ce_return_pc = SOME (PtrVar (Var v) bytes) ==> ^decimal_name v) /\
  (!opnd. ce.ce_imm_alloca = SOME opnd ==> ^decimal_operand opnd)``;

val decimal_expr_callback = ``\cfn.
  !ce (ty:type) (e:expr). ^decimal_env ce ==> ^decimal_value_action ^decimal_value (cfn ce ty e)``;

val decimal_builtin_callback = ``\bfn.
  !ce (rt:type) (ty:type) (bi:builtin) (args:expr list). ^decimal_env ce ==>
    ^decimal_value_action ^decimal_value (bfn ce rt ty bi args)``;

val decimal_type_callback = ``\tfn.
  !ce (rt:type) (ty:type) (tb:type_builtin) (out:type) (args:expr list). ^decimal_env ce ==>
    ^decimal_value_action ^decimal_value (tfn ce rt ty tb out args)``;

Triviality invalid_expr_decimal:
  ^decimal_state st ==>
  ^decimal_value (FST (invalid_expr_call ty st)) /\ ^decimal_state (SND (invalid_expr_call ty st))
Proof
  simp[invalid_expr_call_def, emit_inst_eq, state_insts_def, all_blocks_def,
       FLAT_APPEND, inst_ir_vars_def, inst_uses_def, operand_vars_def, mk_inst_def]
QED

Theorem compile_expr_decimal_induction:
  (!cfn bfn tfn ce ty e.
     ^decimal_expr_callback cfn /\ ^decimal_builtin_callback bfn /\
     ^decimal_type_callback tfn /\ ^decimal_env ce ==>
     ^decimal_value_action ^decimal_value (compile_expr_body cfn bfn tfn ce ty e)) /\
  (!cfn ce rt ty bi args.
     ^decimal_expr_callback cfn /\ ^decimal_env ce ==>
     ^decimal_value_action ^decimal_value (compile_builtin_dispatch_body cfn ce rt ty bi args)) /\
  (!cfn ce rt ty tb out args.
     ^decimal_expr_callback cfn /\ ^decimal_env ce ==>
     ^decimal_value_action ^decimal_value
       (compile_type_builtin_dispatch_body cfn ce rt ty tb out args)) ==>
  (!ce ty e st. ^decimal_env ce /\ ^decimal_state st ==>
      ^decimal_value (FST (compile_expr ce ty e st)) /\
      ^decimal_state (SND (compile_expr ce ty e st))) /\
  (!ce rt ty bi args st. ^decimal_env ce /\ ^decimal_state st ==>
      ^decimal_value (FST (compile_builtin_dispatch ce rt ty bi args st)) /\
      ^decimal_state (SND (compile_builtin_dispatch ce rt ty bi args st))) /\
  (!ce rt ty tb out args st. ^decimal_env ce /\ ^decimal_state st ==>
      ^decimal_value (FST (compile_type_builtin_dispatch ce rt ty tb out args st)) /\
      ^decimal_state (SND (compile_type_builtin_dispatch ce rt ty tb out args st)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  ho_match_mp_tac compile_expr_raw_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >> BETA_TAC >> PURE_REWRITE_TAC [COND_CLAUSES] >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  FIRST_ASSUM (fn rule =>
    let val instantiated = SPEC_ALL rule
        val body_hyps = fst (dest_imp (concl instantiated))
        val applied = SPEC_ALL (UNDISCH instantiated)
        val state_hyp = fst (dest_imp (concl applied))
    in match_mp_tac (REWRITE_RULE [AND_IMP_INTRO]
         (DISCH body_hyps (DISCH state_hyp (UNDISCH applied)))) end) >>
  ASM_REWRITE_TAC [AND_CLAUSES] >>
  rpt conj_tac >> REPEAT (FIRST [GEN_TAC, DISCH_TAC]) >>
  PURE_REWRITE_TAC [expr_child_callback_def, builtin_child_callback_def,
    type_child_callback_def] >> BETA_TAC >>
  IF_CASES_TAC >>
  FIRST [match_mp_tac (BETA_RULE invalid_expr_decimal),
         FIRST_ASSUM (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO])] >>
  ASM_REWRITE_TAC [AND_CLAUSES]
QED

fun decimal_step rule =
  ho_match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) rule);

val decimal_optional_operand = ``\operand. !opnd. operand = SOME opnd ==> ^decimal_operand opnd``;

Triviality decimal_imm_load:
  ^decimal_optional_operand imm /\ ^decimal_operand off ==>
  ^decimal_operand_action ^decimal_operand (compile_imm_load_word ctor imm off)
Proof
  BETA_TAC >> strip_tac >> Cases_on `ctor` >> Cases_on `imm` >>
  PURE_ASM_REWRITE_TAC [compile_imm_load_word_def, COND_CLAUSES,
    optionTheory.option_case_def] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  TRY (decimal_step decimal_emit_op >> simp[]) >>
  ho_match_mp_tac (BETA_RULE decimal_action_bind) >>
  exists_tac decimal_operand >> BETA_TAC >> conj_tac
  >- (decimal_step decimal_emit_op >> fs[]) >>
  gen_tac >> disch_tac >> decimal_step decimal_emit_op >> simp[]
QED

Triviality decimal_imm_store:
  ^decimal_optional_operand imm /\ ^decimal_operand off /\ ^decimal_operand value ==>
  ^decimal_unit_action (\_. T) (compile_imm_store_word imm off value)
Proof
  BETA_TAC >> strip_tac >> Cases_on `imm` >>
  PURE_ASM_REWRITE_TAC [compile_imm_store_word_def, optionTheory.option_case_def] >>
  REPEAT (CHANGED_TAC BETA_TAC)
  >- (decimal_step decimal_emit_void >> simp[]) >>
  ho_match_mp_tac (BETA_RULE decimal_action_bind) >>
  exists_tac decimal_operand >> BETA_TAC >> conj_tac
  >- (decimal_step decimal_emit_op >> fs[]) >>
  gen_tac >> disch_tac >> decimal_step decimal_emit_void >> simp[]
QED

Theorem decimal_ptr_load:
  ^decimal_optional_operand imm /\ ^decimal_operand opnd ==>
  ^decimal_operand_action ^decimal_operand (compile_ptr_load ctor imm loc opnd)
Proof
  BETA_TAC >> strip_tac >> Cases_on `loc` >> PURE_REWRITE_TAC [compile_ptr_load_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  FIRST [decimal_step decimal_imm_load,
         decimal_step decimal_emit_op] >> simp[]
QED

Theorem decimal_ptr_store:
  ^decimal_optional_operand imm /\ ^decimal_operand dst /\ ^decimal_operand value ==>
  ^decimal_unit_action (\_. T) (compile_ptr_store ctor imm loc dst value)
Proof
  BETA_TAC >> strip_tac >> Cases_on `loc` >> Cases_on `ctor` >>
  PURE_ASM_REWRITE_TAC [compile_ptr_store_def, COND_CLAUSES] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  FIRST [decimal_step decimal_imm_store,
         decimal_step decimal_emit_void] >> simp[]
QED

Theorem decimal_name_expression:
  ^decimal_locals ce ==>
  ^decimal_value_action ^decimal_value (compile_expr ce ty (Name name_ty name))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_expr_raw_def] >> BETA_TAC >>
  PURE_REWRITE_TAC [compile_expr_body_def, LET_THM, vyperASTTheory.expr_case_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_step decimal_named_value >> first_assum ACCEPT_TAC
QED

fun decimal_operand_bind () =
  decimal_step decimal_action_bind >> exists_tac decimal_operand >>
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >|
    [ALL_TAC, gen_tac >> disch_tac];

Theorem decimal_compile_env_var:
  ^decimal_operand_action ^decimal_operand (compile_env_var ev)
Proof
  Cases_on `ev` >> PURE_REWRITE_TAC [compile_env_var_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  REPEAT (decimal_operand_bind ()) >> decimal_step decimal_emit_op >> simp[]
QED

Theorem decimal_emit_multi_op:
  EVERY ^decimal_operand ops ==>
  ^(inst [alpha |-> ``:operand list``] decimal_action)
    (EVERY ^decimal_operand) (emit_multi_op opc ops n)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_REWRITE_TAC [emit_multi_op_def, comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_step decimal_action_bind >> qexists_tac `EVERY ^decimal_name` >>
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_vars) >>
  gen_tac >> disch_tac >>
  decimal_step decimal_action_bind >> qexists_tac `\u:unit. T` >>
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (decimal_step decimal_emit_inst >> simp[]) >>
  simp[comp_return_def, EVERY_MAP, combinTheory.o_DEF]
QED

Triviality decimal_fresh_label:
  ^(inst [alpha |-> ``:string``] decimal_action) (\_. T) (fresh_label suffix)
Proof
  simp[fresh_label_def, state_insts_def, all_blocks_def]
QED

Triviality decimal_open_block:
  ^(inst [alpha |-> ``:string``] decimal_action) (\_. T) (new_block label)
Proof
  simp[new_block_def, state_insts_def, all_blocks_def, FLAT_APPEND, APPEND_ASSOC]
QED

Triviality decimal_fresh_name:
  ^(inst [alpha |-> ``:string``] decimal_action) ^decimal_name fresh_var
Proof
  simp[fresh_var_def, state_insts_def, all_blocks_def]
QED

val decimal_buffer = ``\(buf:buffer). ^decimal_operand buf.buf_operand``;

Theorem decimal_alloc_buffer:
  ^(inst [alpha |-> ``:buffer``] decimal_action) ^decimal_buffer (compile_alloc_buffer capacity)
Proof
  simp[compile_alloc_buffer_def, comp_return_def, comp_bind_def, emit_op_eq,
       state_insts_def, all_blocks_def, FLAT_APPEND, inst_ir_vars_def, inst_uses_def,
       mk_inst_def, operand_vars_def, operand_var_def]
QED

val decimal_option_name = ``\x. !v. x = SOME v ==> ^decimal_name v``;
val decimal_merge_names = ``EVERY ^decimal_option_name``;
val decimal_merge_action = inst [alpha |-> ``:string option list``] decimal_action;

fun action_of_goal target =
  let
    val (state, body) = dest_forall target
    val result = find_term (fn t => is_comb t andalso same_const (rator t) ``SND``
      andalso is_comb (rand t) andalso aconv (rand (rand t)) state) (snd (dest_imp body))
  in rator (rand result) end;

fun decimal_bind_with_post_tac extra_post (goal as (_, target)) =
  let
    val action = action_of_goal target
    val (head, args) = strip_comb action
    val [left, _] = args
    val result_type = fst (pairSyntax.dest_prod (snd (dom_rng (type_of left))))
    val next_result_type = fst (pairSyntax.dest_prod (snd (dom_rng (type_of action))))
    val rule =
      if next_result_type = ``:vyper_value`` then
        Q.INST [`Q` |-> `^decimal_value`]
          (INST_TYPE [beta |-> next_result_type] decimal_action_bind)
      else decimal_action_bind
    val post =
      if result_type = ``:operand`` then decimal_operand
      else if result_type = ``:string`` andalso same_const left ``fresh_var`` then decimal_name
      else if result_type = ``:buffer`` then decimal_buffer
      else if result_type = ``:vyper_value`` then decimal_value
      else if result_type = ``:string option`` then decimal_option_name
      else if result_type = ``:string option list`` then decimal_merge_names
      else if result_type = ``:unit`` orelse result_type = ``:string`` then
        mk_abs (mk_var ("value", result_type), T)
      else extra_post (left, result_type)
  in
    if same_const head ``comp_bind`` then
      (FIRST [decimal_step rule,
        decimal_step (PURE_REWRITE_RULE [AND_CLAUSES]
          (CONV_RULE (REDEPTH_CONV BETA_CONV)
            (Q.INST [`Q` |-> `\_. T`]
              (INST_TYPE [beta |-> next_result_type] decimal_action_bind))))] >>
       exists_tac post >>
       REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >|
       [ALL_TAC, gen_tac >> disch_tac]) goal
    else NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal | Bind => NO_TAC goal | Match => NO_TAC goal;

fun decimal_bind_tac goal = decimal_bind_with_post_tac (fn _ => raise Match) goal;

fun decimal_case_tac (goal as (_, target)) =
  let
    val action = action_of_goal target
    val (_, scrutinee, _) = TypeBase.dest_case action
    val rewrite = TypeBase.case_def_of (type_of scrutinee)
  in
    (Cases_on `^scrutinee` >> PURE_REWRITE_TAC [rewrite] >>
     REPEAT (CHANGED_TAC BETA_TAC)) goal
  end handle HOL_ERR _ => NO_TAC goal;

fun decimal_rule_tac rules =
  let
    fun action_head tm = fst (strip_comb (action_of_goal tm))
    fun action_rule th =
      let
        val rule = PURE_REWRITE_RULE [AND_IMP_INTRO] (CONV_RULE (REDEPTH_CONV BETA_CONV) th)
        val target = snd (dest_imp (snd (strip_forall (concl rule))))
      in SOME (action_head target, rule) end
      handle HOL_ERR _ => NONE;
    val indexed = List.mapPartial action_rule
      (rules @ map (PURE_REWRITE_RULE [AND_CLAUSES] o CONV_RULE (REDEPTH_CONV BETA_CONV)) rules)
  in
    W (fn (_, target) =>
      let val head = action_head target in
        FIRST (List.mapPartial (fn (other, rule) =>
          if same_const head other then SOME
            (ho_match_mp_tac rule ORELSE
             irule (GEN_ALL (PURE_REWRITE_RULE [RIGHT_FORALL_IMP_THM, AND_IMP_INTRO] rule)))
          else NONE) indexed)
      end handle HOL_ERR _ => NO_TAC)
  end;

fun decimal_actions_with_tac extra_steps more_rules =
  let val apply_rule = decimal_rule_tac (more_rules @
    [decimal_emit_op, decimal_emit_void, decimal_emit_inst, decimal_ptr_load, decimal_ptr_store])
  in
    REPEAT (FIRST ([decimal_bind_tac, apply_rule,
      FIRST (map (MATCH_ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))
        [decimal_fresh_label, decimal_open_block, decimal_fresh_name, decimal_alloc_buffer]),
      CHANGED_TAC (PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >>
        REPEAT (CHANGED_TAC BETA_TAC))] @ extra_steps @ [IF_CASES_TAC])) >>
    simp[comp_return_def]
  end;

fun decimal_actions_tac rules = decimal_actions_with_tac [] rules;

Theorem decimal_word_copy_loop:
  ^decimal_operand src /\ ^decimal_operand dst /\ ^decimal_operand word_count_op /\
  ^decimal_optional_operand imm ==>
  ^(inst [alpha |-> ``:string``] decimal_action) (\_. T)
    (compile_word_copy_loop_base src dst word_count_op load_loc store_loc ctor imm)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_word_copy_loop_base_def] >>
  decimal_actions_tac []
QED

Theorem decimal_lit_byte_offset:
  ^decimal_operand addr_op ==>
  ^decimal_operand_action ^decimal_operand (compile_lit_byte_offset addr_op offset)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  Cases_on `addr_op` >> PURE_REWRITE_TAC [compile_lit_byte_offset_def,
    venomStateTheory.operand_case_def] >>
  decimal_actions_tac []
QED

Theorem decimal_imm_copy_to_memory:
  !n src dst offset.
    ^decimal_optional_operand imm /\ ^decimal_operand src /\ ^decimal_operand dst ==>
    ^decimal_unit_action (\_. T) (compile_imm_copy_to_memory ctor imm src dst n offset)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct >-
    simp[compile_imm_copy_to_memory_def, comp_return_def] >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_imm_copy_to_memory_def] >>
  first_x_assum (qspecl_then [`src`, `dst`, `offset + 32`] assume_tac) >>
  FIRST_ASSUM (fn ih => decimal_actions_tac [ih, decimal_lit_byte_offset, decimal_imm_load])
QED

Theorem decimal_ensure_in_memory:
  ^decimal_optional_operand imm /\ ^decimal_operand addr_op ==>
  ^decimal_operand_action ^decimal_operand
    (compile_ensure_in_memory addr_op loc nbytes nwords ctor imm)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `loc` >>
  PURE_REWRITE_TAC [compile_ensure_in_memory_def, data_location_case_def,
    compile_storage_to_memory_def, compile_transient_to_memory_def,
    compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  decimal_actions_tac [decimal_word_copy_loop, decimal_imm_copy_to_memory]
QED

Theorem decimal_unwrap_value:
  ^decimal_env ce /\ ^decimal_value vv ==>
  ^decimal_operand_action ^decimal_operand (unwrap_value ce vv)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `vv` >>
  PURE_REWRITE_TAC [unwrap_value_def, LET_THM, vyper_value_case_def] >>
  REPEAT (CHANGED_TAC BETA_TAC)
  >- simp[comp_return_def] >>
  strip_tac >> Cases_on `p.ptr_location` >>
  PURE_ASM_REWRITE_TAC [data_location_case_def] >>
  decimal_actions_tac [decimal_ensure_in_memory]
QED

Theorem decimal_lower_value:
  ^decimal_env ce /\ ^decimal_value_action ^decimal_value (cfn ce ty e) ==>
  ^decimal_operand_action ^decimal_operand (lower_value cfn ce ty e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [lower_value_def] >>
  decimal_bind_tac >- first_assum ACCEPT_TAC >>
  decimal_step decimal_unwrap_value >> ASM_REWRITE_TAC [AND_CLAUSES]
QED

Triviality decimal_store_byte_chunks:
  !data_ptr bytes offset. ^decimal_operand data_ptr ==>
    ^decimal_unit_action (\_. T) (compile_store_byte_chunks data_ptr bytes offset)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> recInduct compile_store_byte_chunks_ind >>
  conj_tac >- simp[compile_store_byte_chunks_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `compile_store_byte_chunks data_ptr (byte::bytes) offset _` >>
  qpat_x_assum `!chunk word_val. _`
    (qspecl_then [`TAKE 32 ((byte::bytes) ++ REPLICATE 31 0w)`,
       `word_of_bytes T 0w (TAKE 32 ((byte::bytes) ++ REPLICATE 31 0w))`]
      (fn ih => disch_tac >> PURE_ONCE_REWRITE_TAC [compile_store_byte_chunks_def] >>
        decimal_actions_tac
          [MP ih (EQT_ELIM (SIMP_CONV bool_ss [] (fst (dest_imp (concl ih)))))]))
QED

Triviality decimal_bytelike_literal:
  ^(inst [alpha |-> ``:buffer``] decimal_action) ^decimal_buffer
    (compile_bytelike_literal bytes max_len)
Proof
  PURE_REWRITE_TAC [compile_bytelike_literal_def] >>
  decimal_actions_tac [decimal_store_byte_chunks]
QED

Theorem decimal_literal_value:
  ^decimal_value_action ^decimal_value (compile_literal_vv ty lit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `lit` >>
  TRY (rename1 `compile_literal_vv _ (BoolL b) _` >> Cases_on `b`) >>
  PURE_REWRITE_TAC [compile_literal_vv_def] >>
  TRY (simp[comp_return_def] >> NO_TAC) >>
  TRY (Cases_on `ty` >>
       TRY (rename1 `BaseT bt` >> Cases_on `bt`) >>
       TRY (rename1 `BytesT bs` >> Cases_on `bs`)) >>
  PURE_REWRITE_TAC [vyperASTTheory.type_case_def, vyperASTTheory.base_type_case_def,
    vyperASTTheory.bound_case_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  REPEAT (FIRST [decimal_bind_tac,
    MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_bytelike_literal)]) >>
  decimal_actions_tac [] >>
  simp[base_ptr_def, vyper_value_case_def] >>
  gen_tac >> disch_tac >>
  rename1 `compile_bytelike_literal bytes (LENGTH bytes)` >>
  mp_tac (Q.INST [`max_len` |-> `LENGTH bytes`]
    (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_bytelike_literal)) >>
  disch_then (qspec_then `st` mp_tac) >>
  Cases_on `compile_bytelike_literal bytes (LENGTH bytes) st` >>
  simp[comp_bind_def, comp_return_def]
QED

Theorem decimal_copy_memory:
  ^decimal_operand dst /\ ^decimal_operand src ==>
  ^decimal_unit_action (\_. T) (compile_copy_memory dst src nbytes)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `nbytes` >>
  PURE_REWRITE_TAC [compile_copy_memory_def] >> decimal_actions_tac []
QED

Theorem decimal_copy_memory_dynamic:
  ^decimal_operand dst /\ ^decimal_operand src /\ ^decimal_operand len_op ==>
  ^decimal_unit_action (\_. T) (compile_copy_memory_dynamic dst src len_op)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_copy_memory_dynamic_def] >> decimal_actions_tac []
QED

Theorem decimal_with_byte_offset:
  ^decimal_operand addr_op ==>
  ^decimal_operand_action ^decimal_operand (compile_with_byte_offset addr_op off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_REWRITE_TAC [compile_with_byte_offset_def] >> decimal_actions_tac []
QED

Theorem decimal_bytestring_copy:
  ^decimal_operand src /\ ^decimal_operand dst ==>
  ^decimal_unit_action (\_. T) (compile_store_bytestring src dst)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_store_bytestring_def, SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
                         fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def] >>
  decimal_actions_tac []
QED

val decimal_memory_rules =
  [decimal_bytestring_copy, decimal_copy_memory, decimal_copy_memory_dynamic,
   decimal_with_byte_offset];

fun decimal_memory_induction_tac () =
  W (fn (asms, _) => decimal_actions_tac
    (List.concat (map (CONJUNCTS o ASSUME) asms) @ decimal_memory_rules));

Theorem decimal_typed_memory:
  (!ce dst dt src sty. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_unit_action (\_. T) (compile_store_memory_typed ce dst dt src sty)) /\
  (!ce dst src dts sts doff soff. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_unit_action (\_. T) (compile_typed_copy_fields ce dst src dts sts doff soff)) /\
  (!ce dst dt src sty n. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_unit_action (\_. T) (compile_copy_sarray_typed ce dst dt src sty n)) /\
  (!ce dst dt cap src sty. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_unit_action (\_. T) (compile_copy_dynarray_typed ce dst dt cap src sty)) /\
  (!ce dst src dfs sfs doff soff. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_unit_action (\_. T) (compile_struct_typed_copy ce dst src dfs sfs doff soff))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ho_match_mp_tac compile_store_memory_typed_ind >>
  rpt conj_tac >>
  REPEAT (FIRST [W (fn (_, goal) =>
    if type_of (fst (dest_forall goal)) = ``:compile_state`` then NO_TAC else gen_tac),
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) >>
  PURE_ONCE_REWRITE_TAC [compile_store_memory_typed_def] >>
  ALL_TAC >~ [`is_word_type dt`] >-
    (IF_CASES_TAC >- decimal_actions_tac decimal_memory_rules >>
     IF_CASES_TAC >- decimal_actions_tac decimal_memory_rules >>
     IF_CASES_TAC >- decimal_actions_tac decimal_memory_rules >>
     Cases_on `dt` >> Cases_on `sty` >>
     simp_tac bool_ss [pairTheory.UNCURRY_DEF, vyperASTTheory.type_case_def] >>
     REPEAT (CHANGED_TAC decimal_case_tac) >>
     simp_tac bool_ss [vyperASTTheory.bound_case_def] >>
     TRY (simp[CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_copy_memory] >> NO_TAC) >>
     decimal_memory_induction_tac () >>
     REPEAT strip_tac >> fs[DE_MORGAN_THM] >>
     FIRST [
       rename1 `compile_typed_copy_fields ce dst src dst_tys src_tys 0 0 st` >>
       qpat_assum `!a b c d. _ ==> _ ==> _`
         (qspecl_then [`TupleT dst_tys`, `TupleT src_tys`, `src_tys`, `dst_tys`] mp_tac) >>
       simp[],
       rename1 `compile_copy_dynarray_typed ce dst dst_ty cap src src_ty st` >>
       rename1 `ArrayT src_ty (Dynamic src_cap)` >>
       FIRST_ASSUM (fn th => FIRST (map (fn ih =>
         qspecl_then [`ArrayT dst_ty (Dynamic cap)`, `ArrayT src_ty (Dynamic src_cap)`,
           `src_ty`, `Dynamic src_cap`, `dst_ty`, `Dynamic cap`, `src_cap`, `cap`] mp_tac ih)
         (CONJUNCTS th))) >> simp[],
       rename1 `compile_copy_sarray_typed ce dst dst_ty src src_ty dst_len st` >>
       rename1 `ArrayT src_ty (Fixed src_len)` >>
       FIRST_ASSUM (fn th => FIRST (map (fn ih =>
         qspecl_then [`ArrayT dst_ty (Fixed dst_len)`, `ArrayT src_ty (Fixed src_len)`,
           `src_ty`, `Fixed src_len`, `dst_ty`, `Fixed dst_len`, `src_len`, `dst_len`] mp_tac ih)
         (CONJUNCTS th))) >> simp[],
       rename1 `compile_struct_typed_copy ce dst src dst_fields src_fields 0 0 st` >>
       rename1 `(StructT dst_id,StructT src_id) = _` >>
       FIRST_ASSUM (fn th => FIRST (map (fn ih =>
         qspecl_then [`StructT dst_id`, `StructT src_id`, `src_id`, `dst_id`,
           `dst_fields`, `src_fields`] mp_tac ih) (CONJUNCTS th))) >> simp[]]) >>
  decimal_memory_induction_tac () >>
  TRY (fs[DE_MORGAN_THM] >> NO_TAC) >>
  pairarg_tac >>
  pop_assum (fn th => assume_tac th >> PURE_REWRITE_TAC [th, pairTheory.UNCURRY_DEF]) >>
  BETA_TAC >> decimal_memory_induction_tac ()
QED
Theorem decimal_store_memory:
  ^decimal_operand src /\ ^decimal_operand dst ==>
  ^decimal_unit_action (\_. T) (compile_store_memory ce src dst dt sty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_store_memory_def] >>
  decimal_actions_tac (decimal_memory_rules @ CONJUNCTS decimal_typed_memory)
QED

Theorem decimal_ifexp_arm:
  ^decimal_env ce /\ ^decimal_value vv ==>
  ^decimal_operand_action ^decimal_operand (compile_ifexp_arm ce ret_ty arm_ty vv)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_ifexp_arm_def] >>
  decimal_actions_tac [decimal_unwrap_value, decimal_store_memory] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decimal_padded_arm_refs:
  ^decimal_value vv ==>
  EVERY ^decimal_operand (pad_refs (Lit 0w) n (ifexp_arm_refs ce ty sty vv))
Proof
  Cases_on `vv` >> simp[pad_refs_def, rich_listTheory.EVERY_REPLICATE, ifexp_arm_refs_def,
    memory_refs_def, vv_refs_def, vv_location_def] >>
  rpt IF_CASES_TAC >> simp[]
QED

Triviality decimal_merge_else_edge:
  !xs ys. EVERY ^decimal_operand ys ==>
    ^decimal_merge_action ^decimal_merge_names (merge_else_edge xs ys)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  Induct >> gen_tac >> Cases_on `ys` >>
  simp_tac bool_ss [merge_else_edge_def, EVERY_DEF] >>
  strip_tac >> decimal_actions_tac [] >>
  FIRST_ASSUM ACCEPT_TAC
QED

Triviality decimal_merge_then_edge:
  !vs xs. ^decimal_merge_names vs /\ EVERY ^decimal_operand xs ==>
    ^decimal_unit_action (\_. T) (merge_then_edge vs xs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  Induct >> gen_tac >> Cases_on `xs` >>
  TRY (Cases_on `h`) >>
  simp_tac bool_ss [merge_then_edge_def, EVERY_DEF] >>
  strip_tac >> decimal_actions_tac [] >>
  FIRST_ASSUM ACCEPT_TAC
QED

Triviality decimal_merged_refs:
  !vs xs. ^decimal_merge_names vs /\ EVERY ^decimal_operand xs ==>
    EVERY ^decimal_operand (merged_refs xs vs)
Proof
  PURE_REWRITE_TAC [merged_refs_def] >> Induct >> gen_tac >> Cases_on `xs` >>
  TRY (Cases_on `h`) >>
  simp[MAP2] >> metis_tac[]
QED

Theorem decimal_ifexp_body:
  ^decimal_env ce /\
  ^decimal_value_action ^decimal_value (cfn ce (BaseT BoolT) c) /\
  ^decimal_value_action ^decimal_value (cfn ce ty a) /\
  ^decimal_value_action ^decimal_value (cfn ce ty b) ==>
  ^decimal_value_action ^decimal_value (compile_expr_body cfn bfn tfn ce ty (IfExp t c a b))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def,
    vyperASTTheory.expr_type_def, LET_THM, GSYM comp_bind_pair] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  W (fn (asms, _) => decimal_actions_tac
    (map ASSUME asms @ [decimal_lower_value, decimal_ifexp_arm,
      decimal_merge_else_edge, decimal_merge_then_edge])) >>
  TRY (Cases_on `is_word_type t`) >> simp[mk_ptr_def] >>
  REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac, gen_tac, disch_tac,
    irule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_merged_refs),
    irule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_padded_arm_refs)])
QED

Triviality decimal_value_projections:
  ^decimal_value vv ==>
  ^decimal_operand (vv_operand vv) /\ EVERY ^decimal_operand (vv_refs vv)
Proof
  Cases_on `vv` >> simp[vv_operand_def, vv_refs_def]
QED

Theorem decimal_attribute:
  ^decimal_value_action ^decimal_value (cfn ce ty base_e) ==>
  ^decimal_value_action ^decimal_value (compile_attribute cfn ce ret_ty ty base_e field_name)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_attribute_def] >>
  decimal_actions_tac [] >> simp[mk_ptr_def] >>
  drule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_value_projections) >> simp[]
QED

Theorem decimal_struct_lit:
  !fields buf off.
    ^decimal_expr_callback cfn /\ ^decimal_env ce /\ ^decimal_operand buf ==>
    ^decimal_operand_action ^decimal_operand (compile_struct_lit cfn ce ty fields buf off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  Induct >> rpt gen_tac
  >- simp[compile_struct_lit_def, comp_return_def] >>
  Cases_on `h` >> strip_tac >>
  rename1 `compile_struct_lit cfn ce ty ((field_name,e)::fields) buf off` >>
  `^decimal_env ce` by (REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  `^decimal_value_action ^decimal_value (cfn ce (expr_type e) e)` by
    (REPEAT (CHANGED_TAC BETA_TAC) >>
     qpat_assum `!ce ty e. _` (qspecl_then [`ce`,`expr_type e`,`e`] mp_tac) >>
     disch_then (fn th => MATCH_MP_TAC th) >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_struct_lit_def] >>
  PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
  decimal_bind_tac
  >- (decimal_step decimal_unwrap_value >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  decimal_bind_tac
  >- (decimal_step decimal_store_memory >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
  qpat_assum `!buf off. _ ==> !st. _ ==>
    _ /\ EVERY _ (state_insts (SND (compile_struct_lit _ _ _ _ buf off st)))`
    ho_match_mp_tac >>
  REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])
QED

Theorem decimal_expr_leaves:
  (^decimal_value_action ^decimal_value
     (compile_expr_body cfn bfn tfn ce ty (Literal t lit))) /\
  (^decimal_env ce ==> ^decimal_value_action ^decimal_value
     (compile_expr_body cfn bfn tfn ce ty (Name t name))) /\
  (^decimal_value_action ^decimal_value
     (compile_expr_body cfn bfn tfn ce ty (FlagMember t nsid member_name))) /\
  (^decimal_value_action ^decimal_value
     (compile_expr_body cfn bfn tfn ce ty (TopLevelName t nsid)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def,
    vyperASTTheory.expr_type_def, LET_THM, GSYM comp_bind_pair] >>
  REPEAT (CHANGED_TAC BETA_TAC) >|
  [MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_literal_value),
   strip_tac >> MATCH_MP_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_named_value) >> FIRST_ASSUM ACCEPT_TAC,
   simp[],
   Cases_on `FLOOKUP ce.ce_module_vars nsid` >>
     TRY (Cases_on `x`) >> simp[mk_ptr_def] >>
     decimal_actions_tac []]
QED

Theorem decimal_struct_expr:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_expr_body cfn bfn tfn ce ty (StructLit rt name fields))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def,
    vyperASTTheory.expr_type_def, LET_THM, GSYM comp_bind_pair] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_actions_tac [decimal_struct_lit] >> simp[base_ptr_def] >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem decimal_materialize_vv:
  ^decimal_env ce /\ ^decimal_value vv ==>
  ^decimal_operand_action ^decimal_operand (compile_materialize_vv ce ty vv)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_materialize_vv_def] >>
  decimal_actions_tac [decimal_unwrap_value, decimal_store_memory] >>
  rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem decimal_snapshot_vv:
  ^decimal_env ce /\ ^decimal_value vv ==>
  ^decimal_value_action ^decimal_value (compile_snapshot_vv ce copy vv)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_snapshot_vv_def] >>
  decimal_actions_tac [decimal_unwrap_value, decimal_materialize_vv] >>
  simp[mk_ptr_def] >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem decimal_place_operations:
  (!p. ^decimal_operand p ==>
    ^decimal_operand_action ^decimal_operand (compile_bytestring_hash p)) /\
  (!base key. ^decimal_operand base /\ ^decimal_operand key ==>
    ^decimal_operand_action ^decimal_operand (compile_mapping_subscript base key)) /\
  (!base off. ^decimal_operand base ==>
    ^decimal_operand_action ^decimal_operand (compile_tuple_subscript base off)) /\
  (!base ws size ctor imm loc. ^decimal_operand base /\ ^decimal_optional_operand imm ==>
    ^decimal_operand_action ^decimal_operand (compile_dynarray_pop base ws size ctor imm loc))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC [compile_bytestring_hash_def, compile_mapping_subscript_def,
    compile_tuple_subscript_def, compile_dynarray_pop_def] >>
  decimal_actions_tac []
QED

Theorem decimal_array_subscript:
  ^decimal_operand base_op /\ ^decimal_operand idx /\
  ^decimal_operand_action ^decimal_operand (loader base_op) ==>
  ^decimal_operand_action ^decimal_operand
    (compile_array_subscript base_op idx dynamic static_count ws elem_size signed_idx loader)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_array_subscript_def] >>
  decimal_actions_tac [] >> rpt strip_tac >>
  qpat_assum `!st. _ ==> _ /\ EVERY _ (state_insts (SND (loader base_op st)))`
    (qspec_then `st` mp_tac) >> simp[]
QED

Theorem decimal_mapping_key:
  ^decimal_env ce /\ ^decimal_value_action ^decimal_value (cfn ce (expr_type e) e) ==>
  ^decimal_operand_action ^decimal_operand (lower_mapping_key cfn ce kt e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  `^decimal_operand_action ^decimal_operand (lower_value cfn ce (expr_type e) e)` by
    (REPEAT (CHANGED_TAC BETA_TAC) >> decimal_step decimal_lower_value >>
     REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac])) >>
  PURE_REWRITE_TAC [lower_mapping_key_def] >>
  IF_CASES_TAC >| [ALL_TAC, FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))] >>
  Cases_on `bytestring_literal_hash e` >> simp_tac bool_ss [optionTheory.option_case_def]
  >- (decimal_bind_tac >- FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
      decimal_step (cj 1 decimal_place_operations) >> FIRST_ASSUM ACCEPT_TAC) >>
  simp[comp_return_def]
QED

Theorem decimal_subscript:
  ^decimal_env ce /\ ^decimal_value_action ^decimal_value (cfn ce ty obj) /\
  ^decimal_value_action ^decimal_value (cfn ce ty idx) /\
  ^decimal_value_action ^decimal_value (cfn ce (expr_type idx) idx) ==>
  ^decimal_value_action ^decimal_value (compile_subscript cfn ce rt ty obj idx)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_subscript_def, LET_THM] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- FIRST_ASSUM ACCEPT_TAC >>
  decimal_bind_tac
  >- (IF_CASES_TAC >- (decimal_step decimal_snapshot_vv >>
      REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac])) >> simp[comp_return_def]) >>
  drule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_value_projections) >> strip_tac >>
  Cases_on `place_type ce obj` >>
  simp_tac bool_ss [place_ty_case_def]
  >- (decimal_actions_tac (decimal_mapping_key :: CONJUNCTS decimal_place_operations) >>
      simp[mk_ptr_def] >> REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac])) >>
  rename1 `place_type ce obj = ValPT bt` >> Cases_on `bt` >>
  simp_tac bool_ss [vyperASTTheory.type_case_def] >>
  decimal_actions_tac
    (decimal_array_subscript :: decimal_lower_value :: CONJUNCTS decimal_place_operations) >>
  simp[mk_ptr_def] >>
  REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac]) >>
  decimal_step decimal_ptr_load >> rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED


(* The recursive result carries the target operand and both operands in every
   saved bounds check. The recursive subscript bind reads the former and
   appends to the latter. Track these as one postcondition on the pair. *)
val decimal_target_ref = ``\(r : (operand # data_location option # place_ty option) #
                                   (operand # operand # data_location) list).
  ^decimal_operand (FST (FST r)) /\
  EVERY (\(base_op, idx, loc). ^decimal_operand base_op /\ ^decimal_operand idx) (SND r)``;
val decimal_target_ref_action = inst
  [alpha |-> ``:(operand # data_location option # place_ty option) #
               (operand # operand # data_location) list``] decimal_action;

(* Shared interfaces for the remaining decimal-name arms. *)
val decimal_operand_pair = ``\(p : operand # operand).
  ^decimal_operand (FST p) /\ ^decimal_operand (SND p)``;
val decimal_value_rows = ``EVERY (\(row : vyper_value # type). ^decimal_value (FST row))``;
val decimal_values_of_length = ``\n (vs : vyper_value list).
  EVERY ^decimal_value vs /\ LENGTH vs = n``;
val decimal_values_action = inst [alpha |-> ``:vyper_value list``] decimal_action;

val decimal_encode_rows_contract = ``!ce dst rows.
  ^decimal_env ce /\ ^decimal_operand dst /\ ^decimal_value_rows rows ==>
  ^decimal_operand_action ^decimal_operand (compile_abi_encode_values_to_buf ce dst rows)``;

val decimal_decode_to_buf_contract = ``!dst src load_opc base hi info.
  ^decimal_operand dst /\ ^decimal_operand src /\ ^decimal_operand base /\ ^decimal_operand hi ==>
  ^decimal_unit_action (\_. T) (compile_abi_decode_to_buf dst src load_opc base hi info)``;

val decimal_create_ctor_args_contract = ``!cfn ce es.
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_values_action (^decimal_values_of_length (LENGTH es))
    (compile_create_ctor_args cfn ce es)``;

(* Convert state-pair lets to binds without unfolding actions under them.
   Pass only the selected body equations and constructor rewrites. *)
val decimal_normalize_tac =
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [LET_THM, GSYM comp_bind_pair,
    pairTheory.UNCURRY_DEF, comp_ignore_bind_def] >> BETA_TAC));

fun decimal_body_tac equations constructors =
  PURE_ONCE_REWRITE_TAC equations >> PURE_REWRITE_TAC constructors >>
  decimal_normalize_tac;

(* The caller chooses the producer postcondition, which may be stronger
   than the usual postcondition for its result type. The first subgoal is
   the producer action; the second has the postcondition as an assumption. *)
fun decimal_bind_post_tac post (goal as (_, target)) =
  let
    val action = action_of_goal target
    val (head, _) = strip_comb action
    val (state, body) = dest_forall target
    val (result, _) = dest_conj (snd (dest_imp body))
    val output = pairSyntax.mk_fst (mk_comb (action, state))
    val value = variant (free_vars result) (mk_var ("value", type_of output))
    val target_post = mk_abs (value, subst [output |-> value] result)
    val rule = Q.INST [`Q` |-> `^target_post`]
      (INST_TYPE [beta |-> type_of output] decimal_action_bind)
  in
    if same_const head ``comp_bind`` andalso not (free_in state target_post) then
      (decimal_step rule >> exists_tac post >> decimal_normalize_tac >>
       conj_tac >| [ALL_TAC, gen_tac >> disch_tac]) goal
    else NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal;

(* Use an action fact at one concrete state, keeping both its conclusions
   while exposing just the returned pair. *)
fun decimal_split_result_tac state rule =
  let
    val fact = CONV_RULE (REDEPTH_CONV BETA_CONV) rule
    val action = action_of_goal (concl fact)
  in
    qspec_then `^state` mp_tac fact >> Cases_on `^action ^state` >>
    ASM_REWRITE_TAC [pairTheory.FST, pairTheory.SND]
  end;

Theorem decimal_result_wrappers[local]:
  ^decimal_operand_action ^decimal_operand m ==>
  ^decimal_value_action ^decimal_value (\st. as_stack_val ty (m st)) /\
  ^decimal_value_action ^decimal_value (\st. as_ptr_val ty loc (m st))
Proof
  BETA_TAC >> disch_tac >> conj_tac >> qx_gen_tac `st` >> disch_tac >>
  first_assum (decimal_split_result_tac ``st : compile_state``) >>
  simp[as_stack_val_def, as_ptr_val_def, mk_ptr_def]
QED

Theorem decimal_lower_value_callback[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_operand_action ^decimal_operand (lower_value cfn ce ty e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_lower_value) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `!ce ty e. _` (qspecl_then [`ce`, `ty`, `e`] match_mp_tac) >>
  first_assum ACCEPT_TAC
QED

(* Byte sources, slice outputs, and memory-builtin actions. *)
val decimal_operand_pair_action = inst [alpha |-> ``:operand # operand``] decimal_action;
val decimal_buffer_action = inst [alpha |-> ``:buffer``] decimal_action;

fun decimal_byte_pair_bind_tac (goal as (_, target)) =
  let
    val (head, args) = strip_comb (action_of_goal target)
  in
    case args of
      [left, _] =>
        let val ty = fst (pairSyntax.dest_prod (snd (dom_rng (type_of left))))
        in
          if not (same_const head ``comp_bind``) then NO_TAC goal
          else if ty = ``:operand # operand`` then
            (decimal_bind_post_tac decimal_operand_pair >>
             PURE_REWRITE_TAC [pairTheory.UNCURRY] >> REPEAT (CHANGED_TAC BETA_TAC)) goal
          else if ty = ``:operand`` then decimal_bind_post_tac decimal_operand goal
          else if ty = ``:buffer`` then decimal_bind_post_tac decimal_buffer goal
          else NO_TAC goal
        end
    | _ => NO_TAC goal
  end handle HOL_ERR _ => NO_TAC goal;

Theorem decimal_bytestring_src[local]:
  ^decimal_operand src ==>
  ^decimal_operand_pair_action ^decimal_operand_pair (compile_bytestring_src src)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_bytestring_src_def] >>
  decimal_actions_with_tac [decimal_byte_pair_bind_tac] []
QED

Theorem decimal_assert_slice_bounds[local]:
  ^decimal_operand start /\ ^decimal_operand len /\ ^decimal_operand src_len ==>
  ^decimal_unit_action (\_. T) (compile_assert_slice_bounds start len src_len)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_assert_slice_bounds_def] >>
  decimal_actions_tac []
QED

Theorem decimal_slice_out_buf[local]:
  ^decimal_operand_pair_action ^decimal_operand_pair (compile_slice_out_buf out_sz)
Proof
  decimal_body_tac [builtinBytesTheory.compile_slice_out_buf_def] [] >>
  decimal_actions_with_tac [decimal_byte_pair_bind_tac] []
QED

Theorem decimal_slice_emitters[local]:
  (!src_len src_data start len size.
    ^decimal_operand src_len /\ ^decimal_operand src_data /\
    ^decimal_operand start /\ ^decimal_operand len ==>
    ^decimal_operand_action ^decimal_operand (compile_slice_data src_len src_data start len size)) /\
  (!start len size. ^decimal_operand start /\ ^decimal_operand len ==>
    ^decimal_operand_action ^decimal_operand (compile_slice_calldata start len size)) /\
  (!start len size. ^decimal_operand start /\ ^decimal_operand len ==>
    ^decimal_operand_action ^decimal_operand (compile_slice_code start len size)) /\
  (!addr start len size. ^decimal_operand addr /\ ^decimal_operand start /\ ^decimal_operand len ==>
    ^decimal_operand_action ^decimal_operand (compile_slice_extcode addr start len size))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_slice_data_def,
    builtinBytesTheory.compile_slice_calldata_def, builtinBytesTheory.compile_slice_code_def,
    builtinBytesTheory.compile_slice_extcode_def] >>
  decimal_actions_with_tac
    [decimal_byte_pair_bind_tac,
     MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_slice_out_buf)]
    [decimal_assert_slice_bounds]
QED

Theorem decimal_extract32_load[local]:
  ^decimal_operand src_len /\ ^decimal_operand src_data /\ ^decimal_operand start ==>
  ^decimal_operand_action ^decimal_operand (compile_extract32_load src_len src_data start)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [builtinBytesTheory.compile_extract32_load_def] >>
  decimal_actions_tac [decimal_assert_slice_bounds]
QED

Theorem decimal_concat[local]:
  !es infos. ^decimal_env ce /\ ^decimal_expr_callback cfn /\
    ^decimal_operand data_ptr /\ ^decimal_operand off_ptr ==>
    ^decimal_unit_action (\_. T) (compile_concat cfn ce es data_ptr infos off_ptr)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct >- simp[compile_concat_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `infos` >-
    simp[compile_concat_def, comp_return_def] >>
  rename1 `compile_concat _ _ (_::_) _ (info::infos) _ _` >> PairCases_on `info` >>
  PURE_ONCE_REWRITE_TAC [compile_concat_def] >>
  qpat_assum `!infos. _` (qspec_then `infos` assume_tac) >>
  pop_assum (fn ih => decimal_actions_tac [ih, decimal_lower_value_callback]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem decimal_uint2str[local]:
  ^decimal_operand v ==>
  ^decimal_operand_action ^decimal_operand (compile_uint2str v digits out_sz)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_REWRITE_TAC [builtinStringsTheory.compile_uint2str_def] >>
  decimal_actions_tac []
QED

Theorem decimal_memory_refs[local]:
  ^decimal_value vv ==> EVERY ^decimal_operand (memory_refs vv)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  drule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_value_projections) >>
  rw[memory_refs_def] >> simp[]
QED

Theorem decimal_zero_words[local]:
  !n. ^decimal_operand base_op ==>
    ^decimal_unit_action (\_. T) (compile_zero_words base_op n)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct >-
    simp[builtinSimpleTheory.compile_zero_words_def, comp_return_def] >>
  disch_tac >> PURE_ONCE_REWRITE_TAC [builtinSimpleTheory.compile_zero_words_def] >>
  qpat_assum `_ ==> !st. _` (fn ih => decimal_actions_tac [ih])
QED

Theorem decimal_builtin_empty_complex[local]:
  ^decimal_buffer_action ^decimal_buffer (compile_builtin_empty_complex out_sz is_bytestring)
Proof
  decimal_body_tac [builtinSimpleTheory.compile_builtin_empty_complex_def] [] >>
  decimal_actions_tac [decimal_zero_words]
QED

Theorem decimal_load_bytestring_as_word[local]:
  ^decimal_operand v ==>
  ^decimal_operand_pair_action ^decimal_operand_pair (load_bytestring_as_word v shift_opc)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> PURE_REWRITE_TAC [load_bytestring_as_word_def] >>
  decimal_actions_with_tac [decimal_byte_pair_bind_tac] []
QED

Theorem decimal_int_clamp[local]:
  ^decimal_operand v ==>
  ^decimal_operand_action ^decimal_operand (compile_int_clamp signed bits v)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> PURE_REWRITE_TAC [compile_int_clamp_def] >>
  decimal_actions_tac []
QED

Theorem decimal_clamp[local]:
  ^decimal_operand v ==> ^decimal_unit_action (\_. T) (compile_clamp v ty)
Proof
  BETA_TAC >> disch_tac >> Cases_on `type_bounds ty` >>
  decimal_body_tac [compile_clamp_def] [] >>
  ASM_REWRITE_TAC [pairTheory.UNCURRY_DEF] >> decimal_normalize_tac >>
  decimal_actions_tac []
QED

Theorem decimal_clamp_and_return[local]:
  ^decimal_operand v ==>
  ^decimal_operand_action ^decimal_operand (clamp_and_return v ty)
Proof
  BETA_TAC >> disch_tac >> decimal_body_tac [clamp_and_return_def] [] >>
  decimal_actions_tac [decimal_clamp]
QED

Theorem decimal_type_convert_emitters[local]:
  (!v cv. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_type_convert v cv)) /\
  (!dst v src. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_bytestring_widen_copy dst v src)) /\
  (!v ty. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_clamp_basetype v ty))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >-
    (rpt gen_tac >> disch_tac >> Cases_on `cv` >> PURE_REWRITE_TAC [compile_type_convert_def] >>
     decimal_actions_with_tac [decimal_byte_pair_bind_tac]
       [decimal_int_clamp, decimal_load_bytestring_as_word]) >>
  conj_tac >-
    (rpt gen_tac >> disch_tac >> PURE_REWRITE_TAC [compile_bytestring_widen_copy_def] >>
     decimal_actions_tac [decimal_copy_memory]) >>
  rpt gen_tac >> disch_tac >> Cases_on `ty` >>
  PURE_REWRITE_TAC [compile_clamp_basetype_def] >>
  ALL_TAC >~ [`BaseT bt`] >-
    (Cases_on `bt` >> PURE_REWRITE_TAC [compile_clamp_basetype_def] >>
     ALL_TAC >~ [`BytesT bound`] >-
       (Cases_on `bound` >> PURE_REWRITE_TAC [compile_clamp_basetype_def] >> decimal_actions_tac []) >>
     decimal_actions_tac [decimal_clamp_and_return]) >>
  simp[comp_return_def]
QED

(* ABI encoding: first-order helpers and the four mutually recursive actions. *)
Theorem decimal_abi_encode_static[local]:
  ^decimal_operand dst /\ ^decimal_operand src ==>
  ^decimal_operand_action ^decimal_operand (compile_abi_encode_static dst src)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_static_def] >>
  decimal_actions_tac []
QED

Theorem decimal_abi_encode_static_info[local]:
  ^decimal_operand dst /\ ^decimal_operand src ==>
  ^decimal_operand_action ^decimal_operand (compile_abi_encode_static_info dst src info)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `info` >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_static_info_def] >>
  decimal_actions_tac [decimal_abi_encode_static]
QED

Theorem decimal_abi_encode_dyn_static_loop[local]:
  ^decimal_operand dst /\ ^decimal_operand src /\ ^decimal_operand len ==>
  ^decimal_operand_action ^decimal_operand
    (compile_abi_encode_dyn_static_loop dst src info asz msz len)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_dyn_static_loop_def] >>
  decimal_actions_tac [decimal_abi_encode_static_info]
QED

Theorem decimal_abi_encode_rec[local]:
  (!dst cp ci dyn off dp. ^decimal_operand dst /\ ^decimal_operand cp /\
    ^decimal_operand dp ==> ^decimal_operand_action ^decimal_operand
      (compile_abi_encode_child dst cp ci dyn off dp)) /\
  (!dst src info. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_operand_action ^decimal_operand (compile_abi_encode_to_buf dst src info)) /\
  (!dst src elems so ho dp. ^decimal_operand dst /\ ^decimal_operand src /\
    ^decimal_operand dp ==> ^decimal_operand_action ^decimal_operand
      (compile_abi_encode_complex_elems dst src elems so ho dp)) /\
  (!dst src ei asz msz len. ^decimal_operand dst /\ ^decimal_operand src /\
    ^decimal_operand len ==> ^decimal_operand_action ^decimal_operand
      (compile_abi_encode_dyn_loop dst src ei asz msz len))
Proof
  BETA_TAC >>
  ho_match_mp_tac abiEncoderTheory.compile_abi_encode_child_ind >> rpt conj_tac >>
  REPEAT (FIRST [W (fn (_, goal) =>
    if type_of (fst (dest_forall goal)) = ``:compile_state`` then NO_TAC else gen_tac),
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_encode_child_def] >|
    [ALL_TAC, ALL_TAC, ALL_TAC, ALL_TAC, ALL_TAC, ALL_TAC,
     (* Complex entries need to supply the fresh offset cell to the IH. *)
     PURE_REWRITE_TAC [LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
     (IF_CASES_TAC >-
       (decimal_actions_tac [] >>
        FIRST_ASSUM (fn ih => decimal_rule_tac [ih]) >> simp[] >>
        qexists_tac `dyn_ptr_alloc` >> simp[])),
     ALL_TAC, ALL_TAC,
     (* The dynamic loop's IH is guarded by both buffer allocations. *)
     decimal_normalize_tac >>
     decimal_actions_tac [] >>
     qpat_x_assum `!ip ia dp da d s. _`
       (qspecl_then [`i_ptr_alloc.buf_operand`, `i_ptr_alloc`,
         `dyn_ptr_alloc.buf_operand`, `dyn_ptr_alloc`]
          (mp_tac o SIMP_RULE bool_ss [])) >>
     disch_then (qspecl_then [`child_dst`, `child_src`] mp_tac) >>
     simp[] >>
     disch_then (fn ih => gen_tac >> disch_tac >> qspec_then `st` mp_tac ih) >>
     disch_then drule >> disch_then (ACCEPT_TAC o CONJUNCT1)] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  (* An IH is usable once its guard and the recursive operand facts hold. *)
  decimal_actions_with_tac
    [FIRST_ASSUM (fn ih => decimal_rule_tac [ih] >> fs[] >> NO_TAC)]
    [decimal_abi_encode_static, decimal_abi_encode_dyn_static_loop]
QED

Theorem decimal_abi_encode_rows[local]:
  !rows static_ofst.
    ^decimal_env ce /\ ^decimal_operand dst /\ ^decimal_operand cursor /\
    ^decimal_value_rows rows ==>
    ^decimal_unit_action (\_. T)
      (compile_abi_encode_value_rows ce dst cursor static_ofst rows)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp[compile_abi_encode_value_rows_def, comp_return_def] >>
  gen_tac >> rename1 `compile_abi_encode_value_rows _ _ _ _ (row::rows)` >>
  Cases_on `row` >> simp_tac bool_ss [EVERY_DEF, pairTheory.FST] >>
  rpt gen_tac >> strip_tac >>
  decimal_body_tac [compile_abi_encode_value_rows_def] [] >>
  qpat_assum `!offset:num. _` (fn ih => decimal_actions_tac
    (ih :: decimal_unwrap_value :: decimal_store_memory :: CONJUNCTS decimal_abi_encode_rec)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem decimal_abi_encode_values_to_buf[local]:
  ^decimal_encode_rows_contract
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt gen_tac >> strip_tac >>
  decimal_body_tac [compile_abi_encode_values_to_buf_def] [] >>
  decimal_actions_tac [decimal_abi_encode_rows] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Instantiate the generic projection from the saved EVERY fact before
   simplifying the projected predicate. *)
val decimal_zip_rows_tac =
  drule (INST_TYPE [beta |-> ``:type``] listZipPropsTheory.EVERY_FST_ZIP) >>
  disch_then (MATCH_ACCEPT_TAC o SIMP_RULE bool_ss [combinTheory.o_DEF]);

Theorem decimal_abi_encode_payload[local]:
  ^decimal_env ce /\ ^decimal_operand dst /\
  (if single then vals <> [] /\ EVERY ^decimal_value vals
   else EVERY ^decimal_value vals /\ LENGTH vals = LENGTH tys) ==>
  ^decimal_operand_action ^decimal_operand (compile_abi_encode_payload ce single vals tys dst)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `single` >>
  PURE_REWRITE_TAC [COND_CLAUSES] >> strip_tac >>
  decimal_body_tac [compile_abi_encode_payload_def] [COND_CLAUSES]
  >- (Cases_on `vals` >> gvs[] >>
      decimal_actions_tac (decimal_unwrap_value :: CONJUNCTS decimal_abi_encode_rec) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_step decimal_abi_encode_values_to_buf >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, decimal_zip_rows_tac]
QED

Theorem decimal_lower_abi_encode[local]:
  (!dst. ^decimal_operand dst ==> ^decimal_operand_action ^decimal_operand (encode dst)) ==>
  ^decimal_operand_action ^decimal_operand (lower_abi_encode mid maxlen encode)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `mid` >>
  decimal_body_tac [builtinAbiTheory.lower_abi_encode_def] [optionTheory.option_case_def] >>
  simp_tac bool_ss [arithmeticTheory.GREATER_DEF, DECIDE ``~(0 < 0)``, DECIDE ``0 < 4``] >>
  decimal_actions_with_tac
    [qpat_assum `!dst:operand. _ ==> !st:compile_state. _`
       (fn enc => match_mp_tac enc >> simp[] >> NO_TAC)] []
QED

(* Decimal operands through the ABI decoder. *)
Theorem decimal_abi_clamp_basetype[local]:
  ^decimal_operand v ==>
  ^decimal_unit_action (\_. T) (compile_abi_clamp_basetype v clamp)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `clamp` >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_clamp_basetype_def,
    abiEncoderTheory.compile_abi_int_clamp_def,
    abiEncoderTheory.compile_abi_bytes_clamp_def] >>
  decimal_actions_tac []
QED

Theorem decimal_abi_decode_addr_checks[local]:
  (!base pos. ^decimal_operand base /\ ^decimal_operand pos ==>
     ^decimal_operand_action ^decimal_operand (compile_abi_dec_addr base pos)) /\
  (!start finish hi. ^decimal_operand start /\ ^decimal_operand finish /\
     ^decimal_operand hi ==>
     ^decimal_unit_action (\_. T) (compile_abi_decode_range_check start finish hi)) /\
  (!finish hi. ^decimal_operand finish /\ ^decimal_operand hi ==>
     ^decimal_unit_action (\_. T) (compile_abi_decode_end_check finish hi)) /\
  (!ptr base hi. ^decimal_operand ptr /\ ^decimal_operand base /\ ^decimal_operand hi ==>
     ^decimal_unit_action (\_. T) (compile_abi_decode_ptr_bound ptr base hi))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_dec_addr_def,
    abiEncoderTheory.compile_abi_decode_range_check_def,
    abiEncoderTheory.compile_abi_decode_end_check_def,
    abiEncoderTheory.compile_abi_decode_ptr_bound_def] >>
  decimal_actions_tac []
QED

Theorem decimal_abi_decode_helpers[local]:
  (!src dst opc clamp. ^decimal_operand src /\ ^decimal_operand dst ==>
     ^decimal_unit_action (\_. T)
       (compile_abi_decode_static src dst opc (\v. compile_abi_clamp_basetype v clamp))) /\
  (!src dyn off opc base hi. ^decimal_operand src /\ ^decimal_operand base /\
     ^decimal_operand hi ==>
     ^decimal_operand_action ^decimal_operand
       (compile_getelemptr_abi src dyn off opc base hi)) /\
  (!opc base elem src hi sz. ^decimal_operand base /\ ^decimal_operand elem /\
     ^decimal_operand src /\ ^decimal_operand hi ==>
     ^decimal_operand_action ^decimal_operand
       (compile_abi_decode_dyn_elem_ptr opc base elem src hi sz))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_static_def,
    abiEncoderTheory.compile_getelemptr_abi_def,
    abiEncoderTheory.compile_abi_decode_dyn_elem_ptr_def] >>
  decimal_actions_tac (decimal_abi_clamp_basetype :: CONJUNCTS decimal_abi_decode_addr_checks)
QED

Theorem decimal_abi_decode_copy_case[local]:
  EVERY ^decimal_operand ops ==>
  ^decimal_unit_action (\_. T)
    (case opc of CALLDATALOAD => emit_void CALLDATACOPY ops
       | DLOAD => emit_void DLOADBYTES ops | _ => emit_void MCOPY ops)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `opc` >>
  PURE_REWRITE_TAC [opcode_case_def] >>
  decimal_step decimal_emit_void >> first_assum ACCEPT_TAC
QED

val decimal_abi_decode_rules = decimal_abi_decode_copy_case ::
  CONJUNCTS decimal_abi_decode_addr_checks @ CONJUNCTS decimal_abi_decode_helpers;

Theorem decimal_abi_decode_rec[local]:
  ^decimal_decode_to_buf_contract /\
  (!dst src load_opc base hi elems abi_off vyper_off.
     ^decimal_operand dst /\ ^decimal_operand src /\
     ^decimal_operand base /\ ^decimal_operand hi ==>
     ^decimal_unit_action (\_. T)
       (compile_abi_decode_complex_elems dst src load_opc base hi elems abi_off vyper_off)) /\
  (!dst src load_opc base hi info abi_sz mem_sz index_cell count.
     ^decimal_operand dst /\ ^decimal_operand src /\ ^decimal_operand base /\
     ^decimal_operand hi /\ ^decimal_operand index_cell /\ ^decimal_operand count ==>
     ^decimal_unit_action (\_. T)
       (compile_abi_decode_dyn_loop dst src load_opc base hi info abi_sz mem_sz index_cell count))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  ho_match_mp_tac abiEncoderTheory.compile_abi_decode_to_buf_ind >> rpt conj_tac >>
  REPEAT (FIRST [W (fn (_, goal) =>
    if type_of (fst (dest_forall goal)) = ``:compile_state`` then NO_TAC else gen_tac),
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]) >>
  PURE_ONCE_REWRITE_TAC [abiEncoderTheory.compile_abi_decode_to_buf_def] >>
  decimal_normalize_tac
  >- decimal_actions_tac decimal_abi_decode_rules
  >- decimal_actions_tac decimal_abi_decode_rules
  >- (qpat_x_assum `!bulk ip buf cnt. _ ==> _ ==> _` (qspec_then `F` mp_tac) >>
      simp_tac bool_ss [DE_MORGAN_THM, AND_IMP_INTRO] >> disch_tac >>
      W (fn (asms, _) => decimal_actions_tac (map ASSUME asms @ decimal_abi_decode_rules)) >>
      fs[DE_MORGAN_THM])
  >- (IF_CASES_TAC >> RULE_ASSUM_TAC (SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
      W (fn (asms, _) => decimal_actions_tac (map ASSUME asms @ decimal_abi_decode_rules)))
  >- decimal_actions_tac decimal_abi_decode_rules >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [AND_IMP_INTRO]) >>
  W (fn (asms, _) => decimal_actions_tac (map ASSUME asms @ decimal_abi_decode_rules))
QED

Theorem decimal_lower_abi_decode[local]:
  ^decimal_operand data ==>
  ^decimal_operand_action ^decimal_operand
    (lower_abi_decode data info min_size max_size out_size)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  decimal_body_tac [builtinAbiTheory.lower_abi_decode_def] [] >>
  decimal_actions_tac [CONJUNCT1 decimal_abi_decode_rec]
QED

(* Argument staging and keyword operands. *)
fun decimal_callback_at ce ty e =
  qpat_assum `!_ _ _. _ ==> !_. _` (qspecl_then [ce,ty,e] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> BETA_TAC >> simp[];

Theorem decimal_cenv_without_defaults[local]:
  ^decimal_env ce ==> ^decimal_env (cenv_without_defaults ce name)
Proof
  BETA_TAC >> strip_tac >> simp[cenv_without_defaults_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Theorem decimal_store_multi_results[local]:
  !ops off. ^decimal_operand buf /\ EVERY ^decimal_operand ops ==>
    ^decimal_unit_action (\_. T) (store_multi_results buf ops off)
Proof
  BETA_TAC >> Induct
  >- simp[store_multi_results_def, comp_return_def] >>
  gen_tac >> gen_tac >> simp_tac bool_ss [EVERY_DEF] >> strip_tac >>
  decimal_body_tac [store_multi_results_def] [] >>
  decimal_actions_tac [] >> first_assum irule >> simp[]
QED

Theorem decimal_stage_intcall_args[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  !es flags tys. ^(inst [alpha |-> ``:operand list``] decimal_action)
    (EVERY ^decimal_operand) (compile_stage_intcall_args cfn ce es flags tys)
Proof
  let
    val finish =
      decimal_body_tac [compile_stage_intcall_args_def] [] >>
      decimal_actions_with_tac
        [FIRST_ASSUM MATCH_ACCEPT_TAC, decimal_bind_post_tac ``EVERY ^decimal_operand``]
        [decimal_unwrap_value, decimal_bytestring_copy, decimal_store_memory] >>
      rpt conj_tac >> FIRST_ASSUM (FIRST o map MATCH_ACCEPT_TAC o CONJUNCTS)
  in
    BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> Induct
    >- simp[compile_stage_intcall_args_def, comp_return_def] >>
    ntac 3 gen_tac >>
    rename1 `compile_stage_intcall_args cfn ce (e::es) flags tys` >>
    `^decimal_value_action ^decimal_value (cfn ce (expr_type e) e)` by
      (BETA_TAC >> decimal_callback_at `ce` `expr_type e` `e`) >>
    pop_assum (assume_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
    qpat_x_assum `!_ _ _. _ ==> !_. _` kall_tac >>
    Cases_on `flags` >> Cases_on `tys`
    >~ [`compile_stage_intcall_args _ _ (_::_) (_::_) (_::_)`]
    >- (rename1 `compile_stage_intcall_args _ _ (_::_) (flag::_) (_::_)` >>
        Cases_on `flag` >> finish) >>
    finish
  end
QED

Theorem decimal_ext_call_arg_value[local]:
  ^decimal_value vv ==> ^decimal_value (ext_call_arg_value ty vv)
Proof
  Cases_on `vv` >> simp[ext_call_arg_value_def]
QED

Theorem decimal_stage_arg_cons[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn /\
  ^decimal_values_action (^decimal_values_of_length n) rest ==>
  ^decimal_values_action (^decimal_values_of_length (SUC n))
    (comp_bind (cfn ce (expr_type e) e) (\vv.
      comp_bind (compile_snapshot_vv ce copy (ext_call_arg_value ty vv)) (\saved.
        comp_bind rest (\vs. comp_return (saved::vs)))))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  decimal_bind_post_tac decimal_value >- decimal_callback_at `ce` `expr_type e` `e` >>
  decimal_bind_post_tac decimal_value
  >- (decimal_step decimal_snapshot_vv >> conj_tac
      >- first_assum ACCEPT_TAC >> decimal_step decimal_ext_call_arg_value >>
      first_assum ACCEPT_TAC) >>
  decimal_bind_post_tac ``^decimal_values_of_length n``
  >- FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  first_x_assum (CONJUNCTS_THEN ASSUME_TAC) >>
  simp[comp_return_def]
QED

Theorem decimal_ext_call_args[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  !es tys. ^decimal_values_action
    (^decimal_values_of_length (MIN (LENGTH tys) (LENGTH es)))
    (compile_ext_call_args cfn ce kw_es tys es)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> Induct
  >- (gen_tac >> Cases_on `tys` >> simp[compile_ext_call_args_def, comp_return_def]) >>
  gen_tac >> Cases_on `tys`
  >- simp[compile_ext_call_args_def, comp_return_def] >>
  decimal_body_tac [compile_ext_call_args_def] [] >>
  PURE_REWRITE_TAC [LENGTH, arithmeticTheory.MIN_SUC] >>
  decimal_step decimal_stage_arg_cons >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  FIRST_ASSUM (MATCH_ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))
QED

Theorem decimal_create_ctor_args[local]:
  ^decimal_create_ctor_args_contract
Proof
  BETA_TAC >> ntac 2 gen_tac >> Induct
  >- simp[compile_create_ctor_args_def, comp_return_def] >>
  gen_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_create_ctor_args_def] [] >>
  PURE_REWRITE_TAC [LENGTH] >>
  decimal_step decimal_stage_arg_cons >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  FIRST_ASSUM (match_mp_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  conj_tac >> FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))
QED

val decimal_typed_operand = ``\(ot : operand # type). ^decimal_operand (FST ot)``;
val decimal_keyword_operands = ``\(r : operand option # operand option # (operand # type) option).
  ^decimal_optional_operand (FST r) /\ ^decimal_optional_operand (FST (SND r)) /\
  (!ot. SND (SND r) = SOME ot ==> ^decimal_typed_operand ot)``;

Theorem decimal_ext_call_kwarg[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^(inst [alpha |-> ``:operand # type``] decimal_action) ^decimal_typed_operand
    (compile_ext_call_kwarg cfn ce return_type k e)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_ext_call_kwarg_def] [] >> IF_CASES_TAC
  >- (decimal_bind_tac >- decimal_callback_at `ce` `expr_type e` `e` >>
      decimal_bind_tac
      >- (decimal_step decimal_materialize_vv >> conj_tac >> first_assum ACCEPT_TAC) >>
      simp[comp_return_def]) >>
  decimal_bind_tac
  >- (decimal_step decimal_lower_value_callback >> conj_tac >>
      FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))) >>
  simp[comp_return_def]
QED

Theorem decimal_ext_call_kwargs[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  !ks es. ^(inst [alpha |-> ``:operand option # operand option # (operand # type) option``]
    decimal_action) ^decimal_keyword_operands (compile_ext_call_kwargs cfn ce return_type ks es)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> Induct
  >- (gen_tac >> Cases_on `es` >> simp[compile_ext_call_kwargs_def, comp_return_def]) >>
  gen_tac >> Cases_on `es`
  >- simp[compile_ext_call_kwargs_def, comp_return_def] >>
  decimal_body_tac [compile_ext_call_kwargs_def] [pairTheory.ELIM_UNCURRY] >>
  decimal_bind_post_tac decimal_typed_operand
  >- (decimal_step decimal_ext_call_kwarg >> conj_tac >>
      FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))) >>
  decimal_bind_post_tac decimal_keyword_operands
  >- FIRST_ASSUM (MATCH_ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  simp[comp_return_def] >> rpt IF_CASES_TAC >> fs[]
QED

(* The target-pointer projection does not need to recheck the saved bounds. *)
Theorem decimal_get_target_ptr_from_ref[local]:
  ^decimal_target_ref_action ^decimal_target_ref (compile_target_reference cfn ce bt) ==>
  ^(inst [alpha |-> ``:operand # data_location option # place_ty option``] decimal_action)
    (\r. ^decimal_operand (FST r)) (compile_get_target_ptr cfn ce bt)
Proof
  decimal_normalize_tac >> disch_tac >>
  PURE_REWRITE_TAC [compile_get_target_ptr_def] >>
  decimal_bind_post_tac decimal_target_ref >- first_assum ACCEPT_TAC >>
  simp[comp_return_def]
QED

Theorem decimal_multi_exprs[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^(inst [alpha |-> ``:operand list``] decimal_action)
    (EVERY ^decimal_operand) (compile_multi_exprs cfn ce es)
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  qid_spec_tac `es` >> Induct
  >- simp[compile_multi_exprs_def, comp_return_def] >>
  gen_tac >> decimal_body_tac [compile_multi_exprs_def] [] >>
  decimal_bind_post_tac decimal_operand
  >- (decimal_step decimal_lower_value_callback >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
  decimal_bind_post_tac ``EVERY ^decimal_operand`` >- first_assum ACCEPT_TAC >>
  simp[comp_return_def]
QED

(* Both aggregate builders evaluate one child, materialize the destination,
   unwrap the child and store it before recursing. *)
val decimal_aggregate_element_tac =
  decimal_bind_tac
  >- (qpat_assum `!ce (ty:type) (e:expr). _` match_mp_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
  decimal_bind_tac >- (decimal_step decimal_unwrap_value >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_store_memory >>
      conj_tac >> first_assum ACCEPT_TAC);

Theorem decimal_make_array_elems[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn /\ ^decimal_operand buf ==>
  ^decimal_operand_action ^decimal_operand
    (compile_make_array_elems cfn ce es elem_ty elem_bytes has_len buf idx)
Proof
  decimal_normalize_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  qid_spec_tac `idx` >> qid_spec_tac `es` >> Induct
  >- simp[compile_make_array_elems_def, comp_return_def] >>
  ntac 2 gen_tac >> decimal_body_tac [compile_make_array_elems_def] [] >>
  decimal_aggregate_element_tac >> first_assum MATCH_ACCEPT_TAC
QED

Theorem decimal_make_aggregate[local]:
  (^decimal_env ce /\ ^decimal_expr_callback cfn /\ ^decimal_operand buf ==>
   ^decimal_operand_action ^decimal_operand
     (compile_make_tuple cfn ce es tys buf off)) /\
  (^decimal_env ce /\ ^decimal_expr_callback cfn /\ ^decimal_operand buf ==>
   ^decimal_operand_action ^decimal_operand
     (compile_make_array cfn ce es elem_ty elem_bytes has_len buf))
Proof
  decimal_normalize_tac >> conj_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC))
  >- (qid_spec_tac `off` >> qid_spec_tac `tys` >> qid_spec_tac `es` >> Induct
      >- simp[compile_make_tuple_def, comp_return_def] >>
      ntac 3 gen_tac >> Cases_on `tys`
      >- simp[compile_make_tuple_def, comp_return_def] >>
      decimal_body_tac [compile_make_tuple_def] [] >>
      decimal_aggregate_element_tac >> first_assum MATCH_ACCEPT_TAC) >>
  decimal_body_tac [compile_make_array_def] [] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_step decimal_make_array_elems >>
  REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])
QED

Theorem decimal_bool_chain_ops[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn /\ ^decimal_name result ==>
  ^decimal_unit_action (\_. T)
    (compile_bool_chain_ops cfn ce is_and result exit_lbl es)
Proof
  decimal_normalize_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  qid_spec_tac `es` >> Induct
  >- simp[compile_bool_chain_ops_def, comp_return_def] >>
  gen_tac >> rename1 `compile_bool_chain_ops cfn ce is_and result exit_lbl (e::es)` >>
  Cases_on `es` >> decimal_body_tac [compile_bool_chain_ops_def] [] >>
  (decimal_bind_tac
   >- (decimal_step decimal_lower_value_callback >>
       REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])))
  >- decimal_actions_tac [] >>
  decimal_bind_post_tac ``\(labels : string # string). T``
  >- decimal_actions_tac [] >>
  decimal_actions_tac [] >> first_assum MATCH_ACCEPT_TAC
QED

(* Shared action for branchless selection. *)
Theorem decimal_select[local]:
  ^decimal_operand cond /\ ^decimal_operand yes /\ ^decimal_operand no ==>
  ^decimal_operand_action ^decimal_operand (compile_select cond yes no)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  decimal_body_tac [builtinSimpleTheory.compile_select_def] [] >>
  decimal_actions_tac []
QED

(* Arithmetic actions for the binary, scalar and modular dispatchers. *)
Theorem decimal_mul_overflow_check[local]:
  ^decimal_operand x /\ ^decimal_operand y /\ ^decimal_operand res ==>
  ^decimal_unit_action (\_. T) (compile_mul_overflow_check x y res signed bits)
Proof
  BETA_TAC >> strip_tac >> decimal_body_tac [compile_mul_overflow_check_def] [] >>
  decimal_actions_tac []
QED

Theorem decimal_wrap_truncate[local]:
  ^decimal_operand v ==> ^decimal_operand_action ^decimal_operand (wrap_truncate v ty)
Proof
  BETA_TAC >> disch_tac >> decimal_body_tac [wrap_truncate_def] [] >>
  decimal_actions_tac []
QED

Theorem decimal_safe_arithmetic[local]:
  (!x y ty. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_safe_add x y ty)) /\
  (!x y ty. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_safe_sub x y ty)) /\
  (!x y ty. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_safe_mul x y ty)) /\
  (!x y ty. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_safe_div x y ty)) /\
  (!x y d ty. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_safe_decimal_div x y d ty)) /\
  (!x y ty. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_safe_mod x y ty))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  decimal_body_tac [compile_safe_add_def, compile_safe_sub_def, compile_safe_mul_def,
    compile_safe_div_def, compile_safe_decimal_div_def, compile_safe_mod_def] [] >>
  decimal_actions_tac [decimal_clamp_and_return, decimal_mul_overflow_check]
QED

Theorem decimal_safe_pow[local]:
  ^decimal_operand x /\ ^decimal_operand y ==>
  ^decimal_operand_action ^decimal_operand (compile_safe_pow x y ty bl el)
Proof
  BETA_TAC >> strip_tac >> Cases_on `bl` >> Cases_on `el` >>
  decimal_body_tac [compile_safe_pow_def] [optionTheory.option_case_def] >>
  decimal_actions_tac [decimal_clamp]
QED

Theorem decimal_compare[local]:
  ^decimal_operand x /\ ^decimal_operand y ==>
  ^decimal_operand_action ^decimal_operand (compile_compare cmp x y ty)
Proof
  BETA_TAC >> strip_tac >> Cases_on `cmp` >>
  decimal_body_tac [compile_compare_def] [vyperASTTheory.binop_case_def] >>
  decimal_actions_tac []
QED

Theorem decimal_binop[local]:
  ^decimal_operand x /\ ^decimal_operand y ==>
  ^decimal_operand_action ^decimal_operand (compile_binop bop x y ty bl el)
Proof
  BETA_TAC >> strip_tac >> Cases_on `bop` >>
  decimal_body_tac [compile_binop_def] [vyperASTTheory.binop_case_def] >>
  decimal_actions_tac (CONJUNCTS decimal_safe_arithmetic @
    [decimal_safe_pow, decimal_compare, decimal_select, decimal_wrap_truncate])
QED

Theorem decimal_scalar_emitters[local]:
  (!v ty ce. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_invert v ty ce)) /\
  (!v ty. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_neg v ty)) /\
  (!v. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_builtin_abs v)) /\
  (!v d. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_ceil v d)) /\
  (!v d. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_floor v d)) /\
  (!v amt signed signed_amt. ^decimal_operand v /\ ^decimal_operand amt ==>
    ^decimal_operand_action ^decimal_operand (compile_shift v amt signed signed_amt)) /\
  (!v scale signed. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_as_wei_value_int v scale signed)) /\
  (!v scale d. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_as_wei_value_decimal v scale d))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (Cases_on `ty` >> decimal_body_tac [compile_invert_def] [] >>
      decimal_actions_tac [])
  >- (Cases_on `type_bounds ty` >> decimal_body_tac [compile_neg_def] [] >>
      ASM_REWRITE_TAC [pairTheory.UNCURRY_DEF] >> decimal_normalize_tac >>
      decimal_actions_tac []) >>
  decimal_body_tac [builtinSimpleTheory.compile_builtin_abs_def,
    builtinMiscTheory.compile_ceil_def, builtinMiscTheory.compile_floor_def,
    builtinMathTheory.compile_shift_def, builtinMiscTheory.compile_as_wei_value_int_def,
    builtinMiscTheory.compile_as_wei_value_decimal_def] [] >>
  decimal_actions_tac [decimal_select]
QED

Theorem decimal_modular_emitters[local]:
  (!x y m. ^decimal_operand x /\ ^decimal_operand y /\ ^decimal_operand m ==>
    ^decimal_operand_action ^decimal_operand (compile_addmod x y m)) /\
  (!x y m. ^decimal_operand x /\ ^decimal_operand y /\ ^decimal_operand m ==>
    ^decimal_operand_action ^decimal_operand (compile_mulmod x y m)) /\
  (!x y. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_pow_mod256 x y))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  decimal_body_tac [builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def,
    builtinMathTheory.compile_pow_mod256_def] [] >>
  decimal_actions_tac []
QED

Theorem decimal_membership_eqs[local]:
  !es v. ^decimal_operand v /\ EVERY ^decimal_operand es ==>
    ^(inst [alpha |-> ``:operand list``] decimal_action)
      (EVERY ^decimal_operand) (emit_membership_eqs v es)
Proof
  BETA_TAC >> Induct
  >- simp[emit_membership_eqs_def, comp_return_def] >>
  rpt gen_tac >> simp_tac bool_ss [EVERY_DEF] >> strip_tac >>
  decimal_body_tac [emit_membership_eqs_def] [] >>
  decimal_bind_post_tac decimal_operand >- (decimal_step decimal_emit_op >> simp[]) >>
  decimal_bind_post_tac ``EVERY ^decimal_operand``
  >- (first_x_assum match_mp_tac >> simp[]) >>
  simp[comp_return_def]
QED

Theorem decimal_membership_folds[local]:
  (!es v. ^decimal_operand v /\ EVERY ^decimal_operand es ==>
    ^decimal_operand_action ^decimal_operand (fold_membership_or v es)) /\
  (!es v. ^decimal_operand v /\ EVERY ^decimal_operand es ==>
    ^decimal_operand_action ^decimal_operand (fold_membership_and v es))
Proof
  BETA_TAC >> conj_tac >> Induct >> rpt gen_tac >>
  simp[fold_membership_or_def, fold_membership_and_def, comp_return_def] >> strip_tac >>
  W (fn (asms, _) => decimal_actions_tac (map ASSUME asms))
QED

Theorem decimal_array_membership_loop[local]:
  ^decimal_operand needle /\ ^decimal_operand arr /\ ^decimal_operand len /\
  (!p. ^decimal_operand p ==> ^decimal_operand_action ^decimal_operand (loader p)) ==>
  ^decimal_operand_action ^decimal_operand
    (compile_array_membership_loop needle arr len sz off loader bound is_in)
Proof
  BETA_TAC >> strip_tac >> Cases_on `bound` >>
  decimal_body_tac [compile_array_membership_loop_def] [optionTheory.option_case_def] >>
  decimal_actions_with_tac [qpat_assum `!p. _ ==> !st. _` decimal_step] []
QED

Theorem decimal_membership[local]:
  (!v es. ^decimal_operand v /\ EVERY ^decimal_operand es ==>
    ^decimal_operand_action ^decimal_operand (compile_list_membership_in v es)) /\
  (!v es. ^decimal_operand v /\ EVERY ^decimal_operand es ==>
    ^decimal_operand_action ^decimal_operand (compile_list_membership_notin v es)) /\
  (!ce v arr ty is_in. ^decimal_env ce /\ ^decimal_operand v /\ ^decimal_value arr ==>
    ^decimal_operand_action ^decimal_operand (compile_var_array_membership ce v arr ty is_in))
Proof
  let
    val list_membership_tac =
      decimal_body_tac [compile_list_membership_in_def, compile_list_membership_notin_def] [] >>
      decimal_bind_post_tac ``EVERY ^decimal_operand``
      >- (decimal_step decimal_membership_eqs >> simp[]) >>
      decimal_case_tac >> fs[] >> decimal_actions_tac (CONJUNCTS decimal_membership_folds)
  in
    BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac
    >- list_membership_tac
    >- list_membership_tac
  end >>
  drule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_value_projections) >> strip_tac >>
  decimal_body_tac [compile_var_array_membership_def] [] >>
  decimal_bind_tac
  >- (Cases_on `ty` >> simp[vyperASTTheory.type_case_def, comp_return_def] >>
      qmatch_goalsub_rename_tac `bound_CASE bd _ _` >> Cases_on `bd` >>
      simp[vyperASTTheory.bound_case_def, comp_return_def] >>
      decimal_actions_tac []) >>
  decimal_step decimal_array_membership_loop >>
  simp[] >> rpt gen_tac >> disch_tac >> decimal_step decimal_ptr_load >> simp[]
QED

(* Environment and precompile operand boundaries. *)
Theorem decimal_address_accessor[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_operand_action ^decimal_operand (compile_acc cfn ce addr accessor)
Proof
  BETA_TAC >> disch_tac >>
  `^decimal_operand_action ^decimal_operand (lower_value cfn ce (BaseT AddressT) addr)` by
    (BETA_TAC >> ho_match_mp_tac (BETA_RULE decimal_lower_value_callback) >>
     first_assum ACCEPT_TAC) >>
  pop_assum (assume_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  pop_last_assum kall_tac >>
  Cases_on `accessor` >> decimal_body_tac [compile_acc_def] [] >>
  PURE_REWRITE_TAC [ETA_THM]
  >~ [`is_self_addr addr`]
  >- (Cases_on `is_self_addr addr` >> ASM_REWRITE_TAC [] >>
      decimal_actions_with_tac [FIRST_ASSUM ACCEPT_TAC] []) >>
  decimal_actions_with_tac [FIRST_ASSUM ACCEPT_TAC] []
QED

Theorem decimal_environment_emitters[local]:
  (!n. ^decimal_operand n ==>
       ^decimal_operand_action ^decimal_operand (compile_blockhash n)) /\
  (!n. ^decimal_operand n ==>
       ^decimal_operand_action ^decimal_operand (compile_blobhash n)) /\
  ^decimal_operand_action ^decimal_operand compile_builtin_calldatasize
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (gen_tac >> disch_tac >> PURE_REWRITE_TAC [builtinMiscTheory.compile_blockhash_def] >>
      decimal_actions_tac []) >>
  conj_tac
  >- (gen_tac >> disch_tac >> PURE_REWRITE_TAC [builtinMiscTheory.compile_blobhash_def] >>
      decimal_actions_tac []) >>
  PURE_REWRITE_TAC [builtinSimpleTheory.compile_builtin_calldatasize_def] >>
  decimal_actions_tac []
QED

Theorem decimal_hash_emitters[local]:
  (!v. ^decimal_operand v ==>
       ^decimal_operand_action ^decimal_operand (compile_keccak256_word v)) /\
  (!p. ^decimal_operand p ==>
       ^decimal_operand_action ^decimal_operand (compile_keccak256_bytes p)) /\
  (!v m. ^decimal_operand v ==>
         ^decimal_operand_action ^decimal_operand (compile_keccak256_bytesm v m)) /\
  (!v. ^decimal_operand v ==>
       ^decimal_operand_action ^decimal_operand (compile_sha256_word v)) /\
  (!p. ^decimal_operand p ==>
       ^decimal_operand_action ^decimal_operand (compile_sha256_bytes p)) /\
  (!v m. ^decimal_operand v ==>
         ^decimal_operand_action ^decimal_operand (compile_sha256_bytesm v m))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_keccak256_word_def,
    builtinHashingTheory.compile_keccak256_bytes_def,
    builtinHashingTheory.compile_keccak256_bytesm_def,
    builtinHashingTheory.compile_sha256_word_def,
    builtinHashingTheory.compile_sha256_bytes_def,
    builtinHashingTheory.compile_sha256_bytesm_def] >>
  decimal_actions_tac []
QED

Theorem decimal_precompile_emitters[local]:
  (!h v r s. ^decimal_operand h /\ ^decimal_operand v /\ ^decimal_operand r /\
             ^decimal_operand s ==>
             ^decimal_operand_action ^decimal_operand (compile_ecrecover h v r s)) /\
  (!p q. ^decimal_operand p /\ ^decimal_operand q ==>
         ^decimal_operand_action ^decimal_operand (compile_ecadd_points p q)) /\
  (!p s. ^decimal_operand p /\ ^decimal_operand s ==>
         ^decimal_operand_action ^decimal_operand (compile_ecmul_point p s))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [builtinMiscTheory.compile_ecrecover_def,
    builtinMiscTheory.compile_ecadd_points_def, builtinMiscTheory.compile_ecmul_point_def] >>
  decimal_actions_tac []
QED

Theorem decimal_method_id_hash[local]:
  !ty v. ^decimal_operand v ==>
    ^decimal_operand_action ^decimal_operand (compile_method_id_hash ty v)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> recInduct builtinHashingTheory.compile_method_id_hash_ind >>
  rpt conj_tac >> rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_method_id_hash_def] >>
  FIRST [decimal_step (cj 3 decimal_hash_emitters),
         decimal_step (cj 2 decimal_hash_emitters)] >> first_assum ACCEPT_TAC
QED

Theorem decimal_method_id_runtime[local]:
  ^decimal_operand v ==>
  ^decimal_operand_action ^decimal_operand (compile_method_id_runtime ty v fixed)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  Cases_on `fixed` >>
  PURE_REWRITE_TAC [builtinHashingTheory.compile_method_id_runtime_def, COND_CLAUSES] >>
  (decimal_bind_tac >- (decimal_step decimal_method_id_hash >> first_assum ACCEPT_TAC)) >>
  decimal_actions_tac []
QED

(* Raw-call and system emitter boundaries. *)
Theorem decimal_raw_call_emitters[local]:
  (!n. ^(inst [alpha |-> ``:operand # operand``] decimal_action)
      ^decimal_operand_pair (compile_raw_call_outbuf n)) /\
  (!addr data len gas value ct n rof out ptr.
    ^decimal_operand addr /\ ^decimal_operand data /\ ^decimal_operand len /\
    ^decimal_operand gas /\ ^decimal_operand value /\
    ^decimal_operand out /\ ^decimal_operand ptr ==>
    ^decimal_operand_action ^decimal_operand
      (compile_raw_call_finish addr data len gas value ct n rof out ptr))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (gen_tac >> decimal_body_tac [builtinSystemTheory.compile_raw_call_outbuf_def] [] >>
      decimal_actions_tac []) >>
  rpt gen_tac >> strip_tac >>
  decimal_body_tac [builtinSystemTheory.compile_raw_call_finish_def] [] >>
  decimal_bind_tac
  >- (decimal_case_tac >> decimal_actions_tac []) >>
  decimal_actions_tac [decimal_select]
QED

Theorem decimal_system_emitters[local]:
  ^(inst [alpha |-> ``:operand # operand``] decimal_action)
    ^decimal_operand_pair compile_msg_data_to_memory /\
  (!dst value gas. ^decimal_operand dst /\ ^decimal_operand value /\ ^decimal_operand gas ==>
    ^decimal_unit_action (\_. T) (compile_send dst value gas)) /\
  (!p. ^decimal_operand p ==>
    ^decimal_unit_action (\_. T) (compile_raw_revert p)) /\
  (!dst. ^decimal_operand dst ==>
    ^decimal_unit_action (\_. T) (compile_selfdestruct dst))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (decimal_body_tac [builtinSystemTheory.compile_msg_data_to_memory_def] [] >>
      PURE_REWRITE_TAC [compile_alloc_dynamic_def] >> decimal_actions_tac []) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >>
  decimal_body_tac [builtinSystemTheory.compile_send_def,
    builtinSystemTheory.compile_raw_revert_def, builtinSystemTheory.compile_selfdestruct_def] [] >>
  decimal_actions_tac []
QED

(* Contract-creation boundaries. *)
fun decimal_create_step_tac rule =
  decimal_step rule >> REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac]);

Theorem decimal_check_create_result[local]:
  ^decimal_operand result ==>
  ^decimal_operand_action ^decimal_operand (compile_check_create_result result rof)
Proof
  BETA_TAC >> disch_tac >>
  decimal_body_tac [builtinCreateTheory.compile_check_create_result_def] [] >>
  decimal_actions_tac []
QED

Theorem decimal_create_emitters[local]:
  (!ptr len value salt rof.
    ^decimal_operand ptr /\ ^decimal_operand len /\ ^decimal_operand value /\
    ^decimal_optional_operand salt ==>
    ^decimal_operand_action ^decimal_operand (compile_create_dispatch ptr len value salt rof)) /\
  (!target. ^decimal_operand target ==>
    ^decimal_operand_action ^decimal_operand (compile_create_proxy_buf target)) /\
  (!target value salt rof.
    ^decimal_operand target /\ ^decimal_operand value /\ ^decimal_optional_operand salt ==>
    ^decimal_operand_action ^decimal_operand (compile_create_copy target value salt rof)) /\
  (!lit target off. ^decimal_operand target /\ ^decimal_operand off ==>
    ^decimal_operand_action ^decimal_operand (compile_create_blueprint_check lit target off)) /\
  (!target value salt off size ptr len rof.
    ^decimal_operand target /\ ^decimal_operand value /\ ^decimal_optional_operand salt /\
    ^decimal_operand off /\ ^decimal_operand size /\ ^decimal_operand ptr /\ ^decimal_operand len ==>
    ^decimal_operand_action ^decimal_operand
      (compile_create_blueprint_append target value salt off size ptr len rof))
Proof
  BETA_TAC >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (decimal_body_tac [builtinCreateTheory.compile_create_dispatch_def] [] >>
      decimal_actions_with_tac [decimal_case_tac] [decimal_check_create_result])
  >- (decimal_body_tac [builtinCreateTheory.compile_create_proxy_buf_def]
        [fragFuelTheory.comp_bind_return] >> decimal_actions_tac [])
  >- (decimal_body_tac [builtinCreateTheory.compile_create_copy_def] [compile_alloc_dynamic_def] >>
      decimal_actions_with_tac [decimal_case_tac] [decimal_check_create_result])
  >- (decimal_body_tac [builtinCreateTheory.compile_create_blueprint_check_def] [] >>
      decimal_actions_tac []) >>
  decimal_body_tac [builtinCreateTheory.compile_create_blueprint_append_def]
    [compile_alloc_dynamic_def] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_actions_tac [decimal_copy_memory_dynamic] >>
  decimal_actions_with_tac [decimal_case_tac] [decimal_check_create_result]
QED

Theorem decimal_create_snapshot[local]:
  ^decimal_env ce /\ ^decimal_value vv ==>
  ^decimal_operand_action ^decimal_operand (compile_create_snapshot ce vv bytecode_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  drule (BETA_RULE decimal_value_projections) >> strip_tac >>
  decimal_body_tac [compile_create_snapshot_def]
    [compile_slot_to_memory_def, compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  decimal_actions_with_tac [decimal_case_tac]
    [decimal_word_copy_loop, decimal_imm_copy_to_memory, decimal_copy_memory_dynamic]
QED

Theorem decimal_create_salt[local]:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^(inst [alpha |-> ``:operand option``] decimal_action) ^decimal_optional_operand
    (compile_create_salt cfn ce salt)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `salt` >>
  decimal_body_tac [compile_create_salt_def] []
  >- simp[comp_return_def] >>
  decimal_bind_tac
  >- (decimal_create_step_tac decimal_lower_value_callback) >>
  simp[comp_return_def]
QED

val decimal_create_encode_tac =
  first_assum match_mp_tac >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, decimal_zip_rows_tac];

Theorem decimal_create_blueprint_args[local]:
  ^decimal_encode_rows_contract /\ ^decimal_create_ctor_args_contract /\
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^(inst [alpha |-> ``:operand # operand``] decimal_action) ^decimal_operand_pair
    (compile_create_blueprint_args cfn ce raw later_es args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  decimal_body_tac [compile_create_blueprint_args_def] [] >>
  IF_CASES_TAC
  >- (decimal_case_tac >- decimal_actions_tac [] >>
      decimal_case_tac
      >- (decimal_bind_tac
          >- (first_assum match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
          decimal_bind_tac
          >- (decimal_step decimal_snapshot_vv >>
              REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
          decimal_bind_tac
          >- (decimal_step decimal_unwrap_value >>
              REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
          decimal_actions_tac []) >>
      decimal_actions_tac []) >>
  IF_CASES_TAC >- simp[comp_return_def] >>
  decimal_bind_post_tac ``^decimal_values_of_length (LENGTH (args : expr list))``
  >- (first_assum match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `EVERY _ _ /\ LENGTH _ = _` strip_assume_tac >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_create_encode_tac >>
  simp[comp_return_def]
QED

Theorem decimal_raw_create[local]:
  ^decimal_encode_rows_contract /\ ^decimal_create_ctor_args_contract /\
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_operand_action ^decimal_operand
    (compile_raw_create cfn ce bytecode value args salt rof)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  decimal_body_tac [compile_raw_create_def] [] >>
  decimal_bind_tac
  >- (first_assum match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- (decimal_step decimal_create_snapshot >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_post_tac decimal_operand_pair
  >- (IF_CASES_TAC >- simp[comp_return_def] >>
      decimal_bind_post_tac ``^decimal_values_of_length (LENGTH (args : expr list))``
      >- (first_assum match_mp_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `EVERY _ _ /\ LENGTH _ = _` strip_assume_tac >>
      decimal_bind_tac >- decimal_actions_tac [] >>
      decimal_bind_tac >- decimal_actions_tac [decimal_copy_memory_dynamic] >>
      decimal_bind_tac >- decimal_actions_tac [] >>
      decimal_bind_tac >- decimal_create_encode_tac >>
      decimal_actions_tac []) >>
  PURE_REWRITE_TAC [pairTheory.ELIM_UNCURRY] >> BETA_TAC >>
  qpat_x_assum `(!v. FST _ = Var v ==> _) /\ _` strip_assume_tac >>
  decimal_bind_tac
  >- (decimal_create_step_tac decimal_lower_value_callback) >>
  decimal_bind_post_tac decimal_optional_operand
  >- (decimal_create_step_tac decimal_create_salt) >>
  decimal_rule_tac (CONJUNCTS decimal_create_emitters) >>
  REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])
QED

Theorem decimal_create_call_body[local]:
  ^decimal_encode_rows_contract /\ ^decimal_create_ctor_args_contract /\
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_operand_action ^decimal_operand
    (compile_create_call cfn ce kind has_salt revert_on_failure args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  decimal_body_tac [compile_create_call_def] [] >>
  decimal_case_tac >- decimal_actions_tac [] >>
  decimal_case_tac >- decimal_actions_tac [] >>
  IF_CASES_TAC >- decimal_actions_tac [] >>
  Cases_on `kind` >> PURE_REWRITE_TAC [create_kind_case_def] >> decimal_normalize_tac
  >- (decimal_bind_tac
      >- (decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_bind_tac
      >- (decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_bind_tac
      >- decimal_actions_tac (CONJUNCTS decimal_create_emitters) >>
      decimal_bind_post_tac decimal_optional_operand
      >- (decimal_create_step_tac decimal_create_salt) >>
      decimal_actions_tac (CONJUNCTS decimal_create_emitters))
  >- (decimal_bind_tac
      >- (decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_bind_tac
      >- (decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_bind_post_tac decimal_optional_operand
      >- (decimal_create_step_tac decimal_create_salt) >>
      decimal_actions_tac (CONJUNCTS decimal_create_emitters))
  >- (decimal_bind_tac
      >- (decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_bind_post_tac decimal_operand_pair
      >- (decimal_step decimal_create_blueprint_args >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      PURE_REWRITE_TAC [pairTheory.ELIM_UNCURRY] >> BETA_TAC >>
      qpat_x_assum `(!v. FST _ = Var v ==> _) /\ _` strip_assume_tac >>
      decimal_bind_tac
      >- (decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_bind_post_tac decimal_optional_operand
      >- (decimal_create_step_tac decimal_create_salt) >>
      decimal_bind_tac
      >- (decimal_case_tac >~ [`literal_CASE _ _ _ _ _ _ _`] >-
          (decimal_case_tac >~ [`comp_return (Lit _)`] >- simp[comp_return_def] >>
           decimal_create_step_tac decimal_lower_value_callback) >>
          decimal_create_step_tac decimal_lower_value_callback) >>
      decimal_actions_tac (CONJUNCTS decimal_create_emitters)) >>
  decimal_step decimal_raw_create >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Decimal-name preservation in external-call continuations. *)
Theorem decimal_extcodesize_check[local]:
  ^decimal_operand addr ==>
  ^decimal_unit_action (\_. T) (compile_extcodesize_check addr)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_extcodesize_check_def] >>
  decimal_actions_tac []
QED

Theorem decimal_return_value_decode[local]:
  ^decimal_operand_action ^decimal_operand (compile_return_value_decode minsz maxsz)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  PURE_REWRITE_TAC [compile_return_value_decode_def] >>
  decimal_actions_tac [decimal_select]
QED

Theorem decimal_default_return_path[local]:
  ^decimal_decode_to_buf_contract /\ ^decimal_operand buf /\ ^decimal_operand dst /\
  ^decimal_operand default_v /\ ^decimal_operand addr ==>
  ^decimal_operand_action ^decimal_operand
    (compile_default_return_path ce retty default_ty buf dst default_v addr skip minsz maxsz info)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_default_return_path_def] >>
  qpat_assum `!dst src opc base hi info. _` (fn decode =>
    decimal_actions_with_tac
      [MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_return_value_decode)]
      [decimal_extcodesize_check, decimal_store_memory, decode])
QED

Theorem decimal_external_call_finish[local]:
  ^decimal_encode_rows_contract /\ ^decimal_decode_to_buf_contract /\
  ^decimal_env ce /\ EVERY ^decimal_value vals /\ LENGTH vals = LENGTH tys /\
  ^decimal_operand addr /\ ^decimal_operand value /\ ^decimal_operand gas /\
  ^decimal_operand default_v ==>
  ^decimal_operand_action ^decimal_operand
    (compile_external_call_kwargs ce addr vals tys asz mid rsz minsz msz static
      value gas skip dflt default_v retty default_ty info)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))) >>
  `^decimal_value_rows (ZIP (vals,tys))` by
    (REPEAT (CHANGED_TAC BETA_TAC) >> decimal_zip_rows_tac) >>
  pop_assum (assume_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  decimal_body_tac [compile_external_call_kwargs_def] [] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
  decimal_bind_tac
  >- (decimal_rule_tac [decimal_emit_void] >> simp[]) >>
  (* Empty arguments bypass the row encoder. *)
  decimal_bind_tac
  >- (IF_CASES_TAC
      >- simp[comp_return_def] >>
      decimal_bind_tac
      >- (decimal_rule_tac [decimal_emit_op] >> simp[]) >>
      decimal_bind_tac
      >- (qpat_assum `!ce dst rows. _ ==> !st. _ ==> _` (fn encode =>
            decimal_rule_tac [encode]) >>
          rpt conj_tac >> first_assum (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS th)))) >>
      decimal_rule_tac [decimal_emit_op] >> simp[]) >>
  decimal_bind_tac
  >- decimal_actions_tac [] >>
  decimal_bind_tac
  >- decimal_actions_tac [decimal_extcodesize_check] >>
  decimal_bind_tac
  >- decimal_actions_tac [] >>
  (* Emit the failure block before selecting the return path. *)
  rpt (decimal_bind_tac >- decimal_actions_tac []) >>
  IF_CASES_TAC
  >- simp[comp_return_def] >>
  IF_CASES_TAC
  >- (decimal_bind_tac
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
      decimal_rule_tac [decimal_default_return_path] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!dst src opc base hi info. _` (fn decode =>
    decimal_actions_with_tac
      [MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_return_value_decode)]
      [decode])
QED

(* Reducing one list case exposes its tail case after beta reduction. *)
fun decimal_call_body_tac rewrites =
  PURE_ONCE_REWRITE_TAC [compile_call_def] >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC (list_case_def :: rewrites) >>
    decimal_normalize_tac));

fun decimal_call_steps_tac rules =
  decimal_actions_with_tac [decimal_create_step_tac decimal_lower_value_callback] rules;

(* Gas is the only keyword whose default emits an instruction. *)
fun decimal_raw_keywords_tac next =
  decimal_bind_post_tac decimal_keyword_operands
  >- decimal_create_step_tac (DISCH_ALL (SPECL [``ks : ext_call_opts``, ``es : expr list``]
        (UNDISCH decimal_ext_call_kwargs))) >>
  qmatch_asmsub_rename_tac `FST (SND kws) = SOME _` >> PairCases_on `kws` >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC [pairTheory.UNCURRY_DEF] >> BETA_TAC)) >>
  qmatch_goalsub_rename_tac `case gas_opt of NONE => emit_op GAS [] _ | SOME g => (g,_)` >>
  Cases_on `gas_opt` >>
  REPEAT (CHANGED_TAC (PURE_REWRITE_TAC
    [optionTheory.option_case_def, pairTheory.UNCURRY_DEF] >> BETA_TAC)) >>
  decimal_normalize_tac
  >- ((decimal_bind_tac >- decimal_actions_tac []) >> next) >>
  next;

fun decimal_raw_finish_tac input_tac =
  qmatch_goalsub_rename_tac `case value_opt of NONE => Lit 0w | SOME v => v` >>
  `^decimal_operand (case value_opt of NONE => Lit 0w | SOME v => v)` by
    (Cases_on `value_opt` >> fs[]) >>
  (decimal_byte_pair_bind_tac
   >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 1 decimal_raw_call_emitters))) >>
  input_tac >>
  (decimal_bind_tac >- (decimal_step (cj 2 decimal_raw_call_emitters) >> fs[])) >>
  qmatch_goalsub_rename_tac `flags.rcf_max_outsize = 0` >>
  Cases_on `flags.rcf_max_outsize = 0` >> simp[mk_ptr_def];

fun decimal_singleton_system_call_tac emitter =
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `args`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  rename1 `compile_call _ _ _ _ _ (_::rest) _` >> Cases_on `rest` >>
  decimal_call_body_tac [] >> decimal_call_steps_tac [emitter];

val decimal_lower_arg_tac = decimal_create_step_tac decimal_lower_value_callback;

(* Suspended induction arms for the prover run. *)
Theorem decimal_target_reference:
  !bt. ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
    ^decimal_target_ref_action ^decimal_target_ref (compile_target_reference cfn ce bt)
Proof
  gen_tac >> decimal_normalize_tac >> disch_then STRIP_ASSUME_TAC >>
  qid_spec_tac `bt` >> ho_match_mp_tac targetPlaceSimCasesBaseTheory.base_assignment_target_induct >>
  rpt conj_tac
  >- (gen_tac >> decimal_body_tac [compile_target_reference_def] [] >>
      REPEAT decimal_case_tac >> simp[comp_return_def] >> rpt strip_tac >> gvs[] >>
      qpat_assum `!key v bytes. FLOOKUP ce.ce_vars key = _ ==> _` drule >> simp[])
  >- (gen_tac >> decimal_body_tac [compile_target_reference_def] [] >>
      REPEAT decimal_case_tac >> simp[comp_return_def])
  >- (gen_tac >> qx_gen_tac `idx_e` >> disch_tac >>
      `^decimal_value_action ^decimal_value (cfn ce (expr_type idx_e) idx_e)` by
        (decimal_normalize_tac >>
         qpat_assum `!_ _ _. _ ==> !_. _` (qspecl_then [`ce`, `expr_type idx_e`, `idx_e`] mp_tac) >>
         (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
      pop_assum (assume_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
      decimal_body_tac [compile_target_reference_def] [] >>
      decimal_bind_post_tac decimal_target_ref >- first_assum ACCEPT_TAC >>
      pop_assum strip_assume_tac >> rename1 `EVERY _ (SND ref)` >>
      RULE_ASSUM_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) o
        PURE_REWRITE_RULE [pairTheory.ELIM_UNCURRY]) >>
      PURE_REWRITE_TAC [pairTheory.ELIM_UNCURRY] >>
      `!loc. ^decimal_operand_action ^decimal_operand
             (compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc (FST (FST ref)))` by
        (decimal_normalize_tac >> gen_tac >> decimal_step decimal_ptr_load >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      pop_assum (assume_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
      decimal_normalize_tac >> REPEAT decimal_case_tac >>
      decimal_actions_tac (decimal_mapping_key :: decimal_lower_value ::
        decimal_array_subscript :: CONJUNCTS decimal_place_operations) >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
      qx_gen_tac `st` >> disch_tac >>
      qpat_assum `!(loc:data_location) (st:compile_state). _ ==> _`
        (qspecl_then [`case FST (SND (FST ref)) of NONE => LocMemory | SOME l => l`,
                      `st`] mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> first_assum ACCEPT_TAC) >>
  ntac 2 gen_tac >> disch_tac >> decimal_body_tac [compile_target_reference_def] [] >>
  decimal_bind_post_tac decimal_target_ref >- first_assum ACCEPT_TAC >>
  pop_assum strip_assume_tac >> rename1 `EVERY _ (SND ref)` >> Cases_on `ref` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND, pairTheory.UNCURRY_DEF] >>
  decimal_normalize_tac >> decimal_actions_tac []
QED

Theorem decimal_pop_expr:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_expr_body cfn bfn tfn ce ty (Pop rt target))
Proof
  decimal_normalize_tac >> disch_then STRIP_ASSUME_TAC >>
  decimal_body_tac [compile_expr_body_def] [vyperASTTheory.expr_case_def] >>
  decimal_bind_post_tac ``\r : operand # data_location option # place_ty option.
    ^decimal_operand (FST r)``
  >- (decimal_step decimal_get_target_ptr_from_ref >>
      match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_target_reference) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [pairTheory.ELIM_UNCURRY] >> decimal_normalize_tac >>
  decimal_bind_tac
  >- (decimal_step (cj 4 decimal_place_operations) >> conj_tac >> first_assum ACCEPT_TAC) >>
  simp[mk_ptr_def]
QED

Theorem decimal_call_internal:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (IntCall abstract callee) args default_ret)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  `^decimal_env (cenv_without_defaults ce (nsid_to_string callee))` by
    (REPEAT (CHANGED_TAC BETA_TAC) >>
     decimal_step decimal_cenv_without_defaults >> first_assum ACCEPT_TAC) >>
  pop_assum (assume_tac o CONV_RULE (REDEPTH_CONV BETA_CONV)) >>
  decimal_body_tac [compile_call_def] [] >>
  namedCases_on `ce.ce_func_info (nsid_to_string callee)` ["n sz flags"] >>
  qpat_x_assum `ce.ce_func_info _ = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
  decimal_normalize_tac >>
  (* Lift the allocation choice to an action with a common buffer-option post. *)
  PURE_REWRITE_TAC [GSYM (Q.INST [`x` |-> `NONE : buffer option`]
    (INST_TYPE [alpha |-> ``:buffer option``] (SPEC_ALL comp_return_def))),
    GSYM COND_RATOR] >>
  decimal_normalize_tac >>
  decimal_bind_post_tac ``\opt:buffer option. !b. opt = SOME b ==> ^decimal_buffer b``
  >- decimal_actions_tac [] >>
  map_every (fn env => decimal_bind_post_tac ``EVERY ^decimal_operand``
    >- (mp_tac (Q.INST [`ce` |-> env, `cfn` |-> `cfn`]
          (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_stage_intcall_args)) >>
        (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
        disch_then MATCH_ACCEPT_TAC))
    [`ce`, `cenv_without_defaults ce (nsid_to_string callee)`] >>
  Cases_on `return_buf` >> Cases_on `n` >>
  simp_tac (srw_ss()) [arithmeticTheory.GREATER_DEF] >>
  decimal_actions_with_tac [decimal_bind_post_tac ``EVERY ^decimal_operand``]
    [decimal_emit_multi_op, decimal_store_multi_results] >>
  fs[base_ptr_def, EVERY_APPEND]
QED

Theorem decimal_call_external:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (ExtCall static_call skip_check sig_info opts) args default_ret)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  PairCases_on `sig_info` >> Cases_on `args` >>
  decimal_body_tac [compile_call_def] [listTheory.list_case_def]
  >- decimal_actions_tac [] >>
  decimal_bind_tac
  >- (decimal_step decimal_lower_value_callback >> conj_tac >> first_assum ACCEPT_TAC) >>
  rename1 `TAKE (LENGTH tys) es` >>
  decimal_bind_post_tac ``^decimal_values_of_length (LENGTH (TAKE (LENGTH (tys : type list)) (es : expr list)))``
  >- (mp_tac (Q.INST [`ce` |-> `ce`, `cfn` |-> `cfn`,
        `kw_es` |-> `DROP (LENGTH (tys : type list)) (es : expr list)`]
        (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_ext_call_args)) >>
      (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (qspecl_then [`TAKE (LENGTH tys) es`,
        `MAP (lowered_value_type ce) (TAKE (LENGTH tys) es)`] mp_tac) >>
      simp_tac bool_ss [LENGTH_MAP, arithmeticTheory.MIN_IDEM] >>
      disch_then MATCH_ACCEPT_TAC) >>
  decimal_bind_post_tac decimal_keyword_operands
  >- (rename1 `compile_ext_call_kwargs cfn ce return_type opts _` >>
      mp_tac (Q.INST [`ce` |-> `ce`, `cfn` |-> `cfn`, `return_type` |-> `return_type`]
        (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_ext_call_kwargs)) >>
      (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then MATCH_ACCEPT_TAC) >>
  rename1 `keywords : operand option # operand option # (operand # type) option` >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `EVERY _ arg_vals /\ LENGTH arg_vals = _` strip_assume_tac >>
  (* Project the keyword triple, then lift the optional GAS emission to a bind
     before eliminating the pure default-return tuple. *)
  ntac 2 (PURE_ONCE_REWRITE_TAC [pairTheory.ELIM_UNCURRY] >> BETA_TAC) >>
  PURE_REWRITE_TAC [optionTheory.option_case_compute,
    GSYM (INST_TYPE [alpha |-> ``:operand``] comp_return_def)] >>
  decimal_normalize_tac >>
  PURE_REWRITE_TAC [GSYM COND_RATOR] >> decimal_normalize_tac >>
  PURE_REWRITE_TAC [pairTheory.ELIM_UNCURRY] >> decimal_normalize_tac >>
  decimal_bind_tac
  >- (Cases_on `FST (SND keywords)` >> simp[] >> decimal_actions_tac [] >> fs[]) >>
  decimal_bind_tac
  >- (decimal_create_step_tac decimal_external_call_finish
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_abi_encode_values_to_buf)
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (CONJUNCT1 decimal_abi_decode_rec))
      >- simp[]
      >- (Cases_on `FST keywords` >> fs[]) >>
      Cases_on `SND (SND keywords)` >> fs[pairTheory.pair_CASE_def]) >>
  rename1 `return_type = NoneT` >> Cases_on `return_type = NoneT` >> simp[mk_ptr_def]
QED

Theorem decimal_call_send:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (Send has_gas) args default_ret)
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `args`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  rename1 `compile_call _ _ _ _ _ (_::rest) _` >> Cases_on `rest`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  rename1 `compile_call _ _ _ _ _ (_::_::gas_es) _` >>
  Cases_on `gas_es`
  >- (Cases_on `has_gas` >>
      decimal_call_body_tac [LENGTH, COND_CLAUSES] >> simp[] >>
      decimal_call_steps_tac [cj 2 decimal_system_emitters]) >>
  rename1 `compile_call _ _ _ _ _ (_::_::_::rest) _` >>
  Cases_on `rest` >> Cases_on `has_gas` >>
  decimal_call_body_tac [LENGTH, COND_CLAUSES] >> simp[] >>
  decimal_call_steps_tac [cj 2 decimal_system_emitters]
QED

Theorem decimal_call_raw:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (RawCallTarget flags) args default_ret)
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `args`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  rename1 `compile_call _ _ _ _ _ (_::rest) _` >> Cases_on `rest`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  decimal_call_body_tac [] >>
  ntac 2 (decimal_bind_tac >- decimal_create_step_tac decimal_lower_value_callback) >>
  ntac 2 (decimal_bind_tac >- decimal_actions_tac []) >>
  decimal_raw_keywords_tac (decimal_raw_finish_tac ALL_TAC)
QED

Theorem decimal_call_raw_calldata:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (RawCallCalldataTarget flags) args default_ret)
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `args`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  decimal_call_body_tac [] >>
  decimal_bind_tac >- decimal_create_step_tac decimal_lower_value_callback >>
  decimal_raw_keywords_tac (decimal_raw_finish_tac
    (decimal_byte_pair_bind_tac
     >- ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 1 decimal_system_emitters))))
QED

Theorem decimal_call_raw_log:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (RawLog) args default_ret)
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  Cases_on `args`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  rename1 `compile_call _ _ _ _ _ (_::rest) _` >> Cases_on `rest`
  >- (decimal_call_body_tac [] >> decimal_actions_tac []) >>
  rename1 `compile_call _ _ _ _ _ (_::_::rest) _` >> Cases_on `rest`
  >- (decimal_call_body_tac [] >>
      decimal_bind_post_tac ``EVERY ^decimal_operand``
      >- decimal_create_step_tac decimal_multi_exprs >>
      qmatch_goalsub_rename_tac `expr_type data = BaseT (BytesT (Fixed 32))` >>
      Cases_on `expr_type data = BaseT (BytesT (Fixed 32))` >>
      PURE_ASM_REWRITE_TAC [REFL_CLAUSE, COND_CLAUSES] >>
      decimal_call_steps_tac [] >> simp[rich_listTheory.EVERY_REVERSE]) >>
  decimal_call_body_tac [] >> decimal_actions_tac []
QED

Theorem decimal_call_raw_revert:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty RawRevert args default_ret)
Proof
  decimal_singleton_system_call_tac (cj 3 decimal_system_emitters)
QED

Theorem decimal_call_selfdestruct:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty SelfDestructTarget args default_ret)
Proof
  decimal_singleton_system_call_tac (cj 4 decimal_system_emitters)
QED

Theorem decimal_call_create:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_call cfn ce rt ty (CreateTarget kind has_salt revert_on_failure kw_indices) args default_ret)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  decimal_body_tac [compile_call_def] [] >>
  decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))) >>
  decimal_step decimal_create_call_body >> rpt conj_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_abi_encode_values_to_buf)
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_create_ctor_args) >>
  first_assum ACCEPT_TAC
QED

Theorem decimal_builtin_binary:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_builtin_dispatch_body cfn ce rt ty (Bop bop) args)
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
  Cases_on `(bop = In \/ bop = NotIn) /\ is_ArrayT (expr_type (HD (TL args)))` >>
  ASM_REWRITE_TAC []
  >- (decimal_bind_tac >- decimal_create_step_tac decimal_lower_value_callback >>
      let
        val membership = CONJUNCTS decimal_membership
        val wrap = decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers)))
        val variable_array =
          decimal_bind_tac
          >- qpat_assum `!_ _ _. _ ==> !_. _` decimal_create_step_tac >>
          wrap >> decimal_create_step_tac (List.last membership)
      in
        Cases_on `HD (TL args)` >> PURE_REWRITE_TAC [vyperASTTheory.expr_case_def] >>
        decimal_normalize_tac
        >~ [`vyperAST$builtin_CASE bi`]
        >- (rename1 `vyperAST$builtin_CASE bi` >>
            Cases_on `bi` >> PURE_REWRITE_TAC [vyperASTTheory.builtin_case_def] >>
            decimal_normalize_tac
            >~ [`compile_multi_exprs cfn ce elems`]
            >- (decimal_bind_post_tac ``EVERY ^decimal_operand``
                >- decimal_create_step_tac decimal_multi_exprs >>
                Cases_on `bop = In` >> ASM_REWRITE_TAC [] >>
                decimal_actions_with_tac [wrap] membership) >>
            variable_array) >>
        variable_array
      end) >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ (bop = Eq \/ bop = NotEq)` >>
  ASM_REWRITE_TAC []
  >- (Cases_on `bytestring_literal_hash (HD args)` >>
      Cases_on `bytestring_literal_hash (HD (TL args))` >>
      PURE_ASM_REWRITE_TAC [optionTheory.option_case_def] >>
      decimal_normalize_tac >>
      Cases_on `bop = Eq` >> ASM_REWRITE_TAC [] >>
      decimal_actions_with_tac
        [decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))),
         decimal_create_step_tac decimal_lower_value_callback]
        [CONJUNCT1 decimal_place_operations]) >>
  decimal_bind_tac >- decimal_create_step_tac decimal_lower_value_callback >>
  decimal_bind_tac >- decimal_create_step_tac decimal_lower_value_callback >>
  decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))) >>
  decimal_create_step_tac decimal_binop
QED

Theorem decimal_builtin_scalar:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Not) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Neg) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Abs) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Ceil) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Floor) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Shift) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (AsWeiValue denom) args))
Proof
  let
    val finish = decimal_actions_with_tac
      [decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))),
       decimal_create_step_tac decimal_lower_value_callback]
      (CONJUNCTS decimal_scalar_emitters)
  in
    decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
    rpt conj_tac >>
    decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def]
    >- (Cases_on `expr_type (HD args) = BaseT BoolT` >> ASM_REWRITE_TAC [] >> finish)
    >~ [`if is_decimal_type _ then _ else _`] >-
      (Cases_on `is_decimal_type (expr_type (HD args))` >> ASM_REWRITE_TAC [] >> finish) >>
    finish
  end
QED

Theorem decimal_builtin_environment:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Env item) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Acc account) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (BlockHash) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (BlobHash) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (CalldataLen) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (CalldataSlice slice_size) args))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> rpt conj_tac >>
  decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def]
  >- (decimal_step (cj 1 decimal_result_wrappers) >>
      MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_env_var))
  >- (decimal_step (cj 1 decimal_result_wrappers) >>
      decimal_step decimal_address_accessor >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (decimal_bind_tac >- decimal_lower_arg_tac >>
      decimal_step (cj 1 decimal_result_wrappers) >>
      decimal_step (cj 1 decimal_environment_emitters) >> first_assum ACCEPT_TAC)
  >- (decimal_bind_tac >- decimal_lower_arg_tac >>
      decimal_step (cj 1 decimal_result_wrappers) >>
      decimal_step (cj 2 decimal_environment_emitters) >> first_assum ACCEPT_TAC)
  >- (decimal_step (cj 1 decimal_result_wrappers) >>
      MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)
        (cj 3 decimal_environment_emitters))) >>
  decimal_bind_tac >- decimal_lower_arg_tac >>
  decimal_step (cj 2 decimal_result_wrappers) >>
  decimal_step (cj 2 decimal_slice_emitters) >> simp[]
QED

Theorem decimal_builtin_hash_and_precompiles:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Keccak256) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Sha256) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (ECRecover) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (ECAdd) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (ECMul) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (MethodId) args))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  (* Keep the two hash goals together for the common emitter selection. *)
  pure_once_rewrite_tac [CONJ_ASSOC] >> conj_tac >-
    let
      fun decimal_hash_cases_tac i =
        let
          fun hash_result j =
            decimal_bind_tac >- decimal_lower_arg_tac >>
            decimal_step (cj 1 decimal_result_wrappers) >>
            decimal_step (cj j decimal_hash_emitters) >> first_assum ACCEPT_TAC
        in
          Cases_on `is_bytestring_type (expr_type (HD args))` >>
          ASM_REWRITE_TAC [COND_CLAUSES]
          >- hash_result (i + 1) >>
          Cases_on `expr_type (HD args)` >>
          PURE_REWRITE_TAC [vyperASTTheory.type_case_def] >> decimal_normalize_tac
          >~ [`base_type_CASE _`] >-
            (qmatch_goalsub_rename_tac `base_type_CASE b` >>
             Cases_on `b` >> PURE_REWRITE_TAC [vyperASTTheory.base_type_case_def] >>
             decimal_normalize_tac
             >~ [`bound_CASE _`] >-
               (qmatch_goalsub_rename_tac `bound_CASE bd` >>
                Cases_on `bd` >> PURE_REWRITE_TAC [vyperASTTheory.bound_case_def] >>
                decimal_normalize_tac >- hash_result (i + 2) >> hash_result i) >>
             hash_result i) >> hash_result i
        end
    in
      conj_tac >>
      decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def]
      >- decimal_hash_cases_tac 1 >> decimal_hash_cases_tac 4
    end >>
  conj_tac >-
    (decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
     ntac 4 (decimal_bind_tac >- decimal_lower_arg_tac) >>
     decimal_step (cj 1 decimal_result_wrappers) >>
     decimal_step (cj 1 decimal_precompile_emitters) >> simp[]) >>
  pure_once_rewrite_tac [CONJ_ASSOC] >> conj_tac >-
    let
      (* Point arguments retain their value invariant until unwrapped. *)
      val decimal_precompile_point_tac =
        decimal_bind_tac
        >- (qpat_assum `!ce ty e. _` decimal_step >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
        decimal_bind_tac
        >- (decimal_step decimal_unwrap_value >> rpt conj_tac >> first_assum ACCEPT_TAC)
    in
      conj_tac >>
      decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def]
      >- (ntac 2 decimal_precompile_point_tac >>
          decimal_step (cj 1 decimal_result_wrappers) >>
          decimal_step (cj 2 decimal_precompile_emitters) >> simp[]) >>
      decimal_precompile_point_tac >>
      decimal_bind_tac >- decimal_lower_arg_tac >>
      decimal_step (cj 1 decimal_result_wrappers) >>
      decimal_step (cj 3 decimal_precompile_emitters) >> simp[]
    end >>
  decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
  Cases_on `method_id_literal (HD args)` >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >> decimal_normalize_tac
  >- (decimal_bind_tac >- decimal_lower_arg_tac >>
      Cases_on `rt = BaseT (BytesT (Fixed 4))` >> ASM_REWRITE_TAC [COND_CLAUSES]
      >- (decimal_step (cj 1 decimal_result_wrappers) >>
          decimal_step decimal_method_id_runtime >> first_assum ACCEPT_TAC) >>
      decimal_step (cj 2 decimal_result_wrappers) >>
      decimal_step decimal_method_id_runtime >> first_assum ACCEPT_TAC) >>
  MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_literal_value)
QED

Theorem decimal_builtin_modular:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (AddMod) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (MulMod) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (PowMod256) args))
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  rpt conj_tac >>
  decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
  decimal_actions_with_tac
    [decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))),
     decimal_create_step_tac decimal_lower_value_callback]
    (CONJUNCTS decimal_modular_emitters)
QED

Theorem decimal_builtin_aggregates:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Len) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (MakeArray elem_ty bound) args))
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> conj_tac
  >- (decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
      decimal_bind_tac
      >- decimal_callback_at `ce` `ty` `HD args` >>
      drule (BETA_RULE decimal_value_projections) >> strip_tac >>
      decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))) >>
      PURE_REWRITE_TAC [builtinSimpleTheory.compile_builtin_len_def] >>
      decimal_step decimal_ptr_load >>
      fs[]) >>
  Cases_on `elem_ty` >>
  decimal_body_tac [compile_builtin_dispatch_body_def]
    [vyperASTTheory.builtin_case_def] >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >> decimal_normalize_tac >>
  (decimal_bind_tac
   >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer)) >>
  decimal_step (DISCH_ALL (CONJUNCT2 (UNDISCH decimal_result_wrappers)))
  >- (decimal_step (CONJUNCT1 decimal_make_aggregate) >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])) >>
  decimal_step (CONJUNCT2 decimal_make_aggregate) >>
  REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac])
QED

Theorem decimal_builtin_bytes:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Concat max_len) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Slice max_len) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (Uint2Str max_len) args))
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> rpt conj_tac >>
  decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def]
  >- (decimal_actions_tac [decimal_concat] >> simp[base_ptr_def] >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> gvs[])
  >- (let
        val solve_slice = decimal_normalize_tac >>
          decimal_actions_with_tac
            [decimal_byte_pair_bind_tac,
             decimal_step (DISCH_ALL (CONJUNCT2 (UNDISCH decimal_result_wrappers)))]
            (decimal_bytestring_src :: decimal_lower_value_callback ::
             CONJUNCTS decimal_slice_emitters) >>
          REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> gvs[]
      in
        Cases_on `is_self_code (HD args)` >> ASM_REWRITE_TAC []
        >- solve_slice >>
        Cases_on `is_extcode (HD args)` >> ASM_REWRITE_TAC []
        >- solve_slice >>
        Cases_on `is_bytestring_type (expr_type (HD args))` >> ASM_REWRITE_TAC [] >>
        solve_slice
      end) >>
  decimal_bind_tac
  >- (decimal_step decimal_lower_value_callback >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_step (DISCH_ALL (CONJUNCT2 (UNDISCH decimal_result_wrappers))) >>
  decimal_step decimal_uint2str >> first_assum ACCEPT_TAC
QED

Theorem decimal_builtin_branching:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (BoolChain is_and n) args)) /\
  (^decimal_value_action ^decimal_value
     (compile_builtin_dispatch_body cfn ce rt ty (NamedConst) args))
Proof
  decimal_normalize_tac >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >> conj_tac
  >- (decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
      decimal_actions_tac [decimal_bool_chain_ops] >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac]) >> gvs[]) >>
  decimal_body_tac [compile_builtin_dispatch_body_def] [vyperASTTheory.builtin_case_def] >>
  decimal_bind_tac
  >- (decimal_step decimal_lower_value_callback >> conj_tac >> first_assum ACCEPT_TAC) >>
  rename1 `as_stack_val _ ((case src of Lit _ => _ | Var _ => _ | Label _ => _),_)` >>
  Cases_on `src` >>
  Cases_on `is_word_type rt` >> simp[as_stack_val_def, as_ptr_val_def, mk_ptr_def]
QED

Theorem decimal_type_builtin_convert:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_type_builtin_dispatch_body cfn ce rt ty (Convert) out args)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_type_builtin_dispatch_body_def] [type_builtin_case_def] >>
  decimal_bind_tac >- decimal_callback_at `ce` `expr_type (HD args)` `HD args` >>
  decimal_bind_tac >- (decimal_step decimal_unwrap_value >> conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ is_word_type out /\
    (lowered_value_type ce (HD args) = BaseT (BytesT (Dynamic 0)) \/
     lowered_value_type ce (HD args) = BaseT (StringT 0))` >>
  PURE_ASM_REWRITE_TAC [AND_CLAUSES, OR_CLAUSES, COND_CLAUSES]
  >- simp[] >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type out /\
    type_memory_bytes ce (lowered_value_type ce (HD args)) < type_memory_bytes ce out` >>
  PURE_ASM_REWRITE_TAC [AND_CLAUSES, COND_CLAUSES]
  >- (decimal_step (DISCH_ALL (CONJUNCT2 (UNDISCH decimal_result_wrappers))) >>
      decimal_step (cj 2 decimal_type_convert_emitters) >> first_assum ACCEPT_TAC) >>
  Cases_on `is_bytestring_type (expr_type (HD args)) /\ is_bytestring_type out` >>
  PURE_ASM_REWRITE_TAC [AND_CLAUSES, COND_CLAUSES]
  >- (decimal_bind_tac >-
        (decimal_step (cj 1 decimal_type_convert_emitters) >> first_assum ACCEPT_TAC) >>
      simp[mk_ptr_def, BETA_RULE decimal_memory_refs]) >>
  Cases_on `out` >> PURE_REWRITE_TAC [vyperASTTheory.type_case_def] >> BETA_TAC >>
  decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))) >>
  decimal_step (cj 1 decimal_type_convert_emitters) >> first_assum ACCEPT_TAC
QED

Theorem decimal_type_builtin_empty:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_type_builtin_dispatch_body cfn ce rt ty (Empty) out args)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_type_builtin_dispatch_body_def] [type_builtin_case_def] >>
  Cases_on `is_word_type out` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]
  >- simp[] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_builtin_empty_complex) >>
  simp[base_ptr_def]
QED

Theorem decimal_type_builtin_bounds:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  (^decimal_value_action ^decimal_value
     (compile_type_builtin_dispatch_body cfn ce rt ty (MaxValue) out args)) /\
  (^decimal_value_action ^decimal_value
     (compile_type_builtin_dispatch_body cfn ce rt ty (MinValue) out args)) /\
  (^decimal_value_action ^decimal_value
     (compile_type_builtin_dispatch_body cfn ce rt ty (Epsilon) out args))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> rpt conj_tac >>
  Cases_on `type_bounds out` >>
  simp[compile_type_builtin_dispatch_body_def, LET_THM]
QED

Theorem decimal_type_builtin_extract32:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_type_builtin_dispatch_body cfn ce rt ty (Extract32) out args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_type_builtin_dispatch_body_def] [type_builtin_case_def] >>
  decimal_bind_tac >- (decimal_step decimal_lower_value_callback >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_byte_pair_bind_tac >- (decimal_step decimal_bytestring_src >> simp[]) >>
  decimal_bind_tac >- (decimal_step decimal_lower_value_callback >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_extract32_load >> fs[]) >>
  decimal_step (DISCH_ALL (CONJUNCT1 (UNDISCH decimal_result_wrappers))) >>
  decimal_step (cj 3 decimal_type_convert_emitters) >> first_assum ACCEPT_TAC
QED

Theorem decimal_type_builtin_abi_encode:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_type_builtin_dispatch_body cfn ce rt ty (AbiEncode ensure method_id) out args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_type_builtin_dispatch_body_def] [type_builtin_case_def] >>
  decimal_bind_post_tac ``^decimal_values_of_length (LENGTH (args : expr list))``
  >- (PURE_REWRITE_TAC [compile_abi_encode_args_def] >>
      mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
        (Q.INST [`kw_es` |-> `[] : expr list`] decimal_ext_call_args)) >>
      (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (qspecl_then [`args`, `MAP (lowered_value_type ce) args`] mp_tac) >>
      simp[]) >>
  decimal_step (DISCH_ALL (CONJUNCT2 (UNDISCH decimal_result_wrappers))) >>
  decimal_step decimal_lower_abi_encode >> gen_tac >> disch_tac >>
  decimal_step decimal_abi_encode_payload >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `LENGTH (args : expr list) = 1 /\ ~ensure` >> fs[] >>
  Cases_on `vs` >> fs[]
QED

Theorem decimal_type_builtin_abi_decode:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_type_builtin_dispatch_body cfn ce rt ty (AbiDecode unwrap) out args)
Proof
  BETA_TAC >> disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
  decimal_body_tac [compile_type_builtin_dispatch_body_def] [type_builtin_case_def] >>
  decimal_bind_tac >- decimal_callback_at `ce` `expr_type (HD args)` `HD args` >>
  decimal_bind_tac >- (decimal_step decimal_unwrap_value >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_step (DISCH_ALL (CONJUNCT2 (UNDISCH decimal_result_wrappers))) >>
  decimal_step decimal_lower_abi_decode >> first_assum ACCEPT_TAC
QED

Triviality decimal_package_instructions:
  extract_context_with_internals entry internals st = SOME (ctx,data) /\
  ^decimal_state st /\ unit.cu_context.ctx_functions = ctx.ctx_functions ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  drule_all loweringPackageInstsTheory.extract_context_with_internals_every >>
  simp[unit_ir_vars_def, fn_ir_vars_def, block_ir_vars_def,
    fn_insts_def, vyperCompilerTheory.EVERY_fn_insts_blocks, EVERY_FLAT, EVERY_MAP]
QED

val decimal_packaging_tac =
  qpat_assum `extract_context_with_internals _ _ _ = SOME _`
    (fn success => match_mp_tac
      (PART_MATCH (fst o dest_conj o fst o dest_imp)
        (BETA_RULE decimal_package_instructions) (concl success)));

Theorem decimal_run_lowering:
  ^decimal_unit_action (\_. T)
    (compile_generate_runtime selectors external_fns internal_fns fallback
      rp.rpol_frontend_dispatch buckets metadata dense entry_info) /\
  run_lowering selectors external_fns internal_fns fallback rp
    buckets metadata dense entry_info entry = SOME unit ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  qpat_x_assum `run_lowering _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  first_x_assum (qspec_then `initial_compile_state entry` mp_tac) >>
  simp[loweringPackageInstsTheory.initial_compile_state_insts] >> strip_tac >>
  decimal_packaging_tac >> simp[]
QED

Theorem decimal_run_grouped_lowering:
  ^decimal_unit_action (\_. T)
    (compile_generate_grouped_runtime groups internal_fns fallback) /\
  run_grouped_lowering groups internal_fns fallback rp entry = SOME unit ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  qpat_x_assum `run_grouped_lowering _ _ _ _ _ = _` mp_tac >>
  simp[run_grouped_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  first_x_assum (qspec_then `initial_compile_state entry` mp_tac) >>
  simp[loweringPackageInstsTheory.initial_compile_state_insts] >> strip_tac >>
  decimal_packaging_tac >> simp[]
QED

Theorem decimal_run_deploy_lowering:
  ^decimal_unit_action (\_. T)
    (compile_generate_deploy has_ctor (LENGTH bytecode) imm ctor_args data_size
      internal_fns ce stmts pay nr nk ut) /\
  run_deploy_lowering has_ctor rp bytecode imm ctor_args data_size internal_fns
    ce stmts pay nr nk ut entry = SOME unit ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  qpat_x_assum `run_deploy_lowering _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp[run_deploy_lowering_def] >> pairarg_tac >> gvs[AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  first_x_assum (qspec_then `initial_compile_state entry` mp_tac) >>
  simp[loweringPackageInstsTheory.initial_compile_state_insts] >> strip_tac >>
  decimal_packaging_tac >> simp[install_immutable_reservation_def]
QED

fun decimal_arm_tac rules =
  let
    val normalized = map (CONV_RULE (REDEPTH_CONV BETA_CONV)) rules
  in
    first_assum (fn hyp =>
      FIRST (List.concat (map (fn rule =>
        map MATCH_ACCEPT_TAC (CONJUNCTS (MATCH_MP rule hyp))
        handle HOL_ERR _ => []) normalized)))
  end;

Triviality decimal_builtin_body:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_builtin_dispatch_body cfn ce rt ty bi args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `bi` >>
  decimal_arm_tac [decimal_builtin_binary, decimal_builtin_scalar,
    decimal_builtin_environment, decimal_builtin_hash_and_precompiles,
    decimal_builtin_modular, decimal_builtin_aggregates,
    decimal_builtin_bytes, decimal_builtin_branching]
QED

Triviality decimal_type_builtin_body:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value
    (compile_type_builtin_dispatch_body cfn ce rt ty tb out args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `tb` >>
  decimal_arm_tac [decimal_type_builtin_convert, decimal_type_builtin_empty,
    decimal_type_builtin_bounds, decimal_type_builtin_extract32,
    decimal_type_builtin_abi_encode, decimal_type_builtin_abi_decode]
QED

Triviality decimal_call_body:
  ^decimal_env ce /\ ^decimal_expr_callback cfn ==>
  ^decimal_value_action ^decimal_value (compile_call cfn ce rt ty target args default_ret)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `target` >>
  decimal_arm_tac [decimal_call_internal, decimal_call_external,
    decimal_call_send, decimal_call_raw, decimal_call_raw_calldata,
    decimal_call_raw_log, decimal_call_raw_revert, decimal_call_selfdestruct,
    decimal_call_create]
QED

Triviality decimal_declare_local_env:
  ^decimal_env ce ==>
  ^decimal_env (FST (declare_local ce id ty st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> conj_tac
  >- (match_mp_tac (BETA_RULE declare_local_decimal_names) >> first_assum ACCEPT_TAC) >>
  Cases_on `ce.ce_alloca_locals` >>
  simp[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def] >>
  REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac])
QED

Theorem decimal_declare_stmt_env:
  ^decimal_env ce ==>
  ^decimal_env (FST (declare_stmt_local ce stmt st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `stmt` >>
  ASM_REWRITE_TAC [declare_stmt_local_def, comp_return_def, pairTheory.FST] >>
  TRY (match_mp_tac (BETA_RULE decimal_declare_local_env) >> first_assum ACCEPT_TAC) >>
  fs[declare_stmt_local_def, comp_return_def]
QED

val decimal_rechecks = ``EVERY (\(base,idx,loc:data_location). ^decimal_operand base /\ ^decimal_operand idx)``;

Theorem decimal_recheck_target:
  !refs ce. ^decimal_env ce /\ ^decimal_rechecks refs ==>
    ^decimal_unit_action (\_. T) (compile_recheck_target ce refs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp[compile_recheck_target_def, comp_return_def] >>
  PairCases >> gen_tac >> simp_tac bool_ss [EVERY_DEF, pairTheory.UNCURRY_DEF] >>
  strip_tac >> PURE_REWRITE_TAC [compile_recheck_target_def] >>
  W (fn (asms, _) => decimal_actions_tac (map ASSUME asms)) >>
  REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac])
QED

Triviality decimal_stack_result:
  ^decimal_operand_action ^decimal_operand m ==>
  ^decimal_value_action ^decimal_value (\st. as_stack_val ty (m st))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> gen_tac >>
  first_x_assum (qspec_then `st` mp_tac) >>
  Cases_on `m st` >> simp[as_stack_val_def]
QED

Triviality decimal_modular_names:
  ^decimal_env ce ==>
  (^decimal_value_action ^decimal_value (compile_addmod_names ce rt aty a bty b mty m)) /\
  (^decimal_value_action ^decimal_value (compile_mulmod_names ce rt aty a bty b mty m)) /\
  (^decimal_value_action ^decimal_value (compile_powmod256_names ce rt aty a bty b))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> rpt conj_tac >>
  PURE_REWRITE_TAC [compile_addmod_names_def, compile_mulmod_names_def,
    compile_powmod256_names_def, LET_THM, GSYM comp_bind_pair,
    as_stack_val_def, builtinMathTheory.compile_addmod_def,
    builtinMathTheory.compile_mulmod_def, builtinMathTheory.compile_pow_mod256_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_actions_with_tac [decimal_step decimal_stack_result]
    [decimal_named_value, decimal_unwrap_value] >>
  REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac])
QED

Triviality decimal_expr_builtin_body:
  ^decimal_env ce /\ ^decimal_builtin_callback bfn ==>
  ^decimal_value_action ^decimal_value
    (compile_expr_body cfn bfn tfn ce ty (Builtin rt bi args))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >> Cases_on `names_builtin bi args`
  >- (qpat_x_assum `names_builtin _ _` mp_tac >>
      map_every qid_spec_tac [`args`, `bi`] >> recInduct names_builtin_ind >>
      SIMP_TAC bool_ss [names_builtin_def] >>
      simp[NoAsms, compile_expr_body_def, vyperASTTheory.expr_case_def,
        vyperASTTheory.builtin_case_def, vyperASTTheory.expr_type_def, list_case_def,
        LET_THM] >>
      rpt conj_tac >> rpt gen_tac >>
      FIRST (map (fn rule => match_mp_tac rule)
        (let val th = CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_modular_names
             val pre = fst (dest_imp (concl th))
         in map (DISCH pre o SPEC_ALL) (CONJUNCTS (UNDISCH th)) end)) >>
      first_assum ACCEPT_TAC) >>
  qpat_assum `~names_builtin _ _` (fn guard =>
    PURE_REWRITE_TAC [MATCH_MP compile_expr_body_builtin_dispatch guard]) >>
  first_assum match_mp_tac >> first_assum ACCEPT_TAC
QED

val decimal_env_tac =
  REPEAT (FIRST [FIRST_ASSUM ACCEPT_TAC, conj_tac,
    FIRST_ASSUM (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS th))),
    qpat_assum `!ce ty e. _ ==> !st. _ ==> _`
      (fn callback => ho_match_mp_tac callback >> FIRST_ASSUM ACCEPT_TAC)]);

Triviality decimal_expr_body:
  ^decimal_expr_callback cfn /\ ^decimal_builtin_callback bfn /\
  ^decimal_type_callback tfn /\ ^decimal_env ce ==>
  ^decimal_value_action ^decimal_value (compile_expr_body cfn bfn tfn ce ty e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `e` >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN ASSUME_TAC))) >>
  FIRST [
    FIRST (map MATCH_ACCEPT_TAC (CONJUNCTS (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_expr_leaves))),
    FIRST (map decimal_step [
      cj 2 decimal_expr_leaves, decimal_ifexp_body, decimal_expr_builtin_body,
      decimal_struct_expr, decimal_pop_expr]),
    PURE_REWRITE_TAC [compile_expr_body_def, vyperASTTheory.expr_case_def,
      vyperASTTheory.expr_type_def, LET_THM] >> BETA_TAC >>
    FIRST [decimal_step decimal_named_value,
           decimal_step decimal_attribute,
           decimal_step decimal_subscript,
           decimal_step decimal_call_body,
           first_assum ho_match_mp_tac]] >>
  decimal_env_tac
QED

Theorem decimal_compile_expr:
  ^decimal_expr_callback compile_expr
Proof
  mp_tac (BETA_RULE compile_expr_decimal_induction) >>
  impl_tac
  >- (rpt conj_tac >> rpt gen_tac >>
      disch_then (CONJUNCTS_THEN ASSUME_TAC) >>
      FIRST [match_mp_tac (BETA_RULE decimal_expr_body),
             match_mp_tac (BETA_RULE decimal_builtin_body),
             match_mp_tac (BETA_RULE decimal_type_builtin_body)] >>
      decimal_env_tac) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) >>
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >>
  first_assum (qspecl_then [`ce`, `ty`, `e`, `st`] match_mp_tac) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val decimal_target_ptr = ``\(p:operand # data_location option # place_ty option).
  ^decimal_operand (FST p)``;
val decimal_target_ptr_action =
  inst [alpha |-> ``:operand # data_location option # place_ty option``] decimal_action;

Theorem decimal_get_target_ptr:
  ^decimal_env ce ==>
  ^decimal_target_ptr_action ^decimal_target_ptr (compile_get_target_ptr compile_expr ce bt)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_REWRITE_TAC [compile_get_target_ptr_def] >>
  decimal_step decimal_action_bind >> qexists_tac `^decimal_target_ref` >>
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (decimal_step decimal_target_reference >> conj_tac
      >- FIRST_ASSUM ACCEPT_TAC >> MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_expr)) >>
  simp[comp_return_def]
QED

Triviality decimal_local_alloca:
  ^decimal_env ce ==> ^decimal_unit_action (\_. T) (emit_local_alloca ce id)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN ASSUME_TAC) >> rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [AND_CLAUSES] >>
  decimal_step emit_local_alloca_decimal_names >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decimal_declare_stmt:
  ^decimal_env ce ==>
  ^(inst [alpha |-> ``:compile_env``] decimal_action) ^decimal_env
    (declare_stmt_local ce stmt)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> rpt gen_tac >> disch_tac >>
  REWRITE_TAC [declare_stmt_local_insts] >> conj_tac
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_declare_stmt_env) >>
      first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_statement_list_cons:
  ^decimal_env ce /\
  (!cs next. ~block_is_terminated cs ==> ^decimal_env next ==>
    ^decimal_unit_action (\_. T) (compile_stmt next lc ty stmt)) /\
  (!cs next. ~block_is_terminated cs ==> ^decimal_env next ==>
    ^decimal_unit_action (\_. T) (compile_stmts next lc ty stmts)) ==>
  ^decimal_unit_action (\_. T) (compile_stmts ce lc ty (stmt::stmts))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  PURE_REWRITE_TAC [comp_bind_def, comp_get_def, LET_THM, pairTheory.UNCURRY_DEF] >>
  REPEAT (CHANGED_TAC BETA_TAC) >> gen_tac >> disch_tac >>
  IF_CASES_TAC >- simp[comp_return_def] >>
  FIRST_ASSUM (fn env => mp_tac (Q.SPEC `st`
    (MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_declare_stmt) env))) >>
  asm_rewrite_tac [] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, comp_bind_def, LET_THM] >>
  Cases_on `declare_stmt_local ce stmt st` >> simp[] >> strip_tac >>
  qpat_x_assum `!cs next. _ ==> _ ==> !st. _ ==> T /\ _ (state_insts (SND (compile_stmt _ _ _ _ st)))`
    (qspecl_then [`st`, `q`] mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspec_then `r` mp_tac) >> asm_rewrite_tac [] >>
  Cases_on `compile_stmt q lc ty stmt r` >> simp[comp_ignore_bind_def, comp_bind_def] >>
  disch_tac >> rename1 `compile_stmt q lc ty stmt r = (ignored,after_stmt)` >>
  qpat_assum `!cs next. _ ==> _ ==> !st. _ ==> T /\ _ (state_insts (SND (compile_stmts _ _ _ _ st)))`
    (qspecl_then [`st`, `q`] (fn ih =>
      let val (live, body) = dest_imp (concl ih)
          val (env, _) = dest_imp body
      in match_mp_tac (PURE_REWRITE_RULE [AND_CLAUSES, AND_IMP_INTRO]
        (DISCH live (DISCH env (Q.SPEC `after_stmt` (UNDISCH (UNDISCH ih)))))) end)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decimal_compile_expr_at:
  ^decimal_env ce ==> ^decimal_value_action ^decimal_value (compile_expr ce ty e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_expr) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_lower_expr:
  ^decimal_env ce ==> ^decimal_operand_action ^decimal_operand (lower_value compile_expr ce ty e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> decimal_step decimal_lower_value >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  decimal_step decimal_compile_expr_at >> FIRST_ASSUM ACCEPT_TAC
QED

Theorem decimal_statement_primitives:
  (^decimal_operand p ==>
    ^decimal_operand_action ^decimal_operand (compile_load_memory p prim)) /\
  (^decimal_operand p ==>
    ^decimal_operand_action ^decimal_operand (compile_encode_log_topic p bs)) /\
  (^decimal_unit_action (\_. T) (compile_nonreentrant_unlock k trans view)) /\
  (^decimal_operand a /\ ^decimal_operand b /\ ^decimal_operand n ==>
    ^decimal_unit_action (\_. T) (compile_range_bound_checks a b n sg check_bound)) /\
  (^decimal_unit_action (\_. T) compile_empty_revert) /\
  (^decimal_unit_action (\_. T) (emit_jmp_if_not_terminated name))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> TRY disch_tac >>
  PURE_REWRITE_TAC [compile_load_memory_def, compile_encode_log_topic_def,
    compile_nonreentrant_unlock_def, compile_range_bound_checks_def,
    compile_empty_revert_def, emit_jmp_if_not_terminated_def] >>
  ALL_TAC >~ [`block_is_terminated`] >-
    (gen_tac >> simp[comp_bind_def, comp_get_def] >> IF_CASES_TAC >>
     simp[comp_return_def, emit_inst_eq, state_insts_def, all_blocks_def,
       FLAT_APPEND, inst_ir_vars_def, mk_inst_def, inst_uses_def, operand_vars_def, operand_var_def]) >>
  decimal_actions_tac [] >> decimal_env_tac
QED

val no_module_ptrs = ``\(vars:(nsid,var_location) fmap).
  !key ptr bytes. FLOOKUP vars key <> SOME (PtrVar ptr bytes)``;

Triviality no_module_ptrs_at_source:
  (!tops src vars. ^no_module_ptrs vars ==>
    ^no_module_ptrs (add_module_var_locations_src src tops vars)) /\
  (!tops src vars. ^no_module_ptrs vars ==>
    ^no_module_ptrs (add_annotated_immutables_src src tops vars)) /\
  (!tops off vars. ^no_module_ptrs vars ==>
    ^no_module_ptrs (add_immutable_locations sft tops off vars))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> Induct >>
  simp[add_module_var_locations_src_def, add_annotated_immutables_src_def,
    add_immutable_locations_def] >>
  Cases_on `h` >>
  simp[add_module_var_locations_src_def, add_annotated_immutables_src_def,
    add_immutable_locations_def] >>
  rpt (CASE_TAC >> simp[]) >>
  rpt gen_tac >> disch_tac >> first_x_assum match_mp_tac >>
  simp[FLOOKUP_UPDATE, AllCaseEqs()] >> rw[] >> first_assum MATCH_ACCEPT_TAC
QED

Triviality no_module_ptrs_across_modules:
  (!mods vars. ^no_module_ptrs vars ==>
    ^no_module_ptrs (add_module_var_locations_mods mods vars)) /\
  (!mods vars. ^no_module_ptrs vars ==>
    ^no_module_ptrs (add_annotated_immutables_mods mods vars))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >> Induct >>
  simp[add_module_var_locations_mods_def, add_annotated_immutables_mods_def] >>
  PairCases >> rpt gen_tac >>
  PURE_REWRITE_TAC [add_module_var_locations_mods_def, add_annotated_immutables_mods_def] >>
  disch_tac >> first_x_assum match_mp_tac >>
  FIRST (map (fn rule => match_mp_tac rule)
    (CONJUNCTS (CONV_RULE (REDEPTH_CONV BETA_CONV) no_module_ptrs_at_source))) >>
  first_assum ACCEPT_TAC
QED

Triviality no_module_ptrs_unit:
  ^no_module_ptrs (add_immutable_locations_unit sft mods
    (add_module_var_locations_mods mods FEMPTY))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  `^no_module_ptrs (add_module_var_locations_mods mods FEMPTY)` by
    (REPEAT (CHANGED_TAC BETA_TAC) >>
     match_mp_tac (cj 1 (CONV_RULE (REDEPTH_CONV BETA_CONV) no_module_ptrs_across_modules)) >>
     simp[]) >>
  PURE_REWRITE_TAC [add_immutable_locations_unit_def] >>
  rpt (CASE_TAC >> simp[]) >>
  FIRST (map (fn rule => match_mp_tac rule)
    (CONJUNCTS (CONV_RULE (REDEPTH_CONV BETA_CONV) no_module_ptrs_at_source) @
     CONJUNCTS (CONV_RULE (REDEPTH_CONV BETA_CONV) no_module_ptrs_across_modules))) >>
  first_assum (ACCEPT_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))
QED

Theorem decimal_build_compile_env_unit:
  ^decimal_env (build_compile_env_unit mods src vis mut name args ret stmts trans)
Proof
  simp[build_compile_env_unit_def, pairTheory.UNCURRY,
    allocate_internal_special_vars_def, LET_THM] >>
  rpt conj_tac
  >- (match_mp_tac (BETA_RULE allocate_args_decimal_names) >> simp[]) >>
  ALL_TAC >~ [`FLOOKUP`] >-
    (rpt strip_tac >>
     mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
       (Q.INST [`sft` |-> `get_struct_fields (make_struct_fields_map_mods mods)`]
          no_module_ptrs_unit)) >>
     disch_then (qspecl_then [`key`, `Var v`, `bytes`] mp_tac) >> simp[]) >>
  rpt gen_tac >> rpt (IF_CASES_TAC >> simp[])
QED

val decimal_external_package = ``\(p:string # compile_env #
    (string # bool # bool # num # abi_dec_info) list #
    num # bool # bool # num # bool # bool # stmt list # type option).
  ^decimal_env (FST (SND p))``;
val decimal_internal_package = ``\(p:string # compile_env # (string # bool) list #
    bool # bool # num # bool # bool # bool # num # stmt list # type option).
  ^decimal_env (FST (SND p))``;
val decimal_fallback_package = ``OPTION_ALL (\(p:compile_env # bool # bool # num #
    bool # bool # stmt list # type option). ^decimal_env (FST p))``;
val decimal_group_package = ``\g.
  case g of ExternalSingle _ p => ^decimal_external_package p
          | ExternalDefaults common _ _ _ => ^decimal_env common.ec_env``;

Theorem decimal_unit_packages:
  (^decimal_external_package (set_external_package_target target
    (package_external_fn_unit mods tr nkeys sf))) /\
  (^decimal_group_package (package_external_group_unit mods target tr nkeys sf)) /\
  (^decimal_internal_package (set_internal_package_target target
    (package_internal_fn_unit mods tr nkeys ctor imm sf))) /\
  (^decimal_fallback_package (set_fallback_package_target target
    (package_fallback_fn_unit mods tr nkeys opt_sf))) /\
  (^decimal_env (FST (set_constructor_package_target target
    (package_constructor_unit mods tr nkeys ctor_fn))))
Proof
  rpt conj_tac
  >- (PairCases_on `sf` >>
      simp[package_external_fn_unit_def, set_external_package_target_def,
        update_cenv_nonreentrant_def, update_cenv_ret_abi_def] >>
      IF_CASES_TAC >> simp[] >> MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_build_compile_env_unit))
  >- (PairCases_on `sf` >>
      simp[package_external_group_unit_def, package_external_fn_unit_def,
        set_external_package_target_def, update_cenv_nonreentrant_def, update_cenv_ret_abi_def] >>
      rpt (IF_CASES_TAC >> simp[]) >>
      simp[] >> MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_build_compile_env_unit))
  >- (PairCases_on `sf` >>
      simp[package_internal_fn_unit_def, set_internal_package_target_def,
        update_cenv_nonreentrant_def] >>
      MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_build_compile_env_unit))
  >- (Cases_on `opt_sf` >> TRY (PairCases_on `x`) >>
      simp[package_fallback_fn_unit_def, set_fallback_package_target_def,
        update_cenv_nonreentrant_def, update_cenv_ret_abi_def] >>
      IF_CASES_TAC >> simp[] >> MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_build_compile_env_unit)) >>
  PairCases_on `ctor_fn` >>
  simp[package_constructor_unit_def, set_constructor_package_target_def,
    update_cenv_nonreentrant_def] >>
      MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_build_compile_env_unit)
QED

val decimal_runtime_generators = ``
  (!sels ext internal fallback dispatch buckets metadata dense info.
    EVERY ^decimal_external_package ext /\ EVERY ^decimal_internal_package internal /\
    ^decimal_fallback_package fallback ==>
    ^decimal_unit_action (\_. T)
      (compile_generate_runtime sels ext internal fallback dispatch buckets metadata dense info)) /\
  (!groups internal fallback.
    EVERY ^decimal_group_package groups /\ EVERY ^decimal_internal_package internal /\
    ^decimal_fallback_package fallback ==>
    ^decimal_unit_action (\_. T) (compile_generate_grouped_runtime groups internal fallback))``;

val decimal_deploy_generator = ``
  !has_ctor size imm args dz internal ce stmts pay nr nk ut.
    (has_ctor ==> ^decimal_env ce) /\ EVERY ^decimal_internal_package internal ==>
    ^decimal_unit_action (\_. T)
      (compile_generate_deploy has_ctor size imm args dz internal ce stmts pay nr nk ut)``;

fun decimal_run_success_tac rule =
  first_assum (fn success =>
    match_mp_tac (PART_MATCH (snd o dest_conj o fst o dest_imp)
      (CONV_RULE (REDEPTH_CONV BETA_CONV) rule) (concl success)) >>
    conj_tac >| [ALL_TAC, ACCEPT_TAC success]);

val decimal_package_rules =
  let val packages = CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_unit_packages
      fun split 0 rest = [rest]
        | split n rest = CONJUNCT1 rest :: split (n - 1) (CONJUNCT2 rest)
  in split 4 packages end;

val decimal_packages_tac =
  let val accept = FIRST (map MATCH_ACCEPT_TAC decimal_package_rules)
  in simp_tac bool_ss [EVERY_MAP, EVERY_MEM, combinTheory.o_DEF] >>
     rpt conj_tac >> FIRST [accept, gen_tac >> disch_tac >> accept] end;

Theorem decimal_lowered_runtime_unit:
  ^decimal_runtime_generators /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  simp[lower_vyper_runtime_unit_mods_def] >> pairarg_tac >> simp[] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) mp_tac) >>
  rename1 `classify_functions_unit _ _ = (exts,_,_,_,_)` >>
  Cases_on `EXISTS (external_has_defaults o SND) exts` >> simp[]
  >- (Cases_on `EVERY (external_defaults_no_sha256 o SND) exts` >> simp[] >>
      disch_tac >> decimal_run_success_tac decimal_run_grouped_lowering >>
      first_assum match_mp_tac >> decimal_packages_tac) >>
  disch_tac >> decimal_run_success_tac decimal_run_lowering >>
  first_assum match_mp_tac >> decimal_packages_tac
QED

Theorem decimal_lowered_deploy_unit:
  ^decimal_deploy_generator /\
  lower_vyper_deploy_unit_mods mods exps rp bytecode = SOME unit ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
  simp[lower_vyper_deploy_unit_mods_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  decimal_run_success_tac decimal_run_deploy_lowering >>
  first_assum match_mp_tac >>
  Cases_on `ctor_fn` >> gvs[] >>
  conj_tac
  >- (qpat_assum `set_constructor_package_target _ _ = _`
        (SUBST1_TAC o SYM o PURE_REWRITE_RULE [pairTheory.FST] o Q.AP_TERM `FST`) >>
      MATCH_ACCEPT_TAC (List.last decimal_package_rules)) >>
  decimal_packages_tac
QED

val decimal_slot_loop = ``\(loop:string # string # string). ^decimal_name (FST loop)``;
val decimal_slot_action = inst [alpha |-> ``:string # string # string``] decimal_action;

Triviality decimal_slot_loops:
  (^decimal_operand slot_count ==>
    ^decimal_slot_action ^decimal_slot_loop (begin_slot_loop prefix slot_count)) /\
  (^decimal_slot_loop loop_labels ==> ^decimal_unit_action (\_. T) (end_slot_loop loop_labels))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (strip_tac >> PURE_REWRITE_TAC [begin_slot_loop_def] >> decimal_actions_tac []) >>
  PairCases_on `loop_labels` >>
  simp_tac bool_ss [pairTheory.FST, end_slot_loop_def] >>
  strip_tac >> decimal_actions_tac []
QED

Triviality decimal_clear_slot_words:
  !n off. ^decimal_operand slot ==>
    ^decimal_unit_action (\_. T) (clear_slot_words opc slot off n)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct >>
  PURE_ONCE_REWRITE_TAC [clear_slot_words_def] >> rpt gen_tac >> disch_tac >>
  W (fn (asms, _) => decimal_actions_tac (map ASSUME asms)) >>
  decimal_env_tac
QED

fun decimal_statement_post (action, ty) =
  if ty = ``:string # string # string`` andalso
    same_const (fst (strip_comb action)) ``begin_slot_loop`` then decimal_slot_loop
  else if ty = ``:operand list`` then ``EVERY ^decimal_operand``
  else if ty = ``:compile_env`` then decimal_env
  else if ty = ``:operand # data_location option # place_ty option`` then decimal_target_ptr
  else if ty = ``:(operand # data_location option # place_ty option) #
                    (operand # operand # data_location) list`` then decimal_target_ref
  else if same_const (fst (strip_comb action)) ``comp_return`` orelse
    same_const action ``comp_get`` then mk_abs (mk_var ("value", ty), T)
  else raise Match;

fun decimal_statement_actions_tac rules =
  decimal_actions_with_tac [decimal_bind_with_post_tac decimal_statement_post, IF_CASES_TAC, CHANGED_TAC decimal_case_tac]
    (rules @ [decimal_compile_expr_at, decimal_lower_expr, decimal_get_target_ptr,
      decimal_unwrap_value, decimal_recheck_target, decimal_local_alloca, decimal_clear_slot_words] @
      CONJUNCTS decimal_statement_primitives @ CONJUNCTS decimal_slot_loops);

val decimal_intro_action =
  REPEAT (FIRST [W (fn (_, goal) =>
    if type_of (fst (dest_forall goal)) = ``:compile_state`` then NO_TAC else gen_tac),
    disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)]);

fun decimal_recursive_statement_tac rules =
  W (fn (asms, _) => decimal_statement_actions_tac (map ASSUME asms @ rules)) >>
  decimal_env_tac;

Theorem decimal_clear_slots:
  (!ce slot ty opc. ^decimal_operand slot ==>
    ^decimal_unit_action (\_. T) (compile_store_empty_slots ce slot ty opc)) /\
  (!ce slot tys off opc. ^decimal_operand slot ==>
    ^decimal_unit_action (\_. T) (compile_clear_slot_members ce slot tys off opc))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ho_match_mp_tac compile_store_empty_slots_ind >>
  rpt conj_tac >> decimal_intro_action >>
  PURE_ONCE_REWRITE_TAC [compile_store_empty_slots_def] >>
  PURE_REWRITE_TAC [LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  ALL_TAC >~ [`is_bytestring_type ty`] >-
    (IF_CASES_TAC >- decimal_recursive_statement_tac [] >>
     IF_CASES_TAC >-
       (IF_CASES_TAC >> decimal_recursive_statement_tac []) >>
     IF_CASES_TAC >- decimal_recursive_statement_tac [] >>
     Cases_on `ty` >> simp_tac bool_ss [vyperASTTheory.type_case_def] >>
     TRY (rename1 `ArrayT elem bounds` >> Cases_on `bounds`) >>
     gvs[vyperASTTheory.type_case_def, vyperASTTheory.bound_case_def, DE_MORGAN_THM] >>
     decimal_recursive_statement_tac [] >>
     FIRST_ASSUM (fn ih => match_mp_tac (SIMP_RULE (srw_ss()) [] (SPEC_ALL ih))) >>
     simp[]) >>
  decimal_recursive_statement_tac [] >>
  FIRST_ASSUM (fn ih => match_mp_tac (SIMP_RULE (srw_ss()) [] (SPEC_ALL ih))) >>
  simp[]
QED

Theorem decimal_store_slots:
  (!ce src dst ty trans. ^decimal_operand src /\ ^decimal_operand dst ==>
    ^decimal_unit_action (\_. T) (compile_store_slots ce src dst ty trans)) /\
  (!ce src dst members mo so trans. ^decimal_operand src /\ ^decimal_operand dst ==>
    ^decimal_unit_action (\_. T) (compile_store_slots_members ce src dst members mo so trans)) /\
  (!ce src dst elem n trans. ^decimal_operand src /\ ^decimal_operand dst /\ ^decimal_operand n ==>
    ^decimal_unit_action (\_. T) (compile_copy_elements_to_slots ce src dst elem n trans))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ho_match_mp_tac compile_store_slots_ind >>
  rpt conj_tac >> decimal_intro_action >>
  PURE_ONCE_REWRITE_TAC [compile_store_slots_def] >>
  PURE_REWRITE_TAC [LET_THM, compile_bytestring_word_count_def,
    compile_word_copy_loop_op_def] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  ALL_TAC >~ [`is_abi_dynamic`] >-
    (Cases_on `trans` >> REWRITE_TAC [COND_CLAUSES, compile_memory_to_storage_def,
       compile_memory_to_transient_def, compile_word_copy_loop_def,
       compile_word_copy_loop_op_def] >>
     W (fn _ => (IF_CASES_TAC >-
       (IF_CASES_TAC >> decimal_actions_tac [decimal_word_copy_loop] >> decimal_env_tac >> simp[]) >>
     IF_CASES_TAC >- (decimal_actions_tac [decimal_word_copy_loop] >> decimal_env_tac >> simp[]) >>
     IF_CASES_TAC >- decimal_recursive_statement_tac [] >>
     Cases_on `ty` >> simp_tac bool_ss [vyperASTTheory.type_case_def] >>
     TRY (rename1 `ArrayT elem bounds` >> Cases_on `bounds`) >>
     gvs[vyperASTTheory.type_case_def, vyperASTTheory.bound_case_def, DE_MORGAN_THM] >>
     decimal_recursive_statement_tac [] >>
     FIRST_ASSUM (fn ih => match_mp_tac (SIMP_RULE (srw_ss()) [] (SPEC_ALL ih))) >>
     simp[]))) >>
  TRY (pairarg_tac >> pop_assum (fn th => assume_tac th >>
    PURE_REWRITE_TAC [th, pairTheory.UNCURRY_DEF]) >> BETA_TAC) >>
  decimal_recursive_statement_tac [decimal_lit_byte_offset] >>
  FIRST_ASSUM (fn ih => match_mp_tac (SIMP_RULE (srw_ss()) [] (SPEC_ALL ih))) >>
  simp[]
QED

Triviality decimal_imm_store_words:
  !n src dst off. ^decimal_optional_operand imm /\ ^decimal_operand src /\ ^decimal_operand dst ==>
    ^decimal_unit_action (\_. T) (compile_imm_store_words imm src dst n off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct >> decimal_intro_action >>
  PURE_ONCE_REWRITE_TAC [compile_imm_store_words_def] >>
  decimal_recursive_statement_tac [decimal_lit_byte_offset, decimal_imm_store]
QED

Theorem decimal_assign_value:
  ^decimal_env ce /\ ^decimal_operand dst /\ ^decimal_operand src ==>
  ^decimal_unit_action (\_. T) (compile_assign_value ce dst loc src prim sl dt sty mem_size)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `loc` >>
  PURE_REWRITE_TAC [compile_assign_value_def, data_location_case_def, LET_THM,
    compile_store_immutable_bytestring_def, compile_bytestring_word_count_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_statement_actions_tac ([decimal_store_memory, decimal_copy_memory,
    decimal_imm_store, decimal_imm_store_words, decimal_word_copy_loop] @
    CONJUNCTS decimal_typed_memory @ CONJUNCTS decimal_store_slots) >>
  decimal_env_tac
QED

Triviality decimal_local_pointer:
  ^decimal_env ce /\ FLOOKUP ce.ce_vars id = SOME (PtrVar ptr_op bytes) ==>
  ^decimal_operand ptr_op
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `ptr_op` >> simp[] >>
  strip_tac >> qpat_x_assum `!key v bytes. FLOOKUP ce.ce_vars key = _ ==> _`
    (qspecl_then [`id`, `s`, `bytes`] match_mp_tac) >> first_assum ACCEPT_TAC
QED

Triviality decimal_store_at_loc:
  ^decimal_optional_operand imm /\ ^decimal_operand dst /\ ^decimal_operand value ==>
  ^decimal_unit_action (\_. T) (compile_store_at_loc imm dst value loc)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `loc` >>
  TRY (Cases_on `x`) >> PURE_REWRITE_TAC [compile_store_at_loc_def] >>
  decimal_statement_actions_tac [decimal_imm_store] >> decimal_env_tac
QED

Triviality decimal_stmt_annassign:
  ^decimal_env ce ==> ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (AnnAssign id aty e))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_statement_actions_tac [decimal_assign_value] >>
  decimal_env_tac >>
  rename1 `FLOOKUP ce.ce_vars id = SOME (PtrVar dst bytes)` >>
  qpat_assum `FLOOKUP ce.ce_vars id = SOME (PtrVar dst bytes)` (fn lookup =>
    FIRST_ASSUM (fn env =>
      ACCEPT_TAC (MATCH_MP (BETA_RULE decimal_local_pointer) (CONJ env lookup))))
QED

Triviality decimal_stmt_assign:
  ^decimal_env ce ==> ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Assign (BaseTarget bt) e))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  let val rules = [decimal_assign_value, decimal_store_at_loc, decimal_snapshot_vv] @
                  CONJUNCTS decimal_clear_slots
  in
    decimal_statement_actions_tac rules >> decimal_env_tac >>
    ALL_TAC >~ [`FST tgt_result`] >-
      (PairCases_on `tgt_result` >> gvs[] >>
       decimal_statement_actions_tac rules >> decimal_env_tac) >>
    Cases_on `src_vv0` >> gvs[vv_with_type_def]
  end
QED

Triviality decimal_env_bind_pointer:
  ^decimal_env ce /\ ^decimal_operand opnd ==>
  ^decimal_env (ce with ce_vars updated_by (\vars. vars |+ (id, PtrVar opnd bytes)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  simp[compile_env_accfupds, FLOOKUP_UPDATE] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> metis_tac[]
QED

val decimal_env_action = inst [alpha |-> ``:compile_env``] decimal_action;

Triviality decimal_materialize_internal_params:
  !params ce. ^decimal_env ce /\
    EVERY (\(id, is_stack, opnd). ^decimal_operand opnd) params ==>
    ^decimal_env_action ^decimal_env (materialize_internal_params ce params)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- (simp[materialize_internal_params_def, comp_return_def] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  simp_tac bool_ss [EVERY_DEF, pairTheory.UNCURRY_DEF] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  PURE_ONCE_REWRITE_TAC [materialize_internal_params_def] >>
  Cases_on `h1` >> PURE_REWRITE_TAC [COND_CLAUSES, LET_THM] >>
  TRY (Cases_on `FLOOKUP ce.ce_vars h0` >>
       TRY (Cases_on `x`) >> PURE_REWRITE_TAC [optionTheory.option_case_def, var_location_case_def]) >>
  simp_tac (srw_ss()) [comp_ignore_bind_def, LET_THM] >>
  ALL_TAC >~ [`emit_op ALLOCA _`] >-
    (decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
     decimal_bind_tac >- (decimal_step decimal_emit_void >> simp[] >> decimal_env_tac) >>
     FIRST_ASSUM (fn ih => match_mp_tac (SPEC_ALL ih)) >>
     conj_tac >- (irule (BETA_RULE decimal_env_bind_pointer) >> decimal_env_tac) >>
     first_assum ACCEPT_TAC) >>
  FIRST_ASSUM (fn ih => match_mp_tac (SPEC_ALL ih)) >>
  conj_tac >- FIRST [first_assum ACCEPT_TAC,
    irule (BETA_RULE decimal_env_bind_pointer) >> decimal_env_tac] >>
  PURE_REWRITE_TAC [compile_env_accfupds] >> decimal_env_tac >>
  let val rule = BETA_RULE decimal_env_bind_pointer
      val premise = fst (dest_imp (concl rule))
      val local_map = DISCH premise (CONJUNCT1 (UNDISCH rule))
  in
    match_mp_tac (PURE_REWRITE_RULE [compile_env_accfupds] local_map) >>
    decimal_env_tac
  end
QED

Triviality decimal_prologue_args:
  !params ce idx. ^decimal_env ce ==>
    ^(inst [alpha |-> ``:compile_env # num``] decimal_action) (\p. ^decimal_env (FST p))
      (compile_internal_prologue_args ce params idx)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- (simp[compile_internal_prologue_args_def, comp_return_def] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_internal_prologue_args_def] >>
  decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
  decimal_bind_with_post_tac (fn _ => decimal_env)
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_materialize_internal_params) >>
      simp_tac (srw_ss()) [EVERY_DEF, pairTheory.UNCURRY_DEF] >> decimal_env_tac) >>
  FIRST_ASSUM (fn ih => match_mp_tac (SPEC_ALL ih)) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_entry_actions:
  (^decimal_unit_action (\_. T) (compile_nonreentrant_lock k tr view)) /\
  (^decimal_unit_action (\_. T) (compile_entry_checks mincd pay)) /\
  (^decimal_operand src /\ ^decimal_operand parent ==>
   ^decimal_unit_action (\_. T) (compile_abi_arg_ptr_guard load src parent)) /\
  (^decimal_operand imm ==>
   ^decimal_unit_action (\_. T) (compile_constructor_epilogue n imm_bytes imm)) /\
  (^decimal_unit_action (\_. T) (compile_simple_deploy n imm_bytes)) /\
  (^decimal_operand_action ^decimal_operand (compile_linear_dispatch_prefix fall))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> rpt conj_tac >> TRY disch_tac >>
  PURE_REWRITE_TAC [compile_nonreentrant_lock_def, compile_entry_checks_def,
    compile_abi_arg_ptr_guard_def, compile_constructor_epilogue_def, compile_simple_deploy_def,
    compile_linear_dispatch_prefix_def] >>
  decimal_statement_actions_tac [] >> decimal_env_tac
QED

Triviality decimal_data_edits:
  ^decimal_unit_action (\_. T) (emit_data_section name) /\
  ^decimal_unit_action (\_. T) (emit_data_item item)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >> gen_tac >> disch_tac
  >- fs[emit_data_section_def, state_insts_def, all_blocks_def] >>
  Cases_on `st.cs_data_sections` >> fs[emit_data_item_def, state_insts_def, all_blocks_def]
QED

val decimal_operand_list_action = inst [alpha |-> ``:operand list``] decimal_action;

Triviality decimal_statement_loads:
  (!tys off. ^decimal_operand src ==> ^decimal_operand_list_action (EVERY ^decimal_operand)
    (compile_load_tuple_elements ce src tys off)) /\
  (!tys off. ^decimal_operand src ==> ^decimal_operand_list_action (EVERY ^decimal_operand)
    (compile_tuple_load_all ce src tys off))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >> Induct >>
  PURE_ONCE_REWRITE_TAC [compile_load_tuple_elements_def, compile_tuple_load_all_def] >>
  rpt gen_tac >> disch_tac >>
  decimal_recursive_statement_tac []
QED

Triviality decimal_return_unlock:
  ^decimal_unit_action (\_. T) (compile_return_unlock ce)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  PURE_REWRITE_TAC [compile_return_unlock_def] >>
  qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
  Cases_on `guard0` >> Cases_on `guard2` >> Cases_on `guard3` >>
  simp[comp_return_def, compile_nonreentrant_unlock_def,
    emit_void_eq, state_insts_def, all_blocks_def, FLAT_APPEND,
    inst_ir_vars_def, mk_inst_def, inst_uses_def, operand_vars_def, operand_var_def]
QED

Triviality decimal_internal_return:
  ^decimal_env ce /\ ^decimal_optional_operand v /\ ^decimal_operand rpc /\
  ^decimal_optional_operand buf ==>
  ^decimal_unit_action (\_. T) (compile_internal_return ce v rpc nreturns ty sty tys buf)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_internal_return_def] >>
  decimal_statement_actions_tac (decimal_store_memory :: CONJUNCTS decimal_statement_loads) >>
  decimal_env_tac
QED

Triviality decimal_return_from_env:
  ^decimal_env ce /\ ^decimal_operand v /\ ^decimal_operand rpc ==>
  ^decimal_unit_action (\_. T) (compile_internal_return_from_env ce ty sty v rpc)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_internal_return_from_env_def, comp_ignore_bind_def] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_return_unlock) >>
  decimal_actions_with_tac
    [decimal_bind_with_post_tac (fn (action, kind) =>
      if kind = ``:operand option`` then decimal_optional_operand
      else decimal_statement_post (action, kind)), CHANGED_TAC decimal_case_tac]
    [decimal_internal_return] >>
  decimal_env_tac
QED

Triviality decimal_reason_message:
  ^decimal_env ce ==> ^decimal_value_action ^decimal_value (compile_reason_message ce e)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Cases_on `e` >>
  PURE_REWRITE_TAC [compile_reason_message_def] >>
  TRY (qmatch_goalsub_rename_tac `compile_reason_message _ (Literal lty lit)` >>
       Cases_on `lty` >> TRY (Cases_on `b:base_type`) >> Cases_on `lit` >>
       PURE_REWRITE_TAC [compile_reason_message_def]) >>
  decimal_statement_actions_tac [decimal_bytelike_literal] >>
  simp[base_ptr_def, vyper_value_case_def] >> decimal_env_tac >>
  MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_bytelike_literal)
QED

Triviality decimal_revert_with_reason:
  ^decimal_env ce /\ ^decimal_value vv ==>
  ^decimal_unit_action (\_. T) (compile_revert_with_reason ce vv ty mem_size)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_revert_with_reason_def] >>
  decimal_statement_actions_tac [] >>
  decimal_env_tac
QED

Triviality decimal_tuple_store_all:
  !ce tys targets vals. ^decimal_env ce /\ EVERY ^decimal_operand vals ==>
    ^decimal_unit_action (\_. T) (compile_tuple_store_all ce tys targets vals)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ho_match_mp_tac compile_tuple_store_all_ind >>
  rpt conj_tac >> decimal_intro_action >>
  PURE_ONCE_REWRITE_TAC [compile_tuple_store_all_def] >>
  fs[EVERY_DEF] >>
  decimal_recursive_statement_tac [decimal_assign_value, decimal_store_at_loc]
QED

Triviality decimal_tuple_assignment:
  ^decimal_env ce /\ ^decimal_operand src ==>
  ^decimal_unit_action (\_. T) (compile_tuple_unpack ce ty stage targets src)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_tuple_unpack_def] >>
  decimal_statement_actions_tac [cj 2 decimal_statement_loads, decimal_tuple_store_all] >>
  decimal_env_tac
QED

Triviality decimal_stmt_tuple:
  ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Assign (TupleTarget targets) e))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_statement_actions_tac [decimal_tuple_assignment] >>
  decimal_env_tac
QED

Triviality decimal_stmt_if:
  ^decimal_env ce /\
  ^decimal_unit_action (\_. T) (compile_stmts ce lc ty yes) /\
  ^decimal_unit_action (\_. T) (compile_stmts ce lc ty no) ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (If e yes no))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_actions_with_tac
    [first_assum ACCEPT_TAC,
     MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 6 decimal_statement_primitives)),
     decimal_bind_with_post_tac decimal_statement_post]
    [decimal_lower_expr] >> decimal_env_tac >> simp[comp_get_def]
QED

Triviality decimal_declare_local:
  ^decimal_env ce ==> ^decimal_env_action ^decimal_env (declare_local ce id ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> gen_tac >> disch_tac >> conj_tac
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_declare_local_env) >>
      first_assum ACCEPT_TAC) >>
  Cases_on `ce.ce_alloca_locals` >>
  fs[declare_local_def, comp_bind_def, comp_return_def, fresh_var_def,
    state_insts_def, all_blocks_def]
QED

Triviality decimal_stmt_range:
  ^decimal_env ce /\
  (!next exit incr. ^decimal_env next ==>
    ^decimal_unit_action (\_. T) (compile_stmts next (InLoop exit incr) ty loop_body)) ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (For id fty (Range start_e end_e) bound loop_body))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_lower_expr >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_lower_expr >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- (decimal_statement_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_with_post_tac decimal_statement_post
  >- (decimal_step decimal_declare_local >> first_assum ACCEPT_TAC) >>
  decimal_recursive_statement_tac [] >>
  FIRST [
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss []
      (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 6 decimal_statement_primitives))),
    qpat_assum `FLOOKUP body_cenv.ce_vars id = SOME (PtrVar ptr_op bytes)` (fn lookup =>
      FIRST_ASSUM (fn env =>
        ACCEPT_TAC (MATCH_MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_local_pointer)
          (CONJ env lookup)))) ]
QED

val decimal_statement_bodies = ``
  !ce lc ty stmts. ^decimal_env ce ==> ^decimal_unit_action (\_. T) (compile_stmts ce lc ty stmts)``;

val decimal_fixed_region_action = inst [alpha |-> ``:num # buffer``] decimal_action;

Triviality decimal_fixed_region:
  ^decimal_fixed_region_action (\p. ^decimal_buffer (SND p)) (compile_fixed_region_with_id len)
Proof
  simp[compile_fixed_region_with_id_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, fresh_id_def, fresh_var_def, emit_def, state_insts_def,
    all_blocks_def, FLAT_APPEND] >>
  rpt strip_tac >> irule (BETA_RULE decimal_instruction) >> simp[]
QED

fun decimal_function_post (action, ty) =
  if ty = ``:operand option`` then decimal_optional_operand
  else if ty = ``:compile_env # num`` then ``\(p:compile_env # num). ^decimal_env (FST p)``
  else if ty = ``:num # buffer`` then ``\(p:num # buffer). ^decimal_buffer (SND p)``
  else decimal_statement_post (action, ty);

Triviality decimal_guarded_body:
  ^decimal_statement_bodies /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_guarded_body ce nr key tr vw stmts ret_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_guarded_body_def, comp_ignore_bind_def] >>
  decimal_bind_tac
  >- (IF_CASES_TAC >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 1 decimal_entry_actions)) >>
      simp[comp_return_def]) >>
  decimal_bind_tac
  >- (first_assum (fn th => match_mp_tac (SPEC_ALL th)) >> first_assum ACCEPT_TAC) >>
  decimal_bind_with_post_tac decimal_function_post >- simp[comp_get_def] >>
  IF_CASES_TAC >- simp[comp_return_def] >>
  decimal_bind_tac
  >- (IF_CASES_TAC
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 3 decimal_statement_primitives)) >>
      simp[comp_return_def]) >>
  Cases_on `ret_ty` >>
  simp_tac bool_ss [optionTheory.option_case_def] >>
  decimal_actions_tac []
QED

Triviality decimal_internal_env:
  ^decimal_env ce /\ ^decimal_env params /\ ^decimal_optional_operand ret_buf /\
  ^decimal_operand ret_pc /\ ^decimal_optional_operand imm ==>
  ^decimal_env (params with
    <| ce_return_buf := (case (ret_buf, ce.ce_return_buf) of
           (SOME param, SOME (MemLoc _ sz)) => SOME (PtrVar param sz)
         | _ => ce.ce_return_buf);
       ce_return_pc := SOME (PtrVar ret_pc 0);
       ce_imm_alloca := imm; ce_alloca_locals := T |>)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  Cases_on `ret_buf` >> Cases_on `ce.ce_return_buf` >>
  TRY (rename1 `ce.ce_return_buf = SOME loc` >> Cases_on `loc`) >>
  simp[compile_env_accfupds] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Triviality decimal_internal_function:
  ^decimal_statement_bodies /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T)
    (compile_internal_function ce params has_buf nr key tr vw ctor imm_len stmts ret_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_internal_function_def, comp_ignore_bind_def] >>
  decimal_bind_with_post_tac decimal_function_post
  >- (IF_CASES_TAC
      >- (simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
          MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fixed_region)) >>
      simp[comp_return_def]) >>
  decimal_bind_with_post_tac decimal_function_post
  >- (IF_CASES_TAC
      >- (simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
          MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) []
            (CONV_RULE (REDEPTH_CONV BETA_CONV)
              (Q.INST [`ops` |-> `[Lit 0w]`] decimal_emit_op)))) >>
      simp[comp_return_def]) >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_with_post_tac decimal_function_post
  >- (decimal_step decimal_prologue_args >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
  PURE_REWRITE_TAC [fragFuelTheory.comp_bind_return] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac
  >- (Cases_on `ret_ty` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >>
      decimal_actions_tac []) >>
  decimal_bind_tac
  >- (IF_CASES_TAC
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 1 decimal_entry_actions)) >>
      simp[comp_return_def]) >>
  decimal_bind_tac
  >- (first_assum (fn th => match_mp_tac (SPEC_ALL th)) >>
      simp_tac bool_ss [compile_env_fupdcanon] >>
      match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_internal_env) >>
      REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  decimal_bind_with_post_tac decimal_function_post >- simp[comp_get_def] >>
  decimal_bind_tac
  >- (IF_CASES_TAC >- simp[comp_return_def] >>
      decimal_bind_tac
      >- (IF_CASES_TAC
          >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 3 decimal_statement_primitives)) >>
          simp[comp_return_def]) >>
      Cases_on `ret_ty` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >>
      decimal_actions_tac [] >> decimal_env_tac) >>
  simp[comp_return_def]
QED

Triviality decimal_internal_bodies:
  ^decimal_statement_bodies ==>
  !ps. EVERY ^decimal_internal_package ps ==>
    ^decimal_unit_action (\_. T) (compile_internal_fn_bodies ps)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Induct
  >- simp[compile_internal_fn_bodies_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >>
  simp_tac bool_ss [EVERY_DEF, pairTheory.FST, pairTheory.SND] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_internal_fn_bodies_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
  decimal_bind_tac
  >- (match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_internal_function) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL (SIMP_RULE bool_ss [] ih))) >> first_assum ACCEPT_TAC
QED

Triviality decimal_fallback_body:
  ^decimal_statement_bodies /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_fallback_body ce payable nr key tr vw stmts ret_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_fallback_body_def, comp_ignore_bind_def] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_guarded_body) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

val decimal_abi_decoders = ``
  !dst src hi adj opc info. ^decimal_operand dst /\ ^decimal_operand src /\
    ^decimal_operand hi /\ ^decimal_operand adj ==>
    ^decimal_unit_action (\_. T) (compile_abi_decode_to_buf dst src opc adj hi info)``;

Triviality decimal_register_abi_arg:
  ^decimal_abi_decoders /\ ^decimal_env ce /\ ^decimal_operand hi ==>
  ^decimal_env_action ^decimal_env
    (compile_register_abi_arg ce name prim dyn info mem_sz off opc hi adj)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  PURE_REWRITE_TAC [compile_register_abi_arg_def, comp_ignore_bind_def, LET_THM] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
  decimal_bind_tac
  >- (IF_CASES_TAC >- (decimal_bind_tac
        >- (decimal_step decimal_emit_op >> simp[] >> first_assum ACCEPT_TAC) >>
      decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[] >> first_assum ACCEPT_TAC) >>
      decimal_bind_tac >- (decimal_step (cj 3 decimal_entry_actions) >> simp[] >> first_assum ACCEPT_TAC) >>
      simp[comp_return_def]) >>
      simp[comp_return_def]) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
  decimal_bind_tac
  >- (first_assum (fn rule => match_mp_tac (SPEC_ALL rule)) >>
      simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [comp_return_def] >>
  rpt strip_tac >> fs[FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

Triviality decimal_register_args:
  ^decimal_abi_decoders ==>
  ((!args ce off. ^decimal_env ce ==> ^decimal_env_action ^decimal_env
    (compile_register_positional_args ce args off)) /\
   (!args ce off data_size. ^decimal_env ce ==> ^decimal_env_action ^decimal_env
    (compile_register_constructor_args ce args off data_size)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> conj_tac >> Induct >>
  TRY (FIRST [qmatch_goalsub_rename_tac `compile_register_positional_args _ [] _`,
              qmatch_goalsub_rename_tac `compile_register_constructor_args _ [] _ _`] >>
       simp[compile_register_positional_args_def, compile_register_constructor_args_def,
         comp_return_def] >> rpt strip_tac >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_register_positional_args_def,
    compile_register_constructor_args_def] >>
  Cases_on `FLOOKUP ce.ce_vars h0` >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  TRY (qmatch_goalsub_rename_tac `var_location_memory_size loc` >>
       Cases_on `var_location_memory_size loc` >>
       PURE_REWRITE_TAC [optionTheory.option_case_def] >> REPEAT (CHANGED_TAC BETA_TAC)) >>
  W (fn (_, goal) =>
    if same_const (fst (strip_comb (action_of_goal goal))) ``comp_bind`` then
      (decimal_bind_with_post_tac decimal_function_post
       >- (decimal_step decimal_register_abi_arg >>
           conj_tac >- first_assum ACCEPT_TAC >>
           conj_tac >- first_assum ACCEPT_TAC >>
           simp_tac (srw_ss()) []))
    else ALL_TAC) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> first_assum ACCEPT_TAC
QED

Triviality decimal_external_function:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T)
    (compile_external_function_body ce pos_args nr key tr vw stmts ret_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  PURE_REWRITE_TAC [compile_external_function_body_def] >>
  decimal_bind_with_post_tac decimal_function_post
  >- (first_assum (fn abi =>
        match_mp_tac (SPEC_ALL (CONJUNCT1
          (MATCH_MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_register_args) abi)))) >>
      first_assum ACCEPT_TAC) >>
  match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_guarded_body) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decimal_generate_deploy:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies ==> ^decimal_deploy_generator
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  Cases >> rpt gen_tac >> PURE_REWRITE_TAC [IMP_CLAUSES, AND_CLAUSES] >> strip_tac >>
  PURE_REWRITE_TAC [compile_generate_deploy_def, COND_CLAUSES, comp_ignore_bind_def]
  >~ [`compile_simple_deploy _ _`]
  >- (decimal_bind_tac
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 5 decimal_entry_actions)) >>
      simp[comp_return_def]) >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac
  >- (IF_CASES_TAC
      >- (simp[comp_bind_def, comp_return_def, pairTheory.UNCURRY] >>
          MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fixed_region)) >>
      simp[comp_return_def]) >>
  decimal_bind_with_post_tac decimal_function_post
  >- (first_assum (fn abi =>
        match_mp_tac (SPEC_ALL (CONJUNCT2
          (MATCH_MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_register_args) abi)))) >>
      simp_tac (srw_ss()) [compile_env_accfupds] >>
      REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac) >>
      disch_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY_DEF] >>
  decimal_bind_tac
  >- (IF_CASES_TAC
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 1 decimal_entry_actions)) >>
      simp[comp_return_def]) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_label) >>
  decimal_bind_tac
  >- (first_assum (fn th => match_mp_tac (SPEC_ALL th)) >>
      simp_tac bool_ss [compile_env_accfupds] >> first_assum ACCEPT_TAC) >>
  decimal_bind_with_post_tac decimal_function_post >- simp[comp_get_def] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
  decimal_bind_tac
  >- (IF_CASES_TAC
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 3 decimal_statement_primitives)) >>
      simp[comp_return_def]) >>
  decimal_bind_tac >- (decimal_step (cj 4 decimal_entry_actions) >> first_assum ACCEPT_TAC) >>
  first_assum (fn stmt_rule =>
    match_mp_tac (SPEC_ALL (SIMP_RULE bool_ss []
      (MATCH_MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_internal_bodies) stmt_rule)))) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_selector_case:
  ^decimal_operand meth /\ ^decimal_unit_action (\_. T) action ==>
  ^decimal_unit_action (\_. T) (compile_selector_case meth sel label action)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_selector_case_def] >>
  decimal_actions_with_tac [first_assum ACCEPT_TAC] []
QED

Triviality decimal_external_fn_body:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\ ^decimal_env (FST p) ==>
  ^decimal_unit_action (\_. T) (compile_external_fn_body p)
Proof
  PairCases_on `p` >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  PURE_REWRITE_TAC [compile_external_fn_body_def, comp_ignore_bind_def] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 2 decimal_entry_actions)) >>
  decimal_step decimal_external_function >>
  RULE_ASSUM_TAC (REWRITE_RULE [pairTheory.FST]) >>
  REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac) >> simp_tac bool_ss [] >> first_assum ACCEPT_TAC
QED

Triviality decimal_external_bodies:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies ==>
  !ps. EVERY ^decimal_external_package ps ==>
    ^decimal_unit_action (\_. T) (compile_external_fn_bodies ps)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >> Induct
  >- simp[compile_external_fn_bodies_def, comp_return_def] >>
  gen_tac >> Cases_on `h` >>
  simp_tac bool_ss [EVERY_DEF, pairTheory.FST, pairTheory.SND] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_external_fn_bodies_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
  decimal_bind_tac
  >- (decimal_step decimal_external_fn_body >>
      REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac) >> simp_tac bool_ss [] >> first_assum ACCEPT_TAC) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL (SIMP_RULE bool_ss [] ih))) >> first_assum ACCEPT_TAC
QED

Triviality decimal_linear_checks:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\ EVERY ^decimal_external_package ps ==>
  !sels meth. ^decimal_operand meth ==>
    ^decimal_unit_action (\_. T) (compile_linear_fn_checks meth sels ps)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  Induct >- simp[compile_linear_fn_checks_def, comp_return_def] >>
  gen_tac >> Cases_on `h` >> gen_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_linear_fn_checks_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  decimal_bind_tac
  >- (Cases_on `ALOOKUP ps r` >> simp_tac (srw_ss()) [comp_return_def] >>
      match_mp_tac (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_selector_case)) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      match_mp_tac (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_external_fn_body)) >>
      ntac 2 (conj_tac >- (first_assum (ACCEPT_TAC o SIMP_RULE bool_ss []))) >>
      imp_res_tac alistTheory.ALOOKUP_MEM >>
      qpat_assum `EVERY _ ps` (mp_tac o Q.SPEC `(r,x)` o REWRITE_RULE [EVERY_MEM]) >>
      simp_tac (srw_ss()) [] >> disch_then match_mp_tac >> first_assum ACCEPT_TAC) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> first_assum ACCEPT_TAC
QED

Triviality decimal_fallback:
  ^decimal_statement_bodies /\ ^decimal_fallback_package fb ==>
  ^decimal_unit_action (\_. T)
    (case fb of NONE => compile_empty_revert
     | SOME (ce,pay,nr,key,tr,vw,stmts,ret_ty) => compile_fallback_body ce pay nr key tr vw stmts ret_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Cases_on `fb`
  >- (PURE_REWRITE_TAC [optionTheory.OPTION_ALL_def, optionTheory.option_case_def, AND_CLAUSES] >>
      disch_tac >>
      MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
        (cj 5 decimal_statement_primitives)))) >>
  PairCases_on `x` >> simp_tac (srw_ss()) [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
    decimal_fallback_body))
QED

Triviality decimal_selector_tables:
  (!rows meth. ^decimal_operand meth ==>
     ^decimal_unit_action (\_. T) (compile_selector_checks meth rows)) /\
  (!rows meth fall. ^decimal_operand meth ==>
     ^decimal_unit_action (\_. T) (compile_sparse_bucket_search meth rows fall))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac >> Induct
  >- simp[compile_selector_checks_def, comp_return_def]
  >- (gen_tac >> PairCases_on `h` >> gen_tac >> disch_tac >>
      PURE_ONCE_REWRITE_TAC [compile_selector_checks_def] >>
      PURE_REWRITE_TAC [comp_ignore_bind_def] >>
      decimal_bind_tac
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_label) >>
      decimal_bind_tac
      >- (decimal_step decimal_selector_case >>
          conj_tac >- first_assum ACCEPT_TAC >>
          decimal_actions_tac []) >>
      first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> disch_tac >>
      PURE_ONCE_REWRITE_TAC [compile_sparse_bucket_search_def] >> decimal_actions_tac []) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_sparse_bucket_search_def] >>
  decimal_actions_with_tac [first_assum (fn ih => match_mp_tac (SPEC_ALL ih))] [] >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_bucket_blocks:
  !m labels buckets fall. ^decimal_operand m ==>
    ^decimal_unit_action (\_. T) (create_bucket_blocks m labels buckets fall)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> ho_match_mp_tac create_bucket_blocks_ind >>
  rpt conj_tac >> decimal_intro_action >>
  PURE_ONCE_REWRITE_TAC [create_bucket_blocks_def] >>
  decimal_actions_with_tac [first_assum (fn ih => match_mp_tac (SPEC_ALL ih))]
    (CONJUNCTS decimal_selector_tables) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_fold_actions:
  (!x acc. ^decimal_unit_action (\_. T) acc ==> ^decimal_unit_action (\_. T) (f acc x)) /\
  ^decimal_unit_action (\_. T) start ==>
  ^decimal_unit_action (\_. T) (FOLDL f start xs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  (`!xs start. ^decimal_unit_action (\_. T) start ==> ^decimal_unit_action (\_. T) (FOLDL f start xs)` suffices_by
  (REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
      first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> first_assum ACCEPT_TAC)) >>
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp_tac bool_ss [FOLDL] >>
  gen_tac >> gen_tac >> disch_tac >> PURE_ONCE_REWRITE_TAC [FOLDL] >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >>
  first_assum (fn step => match_mp_tac (SPEC_ALL step)) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_dense_data:
  !buckets bytes info. ^decimal_unit_action (\_. T) (emit_dense_data_sections buckets bytes info)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp[emit_dense_data_sections_def, comp_return_def] >>
  ntac 3 gen_tac >> PURE_ONCE_REWRITE_TAC [emit_dense_data_sections_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 1 decimal_data_edits)) >>
  decimal_bind_tac
  >- (ho_match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fold_actions) >>
      conj_tac >- (ntac 2 gen_tac >> BETA_TAC >> disch_tac >>
        qmatch_goalsub_rename_tac `info mid` >>
        qabbrev_tac `entry = info mid` >> PairCases_on `entry` >>
        CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
        decimal_bind_tac >- first_assum ACCEPT_TAC >>
        ntac 2 (decimal_bind_tac >-
          MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 2 decimal_data_edits))) >>
        MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 2 decimal_data_edits))) >>
      simp[comp_return_def]) >>
  first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)
QED

Triviality decimal_sparse_dispatch:
  ^decimal_unit_action (\_. T) (compile_selector_dispatch_sparse sels n fall)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  PURE_REWRITE_TAC [compile_selector_dispatch_sparse_def, LET_THM, comp_ignore_bind_def] >>
  decimal_actions_with_tac
    [first_assum ACCEPT_TAC,
     ho_match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fold_actions)]
    (CONJUNCTS decimal_selector_tables @ [decimal_bucket_blocks] @ CONJUNCTS decimal_data_edits) >>
  TRY (ntac 2 gen_tac >> BETA_TAC >> disch_tac >>
       decimal_actions_with_tac [first_assum ACCEPT_TAC] (CONJUNCTS decimal_data_edits)) >>
  FIRST [
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
      (cj 1 decimal_data_edits))),
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
      (cj 2 decimal_data_edits))),
    simp_tac (srw_ss()) [EVERY_MAP]]
QED

Triviality decimal_dense_dispatch:
  ^decimal_unit_action (\_. T)
    (compile_selector_dispatch_dense sels n sz buckets info entries fall)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  PURE_REWRITE_TAC [compile_selector_dispatch_dense_def, LET_THM, comp_ignore_bind_def] >>
  decimal_actions_with_tac
    [first_assum ACCEPT_TAC,
     ho_match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fold_actions)]
    (decimal_dense_data :: CONJUNCTS decimal_data_edits) >>
  TRY (ntac 2 gen_tac >> BETA_TAC >> disch_tac >>
       decimal_actions_with_tac [first_assum ACCEPT_TAC] (CONJUNCTS decimal_data_edits)) >>
  FIRST [
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
      (cj 1 decimal_data_edits))),
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
      (cj 2 decimal_data_edits))),
    MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
      decimal_dense_data)),
    simp_tac (srw_ss()) [EVERY_MAP]]
QED

fun decimal_specialize_package n rule =
  PURE_REWRITE_RULE [AND_IMP_INTRO]
    (DISCH_ALL (funpow n (#2 o SPEC_VAR) (UNDISCH (CONV_RULE (REDEPTH_CONV BETA_CONV) rule))));

Triviality decimal_generate_runtime:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\
  EVERY ^decimal_external_package ext /\ EVERY ^decimal_internal_package internal /\
  ^decimal_fallback_package fallback ==>
  ^decimal_unit_action (\_. T)
    (compile_generate_runtime sels ext internal fallback dispatch buckets bytes dense info)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_generate_runtime_def, LET_THM, comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC (BETA_TAC ORELSE PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM])) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_label) >>
  decimal_bind_tac
  >- (Cases_on `dispatch` >>
      PURE_REWRITE_TAC [venomPolicyTypesTheory.dispatch_strategy_case_def] >>
      REPEAT (CHANGED_TAC BETA_TAC)
      >~ [`compile_linear_dispatch_prefix _`]
      >- (decimal_bind_tac
          >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 6 decimal_entry_actions)) >>
          decimal_bind_tac >- (ho_match_mp_tac (decimal_specialize_package 2 decimal_linear_checks) >>
            REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
          decimal_actions_tac []) >>
      decimal_bind_tac >>
      FIRST [MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_sparse_dispatch),
             MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_dense_dispatch),
             ho_match_mp_tac (decimal_specialize_package 1 decimal_external_bodies) >>
             REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)]) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
  decimal_bind_tac
  >- (decimal_step decimal_fallback >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- (ho_match_mp_tac (decimal_specialize_package 1 decimal_internal_bodies) >> conj_tac >> first_assum ACCEPT_TAC) >>
  simp[comp_return_def]
QED

val decimal_kwarg_vars = ``\xs:(string # operand # type # expr) list.
  EVERY (\(name,opnd,ty,e). ^decimal_operand opnd) xs``;
val decimal_kwarg_action = inst [alpha |-> ``:(string # operand # type # expr) list ``] decimal_action;

Triviality decimal_create_kwargs:
  !specs ce. ^decimal_kwarg_action ^decimal_kwarg_vars (compile_create_kwarg_allocas ce specs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp[compile_create_kwarg_allocas_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  PURE_ONCE_REWRITE_TAC [compile_create_kwarg_allocas_def] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
  decimal_bind_with_post_tac (fn _ => decimal_kwarg_vars)
  >- first_assum (MATCH_ACCEPT_TAC o SPEC_ALL) >>
  simp_tac (srw_ss()) [comp_return_def] >>
  gen_tac >> disch_tac >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decimal_register_kwargs:
  !args ce. ^decimal_kwarg_vars args /\ ^decimal_env ce ==>
    ^decimal_env (compile_register_kwarg_vars ce args)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- (PURE_REWRITE_TAC [compile_register_kwarg_vars_def, EVERY_DEF, AND_CLAUSES] >>
      gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  simp_tac bool_ss [EVERY_DEF, compile_register_kwarg_vars_def] >>
  CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
  strip_tac >> first_x_assum match_mp_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  simp_tac (srw_ss()) [FLOOKUP_UPDATE, AllCaseEqs()] >>
  rpt strip_tac >> fs[] >> metis_tac[]
QED

Triviality decimal_init_kwargs:
  ^decimal_abi_decoders ==>
  !args ce off k hi. ^decimal_kwarg_vars args /\ ^decimal_env ce ==>
    ^decimal_unit_action (\_. T) (compile_init_kwargs ce args off k hi)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Induct
  >- simp[compile_init_kwargs_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> ntac 4 gen_tac >>
  simp_tac bool_ss [EVERY_DEF] >> CONV_TAC (DEPTH_CONV pairLib.GEN_BETA_CONV) >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_init_kwargs_def] >>
  PURE_REWRITE_TAC [comp_ignore_bind_def, LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  IF_CASES_TAC
  >- (decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[]) >>
      decimal_bind_tac
      >- (IF_CASES_TAC
          >- (decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[] >> first_assum ACCEPT_TAC) >>
              decimal_bind_tac >- (decimal_step decimal_emit_op >> simp[] >> first_assum ACCEPT_TAC) >>
              decimal_bind_tac >- (decimal_step (cj 3 decimal_entry_actions) >> simp[] >> first_assum ACCEPT_TAC) >>
              simp_tac (srw_ss()) [comp_return_def] >> gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
          simp_tac (srw_ss()) [comp_return_def] >> gen_tac >> disch_tac >> first_assum ACCEPT_TAC) >>
      decimal_bind_tac
      >- (first_assum (fn rule => match_mp_tac (SPEC_ALL rule)) >>
          simp_tac (srw_ss()) [] >> conj_tac >> first_assum ACCEPT_TAC) >>
      first_assum (fn ih => match_mp_tac (SIMP_RULE bool_ss [] (SPEC_ALL ih))) >>
      REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  decimal_bind_tac >- (decimal_step decimal_lower_expr >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >-
    (decimal_actions_tac [decimal_bytestring_copy, cj 1 decimal_typed_memory] >>
     decimal_env_tac) >>
  first_assum (fn ih => match_mp_tac (SIMP_RULE bool_ss [] (SPEC_ALL ih))) >>
  REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)
QED

Triviality decimal_common_body:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\
  ^decimal_env ce /\ ^decimal_kwarg_vars vars ==>
  ^decimal_unit_action (\_. T)
    (compile_common_function_body ce args vars nr key tr vw stmts ret_ty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) >>
  PURE_REWRITE_TAC [compile_common_function_body_def, LET_THM] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_with_post_tac decimal_function_post
  >- (first_assum (fn abi =>
        match_mp_tac (SPEC_ALL (CONJUNCT1
          (MATCH_MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_register_args) abi)))) >>
      match_mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_register_kwargs) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_step decimal_guarded_body >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality decimal_group_entries:
  ^decimal_abi_decoders ==>
  !entries meth common vars off.
    ^decimal_operand meth /\ ^decimal_env common.ec_env /\ ^decimal_kwarg_vars vars ==>
    ^decimal_unit_action (\_. T) (compile_group_entries meth entries common vars off)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >> Induct
  >- simp[compile_group_entries_def, comp_return_def] >>
  gen_tac >> PairCases_on `h` >> ntac 4 gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  PURE_ONCE_REWRITE_TAC [compile_group_entries_def] >>
  PURE_REWRITE_TAC [compile_entry_point_kwargs_def, comp_ignore_bind_def] >>
  decimal_bind_tac
  >- (decimal_step decimal_selector_case >>
      conj_tac >- first_assum ACCEPT_TAC >>
      decimal_bind_tac
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 2 decimal_entry_actions)) >>
      decimal_bind_tac
      >- (ho_match_mp_tac (decimal_specialize_package 5 decimal_init_kwargs) >>
          REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
      decimal_actions_tac []) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >>
  REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)
QED

val decimal_job = ``\job.
  case job of ExternalLegacyJob package => ^decimal_external_package package
            | ExternalCommonJob common vars => ^decimal_env common.ec_env /\ ^decimal_kwarg_vars vars ``;
val decimal_jobs = ``EVERY ^decimal_job ``;
val decimal_job_action = inst [alpha |-> ``:external_job list ``] decimal_action;
val decimal_job_post = fn _ => decimal_jobs;

Triviality decimal_external_groups:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies ==>
  !groups meth. EVERY ^decimal_group_package groups /\ ^decimal_operand meth ==>
    ^decimal_job_action ^decimal_jobs (compile_external_groups meth groups)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >> Induct
  >- simp[compile_external_groups_def, comp_return_def] >>
  gen_tac >> namedCases_on `h` ["selector package", "common entries specs off"]
  >- (PairCases_on `selector` >> Cases_on `package` >> gen_tac >>
      PURE_REWRITE_TAC [EVERY_DEF, external_group_case_def, compile_external_groups_def,
        pairTheory.SND, pairTheory.FST, comp_ignore_bind_def] >>
      REPEAT (CHANGED_TAC BETA_TAC ORELSE
        CHANGED_TAC (PURE_REWRITE_TAC [external_group_case_def, pairTheory.FST, pairTheory.SND])) >>
      disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) >>
      decimal_bind_with_post_tac decimal_job_post
      >- (decimal_step decimal_selector_case >>
          conj_tac >- first_assum ACCEPT_TAC >>
          decimal_step decimal_external_fn_body >>
          REPEAT (FIRST [first_assum ACCEPT_TAC, conj_tac,
            first_assum (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS th)))])) >>
      first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >>
  PURE_REWRITE_TAC [EVERY_DEF, external_group_case_def, compile_external_groups_def,
    comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC ORELSE CHANGED_TAC (PURE_REWRITE_TAC [external_group_case_def])) >>
  disch_then (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC) >>
  decimal_bind_with_post_tac (fn _ => decimal_kwarg_vars)
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_create_kwargs) >>
  decimal_bind_with_post_tac decimal_job_post
  >- (ho_match_mp_tac (decimal_specialize_package 5 decimal_group_entries) >>
      REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  decimal_bind_with_post_tac decimal_job_post
  >- (first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [comp_return_def, pairTheory.FST, pairTheory.SND, EVERY_DEF,
    external_job_case_def] >>
  REPEAT (CHANGED_TAC BETA_TAC ORELSE CHANGED_TAC (PURE_REWRITE_TAC [external_job_case_def])) >>
  gen_tac >> disch_tac >> REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)
QED

Triviality decimal_external_jobs:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies ==>
  !jobs. ^decimal_jobs jobs ==>
    ^decimal_unit_action (\_. T) (compile_external_jobs jobs)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >> Induct
  >- simp[compile_external_jobs_def, comp_return_def] >>
  gen_tac >> Cases_on `h` >>
  PURE_REWRITE_TAC [EVERY_DEF, external_job_case_def, compile_external_jobs_def,
    comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC ORELSE CHANGED_TAC (PURE_REWRITE_TAC [external_job_case_def])) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
  >- (decimal_bind_tac
      >- (ho_match_mp_tac (decimal_specialize_package 1 decimal_external_bodies) >>
          PURE_REWRITE_TAC [EVERY_DEF] >> REPEAT (CHANGED_TAC BETA_TAC) >>
          REPEAT (first_assum ACCEPT_TAC ORELSE ACCEPT_TAC TRUTH ORELSE conj_tac)) >>
      first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >>
      first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
  decimal_bind_tac
  >- (decimal_step decimal_common_body >>
      REPEAT (FIRST [first_assum ACCEPT_TAC, first_assum (ACCEPT_TAC o CONJUNCT1),
        first_assum (ACCEPT_TAC o CONJUNCT2), conj_tac])) >>
  first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_generate_grouped_runtime:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\
  EVERY ^decimal_group_package groups /\ EVERY ^decimal_internal_package internal /\
  ^decimal_fallback_package fallback ==>
  ^decimal_unit_action (\_. T) (compile_generate_grouped_runtime groups internal fallback)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_generate_grouped_runtime_def, compile_group_dispatch_linear_def,
    comp_ignore_bind_def] >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_label) >>
  decimal_bind_with_post_tac decimal_job_post
  >- (decimal_bind_tac
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 6 decimal_entry_actions)) >>
      decimal_bind_with_post_tac decimal_job_post
      >- (ho_match_mp_tac (decimal_specialize_package 2 decimal_external_groups) >>
          REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
      decimal_bind_tac >- decimal_actions_tac [] >>
      PURE_REWRITE_TAC [comp_return_def, pairTheory.FST, pairTheory.SND] >>
      gen_tac >> disch_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- (ho_match_mp_tac (decimal_specialize_package 1 decimal_external_jobs) >>
      REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
  decimal_bind_tac
  >- (decimal_step decimal_fallback >> conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- (ho_match_mp_tac (decimal_specialize_package 1 decimal_internal_bodies) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  simp[comp_return_def]
QED

Theorem decimal_lowered_unit:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp bytecode
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
  EVERY ^decimal_name (unit_ir_vars unit)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  Cases_on `deploy` >> RULE_ASSUM_TAC (PURE_REWRITE_RULE [COND_CLAUSES])
  >- (decimal_step decimal_lowered_deploy_unit >>
      conj_tac >- (decimal_step decimal_generate_deploy >> conj_tac >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  decimal_step decimal_lowered_runtime_unit >>
  conj_tac >- (conj_tac >> rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
    FIRST [decimal_step decimal_generate_runtime, decimal_step decimal_generate_grouped_runtime] >>
    REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_dynarray_append:
  ^decimal_env ce /\ ^decimal_operand dst /\ ^decimal_operand src ==>
  ^decimal_unit_action (\_. T)
    (compile_dynarray_append ce dst src ws sz ety sty cap prim loc)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  PURE_REWRITE_TAC [compile_dynarray_append_def] >>
  decimal_statement_actions_tac
    ([decimal_store_memory, decimal_imm_store_words] @ CONJUNCTS decimal_store_slots) >>
  decimal_env_tac
QED

Triviality decimal_stage_extend:
  ^decimal_operand src ==>
  ^decimal_operand_action ^decimal_operand (stage_extend_source ce src sty ety)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_REWRITE_TAC [stage_extend_source_def, compile_alloc_dynamic_def, compile_copy_memory_dynamic_def] >>
  decimal_statement_actions_tac (CONJUNCTS decimal_typed_memory)
QED

Triviality decimal_extend_array:
  ^decimal_env ce /\ ^decimal_operand dst /\ ^decimal_value src ==>
  ^decimal_unit_action (\_. T) (compile_extend_array ce dst loc ety cap sty src)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `loc` >>
  PURE_REWRITE_TAC [compile_extend_array_def, data_location_case_def, compile_copy_memory_dynamic_def] >>
  decimal_statement_actions_tac
    ([decimal_stage_extend, decimal_word_copy_loop] @ CONJUNCTS decimal_store_slots) >>
  decimal_env_tac
QED

Triviality decimal_iter_elem:
  ^decimal_env ce /\ ^decimal_operand src /\ ^decimal_operand dst ==>
  ^decimal_unit_action (\_. T) (compile_iter_elem_copy ce src dst n loc slots ety sty)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >> Cases_on `loc` >>
  PURE_REWRITE_TAC [compile_iter_elem_copy_def, data_location_case_def,
    compile_slot_to_memory_def, compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  decimal_statement_actions_tac
    [decimal_word_copy_loop, decimal_imm_copy_to_memory, decimal_copy_memory, decimal_store_memory] >>
  decimal_env_tac
QED

Triviality decimal_stmt_append:
  ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Append target e))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_bind_with_post_tac (fn _ => decimal_target_ref)
  >- (decimal_step decimal_target_reference >> conj_tac
      >- first_assum ACCEPT_TAC >>
      MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_expr)) >>
  PairCases_on `ref` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]) >>
  W (fn (_,g) => SUBST1_TAC (SIMP_CONV (srw_ss())
    [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM] (action_of_goal g))) >>
  PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_compile_expr_at >> first_assum ACCEPT_TAC) >>
  decimal_statement_actions_tac [decimal_store_memory, decimal_dynarray_append] >>
  decimal_env_tac
QED

Triviality decimal_stmt_extend:
  ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Extend target e))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_bind_with_post_tac (fn _ => decimal_target_ref)
  >- (decimal_step decimal_target_reference >> conj_tac
      >- first_assum ACCEPT_TAC >>
      MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_expr)) >>
  PairCases_on `ref` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [pairTheory.FST, pairTheory.SND]) >>
  W (fn (_,g) => SUBST1_TAC (SIMP_CONV (srw_ss())
    [pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM] (action_of_goal g))) >>
  decimal_statement_actions_tac [decimal_extend_array] >>
  decimal_env_tac
QED

Triviality decimal_stmt_array_loop:
  ^decimal_env ce /\
  (!next exit incr. ^decimal_env next ==>
    ^decimal_unit_action (\_. T) (compile_stmts next (InLoop exit incr) ty loop_body)) ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (For id fty (Array e) bound loop_body))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_compile_expr_at >> first_assum ACCEPT_TAC) >>
  drule (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_value_projections) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) >>
  decimal_bind_tac >- (PURE_REWRITE_TAC [comp_return_def, pairTheory.FST, pairTheory.SND] >> gen_tac >> disch_tac >>
    conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_bind_with_post_tac (fn _ => ``\(_:data_location). T``) >- simp[comp_return_def] >>
  decimal_bind_tac >- (IF_CASES_TAC >> decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_with_post_tac decimal_statement_post
  >- (decimal_step decimal_declare_local >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac >- (decimal_step decimal_local_alloca >> first_assum ACCEPT_TAC) >>
  decimal_bind_with_post_tac (fn _ => decimal_optional_operand)
  >- (IF_CASES_TAC >> decimal_actions_tac [] >> decimal_env_tac) >>
  ntac 5 (decimal_bind_tac
    >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_label)) >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_name) >>
  decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- (IF_CASES_TAC >> decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- (IF_CASES_TAC >> decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- decimal_actions_tac [] >>
  decimal_bind_with_post_tac decimal_statement_post >- simp[comp_return_def] >>
  ntac 3 (decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac)) >>
  decimal_bind_tac
  >- (decimal_statement_actions_tac [decimal_iter_elem, decimal_store_memory] >>
      decimal_env_tac >>
      TRY (qpat_assum `FLOOKUP body_cenv.ce_vars id = SOME (PtrVar ptr_op bytes)` (fn lookup =>
        FIRST_ASSUM (fn env =>
          ACCEPT_TAC (MATCH_MP (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_local_pointer)
            (CONJ env lookup)))))) >>
  decimal_bind_tac
  >- (first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> first_assum ACCEPT_TAC) >>
  decimal_bind_tac
  >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 6 decimal_statement_primitives)) >>
  decimal_actions_tac [] >> decimal_env_tac
QED

val decimal_statement_binops = ``
  !bop x y ty bl el. ^decimal_operand x /\ ^decimal_operand y ==>
    ^decimal_operand_action ^decimal_operand (compile_binop bop x y ty bl el)``;

val decimal_statement_encode = ``
  !dst src info. ^decimal_operand dst /\ ^decimal_operand src ==>
    ^decimal_operand_action ^decimal_operand (compile_abi_encode_to_buf dst src info)``;

Triviality decimal_stmt_augassign:
  ^decimal_statement_binops /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (AugAssign target_ty bt bop e))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_recursive_statement_tac []
QED

Triviality decimal_stmt_return_none:
  ^decimal_env ce ==> ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Return NONE))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
  decimal_actions_with_tac
    [CHANGED_TAC decimal_case_tac,
     MATCH_ACCEPT_TAC (BETA_RULE decimal_return_unlock),
     MATCH_ACCEPT_TAC (BETA_RULE (cj 3 decimal_statement_primitives))]
    [] >>
  decimal_env_tac >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >>
  TRY (decimal_bind_tac
      >- (IF_CASES_TAC
          >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 3 decimal_statement_primitives)) >>
          simp[comp_return_def]) >>
      decimal_actions_tac []) >>
  TRY (rename1 `ce.ce_return_pc = SOME (PtrVar opnd bytes)` >> Cases_on `opnd` >> fs[]) >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_return_unlock))
QED

Triviality decimal_external_return:
  ^decimal_statement_encode /\ ^decimal_optional_operand v ==>
  ^decimal_unit_action (\_. T) (compile_external_return v prim raw info n nr key tr vw)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_REWRITE_TAC [compile_external_return_def] >>
  decimal_recursive_statement_tac [] >>
  MATCH_ACCEPT_TAC (SIMP_RULE bool_ss []
    (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 3 decimal_statement_primitives)))
QED

Triviality decimal_stmt_return_some:
  ^decimal_statement_encode /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Return (SOME e)))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  decimal_bind_tac >- (decimal_step decimal_lower_expr >> first_assum ACCEPT_TAC) >>
  Cases_on `ce.ce_return_pc` >> PURE_REWRITE_TAC [optionTheory.option_case_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  TRY (Cases_on `x:var_location` >> PURE_REWRITE_TAC [var_location_case_def] >>
       REPEAT (CHANGED_TAC BETA_TAC)) >>
  ALL_TAC >~ [`ce.ce_return_pc = SOME (MemLoc _ _)`] >-
    (decimal_bind_tac >- decimal_actions_tac [] >>
     decimal_step decimal_return_from_env >> ASM_REWRITE_TAC [] >> decimal_env_tac) >>
  ALL_TAC >~ [`ce.ce_return_pc = SOME (PtrVar _ _)`] >-
    (decimal_step decimal_return_from_env >>
     ASM_REWRITE_TAC [] >> decimal_env_tac >>
     rename1 `ce.ce_return_pc = SOME (PtrVar opnd bytes)` >>
     Cases_on `opnd` >> fs[]) >>
  (Cases_on `is_inf_bytestring_type ty` >> PURE_ASM_REWRITE_TAC [COND_CLAUSES]
   >- (Cases_on `ce.ce_raw_return` >> ASM_REWRITE_TAC []
       >- (qabbrev_tac `guard = ce.ce_nonreentrant` >> PairCases_on `guard` >>
           simp[LET_THM] >> decimal_rule_tac [decimal_external_return] >>
           conj_tac >- first_assum ACCEPT_TAC >> simp[]) >>
       PURE_REWRITE_TAC
         [SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def, comp_bind_assoc,
           fragFuelTheory.comp_bind_return] compile_external_inf_return_def,
          compile_alloc_dynamic_def, comp_ignore_bind_def] >>
       decimal_bind_tac
       >- (SIMP_TAC bool_ss [AND_CLAUSES] >>
           MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [AND_CLAUSES]
             (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_return_unlock))) >>
       decimal_actions_tac (cj 2 decimal_abi_encode_rec :: CONJUNCTS decimal_safe_arithmetic))) >>
  PURE_REWRITE_TAC [LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >>
  TRY (W (fn (_,g) =>
      if type_of (action_of_goal g) = ``:compile_state -> operand # compile_state``
      then ALL_TAC else NO_TAC) >>
      IF_CASES_TAC >>
      decimal_statement_actions_tac (CONJUNCTS decimal_typed_memory) >>
      decimal_env_tac) >>
  IF_CASES_TAC >>
  TRY (PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >> REPEAT (CHANGED_TAC BETA_TAC) >>
      decimal_bind_tac
      >- (IF_CASES_TAC
          >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 3 decimal_statement_primitives)) >>
          simp[comp_return_def]) >>
      decimal_bind_tac
      >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
      decimal_bind_tac
      >- (decimal_statement_actions_tac (CONJUNCTS decimal_typed_memory) >> decimal_env_tac) >>
      decimal_step decimal_external_return >>
      simp_tac (srw_ss()) [] >> REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac)) >>
  PURE_REWRITE_TAC [LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_step decimal_external_return >>
  simp_tac (srw_ss()) [] >>
  REPEAT (FIRST [first_assum ACCEPT_TAC, first_assum (ACCEPT_TAC o SIMP_RULE bool_ss []), conj_tac])
QED

val decimal_stmt_value_rows = ``EVERY (\(row:vyper_value # type). ^decimal_value (FST row))``;
val decimal_stmt_values_action = inst [alpha |-> ``:vyper_value list``] decimal_action;
val decimal_stmt_values_post = ``\es (vals:vyper_value list).
  EVERY ^decimal_value vals /\ LENGTH vals = LENGTH (es:expr list)``;

val decimal_statement_args = ``
  !ce es. ^decimal_env ce ==>
    ^decimal_stmt_values_action (^decimal_stmt_values_post es)
      (compile_ext_call_args compile_expr ce [] (MAP (lowered_value_type ce) es) es)``;

val decimal_statement_encode_rows = ``
  !ce dst rows. ^decimal_env ce /\ ^decimal_operand dst /\ ^decimal_stmt_value_rows rows ==>
    ^decimal_operand_action ^decimal_operand (compile_abi_encode_values_to_buf ce dst rows)``;

Triviality decimal_custom_error:
  ^decimal_statement_args /\ ^decimal_statement_encode_rows /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_revert_with_custom_error ce err)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  Cases_on `err` >> rename1 `CustomError id ps kws` >>
  PURE_REWRITE_TAC [compile_revert_with_custom_error_def, LET_THM] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  Cases_on `ce.ce_error_info (nsid_to_string id)` >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >> REPEAT (CHANGED_TAC BETA_TAC)
  >- decimal_actions_tac [] >>
  decimal_bind_with_post_tac (fn _ => ``^decimal_stmt_values_post (custom_error_exprs (CustomError id ps kws))``)
  >- (first_assum (fn rule => match_mp_tac (SPEC_ALL rule)) >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `EVERY _ args /\ _` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  PURE_REWRITE_TAC [comp_ignore_bind_def] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  decimal_bind_tac >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
  decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac) >>
  IF_CASES_TAC >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac
  >- (qpat_assum `!ce dst rows. _ ==> !st. _ ==> _`
        (fn encode => match_mp_tac (SPEC_ALL encode)) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      simp[listTheory.every_zip_fst]) >>
  decimal_actions_tac [] >> decimal_env_tac
QED

Triviality decimal_log_topics:
  !topics. ^decimal_env ce /\ EVERY (^decimal_value o FST) topics ==>
    ^decimal_operand_list_action (EVERY ^decimal_operand) (compile_log_saved_topics ce topics)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> Induct
  >- simp[compile_log_saved_topics_def, comp_return_def] >>
  Cases_on `h` >> PURE_ONCE_REWRITE_TAC [compile_log_saved_topics_def] >>
  simp_tac bool_ss [EVERY_DEF, combinTheory.o_DEF, pairTheory.FST] >>
  REPEAT (CHANGED_TAC BETA_TAC) >> strip_tac >>
  decimal_recursive_statement_tac [] >>
  simp_tac bool_ss [combinTheory.o_DEF] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  first_assum ACCEPT_TAC
QED

Triviality decimal_stmt_log:
  ^decimal_statement_args /\ ^decimal_statement_encode_rows /\ ^decimal_env ce ==>
  ^decimal_unit_action (\_. T) (compile_stmt ce lc ty (Log eid es))
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  PURE_REWRITE_TAC [LET_THM] >> REPEAT (CHANGED_TAC BETA_TAC) >>
  Cases_on `ce.ce_event_info (nsid_to_string eid)` >>
  PURE_REWRITE_TAC [optionTheory.option_case_def] >> REPEAT (CHANGED_TAC BETA_TAC)
  >- decimal_actions_tac [] >>
  PairCases_on `x` >>
  W (fn (_,g) => SUBST1_TAC
    (SIMP_CONV (srw_ss()) [pairTheory.UNCURRY, LET_THM] (action_of_goal g))) >>
  decimal_bind_with_post_tac (fn _ => ``^decimal_stmt_values_post es``)
  >- (qpat_assum `!ce es. _ ==> !st. _ ==> _`
        (fn args => match_mp_tac (SPEC_ALL args)) >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `EVERY _ saved /\ _` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  `EVERY (^decimal_value o FST) (ZIP (saved, MAP (lowered_value_type ce) es))` by
    (PURE_REWRITE_TAC [combinTheory.o_DEF] >> REPEAT (CHANGED_TAC BETA_TAC) >>
     `LENGTH (saved:vyper_value list) = LENGTH (MAP (lowered_value_type ce) es)` by
       (PURE_REWRITE_TAC [LENGTH_MAP] >> first_assum ACCEPT_TAC) >>
     qpat_assum `LENGTH saved = LENGTH (MAP _ _)` (fn lengths =>
       PURE_REWRITE_TAC [CONV_RULE (REDEPTH_CONV BETA_CONV)
         (MATCH_MP (Q.ISPECL [`saved:vyper_value list`, `MAP (lowered_value_type ce) es`,
           `^decimal_value`] listTheory.every_zip_fst) lengths)]) >>
     first_assum ACCEPT_TAC) >>
  drule every_split_log_ops >>
  disch_then (qspec_then `x2:bool list`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o CONV_RULE (REDEPTH_CONV BETA_CONV))) >>
  W (fn (_,g) => SUBST1_TAC (SIMP_CONV (srw_ss())
    [comp_bind_return_value, LET_THM] (action_of_goal g))) >>
  decimal_bind_with_post_tac decimal_statement_post
  >- (decimal_step decimal_log_topics >>
      conj_tac >- first_assum ACCEPT_TAC >>
      asm_rewrite_tac []) >>
  IF_CASES_TAC
  >- (decimal_actions_tac [] >> decimal_env_tac) >>
  decimal_bind_tac >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_alloc_buffer) >>
  decimal_bind_tac
  >- (qpat_assum `!ce dst rows. _ ==> !st. _ ==> _`
        (fn encode => match_mp_tac (SPEC_ALL encode)) >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `EVERY _ (SND (split_log_ops _ _))`
        (fn rows => mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
          (PURE_REWRITE_RULE [combinTheory.o_DEF] rows))) >>
      simp_tac bool_ss []) >>
  decimal_actions_tac [] >> decimal_env_tac
QED

Triviality decimal_compile_statements:
  ^decimal_statement_binops /\ ^decimal_statement_encode /\
  ^decimal_statement_args /\ ^decimal_statement_encode_rows ==>
  ((!ce lc ty stmt. ^decimal_env ce ==>
      ^decimal_unit_action (\_. T) (compile_stmt ce lc ty stmt)) /\
   ^decimal_statement_bodies)
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  ho_match_mp_tac compile_stmt_ind >>
  rpt conj_tac >>
  ALL_TAC >~ [`compile_stmts _ _ _ (_::_) _`] >-
    (rpt gen_tac >> disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >> disch_tac >>
     decimal_step decimal_statement_list_cons >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  decimal_intro_action >>
  ALL_TAC >~ [`compile_stmt _ _ _ (AnnAssign _ _ _) _`] >-
    (decimal_step decimal_stmt_annassign >> decimal_env_tac) >>
  PURE_REWRITE_TAC [vyperASTTheory.stmt_distinct, FORALL_SIMP, IMP_CLAUSES] >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assign (BaseTarget _) _) _`] >-
    (decimal_step decimal_stmt_assign >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Assign (TupleTarget _) _) _`] >-
    (decimal_step decimal_stmt_tuple >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (If _ _ _) _`] >-
    (decimal_step decimal_stmt_if >>
     REPEAT (first_assum ACCEPT_TAC ORELSE conj_tac ORELSE
       (first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> decimal_env_tac))) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (For _ _ (Range _ _) _ _) _`] >-
    (decimal_step decimal_stmt_range >> conj_tac >- decimal_env_tac >>
     rpt gen_tac >> disch_tac >>
     qpat_assum `!sg next exit incr. (sg <=> is_signed_type fty) ==> _`
       (qspecl_then [`is_signed_type fty`, `next`, `exit`, `incr`] mp_tac) >>
     simp_tac bool_ss [] >> disch_then match_mp_tac >> first_assum ACCEPT_TAC) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (For _ _ (Array _) _ _) _`] >-
    (decimal_step decimal_stmt_array_loop >> conj_tac >- decimal_env_tac >>
     rpt gen_tac >> disch_tac >>
     first_assum (fn ih =>
       let val (vars, inner) = strip_forall (concl ih)
           val checks = strip_conj (lhand inner)
           fun specialize (eq, choices) =
             choices @ [lhs eq |-> subst choices (rhs eq)]
       in
         if length vars <> 7 then NO_TAC
         else ASSUME_TAC (SIMP_RULE bool_ss []
           (SPECL (map #residue (foldl specialize [] checks)) ih))
       end) >>
     simp_tac bool_ss [] >>
     first_assum (fn ih => match_mp_tac (SPEC_ALL ih)) >> first_assum ACCEPT_TAC) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (AugAssign _ _ _ _) _`] >-
    (decimal_step decimal_stmt_augassign >> conj_tac >- first_assum ACCEPT_TAC >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Return NONE) _`] >-
    (decimal_step decimal_stmt_return_none >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Return (SOME _)) _`] >-
    (decimal_step decimal_stmt_return_some >> conj_tac >- first_assum ACCEPT_TAC >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Append _ _) _`] >-
    (decimal_step decimal_stmt_append >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Extend _ _) _`] >-
    (decimal_step decimal_stmt_extend >> decimal_env_tac) >>
  ALL_TAC >~ [`compile_stmt _ _ _ (Log _ _) _`] >-
    (decimal_step decimal_stmt_log >> conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >> decimal_env_tac) >>
  PURE_ONCE_REWRITE_TAC [compile_stmt_def] >>
  PURE_REWRITE_TAC [LET_THM, comp_ignore_bind_def] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  TRY (decimal_bind_tac >- (decimal_step decimal_lower_expr >> decimal_env_tac) >>
       ntac 2 (decimal_bind_tac
         >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_fresh_label)) >>
       ntac 2 (decimal_bind_tac >- decimal_actions_tac [])) >>
  PURE_REWRITE_TAC [comp_bind_return_value, LET_THM] >>
  REPEAT (CHANGED_TAC BETA_TAC) >>
  ALL_TAC >~ [`SND (compile_revert_with_custom_error _ _ _)`] >-
    (decimal_step decimal_custom_error >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >> decimal_env_tac) >>
  ALL_TAC >~ [`SND (comp_bind (compile_revert_with_custom_error _ _) _ _)`] >-
    (decimal_bind_tac
     >- (decimal_step decimal_custom_error >> conj_tac >- first_assum ACCEPT_TAC >>
         conj_tac >- first_assum ACCEPT_TAC >> decimal_env_tac) >>
     decimal_bind_tac
     >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
     simp_tac bool_ss [comp_return_def, pairTheory.SND]) >>
  ALL_TAC >~ [`SND (comp_bind (compile_reason_message _ _) _ _)`] >-
    (decimal_bind_tac >- (decimal_step decimal_reason_message >> decimal_env_tac) >>
     decimal_bind_tac >- (decimal_step decimal_revert_with_reason >> decimal_env_tac) >>
     decimal_bind_tac
     >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
     simp_tac bool_ss [comp_return_def, pairTheory.SND]) >>
  ALL_TAC >~ [`SND (comp_bind (compile_reason_message _ _) _ _)`] >-
    (decimal_bind_tac >- (decimal_step decimal_reason_message >> decimal_env_tac) >>
     decimal_step decimal_revert_with_reason >>
     decimal_env_tac) >>
  ALL_TAC >~ [`SND (compile_empty_revert _)`] >-
    MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (cj 5 decimal_statement_primitives)) >>
  ALL_TAC >~ [`SND (comp_bind compile_empty_revert _ _)`] >-
    (decimal_bind_tac >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)
      (cj 5 decimal_statement_primitives)) >>
     decimal_bind_tac
     >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block) >>
     simp_tac bool_ss [comp_return_def, pairTheory.SND]) >>
  ALL_TAC >~ [`SND (comp_bind (compile_expr _ _ _) _ _)`] >-
    (decimal_bind_tac >- (decimal_step decimal_compile_expr_at >> decimal_env_tac) >>
     simp_tac bool_ss [comp_return_def, pairTheory.SND]) >>
  TRY (decimal_bind_tac
       >- (decimal_step decimal_emit_inst >> simp_tac bool_ss [EVERY_DEF]) >>
       TRY (decimal_bind_tac
         >- MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_open_block))) >>
  FIRST [decimal_step decimal_emit_inst >>
           simp_tac (srw_ss()) [EVERY_DEF, venomStateTheory.operand_distinct],
         simp_tac bool_ss [comp_return_def, pairTheory.SND]]
QED

Theorem decimal_lowered_unit_preconditions:
  ^decimal_abi_decoders /\ ^decimal_statement_bodies
Proof
  REPEAT (CHANGED_TAC BETA_TAC) >> conj_tac
  >- (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.SPECL [`dst`, `src`, `opc`, `adj`, `hi`, `info`]
        (CONJUNCT1 decimal_abi_decode_rec))) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_statements) >> impl_tac
  >- (conj_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_binop)) >>
      conj_tac >- ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) (CONJUNCT1 (CONJUNCT2 decimal_abi_encode_rec))) >>
      conj_tac >| [
        rpt gen_tac >> disch_tac >>
        mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.INST [`cfn` |-> `compile_expr`, `kw_es` |-> `[]`]
          decimal_ext_call_args)) >>
        impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
           ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_compile_expr)) >>
        disch_then (qspecl_then [`es`, `MAP (lowered_value_type ce) es`] mp_tac) >>
        simp_tac bool_ss [LENGTH_MAP, arithmeticTheory.MIN_IDEM],
        ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV) decimal_abi_encode_values_to_buf)]) >>
  disch_then (ACCEPT_TAC o CONJUNCT2)
QED
