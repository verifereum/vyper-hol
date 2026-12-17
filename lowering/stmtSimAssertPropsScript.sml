(* Actual source-action boundaries for assertions. *)
Theory stmtSimAssertProps
Ancestors
  stmtSimIfProps stmtSimDefs exprSimDefs vyperInterpreter vyperState
  gasContext gasExemptCert stmtSimProps fragGasPath gasCount
  bodyMemoryDefs allocaHistory
  abiBuiltinAllocation fragGasSeqAbort fragGasMode stmtReasonMemory finite_map list
  emitHelperProps compileEnv venomExecSemantics venomExecProofs venomInst
  venomState fragExec loweringPosts stmtLowering exprLowering emitHelper exprLoweringProps
Libs
  monadsyntax

Theorem eval_assert_bind:
  (ak = AssertBare \/ ak = AssertUnreachable) ==>
  eval_stmt cx (Assert e ak) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v. if v = BoolV T then return ()
           else if v = BoolV F then
             raise (AssertException (if ak = AssertBare then "" else "UNREACHABLE"))
           else raise (Error (TypeError "not BoolV")))
Proof
  strip_tac >> gvs[] >> simp[FUN_EQ_THM, Once evaluate_def,
    eval_expr_switch_forced] >> gen_tac >>
  simp[bind_def] >>
  Cases_on `eval_expr cx e x` >> rename1 `_ = (raw,st)` >>
  Cases_on `raw` >> simp[] >>
  rename1 `read_result cx v st` >>
  Cases_on `read_result cx v st` >> rename1 `_ = (forced,sf)` >>
  Cases_on `forced` >> simp[] >> rpt IF_CASES_TAC >> simp[]
QED

Theorem assert_expr_admissible:
  (ak = AssertBare \/ ak = AssertUnreachable) /\
  gas_admissible (eval_stmt cx (Assert e ak)) (stmt_res_ok lctx) es ==>
  gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es
Proof
  strip_tac >> pure_rewrite_tac[gas_admissible_def] >> rpt gen_tac >>
  disch_tac >>
  Cases_on `eval_stmt cx (Assert e ak) (es with gas_obs := gs)` >>
  drule_all gas_admissible_result >> strip_tac >>
  drule_at (Pat `eval_stmt _ _ _ = _`) eval_assert_forced_ok >>
  disch_then (qspec_then `lctx` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >> gvs[bind_def]
QED

Theorem assert_expr_exempt:
  (ak = AssertBare \/ ak = AssertUnreachable) /\
  gas_exempt_cert memory tops (ctx,func)
    (ignore_bind (bind (eval_expr cx e) (read_result cx)) (return ()))
    (es,s0) marks (err,ee) (leaf,fin) ==>
  gas_exempt_cert memory tops (ctx,func)
    (ignore_bind (eval_stmt cx (Assert e ak)) (return ()))
    (es,s0) marks (err,ee) (leaf,fin)
Proof
  strip_tac >> asm_simp_tac (srw_ss()) [eval_assert_bind] >>
  pure_rewrite_tac[ignore_bind_def] >>
  once_rewrite_tac[vyperStateTheory.bind_assoc] >>
  irule gas_exempt_cert_error_value >> simp[]
QED


Theorem assert_abort_code_extends[local]:
  (if ak = AssertBare then compile_empty_revert else emit_inst INVALID [] []) sa = ((),sb) ==>
  cs_extends sa sb
Proof
  IF_CASES_TAC >> simp[]
  >- (simp[compile_empty_revert_def] >>
      `ci_mono sa (SND ((do buf <- compile_alloc_buffer 0;
        emit_inst REVERT [buf.buf_operand; Lit 0w] [] od) sa))` by
        (irule ci_mono_bind >> simp[ci_mono_compile_alloc_buffer, ci_mono_emit_inst]) >>
      strip_tac >> fs[ci_mono_def]) >>
  metis_tac[cs_appends_emit_helpers, cs_appends_def]
QED

Theorem compile_assert_parts:
  (ak = AssertBare \/ ak = AssertUnreachable) /\
  stmt_env cenv lctx ty (Assert e ak) sa = (cenv',sb) ==>
  ?op s1 ok s2 fl s3 s4 s5 s6.
    cenv' = cenv /\
    lower_value compile_expr cenv (BaseT BoolT) e sa = (op,s1) /\
    fresh_label "assert_ok" s1 = (ok,s2) /\
    fresh_label "assert_fail" s2 = (fl,s3) /\
    emit_inst JNZ [op; Label ok; Label fl] [] s3 = ((),s4) /\
    new_block fl s4 = (s4.cs_current_bb,s5) /\
    (if ak = AssertBare then compile_empty_revert else emit_inst INVALID [] []) s5 = ((),s6) /\
    cs_extends s5 s6 /\
    new_block ok s6 = (s6.cs_current_bb,sb)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qabbrev_tac `abort_code = if ak = AssertBare then compile_empty_revert else emit_inst INVALID [] []` >>
  `compile_stmt cenv lctx ty (Assert e ak) =
    do op <- lower_value compile_expr cenv (BaseT BoolT) e;
       ok <- fresh_label "assert_ok";
       fl <- fresh_label "assert_fail";
       emit_inst JNZ [op; Label ok; Label fl] [];
       new_block fl; abort_code; new_block ok; return ()
    od` by
    (qpat_assum `ak = _ \/ _` (DISJ_CASES_THEN SUBST_ALL_TAC) >>
     simp[Once compile_stmt_def, Abbr `abort_code`]) >>
  qpat_x_assum `stmt_env _ _ _ _ _ = _` mp_tac >>
  simp[stmt_env_def, declare_stmt_local_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  Cases_on `lower_value compile_expr cenv (BaseT BoolT) e sa` >>
  rename1 `_ = (op,s1)` >> simp[] >>
  Cases_on `fresh_label "assert_ok" s1` >> rename1 `_ = (ok,s2)` >> simp[] >>
  Cases_on `fresh_label "assert_fail" s2` >> rename1 `_ = (fl,s3)` >> simp[] >>
  Cases_on `emit_inst JNZ [op; Label ok; Label fl] [] s3` >>
  rename1 `_ = (u,s4)` >> simp[] >>
  Cases_on `new_block fl s4` >> rename1 `_ = (v,s5)` >> simp[] >>
  Cases_on `abort_code s5` >> rename1 `abort_code s5 = (u6,s6)` >>
  Cases_on `u6` >>
  simp[] >> Cases_on `new_block ok s6` >> rename1 `_ = (x7,s7)` >>
  simp[] >> strip_tac >> gvs[] >>
  imp_res_tac new_block_props >> gvs[] >>
  qunabbrev_tac `abort_code` >> fs[] >>
  FIRST
    [drule (SIMP_RULE (srw_ss()) [] (Q.INST [`ak` |-> `AssertBare`] assert_abort_code_extends)),
     drule (SIMP_RULE (srw_ss()) [] (Q.INST [`ak` |-> `AssertUnreachable`] assert_abort_code_extends))] >>
  simp[]
QED

(* The instruction a bare or unreachable raise, or a failed assert, ends its
   block with aborts, and its exception, and its gas path. *)
Theorem abort_zero_exit:
  !opc ops msg sa sb s func ctx.
    ((opc = REVERT /\ ops = [Lit 0w; Lit 0w] /\ msg = "") \/
     (opc = INVALID /\ ops = [] /\ msg = "UNREACHABLE")) /\
    emit_inst opc ops [] sa = ((), sb) /\ fn_has_code sa sb func /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted ==>
    ?a t. expr_exit (INR (AssertException msg) : unit + exception)
                    (Abort a t) /\
          gas_path ctx func s 0 (Abort a t)
Proof
  rpt gen_tac >> strip_tac >>
  `?a t. step_inst_base (mk_inst sa.cs_next_id opc ops []) s = Abort a t /\
         expr_exit (INR (AssertException msg) : unit + exception) (Abort a t)` by
    (gvs[expr_exit_def] >> metis_tac[step_revert_zero, step_invalid]) >>
  qexistsl_tac [`a`, `t`] >> simp[] >>
  irule emit_abort_zero_path >> simp[] >>
  qexistsl_tac [`opc`, `ops`, `sa`, `sb`] >> gvs[]
QED

Theorem compile_empty_revert_zero_path:
  compile_empty_revert sa = ((),sb) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted ==>
  ?t. gas_path ctx func s 0 (Abort Revert_abort t)
Proof
  simp[compile_empty_revert_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  rename1 `compile_alloc_buffer 0 sa = (buf,sm)` >>
  drule abi_builtin_alloc_buffer_shape >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emit_op_extends >> strip_tac >>
  qpat_assum `emit_inst REVERT _ [] sm = _`
    (mp_then Any strip_assume_tac emit_inst_extends) >>
  qabbrev_tac `p = STRING #"%" (toString sa.cs_next_var)` >>
  qabbrev_tac `alloc = mk_inst sa.cs_next_id ALLOCA [Lit 0w] [p]` >>
  `sb.cs_current_insts = sa.cs_current_insts ++
     [alloc; mk_inst sm.cs_next_id REVERT [Var p; Lit 0w] []]` by
    simp[Abbr `alloc`, Abbr `p`, APPEND_ASSOC] >>
  `sb.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME alloc` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `?mid off. step_inst_base alloc s = OK mid /\
      eval_operand (Var p) mid = SOME off /\
      mid.vs_current_bb = s.vs_current_bb /\ ~mid.vs_halted` by
    (simp[Abbr `alloc`, step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def,
          exec_alloca_def] >>
     Cases_on `FLOOKUP s.vs_allocas sa.cs_next_id` >>
     simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     rename1 `FLOOKUP s.vs_allocas sa.cs_next_id = SOME region` >>
     PairCases_on `region` >> simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  qabbrev_tac `u = mid with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `t = revert_state (set_returndata [] u)` >>
  `step_inst_base (mk_inst sm.cs_next_id REVERT [Var p; Lit 0w] []) u =
    Abort Revert_abort t` by
    fs[step_revert_eq, Abbr `u`, Abbr `t`, eval_operand_def, lookup_var_def] >>
  `fn_has_code sm sb func` by
    (mp_tac (Q.SPECL [`sa`, `sm`, `sb`, `sb`, `func`] fn_has_code_mid) >>
     simp[cs_extends_refl] >> metis_tac[cs_appends_emit_helpers, cs_appends_def]) >>
  `sm.cs_current_bb = sa.cs_current_bb` by metis_tac[] >>
  `emit_inst REVERT [Var p; Lit 0w] [] sm = ((),sb)` by metis_tac[] >>
  `gas_path ctx func u 0 (Abort Revert_abort t)` by
    (irule emit_abort_zero_path >>
     conj_tac >- simp[Abbr `u`] >>
     qexistsl_tac [`REVERT`, `[Var p; Lit 0w]`, `sm`, `sb`] >>
     simp[Abbr `u`]) >>
  qexists_tac `t` >>
  mp_tac (Q.SPECL [`F`, `ctx`, `func`, `s`, `bb`, `alloc`, `mid`, `0`,
      `Abort Revert_abort t`] gas_marked_path_step) >>
  simp[Abbr `alloc`, mk_inst_def, is_terminator_def, gas_marked_path_def,
       GSYM markerTheory.Abbrev_def, Abbr `u`]
QED

Theorem assert_compiler_code:
  cs_extends sa s1 /\
  fresh_label "assert_ok" s1 = (ok,s2) /\
  fresh_label "assert_fail" s2 = (fl,s3) /\
  emit_inst JNZ [op; Label ok; Label fl] [] s3 = ((),s4) /\
  new_block fl s4 = (x5,s5) /\
  cs_extends s5 s6 /\
  new_block ok s6 = (x7,s7) /\ fn_has_code sa s7 func ==>
  cs_extends s1 s2 /\ cs_extends s2 s3 /\ cs_extends s3 s4 /\
  cs_extends s4 s5 /\ cs_extends s5 s6 /\ cs_extends s6 s7 /\
  fn_has_code sa s1 func /\ fn_has_code s3 s4 func /\
  fn_has_code s5 s6 func /\
  s3.cs_current_bb = s1.cs_current_bb /\
  s3.cs_current_insts = s1.cs_current_insts /\
  s5.cs_current_bb = fl /\ s5.cs_current_insts = [] /\
  s7.cs_current_bb = ok /\ s7.cs_current_insts = []
Proof
  strip_tac >>
  imp_res_tac fresh_label_props >> imp_res_tac new_block_props >>
  `cs_extends s1 s2 /\ cs_extends s2 s3 /\ cs_extends s3 s4 /\
   cs_extends s4 s5 /\ cs_extends s5 s6 /\ cs_extends s6 s7` by
    metis_tac[cs_extends_fresh_label, cs_extends_new_block,
              cs_appends_emit_helpers, cs_appends_def] >>
  simp[] >>
  metis_tac[fn_has_code_split, fn_has_code_mid, cs_extends_trans,
            cs_extends_refl]
QED

Theorem assert_success_post:
  expr_post H ctx func cenv cx e es sa s1 s0 ee (BoolV T) op t /\
  ~t.vs_halted /\ sb.cs_current_insts = [] /\
  stmt_state_rel H ctx func cenv cx es s0 /\ local_ptrs_reserved cenv sa /\
  MAP FDOM ee.scopes = MAP FDOM es.scopes ==>
  stmt_post H ctx func cx lctx cenv cenv sa sb es s0 (INL ()) ee
    (jump_to sb.cs_current_bb t)
Proof
  strip_tac >>
  `alloca_frame cenv es sa s0 cenv ee (jump_to sb.cs_current_bb t)` by
    (irule alloca_frame_same_state >> qexists_tac `t` >>
     simp[jump_to_def] >> drule_all expr_post_alloca_frame >> simp[]) >>
  gvs[expr_post_def, stmt_post_def] >>
  simp[stmt_lands_def, stmt_state_rel_jump_to, block_is_terminated_def,
       cenv_top_ext_refl] >>
  gvs[jump_to_def, lookup_var_def]
QED

Theorem assert_success_post_mem:
  expr_post H ctx func cenv cx e es sa s1 s0 ee (BoolV T) op t /\
  ~t.vs_halted /\ sb.cs_current_insts = [] /\
  sa.cs_next_var <= sb.cs_next_var /\
  return_buf_frame d cenv sa s0 /\ alloca_history func t /\
  s0.vs_alloca_next <= t.vs_alloca_next ==>
  ?cenv''. stmt_lands lctx sb (INL () : unit + exception)
      (jump_to sb.cs_current_bb t) /\
    ~(jump_to sb.cs_current_bb t).vs_halted /\
    (~block_is_terminated sb /\ cenv'' = cenv) /\
    cenv_top_ext cenv cenv'' ee.scopes /\
    stmt_state_rel H ctx func cenv'' cx ee (jump_to sb.cs_current_bb t) /\
    storage_well_formed_on cx ee (FST H) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
      lookup_var x (jump_to sb.cs_current_bb t) = SOME w) /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
      FLOOKUP (jump_to sb.cs_current_bb t).vs_allocas aid = SOME b) /\
    return_buf_frame d cenv'' sb (jump_to sb.cs_current_bb t) /\
    alloca_history func (jump_to sb.cs_current_bb t) /\
    s0.vs_alloca_next <= (jump_to sb.cs_current_bb t).vs_alloca_next
Proof
  strip_tac >> qexists_tac `cenv` >>
  `return_buf_frame d cenv sb (jump_to sb.cs_current_bb t)` by
    (simp[return_buf_frame_jump_to] >> irule return_buf_frame_frame >>
     qexistsl_tac [`cenv`, `s0`, `sa`] >>
     gvs[expr_post_def]) >>
  simp[] >> gvs[expr_post_def] >>
  simp[stmt_lands_def, stmt_state_rel_jump_to, block_is_terminated_def,
       cenv_top_ext_refl] >>
  gvs[jump_to_def, lookup_var_def, alloca_history_def]
QED
