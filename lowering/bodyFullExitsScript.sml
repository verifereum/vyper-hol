(*
 * The exits of the full body induction (bodySimFullMain) that compile to
 * no operand of their own, over the finite-horizon joint judgment: the
 * abort and assertion target paths, and the bare and unreachable assertion
 * (break, continue and bare and unreachable raise are in bodyFullExitActions).
 * Each target path is one zero-GAS jump, abort, or the condition's joint
 * path followed by them; the target endpoint is fixed before the horizon,
 * and the posts are read at every horizon valid for the final trace.
 *
 * TOP-LEVEL:
 *   compile_raise_abort_path, compile_assert_cond_path
 *     -- the exit fragments' target paths
 *   compile_assert_frag_full -- bare and unreachable assertion
 *)
Theory bodyFullExits
Ancestors
  bodyFullShared bodyFullHashKeccakFixed bodyFullPreds bodySimFull gasOutcomeFullCompose
  gasOutcomeFull fragGasEmitCtrl fragGasOriginPtr fragGasOrigin
  gasShadowState gasShadow bodyPtrDefs bodyMemoryDefs
  stmtSimAssertProps stmtSimIfProps stmtSimProps stmtSimDefs exprSimDefs
  loweringPosts gasExemptCert fragGasPathPtr fragExec ptrDiscipline gasContext
  emitHelper emitHelperProps exprLoweringProps stmtLowering exprLowering
  compileEnv allocaHistory vyperStorageFootprint vyperStorageTrace
  vyperInterpreter vyperState vyperValue venomExecSemantics venomInst
  venomState list
Libs
  monadsyntax

val _ = Parse.hide "body";

(* ===== The exit fragments' target paths ===== *)

(* A raise with no reason runs its one abort instruction. *)
Theorem compile_raise_abort_path:
  (rk = RaiseBare \/ rk = RaiseUnreachable) /\
  stmt_env cenv lctx ty (Raise rk) sa = (cenv', sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted ==>
  ?t. gas_origin_ptr_path (D, lo, explicit, ctx, func, PG) (s, G, tn) []
        (Abort (if rk = RaiseBare then Revert_abort else ExHalt_abort) t,
         G, tn)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qpat_x_assum `_ \/ _` (DISJ_CASES_THEN SUBST_ALL_TAC) >> (
  qpat_x_assum `stmt_env _ _ _ _ sa = _` mp_tac >>
  simp[stmt_env_def, declare_stmt_local_def, compile_stmt_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  qmatch_goalsub_abbrev_tac `emit_inst opc ops [] sa` >>
  Cases_on `emit_inst opc ops [] sa` >> rename1 `_ = (u, sm)` >>
  Cases_on `u` >> simp[] >> strip_tac >> gvs[] >>
  fs[markerTheory.Abbrev_def] >>
  `?t. step_inst_base (mk_inst sa.cs_next_id opc ops []) s =
       Abort (if opc = REVERT then Revert_abort else ExHalt_abort) t` by
    (gvs[] >> metis_tac[step_revert_zero, step_invalid]) >>
  gvs[] >> qexists_tac `t` >>
  irule emit_abort_origin_ptr >> simp[] >> metis_tac[])
QED

(* After an assertion's condition, its JNZ jumps to the continuation block
   on true and reaches the abort on false. *)
Theorem compile_assert_cond_path:
  (ak = AssertBare \/ ak = AssertUnreachable) /\
  stmt_env cenv lctx ty (Assert e ak) sa = (cenv', sb) /\
  fn_has_code sa sb func /\
  lower_value compile_expr cenv (BaseT BoolT) e sa = (op, s1) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ allocas_from lo t /\
  eval_operand op t = SOME (if b then 1w else 0w) /\ op_taint tn op = {} /\
  t.vs_current_bb = s1.cs_current_bb /\
  t.vs_inst_idx = LENGTH s1.cs_current_insts /\ ~t.vs_halted ==>
  (b ==> gas_origin_ptr_path (D, lo, explicit, ctx, func, PG) (t, G, tn) []
           (OK (jump_to sb.cs_current_bb t), G, tn)) /\
  (~b ==> ?u. gas_origin_ptr_path (D, lo, explicit, ctx, func, PG)
                (t, G, tn) []
                (Abort (if ak = AssertBare then Revert_abort else ExHalt_abort)
                   u, G, tn))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qpat_x_assum `_ \/ _` (DISJ_CASES_THEN SUBST_ALL_TAC) >> (
  qpat_x_assum `stmt_env _ _ _ _ _ = _`
    (mp_then Any mp_tac compile_assert_parts) >> simp[] >> strip_tac >>
  gvs[] >>
  `cs_extends sa s1` by metis_tac[compile_expr_grows] >>
  qpat_assum `cs_extends sa s1`
    (mp_then (Pos hd) mp_tac assert_compiler_code) >>
  disch_then (drule_all_then strip_assume_tac) >>
  `gas_origin_ptr_path (D, lo, explicit, ctx, func, PG) (t, G, tn) []
     (OK (jump_to (if b then sb.cs_current_bb else s5.cs_current_bb) t),
      G, tn)` by
    (irule emit_jnz_origin_ptr >> simp[] >>
     qexistsl_tac [`op`, `s3`, `s4`] >> simp[]) >>
  conj_tac >- (strip_tac >> gvs[]) >>
  strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `emit_inst opc ops [] s5` >>
  `?u. step_inst_base (mk_inst s5.cs_next_id opc ops [])
         (jump_to s5.cs_current_bb t) =
       Abort (if opc = REVERT then Revert_abort else ExHalt_abort) u` by
    (simp[Abbr `opc`, Abbr `ops`] >>
     metis_tac[step_revert_zero, step_invalid]) >>
  `gas_origin_ptr_path (D, lo, explicit, ctx, func, PG)
     (jump_to s5.cs_current_bb t, G, tn) []
     (Abort (if opc = REVERT then Revert_abort else ExHalt_abort) u, G, tn)` by
    (irule emit_abort_origin_ptr >>
     simp[jump_to_def, Abbr `opc`, Abbr `ops`] >>
     fs[allocas_from_def, jump_to_def, allocas_below_fmp_def] >> metis_tac[]) >>
  qexists_tac `u` >> fs[Abbr `opc`] >>
  metis_tac[gas_origin_ptr_path_append, APPEND_NIL])
QED

(* ===== Assertion with no reason ===== *)

(* The assertion's suffix after the condition compiles alike on both sides,
   so the shadow condition ends at the same operand and a shadow state. *)
Theorem assert_shadow_prefix[local]:
  fresh_label "assert_ok" s1 = (ok,s2) /\
  fresh_label "assert_fail" s2 = (fl,s3) /\
  emit_inst JNZ [op; Label ok; Label fl] [] s3 = ((),s4) /\
  new_block fl s4 = (s4.cs_current_bb,s5) /\
  emit_inst opc ops [] s5 = ((),s6) /\
  new_block ok s6 = (s6.cs_current_bb,sb) /\
  fresh_label "assert_ok" t1 = (ok',t2) /\
  fresh_label "assert_fail" t2 = (fl',t3) /\
  emit_inst JNZ [op'; Label ok'; Label fl'] [] t3 = ((),t4) /\
  new_block fl' t4 = (t4.cs_current_bb,t5) /\
  emit_inst opc ops [] t5 = ((),t6) /\
  new_block ok' t6 = (t6.cs_current_bb,tb) /\
  gas_shadow_state sb tb ==>
  op' = op /\ gas_shadow_state s1 t1
Proof
  simp[fresh_label_def, emit_inst_def, comp_bind_def, fresh_id_def, emit_def,
       new_block_def] >>
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  fs[gas_shadow_state_def, gas_shadow_block_def] >>
  fs[gas_shadow_inst_def, mk_inst_def]
QED

(* An admissible assertion's condition that ends normally is a boolean. *)
Theorem assert_full_condition_bool[local]:
  (ak = AssertBare \/ ak = AssertUnreachable) /\
  gas_admissible (eval_stmt cx (Assert e ak)) (stmt_res_ok lctx) es /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := xs ++ tail) = (INL v, mid with gas_obs := tail)) ==>
  ?b. v = BoolV b
Proof
  strip_tac >>
  Cases_on `eval_stmt cx (Assert e ak) (es with gas_obs := xs)` >>
  drule_all gas_admissible_result >> strip_tac >>
  drule_at (Pat `eval_stmt _ _ _ = _`) eval_assert_forced_ok >>
  disch_then (qspec_then `lctx` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qpat_x_assum `!tail. _ = _` (qspec_then `[]` assume_tac) >>
  gvs[bind_def]
QED
