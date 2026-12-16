Theory exprSimIfExpWidenedRoot
Ancestors
  exprSimIfExpWidenedSelectedCounted exprSimIfExpWidenedSource
  exprSimIfExpWidenedPost
  exprSimDefs exprLoweringProps exprSimIfExp exprSimIfExpCompat
  exprSimUnwrap compileEnv loweringStateRelDefs gasContext fragExec stmtReasonVvMemory
  gasOutcome gasSummary fragGasMode fragGasPath fragGasSeqAbort
  vyperValue valueEncoding exprSimWordArgs stmtSimDefs localPtrsProps vyperState exprBopSimProps
  placeTypedCopyPath stmtSimProps emitHelperProps venomExecSemantics venomInst venomState exprSimUint2Str loweringPosts

Theorem widened_ifexp_vv_sim:
  expr_type c = BaseT BoolT /\ expr_type a = ann /\ expr_type b = ann /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  (!tv. evaluate_type (get_tenv cx) ann = SOME tv ==>
    type_memory_bytes ce ann = type_memory_size tv /\
    type_memory_size tv < dimword (:256)) /\
  expr_sim ctx func ce cx (BaseT BoolT) c es /\
  (!gs v ee. vyperState$bind (eval_expr cx c) (read_result cx) (es with gas_obs := gs) =
      (INL v,ee) ==>
    !e. (e = a \/ e = b) ==>
      expr_body_pre ce cx env e ee /\ expr_vv_sim ctx func ce cx ty e ee) ==>
  expr_vv_sim ctx func ce cx ty (IfExp ann c a b) es
Proof
  strip_tac >> rw[expr_vv_sim_def] >>
  `!sa sb op. lower_value compile_expr ce (BaseT BoolT) c sa = (op,sb) ==>
    cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    sa.cs_next_id <= sb.cs_next_id` by metis_tac[cj 2 compile_expr_grows] >>
  `!e sa sb op. (e = a \/ e = b) /\
    lower_value compile_expr ce ty e sa = (op,sb) ==>
    cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    sa.cs_next_id <= sb.cs_next_id` by metis_tac[cj 2 compile_expr_grows] >>
  drule_all compile_expr_ifexp_layout_full >> strip_tac >>
  mp_tac (ifexp_layout_code_edges |> Q.INST
    [`st` |-> `sa`, `st'` |-> `sb`, `t` |-> `expr_type b`]) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  imp_res_tac compile_expr_extends >>
  `ci_mono s7a s8 /\ ci_mono s11a s12` by
    metis_tac[ci_mono_compile_ifexp_arm, pairTheory.SND] >>
  `s8.cs_next_var = s9.cs_next_var /\ s12.cs_next_var = s13.cs_next_var` by
    metis_tac[emit_inst_extends] >>
  `sa.cs_next_var <= s9.cs_next_var /\ sa.cs_next_var <= s13.cs_next_var /\
   not_fresh_at s9 rv /\ not_fresh_at s13 rv` by
    (fs[ci_mono_def, not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS,
      arithmeticTheory.LESS_EQ_TRANS]) >>
  `local_ptrs_reserved ce s7 /\ local_ptrs_reserved ce s11` by
    metis_tac[local_ptrs_reserved_next_var, arithmeticTheory.LESS_EQ_TRANS] >>
  `gas_admissible (vyperState$bind (eval_expr cx c) (read_result cx))
     expr_res_ok es` by
    (drule ifexp_forced_condition_admissible >>
     simp[gas_admissible_def] >> metis_tac[]) >>
  qpat_x_assum `expr_sim _ _ _ _ _ _ _` mp_tac >>
  simp[expr_sim_def] >> disch_then drule_all >> strip_tac >>
  asm_simp_tac bool_ss [ifexp_root_eval_forced, SF ETA_ss] >>
  irule (INST_TYPE [alpha |-> ``:eval_result``]
    stmtReasonVvMemoryTheory.gas_outcome_bind_value) >>
  conj_tac >- (gen_tac >> simp[] >> rpt IF_CASES_TAC >>
    simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
       cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_conditional_result,
       vyperStorageTraceTheory.storage_trace_frame_raise]) >>
  first_assum (irule_at (Pat `gas_outcome _ _ _ _ _ _ _ _ _`)) >>
  reverse conj_tac >-
    (rpt gen_tac >> Cases_on `res` >> simp[expr_exit_def, halt_exit_def] >>
     ONCE_REWRITE_TAC [INST_TYPE [beta |-> ``:value``] expr_exit_INR_type] >>
     simp[]) >>
  rpt gen_tac >> simp[] >> strip_tac >>
  qmatch_asmsub_rename_tac `gas_marked_exec _ _ _ _ _ _ _ (OK tt)` >>
  qabbrev_tac `H = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 H mid.storage_trace` by
    fs[Abbr `H`, vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ _ mid.storage_trace ==> _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  fs[] >>
  `vyperState$bind (eval_expr cx c) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL v,mid with gas_obs := [])` by
    (fs[gas_marked_exec_def] >> metis_tac[listTheory.APPEND_NIL]) >>
  `?sel. v = BoolV sel` by
    (drule ifexp_forced_condition_admissible >>
     simp[gas_admissible_def] >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings` mp_tac) >>
     simp[] >> metis_tac[]) >>
  simp[] >>
  `expr_post H ctx func ce cx c es sa s1 s0 (mid with gas_obs := []) v cond_op tt` by
    metis_tac[] >>
  `~tt.vs_halted` by
    (fs[gas_marked_exec_def, gas_marked_path_def] >>
     metis_tac[cj 1 gas_path_normal]) >>
  `eval_operand cond_op tt = SOME (if sel then 1w else 0w)` by
    (`post_value_type ce c = BaseT BoolT` by
       metis_tac[post_value_type_word, is_word_type_def] >>
     fs[expr_post_def, expr_val_rel_def, is_word_type_def,
       evaluate_type_def, typed_val_to_w256_def, val_to_w256_def]) >>
  `gas_marked_path F ctx func tt 0 (OK (jump_to (if sel then tl else el) tt))` by
    (simp[gas_marked_path_def] >> irule assert_jnz_zero_path >>
     simp[] >> qexistsl_tac [`cond_op`, `s5`, `s6`] >>
     qpat_assum `emit_inst JNZ _ _ _ = _` (mp_tac o MATCH_MP emit_inst_extends) >>
     strip_tac >> simp[]) >>
  `gas_admissible
     (vyperState$bind (eval_expr cx (if sel then a else b)) (conditional_result cx))
     expr_vv_res_ok (mid with gas_obs := [])` by
    (mp_tac (Q.INST [`t` |-> `expr_type b`, `mid` |-> `mid`, `sel` |-> `sel`,
       `xs` |-> `gas_explicit marks s0.vs_gas_readings`] ifexp_root_branch_admissible) >>
     Cases_on `sel` >> fs[gas_marked_exec_def, SF ETA_ss]) >>
  `expr_body_pre ce cx env (if sel then a else b) (mid with gas_obs := []) /\
   expr_vv_sim ctx func ce cx ty (if sel then a else b) (mid with gas_obs := [])` by
    metis_tac[] >>
  `MAP FDOM es.scopes = MAP FDOM (mid with gas_obs := []).scopes` by
    (drule (SRULE [SF ETA_ss] forced_eval_expr_preserves_scopes_dom) >> simp[]) >>
  `stmt_state_rel H ctx func ce cx (mid with gas_obs := []) tt` by
    metis_tac[expr_post_state] >>
  `expr_type (if sel then a else b) = expr_type b` by (Cases_on `sel` >> simp[]) >>
  `compile_expr ce ty (if sel then a else b) (if sel then s7 else s11) =
       (if sel then av else bv,if sel then s7a else s11a) /\
     compile_ifexp_arm ce (expr_type b) (lowered_value_type ce (if sel then a else b))
       (if sel then av else bv) (if sel then s7a else s11a) =
         (if sel then aop else bop,if sel then s8 else s12) /\
     (if sel then trefs else erefs) =
       ifexp_arm_refs ce (expr_type b) (lowered_value_type ce (if sel then a else b))
         (if sel then av else bv)` by (Cases_on `sel` >> simp[]) >>
  pop_assum strip_assume_tac >>
  drule_at (Pat `expr_vv_sim _ _ _ _ _ _ _`) selected_ifexp_arm_outcome_refs >>
  disch_then (drule_at (Pat `compile_expr _ _ (if sel then a else b) _ = _`)) >>
  simp[] >>
  disch_then assume_tac >>
  `local_ptrs_rel func ce mid.scopes (jump_to (if sel then tl else el) tt)` by
    (`stmt_state_rel H ctx func ce cx (mid with gas_obs := [])
       (jump_to (if sel then tl else el) tt)` by fs[stmt_state_rel_jump_to] >>
     fs[stmt_state_rel_def, state_rel_def]) >>
  `!H'. valid_horizon cx st0 H' mid.storage_trace ==>
    stmt_state_rel H' ctx func ce cx mid (jump_to (if sel then tl else el) tt) /\
    storage_well_formed_on cx (mid with gas_obs := []) (FST H')` by
    (gen_tac >> strip_tac >> qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (drule_then (strip_assume_tac o PURE_REWRITE_RULE [expr_post_def])) >>
     fs[stmt_state_rel_jump_to]) >>
  qpat_x_assum `!st0' s0' env' c' b' a'. _`
    (qspecl_then [`st0`, `jump_to (if sel then tl else el) tt`] mp_tac) >>
  disch_then (qspec_then `env` mp_tac) >>
  disch_then (qspecl_then [`c`, `b`, `a`] mp_tac) >>
  (impl_tac >- (Cases_on `sel` >> fs[expr_has_effect_thm] >> simp[jump_to_def] >>
    rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >>
  irule gas_outcome_zero_prefix_any >>
  goal_assum (drule_at (Pat `gas_marked_path _ _ _ _ _ _`)) >>
  mp_tac (ifexp_root_arm_finish_with_refs |> Q.INST
    [`cenv` |-> `ce`, `e` |-> `IfExp (expr_type b) c a b`, `t` |-> `expr_type b`,
     `sa` |-> `sa`, `sb` |-> `sb`, `s1` |-> `s1`, `sc` |-> `if sel then s7 else s11`,
     `sd` |-> `if sel then s8 else s12`, `sy` |-> `if sel then s9 else s13`,
     `sjmp` |-> `if sel then s9a else s13a`, `sz` |-> `if sel then s10 else s14`,
     `s13` |-> `s13`, `s13a` |-> `s13a`, `rv` |-> `rv`, `tx` |-> `tx`,
     `op` |-> `if sel then aop else bop`, `cop` |-> `cond_op`,
     `lbl` |-> `if sel then tl else el`, `sel` |-> `sel`, `tt` |-> `tt`,
     `rs` |-> `pad_refs (Lit 0w) n trefs`, `ts` |-> `pad_refs (Lit 0w) n erefs`,
     `es1` |-> `mid with gas_obs := []`, `v1` |-> `BoolV sel`,
     `tops` |-> `cx_tops cx`,
     `source` |-> `if sel then vyperState$bind (eval_expr cx a) (conditional_result cx)
                        else vyperState$bind (eval_expr cx b) (conditional_result cx)`,
     `R` |-> `\H res ee r. expr_exit res r /\ halt_exit H cx ee res r`]) >>
  simp[ifexp_pad_refs_lengths, ifexp_selected_pad_refs_defined,
       post_value_type_def, vyperASTTheory.expr_type_def] >>
  disch_then irule >>
  simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
       vyperStorageTraceTheory.storage_trace_frame_conditional_result,
       cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      `valid_horizon cx st0 H' es.storage_trace` by
        (qpat_assum `vyperState$bind _ _ _ = _`
           (mp_then (Pat `_ _ = _`) mp_tac vyperStorageFootprintTheory.valid_horizon_frame) >>
         simp[vyperStorageTraceTheory.storage_trace_frame_bind_all,
              cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
              vyperStorageTraceTheory.storage_trace_frame_read_result] >>
         disch_then (qspecl_then [`st0`, `cx`, `H'`] irule) >> simp[]) >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
                       expr_post H _ _ _ _ c _ _ _ _ _ _ _ _`
        (qspec_then `H'` (drule_then strip_assume_tac)) >>
      qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
        (qspec_then `H'` (drule_then strip_assume_tac)) >>
      qpat_assum `v = BoolV sel` (fn th => PURE_REWRITE_TAC [SYM th]) >>
      simp[]) >>
  Cases_on `sel` >> fs[ifexp_pad_refs_lengths,
    vyperStorageTraceTheory.storage_trace_frame_bind_all,
    vyperStorageTraceTheory.storage_trace_frame_conditional_result,
    cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  Cases_on `is_word_type (expr_type b)` >> fs[] >> rpt conj_tac >>
  FIRST [MATCH_ACCEPT_TAC ifexp_pad_refs_lengths,
    qexistsl_tac [`sm`, `sm'`, `sm''`] >> gvs[]]
QED

