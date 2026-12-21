(* The successful-read cuts used to join the three modular operands. *)
Theory bodyFullBuiltinWordModRead
Ancestors
  bodySimFull bodyFullBuiltinWordModPrepare bodyFullValueBindExitPath exprSimFullBundleProps
  bodyFullWordNotSource bodySimStmtFacts bodyFullPreds
  bodyFullIfExpReach exprSimWordArgs bodyFullPostsMods vyperStatePreservation
  bodyMemoryDefs exprSimSource exprLoweringProps exprBodyPreProps
  vyperValue vyperStorageFootprint vyperStorageTrace exprBopSimProps
  exprSimHypsDefs compileEnv exprSimWordBuiltins gasOutcomeFull loweringPosts exprSimDefs
  bodyPtrDefs

Theorem modular_bind_read:
  expr_sim_full F (DF,lo,d,ctx,shctx,PG,func,shfunc) cenv cx ty e es /\
  expr_sim_full_hypotheses (DF,lo,d,ctx,shctx,PG,func,shfunc)
    cenv cx ty e es (st0,sa,sb,sha,shb,x,s,G0,tn0) /\
  (!v. storage_trace_frame (next v : evaluation_state -> (value + exception) # evaluation_state)) /\
  (!marks v ee G1 tn1 t.
    (!tail. bind (eval_expr cx e) (read_result cx)
      (es with gas_obs := gas_explicit marks s.vs_gas_readings ++ tail) =
      (INL v,ee with gas_obs := tail)) /\
    storage_trace_domain cx st0 ee.storage_trace /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e (es,sa,sb,s,x,G0,tn0)
        H (INL v) ee G1 tn1 t) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shctx,ctx,func,PG)
        (s,G0,tn0) marks (OK t,G1,tn1)) /\
    ~t.vs_halted /\ ee.gas_obs = [] ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shctx,ctx,func,PG)
      cenv.ce_modules cx st0 (next v) (ee,t,G1,tn1) Q
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shctx,ctx,func,PG)
    cenv.ce_modules cx st0 (bind (bind (eval_expr cx e) (read_result cx)) next)
    (es,s,G0,tn0) Q
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  strip_tac >>
  irule gas_outcome_full_mods_bind_value_exit_path >>
  simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame] >>
  qexistsl [`expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e (es,sa,sb,s,x,G0,tn0)`,
            `\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
              (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u)`] >>
  simp[] >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> first_x_assum irule >> simp[] >>
      conj_tac >- (qexists `marks` >> simp[]) >>
      fs[expr_sim_full_post_def] >> gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `H` mp_tac) >> simp[])
  >- (simp[expr_sim_full_post_def] >> rpt gen_tac >> strip_tac >> simp[])
  >- (rpt gen_tac >> Cases_on `res` >> simp[expr_exit_def]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  simp[expr_sim_full_def, expr_sim_full_hypotheses_def, expr_sim_full_code_def,
       expr_sim_full_post_def, expr_sim_full_endpoint_def, FUN_EQ_THM,
       AC CONJ_ASSOC CONJ_COMM] >>
  disch_then (qspecl_then [`st0`,`sa`,`sb`,`sha`,`shb`,`x`,`s`,`G0`,`tn0`] mp_tac) >>
  fs[expr_sim_full_hypotheses_def, expr_sim_full_code_def, AC CONJ_ASSOC CONJ_COMM] >>
  disch_then irule >> first_assum ACCEPT_TAC
QED

Theorem modular_read_source:
  expr_body_pre_mods mods cenv cx env e es /\ body_const_cells_agree mods cx env es /\
  expr_type e = BaseT (UintT 256) /\
  bind (eval_expr cx e) (read_result cx) (es with gas_obs := obs) =
    (INL v, ee with gas_obs := obs') ==>
  expr_sim_inv_mods mods cenv cx env ee /\ body_const_cells_agree mods cx env ee /\
  v = IntV (&w2n (val_to_w256 v)) /\
  (?s tv t s1 u t1. eval_expr cx e s = (INL tv,t) /\ read_result cx tv s1 = (INL u,t1))
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e (es with gas_obs := obs)` by
    fs[expr_body_pre_mods_def] >>
  conj_tac
  >- (drule_all (REWRITE_RULE [ETA_AX] expr_body_pre_eval_mods) >> simp[]) >>
  `(?pv mid. eval_expr cx e (es with gas_obs := obs) = (INL pv,mid) /\
              read_result cx pv mid = (INL v,ee with gas_obs := obs'))` by
    (drule (REWRITE_RULE [ETA_AX] vyperStatePreservationTheory.bind_split) >>
     strip_tac >> gvs[] >> rpt (goal_assum (drule_at Any))) >>
  pop_assum strip_assume_tac >>
  conj_tac
  >- (`body_const_cells_agree mods cx env mid` by
        (irule body_const_cells_agree_expr >>
         qpat_assum `eval_expr _ _ _ = _` (irule_at Any) >> simp[]) >>
      `body_const_cells_agree mods cx env (ee with gas_obs := obs')` suffices_by fs[] >>
      drule vyperStateTheory.read_result_state >> disch_then SUBST1_TAC >> simp[]) >>
  conj_tac
  >- (`is_word_type (expr_type e)` by simp[is_word_type_def] >>
      drule_all expr_body_pre_mods_word_value >> simp[evaluate_type_def] >>
      strip_tac >> irule uint_value_word_rep >> qexists `256` >> simp[]) >>
  rpt (goal_assum (drule_at Any))
QED

Theorem modular_read_next_entry:
  expr_sim_full_hypotheses (DF,lo,d,ctx,shctx,PG,func,shfunc) cenv cx ty e es
    (st0,sa,sm,sha,shm,x,s,G0,tn0) /\
  lower_value compile_expr cenv ty next sm = (y,sb) /\
  lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr next) shm = (y,shb) /\
  gas_shadow_state sb shb /\ fn_has_code sm sb func /\ fn_has_code shm shb shfunc /\
  valid_horizon cx st0 H ee.storage_trace /\
  (!K. valid_horizon cx st0 K ee.storage_trace ==>
    expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e (es,sa,sm,s,x,G0,tn0)
      K (INL v) ee G1 tn1 t) /\
  gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shctx,ctx,func,PG)
    (s,G0,tn0) marks (OK t,G1,tn1) /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  ~t.vs_halted /\ gas_admissible (bind (eval_expr cx next) (read_result cx)) expr_res_ok ee ==>
  expr_sim_full_hypotheses (DF,lo,d,ctx,shctx,PG,func,shfunc) cenv cx ty next ee
    (st0,sm,sb,shm,shb,y,t,G1,tn1)
Proof
  strip_tac >>
  qpat_assum `!K. valid_horizon _ _ K _ ==> expr_sim_full_post _ _ _ _ _ K _ _ _ _ _`
    (drule_then (strip_assume_tac o SIMP_RULE (srw_ss())
      [expr_sim_full_post_def, expr_sim_full_endpoint_def])) >>
  fs[expr_sim_full_hypotheses_def, expr_sim_full_code_def] >>
  `sa.cs_next_var <= sm.cs_next_var` by
    (qpat_assum `lower_value _ _ _ e sa = _`
       (ACCEPT_TAC o cj 2 o MATCH_MP (cj 2 compile_expr_grows))) >>
  simp[] >> rpt conj_tac
  >~ [`local_ptrs_reserved cenv sm`]
  >- metis_tac[local_ptrs_reserved_next_var]
  >~ [`not_fresh_at sm _`]
  >- metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
  >~ [`not_fresh_at sm _`]
  >- metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]
  >~ [`return_buf_frame d cenv sm t`]
  >- (irule return_buf_frame_frame >>
      qpat_assum `return_buf_frame d cenv sa s` (irule_at Any) >>
      fs[expr_post_def])
  >~ [`frag_reachable ctx func t _ _ _`]
  >- (drule gas_origin_ptr_path_dalloca_fmp_headroom >>
      (metisTools.METIS_TAC [])) >>
  gen_tac >> strip_tac >>
  qpat_assum `!K. valid_horizon _ _ K _ ==> expr_sim_full_post _ _ _ _ _ K _ _ _ _ _`
    (qspec_then `H'` mp_tac) >>
  simp[NoAsms,expr_sim_full_post_def,expr_post_def] >> metis_tac[]
QED

Theorem modular_word_readback:
  expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e (es,sa,sb,s,x,G0,tn0)
    H (INL v) ee G1 tn1 t /\
  expr_type e = BaseT (UintT 256) /\
  v = IntV (&w2n (val_to_w256 v)) ==>
  eval_operand x t = SOME (val_to_w256 v) /\ op_taint tn1 x = {}
Proof
  strip_tac >> fs[expr_sim_full_post_def, is_word_type_def, ptr_val_ok_def] >>
  irule expr_val_rel_word >> conj_tac
  >- (simp[loweringSliceTheory.word_value_def] >> metis_tac[]) >>
  qexistsl [`cx`,`BaseT (UintT 256)`] >>
  fs[expr_post_def, is_word_type_def, evaluate_type_def]
QED

Theorem modular_word_transport:
  expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e (es,sa,sb,s,x,G0,tn0)
    H (INL v) ee G1 tn1 t ==>
  (!q. old = Var q ==> not_fresh_at sa q) /\ (!l. old <> Label l) /\
  eval_operand old s = SOME w /\ op_taint tn0 old = {} ==>
  eval_operand old t = SOME w /\ op_taint tn1 old = {}
Proof
  ntac 2 strip_tac >> fs[expr_sim_full_post_def] >>
  conj_tac
  >- (irule eval_operand_frame >> simp[] >> qexistsl [`sa`,`s`] >> fs[expr_post_def]) >>
  Cases_on `old` >> fs[ghost_kept_at_def, ptrDisciplineTheory.op_taint_def]
QED

Theorem modular_next_root_frame:
  expr_sim_full_hypotheses (DF,lo,d,ctx,shctx,PG,func,shfunc) cenv cx ty e es
    (st0,sa,sb,sha,shb,x,s,G0,tn0) ==>
  sb.cs_next_var >= sa.cs_next_var /\ sb.cs_next_id >= sa.cs_next_id /\
  local_ptrs_reserved cenv sb /\ fn_inst_ids_distinct func /\
  (!q sz. cenv.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at sb q) /\
  (!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at sb q)
Proof
  simp[expr_sim_full_hypotheses_def, expr_sim_full_code_def] >> strip_tac >>
  qpat_assum `lower_value _ cenv _ e sa = _`
    (strip_assume_tac o MATCH_MP (cj 2 compile_expr_grows)) >>
  simp[arithmeticTheory.GREATER_EQ] >> rpt conj_tac
  >- (irule local_ptrs_reserved_next_var >> qexists `sa` >> simp[]) >>
  rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
  qexists `sa` >> simp[]
QED

Theorem modular_post_suffix_fields:
  expr_sim_full_post (DF,lo,d,ctx,func) cenv cx e (es,sa,sb,s,x,G0,tn0)
    H (INL v) ee G1 tn1 t ==>
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
  alloca_history func t /\ ghost_sites_placed ctx G1 t /\
  stmt_state_rel H ctx func cenv cx ee t /\
  ghost_inv_at (DF H) lo d cenv cx ee G1 tn1 t
Proof
  simp[expr_sim_full_post_def, expr_sim_full_endpoint_def, expr_post_def]
QED

Theorem modular_bind_eval_action:
  (bt = AddMod \/ bt = MulMod) ==>
  bind (eval_expr cx (Builtin ann bt [e1;e2;e3])) (read_result cx) =
  bind (bind (eval_expr cx e1) (read_result cx)) (\v1.
    bind (bind (eval_expr cx e2) (read_result cx)) (\v2.
      bind (bind (eval_expr cx e3) (read_result cx)) (\v3 s.
        (builtin_result cx s.accounts ann bt [expr_type e1;expr_type e2;expr_type e3]
          [v1;v2;v3],s))))
Proof
  strip_tac >> gvs[exprSimWordArgsTheory.eval_expr_builtin_action,
    vyperContextTheory.is_self_codesize_def, vyperInterpreterTheory.precompile_builtin_def,
    vyperInterpreterTheory.code_slice_source_def, vyperContextTheory.builtin_args_length_ok_def,
    exprSimWordArgsTheory.eval_exprs_cons_action, vyperStateTheory.bind_assoc] >>
  `eval_exprs cx [] = return []` by
    simp[FUN_EQ_THM, exprSimWordArgsTheory.eval_exprs_nil, vyperStateTheory.return_def] >>
  simp[vyperStateTheory.bind_return]
QED

Theorem modular_bind_eval_tail_frame:
  storage_trace_frame (\s. (f s.accounts,s))
Proof
  simp[storage_trace_frame_def]
QED
