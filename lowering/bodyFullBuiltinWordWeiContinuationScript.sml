(* Full AsWeiValue continuation at one common child midpoint. *)
Theory bodyFullBuiltinWordWeiContinuation
Ancestors
  bodyFullBuiltinWordWeiPrefix bodyFullBuiltinWordWeiSuffix
  bodySimFull exprSimSource gasOutcomeFullCompose exprSimProps
  exprSimWordBuiltins exprSimWordArgs exprLoweringProps exprSimUnopProps fragExec exprSimDefs
  vyperStorageTrace vyperStorageFootprint gasStorage compileEnv vyperTypeSystem
  vyperContext vyperAST list
  bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] bodyFullWordNotSource gasOutcomeFullIntroMods bodyBinopFragMemory gasOutcomeFullBindMods

Theorem as_wei_value_continuation_full_kept:
  expr_type e = BaseT (UintT k) /\
  expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  expr_body_pre_mods mods cenv cx env (Builtin (BaseT (UintT 256)) (AsWeiValue dn) [e]) es /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,s1) /\
  compile_as_wei_value_int x (denomination_multiplier dn) F s1 = (op,sb) /\
  sa.cs_next_var <= s1.cs_next_var /\
  fn_has_code s1 sb func /\ local_ptrs_reserved cenv sa /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  (!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at sa z) /\
  (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at sa z) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
     (INL v, mid with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx e es sa s1 s0 mid v x t /\
    expr_store_bound cx (expr_type e) v x t /\
    t.vs_current_bb = s1.cs_current_bb /\
    t.vs_inst_idx = LENGTH s1.cs_current_insts /\ alloca_history func t /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    s0.vs_alloca_next <= t.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (expr_type e) v x G1 tn1 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
    ~t.vs_halted /\ mid.gas_obs = []) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    ((\v ee. (builtin_result cx ee.accounts (BaseT (UintT 256))
      (AsWeiValue dn) [expr_type e] [v],ee)) v) (mid,t,G1,tn1)
    (\H res ee G tn u. (?w. res = INL w /\
      expr_post H ctx func cenv cx (Builtin (BaseT (UintT 256)) (AsWeiValue dn) [e])
        es sa sb s0 ee w op u /\
      expr_store_bound cx (BaseT (UintT 256)) w op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func u /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn u /\
      ptr_val_ok cx (BaseT (UintT 256)) w op G tn u) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      (ghost_sites_placed ctx G1 t ==> ghost_sites_placed ctx G u) /\
      u.vs_memory = t.vs_memory /\ tn.t_mem = tn1.t_mem)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  `0 < k /\ k <= 256 /\ k MOD 8 = 0 /\ value_has_type (BaseTV (UintT k)) v` by
    (qpat_assum `!tail. bind _ _ _ = _`
       (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [APPEND_NIL])) >>
     drule_all expr_body_pre_mods_word_value >>
     simp[vyperValueTheory.evaluate_type_def]) >>
  `post_value_type cenv e = expr_type e` by
    simp[loweringPostsTheory.post_value_type_word] >>
  `op_prov G1 x = NONE /\ op_taint tn1 x = {}` by
    fs[bodyPtrDefsTheory.ptr_val_ok_def, is_word_type_def] >>
  `eval_operand x t = SOME (typed_val_to_w256 (BaseTV (UintT k)) v)` by
    (fs[loweringPostsTheory.expr_post_def, loweringPostsTheory.expr_val_rel_def] >>
     qpat_x_assum `!tv. evaluate_type _ _ = SOME tv ==> _`
       (qspec_then `BaseTV (UintT k)` mp_tac) >>
     simp[vyperValueTheory.evaluate_type_def]) >>
  `v = IntV (&w2n (val_to_w256 v))` by metis_tac[uint_value_word_rep] >>
  `typed_val_to_w256 (BaseTV (UintT k)) v = val_to_w256 v` by
    (Cases_on `v` >> fs[vyperTypingTheory.value_has_type_def,
                        valueEncodingTheory.typed_val_to_w256_def]) >>
  `!z. x = Var z ==> not_fresh_at s1 z` by
    (drule_all expr_body_pre_mods_lower_value_word_shape >> simp[]) >>
  `0 < denomination_multiplier dn /\ denomination_multiplier dn < dimword (:256)` by
    (qspec_then `dn` mp_tac denomination_multiplier_bounds >> simp[wordsTheory.dimword_def]) >>
  drule_all compile_as_wei_value_int_run >> strip_tac >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by
    fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  Cases_on `w2n (typed_val_to_w256 (BaseTV (UintT k)) v) * denomination_multiplier dn < dimword (:256)`
  >- (qpat_x_assum `_ ==> ?ss'. run_inst_seq _ _ = OK ss' /\ _` drule >>
      strip_tac >>
      drule_all (as_wei_value_success_full_kept |> Q.INST [`es'` |-> `mid`, `es` |-> `mid`] |> SIMP_RULE (srw_ss()) []) >>
      disch_then (qspecl_then [`mid`, `explicit`, `d`, `cx`, `PG`] strip_assume_tac) >>
      `builtin_result cx mid.accounts (BaseT (UintT 256)) (AsWeiValue dn)
         [BaseT (UintT k)] [v] = INL (IntV (&(w2n (val_to_w256 v) * denomination_multiplier dn)))` by
        (qpat_assum `v = IntV _` (fn th => rewrite_tac[Once th]) >>
         simp[builtin_result_def, evaluate_builtin_def, evaluate_as_wei_value_uint,
              wordsTheory.dimword_def] >>
         gvs[wordsTheory.dimword_def]) >>
      irule gas_outcome_full_mods_intro >>
      qexistsl_tac [`G'`, `mid`, `[]`,
        `OK (ss' with vs_inst_idx := LENGTH sb.cs_current_insts)`,
        `INL (IntV (&(w2n (val_to_w256 v) * denomination_multiplier dn)))`, `tn'`] >>
      `mid with gas_obs := [] = mid` by
        (qpat_assum `mid.gas_obs = []` (fn th => rewrite_tac[GSYM th]) >> simp[]) >>
      simp[] >> gen_tac >> disch_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` drule >> strip_tac >>
      qpat_x_assum `!D. gas_origin_ptr_path F _ _ _ _ /\ _`
        (qspec_then `DF H` strip_assume_tac) >>
      drule (cj 1 bodyPtrWordBuiltinsScalingTheory.word_scale_current_block) >> strip_tac >>
      `ss'.vs_current_bb = t.vs_current_bb /\ ss'.vs_allocas = t.vs_allocas /\
       ss'.vs_alloca_next = t.vs_alloca_next /\ ss'.vs_memory = t.vs_memory` by
        (rpt conj_tac >>
         qpat_assum `ss' = t with vs_vars := _` (fn th => rewrite_tac[Once th]) >> simp[]) >>
      simp[bodyPtrDefsTheory.ptr_val_ok_def, is_word_type_def,
           exprSimMemDefsTheory.expr_store_bound_word] >>
      conj_tac
      >- (irule expr_post_word_intro >>
          simp[expr_type_def, is_word_type_def, loweringSliceTheory.word_value_def] >>
          rpt conj_tac
          >~ [`stmt_state_rel _ _ _ _ _ _ _`]
          >- (`stmt_state_rel H ctx func cenv cx mid t` by
                fs[loweringPostsTheory.expr_post_def] >>
              simp[stmt_state_rel_inst_idx] >>
              qpat_assum `ss' = t with vs_vars := _` (fn th => rewrite_tac[Once th]) >>
              irule stmt_state_rel_vars_frame >> simp[] >>
              rpt strip_tac >>
              fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >>
              metis_tac[venomStateTheory.lookup_var_def])
          >~ [`_ = val_to_w256 (IntV _)`]
          >- simp[valueEncodingTheory.val_to_w256_def, integer_wordTheory.i2w_pos,
                  GSYM wordsTheory.word_mul_n2w, wordsTheory.WORD_MULT_COMM]
          >~ [`wb_frame _ _ _ _ _ _`]
          >- (irule wb_frame_readonly_tail >>
              qexistsl_tac [`sa`, `t`] >>
              simp[blockPrefixEquivTheory.lookup_var_set_inst_idx] >>
              metis_tac[expr_post_frame]) >>
          fs[loweringPostsTheory.expr_post_def, loweringPostsTheory.pure_frame_def] >>
          rpt strip_tac >> metis_tac[]) >>
      conj_tac
      >- (drule_all bodyPtrWordBuiltinsScalingTheory.word_scale_code_prefix >> strip_tac >>
          `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts s1 sb)` by
            (Cases_on `denomination_multiplier dn = 1`
             >- (gvs[] >> drule bodyPtrWordBuiltinsScalingTheory.word_scale_identity >> simp[]) >>
             drule_all bodyPtrWordBuiltinsScalingTheory.word_scale_emitted_shape >>
             fs[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
          qpat_x_assum `isPREFIX _ _` mp_tac >>
          pure_rewrite_tac[rich_listTheory.IS_PREFIX_APPEND] >> strip_tac >>
          `LENGTH sb.cs_current_insts = t.vs_inst_idx + LENGTH (emitted_insts s1 sb)` by
            (drule (cj 2 bodyPtrWordBuiltinsScalingTheory.word_scale_current_block) >> simp[]) >>
          qpat_x_assum `LENGTH sb.cs_current_insts = _` (fn th => rewrite_tac[th]) >>
          irule alloca_history_no_alloca_slice >>
          goal_assum (drule_at Any) >> metis_tac[]) >>
      qpat_assum `ss' = t with vs_vars := _` (fn th => rewrite_tac[Once th]) >>
      simp[ptrDisciplineTheory.allocas_below_fmp_def] >>
      metis_tac[ptrDisciplineTheory.allocas_below_fmp_def]) >>
  qpat_x_assum `_ ==> ?ss'. run_inst_seq _ _ = Abort _ ss'` drule >> strip_tac >>
  drule_all (as_wei_value_abort_full |> Q.INST [`es'` |-> `mid`, `es` |-> `mid`] |> SIMP_RULE (srw_ss()) []) >>
  disch_then (qspecl_then [`mid`, `explicit`, `d`, `cx`, `PG`] strip_assume_tac) >>
  `builtin_result cx mid.accounts (BaseT (UintT 256)) (AsWeiValue dn)
      [BaseT (UintT k)] [v] = INR (Error (RuntimeError "ewv bound"))` by
    (qpat_assum `v = IntV _` (fn th => rewrite_tac[Once th]) >>
     simp[builtin_result_def, evaluate_builtin_def, evaluate_as_wei_value_uint,
          wordsTheory.dimword_def] >>
     gvs[wordsTheory.dimword_def]) >>
  irule gas_outcome_full_mods_intro >>
  qexistsl_tac [`G'`, `mid`, `[]`,
    `Abort Revert_abort (ss' with vs_inst_idx := j)`,
    `INR (Error (RuntimeError "ewv bound"))`, `tn'`] >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (fn th => rewrite_tac[GSYM th]) >> simp[]) >>
  simp[] >> rpt strip_tac >>
  simp[expr_exit_def, exit_result_def, exprSimDefsTheory.halt_exit_def] >> metis_tac[]
QED

Theorem as_wei_value_continuation_full:
  expr_type e = BaseT (UintT k) /\
  expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  expr_body_pre_mods mods cenv cx env (Builtin (BaseT (UintT 256)) (AsWeiValue dn) [e]) es /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,s1) /\
  compile_as_wei_value_int x (denomination_multiplier dn) F s1 = (op,sb) /\
  sa.cs_next_var <= s1.cs_next_var /\
  fn_has_code s1 sb func /\ local_ptrs_reserved cenv sa /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
  (!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at sa z) /\
  (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at sa z) /\
  storage_trace_domain cx st0 mid.storage_trace /\
  (!tail. bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
     (INL v, mid with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx e es sa s1 s0 mid v x t /\
    expr_store_bound cx (expr_type e) v x t /\
    t.vs_current_bb = s1.cs_current_bb /\
    t.vs_inst_idx = LENGTH s1.cs_current_insts /\ alloca_history func t /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    s0.vs_alloca_next <= t.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (expr_type e) v x G1 tn1 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
    ~t.vs_halted /\ mid.gas_obs = []) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    ((\v ee. (builtin_result cx ee.accounts (BaseT (UintT 256))
      (AsWeiValue dn) [expr_type e] [v],ee)) v) (mid,t,G1,tn1)
    (\H res ee G tn u. (?w. res = INL w /\
      expr_post H ctx func cenv cx (Builtin (BaseT (UintT 256)) (AsWeiValue dn) [e])
        es sa sb s0 ee w op u /\
      expr_store_bound cx (BaseT (UintT 256)) w op u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func u /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn u /\
      ptr_val_ok cx (BaseT (UintT 256)) w op G tn u) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  irule_at Any as_wei_value_continuation_full_kept >>
  asm_rewrite_tac[] >> simp[] >>
  qexistsl_tac [`x`, `tops`, `tn0`, `sb`, `sa`, `s0`, `s1`, `op`,
    `mods`, `marks`, `exps`, `es`, `env`, `d`, `G0`] >> simp[] >>
  qpat_assum `expr_type e = BaseT (UintT k)` (rewrite_tac o single o GSYM) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (drule_then strip_assume_tac) >>
  qpat_assum `expr_type e = BaseT (UintT k)`
    (fn ety => first_assum (ACCEPT_TAC o REWRITE_RULE [ety]))
QED
