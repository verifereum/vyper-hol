Theory bodyFullBuiltinWordShiftSuffix
Ancestors
  bodyPtrBopScalarCompile freshWrites builtinMath builtinSimple builtinProps
  emitHelperProps compileEnv exprLoweringProps vyperArith vyperContext
  words integer_word list pred_set valueEncoding
  loweringSlice vyperValue exprLowering exprSimHypsDefs bodyFullBopWordSuccess
  bodyPtrBopScalarDispatch bodyPtrBopScalarOutcome bodyPtrBopScalarSeq varsExt appendStorageStageTransportPtr
  allocaHistoryFragment bodyFullGhostFrame exprSimProps instIdxIndep exprBopShift
  venomInst fragExec bodyPtrDefs venomState ptrDiscipline
  exprSimWordArgs vyperTypeSystem vyperStorageTrace vyperStorageFootprint loweringStateRelDefs
  finite_map rich_list
Libs
  fcpLib intLib

fun shift_bind_tac available next =
  drule_at (Pat `comp_bind _ _ _ = _`) bop_scalar_compile_bind_run >>
  disch_then (qspecl_then [`R`, `\v B. v IN B`, `\u B. u IN B`, available] mp_tac) >>
  impl_tac >-
    (conj_tac >-
       (rpt strip_tac >> drule bop_scalar_compile_emit_op >> simp[]) >>
     rpt strip_tac >> rule_assum_tac BETA_RULE >> next) >> simp[];

Theorem bop_scalar_compile_shift[local]:
  compile_shift x n signed signed_amount st = (v,st') /\
  x IN A /\ n IN A /\ (!w. Lit w IN A) /\
  (!z. z IN R ==> not_fresh_at st z) ==>
  ?B. (bop_scalar_seq R A (emitted_insts st st') B /\ A SUBSET B /\
       st'.cs_current_insts = st.cs_current_insts ++ emitted_insts st st' /\
       same_blocks st st' /\ st.cs_next_var <= st'.cs_next_var) /\ v IN B
Proof
  Cases_on `signed_amount` >> simp[compile_shift_def] >> strip_tac
  >- (shift_bind_tac `A`
      (rename1 `A SUBSET B1` >> rename1 `st.cs_next_var <= m1.cs_next_var` >>
       `!z. z IN R ==> not_fresh_at m1 z` by metis_tac[not_fresh_at_mono] >>
       `x IN B1 /\ n IN B1 /\ Lit 0w IN B1` by metis_tac[SUBSET_DEF] >>
       shift_bind_tac `B1`
       (rename1 `B1 SUBSET B2` >> rename1 `m1.cs_next_var <= m2.cs_next_var` >>
        `!z. z IN R ==> not_fresh_at m2 z` by metis_tac[not_fresh_at_mono] >>
        `x IN B2 /\ n IN B2` by metis_tac[SUBSET_DEF] >>
        Cases_on `signed` >> gvs[] >>
        shift_bind_tac `B2`
        (rename1 `B2 SUBSET B3` >> rename1 `m2.cs_next_var <= m3.cs_next_var` >>
         `!z. z IN R ==> not_fresh_at m3 z` by metis_tac[not_fresh_at_mono] >>
         `x IN B3 /\ n IN B3` by metis_tac[SUBSET_DEF] >>
         shift_bind_tac `B3`
         (rename1 `B3 SUBSET B4` >> rename1 `m3.cs_next_var <= m4.cs_next_var` >>
          `!z. z IN R ==> not_fresh_at m4 z` by metis_tac[not_fresh_at_mono] >>
          drule_at (Pat `compile_select _ _ _ _ = _`) bop_scalar_compile_select >>
          disch_then (qspecl_then [`R`, `B4`] mp_tac) >>
          impl_tac >- metis_tac[SUBSET_DEF] >> simp[]))))) >>
  drule bop_scalar_compile_emit_op >> simp[]
QED

Theorem shift_amount_saturation[local]:
  !w:bytes32. !n.
    word_lsl w (MIN 256 n) = word_lsl w n /\
    word_lsr w (MIN 256 n) = word_lsr w n /\
    word_asr w (MIN 256 n) = word_asr w n
Proof
  rpt gen_tac >> Cases_on `256 <= n`
  >- (fs[arithmeticTheory.MIN_EQ_LE] >>
      simp (List.map (REWRITE_RULE [fcpLib.INDEX_CONV ``dimindex(:256)``] o
                 INST_TYPE [alpha |-> ``:256``]) [LSL_LIMIT, LSR_LIMIT, ASR_LIMIT])) >>
  `n <= 256` by decide_tac >> simp[arithmeticTheory.MIN_EQ_LE]
QED

Theorem compile_builtin_shift_run[local]:
  (ann = BaseT (UintT 256) \/ ann = BaseT (IntT 256)) /\
  within_int_bound (if signed_amount then Signed 256 else Unsigned 256) n /\
  compile_shift x y (ann = BaseT (IntT 256)) signed_amount st = (op,st') /\
  fresh_vars_wrt st s /\ eval_operand x s = SOME (i2w i) /\
  eval_operand y s = SOME (i2w n) ==>
  ?v t. evaluate_builtin cx acc ann Shift ts [IntV i; IntV n] = INL v /\
    word_value v /\ run_inst_seq (emitted_insts st st') s = OK t /\
    eval_operand op t = SOME (val_to_w256 v)
Proof
  strip_tac >> drule_all compile_shift_correct >> strip_tac >>
  `signed_amount /\ word_lt (i2w n : bytes32) 0w <=> n < 0` by
    (Cases_on `signed_amount` >>
     fs[]
     >- (drule w2i_i2w_within_signed >>
         simp[integer_wordTheory.WORD_LTi, integer_wordTheory.word_0_w2i]) >>
     fs[within_int_bound_def] >> intLib.ARITH_TAC) >>
  `Num (-n) = Num n` by
    (PURE_REWRITE_TAC [GSYM integerTheory.INT_INJ, integerTheory.Num_EQ_ABS,
                       integerTheory.INT_ABS_NEG] >> REFL_TAC) >>
  `Num n < dimword (:256)` by
    (Cases_on `signed_amount` >> Cases_on `n < 0` >>
     fs[within_int_bound_def, dimword_def] >> decide_tac) >>
  `n < 0 ==> w2n ((0w - i2w n):bytes32) = Num (-n)` by
    (strip_tac >> simp[integer_wordTheory.i2w_def, WORD_SUB_LZERO,
                      WORD_NEG_NEG, arithmeticTheory.LESS_MOD]) >>
  `~(n < 0) ==> w2n (i2w n : bytes32) = Num n` by
    (strip_tac >> simp[integer_wordTheory.i2w_def, arithmeticTheory.LESS_MOD]) >>
  Cases_on `n < 0` >> gvs[evaluate_builtin_def, LET_THM, shift_amount_saturation,
      word_value_def, val_to_w256_def]
QED

Theorem shift_integer_amount[local]:
  is_int_type ty /\ evaluate_type tenv ty = SOME tv /\ value_has_type tv w ==>
  ?n. w = IntV n /\
      within_int_bound (if is_signed_type ty then Signed 256 else Unsigned 256) n
Proof
  Cases_on `ty` >> simp[is_int_type_def] >> rename1 `BaseT bt` >>
  Cases_on `bt` >> simp[is_int_type_def, vyperValueTheory.evaluate_type_def,
                         compileEnvTheory.is_signed_type_def, AllCaseEqs()] >>
  rpt strip_tac >> Cases_on `w` >> gvs[vyperTypingTheory.value_has_type_def]
  >- (`within_int_bound (Unsigned n) i` by simp[vyperValueTheory.within_int_bound_def] >>
      metis_tac[within_int_bound_widen_256]) >>
  `0n < n` by decide_tac >> metis_tac[within_int_bound_widen_256]
QED

Theorem shift_suffix_full:
  (ann = BaseT (UintT 256) \/ ann = BaseT (IntT 256)) /\
  within_int_bound (if signed_amount then Signed 256 else Unsigned 256) n /\
  compile_shift x y (ann = BaseT (IntT 256)) signed_amount sm = (op,sb) /\
  eval_operand x t = SOME (i2w i) /\ eval_operand y t = SOME (i2w n) /\
  (!z. x = Var z \/ y = Var z ==> not_fresh_at sm z) /\
  op_taint tn1 x = {} /\ op_taint tn1 y = {} /\
  op_prov G1 x = NONE /\ op_prov G1 y = NONE /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ local_ptrs_reserved cenv sm /\
  (!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at sm z) /\
  (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at sm z) /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\ alloca_history func t /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee t /\
    ghost_inv_at (DF H) lo d cenv cx ee G1 tn1 t) ==>
  ?v t' G2 tn2.
    builtin_result cx ee.accounts ann Shift ts [IntV i; IntV n] = INL v /\
    word_value v /\ eval_operand op t' = SOME (val_to_w256 v) /\
    op_taint tn2 op = {} /\ op_prov G2 op = NONE /\
    ~t'.vs_halted /\ t'.vs_current_bb = sb.cs_current_bb /\
    t'.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func t' /\
    t'.vs_alloca_next = t.vs_alloca_next /\ t'.vs_allocas = t.vs_allocas /\
    t'.vs_fmp = t.vs_fmp /\ t'.vs_memory = t.vs_memory /\
    t'.vs_call_ctx = t.vs_call_ctx /\ t'.vs_accounts = t.vs_accounts /\
    t'.vs_transient = t.vs_transient /\ t'.vs_immutables = t.vs_immutables /\
    t'.vs_gas_readings = t.vs_gas_readings /\
    tn2.t_mem = tn1.t_mem /\ tn2.t_stor = tn1.t_stor /\
    tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm /\
    (!z. not_fresh_at sm z ==>
      lookup_var z t' = lookup_var z t /\ FLOOKUP G2 z = FLOOKUP G1 z /\
      op_taint tn2 (Var z) = op_taint tn1 (Var z)) /\
    ghost_kept_at lo cenv ee sm G1 tn1 t G2 tn2 /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (t,G1,tn1) [] (OK t',G2,tn2) /\
      stmt_state_rel H ctx func cenv cx ee t' /\
      ghost_inv_at (DF H) lo d cenv cx ee G2 tn2 t')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `code = emitted_insts sm sb` >>
  qabbrev_tac `R = {z | not_fresh_at sm z}` >>
  qabbrev_tac `A = {x;y} UNION IMAGE Lit UNIV` >>
  `?B. bop_scalar_seq R A code B /\ op IN B /\
       sb.cs_current_insts = sm.cs_current_insts ++ code /\
       sb.cs_current_bb = sm.cs_current_bb` by
    (drule bop_scalar_compile_shift >>
     disch_then (qspecl_then [`R`,`A`] mp_tac) >>
     impl_tac >- simp[Abbr `A`, Abbr `R`] >>
     disch_then (qx_choose_then `B` (strip_assume_tac o
       SIMP_RULE (srw_ss()) [same_blocks_def])) >>
     qexists_tac `B` >> simp[Abbr `code`]) >>
  `eval_operand x (drop_fresh sm t) = SOME (i2w i) /\
   eval_operand y (drop_fresh sm t) = SOME (i2w n)` by
    metis_tac[eval_operand_drop_fresh] >>
  `?v raw. evaluate_builtin cx ee.accounts ann Shift ts [IntV i;IntV n] = INL v /\
    word_value v /\ run_inst_seq code (drop_fresh sm t) = OK raw /\
    eval_operand op raw = SOME (val_to_w256 v)` by
    (simp[Abbr `code`] >>
     irule compile_builtin_shift_run >>
     simp[fresh_vars_wrt_drop_fresh] >>
     qexistsl_tac [`signed_amount`, `x`, `y`] >> simp[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
               ~is_ext_call_op i.inst_opcode) code` by
    (simp[EVERY_MEM] >> rpt strip_tac >> drule_all bop_scalar_seq_outputs >>
     rpt strip_tac >> gvs[is_terminator_def, is_ext_call_op_def]) >>
  `?r. run_inst_seq code t = OK r /\ vars_ext raw r` by
    (irule run_inst_seq_vars_ext_ok >> simp[] >>
     qexists_tac `drop_fresh sm t` >> simp[vars_ext_drop_fresh]) >>
  `eval_operand op r = SOME (val_to_w256 v)` by metis_tac[vars_ext_eval_operand] >>
  `?bb. lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
       isPREFIX code (DROP t.vs_inst_idx bb.bb_instructions)` by
    (qpat_x_assum `fn_has_code sm sb func` mp_tac >>
     simp[fn_has_code_def, rich_listTheory.IS_PREFIX_APPEND] >>
     strip_tac >> goal_assum (drule_at Any) >> simp[DROP_APPEND]) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace`
    by fs[storage_trace_domain_def] >>
  `allocas_from lo t /\ alloca_inv t` by
    (qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> _`
       (qspec_then `storage_trace_horizon ee.storage_trace` (fn th =>
          qpat_assum `valid_horizon cx st0 _ ee.storage_trace`
            (strip_assume_tac o MATCH_MP th))) >>
     fs[ghost_inv_at_def, stmt_state_rel_def]) >>
  `!a. a IN A ==> op_prov G1 a = NONE /\ op_taint tn1 a = {}` by
    metis_tac[Abbr `A`, bop_scalar_binop_input_clean] >>
  drule_all bop_word_scalar_success_joint >>
  disch_then (qspecl_then [`explicit`, `PG`]
    (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac))) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  qabbrev_tac `u = r with vs_inst_idx := t.vs_inst_idx + LENGTH code` >>
  `alloca_history func u` by
    (unabbrev_all_tac >> irule alloca_history_run_inst_seq >>
     fs[rich_listTheory.IS_PREFIX_APPEND, EVERY_MEM] >> metis_tac[]) >>
  `!z. not_fresh_at sm z ==> lookup_var z u = lookup_var z t /\
         FLOOKUP G' z = FLOOKUP G1 z /\ op_taint tn' (Var z) = op_taint tn1 (Var z)` by
    (fs[Abbr `R`, Abbr `u`, lookup_var_def, op_taint_def] >> metis_tac[]) >>
  `ghost_kept_at lo cenv ee sm G1 tn1 t G' tn'` by
    (simp[ghost_kept_at_def] >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee u` by
    (gen_tac >> disch_tac >> simp[Abbr `u`, stmt_state_rel_inst_idx] >>
     qpat_assum `r = t with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     irule stmt_state_rel_vars_frame >>
     simp[stmt_state_rel_inst_idx] >>
     fs[Abbr `R`, local_ptrs_reserved_def, lookup_var_def] >>
     rpt strip_tac >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
      ghost_inv_at (DF H) lo d cenv cx ee G' tn' u` by
    (gen_tac >> disch_tac >> irule ghost_inv_at_exterior_frame >>
     qexistsl_tac [`G1`,`ee`,`t`,`sm`,`tn1`] >> simp[Abbr `u`] >>
     qpat_assum `r = t with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     simp[]) >>
  qexistsl_tac [`v`,`u`,`G'`,`tn'`] >>
  simp[builtin_result_def, Abbr `u`, eval_op_inst_idx] >>
  qpat_assum `r = t with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
  simp[]
QED

Theorem typed_shift_suffix_full:
  well_typed_builtin_app ann Shift [ta;tb] /\
  evaluate_type (get_tenv cx) ta = SOME tva /\ value_has_type tva va /\
  evaluate_type (get_tenv cx) tb = SOME tvb /\ value_has_type tvb vb /\
  compile_shift x y (is_signed_type ta) (is_signed_type tb) sm = (op,sb) /\
  eval_operand x t = SOME (val_to_w256 va) /\
  eval_operand y t = SOME (val_to_w256 vb) /\
  (!z. x = Var z \/ y = Var z ==> not_fresh_at sm z) /\
  op_taint tn1 x = {} /\ op_taint tn1 y = {} /\
  op_prov G1 x = NONE /\ op_prov G1 y = NONE /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ local_ptrs_reserved cenv sm /\
  (!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at sm z) /\
  (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at sm z) /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts /\ alloca_history func t /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee t /\
    ghost_inv_at (DF H) lo d cenv cx ee G1 tn1 t) ==>
  ?v t' G2 tn2.
    builtin_result cx ee.accounts ann Shift [ta;tb] [va;vb] = INL v /\
    word_value v /\ eval_operand op t' = SOME (val_to_w256 v) /\
    op_taint tn2 op = {} /\ op_prov G2 op = NONE /\
    ~t'.vs_halted /\ t'.vs_current_bb = sb.cs_current_bb /\
    t'.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func t' /\
    t'.vs_alloca_next = t.vs_alloca_next /\ t'.vs_allocas = t.vs_allocas /\
    t'.vs_fmp = t.vs_fmp /\ t'.vs_memory = t.vs_memory /\
    t'.vs_call_ctx = t.vs_call_ctx /\ t'.vs_accounts = t.vs_accounts /\
    t'.vs_transient = t.vs_transient /\ t'.vs_immutables = t.vs_immutables /\
    t'.vs_gas_readings = t.vs_gas_readings /\
    tn2.t_mem = tn1.t_mem /\ tn2.t_stor = tn1.t_stor /\
    tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm /\
    (!z. not_fresh_at sm z ==>
      lookup_var z t' = lookup_var z t /\ FLOOKUP G2 z = FLOOKUP G1 z /\
      op_taint tn2 (Var z) = op_taint tn1 (Var z)) /\
    ghost_kept_at lo cenv ee sm G1 tn1 t G2 tn2 /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (t,G1,tn1) [] (OK t',G2,tn2) /\
      stmt_state_rel H ctx func cenv cx ee t' /\
      ghost_inv_at (DF H) lo d cenv cx ee G2 tn2 t')
Proof
  strip_tac >>
  `ta = ann /\ (ann = BaseT (UintT 256) \/ ann = BaseT (IntT 256)) /\
    is_int_type ta /\ is_int_type tb` by
    (fs[well_typed_builtin_app_def] >> metis_tac[is_int_type_def]) >>
  `?i. va = IntV i /\
      within_int_bound (if is_signed_type ta then Signed 256 else Unsigned 256) i` by
    (irule shift_integer_amount >> simp[] >> qexistsl_tac [`get_tenv cx`, `tva`] >> fs[]) >>
  `?n. vb = IntV n /\
      within_int_bound (if is_signed_type tb then Signed 256 else Unsigned 256) n` by
    (irule shift_integer_amount >> simp[] >> qexistsl_tac [`get_tenv cx`, `tvb`] >> fs[]) >>
  `is_signed_type ta = (ann = BaseT (IntT 256))` by
    fs[compileEnvTheory.is_signed_type_def] >>
  gvs[valueEncodingTheory.val_to_w256_def] >>
  irule shift_suffix_full >> simp[] >>
  qexistsl_tac [`is_signed_type tb`, `x`, `y`] >> simp[] >> first_assum ACCEPT_TAC
QED
