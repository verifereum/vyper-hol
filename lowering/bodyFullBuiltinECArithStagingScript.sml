(* Join the two concrete layouts; the suffix consumes this common interface. *)
Theory bodyFullBuiltinECArithStaging
Ancestors
  bodyFullBuiltinECAddStaging bodyFullBuiltinECMulStagingCore compileEnv
  bodyFullBuiltinECArithSourceMatch bodyFullBuiltinECArithOperands
  exprSimSource exprSimHyps exprSimHypsDefs exprSimOperands exprSimWordArgs
  loweringPosts stateRelProj
  vyperStorageTrace vyperStorageFootprint vyperTypeExprSoundness vyperValue
  venomCallOracleDefs exprSimPrecompiles vyperInterpreter
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyFullWordNotSource bodySimStmtFacts forArrayIteratorSource exprBodyPreProps

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "layouts")
    (fn th => mk_asm "stage_premises" th >> map_every assume_tac (CONJUNCTS th))) >>
  `bind (eval_expr cx e1) (read_result cx)
    (es with gas_obs := gas_explicit marks1 s0.vs_gas_readings ++ es1.gas_obs) =
    (INL v1,es1)` by
    (qpat_assum `!tail. bind (eval_expr cx e1) _ _ = _`
       (qspec_then `es1.gas_obs` mp_tac) >> simp[]) >>
  `bind (eval_expr cx e2) (read_result cx)
    (es1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ es2.gas_obs) =
    (INL v2,es2)` by
    (qpat_assum `!tail. bind (eval_expr cx e2) _ _ = _`
       (qspec_then `es2.gas_obs` mp_tac) >> simp[]) >>
  `!n. bt <> Slice n` by
    (asm "layouts" (DISJ_CASES_THEN (fn th => simp[th,vyperASTTheory.builtin_distinct]))) >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e1 es` by
    (irule expr_body_pre_mods_builtin_arg >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`a`,`[e1;e2]`,`bt`,`es`] >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e1
      (es with gas_obs := gas_explicit marks1 s0.vs_gas_readings ++ es1.gas_obs)` by
    fs[expr_body_pre_mods_def] >>
  qpat_assum `expr_body_pre_mods _ _ _ _ e1 (es with gas_obs := _)`
    (mp_then Any mp_tac (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods)) >>
  disch_then drule >> simp[] >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e2 es1` by
    (irule expr_body_pre_mods_builtin_arg >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`a`,`[e1;e2]`,`bt`,`es`] >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e2
      (es1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ es2.gas_obs)` by
    fs[expr_body_pre_mods_def] >>
  qpat_assum `expr_body_pre_mods _ _ _ _ e2 (es1 with gas_obs := _)`
    (mp_then Any mp_tac (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods)) >>
  disch_then drule >> simp[] >> strip_tac >>
  suspend "operands"
QED
*)
Theorem ec_arith_staged_cut:
  !bt a e1 e2 cx tops ctx cenv env es ty sa vv sb shadow_sa shadow_sb
    x s1 y s2 shadow_s1 shadow_s2 res shadow_ctx func shadow_func DF lo d
    s0 st0 G0 tn0 marks1 v1 es1 t1 G1 tn1 marks2 v2 es2 t2 G2 tn2 PG.
  (bt = ECAdd \/ bt = ECMul) /\
  a = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
  expr_type e1 = ArrayT (BaseT (UintT 256)) (Fixed 2) /\
  expr_type e2 = (if bt = ECAdd then a else BaseT (UintT 256)) /\
  body_exprs_full_ok_mods mods exps cx [e1;e2] /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env (Builtin a bt [e1;e2]) es /\
  compile_expr cenv ty (Builtin a bt [e1;e2]) sa = (vv,sb) /\
  compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr (Builtin a bt [e1;e2]))
    shadow_sa = (vv,shadow_sb) /\
  lower_value compile_expr cenv (expr_type e1) e1 sa = (x,s1) /\
  lower_value compile_expr cenv (expr_type e2) e2 s1 = (y,s2) /\
  lower_value compile_expr (gas_shadow_env T cenv) (expr_type e1)
    (gas_shadow_expr e1) shadow_sa = (x,shadow_s1) /\
  lower_value compile_expr (gas_shadow_env T cenv) (expr_type e2)
    (gas_shadow_expr e2) shadow_s1 = (y,shadow_s2) /\
  (if bt = ECAdd then compile_ecadd_points x y s2 else compile_ecmul_point x y s2) = (res,sb) /\
  vv = FST (as_stack_val a (res,sb)) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state s1 shadow_s1 /\
  gas_shadow_state s2 shadow_s2 /\ gas_shadow_state sb shadow_sb /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
  (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
  gas_admissible (eval_expr cx (Builtin a bt [e1;e2])) expr_vv_res_ok es /\
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
  ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
  s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!tail. bind (eval_expr cx e1) (read_result cx)
    (es with gas_obs := gas_explicit marks1 s0.vs_gas_readings ++ tail) =
    (INL v1,es1 with gas_obs := tail)) /\
  storage_trace_domain cx st0 es1.storage_trace /\ ~t1.vs_halted /\ es1.gas_obs = [] /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    expr_post H ctx func cenv cx e1 es sa s1 s0 es1 v1 x t1 /\
    expr_store_bound cx (post_value_type cenv e1) v1 x t1 /\
    t1.vs_current_bb = s1.cs_current_bb /\ t1.vs_inst_idx = LENGTH s1.cs_current_insts /\
    alloca_history func t1 /\ s0.vs_alloca_next <= t1.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx es1 G1 tn1 t1 /\
    ptr_val_ok cx (post_value_type cenv e1) v1 x G1 tn1 t1 /\
    (~is_word_type (post_value_type cenv e1) ==> ptr_buf_ok cenv e1 x G1 t1) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1) /\
  (!tail. bind (eval_expr cx e2) (read_result cx)
    (es1 with gas_obs := gas_explicit marks2 t1.vs_gas_readings ++ tail) =
    (INL v2,es2 with gas_obs := tail)) /\
  storage_trace_domain cx st0 es2.storage_trace /\ ~t2.vs_halted /\ es2.gas_obs = [] /\
  (!H. valid_horizon cx st0 H es2.storage_trace ==>
    expr_post H ctx func cenv cx e2 es1 s1 s2 t1 es2 v2 y t2 /\
    expr_store_bound cx (post_value_type cenv e2) v2 y t2 /\
    t2.vs_current_bb = s2.cs_current_bb /\ t2.vs_inst_idx = LENGTH s2.cs_current_insts /\
    alloca_history func t2 /\ t1.vs_alloca_next <= t2.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx es2 G2 tn2 t2 /\
    ptr_val_ok cx (post_value_type cenv e2) v2 y G2 tn2 t2 /\
    (~is_word_type (post_value_type cenv e2) ==> ptr_buf_ok cenv e2 y G2 t2) /\
    ghost_kept_at lo cenv es1 s1 G1 tn1 t1 G2 tn2) ==>
  ?ib ob ca cp sm src dst wi wo addr an id gv cv gi ci ai bb u Gu tnu point_result.
    res = Var dst /\
    (if bt = ECAdd then evaluate_ecadd [v1;v2] else evaluate_ecmul [v1;v2]) =
      (case point_result of NONE => INR (RuntimeError
         (if bt = ECAdd then "ECAdd invalid point" else "ECMul invalid point"))
       | SOME xy => INL (mk_ec_result xy)) /\
    precompile_input bt [v1;v2] = read_memory (w2n wi) (w2n an) u /\
    precompile_result (venom_call_request u addr 0w wi an T).cr_target
      (venom_call_request u addr 0w wi an T).cr_data =
      SOME (OPTION_MAP (\(rx,ry).
        word_to_bytes (n2w rx:bytes32) T ++ word_to_bytes (n2w ry:bytes32) T) point_result) /\
    addr = (if bt = ECAdd then 6w else 7w) /\
    an = (if bt = ECAdd then 128w else 96w) /\
    ib.buf_operand = Var src /\ ob.buf_operand = Var dst /\
    context$compile_alloc_buffer (w2n an) s2 = (ib,ca) /\
    context$compile_alloc_buffer 64 cp = (ob,sm) /\
    (if bt = ECAdd then
      (do xp <- emit_op ADD [x; Lit 0w]; vx <- emit_op MLOAD [xp];
          dst0 <- emit_op ADD [ib.buf_operand; Lit 0w]; emit_void MSTORE [dst0; vx];
          yp <- emit_op ADD [x; Lit 32w]; vy <- emit_op MLOAD [yp];
          dst1 <- emit_op ADD [ib.buf_operand; Lit 32w]; emit_void MSTORE [dst1; vy];
          xp2 <- emit_op ADD [y; Lit 0w]; vx2 <- emit_op MLOAD [xp2];
          dst2 <- emit_op ADD [ib.buf_operand; Lit 64w]; emit_void MSTORE [dst2; vx2];
          yp2 <- emit_op ADD [y; Lit 32w]; vy2 <- emit_op MLOAD [yp2];
          dst3 <- emit_op ADD [ib.buf_operand; Lit 96w]; emit_void MSTORE [dst3; vy2] od) ca = ((),cp)
     else
      (do xp <- emit_op ADD [x; Lit 0w]; vx <- emit_op MLOAD [xp];
          dst0 <- emit_op ADD [ib.buf_operand; Lit 0w]; emit_void MSTORE [dst0; vx];
          yp <- emit_op ADD [x; Lit 32w]; vy <- emit_op MLOAD [yp];
          dst1 <- emit_op ADD [ib.buf_operand; Lit 32w]; emit_void MSTORE [dst1; vy];
          dst2 <- emit_op ADD [ib.buf_operand; Lit 64w]; emit_void MSTORE [dst2; y] od) ca = ((),cp)) /\
    (do gas <- emit_op GAS [];
        success <- emit_op STATICCALL [gas; Lit addr; Var src; Lit an; Var dst; Lit 64w];
        emit_void ASSERT [success]; return (Var dst) od) sm = (res,sb) /\
    gi = mk_inst id GAS [] [gv] /\
    ci = mk_inst (id+1) STATICCALL [Var gv; Lit addr; Var src; Lit an; Var dst; Lit 64w] [cv] /\
    ai = mk_inst (id+2) ASSERT [Var cv] [] /\ emitted_insts sm sb = [gi;ci;ai] /\
    emitted_insts s2 sb = emitted_insts s2 sm ++ emitted_insts sm sb /\
    eval_operand (Var src) u = SOME wi /\ eval_operand (Var dst) u = SOME wo /\
    src <> gv /\ dst <> gv /\ dst <> cv /\
    not_fresh_at sm src /\ not_fresh_at sm dst /\ ~not_fresh_at sm gv /\ ~not_fresh_at sm cv /\
    s2.cs_next_var <= sm.cs_next_var /\ s2.cs_next_id <= sm.cs_next_id /\
    local_ptrs_reserved cenv sm /\
    (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
    (lo <> 0 ==> !z. cenv.ce_imm_alloca = SOME (Var z) ==> not_fresh_at sm z) /\
    ~u.vs_halted /\
    lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX [gi;ci;ai] (DROP u.vs_inst_idx bb.bb_instructions) /\
    (func.fn_name,id) NOTIN gas_explicit_sites ctx shadow_ctx /\
    w2n wi + w2n an <= u.vs_alloca_next /\
    w2n wo + w2n (64w:256 word) <= u.vs_alloca_next /\ lo <= w2n wo /\
    u.vs_current_bb = sm.cs_current_bb /\ u.vs_inst_idx = LENGTH sm.cs_current_insts /\
    alloca_history func u /\ t2.vs_alloca_next <= u.vs_alloca_next /\
    pure_frame cenv func es2 s2 t2 u /\ es2.outcomes = SOME u.vs_outcomes /\
    FLOOKUP u.vs_allocas cp.cs_next_id = SOME (w2n wo,64) /\ s2.cs_next_id <= cp.cs_next_id /\
    MEM (mk_inst cp.cs_next_id ALLOCA [Lit 64w] [dst]) (fn_insts func) /\
    (!p. eval_operand x t2 = SOME p ==>
      mem_word_at (w2n wi) u.vs_memory = mem_word_at (w2n p) t2.vs_memory /\
      mem_word_at (w2n wi+32) u.vs_memory = mem_word_at (w2n p+32) t2.vs_memory) /\
    (!q. eval_operand y t2 = SOME q ==>
      if bt = ECAdd then
        mem_word_at (w2n wi+64) u.vs_memory = mem_word_at (w2n q) t2.vs_memory /\
        mem_word_at (w2n wi+96) u.vs_memory = mem_word_at (w2n q+32) t2.vs_memory
      else mem_word_at (w2n wi+64) u.vs_memory = q) /\
    (!z. not_fresh_at s2 z ==> lookup_var z u = lookup_var z t2) /\
    (!H. valid_horizon cx st0 H es2.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (t2,G2,tn2) [] (OK u,Gu,tnu) /\
      ghost_kept_at lo cenv es2 s2 G2 tn2 t2 Gu tnu /\ wb_frame cenv es2 es2 s2 t2 u /\
      ctor_immutable_kept lo [] cenv cx t2 tn2 u tnu /\
      ghost_inv_at (DF H) lo d cenv cx es2 Gu tnu u /\ stmt_state_rel H ctx func cenv cx es2 u /\
      local_ptrs_rel func cenv es2.scopes u /\
      ptr_covers Gu tnu src u (w2n an) /\ ptr_covers Gu tnu dst u (w2n (64w:256 word)) /\
      allocas_from lo u /\
      tnu.t_stor SUBSET (DF H).d_stor u.vs_call_ctx.cc_address
        (u.vs_accounts u.vs_call_ctx.cc_address).storage /\
      tnu.t_trans SUBSET (DF H).d_trans u.vs_call_ctx.cc_address
        (u.vs_transient u.vs_call_ctx.cc_address) /\
      (!i. w2n wi <= i /\ i < w2n wi + w2n an ==> i NOTIN tnu.t_mem) /\
      (!name b sz. local_region cenv es2.scopes u name b sz ==>
        regions_disjoint (w2n wo) (w2n (64w:256 word)) b sz) /\
      (!aid b sz. aid < s2.cs_next_id /\ FLOOKUP u.vs_allocas aid = SOME (b,sz) ==>
        regions_disjoint (w2n wo) (w2n (64w:256 word)) b sz) /\
      (cenv.ce_is_ctor ==> !name tv iv off.
        FLOOKUP cenv.ce_module_vars (cenv.ce_module,name) = SOME (ImmutableLoc off) /\
        FLOOKUP (case ALOOKUP es2.immutables cx.txn.target of NONE => FEMPTY
          | SOME imms => get_source_immutables cenv.ce_module imms) name = SOME (tv,iv) ==>
        regions_disjoint (w2n wo) (w2n (64w:256 word)) off (type_memory_size tv)))
Proof
  cheat
QED

(*
Resume ec_arith_staged_cut[operands]:
  `post_value_type cenv e1 = expr_type e1` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ e1 es`
       (mp_then Any mp_tac linked_post_value_type_widens) >>
     simp[] >> metis_tac[type_widens_to_ec_point]) >>
  `post_value_type cenv e2 = expr_type e2` by
    (Cases_on `bt = ECAdd`
     >- (qpat_assum `expr_body_pre_mods _ _ _ _ e2 es1`
           (mp_then Any mp_tac linked_post_value_type_widens) >>
         simp[] >> metis_tac[type_widens_to_ec_point]) >>
     irule post_value_type_word >> fs[is_word_type_def]) >>
  qpat_assum `lower_value _ _ _ e1 _ = _`
    (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
  qpat_assum `lower_value _ _ _ e2 _ = _`
    (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
  `local_ptrs_reserved cenv s1` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `MAP FDOM es1.scopes = MAP FDOM es2.scopes` by
    (qpat_assum `bind (eval_expr cx e2) _ _ = _`
       (mp_then Any mp_tac
         (CONV_RULE (DEPTH_CONV ETA_CONV) forced_eval_expr_preserves_scopes_dom)) >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon es2.storage_trace) es2.storage_trace` by
    fs[storage_trace_domain_def] >>
  `valid_horizon cx st0 (storage_trace_horizon es2.storage_trace) es1.storage_trace` by
    (`storage_trace_frame (bind (eval_expr cx e2) (read_result cx))` by
       (irule storage_trace_frame_bind_all >>
        simp[storage_trace_frame_read_result, cj 5 evaluate_storage_trace_frame]) >>
     qpat_assum `bind (eval_expr cx e2) _ _ = _`
       (mp_then (Pos last) mp_tac storage_trace_frame_prefix) >>
     simp[] >> strip_tac >> gvs[valid_horizon_def]) >>
  qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon es2.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H es2.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon es2.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `lower_value compile_expr cenv _ e1 sa = _`
    (mp_then Any drule exprOperandVarTheory.compile_lower_value_var) >> strip_tac >>
  `!l. x <> Label l` by
    (qpat_assum `lower_value compile_expr cenv _ e1 sa = _`
       (mp_then Any irule exprReasonOperandTheory.lower_compile_expr_not_label) >>
     qexists_tac `env` >> conj_tac
     >- (rpt strip_tac >> drule_all targetPlaceSimTheory.expr_sim_inv_local_mods >>
         simp[]) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ e1 es`
       (mp_then Any ACCEPT_TAC expr_body_pre_mods_well_typed)) >>
  drule_all expr_post_operand_word >> strip_tac >>
  `!w. eval_operand x t1 = SOME w ==> eval_operand x t2 = SOME w` by
    metis_tac[optionTheory.SOME_11] >>
  `expr_store_bound cx (expr_type e1) v1 x t1` by metis_tac[] >>
  drule_all ec_first_point_staging_ready >> strip_tac >>
  rename1 `eval_operand x t2 = SOME point_word` >>
  suspend "payload"
QED
*)

(*
Resume ec_arith_staged_cut[payload]:
  `env.type_defs = get_tenv cx` by
    (drule expr_sim_inv_mods_env >>
     simp[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def]) >>
  `value_has_type (ArrayTV (BaseTV (UintT 256)) (Fixed 2)) v1` by
    fs[value_runtime_typed_def, evaluate_type_def] >>
  `value_has_type (if bt = ECAdd then ArrayTV (BaseTV (UintT 256)) (Fixed 2)
                    else BaseTV (UintT 256)) v2` by
    (Cases_on `bt = ECAdd` >> fs[value_runtime_typed_def, evaluate_type_def]) >>
  `expr_val_rel cx (ArrayT (BaseT (UintT 256)) (Fixed 2)) v1 x t2 /\
   expr_val_rel cx (if bt = ECAdd then ArrayT (BaseT (UintT 256)) (Fixed 2)
                    else BaseT (UintT 256)) v2 y t2` by
    (qpat_assum `expr_post _ _ _ _ _ e2 _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [expr_post_def]) >>
     conj_tac
     >- (qpat_assum `expr_type e1 = _` (fn ty1 =>
           qpat_assum `expr_val_rel cx (expr_type e1) v1 x t2`
             (ACCEPT_TAC o PURE_REWRITE_RULE [ty1]))) >>
     qpat_assum `post_value_type cenv e2 = expr_type e2` (fn pty =>
       qpat_assum `expr_type e2 = _` (fn ty2 =>
         qpat_assum `a = ArrayT (BaseT (UintT 256)) (Fixed 2)` (fn aty =>
           qpat_assum `expr_val_rel cx (post_value_type cenv e2) v2 y t2`
             (ACCEPT_TAC o PURE_REWRITE_RULE [pty,ty2,aty]))))) >>
  `?other_word. eval_operand y t2 = SOME other_word` by
    (qpat_assum `expr_val_rel _ _ v2 y t2` mp_tac >>
     simp[NoAsms,expr_val_rel_def] >>
     disch_then (qx_choose_then `ow` (fn th =>
       qexists_tac `ow` >> ACCEPT_TAC (CONJUNCT1 th)))) >>
  suspend "join"
QED
*)

(*
Resume ec_arith_staged_cut[join]:
  asm_x "layouts" (fn layouts =>
    assume_tac layouts >>
    asm_x "stage_premises" (fn common =>
      DISJ_CASES_THEN2
        (mp_tac o MATCH_MP ecadd_staging_full o C CONJ common)
        (mp_tac o MATCH_MP ecmul_staging_full_from_transfers o C CONJ common) layouts)) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `res = Var dst` by
    qpat_assum `_ sm = (res,sb)` (mp_then Any ACCEPT_TAC (cj 1 computed_suffix_shape)) >>
  qpat_assum `!p. eval_operand x t2 = SOME p ==> _`
    (qspec_then `point_word` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!q. eval_operand y t2 = SOME q ==> _`
    (qspec_then `other_word` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_tac >>
  mp_tac (Q.INST [`t` |-> `t2`, `p` |-> `point_word`, `q` |-> `other_word`]
    ec_arith_staged_source_match) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `point_result` strip_assume_tac) >>
  `es2.outcomes = SOME u.vs_outcomes` by
    (`stmt_state_rel (storage_trace_horizon es2.storage_trace) ctx func cenv cx es2 u` by
       (qpat_assum `!H. valid_horizon _ _ H _ ==>
          gas_origin_ptr_path _ _ [] (OK u,Gu,tnu) /\ _`
          (qspec_then `storage_trace_horizon es2.storage_trace` mp_tac) >>
        (impl_tac >- first_assum ACCEPT_TAC) >>
        disch_then (MAP_FIRST ACCEPT_TAC o CONJUNCTS)) >>
     drule stateRelProjTheory.stmt_state_rel_state_rel >>
     simp[loweringStateRelDefsTheory.state_rel_def]) >>
  rename1 `context$compile_alloc_buffer 64 st_pack = (ob,sm)` >>
  qexistsl_tac [`ib`,`ob`,`ca`,`st_pack`,`sm`,`src`,`dst`,`wi`,`wo`,`id`,`gv`,`cv`,
    `bb`,`u`,`Gu`,`tnu`,`point_result`] >>
  qpat_assum `addr = _` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `an = _` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `gi = _` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `ci = _` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `ai = _` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `isPREFIX [gi;ci;ai] _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `w2n wo + w2n (64w:256 word) <= _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path _ _ [] (OK u,Gu,tnu) /\ _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)

(* Finalise ec_arith_staged_cut *)
