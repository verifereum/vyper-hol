(* Three-child full composition, conditional on the modular suffix interface. *)
Theory bodyFullBuiltinWordModCompose
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull bodyFullShared gasOutcomeFullCompose
  bodyFullBuiltinWordModPost bodyFullGhostFrame bodyFullBuiltinWordPowCompose
  exprSimWordBuiltins exprSimSource exprSimHypsDefs exprLowering
  compileEnv exprLoweringProps vyperTyping vyperTypeSystem list finite_map
  gasShadowCompileStmtHelpers gasShadowState builtinMath fragExec wordArgsPtr
  bodyFullIfExpReach bodyFullSimProjection
  bodyFullBuiltinWordModRead bodyFullBuiltinWordModPrepare bodyFullBuiltinWordModResult
  bodyFullExprModsProjection bodyFullPostsMods exprSimFullBundleProps
  bodyFullWordNotSource bodyCreateOperandReplay exprBodyPreProps
  gasOutcomeFullIntroMods vyperStorageFootprint vyperStorageTrace
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]

val _ = Parse.hide "body";

Theorem modular_sim_full_from_suffix:
  (!DF lo explicit ctx func PG d cenv cx st0 ee sm sb bt x y z op t G1 tn1 ann ts (va:bytes32) (vb:bytes32) (vc:bytes32).
    (bt = AddMod \/ bt = MulMod) /\
    (if bt = AddMod then compile_addmod else compile_mulmod) x y z sm = (op,sb) /\
    eval_operand x t = SOME va /\ eval_operand y t = SOME vb /\
    eval_operand z t = SOME vc /\
    op_taint tn1 x = {} /\ op_taint tn1 y = {} /\ op_taint tn1 z = {} /\
    fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ local_ptrs_reserved cenv sm /\
    (!q sz. cenv.ce_return_buf = SOME (PtrVar (Var q) sz) ==> not_fresh_at sm q) /\
    (!q sz. cenv.ce_return_pc = SOME (PtrVar (Var q) sz) ==> not_fresh_at sm q) /\
    ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts /\ alloca_history func t /\
    storage_trace_domain cx st0 ee.storage_trace /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee t /\
      ghost_inv_at (DF H) lo d cenv cx ee G1 tn1 t) ==>
    ?r t' G2 tn2.
      (vc = 0w ==>
        r = Abort Revert_abort t' /\ G2 = G1 /\ tn2 = tn1 /\
        builtin_result cx ee.accounts ann bt ts
          [IntV (&w2n va); IntV (&w2n vb); IntV (&w2n vc)] =
          INR (Error (RuntimeError (if bt = AddMod then
            "AddMod division by zero" else "MulMod division by zero"))) /\
        exit_result r /\
        expr_exit (builtin_result cx ee.accounts ann bt ts
          [IntV (&w2n va); IntV (&w2n vb); IntV (&w2n vc)]) r) /\
      (vc <> 0w ==>
        r = OK t' /\
        builtin_result cx ee.accounts ann bt ts
          [IntV (&w2n va); IntV (&w2n vb); IntV (&w2n vc)] =
          INL (IntV (&w2n ((if bt = AddMod then addmod else mulmod) va vb vc))) /\
        eval_operand op t' = SOME ((if bt = AddMod then addmod else mulmod) va vb vc) /\
        op_taint tn2 op = {} /\ op_prov G2 op = NONE /\
        ~t'.vs_halted /\ t'.vs_current_bb = sb.cs_current_bb /\
        t'.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func t' /\
        t'.vs_alloca_next = t.vs_alloca_next /\ t'.vs_allocas = t.vs_allocas /\
      t'.vs_fmp = t.vs_fmp /\
        t'.vs_memory = t.vs_memory /\ t'.vs_call_ctx = t.vs_call_ctx /\
        t'.vs_accounts = t.vs_accounts /\ t'.vs_transient = t.vs_transient /\
        t'.vs_immutables = t.vs_immutables /\
        t'.vs_gas_readings = t.vs_gas_readings /\
        tn2.t_mem = tn1.t_mem /\ tn2.t_stor = tn1.t_stor /\
        tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm /\
        (!q. not_fresh_at sm q ==>
          lookup_var q t' = lookup_var q t /\
          FLOOKUP G2 q = FLOOKUP G1 q /\
          op_taint tn2 (Var q) = op_taint tn1 (Var q)) /\
        (ghost_sites_placed ctx G1 t ==> ghost_sites_placed ctx G2 t') /\
        ghost_kept_at lo cenv ee sm G1 tn1 t G2 tn2) /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
          (t,G1,tn1) [] (r,G2,tn2) /\
        (vc <> 0w ==>
          stmt_state_rel H ctx func cenv cx ee t' /\
          ghost_inv_at (DF H) lo d cenv cx ee G2 tn2 t'))) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
    (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es.
      (~is_word_type (expr_type e) ==>
        !tvt. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME tvt ==>
          type_memory_size tvt = 0) /\
      expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es /\
      (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op,sb)) /\
      (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
      expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es) /\
    (bt = AddMod \/ bt = MulMod) /\
    (builtin_args_length_ok bt (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin a bt args) es /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin a bt args) es
Proof
  disch_then (mk_asm "suffix") >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "vv") mp_tac) >>
  rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> disch_tac >>
  qpat_x_assum `contract_inv _ _ _ _ _ /\ _` (CONJUNCTS_THEN assume_tac) >>
  drule_all_then strip_assume_tac modular_read_types >>
  qpat_x_assum `args = _` SUBST_ALL_TAC >> qpat_x_assum `a = _` SUBST_ALL_TAC >>
  `body_exprs_full_ok_mods mods exps cx [e1;e2;e3]` by
    (first_x_assum irule >> gvs[vyperContextTheory.builtin_args_length_ok_def]) >>
  conj_asm1_tac
  >- suspend "value" >>
  asm_x "vv" match_mp_tac >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def] >>
  conj_tac
  >- (gen_tac >> Cases_on `compile_expr cenv ty (Builtin (BaseT (UintT 256)) bt [e1;e2;e3]) sa` >>
      drule_at Any compile_word_builtin_stack >> simp[] >> strip_tac >> simp[]) >>
  rpt gen_tac >> strip_tac >> drule_then ACCEPT_TAC eval_expr_builtin_value
QED

Resume modular_sim_full_from_suffix[value]:
  pure_rewrite_tac[expr_sim_full_def] >> rpt gen_tac >>
  rpt (disch_then (CONJUNCTS_THEN2 assume_tac mp_tac)) >> disch_tac >>
  drule_all_then strip_assume_tac modular_read_geometry >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >>
     irule (SIMP_RULE bool_ss [AND_IMP_INTRO] (SPEC_ALL body_inv_no_phi_mods)) >>
     qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
     qexists `func` >> simp[]) >>
  `!e ee. MEM e [e1;e2;e3] /\ expr_sim_inv_mods mods cenv cx env ee ==>
          expr_body_pre_mods mods cenv cx env e ee` by
    (rpt gen_tac >> strip_tac >> irule expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _` (irule_at Any) >>
     gvs[]) >>
  `expr_body_pre_mods mods cenv cx env e1 es` by
    (drule expr_body_pre_mods_inv >> simp[]) >>
  `body_expr_full_ok_mods mods exps cx e1` by
    fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  `!e ee. body_expr_full_ok_mods mods exps cx e /\
          body_const_cells_agree mods cx env ee /\
          expr_body_pre_mods mods cenv cx env e ee ==>
          expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e ee` by
    (rpt gen_tac >> strip_tac >> simp[GSYM expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     qpat_assum `module_body_inv _ _ _ _ _` (irule_at Any) >>
     qexistsl [`exps`,`env`] >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e1 es` by simp[] >>
  `expr_sim_full_hypotheses (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e1 es (st0,sa,s1,shadow_sa,sh1,x,s0,G0,tn0)` by
    (drule expr_body_pre_mods_gas_admissible >>
     simp[expr_sim_full_hypotheses_def,expr_sim_full_code_def] >>
     disch_tac >> rpt gen_tac >> strip_tac >>
     qpat_assum `!fn inst s. frag_reachable _ _ s0 _ _ _ ==> _`
       (fn th => first_assum (ACCEPT_TAC o MATCH_MP (SPEC_ALL th)))) >>
  drule modular_bind_eval_action >> disch_then (fn th => REWRITE_TAC[th]) >>
  simp[] >> irule modular_bind_read >>
  qpat_assum `expr_sim_full_hypotheses _ _ _ _ e1 es _` (irule_at Any) >> simp[] >> rpt conj_tac
  >~ [`storage_trace_frame _`]
  >- (rpt gen_tac >> BETA_TAC >>
      rpt (irule storage_trace_frame_bind_all >> simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame] >> gen_tac) >>
      simp[modular_bind_eval_tail_frame]) >>
  qx_genl_tac [`marks1`,`v1`,`ee1`,`G1`,`tn1`,`t1`] >> BETA_TAC >> strip_tac >>
  suspend "read2"
QED

Resume modular_sim_full_from_suffix[read2]:
  qpat_assum `!tail. bind (eval_expr cx e1) _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE std_ss [APPEND_NIL])) >>
  drule_all_then
    (CONJUNCTS_THEN2 assume_tac
       (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN assume_tac))) modular_read_source >>
  `expr_body_pre_mods mods cenv cx env e2 ee1` by simp[] >>
  `body_exprs_full_ok_mods mods exps cx [e2;e3]` by
    (qpat_assum `body_exprs_full_ok_mods mods exps cx [e1;e2;e3]`
       (mp_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     strip_tac >> first_assum irule >> first_assum ACCEPT_TAC) >>
  `body_expr_full_ok_mods mods exps cx e2` by
    fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e2 ee1` by simp[] >>
  `valid_horizon cx st0 (storage_trace_horizon ee1.storage_trace) ee1.storage_trace` by
    fs[storage_trace_domain_def] >>
  `expr_sim_full_hypotheses (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e2 ee1 (st0,s1,s2,sh1,sh2,y,t1,G1,tn1)` by
    (irule modular_read_next_entry >>
     qpat_assum `expr_sim_full_hypotheses _ _ _ _ e1 es _` (irule_at Any) >>
     qexistsl [`v1`,`marks1`,`storage_trace_horizon ee1.storage_trace`] >>
     simp[] >> irule expr_body_pre_mods_gas_admissible >>
     qexistsl [`cenv`,`env`,`mods`] >> simp[]) >>
  irule modular_bind_read >>
  qpat_assum `expr_sim_full_hypotheses _ _ _ _ e2 ee1 _` (irule_at Any) >> simp[] >> rpt conj_tac
  >~ [`storage_trace_frame _`]
  >- (rpt gen_tac >> BETA_TAC >>
      irule storage_trace_frame_bind_all >> simp[stmtSimAugAssignTheory.augassign_rhs_trace_frame,modular_bind_eval_tail_frame]) >>
  qx_genl_tac [`marks2`,`v2`,`ee2`,`G2`,`tn2`,`t2`] >> BETA_TAC >> strip_tac >>
  suspend "read3"
QED

Resume modular_sim_full_from_suffix[read3]:
  qpat_assum `!tail. bind (eval_expr cx e2) _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE std_ss [APPEND_NIL])) >>
  qpat_assum `bind (eval_expr cx e2) _ _ = _`
    (mp_then Any mp_tac modular_read_source) >> simp[] >>
  disch_then (qspecl_then [`mods`,`env`,`cenv`] mp_tac) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
               (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN assume_tac))) >>
  `expr_body_pre_mods mods cenv cx env e3 ee2` by simp[] >>
  `body_exprs_full_ok_mods mods exps cx [e3]` by
    (qpat_assum `body_exprs_full_ok_mods mods exps cx [e2;e3]`
       (mp_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     strip_tac >> first_assum irule >> first_assum ACCEPT_TAC) >>
  `body_expr_full_ok_mods mods exps cx e3` by
    fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e3 ee2` by simp[] >>
  `valid_horizon cx st0 (storage_trace_horizon ee2.storage_trace) ee2.storage_trace` by
    fs[storage_trace_domain_def] >>
  `expr_sim_full_hypotheses (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty e3 ee2 (st0,s2,s3,sh2,sh3,z,t2,G2,tn2)` by
    (irule modular_read_next_entry >>
     qpat_assum `expr_sim_full_hypotheses _ _ _ _ e2 ee1 _` (irule_at Any) >>
     qexistsl [`v2`,`marks2`,`storage_trace_horizon ee2.storage_trace`] >>
     simp[] >> irule expr_body_pre_mods_gas_admissible >>
     qexistsl [`cenv`,`env`,`mods`] >> simp[]) >>
  irule modular_bind_read >>
  qpat_assum `expr_sim_full_hypotheses _ _ _ _ e3 ee2 _` (irule_at Any) >>
  simp[modular_bind_eval_tail_frame] >>
  qx_genl_tac [`marks3`,`v3`,`ee3`,`G3`,`tn3`,`t3`] >> BETA_TAC >> strip_tac >>
  suspend "suffix"
QED

Resume modular_sim_full_from_suffix[suffix]:
  qpat_assum `!tail. bind (eval_expr cx e3) _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE std_ss [APPEND_NIL])) >>
  qpat_assum `bind (eval_expr cx e3) _ _ = _`
    (mp_then Any mp_tac modular_read_source) >> simp[] >>
  disch_then (qspecl_then [`mods`,`env`,`cenv`] mp_tac) >> simp[] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee3.storage_trace) ee3.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee1.storage_trace ==> expr_sim_full_post _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H ee2.storage_trace ==> expr_sim_full_post _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H ee3.storage_trace ==> expr_sim_full_post _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `expr_sim_full_post _ _ _ e1 _ _ _ _ _ _ _`
    (mp_then Any mp_tac modular_word_readback) >> simp[] >> strip_tac >>
  qpat_assum `expr_sim_full_post _ _ _ e2 _ _ _ _ _ _ _`
    (mp_then Any mp_tac modular_word_readback) >> simp[] >> strip_tac >>
  qpat_assum `expr_sim_full_post _ _ _ e3 _ _ _ _ _ _ _`
    (mp_then Any mp_tac modular_word_readback) >> simp[] >> strip_tac >>
  qpat_assum `lower_value _ _ _ e1 sa = _`
    (mp_then Any mp_tac expr_body_pre_mods_lower_value_word_shape) >> simp[is_word_type_def] >>
  disch_then (qspecl_then [`mods`,`es`,`env`,`cx`] mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `lower_value _ _ _ e2 s1 = _`
    (mp_then Any mp_tac expr_body_pre_mods_lower_value_word_shape) >> simp[is_word_type_def] >>
  disch_then (qspecl_then [`mods`,`ee1`,`env`,`cx`] mp_tac) >> simp[] >> strip_tac >>
  `!q. x = Var q ==> not_fresh_at s2 q` by
    (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists `s1` >> simp[]) >>
  `eval_operand x t2 = SOME (val_to_w256 v1) /\ op_taint tn2 x = {}` by
    (qpat_assum `expr_sim_full_post _ _ _ e2 _ _ _ _ _ _ _`
       (irule o MATCH_MP modular_word_transport) >> simp[]) >>
  `eval_operand x t3 = SOME (val_to_w256 v1) /\ op_taint tn3 x = {}` by
    (qpat_assum `expr_sim_full_post _ _ _ e3 _ _ _ _ _ _ _`
       (irule o MATCH_MP modular_word_transport) >> simp[]) >>
  `eval_operand y t3 = SOME (val_to_w256 v2) /\ op_taint tn3 y = {}` by
    (qpat_assum `expr_sim_full_post _ _ _ e3 _ _ _ _ _ _ _`
       (irule o MATCH_MP modular_word_transport) >> simp[]) >>
  qpat_assum `expr_sim_full_hypotheses _ _ _ _ e3 ee2 _`
    (strip_assume_tac o MATCH_MP modular_next_root_frame) >>
  qpat_assum `expr_sim_full_post _ _ _ e3 _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP modular_post_suffix_fields) >>
  `!H. valid_horizon cx st0 H ee3.storage_trace ==>
       stmt_state_rel H ctx func cenv cx ee3 t3 /\ ghost_inv_at (DF H) lo d cenv cx ee3 G3 tn3 t3` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H ee3.storage_trace ==> expr_sim_full_post _ _ _ _ _ _ _ _ _ _ _`
       (drule_then (strip_assume_tac o MATCH_MP modular_post_suffix_fields)) >> simp[]) >>
  suspend "result"
QED

Resume modular_sim_full_from_suffix[result]:
  asm_x "suffix" (qspecl_then [`DF`,`lo`,`gas_explicit_sites ctx shadow_ctx`,`ctx`,`func`,`PG`,
                                `d`,`cenv`,`cx`,`st0`,`ee3`] assume_tac) >>
  pop_assum (fn th =>
    qpat_assum `(if bt = AddMod then compile_addmod else compile_mulmod) x y z s3 = _`
      (mp_then Any mp_tac th)) >>
  disch_then (qspecl_then [`t3`,`G3`,`tn3`,`BaseT (UintT 256)`,
      `[BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)]`,
      `val_to_w256 v1`,`val_to_w256 v2`,`val_to_w256 v3`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `rout` (qx_choose_then `tout`
    (qx_choose_then `G4` (qx_choose_then `tn4` strip_assume_tac)))) >>
  `ee3 with gas_obs := [] = ee3` by
    (qpat_assum `ee3.gas_obs = []` (rewrite_tac o single o SYM) >> simp[]) >>
  irule gas_outcome_full_mods_intro >>
  qexistsl [`G4`,`ee3`,`[]`,`rout`,
    `builtin_result cx ee3.accounts (BaseT (UintT 256)) bt
      [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)] [v1;v2;v3]`,`tn4`] >>
  conj_tac >- simp[gasSummaryTheory.gas_explicit_def] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qx_gen_tac `Hfin` >> strip_tac >> simp[] >>
  qabbrev_tac `bresult = builtin_result cx ee3.accounts (BaseT (UintT 256)) bt
    [BaseT (UintT 256);BaseT (UintT 256);BaseT (UintT 256)] [v1;v2;v3]` >>
  `rout = OK tout /\
    expr_sim_full_post (DF,lo,d,ctx,func) cenv cx (Builtin (BaseT (UintT 256)) bt [e1;e2;e3])
      (es,sa,sb,s0,op,G0,tn0) Hfin bresult ee3 G4 tn4 tout \/
    rout = Abort Revert_abort tout /\ exit_result rout /\
    expr_exit bresult rout /\ halt_exit Hfin cx ee3 bresult rout` by
    (qpat_assum `!H. valid_horizon _ _ H ee3.storage_trace ==> expr_sim_full_post _ _ _ _ _ _ _ _ _ _ _`
       (qspec_then `Hfin` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (mk_asm "last_post") >>
     qpat_assum `expr_sim_full_post _ _ _ e1 _ _ _ _ _ _ _` (fn p1 =>
     qpat_assum `expr_sim_full_post _ _ _ e2 _ _ _ _ _ _ _` (fn p2 =>
     asm_x "last_post" (fn p3 => qpat_assum `valid_horizon _ _ Hfin _` (fn h =>
       irule (MATCH_MP (MATCH_MP (MATCH_MP (MATCH_MP modular_parent_result_at p1) p2) p3) h))))) >>
     simp[Abbr `bresult`,arithmeticTheory.GREATER_EQ] >> rpt conj_tac
     >- (qpat_assum `bind (eval_expr cx e1) _ _ = _` (irule_at Any)) >>
     qexistsl [`val_to_w256 v1`,`val_to_w256 v2`,`val_to_w256 v3`] >>
     simp[] >> conj_tac
     >- (strip_tac >>
         qpat_assum `val_to_w256 v3 <> 0w ==> _` (drule_then strip_assume_tac) >>
         simp[bodyPtrDefsTheory.ctor_immutable_kept_def] >>
         first_assum (drule_then ACCEPT_TAC)) >>
     strip_tac >> qpat_assum `val_to_w256 v3 = 0w ==> _`
       (fn th => qpat_assum `val_to_w256 v3 = 0w`
         (fn wz => mp_tac (REWRITE_RULE [wz] (MP th wz)))) >>
     strip_tac >> gvs[]) >>
  pop_assum strip_assume_tac
  >- (disj1_tac >> qexists `tout` >> simp[] >>
      qpat_x_assum `expr_sim_full_post _ _ _ (Builtin _ _ _) _ _ _ _ _ _ _` mp_tac >>
      simp[expr_sim_full_post_def,expr_sim_full_endpoint_def,AC CONJ_ASSOC CONJ_COMM,
           loweringPostsTheory.post_value_type_word,vyperASTTheory.expr_type_def,is_word_type_def]) >>
  disj2_tac >> simp[createSizeExitTheory.create_size_exit_ok_def]
QED

Finalise modular_sim_full_from_suffix
