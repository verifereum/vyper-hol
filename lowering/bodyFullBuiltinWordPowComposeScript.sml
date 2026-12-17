(* Two-child PowMod256 composition under the agreed suffix interface. *)
Theory bodyFullBuiltinWordPowCompose
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull bodyFullShared gasOutcomeFullCompose
  contextRawReachable unitMemInv bodyFullIfExpReach
  exprSimWordBuiltins exprSimSource gasShadowCompileStmtHelpers
  fragGasSeqPtr bodyFullGhostFrame bodyFullBuiltinWordPowPost wordArgsPtr
  gasExemptCert vyperStorageTrace exprSimWordArgs exprLoweringProps
  exprSimHypsDefs exprLowering vyperAST vyperTypeSystem list finite_map words
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  exprBodyPreProps bodyFullWordNotSource[qualified] bodyInvCodeProps
  bodyFullBopOperandEntry bodyFullValueBindExitPath gasOutcomeFullIntroMods
  exprSimAbiDecodeCompose[qualified] bodyFullHashKeccakFixed[qualified]
  bodyGhostSiteFragment compilerInstructionSuffix stateRelProj builtinMath venomInst

val _ = Parse.hide "body";

Theorem pow_mod256_sim_full_from_suffix:
  (!DF lo explicit ctx func PG d cenv cx st0 ee sm sb x y op t G1 tn1 ann ts (va:bytes32) (vb:bytes32).
    compile_pow_mod256 x y sm = (op,sb) /\
    eval_operand x t = SOME va /\ eval_operand y t = SOME vb /\
    op_taint tn1 x = {} /\ op_taint tn1 y = {} /\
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
    ?t' G2 tn2.
      builtin_result cx ee.accounts ann PowMod256 ts
        [IntV (&w2n va); IntV (&w2n vb)] =
        INL (IntV (&w2n (word_exp va vb))) /\
      eval_operand op t' = SOME (word_exp va vb) /\
      op_taint tn2 op = {} /\ op_prov G2 op = NONE /\
      ~t'.vs_halted /\ t'.vs_current_bb = sb.cs_current_bb /\
      t'.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func t' /\
      t'.vs_alloca_next = t.vs_alloca_next /\ t'.vs_allocas = t.vs_allocas /\
      t'.vs_fmp = t.vs_fmp /\
      t'.vs_memory = t.vs_memory /\ t'.vs_call_ctx = t.vs_call_ctx /\
      t'.vs_accounts = t.vs_accounts /\ t'.vs_transient = t.vs_transient /\
      t'.vs_immutables = t.vs_immutables /\
      t'.vs_gas_readings = t.vs_gas_readings /\
      tn2.t_mem = tn1.t_mem /\ tn2.t_stor = tn1.t_stor /\
      tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm /\
      (!z. not_fresh_at sm z ==>
         lookup_var z t' = lookup_var z t /\
         FLOOKUP G2 z = FLOOKUP G1 z /\
         op_taint tn2 (Var z) = op_taint tn1 (Var z)) /\
      ghost_kept_at lo cenv ee sm G1 tn1 t G2 tn2 /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
         gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG)
           (t,G1,tn1) [] (OK t',G2,tn2) /\
         stmt_state_rel H ctx func cenv cx ee t' /\
         ghost_inv_at (DF H) lo d cenv cx ee G2 tn2 t')) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a args es.
    (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es.
       (~is_word_type (expr_type e) ==>
        !tvt. evaluate_type (get_tenv cx) (lowered_value_type cenv e) =
                SOME tvt ==> type_memory_size tvt = 0) /\
       expr_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es /\
       (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op,sb)) /\
       (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
       expr_vv_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es) /\
    (builtin_args_length_ok PowMod256 (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a PowMod256 args) es ==>
    expr_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a PowMod256 args) es /\
    expr_vv_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a PowMod256 args) es
Proof
  disch_then (markerLib.mk_asm "suffix") >>
  rpt gen_tac >> strip_tac >>
  `well_typed_builtin_app a PowMod256 (MAP expr_type args)` by
    (drule expr_body_pre_mods_well_typed >> simp[well_typed_expr_def]) >>
  drule (word_builtin_modular_types |> Q.SPECL [`a`, `PowMod256`] |> SIMP_RULE (srw_ss()) []) >>
  strip_tac >> gvs[MAP_EQ_CONS] >>
  `body_exprs_full_ok_mods mods exps cx [x0;x0']` by
    fs[vyperContextTheory.builtin_args_length_ok_def] >>
  `expr_body_pre_mods mods cenv cx env x0 es` by
    (irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
     conj_tac >- metis_tac[expr_body_pre_mods_inv] >>
     qexistsl [`BaseT (UintT 256)`, `[x0;x0']`, `PowMod256`, `es`] >> simp[]) >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx ty x0 es` by
    (irule bop_operand_sim_full_mods >>
     qexistsl [`env`, `exps`, `mods`, `cenv.ce_module`, `tops`] >>
     fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  conj_asm1_tac
  >- (rw[expr_sim_full_def] >>
      drule lower_value_pow_mod256 >> strip_tac >>
      `cs_extends sa s1 /\ cs_extends s1 s2` by
        metis_tac[CONJUNCT2 exprLoweringPropsTheory.compile_expr_grows] >>
      `cs_extends s2 sb` by
        metis_tac[builtinMathTheory.compile_pow_mod256_def,
                  exprSimAccountsTheory.emit_op_extends_next_var] >>
      `fn_has_code sa s1 func /\ fn_has_code s1 s2 func /\
       fn_has_code s2 sb func` by
        (`cs_extends s1 sb` by
           (irule compileEnvTheory.cs_extends_trans >> qexists_tac `s2` >> simp[]) >>
         `fn_has_code sa s1 func /\ fn_has_code s1 sb func` by
           (irule (Q.SPECL [`sa`, `s1`, `sb`, `func`]
              fragExecTheory.fn_has_code_split) >> simp[]) >>
         `fn_has_code s1 s2 func /\ fn_has_code s2 sb func` by
           (irule (Q.SPECL [`s1`, `s2`, `sb`, `func`]
              fragExecTheory.fn_has_code_split) >> simp[]) >>
         simp[]) >>
      `lower_value compile_expr (gas_shadow_env T cenv) ty
        (Builtin (BaseT (UintT 256)) PowMod256
          [gas_shadow_expr x0; gas_shadow_expr x0']) shadow_sa = (op,shadow_sb)` by
        gvs[gasShadowTheory.gas_shadow_expr_def, gasShadowTheory.gas_shadow_builtin_def] >>
      drule_at (Pat `lower_value _ _ _ (Builtin _ _ _) shadow_sa = _`)
        lower_value_pow_mod256 >> strip_tac >>
      rename1 `lower_value compile_expr _ ty (gas_shadow_expr x0) shadow_sa = (shadow_x,shadow_s1)` >>
      rename1 `lower_value compile_expr _ ty (gas_shadow_expr x0') shadow_s1 = (shadow_y,shadow_s2)` >>
      `shadow_x = x /\ gas_shadow_state s1 shadow_s1` by
        (irule gas_shadow_step >>
         qpat_assum `lower_value _ _ _ x0 sa = (x,s1)` (irule_at Any) >>
         qpat_assum `lower_value _ _ _ (gas_shadow_expr x0) shadow_sa = _`
           (irule_at Any) >>
         simp[] >> irule gas_shadow_stmt_lower_value_env) >>
      `shadow_y = y /\ gas_shadow_state s2 shadow_s2` by
        (irule gas_shadow_step >>
         qpat_assum `lower_value _ _ _ x0' s1 = (y,s2)` (irule_at Any) >>
         qpat_assum `lower_value _ _ _ (gas_shadow_expr x0') shadow_s1 = _`
           (irule_at Any) >>
         simp[] >> irule gas_shadow_stmt_lower_value_env) >>
      gvs[] >>
      rename1 `lower_value compile_expr cenv ty x0 sa = (x,s1)` >>
      rename1 `lower_value compile_expr cenv ty x0' s1 = (y,s2)` >>
      `cs_extends shadow_sa shadow_s1 /\ cs_extends shadow_s1 shadow_s2` by
        metis_tac[CONJUNCT2 exprLoweringPropsTheory.compile_expr_grows] >>
      `cs_extends shadow_s2 shadow_sb` by
        metis_tac[builtinMathTheory.compile_pow_mod256_def,
                  exprSimAccountsTheory.emit_op_extends_next_var] >>
      `cs_extends shadow_s1 shadow_sb` by
        metis_tac[compileEnvTheory.cs_extends_trans] >>
      `fn_has_code shadow_sa shadow_s1 shadow_func /\
       fn_has_code shadow_s1 shadow_s2 shadow_func` by
        (drule_all (Q.SPECL [`shadow_sa`,`shadow_s1`,`shadow_sb`,`shadow_func`]
           fragExecTheory.fn_has_code_split) >> strip_tac >>
         drule_all (Q.SPECL [`shadow_s1`,`shadow_s2`,`shadow_sb`,`shadow_func`]
           fragExecTheory.fn_has_code_split) >> simp[]) >>
      qpat_x_assum `expr_sim_full _ _ _ _ x0 es`
        (mp_tac o ONCE_REWRITE_RULE [expr_sim_full_def]) >>
      disch_then (qspecl_then [`st0`, `sa`, `s1`, `shadow_sa`, `shadow_s1`,
                              `x`, `s0`, `G0`, `tn0`] mp_tac) >>
      `gas_admissible (bind (eval_expr cx x0) (read_result cx)) expr_res_ok es` by
        metis_tac[expr_body_pre_mods_value_admissible] >>
      (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      `bind (eval_expr cx (Builtin (BaseT (UintT 256)) PowMod256 [x0;x0']))
          (read_result cx) =
       bind (bind (eval_expr cx x0) (read_result cx))
         (\v. bind (bind (eval_expr cx x0') (read_result cx))
           (\w ee. (builtin_result cx ee.accounts (BaseT (UintT 256)) PowMod256
                       [expr_type x0;expr_type x0'] [v;w],ee)))` by
        (`eval_exprs cx [] = return []` by
           simp[FUN_EQ_THM, exprSimWordArgsTheory.eval_exprs_nil, vyperStateTheory.return_def] >>
         simp[exprSimWordArgsTheory.eval_expr_builtin_action,
              vyperContextTheory.is_self_codesize_def,
              exprSimWordArgsTheory.eval_exprs_cons_action,
              vyperContextTheory.builtin_args_length_ok_def,
              vyperInterpreterTheory.precompile_builtin_def,
              vyperInterpreterTheory.code_slice_source_def,
              exprSimWordArgsTheory.eval_exprs_nil,
              vyperStateTheory.bind_assoc, vyperStateTheory.bind_return]) >>
      once_asm_rewrite_tac[] >>
      qmatch_asmsub_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ HeadP HeadR` >>
      irule gas_outcome_full_mods_bind_value_exit_path >> rpt conj_tac
      >~ [`storage_trace_frame (bind (eval_expr cx x0) _)`]
      >- (irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
      >~ [`!v. storage_trace_frame (_ v)`]
      >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >> conj_tac
          >- simp[storage_trace_frame_def] >>
          irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
      qexistsl [`HeadP`, `HeadR`] >> reverse conj_tac
      >- (asm_rewrite_tac[] >> conj_tac
          >- (simp[Abbr `HeadP`] >> metis_tac[]) >>
          simp[Abbr `HeadR`] >> rpt gen_tac >> Cases_on `res` >>
          simp[exprSimDefsTheory.expr_exit_INL]) >>
      BETA_TAC >> qx_genl_tac [`marks`,`v`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> HeadP _ _ _ _ _ _`
        mp_tac >> simp[Abbr `HeadP`] >> strip_tac >>
      `mid with gas_obs := [] = mid` by simp[vyperStateTheory.evaluation_state_component_equality] >>
      qpat_assum `!tail. bind _ _ _ = _`
        (qspec_then `[]` (assume_tac o PURE_REWRITE_RULE [APPEND_NIL])) >>
      `!ee. expr_sim_inv_mods mods cenv cx env ee ==>
         expr_body_pre_mods mods cenv cx env x0' ee` by
        (gen_tac >> strip_tac >> irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
         simp[] >> qexistsl [`BaseT (UintT 256)`, `[x0;x0']`, `PowMod256`, `es`] >> simp[]) >>
      drule_all (REWRITE_RULE [exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs]
        bop_second_operand_source_mods) >> strip_tac >>
      `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
         cenv cx ty x0' mid` by
        (irule bop_operand_sim_full_mods >> metis_tac[]) >>
      `gas_admissible (bind (eval_expr cx x0') (read_result cx)) expr_res_ok mid` by
        metis_tac[expr_body_pre_mods_value_admissible] >>
      `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
        fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ x0 _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path _ _ _ _`
        (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
        metis_tac[bodyFullIfExpReachTheory.body_inv_no_phi_mods] >>
      `!fn inst s. frag_reachable ctx func t fn inst s ==> dalloca_fmp_headroom inst s` by
        (drule bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
         simp[] >> metis_tac[]) >>
      qpat_assum `lower_value _ _ _ x0 sa = _`
        (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
      qpat_assum `lower_value _ _ _ x0' s1 = _`
        (mp_then Any strip_assume_tac (cj 2 exprLoweringPropsTheory.compile_expr_grows)) >>
      `return_buf_frame d cenv s1 t` by
        (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
         qpat_assum `return_buf_frame _ _ sa _` (irule_at Any) >>
         drule expr_post_frame >> simp[loweringPostsTheory.wb_frame_def]) >>
      `local_ptrs_reserved cenv s1` by
        metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
      `(!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at s1 z) /\
       (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at s1 z)` by
        (conj_tac >> rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
         qexists `sa` >> simp[] >> metis_tac[]) >>
      qpat_x_assum `expr_sim_full _ _ _ _ x0' mid`
        (mp_tac o ONCE_REWRITE_RULE [expr_sim_full_def]) >>
      disch_then (qspecl_then [`st0`,`s1`,`s2`,`shadow_s1`,`shadow_s2`,
                              `y`,`t`,`G1`,`tn1`] mp_tac) >>
      (impl_tac >- (simp[] >> rpt strip_tac >> metis_tac[loweringPostsTheory.expr_post_def])) >>
      strip_tac >>
      qmatch_asmsub_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ (mid,t,G1,tn1) TailP TailR` >>
      irule gas_outcome_full_mods_bind_value_exit_path >> rpt conj_tac
      >~ [`storage_trace_frame (bind (eval_expr cx x0') _)`]
      >- (irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
      >~ [`!v. storage_trace_frame (_ v)`]
      >- simp[storage_trace_frame_def] >>
      qexistsl [`TailP`, `TailR`] >> reverse conj_tac
      >- (asm_rewrite_tac[] >> conj_tac
          >- (simp[Abbr `TailP`] >> metis_tac[]) >>
          simp[Abbr `HeadR`, Abbr `TailR`] >> rpt gen_tac >> Cases_on `res` >>
          simp[exprSimDefsTheory.expr_exit_INL]) >>
      BETA_TAC >> qx_genl_tac [`marks2`,`w`,`fin`,`G2`,`tn2`,`t2`] >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H fin.storage_trace ==> TailP _ _ _ _ _ _`
        mp_tac >> simp[Abbr `TailP`] >> strip_tac >>
      suspend "suffix") >>
  qpat_x_assum `!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es. _ ==> expr_vv_sim_full _ _ _ _ _ _`
    match_mp_tac >>
  simp[vyperASTTheory.expr_type_def, compileEnvTheory.is_word_type_def] >>
  conj_tac
  >- (gen_tac >>
      qmatch_goalsub_abbrev_tac `compile_expr cenv ty ee sa` >>
      Cases_on `compile_expr cenv ty ee sa` >> fs[Abbr `ee`] >>
      drule_at Any compile_word_builtin_stack >> simp[] >>
      strip_tac >> gvs[] >> metis_tac[]) >>
  metis_tac[eval_expr_builtin_value]
QED

Resume pow_mod256_sim_full_from_suffix[suffix]:
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ x0' _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `fin with gas_obs := [] = fin` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  qpat_assum `!tail. bind (eval_expr cx x0') _ _ = _`
    (qspec_then `[]` (assume_tac o PURE_REWRITE_RULE [APPEND_NIL])) >>
  `value_has_type (BaseTV (UintT 256)) v /\ value_has_type (BaseTV (UintT 256)) w` by
    (conj_tac
     >- (qpat_assum `bind (eval_expr cx x0) _ _ = (INL v,_)`
          (mp_then (Pat `bind _ _ _ = _`) mp_tac
            bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value) >>
         simp[compileEnvTheory.is_word_type_def, vyperValueTheory.evaluate_type_def] >>
         metis_tac[]) >>
     qpat_assum `bind (eval_expr cx x0') _ _ = (INL w,_)`
       (mp_then (Pat `bind _ _ _ = _`) mp_tac
          bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value) >>
     simp[compileEnvTheory.is_word_type_def, vyperValueTheory.evaluate_type_def] >>
     metis_tac[]) >>
  `word_value v /\ word_value w` by
    (conj_tac
     >- (mp_tac (Q.SPECL [`BaseT (UintT 256)`, `get_tenv cx`,
                           `BaseTV (UintT 256)`, `v`] exprSimSourceTheory.word_value_type_typed) >>
         simp[vyperValueTheory.evaluate_type_def, exprSimHypsDefsTheory.word_value_type_def]) >>
     mp_tac (Q.SPECL [`BaseT (UintT 256)`, `get_tenv cx`,
                       `BaseTV (UintT 256)`, `w`] exprSimSourceTheory.word_value_type_typed) >>
     simp[vyperValueTheory.evaluate_type_def, exprSimHypsDefsTheory.word_value_type_def]) >>
  `eval_operand x t = SOME (val_to_w256 v)` by
    (qpat_assum `expr_post _ _ _ _ _ x0 _ _ _ _ _ _ x t`
       (mp_then Any mp_tac exprSimWordArgsTheory.expr_post_word_operand) >>
     simp[compileEnvTheory.is_word_type_def, vyperValueTheory.evaluate_type_def]) >>
  `eval_operand y t2 = SOME (val_to_w256 w)` by
    (qpat_assum `expr_post _ _ _ _ _ x0' _ _ _ _ _ _ y t2`
       (mp_then Any mp_tac exprSimWordArgsTheory.expr_post_word_operand) >>
     simp[compileEnvTheory.is_word_type_def, vyperValueTheory.evaluate_type_def]) >>
  `(!z. x = Var z ==> not_fresh_at s1 z) /\ (!l. x <> Label l)` by
    (qpat_assum `lower_value compile_expr cenv ty x0 sa = (x,s1)`
       (mp_then Any mp_tac bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape) >>
     simp[compileEnvTheory.is_word_type_def] >> metis_tac[]) >>
  `eval_operand x t2 = SOME (val_to_w256 v)` by
    (Cases_on `x` >> gvs[venomStateTheory.eval_operand_def] >>
     fs[loweringPostsTheory.expr_post_def] >> metis_tac[]) >>
  `op_taint tn1 x = {} /\ op_taint tn2 y = {}` by
    metis_tac[bodyPtrDefsTheory.ptr_val_ok_def] >>
  `op_taint tn2 x = {}` by
    (Cases_on `x`
     >~ [`op_taint tn2 (Var _) = {}`]
     >- (rename1 `op_taint tn2 (Var z) = {}` >>
         qpat_assum `ghost_kept_at _ _ mid s1 _ _ t G2 tn2`
           (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
         strip_tac >>
         qpat_assum `!a. not_fresh_at s1 a ==> _ /\ op_taint tn2 (Var a) = _`
           (qspec_then `z` mp_tac) >> simp[]) >>
     simp[ptrDisciplineTheory.op_taint_def]) >>
  `local_ptrs_reserved cenv s2` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  `!H. valid_horizon cx st0 H fin.storage_trace ==>
     stmt_state_rel H ctx func cenv cx fin t2 /\
     ghost_inv_at (DF H) lo d cenv cx fin G2 tn2 t2` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     strip_tac >> fs[loweringPostsTheory.expr_post_def]) >>
  `sa.cs_next_var <= s2.cs_next_var /\ sa.cs_next_id <= s2.cs_next_id` by
    metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  `(!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at s2 z) /\
   (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at s2 z)` by
    (conj_tac >> rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists `sa` >> simp[] >> metis_tac[]) >>
  markerLib.asm "suffix" (fn th =>
    qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
      (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `compile_pow_mod256 x y s2 = (op,sb)` (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `eval_operand x t2 = SOME _` (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `eval_operand y t2 = SOME _` (mp_then Any mp_tac th)) >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`,
      `BaseT (UintT 256)`, `[BaseT (UintT 256); BaseT (UintT 256)]`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `u` (qx_choose_then `G3`
    (qx_choose_then `tn3` strip_assume_tac))) >>
  `v = IntV (&w2n (val_to_w256 v))` by
    (irule uint_value_word_rep >> qexists `256` >> simp[]) >>
  `w = IntV (&w2n (val_to_w256 w))` by
    (irule uint_value_word_rep >> qexists `256` >> simp[]) >>
  `builtin_result cx fin.accounts (BaseT (UintT 256)) PowMod256
      [BaseT (UintT 256);BaseT (UintT 256)] [v;w] =
    INL (IntV (&w2n (word_exp (val_to_w256 v) (val_to_w256 w))))` by
    (qpat_x_assum `builtin_result _ _ _ PowMod256 _ _ = _` mp_tac >>
     qpat_assum `v = IntV _` (fn hv => qpat_assum `w = IntV _` (fn hw =>
       pure_rewrite_tac[GSYM hv, GSYM hw])) >> simp[]) >>
  suspend "parent"
QED

Resume pow_mod256_sim_full_from_suffix[parent]:
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx x0) _ _ = (INL v,_)`
      (mp_then (Pat `bind _ _ _ = _`) mp_tac
        (REWRITE_RULE [ETA_THM] forced_eval_expr_preserves_scopes_dom)) >> simp[]) >>
  `MAP FDOM mid.scopes = MAP FDOM fin.scopes` by
    (qpat_assum `bind (eval_expr cx x0') _ _ = (INL w,_)`
      (mp_then (Pat `bind _ _ _ = _`) mp_tac
        (REWRITE_RULE [ETA_THM] forced_eval_expr_preserves_scopes_dom)) >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM fin.scopes` by simp[] >>
  `storage_trace_frame (bind (eval_expr cx x0) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) es.storage_trace` by
    (qpat_assum `bind (eval_expr cx x0) _ _ = (INL v,_)`
      (mp_then (Pat `f st = (res,st')`) mp_tac
        vyperStorageFootprintTheory.valid_horizon_frame) >> simp[]) >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
      (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  `wb_frame cenv es mid sa s0 t /\ wb_frame cenv mid fin s1 t t2` by
    metis_tac[expr_post_frame] >>
  `wb_frame cenv es fin sa s0 t2` by
    (irule (INST_TYPE [alpha |-> ``:256``] wb_frame_trans) >> simp[] >> conj_tac
     >- (qexistsl [`mid`, `s1`, `t`] >> simp[]) >>
     qexistsl [`storage_trace_horizon mid.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2` by
    (irule (INST_TYPE [beta |-> ``:256``] wordArgsPtrTheory.ghost_kept_at_wb_trans) >> simp[] >> conj_tac
     >- (qexistsl [`storage_trace_horizon mid.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl [`G1`, `mid`, `mid`, `t`, `s1`, `tn1`] >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G3 tn3` by
    (irule (INST_TYPE [beta |-> ``:256``] wordArgsPtrTheory.ghost_kept_at_wb_trans) >> simp[] >> conj_tac
     >- (qexistsl [`storage_trace_horizon mid.storage_trace`, `ctx`, `cx`, `func`] >> simp[]) >>
     qexistsl [`G2`, `fin`, `fin`, `t2`, `s2`, `tn2`] >> simp[]) >>
  `ctor_immutable_kept lo
     (expr_accesses cenv.ce_modules x0 ++ expr_accesses cenv.ce_modules x0')
     cenv cx s0 tn0 t2 tn2` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_append >> qexistsl_tac [`t`,`tn1`] >> simp[]) >>
  `ctor_immutable_kept lo
     (expr_accesses cenv.ce_modules (Builtin (BaseT (UintT 256)) PowMod256 [x0;x0']))
     cenv cx s0 tn0 t2 tn2` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_accesses_mono >> goal_assum (drule_at Any) >>
     simp[NoAsms, vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperTypeCallGraphTheory.int_calls_expr_def,
          MEM_nub, MEM_FLAT, MEM_MAP, MAP_APPEND, FLAT_APPEND] >>
     metis_tac[]) >>
  `ctor_immutable_kept lo
     (expr_accesses cenv.ce_modules (Builtin (BaseT (UintT 256)) PowMod256 [x0;x0']))
     cenv cx s0 tn0 u tn3` by
    (qpat_assum `u.vs_memory = t2.vs_memory` (fn mem =>
       qpat_assum `tn3.t_mem = tn2.t_mem` (fn taint =>
         PURE_REWRITE_TAC [bodyPtrDefsTheory.ctor_immutable_kept_def, mem, taint])) >>
     first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [bodyPtrDefsTheory.ctor_immutable_kept_def])) >>
  irule gas_outcome_full_mods_intro >>
  qexistsl [`G3`, `fin`, `[]`, `OK u`,
    `INL (IntV (&w2n (word_exp (val_to_w256 v) (val_to_w256 w))))`, `tn3`] >>
  simp[gasSummaryTheory.gas_explicit_def] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> gas_origin_ptr_path _ _ [] (OK u,G3,tn3) /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `ghost_sites_placed ctx G3 u` by
    (`alloca_inv t2` by
       (qpat_assum `expr_post H ctx func cenv cx x0' mid s1 s2 t fin w y t2`
          (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
        qpat_assum `stmt_state_rel H ctx func cenv cx fin t2`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     `emit_op Exp [x;y] s2 = (op,sb)` by fs[compile_pow_mod256_def] >>
     drule added_insts_emit_op >> strip_tac >>
     qpat_assum `gas_origin_ptr_path _ (t2,G2,tn2) [] (OK u,G3,tn3)`
       (fn path => mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
         (Q.INST [`ce` |-> `cenv`, `cx` |-> `cx`, `exps` |-> `exps`, `mods` |-> `mods`,
            `sa` |-> `s2`, `sb` |-> `sb`] ghost_sites_placed_compiled_fragment)) path)) >>
     fs[mk_inst_def, ci_mono_def]) >>
  simp[loweringPostsTheory.post_value_type_word, vyperASTTheory.expr_type_def,
       compileEnvTheory.is_word_type_def, bodyPtrDefsTheory.ptr_val_ok_def,
       exprSimMemDefsTheory.expr_store_bound_word, fragExecTheory.exit_result_def] >>
  conj_tac
  >- (`storage_well_formed_on cx fin (FST H)` by
        (qpat_assum `expr_post H ctx func cenv cx x0' mid s1 s2 t fin w y t2`
           (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
         first_assum ACCEPT_TAC) >>
      irule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``, gamma |-> ``:256``]
        pow_mod256_parent_post) >>
      simp[compileEnvTheory.is_word_type_def, loweringSliceTheory.word_value_def,
           valueEncodingTheory.val_to_w256_def, integer_wordTheory.i2w_w2n] >>
      conj_tac
      >- (qexists `storage_trace_horizon mid.storage_trace` >> first_assum ACCEPT_TAC) >>
      qexistsl [`storage_trace_horizon mid.storage_trace`, `H`,
                `mid`, `s1`, `s2`, `t`, `t2`, `v`, `w`, `x`, `y`] >> simp[] >>
      rpt strip_tac >>
      qpat_assum `!z. not_fresh_at s2 z ==> lookup_var z u = _ /\ _`
        (drule_then strip_assume_tac) >> simp[]) >>
  strip_tac >>
  qpat_assum `stmt_state_rel H ctx func cenv cx fin u`
    (mp_tac o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
  simp[]
QED

Finalise pow_mod256_sim_full_from_suffix
