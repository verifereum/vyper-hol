(* Two-child word builtin composition under the suffix interface. *)
Theory bodyFullBuiltinWordPowCompose
Ancestors
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull bodyFullShared gasOutcomeFullCompose
  contextRawReachable unitMemInv bodyFullIfExpReach
  exprSimWordBuiltins exprSimShift exprSimSource gasShadowCompileStmtHelpers
  fragGasSeqPtr bodyFullGhostFrame bodyFullBuiltinWordPowPost wordArgsPtr
  gasExemptCert vyperStorageTrace exprSimWordArgs exprLoweringProps
  exprSimHypsDefs exprLowering vyperAST vyperTypeSystem valueEncoding list finite_map words
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  exprBodyPreProps bodyFullWordNotSource[qualified] bodyInvCodeProps
  bodyFullBopOperandEntry bodyFullValueBindExitPath gasOutcomeFullIntroMods
  exprSimAbiDecodeCompose[qualified] bodyFullHashKeccakFixed[qualified]
  bodyGhostSiteFragment compilerInstructionSuffix stateRelProj builtinMath venomInst
  ctorCallFreeRules ctorCallFreeOps

val _ = Parse.hide "body";

Theorem binary_word_builtin_sim_full_from_suffix:
  !bt. (bt = PowMod256 \/ bt = Shift) ==>
  (!DF lo explicit ctx func PG d cenv cx st0 ee sm sb x y op t G1 tn1 ann ta tb tva tvb va vb.
  well_typed_builtin_app ann bt [ta;tb] /\
  evaluate_type (get_tenv cx) ta = SOME tva /\ value_has_type tva va /\
  evaluate_type (get_tenv cx) tb = SOME tvb /\ value_has_type tvb vb /\
  (if bt = Shift then compile_shift x y (is_signed_type ta) (is_signed_type tb)
   else compile_pow_mod256 x y) sm = (op,sb) /\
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
    builtin_result cx ee.accounts ann bt [ta;tb] [va;vb] = INL v /\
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
      ghost_inv_at (DF H) lo d cenv cx ee G2 tn2 t')) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a args es.
    (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es.
       (~is_word_type (expr_type e) ==>
        !tvt. evaluate_type (get_tenv cx) (lowered_value_type cenv e) =
                SOME tvt ==> type_memory_size tvt = 0) /\
       expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es /\
       (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op,sb)) /\
       (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
       expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es) /\
    (builtin_args_length_ok bt (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
    expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a bt args) es /\
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a bt args) es
Proof
  gen_tac >> disch_tac >>
  disch_then (markerLib.mk_asm "suffix") >>
  rpt gen_tac >> strip_tac >>
  `well_typed_builtin_app a bt (MAP expr_type args)` by
    (drule expr_body_pre_mods_well_typed >> simp[well_typed_expr_def]) >>
  `LENGTH args = 2` by
    (qpat_assum `bt = PowMod256 \/ bt = Shift` strip_assume_tac >>
     gvs[well_typed_builtin_app_def, MAP_EQ_CONS, LENGTH_MAP]) >>
  qpat_x_assum `LENGTH args = 2`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [LENGTH_EQ_NUM_compute]) >>
  gnvs[] >>
  rename1 `expr_body_pre_mods mods cenv cx env (Builtin a bt [x0;x0']) es` >>
  `builtin_args_length_ok bt 2 /\ gas_shadow_builtin bt = bt /\
    (!n. bt <> Slice n) /\ is_word_type a /\
    is_int_type (expr_type x0) /\ is_int_type (expr_type x0')` by
    (qpat_assum `bt = PowMod256 \/ bt = Shift` strip_assume_tac >>
     gvs[well_typed_builtin_app_def, compileEnvTheory.is_word_type_def,
         vyperContextTheory.builtin_args_length_ok_def, gasShadowTheory.gas_shadow_builtin_def]) >>
  `word_value_type (expr_type x0) /\ word_value_type (expr_type x0')` by
    simp[exprSimHypsDefsTheory.word_value_type_def, vyperTypeSystemTheory.is_numeric_type_def] >>
  `is_word_type (expr_type x0) /\ is_word_type (expr_type x0')` by
    (conj_tac
     >- qpat_assum `word_value_type (expr_type x0)`
          (ACCEPT_TAC o CONJUNCT1 o MATCH_MP exprSimSourceTheory.word_value_type_word) >>
     qpat_assum `word_value_type (expr_type x0')`
       (ACCEPT_TAC o CONJUNCT1 o MATCH_MP exprSimSourceTheory.word_value_type_word)) >>
  `body_exprs_full_ok_mods mods exps cx [x0;x0']` by simp[] >>
  `expr_body_pre_mods mods cenv cx env x0 es` by
    (irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
     conj_tac >- metis_tac[expr_body_pre_mods_inv] >>
     qexistsl [`a`, `[x0;x0']`, `bt`, `es`] >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx (if bt = Shift then expr_type x0 else ty) x0 es` by
    (irule bop_operand_sim_full_mods >>
     qexistsl [`env`, `exps`, `mods`, `cenv.ce_module`, `tops`] >>
     fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  conj_asm1_tac
  >- (PURE_REWRITE_TAC[expr_sim_full_def] >> rpt gen_tac >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
      drule_all lower_value_binary_word_builtin >> strip_tac >>
      `cs_extends sa s1 /\ cs_extends s1 s2` by
        (conj_tac
         >- qpat_assum `lower_value compile_expr _ _ _ sa = (_,s1)`
              (ACCEPT_TAC o CONJUNCT1 o
               MATCH_MP (CONJUNCT2 exprLoweringPropsTheory.compile_expr_grows)) >>
         qpat_assum `lower_value compile_expr _ _ _ s1 = (_,s2)`
           (ACCEPT_TAC o CONJUNCT1 o
            MATCH_MP (CONJUNCT2 exprLoweringPropsTheory.compile_expr_grows))) >>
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
        (Builtin a bt
          [gas_shadow_expr x0; gas_shadow_expr x0']) shadow_sa = (op,shadow_sb)` by
        (qpat_assum `gas_shadow_builtin bt = bt` (fn same =>
           qpat_assum `lower_value _ (gas_shadow_env T cenv) _ _ shadow_sa = _`
             (ACCEPT_TAC o PURE_REWRITE_RULE
               [gasShadowTheory.gas_shadow_expr_def, listTheory.MAP, same]))) >>
      drule_at (Pat `lower_value _ _ _ (Builtin _ _ _) shadow_sa = _`)
        lower_value_binary_word_builtin >> simp[] >> strip_tac >>
      rename1 `lower_value compile_expr _ _ (gas_shadow_expr x0) shadow_sa = (shadow_x,shadow_s1)` >>
      rename1 `lower_value compile_expr _ _ (gas_shadow_expr x0') shadow_s1 = (shadow_y,shadow_s2)` >>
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
      gnvs[] >>
      rename1 `lower_value compile_expr cenv _ x0 sa = (x,s1)` >>
      rename1 `lower_value compile_expr cenv _ x0' s1 = (y,s2)` >>
      `cs_extends shadow_sa shadow_s1 /\ cs_extends shadow_s1 shadow_s2` by
        (conj_tac
         >- qpat_assum `lower_value compile_expr _ _ _ shadow_sa = (_,shadow_s1)`
              (ACCEPT_TAC o CONJUNCT1 o
               MATCH_MP (CONJUNCT2 exprLoweringPropsTheory.compile_expr_grows)) >>
         qpat_assum `lower_value compile_expr _ _ _ shadow_s1 = (_,shadow_s2)`
           (ACCEPT_TAC o CONJUNCT1 o
            MATCH_MP (CONJUNCT2 exprLoweringPropsTheory.compile_expr_grows))) >>
      `cs_extends shadow_s1 shadow_sb` by
        (irule compileEnvTheory.cs_extends_trans >> qexists_tac `shadow_s2` >>
         asm_simp_tac bool_ss []) >>
      `fn_has_code shadow_sa shadow_s1 shadow_func /\
       fn_has_code shadow_s1 shadow_s2 shadow_func` by
        (drule_all (Q.SPECL [`shadow_sa`,`shadow_s1`,`shadow_sb`,`shadow_func`]
           fragExecTheory.fn_has_code_split) >> strip_tac >>
         drule_all (Q.SPECL [`shadow_s1`,`shadow_s2`,`shadow_sb`,`shadow_func`]
           fragExecTheory.fn_has_code_split) >> simp[]) >>
      qpat_x_assum `expr_sim_full F _ _ _ _ x0 es`
        (mp_tac o ONCE_REWRITE_RULE [expr_sim_full_def]) >>
      disch_then (qspecl_then [`st0`, `sa`, `s1`, `shadow_sa`, `shadow_s1`,
                              `x`, `s0`, `G0`, `tn0`] mp_tac) >>
      `gas_admissible (bind (eval_expr cx x0) (read_result cx)) expr_res_ok es` by
        metis_tac[expr_body_pre_mods_value_admissible] >>
      (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
      `bind (eval_expr cx (Builtin a bt [x0;x0']))
          (read_result cx) =
       bind (bind (eval_expr cx x0) (read_result cx))
         (\v. bind (bind (eval_expr cx x0') (read_result cx))
           (\w ee. (builtin_result cx ee.accounts a bt
                       [expr_type x0;expr_type x0'] [v;w],ee)))` by
        (`eval_exprs cx [] = return []` by
           simp[FUN_EQ_THM, exprSimWordArgsTheory.eval_exprs_nil, vyperStateTheory.return_def] >>
         qpat_assum `bt = PowMod256 \/ bt = Shift` strip_assume_tac >>
         simp[exprSimWordArgsTheory.eval_expr_builtin_action,
              vyperContextTheory.is_self_codesize_def,
              exprSimWordArgsTheory.eval_exprs_cons_action,
              vyperContextTheory.builtin_args_length_ok_def,
              vyperInterpreterTheory.precompile_builtin_def,
              vyperInterpreterTheory.code_slice_source_def,
              exprSimWordArgsTheory.eval_exprs_nil,
              vyperStateTheory.bind_assoc, vyperStateTheory.bind_return]) >>
      once_asm_rewrite_tac[] >>
      qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ HeadP HeadR` >>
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
          >- (simp[Abbr `HeadP`] >> rpt gen_tac >>
              disch_then (qx_choose_then `v` (assume_tac o CONJUNCT1)) >>
              qexists_tac `v` >> first_assum ACCEPT_TAC) >>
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
         simp[] >> qexistsl [`a`, `[x0;x0']`, `bt`, `es`] >> simp[]) >>
      drule_all (REWRITE_RULE [exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs]
        bop_second_operand_source_mods) >> strip_tac >>
      `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
         cenv cx (if bt = Shift then expr_type x0' else ty) x0' mid` by
        (MATCH_MP_TAC (Q.INST [`env` |-> `env`, `exps` |-> `exps`,
           `mods` |-> `mods`, `src` |-> `cenv.ce_module`, `tops` |-> `tops`]
           bop_operand_sim_full_mods) >>
         qpat_assum `(mid with gas_obs := []) = mid`
           (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th])) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `gas_admissible (bind (eval_expr cx x0') (read_result cx)) expr_res_ok mid` by
        metis_tac[expr_body_pre_mods_value_admissible] >>
      `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
        fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ x0 _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _`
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
      qpat_x_assum `expr_sim_full F _ _ _ _ x0' mid`
        (mp_tac o ONCE_REWRITE_RULE [expr_sim_full_def]) >>
      disch_then (qspecl_then [`st0`,`s1`,`s2`,`shadow_s1`,`shadow_s2`,
                              `y`,`t`,`G1`,`tn1`] mp_tac) >>
      (impl_tac >- (simp[] >> rpt strip_tac
          >~ [`dalloca_fmp_headroom _ _`]
          >- (qpat_assum `!fn inst s. frag_reachable ctx func t fn inst s ==> _`
                (drule_then ACCEPT_TAC)) >>
          qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ x0 _ _ _ _ _ _ _ _ /\ _`
            (qspec_then `H` (drule_then
              (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]))) >>
          first_assum ACCEPT_TAC)) >>
      strip_tac >>
      qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ (mid,t,G1,tn1) TailP TailR` >>
      irule gas_outcome_full_mods_bind_value_exit_path >> rpt conj_tac
      >~ [`storage_trace_frame (bind (eval_expr cx x0') _)`]
      >- (irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
      >~ [`!v. storage_trace_frame (_ v)`]
      >- simp[storage_trace_frame_def] >>
      qexistsl [`TailP`, `TailR`] >> reverse conj_tac
      >- (asm_rewrite_tac[] >> conj_tac
          >- (simp[Abbr `TailP`] >> rpt strip_tac >>
              qpat_assum `res = INL _` SUBST1_TAC >> simp[NoAsms]) >>
          simp[Abbr `HeadR`, Abbr `TailR`] >> rpt gen_tac >> Cases_on `res` >>
          simp[exprSimDefsTheory.expr_exit_INL]) >>
      BETA_TAC >> qx_genl_tac [`marks2`,`w`,`fin`,`G2`,`tn2`,`t2`] >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H fin.storage_trace ==> TailP _ _ _ _ _ _`
        mp_tac >> simp[Abbr `TailP`] >> strip_tac >>
      suspend "suffix") >>
  qpat_x_assum `!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es. _ ==> expr_vv_sim_full F _ _ _ _ _ _`
    match_mp_tac >>
  simp[vyperASTTheory.expr_type_def] >>
  conj_tac
  >- (gen_tac >>
      qmatch_goalsub_abbrev_tac `compile_expr cenv ty ee sa` >>
      Cases_on `compile_expr cenv ty ee sa` >> fs[Abbr `ee`] >>
      drule_at Any compile_binary_word_builtin_stack >> simp[] >>
      strip_tac >> gvs[] >> metis_tac[]) >>
  rpt strip_tac >> drule_then ACCEPT_TAC eval_expr_builtin_value
QED

Resume binary_word_builtin_sim_full_from_suffix[suffix]:
  `valid_horizon cx st0 (storage_trace_horizon fin.storage_trace) fin.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ x0' _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon fin.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `fin with gas_obs := [] = fin` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  qpat_assum `!tail. bind (eval_expr cx x0') _ _ = _`
    (qspec_then `[]` (assume_tac o PURE_REWRITE_RULE [APPEND_NIL])) >>
  `?tva. evaluate_type (get_tenv cx) (expr_type x0) = SOME tva /\
      value_has_type tva v` by
    (qpat_assum `bind (eval_expr cx x0) _ _ = (INL v,_)`
       (mp_then (Pat `bind _ _ _ = _`) mp_tac
         bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value) >>
     simp[] >> metis_tac[]) >>
  `?tvb. evaluate_type (get_tenv cx) (expr_type x0') = SOME tvb /\
      value_has_type tvb w` by
    (qpat_assum `bind (eval_expr cx x0') _ _ = (INL w,_)`
       (mp_then (Pat `bind _ _ _ = _`) mp_tac
         bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value) >>
     simp[] >> metis_tac[]) >>
  `word_value v /\ word_value w` by
    (qpat_assum `word_value_type (expr_type x0)` mp_tac >>
     qpat_assum `word_value_type (expr_type x0')` mp_tac >>
     qpat_assum `evaluate_type _ (expr_type x0) = SOME tva` mp_tac >>
     qpat_assum `evaluate_type _ (expr_type x0') = SOME tvb` mp_tac >>
     qpat_assum `value_has_type tva v` mp_tac >>
     qpat_assum `value_has_type tvb w` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[exprSimSourceTheory.word_value_type_typed]) >>
  `eval_operand x t = SOME (val_to_w256 v)` by
    (qpat_assum `expr_post _ _ _ _ _ x0 _ _ _ _ _ _ x t`
       (mp_then Any mp_tac exprSimWordArgsTheory.expr_post_word_operand) >>
     simp[]) >>
  `eval_operand y t2 = SOME (val_to_w256 w)` by
    (qpat_assum `expr_post _ _ _ _ _ x0' _ _ _ _ _ _ y t2`
       (mp_then Any mp_tac exprSimWordArgsTheory.expr_post_word_operand) >>
     simp[]) >>
  `(!z. x = Var z ==> not_fresh_at s1 z) /\ (!l. x <> Label l)` by
    (qpat_assum `lower_value compile_expr cenv _ x0 sa = (x,s1)`
       (mp_then Any (qspecl_then [`mods`,`es`,`env`,`cx`] mp_tac)
         bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand x t2 = SOME (val_to_w256 v)` by
    (match_mp_tac (Q.SPECL [`x`,`s1`,`t`,`t2`,`val_to_w256 v`]
       exprBopSimPropsTheory.eval_operand_frame) >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `expr_post _ _ _ _ _ x0' _ _ _ _ _ _ y t2`
       (ACCEPT_TAC o cj 6 o REWRITE_RULE [loweringPostsTheory.expr_post_def])) >>
  `op_taint tn1 x = {} /\ op_taint tn2 y = {}` by
    (conj_tac
     >- qpat_assum `ptr_val_ok _ _ _ x _ tn1 _`
          (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def]) >>
     qpat_assum `ptr_val_ok _ _ _ y _ tn2 _`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def])) >>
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
    (conj_tac
     >- (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `s1.cs_next_var` >>
         conj_tac >> first_assum ACCEPT_TAC) >>
     irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `s1.cs_next_id` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `(!z sz. cenv.ce_return_buf = SOME (PtrVar (Var z) sz) ==> not_fresh_at s2 z) /\
   (!z sz. cenv.ce_return_pc = SOME (PtrVar (Var z) sz) ==> not_fresh_at s2 z)` by
    (conj_tac >> rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists `sa` >> simp[] >> metis_tac[]) >>
  `(!z. x = Var z \/ y = Var z ==> not_fresh_at s2 z) /\
    op_prov G2 x = NONE /\ op_prov G2 y = NONE` by
    (qpat_assum `lower_value compile_expr cenv _ x0' s1 = _`
       (mp_then Any mp_tac bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape) >>
     simp[] >> strip_tac >>
     `op_prov G1 x = NONE /\ op_prov G2 y = NONE` by
       (conj_tac
        >- (qpat_assum `ptr_val_ok _ _ _ x G1 _ _`
              (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def]) >>
            qpat_assum `is_word_type (expr_type x0)` mp_tac >>
            POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
        qpat_assum `ptr_val_ok _ _ _ y G2 _ _`
          (mp_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_val_ok_def]) >>
        qpat_assum `is_word_type (expr_type x0')` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
     conj_tac
     >- (gen_tac >> strip_tac
         >- (irule loweringShapeDefsTheory.not_fresh_at_mono >> qexists_tac `s1` >>
             conj_tac >- first_assum ACCEPT_TAC >>
             first_assum (drule_then ACCEPT_TAC)) >>
         qpat_assum `!mods' es' env' cx'. expr_body_pre_mods _ _ _ _ x0' _ ==> _`
           (qspecl_then [`mods`,`mid with gas_obs := []`,`env`,`cx`]
             (drule_then (drule_then ACCEPT_TAC o CONJUNCT1)))) >>
     conj_tac
     >- (Cases_on `x` >> simp[NoAsms, ptrDisciplineTheory.op_prov_def] >>
         rename1 `FLOOKUP G2 z = NONE` >>
         `not_fresh_at s1 z` by
           (qpat_assum `!a. Var z = Var a ==> not_fresh_at s1 a`
              (qspec_then `z` (ACCEPT_TAC o SIMP_RULE bool_ss []))) >>
         qpat_assum `ghost_kept_at _ _ mid s1 _ _ t G2 tn2`
           (fn th => drule_then (once_rewrite_tac o single o CONJUNCT1)
             (CONJUNCT1 (REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def] th))) >>
         qpat_assum `op_prov G1 (Var z) = NONE`
           (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ptrDisciplineTheory.op_prov_def])) >>
     first_assum ACCEPT_TAC) >>
  markerLib.asm "suffix" (fn th =>
    qspecl_then [`DF`,`lo`,`gas_explicit_sites ctx shadow_ctx`,`ctx`,`func`,`PG`,
      `d`,`cenv`,`cx`,`st0`,`fin`,`s2`,`sb`,`x`,`y`,`op`,`t2`,`G2`,`tn2`,
      `a`,`expr_type x0`,`expr_type x0'`,`tva`,`tvb`,`v`,`w`] mp_tac th) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `rv` (qx_choose_then `u` (qx_choose_then `G3`
    (qx_choose_then `tn3` strip_assume_tac)))) >>
  suspend "parent"
QED

Resume binary_word_builtin_sim_full_from_suffix[parent]:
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
    (conj_tac
     >- qpat_assum `expr_post _ _ _ _ _ _ es sa s1 s0 mid _ _ t`
          (ACCEPT_TAC o MATCH_MP expr_post_frame) >>
     qpat_assum `expr_post _ _ _ _ _ _ mid s1 s2 t fin _ _ t2`
       (ACCEPT_TAC o MATCH_MP expr_post_frame)) >>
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
     (expr_accesses cenv.ce_modules (Builtin a bt [x0;x0']))
     cenv cx s0 tn0 t2 tn2` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_accesses_mono >> goal_assum (drule_at Any) >>
     simp[NoAsms, vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperTypeCallGraphTheory.int_calls_expr_def,
          MEM_nub, MEM_FLAT, MEM_MAP, MAP_APPEND, FLAT_APPEND] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[]) >>
  `ctor_immutable_kept lo
     (expr_accesses cenv.ce_modules (Builtin a bt [x0;x0']))
     cenv cx s0 tn0 u tn3` by
    (qpat_assum `u.vs_memory = t2.vs_memory` (fn mem =>
       qpat_assum `tn3.t_mem = tn2.t_mem` (fn taint =>
         PURE_REWRITE_TAC [bodyPtrDefsTheory.ctor_immutable_kept_def, mem, taint])) >>
     first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [bodyPtrDefsTheory.ctor_immutable_kept_def])) >>
  irule gas_outcome_full_mods_intro >>
  qexistsl [`G3`, `fin`, `[]`, `OK u`,
    `INL rv`, `tn3`] >>
  simp[gasSummaryTheory.gas_explicit_def] >> rpt strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H fin.storage_trace ==> gas_origin_ptr_path F _ _ [] (OK u,G3,tn3) /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `ghost_sites_placed ctx G3 u` by
    (`alloca_inv t2` by
       (qpat_assum `expr_post H ctx func cenv cx x0' mid s1 s2 t fin w y t2`
          (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
        qpat_assum `stmt_state_rel H ctx func cenv cx fin t2`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s2 sb)` by
       (rewrite_tac[loweringShapeDefsTheory.added_insts_def, GSYM state_inst_suffix_def] >>
        qpat_assum `(if bt = Shift then _ else _) s2 = (op,sb)`
          (once_rewrite_tac o single o GSYM o REWRITE_RULE [pairTheory.SND] o
           AP_TERM ``SND : operand # compile_state -> compile_state``) >>
        Cases_on `bt = Shift` >>
        FIRST [qpat_assum `bt = Shift` (fn eq => simp_tac bool_ss [eq]),
               qpat_assum `bt <> Shift` (fn ne => simp_tac bool_ss [ne])] >>
        FIRST (map (irule o BETA_RULE o Q.INST [`P` |-> `\opcode. opcode <> PARAM`])
          [outcomes_free_compile_shift_suffix, outcomes_free_compile_pow_mod256_suffix]) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `gas_origin_ptr_path F _ (t2,G2,tn2) [] (OK u,G3,tn3)`
       (fn path => mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
         (Q.INST [`ce` |-> `cenv`, `cx` |-> `cx`, `exps` |-> `exps`, `mods` |-> `mods`,
            `sa` |-> `s2`, `sb` |-> `sb`] ghost_sites_placed_compiled_fragment)) path)) >>
     simp[]) >>
  simp[loweringPostsTheory.post_value_type_word, vyperASTTheory.expr_type_def,
       bodyPtrDefsTheory.ptr_val_ok_def,
       exprSimMemDefsTheory.expr_store_bound_word, fragExecTheory.exit_result_def] >>
  conj_tac
  >- (`storage_well_formed_on cx fin (FST H)` by
        (qpat_assum `expr_post H ctx func cenv cx x0' mid s1 s2 t fin w y t2`
           (strip_assume_tac o PURE_REWRITE_RULE [loweringPostsTheory.expr_post_def]) >>
         first_assum ACCEPT_TAC) >>
      irule (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``, gamma |-> ``:256``]
        binary_word_builtin_parent_post) >>
      simp[] >>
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

Finalise binary_word_builtin_sim_full_from_suffix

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
         gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
           (t,G1,tn1) [] (OK t',G2,tn2) /\
         stmt_state_rel H ctx func cenv cx ee t' /\
         ghost_inv_at (DF H) lo d cenv cx ee G2 tn2 t')) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a args es.
    (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx ty e es.
       (~is_word_type (expr_type e) ==>
        !tvt. evaluate_type (get_tenv cx) (lowered_value_type cenv e) =
                SOME tvt ==> type_memory_size tvt = 0) /\
       expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es /\
       (!sa. ?t op sb. compile_expr cenv ty e sa = (StackValue t op,sb)) /\
       (!s tv s'. eval_expr cx e s = (INL tv,s') ==> ?v. tv = Value v) ==>
       expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
         cenv cx ty e es) /\
    (builtin_args_length_ok PowMod256 (LENGTH args) ==> body_exprs_full_ok_mods mods exps cx args) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a PowMod256 args) es ==>
    expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a PowMod256 args) es /\
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a PowMod256 args) es
Proof
  disch_then (markerLib.mk_asm "pow_suffix") >>
  rpt gen_tac >> strip_tac >>
  irule (SIMP_RULE (srw_ss()) []
    (Q.SPEC `PowMod256` binary_word_builtin_sim_full_from_suffix)) >>
  reverse (rpt conj_tac)
  >- (qexistsl_tac [`env`, `exps`, `mods`, `tops`] >> simp[])
  >- first_assum ACCEPT_TAC >>
  qx_genl_tac [`DF'`, `lo'`, `explicit`, `ctx'`, `func'`, `PG'`, `d'`, `cenv'`, `cx'`,
    `st0`, `ee`, `sm`, `sb`, `x`, `y`, `op`, `t`, `G1`, `tn1`,
    `ann`, `ta`, `tb`, `tva`, `tvb`, `va`, `vb`] >> strip_tac >>
  gvs[well_typed_builtin_app_def, vyperValueTheory.evaluate_type_def] >>
  `va = IntV (&w2n (val_to_w256 va)) /\
    vb = IntV (&w2n (val_to_w256 vb))` by
    (conj_tac >> irule (SRULE [] (Q.SPEC `256` uint_value_word_rep)) >>
     first_assum ACCEPT_TAC) >>
  markerLib.asm "pow_suffix" (fn th =>
    qspecl_then [`DF'`,`lo'`,`explicit`,`ctx'`,`func'`,`PG'`,`d'`,
      `cenv'`,`cx'`,`st0`,`ee`,`sm`,`sb`,`x`,`y`,`op`,`t`,`G1`,`tn1`,
      `BaseT (UintT 256)`,`[BaseT (UintT 256);BaseT (UintT 256)]`,
      `val_to_w256 va`,`val_to_w256 vb`] mp_tac th) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `u` (qx_choose_then `G2` (qx_choose_then `tn2` strip_assume_tac))) >>
  qpat_x_assum `va = IntV _` (fn hv => qpat_x_assum `vb = IntV _` (fn hw =>
    qpat_x_assum `builtin_result _ _ _ PowMod256 _ _ = _`
      (assume_tac o PURE_REWRITE_RULE [GSYM hv, GSYM hw]))) >>
  qexistsl_tac [`IntV (&w2n (word_exp (val_to_w256 va) (val_to_w256 vb)))`,
    `u`, `G2`, `tn2`] >>
  simp[loweringSliceTheory.word_value_def, valueEncodingTheory.val_to_w256_def,
       integer_wordTheory.i2w_w2n]
QED
