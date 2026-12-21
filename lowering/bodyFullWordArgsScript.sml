(* Joint evaluation of word argument lists with per-member readiness. *)
Theory bodyFullWordArgs
Ancestors
  bodyFullPreds bodySimFull gasOutcomeFullCompose bodyFullIfExpReach
  bodyFullShadowBodyInv
  exprSimPrecompiles exprSimWordArgs wordArgsPtr exprSimSource exprSimHyps
  exprLoweringProps gasShadowCompileStmtHelpers gasShadowState
  bodyPtrDefs loweringPosts vyperStorageTrace vyperStorageFootprint
  vyperEvalExprPreservesScopesDom fragGasOriginPtr fragGasOrigin
  fragGasPath fragGasMode fragExec gasExemptCert gasSummaryCompose
  vyperInterpreter vyperState venomState list finite_map pred_set
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified]
  bodyFullPostsMods gasOutcomeFullBindMods gasOutcomeFullMapMods gasExemptCertMods
  bodyAppendLocalSource bodyCreateOperandReplay bodyFullBopRestWordSource
  exprBodyPreProps bodySimStmtFacts fragGasOriginPtrExec bodyMemoryDefs

Theorem ci_mono_lower_word_args:
  !todo sa sb ops. lower_word_args cenv tyf todo sa = (ops,sb) ==> ci_mono sa sb
Proof
  Induct >> simp[lower_word_args_nil,ci_mono_refl] >> rpt gen_tac >>
  rw[lower_word_args_cons] >>
  metis_tac[ci_mono_lower_value_compile_expr,ci_mono_trans,pairTheory.SND]
QED

Theorem gas_shadow_compiles_lower_word_args:
  (!e. tyf (gas_shadow_expr e) = tyf e) ==>
  !todo. gas_shadow_compiles
    (lower_word_args cenv tyf todo)
    (lower_word_args (gas_shadow_env T cenv) tyf (MAP gas_shadow_expr todo))
Proof
  strip_tac >> Induct >>
  simp[lower_word_args_def,listTheory.MAP,gas_shadow_compiles_return] >>
  gen_tac >> irule gas_shadow_compiles_bind >>
  simp[gas_shadow_stmt_lower_value_env] >>
  gen_tac >> irule gas_shadow_compiles_bind >>
  simp[gas_shadow_compiles_return]
QED

(* Readiness is supplied by the containing expression at each source state. *)
Theorem lower_word_args_by_type_sim_full_kept:
  !todo DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx tyf
    es st0 sa sm shadow_sa shadow_sm xs s0 G0 tn0.
    (!e. tyf (gas_shadow_expr e) = tyf e) /\
    (!e ee. MEM e todo /\ expr_sim_inv_mods mods cenv cx env ee ==>
      expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)) /\
    body_exprs_full_ok_mods mods exps cx todo /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    body_const_cells_agree mods cx env es /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\ expr_sim_inv_mods mods cenv cx env es /\
    lower_word_args cenv tyf todo sa = (xs,sm) /\
    lower_word_args (gas_shadow_env T cenv) tyf (MAP gas_shadow_expr todo) shadow_sa =
      (xs,shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    ghost_sites_placed ctx G0 s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_exprs cx todo) (es,s0,G0,tn0)
      (\H rr mid G tn t. ?vs. rr = INL vs /\
        typed_args_post H ctx func cenv cx es sa s0 mid todo xs vs t /\
        t.vs_current_bb = sm.cs_current_bb /\
        t.vs_inst_idx = LENGTH sm.cs_current_insts /\
        ghost_sites_placed ctx G t /\
        alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx mid G tn t /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        EVERY (\x. op_taint tn x = {}) xs /\
        ctor_immutable_kept lo (FLAT (MAP (expr_accesses cenv.ce_modules) todo))
          cenv cx s0 tn0 t tn)
      (\H rr mid gt r. wb_args_exit rr r /\ halt_exit H cx mid rr r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  Induct
  >- (simp[lower_word_args_nil] >> rpt strip_tac >>
      irule gas_outcome_full_mods_pure >> simp[] >>
      qexistsl [`G0`, `es`, `INL []`, `s0`, `tn0`] >>
      simp[eval_exprs_nil] >> rpt strip_tac >> first_x_assum drule >>
      strip_tac >> simp[cj 1 gas_origin_ptr_path_rules, typed_args_post_def,
                       wb_frame_refl, ghost_kept_at_def, ctor_immutable_kept_def]
      >- (qsuff_tac `storage_well_formed_on cx (es with gas_obs := []) (FST H) =
                     storage_well_formed_on cx es (FST H)`
          >- simp[] >> irule storage_well_formed_on_backends >> simp[]) >>
      qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
      simp[ghost_inv_at_def] >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  rename1 `body_exprs_full_ok_mods mods exps cx (e::rest)` >>
  gvs[lower_word_args_cons, MAP] >>
  `expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e)` by
    (qpat_assum `!e ee. _` (qspecl_then [`e`, `es`] mp_tac) >> simp[]) >>
  rename1 `lower_word_args cenv tyf rest s1 = (ys,sm)` >>
  rename1 `lower_value compile_expr cenv (tyf e) e sa = (x,s1)` >>
  rename1 `lower_value compile_expr (gas_shadow_env T cenv) _ _ shadow_sa = (x,s1')` >>
  `gas_shadow_state s1 s1'` by
    (`gas_shadow_state
        (SND (lower_value compile_expr cenv (tyf e) e sa))
        (SND (lower_value compile_expr (gas_shadow_env T cenv) (tyf e)
          (gas_shadow_expr e) shadow_sa))` suffices_by simp[] >>
     irule (cj 2 (REWRITE_RULE [gas_shadow_compiles_def] gas_shadow_stmt_lower_value_env)) >>
     simp[]) >>
  `cs_extends sa s1 /\ sa.cs_next_var <= s1.cs_next_var /\
   sa.cs_next_id <= s1.cs_next_id /\
   (!z. x = Var z ==> not_fresh_at s1 z) /\ (!l. x <> Label l)` by
    (drule_all bodyAppendLocalSourceTheory.expr_body_pre_mods_lower_value_word_shape >>
     simp[]) >>
  `wb_args_shape cenv tyf rest` by
    (simp[wb_args_shape_def] >> rpt gen_tac >> strip_tac >>
     rename1 `MEM a rest` >>
     `expr_body_pre_mods mods cenv cx env a es /\ is_word_type (expr_type a)` by
       (qpat_assum `!e ee. _` (qspecl_then [`a`, `es`] mp_tac) >> simp[]) >>
     drule_all bodyAppendLocalSourceTheory.expr_body_pre_mods_lower_value_word_shape >> simp[]) >>
  drule_all lower_word_args_shape_ready >> strip_tac >>
  `fn_has_code sa s1 func /\ fn_has_code s1 sm func` by
    metis_tac[fn_has_code_mid, compileEnvTheory.cs_extends_refl] >>
  `cs_extends shadow_sa s1'` by
    (qspecl_then [`gas_shadow_env T cenv`, `tyf e`, `gas_shadow_expr e`, `shadow_sa`]
       mp_tac ci_mono_lower_value_compile_expr >> simp[ci_mono_def]) >>
  `cs_extends s1' shadow_sm` by
    (qpat_assum `lower_word_args _ _ (MAP gas_shadow_expr _) _ = _`
       (mp_tac o MATCH_MP ci_mono_lower_word_args) >> simp[ci_mono_def]) >>
  `fn_has_code shadow_sa s1' shadow_func /\
   fn_has_code s1' shadow_sm shadow_func` by
    metis_tac[fn_has_code_mid, compileEnvTheory.cs_extends_refl] >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (tyf e) e es` by
    (rewrite_tac[GSYM expr_sim_full_mods_widened] >>
     qpat_assum `body_exprs_full_ok_mods _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     qpat_x_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es. _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
         `func`,`shadow_func`,`cenv`,`env`,`tyf e`,`es`] mp_tac) >> simp[]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (irule expr_body_pre_mods_gas_admissible >> goal_assum (drule_at Any)) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`, `sa`, `s1`, `shadow_sa`, `s1'`, `x`,
    `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Qhead Rhead` >>
  rewrite_tac[eval_exprs_cons_action] >>
  irule gas_outcome_full_mods_bind_all_path >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
      irule gas_exempt_cert_mods_bind_value >> goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_return]) >>
  qexists `Qhead` >> reverse conj_tac
  >- (irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
      simp[Abbr `Rhead`] >> rpt strip_tac >>
      Cases_on `res` >> fs[wb_args_exit_def, exprSimDefsTheory.expr_exit_def,
                           exprSimDefsTheory.halt_exit_def]) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `Abbrev (Rhead = _)` kall_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qunabbrev_tac `Qhead` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. _ ==> ?v. res = INL v /\ _` (drule_then strip_assume_tac) >>
  gvs[] >>
  `(?a tv b a' v' b'. eval_expr cx e a = (INL tv,b) /\
                      read_result cx tv a' = (INL v',b')) /\
   body_const_cells_agree mods cx env mid /\ expr_sim_inv_mods mods cenv cx env mid /\
   MAP FDOM es.scopes = MAP FDOM mid.scopes /\
   (!H. valid_horizon cx st0 H mid.storage_trace ==> valid_horizon cx st0 H es.storage_trace)` by
    (qpat_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
     simp_tac (srw_ss()) [] >> strip_tac >>
     `expr_body_pre_mods mods cenv cx env e
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by
       (qpat_assum `!a ee. _ ==> expr_body_pre_mods _ _ _ _ _ _ /\ _`
          (qspecl_then [`e`,`es with gas_obs := gas_explicit marks s0.vs_gas_readings`] mp_tac) >>
        simp[exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
     drule (REWRITE_RULE [ETA_THM] eval_expr_read_INL) >> strip_tac >>
     conj_tac >- metis_tac[] >>
     conj_tac
     >- (`body_const_cells_agree mods cx env (mid with gas_obs := [])` suffices_by simp[] >>
         drule_then assume_tac read_result_state >>
         irule body_const_cells_agree_expr >>
         qexistsl [`e`,`INL tv`,`es with gas_obs := gas_explicit marks s0.vs_gas_readings`] >>
         drule expr_body_pre_mods_well_typed >> simp[]) >>
     conj_tac
     >- (drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) >>
         simp[exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
     conj_tac
     >- (drule (REWRITE_RULE [ETA_THM] forced_eval_expr_preserves_scopes_dom) >> simp[]) >>
     `storage_trace_frame (bind (eval_expr cx e) (read_result cx))` by
       (irule storage_trace_frame_bind_all >>
        simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
     drule_all storage_trace_frame_prefix >> simp[] >> metis_tac[gasOutcomeFullTheory.valid_horizon_append]) >>
  `~t.vs_halted /\
   (!fn i z. frag_reachable ctx func t fn i z ==> dalloca_fmp_headroom i z)` by
    (qpat_assum `!H. _ ==> gas_origin_ptr_path F _ _ _ _` (drule_then assume_tac) >>
     conj_tac >- (drule gas_origin_ptr_path_exec >> simp[exit_result_def]) >>
     `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       (qpat_assum `contract_inv _ _ _ _ _` mp_tac >>
        qpat_assum `MEM func ctx.ctx_functions` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> metis_tac[body_inv_no_phi_mods]) >>
     rpt strip_tac >> drule_all gas_origin_ptr_path_dalloca_fmp_headroom >> simp[]) >>
  `return_buf_frame d cenv s1 t` by
    (irule return_buf_frame_frame >>
     qpat_assum `return_buf_frame d cenv sa s0` (irule_at Any) >>
     simp[] >>
     qpat_assum `!H. _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then (strip_assume_tac o REWRITE_RULE [expr_post_def])) >>
     rpt strip_tac >> first_x_assum irule >> simp[]) >>
  `local_ptrs_reserved cenv s1` by (drule_all local_ptrs_reserved_next_var >> simp[]) >>
  `body_exprs_full_ok_mods mods exps cx rest` by
    (qpat_assum `body_exprs_full_ok_mods _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     first_x_assum irule >> goal_assum (drule_at Any) >> goal_assum (drule_at Any)) >>
  `(!a n. cenv.ce_return_buf = SOME (PtrVar (Var a) n) ==> not_fresh_at s1 a) /\
   (!a n. cenv.ce_return_pc = SOME (PtrVar (Var a) n) ==> not_fresh_at s1 a)` by
    (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >> qexists `sa` >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid t /\ storage_well_formed_on cx mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!H. _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >> simp[] >>
     strip_tac >> fs[expr_post_def]) >>
  `!a ee. MEM a rest /\ expr_sim_inv_mods mods cenv cx env ee ==>
      expr_body_pre_mods mods cenv cx env a ee /\ is_word_type (expr_type a)` by
    (qx_gen_tac `arg` >> qx_gen_tac `entry` >> strip_tac >>
     qpat_assum `!a ee. _ ==> expr_body_pre_mods _ _ _ _ _ _ /\ _`
       (qspecl_then [`arg`,`entry`] mp_tac) >> simp[]) >>
  `gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_exprs cx rest) (mid,t,G1,tn1)
      (\H rr fin G tn u. ?vs. rr = INL vs /\
        typed_args_post H ctx func cenv cx mid s1 t fin rest ys vs u /\
        u.vs_current_bb = sm.cs_current_bb /\
        u.vs_inst_idx = LENGTH sm.cs_current_insts /\
        ghost_sites_placed ctx G u /\
        alloca_history func u /\ t.vs_alloca_next <= u.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx fin G tn u /\
        ghost_kept_at lo cenv mid s1 G1 tn1 t G tn /\
        EVERY (\x. op_taint tn x = {}) ys /\
        ctor_immutable_kept lo (FLAT (MAP (expr_accesses cenv.ce_modules) rest))
          cenv cx t tn1 u tn)
      (\H rr fin gt r. wb_args_exit rr r /\ halt_exit H cx fin rr r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))` by
    (first_x_assum irule >> simp[] >> rpt conj_tac >> asm_rewrite_tac[]
     >- (qexistsl [`shadow_func`, `s1'`, `shadow_sm`, `tyf`] >> asm_rewrite_tac[])
     >- (qexists `env` >> asm_rewrite_tac[])
     >> qexists `tops` >> asm_rewrite_tac[]) >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ (eval_exprs cx rest) _ Qtail Rtail` >>
  `gas_outcome_full_mods F
     (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
     (bind (eval_exprs cx rest) (\vs. return (v::vs))) (mid,t,G1,tn1)
     (\H raw ee G tn u. ?res.
        raw = (case res of INL vs => INL (v::vs) | INR ex => INR ex) /\ Qtail H res ee G tn u)
     (\H raw ee gt r. ?res.
        raw = (case res of INL vs => INL (v::vs) | INR ex => INR ex) /\ Rtail H res ee gt r)` by
    (ho_match_mp_tac (GEN_ALL gas_outcome_full_mods_source_map) >>
     qexists `eval_exprs cx rest` >> simp[] >> gen_tac >>
     Cases_on `eval_exprs cx rest es'` >> Cases_on `q` >> simp[bind_def, return_def]) >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_exprs cx rest) _) _ _ _` (irule_at Any) >>
  reverse conj_tac
  >- (simp[Abbr `Rtail`] >> rpt gen_tac >>
      disch_then (qx_choose_then `rr` strip_assume_tac) >>
      Cases_on `rr` >> fs[wb_args_exit_def, exprSimDefsTheory.halt_exit_def]) >>
  simp[Abbr `Qtail`] >> rpt strip_tac >>
  `storage_trace_frame (bind (eval_exprs cx rest) (\vs. return (v::vs)))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_return]) >>
  `valid_horizon cx st0 H mid.storage_trace` by
    (qpat_assum `!tail. bind (eval_exprs cx rest) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     drule_all storage_trace_frame_prefix >> simp[] >>
     metis_tac[gasOutcomeFullTheory.valid_horizon_append]) >>
  `valid_horizon cx st0 H es.storage_trace` by simp[] >>
  `expr_post H ctx func cenv cx e es sa s1 s0 mid v x t` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
      (qspec_then `H` mp_tac) >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
      (qspec_then `H` mp_tac) >> simp[]) >>
  `op_taint tn1 x = {}` by fs[ptr_val_ok_def] >>
  `ghost_kept cenv mid s1 G1 tn1 t G' tn'` by
    (qpat_assum `ghost_kept_at lo cenv mid s1 G1 tn1 t G' tn'`
       (mp_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     simp[NoAsms, ghost_kept_def] >> strip_tac >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `op_taint tn' x = {}` by
    (qpat_assum `ghost_kept cenv mid s1 G1 tn1 t G' tn'` mp_tac >>
     qpat_assum `op_taint tn1 x = {}` mp_tac >>
     qpat_assum `!z. x = Var z ==> not_fresh_at s1 z` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[ghost_kept_operand]) >>
  `s0.vs_alloca_next <= t'.vs_alloca_next` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists `t.vs_alloca_next` >> simp[]) >>
  qexists `v::vs` >> simp[] >> conj_tac
  >- (`expr_body_pre_mods mods cenv cx env e es` by
        (qpat_assum `!child ee. _ ==> expr_body_pre_mods _ _ _ _ child ee /\ _`
           (qspecl_then [`e`, `es`] mp_tac) >> simp[]) >>
      drule expr_body_pre_mods_type_evaluates >>
      simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
      irule typed_args_post_cons >> simp[] >>
      qexistsl [`mid`, `s1`, `t`] >> simp[]) >>
  drule expr_post_frame >> strip_tac >>
  drule_all ghost_kept_at_wb_trans >> simp[] >> strip_tac >>
  irule ctor_immutable_kept_append >> qexistsl_tac [`t`,`tn1`] >>
  simp[] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  first_assum ACCEPT_TAC
QED

Theorem lower_word_args_by_type_sim_full:
  !todo DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx tyf
    es st0 sa sm shadow_sa shadow_sm xs s0 G0 tn0.
    (!e. tyf (gas_shadow_expr e) = tyf e) /\
    (!e ee. MEM e todo /\ expr_sim_inv_mods mods cenv cx env ee ==>
      expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)) /\
    body_exprs_full_ok_mods mods exps cx todo /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    body_const_cells_agree mods cx env es /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\ expr_sim_inv_mods mods cenv cx env es /\
    lower_word_args cenv tyf todo sa = (xs,sm) /\
    lower_word_args (gas_shadow_env T cenv) tyf (MAP gas_shadow_expr todo) shadow_sa =
      (xs,shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    ghost_sites_placed ctx G0 s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_exprs cx todo) (es,s0,G0,tn0)
      (\H rr mid G tn t. ?vs. rr = INL vs /\
        typed_args_post H ctx func cenv cx es sa s0 mid todo xs vs t /\
        t.vs_current_bb = sm.cs_current_bb /\
        t.vs_inst_idx = LENGTH sm.cs_current_insts /\
        alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx mid G tn t /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        EVERY (\x. op_taint tn x = {}) xs)
      (\H rr mid gt r. wb_args_exit rr r /\ halt_exit H cx mid rr r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`todo`,`DF`,`lo`,`d`,`ctx`,`shadow_ctx`,`PG`,`tops`,
    `func`,`shadow_func`,`cenv`,`env`,`cx`,`tyf`,`es`,`st0`,`sa`,`sm`,
    `shadow_sa`,`shadow_sm`,`xs`,`s0`,`G0`,`tn0`]
    (Q.INST [`mods` |-> `mods`, `exps` |-> `exps`] lower_word_args_by_type_sim_full_kept)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >>
  simp[] >> rpt strip_tac >> qexists_tac `vs` >> simp[]
QED

Theorem lower_word_args_sim_full:
  !todo DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty
    es st0 sa sm shadow_sa shadow_sm xs s0 G0 tn0.
    (!e ee. MEM e todo /\ expr_sim_inv_mods mods cenv cx env ee ==>
      expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)) /\
    body_exprs_full_ok_mods mods exps cx todo /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    body_const_cells_agree mods cx env es /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\ expr_sim_inv_mods mods cenv cx env es /\
    lower_word_args cenv (\e. ty) todo sa = (xs,sm) /\
    lower_word_args (gas_shadow_env T cenv) (\e. ty) (MAP gas_shadow_expr todo) shadow_sa =
      (xs,shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    ghost_sites_placed ctx G0 s0 /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_exprs cx todo) (es,s0,G0,tn0)
      (\H rr mid G tn t. ?vs. rr = INL vs /\
        typed_args_post H ctx func cenv cx es sa s0 mid todo xs vs t /\
        t.vs_current_bb = sm.cs_current_bb /\
        t.vs_inst_idx = LENGTH sm.cs_current_insts /\
        alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx mid G tn t /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        EVERY (\x. op_taint tn x = {}) xs)
      (\H rr mid gt r. wb_args_exit rr r /\ halt_exit H cx mid rr r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  rpt gen_tac >>
  qspecl_then [`todo`, `DF`, `lo`, `d`, `ctx`, `shadow_ctx`, `PG`, `tops`,
    `func`, `shadow_func`, `cenv`, `env`, `cx`, `\e. ty`, `es`, `st0`,
    `sa`, `sm`, `shadow_sa`, `shadow_sm`, `xs`, `s0`, `G0`, `tn0`]
    mp_tac lower_word_args_by_type_sim_full >>
  simp[]
QED
