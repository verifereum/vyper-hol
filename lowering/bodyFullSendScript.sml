(*
 * send over the finite-horizon joint judgment: the word arguments, the
 * CALL and the success ASSERT share one origin/memory/pointer witness.
 *
 * TOP-LEVEL:
 *   send_expr_sim_full    -- the value judgment of a send call
 *   send_expr_vv_sim_full -- its vv judgment
 *   body_send_case_full  -- the body induction case
 *)
Theory bodyFullSend
Ancestors
  bodyFullShadowBodyInv
  bodyFullSendPost bodyFullExprGeneric bodyFullShared bodyFullPreds bodySimFull
  bodyFullBuiltinWordPowCompose
  gasOutcomeFullCompose gasOutcomeFull fragGasSeqPtr fragGasEmitCtrl
  gasShadowCompile gasShadowState gasShadow
  exprSendPtr exprSimSend exprSimHypsDefs bodySim
  exprLowering vyperAST vyperInterpreter list
  bodyFullPredsMods[qualified] bodyInvSplit[qualified] bodyFullPostsMods[qualified]
  bodySimFullMainWidenedFacts[qualified] exprBodyPreProps[qualified]
  bodyFullSendSource bodyFullSendSuffix bodyFullWordArgs[qualified]
  gasOutcomeFullBindMods gasExemptCertMods
  exprSimPrecompiles exprSimWordArgs exprLoweringProps compileEnv fragExec
  bodyPtrDefs loweringPosts vyperStorageTrace vyperStorageFootprint
  vyperSubscriptOverlap vyperTypeCallGraph vyperReadOnlyEval

val _ = Parse.hide "body";

Theorem send_arg_accesses[local]:
  !args a acc. MEM a args /\ MEM acc (expr_accesses mods a) ==>
    MEM acc (expr_accesses mods (Call NoneT (Send has_gas) args dflt))
Proof
  `!es a acc. MEM a es /\ MEM acc (accesses_expr a) ==> MEM acc (accesses_exprs es)` by
    (Induct >> simp[accesses_expr_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `MEM acc (expr_accesses mods a)` mp_tac >>
  simp[NoAsms, expr_accesses_def, accesses_expr_def, int_calls_expr_def,
       int_calls_exprs_FLAT_MAP, reached_functions_def, risky_call_target_def,
       MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

(* Evaluate the operands with the linked word-list judgment, then run CALL/ASSERT. *)
Theorem send_expr_sim_full:
  !DF lo d ctx shadow_ctx PG func shadow_func tops cenv cx env ty ann
   has_gas args dflt es.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Call ann (Send has_gas) args dflt) es /\
    body_exprs_full_ok_mods mods exps cx args ==>
    expr_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Call ann (Send has_gas) args dflt) es
Proof
  rpt gen_tac >> strip_tac >>
  drule send_full_linked_types >> strip_tac >> gvs[] >>
  `!e ee. MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
    expr_body_pre_mods mods cenv cx env e ee /\ is_word_type (expr_type e)` by
    metis_tac[send_full_member_pre] >>
  drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >> strip_tac >>
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule lower_value_send >> strip_tac >> gvs[] >>
  drule_all compile_expr_send >> strip_tac >>
  qpat_assum `lower_value _ _ _ (gas_shadow_expr _) _ = _`
    (mp_tac o REWRITE_RULE [gas_shadow_expr_def]) >>
  disch_then (strip_assume_tac o MATCH_MP lower_value_send) >>
  `MAP expr_type (MAP gas_shadow_expr args) = MAP expr_type args` by
    simp[MAP_MAP_o, combinTheory.o_DEF, gas_shadow_expr_type, ETA_AX] >>
  qpat_assum `compile_expr _ _ (Call _ _ (MAP _ _) _) shadow_sa = _`
    (mp_then Any mp_tac compile_expr_send) >> simp[] >> strip_tac >>
  `gas_shadow_compiles (lower_word_args cenv expr_type args)
     (lower_word_args (gas_shadow_env T cenv) expr_type (MAP gas_shadow_expr args))` by
    simp[bodyFullWordArgsTheory.gas_shadow_compiles_lower_word_args,gas_shadow_expr_type] >>
  qpat_x_assum `gas_shadow_compiles _ _`
    (mp_tac o Q.SPECL [`sa`,`shadow_sa`] o REWRITE_RULE [gas_shadow_compiles_def]) >>
  simp[] >> strip_tac >>
  `ci_mono sa sm /\ ci_mono shadow_sa sm'` by
    metis_tac[bodyFullWordArgsTheory.ci_mono_lower_word_args] >>
  `cs_extends sm sb /\ cs_extends sm' shadow_sb` by metis_tac[send_tail_shape] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\ fn_has_code shadow_sa sm' shadow_func` by
    metis_tac[fn_has_code_mid,ci_mono_def,cs_extends_refl] >>
  simp[] >>
  suspend "word_args"
QED

Resume send_expr_sim_full[word_args]:
  `lower_word_args (gas_shadow_env T cenv) expr_type (MAP gas_shadow_expr args)
      shadow_sa = ([addr_op;val_op] ++ (if has_gas then [gas_op] else []),sm')` by simp[] >>
  mp_tac (Q.SPECL [`args`,`DF`,`lo`,`d`,`ctx`,`shadow_ctx`,`PG`,`tops`,
    `func`,`shadow_func`,`cenv`,`env`,`cx`,`expr_type`,`es`,`st0`,`sa`,`sm`,
    `shadow_sa`,`sm'`,`[addr_op;val_op] ++ (if has_gas then [gas_op] else [])`,
    `s0`,`G0`,`tn0`] bodyFullWordArgsTheory.lower_word_args_by_type_sim_full_kept) >>
  (impl_tac >- (simp[gas_shadow_expr_type] >> rpt conj_tac >>
    FIRST [first_assum ACCEPT_TAC, rpt strip_tac >> fs[EVERY_MEM]])) >>
  strip_tac >>
  `bind (eval_expr cx (Call NoneT (Send has_gas) args dflt)) (read_result cx) =
   bind (eval_exprs cx args) (\vs. bind (eval_send cx has_gas vs) (read_result cx))` by
    (pure_rewrite_tac[FUN_EQ_THM] >> gen_tac >>
     Cases_on `bind (eval_expr cx (Call NoneT (Send has_gas) args dflt)) (read_result cx) x` >>
     drule_all (CONV_RULE (DEPTH_CONV ETA_CONV) eval_expr_send_cases) >>
     strip_tac >> gvs[vyperStateTheory.bind_def]) >>
  qpat_x_assum `bind (eval_expr _ _) _ = _` (pure_rewrite_tac o single) >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods _ _ _ _ (eval_exprs cx args) _ argsQ argsR` >>
  irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_values >>
      goal_assum (drule_at Any) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_values >> simp[])
  >~ [`storage_trace_frame (eval_exprs _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >- (gen_tac >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_send,storage_trace_frame_read_result]) >>
  qexists `\H res ee G tn t. argsQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac >~ [`storage_trace_domain _ _ _`] >- suspend "tail_entry" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ argsQ argsR` (irule_at Any) >>
  conj_tac >- simp[] >>
  rpt gen_tac >> Cases_on `res` >>
  simp[Abbr `argsR`,wb_args_exit_def,exprSimDefsTheory.halt_exit_def] >> metis_tac[]
QED

Resume send_expr_sim_full[tail_entry]:
  qx_genl_tac [`marks`,`rr`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `gas_outcome_full_mods _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `Abbrev (argsR = _)` kall_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qunabbrev_tac `argsQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `?vs. rr = INL vs` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     simp[] >> metis_tac[]) >>
  rename1 `rr = INL vals` >>
  qpat_x_assum `rr = INL vals` SUBST_ALL_TAC >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  simp[NoAsms] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!tail. eval_exprs cx args _ = _` (qspec_then `[]` mp_tac) >>
  simp[NoAsms] >> strip_tac >>
  drule_all send_full_replay >> disch_then (qspec_then `st0` strip_assume_tac) >>
  drule_all (REWRITE_RULE [APPEND] send_full_operand_words) >> strip_tac >>
  `op_taint tn1 gas_op = {}` by
    (Cases_on `has_gas` >> fs[ptrDisciplineTheory.op_taint_def]) >>
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by fs[ci_mono_def] >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `(!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
   (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p)` by
    metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      stmt_state_rel H ctx func cenv cx mid t /\ storage_well_formed_on cx mid (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\ stmt_state_rel H ctx func cenv cx es s0` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?vs. _) /\ _`
       (qspec_then `H` mp_tac) >>
     simp[NoAsms,typed_args_post_def] >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by
       (qpat_assum `!h. valid_horizon _ _ h mid.storage_trace ==> valid_horizon _ _ h es.storage_trace`
         irule >> first_assum ACCEPT_TAC) >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  `wb_frame cenv es mid sa s0 t` by fs[typed_args_post_def] >>
  simp[expr_type_def] >>
  mp_tac (Q.INST [`DF` |-> `DF`, `lo` |-> `lo`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
      `ctx` |-> `ctx`, `fn` |-> `func`, `PG` |-> `PG`, `cenv` |-> `cenv`, `cx` |-> `cx`,
      `st0` |-> `st0`, `es1` |-> `mid`, `s` |-> `t`, `G` |-> `G1`, `tn` |-> `tn1`,
      `es` |-> `es`, `sa` |-> `sa`, `s0` |-> `s0`, `G0` |-> `G0`, `tn0` |-> `tn0`,
      `d` |-> `d`, `sb` |-> `sb`, `sm` |-> `sm`, `s3` |-> `s3`, `success` |-> `success`,
      `has_gas` |-> `has_gas`, `args` |-> `args`, `dflt` |-> `dflt`, `gas_vs` |-> `gs`,
      `to_v` |-> `av`, `amount_v` |-> `vv`, `gas` |-> `gas_op`, `addr` |-> `addr_op`,
      `value` |-> `val_op`, `gw` |-> `gw`, `aw` |-> `aw`, `vw` |-> `vw`]
    send_tail_expr_outcome_linked) >>
  impl_tac >- simp[] >> strip_tac >>
  irule gas_outcome_full_mods_post_mono >> goal_assum (drule_at Any) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qexists_tac `v` >> simp[] >>
  irule ctor_immutable_kept_accesses_mono >>
  qexists_tac `FLAT (MAP (expr_accesses cenv.ce_modules) args) ++ []` >>
  conj_tac
  >- (simp[MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[send_arg_accesses]) >>
  irule ctor_immutable_kept_append >> qexistsl_tac [`t`,`tn1`] >> simp[]
QED

Finalise send_expr_sim_full

Theorem send_expr_vv_sim_full:
  !DF lo d ctx shadow_ctx PG func shadow_func tops cenv cx env ty ann
   has_gas args dflt es.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Call ann (Send has_gas) args dflt) es /\
    body_exprs_full_ok_mods mods exps cx args ==>
    expr_vv_sim_full (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Call ann (Send has_gas) args dflt) es
Proof
  rpt gen_tac >> strip_tac >>
  `ann = NoneT` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[Once vyperTypeSystemTheory.well_typed_expr_def]) >>
  gvs[] >> irule expr_vv_sim_stack_full >> rpt conj_tac
  >~ [`!sa. ?t op sb. compile_expr cenv ty
        (Call NoneT (Send has_gas) args dflt) sa = (StackValue t op,sb)`]
  >- (gen_tac >>
      Cases_on `compile_expr cenv ty (Call NoneT (Send has_gas) args dflt) sa` >>
      drule compile_expr_send_stack >> simp[])
  >~ [`expr_sim_full _ _ _ _ _ _`]
  >- (irule send_expr_sim_full >> metis_tac[])
  >~ [`eval_expr _ _ _ = (INL _,_)`]
  >- metis_tac[eval_expr_send_value] >>
  simp[loweringPostsTheory.post_value_type_def, expr_type_def, lowered_value_type_def,
       vyperValueTheory.evaluate_type_def, valueEncodingTheory.type_memory_size_def]
QED

(* The send operands and CALL/ASSERT suffix share the joint witness. *)
Theorem body_send_case_full:
  !cx v12 has_gas es v13.
    (!s'' x t.
       type_check (LENGTH es = if has_gas then 3 else 2) "Send args" s'' =
       (INL x,t) ==>
       body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (Call v12 (Send has_gas) es v13)
Proof
  rpt gen_tac >> disch_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
       bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  rpt gen_tac >> strip_tac >>
  `LENGTH es = (if has_gas then 3 else 2)` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[Once vyperTypeSystemTheory.well_typed_expr_def] >> strip_tac >>
     qpat_assum `MAP expr_type es = _` (mp_tac o AP_TERM ``LENGTH : type list -> num``) >>
     Cases_on `has_gas` >> simp[]) >>
  `body_exprs_full_ok_mods mods exps cx es` by
    (first_x_assum irule >>
     simp[vyperStateTheory.type_check_def, vyperStateTheory.check_def,
          vyperStateTheory.assert_def]) >>
  `cenv.ce_module = src` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by simp[] >>
  conj_tac
  >- (irule send_expr_sim_full >> metis_tac[]) >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
  disch_then (fn th => rewrite_tac[th]) >>
  irule send_expr_vv_sim_full >> metis_tac[]
QED
