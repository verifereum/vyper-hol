Theory bodyFullRawLogCompose
Ancestors
  bodyFullShadowBodyInv
  exprSimCallRawLog bodyFullIntCallReturnHalt bodyFullIfExpReach bodyFullHashKeccakFixed contextRawReachable ptrDiscipline[qualified,ignore_grammar]
  bodyFullRawLogLayout bodyFullRawLogJoinPost bodyFullRawLogTopics
  bodyFullRawLogReadiness bodyFullRawLogFixed bodyFullRawLogDynamic
  bodyFullExprGeneric bodyFullPreds vyperTypeArgFits exprWordOperand
  gasOutcomeFullCompose exprSimHypsDefs exprLoweringProps bodySimFull
  vyperTypeSystem vyperAST vyperValue vyperContext list vyperInterpreter
  vyperStorageTrace vyperStorageFootprint stmtSimDefs loweringStateRelDefs
  gasOutcomeFull gasExemptCert exprSimDefs vyperState stmtSimProps
  vyperTypeInvariants exprLowering compileEnv vyperEvalExprPreservesScopesDom
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  exprBodyPreTypingProps logArgumentTypeEval constSubstCorrect
  gasOutcomeInitialDomainMods gasOutcomeFullBindMods bodyFullBopInLiteralExit
  bodyFullExprModsProjection bodyFullPostsMods[qualified]
  bodyFullBopRestWordSource stmtSimForRounds exprSimSliceCompose
Libs pairLib

Theorem raw_log_topics_operands_shape[local]:
  expr_body_pre_mods mods cenv cx env
    (Call ann RawLog [Builtin a (MakeArray elem bd) topics; data] dflt) es /\
  EVERY (\e. MEM e topics) suffix /\
  compile_multi_exprs compile_expr cenv suffix sa = (ops,sm) ==>
  EVERY (\op. (!x. op = Var x ==> not_fresh_at sm x) /\
               (!l. op <> Label l)) ops
Proof
  strip_tac >>
  drule expr_body_pre_mods_runtime_typing >> strip_tac >>
  `EVERY (well_typed_expr env) topics /\
   EVERY (\e. is_word_type (expr_type e)) topics` by
    (qpat_x_assum `well_typed_expr env (Call _ RawLog _ _)` mp_tac >>
     simp[Once well_typed_expr_def] >> strip_tac >>
     gvs[well_typed_expr_def, expr_type_def] >>
     Cases_on `elem` >> gvs[well_typed_builtin_app_def] >>
     simp[GSYM frame_well_typed_exprs_every, SimpLHS] >>
     fs[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
     `expr_type e = BaseT (BytesT (Fixed 32))` by
       (irule arg_type_fits_prim_word >>
        simp[is_prim_word_type_def] >> metis_tac[]) >>
     simp[is_word_type_def]) >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
     well_formed_type env.type_defs t` by
    (fs[vyperTypeExprSoundnessTheory.runtime_consistent_def] >>
     metis_tac[consistent_variable_type_well_formed]) >>
  qpat_x_assum `compile_multi_exprs _ _ _ _ = _` mp_tac >>
  qpat_x_assum `EVERY (\e. MEM e topics) suffix` mp_tac >>
  map_every qid_spec_tac [`sm`,`ops`,`sa`,`suffix`] >>
  Induct >> simp[compile_multi_exprs_def, comp_bind_def, comp_return_def] >>
  rpt gen_tac >> strip_tac >>
  pairarg_tac >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  pairarg_tac >> gvs[] >>
  `well_typed_expr env h /\ is_word_type (expr_type h)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all lower_value_word_shape >> strip_tac >>
  `ci_mono cs' (SND (compile_multi_exprs compile_expr cenv suffix cs'))` by
    (irule ci_mono_compile_multi_exprs >> simp[compile_expr_ci_mono]) >>
  gvs[ci_mono_def] >> simp[] >>
  conj_tac >- (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
              qexists_tac `cs'` >> metis_tac[]) >>
  metis_tac[]
QED

Theorem raw_log_argument_accesses[local]:
  MEM acc (FLAT (MAP (expr_accesses mods) topics) ++ expr_accesses mods data) ==>
  MEM acc (expr_accesses mods (Call ann RawLog [Builtin a (MakeArray elem bd) topics;
                                               data] NONE))
Proof
  `accesses_exprs topics = FLAT (MAP accesses_expr topics)` by
    (Induct_on `topics` >> simp[vyperSubscriptOverlapTheory.accesses_expr_def]) >>
  simp[MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  simp[vyperSubscriptOverlapTheory.expr_accesses_def,
       vyperSubscriptOverlapTheory.reached_functions_def,
       vyperSubscriptOverlapTheory.accesses_expr_def,
       vyperSubscriptOverlapTheory.risky_builtin_def,
       vyperTypeCallGraphTheory.int_calls_expr_def,
       vyperReadOnlyEvalTheory.int_calls_exprs_FLAT_MAP,
       MEM_nub,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Theorem raw_log_expr_sim_full:
  (!ce ty e. gas_shadow_compiles (lower_value compile_expr ce ty e)
    (lower_value compile_expr (gas_shadow_env T ce) ty (gas_shadow_expr e))) /\
  (!ce xs. gas_shadow_compiles (compile_multi_exprs compile_expr ce xs)
    (compile_multi_exprs compile_expr (gas_shadow_env T ce) (MAP gas_shadow_expr xs))) /\
  body_exprs_full_ok_mods mods exps cx args /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods cenv cx env (Call ann RawLog args dflt) es ==>
  expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (Call ann RawLog args dflt) es
Proof
  strip_tac >>
  `?a elem bd topics data n.
    args = [Builtin a (MakeArray elem bd) topics; data] /\
    ann = NoneT /\ dflt = NONE /\ LENGTH topics <= 4 /\
    a = ArrayT (BaseT (BytesT (Fixed 32))) (Dynamic n) /\ n <= 4 /\
    well_typed_expr env (Builtin a (MakeArray elem bd) topics) /\
    well_typed_expr env data /\
    (expr_type data <> BaseT (BytesT (Fixed 32)) ==>
     ?m. expr_type data = BaseT (BytesT (Dynamic m)))` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[Once well_typed_expr_def] >> strip_tac >>
     gvs[LENGTH_EQ_NUM_compute] >> Cases_on `h` >> gvs[] >>
     rename1 `Builtin a b topics` >> Cases_on `b` >>
     gvs[expr_type_def, well_typed_expr_def] >> metis_tac[]) >>
  gvs[] >>
  `elem = SOME (BaseT (BytesT (Fixed 32))) /\ bd = Dynamic n /\
   LENGTH topics <= n` by
    (Cases_on `elem` >>
     gvs[well_typed_expr_def, well_typed_builtin_app_def,
         compatible_bound_def, builtin_args_length_ok_def]) >> gvs[] >>
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  drule_all (Q.INST [`shadow_defaults` |-> `T`] raw_log_full_layout_shadow) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)))) >>
  `EVERY (\op. (!x. op = Var x ==> not_fresh_at sm x) /\
                 (!l. op <> Label l)) ops` by
    (irule raw_log_topics_operands_shape >>
     goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[EVERY_MEM]) >>
  rpt (qpat_x_assum `op = Lit 0w` SUBST_ALL_TAC) >>
  irule gasOutcomeInitialDomainModsTheory.gas_outcome_full_mods_initial_domain >>
  simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
       storage_trace_frame_read_result] >>
  disch_tac >>
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F cfg _ cx st0 source initial Q R` >>
  `source = bind (eval_exprs cx topics)
     (\vs. bind (bind (eval_expr cx data) (read_result cx))
       (\dv. do bs <- lift_option_type (dest_BytesV dv) "raw_log data";
                type_check (LENGTH vs <= 4) "raw_log too many topics";
                check_not_static cx;
                push_log (encode_raw_event_values cx.txn.target vs bs);
                return NoneV od))` by
    simp[Abbr `source`, raw_log_eval, compatible_bound_def, bind_assoc, SF ETA_ss] >>
  mp_tac raw_log_topics_full_kept >>
  (impl_tac >- MATCH_ACCEPT_TAC raw_log_full_data_reached_ready) >>
  disch_then drule_all >> disch_then (qspec_then `PG` assume_tac) >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ topicQ topicR` >>
  simp[Abbr `cfg`, Abbr `initial`] >>
  irule gas_outcome_full_mods_post_mono >>
  qexistsl [`Q`, `\H res ee gt r.
    (expr_exit res r /\ halt_exit H cx ee res r) /\
    (ctx_has_dalloca ctx ==> !h. r = Halt h ==> allocas_below_fmp h)`] >>
  BETA_TAC >> simp[Abbr `R`] >>
  irule (BETA_RULE (Q.SPEC
    `\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r`
    (Q.GEN `R` bodyFullBopInLiteralExitTheory.gas_outcome_full_mods_halt_room))) >>
  qpat_assum `source = _` (fn th => rewrite_tac[th]) >>
  irule gas_outcome_full_mods_bind_all_path >>
  rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_values >>
      goal_assum (drule_at Any) >>
      qpat_x_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _`
        (mp_tac o BETA_RULE) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_values >> simp[])
  >~ [`storage_trace_frame (eval_exprs _ _)`]
  >- simp[evaluate_storage_trace_frame]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >> reverse conj_tac
      >- (irule storage_trace_frame_bind_all >>
          simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
      gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      simp[storage_trace_frame_lifts] >> gen_tac >> BETA_TAC >>
      irule storage_trace_frame_ignore_bind >> simp[storage_trace_frame_checks] >>
      irule storage_trace_frame_ignore_bind >> simp[storage_trace_frame_check_not_static] >>
      irule storage_trace_frame_ignore_bind >>
      simp[storage_trace_frame_state_updates, storage_trace_frame_return]) >>
  qexists_tac `\H res ee G' tn' t. topicQ H res ee G' tn' t /\
                   ~t.vs_halted /\ ee.gas_obs = []` >>
  conj_tac
  >~ [`storage_trace_domain _ _ _`]
  >- suspend "continuation" >>
  irule gas_outcome_full_mods_post_source >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  conj_tac >- simp[] >>
  qx_genl_tac [`H`,`res`,`ee`,`gt`,`r`] >>
  Cases_on `res` >> simp[Abbr `topicR`, expr_exit_INR_type, halt_exit_def] >>
  simp[expr_exit_def]
QED

Resume raw_log_expr_sim_full[continuation]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >>
  BETA_TAC >> strip_tac >> disj1_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all body_inv_no_phi_mods >> simp[]) >>
  `!fn inst s. frag_reachable ctx func t fn inst s ==> dalloca_fmp_headroom inst s` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then assume_tac)) >>
     rpt strip_tac >> drule_all gas_origin_ptr_path_dalloca_fmp_headroom >> simp[]) >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> topicQ _ _ _ _ _ _ /\ _`
    mp_tac >> simp[Abbr `topicQ`] >>
  disch_tac >>
  pop_assum (fn th => assume_tac th >>
    qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac) th) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (drule stmt_state_rel_allocas_below_fmp >> simp[]) >>
  `LENGTH vs <= 4` by decide_tac >>
  qpat_x_assum `res = INL vs` SUBST_ALL_TAC >>
  qexists_tac `vs` >> conj_tac >- REFL_TAC >> BETA_TAC >>
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ tail_source _ _ _` >>
  `gas_admissible tail_source expr_res_ok mid` by
    (qpat_assum `source = _` (fn eq =>
       qpat_assum `gas_admissible source _ _` (assume_tac o REWRITE_RULE [eq])) >>
     drule_all gas_admissible_bind_tail >> simp[Abbr `tail_source`]) >>
  `gas_admissible (bind (eval_expr cx data) (read_result cx)) expr_res_ok mid` by
    (qunabbrev_tac `tail_source` >>
     drule slice_gas_admissible_value_head >> simp[]) >>
  `well_typed_exprs env topics` by
    fs[well_typed_expr_def, well_typed_builtin_app_def] >>
  `body_const_cells_agree mods cx env mid` by
    (`body_const_cells_agree mods cx env (mid with gas_obs := [])`
       suffices_by simp[body_const_cells_agree_state_updates] >>
     irule body_const_cells_agree_exprs >>
     qpat_assum `!tail. eval_exprs cx topics _ = _` (qspec_then `[]` (irule_at Any)) >>
     simp[body_const_cells_agree_state_updates]) >>
  `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `!tail. eval_exprs cx topics _ = _` (qspec_then `[]` assume_tac) >>
     drule eval_exprs_preserves_scopes_dom >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type data) data mid` by
    (simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     qexistsl [`env`,`exps`,`mods`,`cenv.ce_module`,`tops`] >> simp[]) >>
  suspend "data_cut"
QED

Resume raw_log_expr_sim_full[data_cut]:
  `sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id` by
    fs[ci_mono_def] >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `return_buf_frame d cenv sm t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qpat_assum `return_buf_frame d cenv sa s0` (irule_at Any) >>
     fs[loweringPostsTheory.wb_frame_def]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x)` by
    (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `eval_operands ops t = SOME (MAP event_value_to_word vs)` by
    (qpat_assum `LIST_REL _ ops vs` mp_tac >>
     rpt (pop_assum kall_tac) >> map_every qid_spec_tac [`vs`,`ops`] >>
     Induct >> simp[venomStateTheory.eval_operands_def, listTheory.LIST_REL_CONS1] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `LENGTH ops < dimword (:256)` by
    (simp[wordsTheory.dimword_def] >> decide_tac) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
       stmt_state_rel H ctx func cenv cx mid t /\
       storage_well_formed_on cx mid (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?vs. _) /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `rawlog = Call NoneT RawLog
    [Builtin (ArrayT (BaseT (BytesT (Fixed 32))) (Dynamic n))
      (MakeArray (SOME (BaseT (BytesT (Fixed 32)))) (Dynamic n)) topics; data] NONE` >>
  qabbrev_tac `tailQ = \H (res : value + exception) ee G tn u. ?v. res = INL v /\
      expr_post H ctx func cenv cx rawlog mid sm sb t ee v (Lit 0w) u /\
      expr_store_bound cx (expr_type rawlog) v (Lit 0w) u /\
      u.vs_current_bb = sb.cs_current_bb /\
      u.vs_inst_idx = LENGTH sb.cs_current_insts /\
      ghost_sites_placed ctx G u /\
      alloca_history func u /\ t.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn u /\
      ptr_val_ok cx (post_value_type cenv rawlog) v (Lit 0w) G tn u /\
      (~is_word_type (post_value_type cenv rawlog) ==>
       ptr_buf_ok cenv rawlog (Lit 0w) G u) /\
      ghost_kept_at lo cenv mid sm G1 tn1 t G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx t tn1 u tn` >>
  irule gas_outcome_full_mods_post_source >>
  qexistsl [`tailQ`,`\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r`] >>
  simp[] >> conj_tac >- suspend "join_post" >>
  qpat_x_assum `(_ /\ _) \/ (_ /\ _)` strip_assume_tac
  >- suspend "fixed_data" >> suspend "dynamic_data"
QED

Resume raw_log_expr_sim_full[join_post]:
  qx_genl_tac [`H`,`out_res`,`end_es`,`endG`,`endtn`,`endst`] >> strip_tac >>
  `storage_trace_frame tail_source` by
    (simp[Abbr `tail_source`] >>
     irule storage_trace_frame_bind_all >> reverse conj_tac
     >- (irule storage_trace_frame_bind_all >>
         simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
     gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
     simp[storage_trace_frame_lifts] >> gen_tac >> BETA_TAC >>
     irule storage_trace_frame_ignore_bind >> simp[storage_trace_frame_checks] >>
     irule storage_trace_frame_ignore_bind >> simp[storage_trace_frame_check_not_static] >>
     irule storage_trace_frame_ignore_bind >>
     simp[storage_trace_frame_state_updates, storage_trace_frame_return]) >>
  `valid_horizon cx st0 H mid.storage_trace` by
    (qpat_assum `!tail. tail_source _ = _` (qspec_then `[]` assume_tac) >>
     drule valid_horizon_frame >> disch_then drule >> simp[]) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (qpat_assum `!tail. eval_exprs cx topics _ = _` (qspec_then `[]` assume_tac) >>
     `storage_trace_frame (eval_exprs cx topics)` by simp[evaluate_storage_trace_frame] >>
     qpat_assum `storage_trace_frame (eval_exprs cx topics)`
       (mp_then (Pat `storage_trace_frame _`) mp_tac valid_horizon_frame) >>
     disch_then drule >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es s0` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
       (qspec_then `H` (drule_then strip_assume_tac)) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?vs. _) /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  qpat_x_assum `tailQ H out_res end_es endG endtn endst` mp_tac >>
  simp[Abbr `tailQ`] >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp endst` by
    (drule exprSimWordArgsTheory.expr_post_state >>
     disch_then (mp_tac o MATCH_MP stmt_state_rel_allocas_below_fmp) >> simp[]) >>
  `ctor_immutable_kept lo
     (FLAT (MAP (expr_accesses cenv.ce_modules) topics) ++ expr_accesses cenv.ce_modules data)
     cenv cx s0 tn0 endst endtn` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_append >>
     qexistsl_tac [`t`,`tn1`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules rawlog) cenv cx s0 tn0 endst endtn` by
    (irule bodyPtrDefsTheory.ctor_immutable_kept_accesses_mono >>
     goal_assum (drule_at Any) >> simp[Abbr `rawlog`,raw_log_argument_accesses]) >>
  simp[Abbr `Q`] >> qunabbrev_tac `rawlog` >>
  qpat_x_assum `(_ /\ _) \/ (_ /\ _)` kall_tac >>
  fs[expr_type_def, loweringPostsTheory.post_value_type_def] >>
  drule_all (SRULE [expr_type_def, loweringPostsTheory.post_value_type_def,
    loweringPostsTheory.expr_has_effect_thm] raw_log_topics_continuation_post) >>
  simp[expr_type_def, loweringPostsTheory.post_value_type_def]
QED

Resume raw_log_expr_sim_full[fixed_data]:
  qpat_x_assum `Abbrev (tailQ = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (tail_source = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (rawlog = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  BETA_TAC >>
  irule (INST_TYPE [alpha |-> ``:type``] raw_log_fixed_data_full) >>
  simp[expr_type_def, loweringPostsTheory.post_value_type_def,
       loweringPostsTheory.expr_has_effect_thm, evaluate_type_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `compile_call compile_expr cenv _ _ RawLog [_;data] NONE sa = _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]) >>
  conj_tac >- simp[loweringPostsTheory.post_value_type_word, compileEnvTheory.is_word_type_def] >>
  conj_tac >-
    (qexistsl [`env`,`es`,`mods`] >> simp[] >>
     irule exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
     qpat_assum `expr_body_pre_mods _ _ _ _ data mid` (irule_at Any)) >>
  qexistsl [`value`,`ops`,`s1`,`shadow_func`,`shadow_sm`,`shadow_sd`,`shadow_sn`,`sn`] >>
  fs[]
QED

Resume raw_log_expr_sim_full[dynamic_data]:
  qpat_x_assum `expr_type data <> BaseT (BytesT (Fixed 32)) ==> _`
    (drule_then strip_assume_tac) >>
  qpat_x_assum `sd = sm` SUBST_ALL_TAC >>
  qpat_x_assum `shadow_sd = shadow_sm` SUBST_ALL_TAC >>
  qpat_x_assum `Abbrev (tailQ = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (tail_source = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (rawlog = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  BETA_TAC >> irule raw_log_dynamic_data_full >>
  simp[expr_type_def, loweringPostsTheory.post_value_type_def,
       loweringPostsTheory.expr_has_effect_thm] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `expr_body_pre_mods _ _ _ _ data mid`
       (mp_tac o MATCH_MP expr_body_pre_mods_type_evaluates) >>
     simp[evaluate_type_def] >> IF_CASES_TAC >> simp[]) >>
  conj_tac >-
    simp[loweringPostsTheory.post_value_type_bytestring, compileEnvTheory.is_bytestring_type_def] >>
  qexistsl [`ops`,`shadow_func`,`shadow_sm`,`shadow_sn`] >> fs[]
QED

Finalise raw_log_expr_sim_full
