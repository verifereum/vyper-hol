(* Child outcome composition for account accessors. *)
Theory bodyFullBuiltinEnvAccountCompose
Ancestors
  loweringPosts[qualified,ignore_grammar] exprSimMemDefs[qualified,ignore_grammar]
  bodyFullShadowBodyInv
  bodyFullPreds bodySimFull exprSimAccounts exprSimSource exprSimHypsDefs
  gasOutcomeFullCompose gasOutcomeFull gasOutcomeInitialDomainMods gasExemptCert bodyFullGhostFrame exprSimMemoryStack
  exprBodyPreProps
  exprSimWordArgs exprSimWordBuiltins exprBopLowering exprLowering exprLoweringProps builtinSimple
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  gasShadowCompileStmtHelpers gasShadowState gasShadow vyperTyping vyperTypeSystem vyperAST
  fragGasSeqPtr emitHelper emitHelperProps compileEnv allocaHistory
  vyperStorageTrace vyperStorageFootprint fragExec exprSimUnopComposeProps
  vyperContext vyperState vyperInterpreter list
  venomInst venomState codegenRel contextCodegenRel unitTransformDefs
  ptrDiscipline memSafeRun ptrSafeRun fragGasOriginPtr
  bodyPtrDefs stateRelProj bodyFullBopOperandEntry bodyFullWordNotSource
  exprBodyPreProps bodyFullLinkedUnaryValue exprSimAbiDecodeCompose bodySimStmtFacts
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyGhostSiteFragment compilerInstructionSuffix ctorCallFreeRules loweringShapeDefs
Libs
  pairLib

Theorem self_codesize_full_path[local]:
  lower_value compile_expr cenv ty
      (Builtin (BaseT (UintT 256)) (Acc Codesize) [e1]) sa = (op,sb) /\
  is_self_addr e1 /\ fn_has_code sa sb func /\ ~s.vs_halted /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!out. step_inst_base (mk_inst sa.cs_next_id CODESIZE [] [out]) s =
    OK (update_var out w s)) ==>
  ?t G' tn'.
    t = (update_var (STRING #"%" (toString sa.cs_next_var)) w s
          with vs_inst_idx := SUC s.vs_inst_idx) /\
    G' = step_prov PG G (mk_inst sa.cs_next_id CODESIZE []
      [STRING #"%" (toString sa.cs_next_var)])
      (update_var (STRING #"%" (toString sa.cs_next_var)) w s) /\
    tn' = step_taint (mk_inst sa.cs_next_id CODESIZE []
      [STRING #"%" (toString sa.cs_next_var)]) s
      (update_var (STRING #"%" (toString sa.cs_next_var)) w s) tn /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >> fs[exprSimAccountsTheory.lower_value_self_codesize] >>
  drule emitted_insts_emit_op >> strip_tac >>
  simp[] >> gen_tac >>
  mp_tac (Q.INST [`opc` |-> `CODESIZE`, `args` |-> `[]:operand list`,
                  `a` |-> `sa`, `b` |-> `sb`, `w` |-> `w`,
                  `D` |-> `D`, `lo` |-> `lo`, `ctx` |-> `ctx`,
                  `func` |-> `func`, `PG` |-> `PG`, `G` |-> `G`,
                  `tn` |-> `tn`, `s` |-> `s`, `explicit` |-> `explicit`]
    (Q.INST [`retaint` |-> `F`] typedCopyOriginPtrBaseTheory.typed_copy_origin_ptr_emit_op_path)) >>
  simp[is_terminator_def, inst_mem_below_frontier_def, inst_dload_in_section_def,
       ptr_inst_ok_def, access_ok_def, taint_ok_def, mk_inst_def,
       source_memory_read_ranges_def, source_memory_write_ranges_def] >>
  simp[GSYM mk_inst_def, venomExecSemanticsTheory.step_inst_non_invoke,
       update_var_def] >>
  disch_then (qx_choose_then `out` strip_assume_tac) >> gvs[]
QED

Theorem self_codesize_sim_full[local]:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty es.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ shadow_body_inv_mods mods exps ctx shadow_ctx /\
    expr_body_pre_mods mods cenv cx env
      (Builtin (BaseT (UintT 256)) (Acc Codesize)
        [Builtin (BaseT AddressT) (Env SelfAddr) []]) es ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty
      (Builtin (BaseT (UintT 256)) (Acc Codesize)
        [Builtin (BaseT AddressT) (Env SelfAddr) []]) es
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[storage_trace_frame_bind, cj 5 evaluate_storage_trace_frame,
       storage_trace_frame_read_result] >>
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (drule_then strip_assume_tac) >>
  `allocas_from lo s0` by fs[ghost_inv_at_def] >>
  `s0.vs_code = cx.txn.code` by
    (drule stmt_state_rel_state_rel >>
     simp[loweringStateRelDefsTheory.state_rel_def,
          loweringStateRelDefsTheory.accounts_rel_def]) >>
  `LENGTH cx.txn.code < dimword (:256)` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
     simp[expr_sim_inv_mods_def,
          vyperTypeInvariantsTheory.context_well_typed_def, wordsTheory.dimword_def]) >>
  `!out. step_inst_base (mk_inst sa.cs_next_id CODESIZE [] [out]) s0 =
      OK (update_var out (n2w (LENGTH cx.txn.code)) s0)` by
    simp[venomExecSemanticsTheory.step_inst_base_opcode_eqs,
         venomInstTheory.mk_inst_def, venomExecSemanticsTheory.exec_read0_def] >>
  `is_self_addr (Builtin (BaseT AddressT) (Env SelfAddr) [])` by
    simp[is_self_addr_def] >>
  drule_all self_codesize_full_path >>
  disch_then (qspecl_then [`tn0`, `gas_explicit_sites ctx shadow_ctx`, `PG`, `G0`]
    strip_assume_tac) >>
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl_tac [`G'`, `es`, `INL (IntV (&LENGTH cx.txn.code))`, `t`, `tn'`] >>
  simp[exprSimAccountsTheory.self_codesize_source_bind_all_tails] >>
  qx_gen_tac `H` >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  gvs[exprSimAccountsTheory.lower_value_self_codesize,
      exprSimMemDefsTheory.expr_store_bound_def, expr_type_def,
      is_word_type_def, update_var_def, alloca_history_def] >>
  drule emitted_insts_emit_op >> strip_tac >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    gvs[emit_op_def, comp_bind_def, fresh_var_def, fresh_id_def,
        comp_ignore_bind_def, comp_return_def, emit_def] >>
  simp[] >>
  `!x. not_fresh_at sa x ==> x <> STRING #"%" (toString sa.cs_next_var)` by
    (simp[loweringStateRelDefsTheory.not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  conj_tac >- suspend "self_word_post" >>
  conj_tac >- suspend "self_history" >>
  suspend "self_ghosts"
QED

Resume self_codesize_sim_full[self_word_post]:
  irule expr_post_word_intro >>
  simp[expr_type_def, is_word_type_def, loweringSliceTheory.word_value_def,
       valueEncodingTheory.typed_val_to_w256_def,
       valueEncodingTheory.val_to_w256_def, integer_wordTheory.i2w_def,
       eval_operand_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  simp[loweringPostsTheory.pure_frame_def] >>
  conj_tac
  >- (gvs[vyperStorageFootprintTheory.storage_well_formed_on_def] >>
      rpt gen_tac >> Cases_on `b` >>
      gvs[vyperStorageBackendTheory.get_storage_def] >>
      metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_def,
                vyperStorageBackendTheory.get_storage_def]) >>
  conj_tac
  >- (irule wb_frame_readonly_tail >>
      qexistsl_tac [`sa`, `s0`] >>
      simp[wb_frame_refl, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]) >>
  `not_local_ptr cenv es.scopes (STRING #"%" (toString sa.cs_next_var))` by
    (irule exprSimOperandsTheory.fresh_not_local_ptr >> qexists_tac `sa` >> simp[] >> metis_tac[]) >>
  drule_all stmt_state_rel_update_var >>
  disch_then (qspec_then `val_to_w256 (IntV (&LENGTH cx.txn.code))` mp_tac) >>
  simp[update_var_def] >> strip_tac >>
  `s0 with <|vs_vars := s0.vs_vars |+ (STRING #"%" (toString sa.cs_next_var),
       val_to_w256 (IntV (&LENGTH cx.txn.code)));
       vs_inst_idx := SUC (LENGTH sa.cs_current_insts)|> =
   (s0 with vs_vars := s0.vs_vars |+ (STRING #"%" (toString sa.cs_next_var),
       val_to_w256 (IntV (&LENGTH cx.txn.code)))) with
       vs_inst_idx := SUC (LENGTH sa.cs_current_insts)` by simp[] >>
  `n2w (LENGTH cx.txn.code) = val_to_w256 (IntV (&LENGTH cx.txn.code))` by
    simp[valueEncodingTheory.val_to_w256_def, integer_wordTheory.i2w_def] >>
  metis_tac[stmt_state_rel_inst_idx]
QED

Resume self_codesize_sim_full[self_history]:
  fs[alloca_history_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `k < LENGTH sa.cs_current_insts`
  >- metis_tac[] >>
  `k = LENGTH sa.cs_current_insts` by decide_tac >> gvs[] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  first_x_assum (qspec_then `0` mp_tac) >>
  simp[] >> strip_tac >> gvs[mk_inst_def]
QED

Resume self_codesize_sim_full[self_ghosts]:
  conj_tac
  >- (fs[ghost_sites_placed_def, step_prov_def, out_prov_def,
         set_prov_def, mk_inst_def, finite_mapTheory.FLOOKUP_DRESTRICT] >>
      rpt strip_tac >> first_x_assum drule >> simp[]) >>
  conj_tac
  >- (match_mp_tac ghost_inv_at_exterior_frame >>
      qexistsl_tac [`es`, `G0`, `tn0`, `s0`, `sa`] >>
      simp[lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE,
           step_prov_def, out_prov_def, set_prov_def, mk_inst_def,
           finite_mapTheory.FLOOKUP_DRESTRICT, step_taint_def, op_taint_def,
           set_var_taint_def, out_taint_def, mem_taint_def,
           new_site_bytes_def, step_writes_def, source_memory_write_ranges_def,
           written_taint_def, range_bytes_def, adopt_reset_def,
           store_taint_def, imm_taint_def] >>
      simp[pred_setTheory.EXTENSION, finite_mapTheory.flookup_thm] >>
      metis_tac[freshWritesTheory.not_fresh_at_mono])
  >- (conj_tac
      >- (simp[bodyPtrDefsTheory.ptr_val_ok_def, compileEnvTheory.is_word_type_def,
               step_prov_def, out_prov_def, set_prov_def, op_prov_def,
               mk_inst_def, finite_mapTheory.FLOOKUP_DRESTRICT,
               finite_mapTheory.FDOM_DRESTRICT,
               step_taint_def, op_taint_def, set_var_taint_def, out_taint_def,
               finite_mapTheory.FLOOKUP_UPDATE, finite_mapTheory.FLOOKUP_DEF,
               pred_setTheory.EXTENSION, mem_taint_def, new_site_bytes_def,
               step_writes_def, source_memory_write_ranges_def,
               written_taint_def, range_bytes_def])
      >- (conj_tac
          >- (irule bodyPtrEnvBuiltinsEdgesTheory.single_output_ghost_kept_at >>
          simp[bodyPtrDefsTheory.ghost_kept_at_def,
               bodyPtrEnvBuiltinsEdgesTheory.step_taint_no_memory_effect,
               mk_inst_def, source_memory_write_ranges_def,
               written_taint_def, update_var_def] >>
          metis_tac[]) >>
          simp[ctor_immutable_kept_def,
               bodyPtrEnvBuiltinsEdgesTheory.step_taint_no_memory_effect,
               source_memory_write_ranges_def, written_taint_def, mk_inst_def,
               source_memory_read_ranges_def, step_writes_def]))
QED

Finalise self_codesize_sim_full[local]

Theorem account_full_from_suffix:
  (!item bs ee cx v x sa op sb func st0 cenv s ctx G tn DF lo d explicit PG.
    item <> Code /\ LENGTH bs = 20 /\ accounts_well_typed ee.accounts /\
    unop_result cx (account_item_type item) (Acc item) [BaseT AddressT]
      (BytesV bs) ee = INL v /\
    (case item of
       Balance => emit_op BALANCE [x]
     | Codesize => emit_op EXTCODESIZE [x]
     | Codehash => emit_op EXTCODEHASH [x]
     | IsContract => comp_bind (emit_op EXTCODESIZE [x])
                        (\c. emit_op GT [c; Lit 0w])
     | Address => comp_return x | Code => comp_return x) sa = (op,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    storage_trace_domain cx st0 ee.storage_trace /\ local_ptrs_reserved cenv sa /\
    (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    eval_operand x s = SOME (typed_val_to_w256 (BaseTV AddressT) (BytesV bs)) /\
    op_taint tn x = {} /\ op_prov G x = NONE /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\ alloca_history func s /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee s /\
      storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn s) ==>
    ?t G' tn'.
      ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      local_ptrs_reserved cenv sb /\ alloca_history func t /\
      t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
      t.vs_alloca_next = s.vs_alloca_next /\
      tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
      tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
      (!p. not_fresh_at sa p ==>
        lookup_var p t = lookup_var p s /\ FLOOKUP G' p = FLOOKUP G p /\
        op_taint tn' (Var p) = op_taint tn (Var p)) /\
      op_taint tn' op = {} /\ op_prov G' op = NONE /\
      (!tv. evaluate_type (get_tenv cx) (account_item_type item) = SOME tv ==>
        eval_operand op t = SOME (typed_val_to_w256 tv v)) /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
          (s,G,tn) [] (OK t,G',tn') /\
        stmt_state_rel H ctx func cenv cx ee t /\
        storage_well_formed_on cx ee (FST H) /\
        ghost_inv_at (DF H) lo d cenv cx ee G' tn' t)) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty item e es.
    item <> Code /\ expr_type e = BaseT AddressT /\
    body_exprs_full_ok_mods mods exps cx [e] /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env
      (Builtin (account_item_type item) (Acc item) [e]) es ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty
      (Builtin (account_item_type item) (Acc item) [e]) es
Proof
  disch_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `is_self_codesize (Acc item) [e]`
  >- (`item = Codesize /\ ?self_ty. e = Builtin self_ty (Env SelfAddr) []` by
        (Cases_on `item` >> gvs[is_self_codesize_def] >>
         qpat_x_assum `is_self_addr e` mp_tac >>
         rewrite_tac[is_self_addr_def] >>
         Cases_on `e` >> gvs[is_self_addr_def] >>
         Cases_on `b` >> gvs[is_self_addr_def] >>
         Cases_on `l` >> Cases_on `e` >> gvs[is_self_addr_def]) >>
      gvs[account_item_type_def, vyperASTTheory.expr_type_def] >>
      irule self_codesize_sim_full >> goal_assum (drule_at Any) >> simp[] >>
      goal_assum (drule_at Any) >> qexists_tac `tops` >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (drule expr_body_pre_mods_builtin_arg >> simp[] >>
     metis_tac[expr_body_pre_mods_inv]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (BaseT AddressT) e es` by
    (irule bop_operand_sim_full_mods >>
     qpat_assum `body_exprs_full_ok_mods _ _ _ _`
       (mp_tac o REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     simp[] >> strip_tac >> goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`env`, `cenv.ce_module`, `tops`] >> simp[]) >>
  rw[expr_sim_full_def] >>
  drule_all lower_value_acc >> strip_tac >>
  rename1 `lower_value compile_expr cenv (BaseT AddressT) e sa = (x,s1)` >>
  `cs_extends sa s1 /\ sa.cs_next_var <= s1.cs_next_var` by
    (`is_word_type (expr_type e)` by simp[is_word_type_def] >>
     drule_all expr_body_pre_mods_lower_value_word_shape >> simp[]) >>
  `cs_extends s1 sb /\ s1.cs_next_var <= sb.cs_next_var` by
    (Cases_on `item` >> gvs[comp_return_def, cs_extends_refl, comp_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> imp_res_tac emit_op_extends_next_var >>
     metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]) >>
  `fn_has_code sa s1 func /\ fn_has_code s1 sb func` by
    (irule fn_has_code_split >> simp[]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (irule expr_body_pre_mods_value_admissible >> goal_assum (drule_at Any)) >>
  `~is_self_codesize (Acc item) [gas_shadow_expr e]` by
    (qpat_assum `~is_self_codesize (Acc item) [e]` mp_tac >>
     Cases_on `item` >>
     fs[is_self_codesize_def, gasShadowCompileHelpersTheory.gas_shadow_self_addr]) >>
  `?sx ss1. lower_value compile_expr (gas_shadow_env T cenv) (BaseT AddressT)
      (gas_shadow_expr e) shadow_sa = (sx,ss1) /\
    (case item of
       Balance => emit_op BALANCE [sx]
     | Codesize => emit_op EXTCODESIZE [sx]
     | Codehash => emit_op EXTCODEHASH [sx]
     | IsContract => comp_bind (emit_op EXTCODESIZE [sx])
                         (\c. emit_op GT [c; Lit 0w])
     | Address => comp_return sx | Code => comp_return sx) ss1 = (op,shadow_sb)` by
    (irule lower_value_acc >> simp[] >>
     qexistsl_tac [`account_item_type item`, `ty`] >>
     gvs[gas_shadow_expr_def, gas_shadow_builtin_def]) >>
  `sx = x /\ gas_shadow_state s1 ss1` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = (x,s1)` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _`
       (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `sx = x` (SUBST_ALL_TAC o SYM) >>
  `fn_has_code shadow_sa ss1 shadow_func` by
    (qpat_assum `_ ss1 = (op,shadow_sb)` mp_tac >>
     qpat_assum `fn_has_code shadow_sa shadow_sb shadow_func` mp_tac >>
     qpat_assum `item <> Code` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     Cases_on `item` >> gvs[comp_return_def, comp_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> imp_res_tac emitted_insts_emit_op >>
     imp_res_tac emit_op_extends >>
     gvs[fn_has_code_def, emitted_blocks_def, same_blocks_def] >>
     metis_tac[rich_listTheory.IS_PREFIX_APPEND, rich_listTheory.IS_PREFIX_TRANS]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e es`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  simp[] >> disch_then (drule_all_then assume_tac) >>
  `bind (eval_expr cx (Builtin (account_item_type item) (Acc item) [e]))
      (read_result cx) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v ee. (unop_result cx (account_item_type item) (Acc item)
                   [expr_type e] v ee,ee))` by
    (irule eval_expr_unop_action_general >> simp[builtin_args_length_ok_def]) >>
  pop_assum SUBST1_TAC >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_unary_value >>
  qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  reverse (rpt conj_tac)
  >~ [`storage_trace_frame _`] >- simp[storage_trace_frame_def, exprSimUnopPropsTheory.unop_result_def]
  >~ [`!H res ee HG tm t. childQ H res ee HG tm t ==> ?v. res = INL v`]
  >- (simp[Abbr `childQ`] >> rpt strip_tac >> goal_assum (drule_at Any))
  >- (simp[Abbr `childR`] >> rpt strip_tac >> Cases_on `res` >>
      gvs[exprSimDefsTheory.expr_exit_def, stmtSimPropsTheory.expr_exit_INR_type,
          exprSimDefsTheory.halt_exit_def]) >>
  suspend "account_suffix"
QED

Resume account_full_from_suffix[account_suffix]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`,`v`] >>
  BETA_TAC >> strip_tac >> gvs[] >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> childQ _ _ _ _ _ _`
    mp_tac >> simp[Abbr `childQ`] >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
  `bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    (qpat_assum `!tail. bind (eval_expr cx e) _ _ = _`
       (qspec_then `[]` mp_tac) >> simp_tac (srw_ss()) [listTheory.APPEND_NIL] >>
     asm_rewrite_tac[]) >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  drule_all expr_body_pre_mods_word_value >>
  simp[vyperValueTheory.evaluate_type_def] >> strip_tac >>
  Cases_on `v` >> gvs[value_has_type_def] >>
  `accounts_well_typed mid.accounts` by
    (`expr_body_pre_mods mods cenv cx env e
       (es with gas_obs := gas_explicit marks s0.vs_gas_readings)` by
       simp[abi_decode_pre_mods_gas_obs] >>
     drule_all (REWRITE_RULE [ETA_THM] expr_body_pre_eval_mods) >>
     simp[expr_sim_inv_mods_def]) >>
  `op_taint tn1 sx = {} /\ op_prov G1 sx = NONE` by
    fs[ptr_val_ok_def] >>
  `unop_result cx (account_item_type item) (Acc item) [BaseT AddressT]
      (BytesV l) mid = INL (evaluate_account_op item l
        (lookup_account (word_of_bytes_be l) mid.accounts))` by
    simp[exprSimUnopPropsTheory.unop_result_def, evaluate_builtin_def] >>
  `eval_operand sx t = SOME (typed_val_to_w256 (BaseTV AddressT) (BytesV l))` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then mp_tac) >>
     fs[loweringPostsTheory.expr_post_def, loweringPostsTheory.expr_val_rel_def,
        loweringPostsTheory.post_value_type_word, is_word_type_def,
        vyperValueTheory.evaluate_type_def]) >>
  `local_ptrs_reserved cenv s1` by metis_tac[local_ptrs_reserved_next_var] >>
  `(!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at s1 p) /\
   (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at s1 p)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      stmt_state_rel H ctx func cenv cx mid t /\
      storage_well_formed_on cx mid (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >> fs[loweringPostsTheory.expr_post_def]) >>
  qpat_x_assum `!item bs ee cx v x sa op sb func st0 cenv s ctx G tn DF lo d explicit PG. _`
    (drule_all_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`] strip_assume_tac)) >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`, `mid`,
    `INL (evaluate_account_op item l (lookup_account (word_of_bytes_be l) mid.accounts))`,
    `t'`, `tn'`] >>
  simp[exprSimUnopPropsTheory.unop_result_def, evaluate_builtin_def] >>
  qx_gen_tac `H` >> strip_tac >>
  `is_word_type (account_item_type item)` by
    (Cases_on `item` >> fs[account_item_type_def, is_word_type_def]) >>
  `ptr_val_ok cx (account_item_type item)
      (evaluate_account_op item l (lookup_account (word_of_bytes_be l) mid.accounts))
      op G' tn' t'` by (irule ptr_val_ok_word >> simp[]) >>
  qpat_x_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >> simp[] >> strip_tac >>
  `ghost_sites_placed ctx G' t'` by
    (`alloca_inv t` by
       (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> stmt_state_rel _ _ _ _ _ _ t /\ _`
          (drule_then (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca o CONJUNCT1))) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts s1 sb)` by
       (rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
        qpat_assum `_ s1 = (op,sb)` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        Cases_on `item` >> simp[comp_return_def, comp_bind_def] >>
        rpt (pairarg_tac >> fs[]) >> strip_tac >> gvs[DROP_LENGTH_NIL] >>
        rewrite_tac[GSYM state_inst_suffix_def] >>
        rpt (qpat_x_assum `emit_op _ _ _ = (_,_)`
          (fn th => SUBST1_TAC (SYM (REWRITE_RULE [pairTheory.SND] (AP_TERM ``SND : operand # compile_state -> compile_state`` th))))) >>
        rpt (irule (BETA_RULE (Q.INST [`P` |-> `\opc. opc <> PARAM`]
          opcode_every_emit_op_suffix)) >> simp[]) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `gas_origin_ptr_path F _ (t,G1,tn1) [] (OK t',G',tn')` (fn path =>
       let
         val rule = REWRITE_RULE [GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment
         val tail = PART_MATCH (fst o dest_imp) rule (concl path)
       in
         mp_tac (MP (Q.INST [`sa` |-> `s1`, `sb` |-> `sb`,
           `mods` |-> `mods`, `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path)
       end) >>
     asm_rewrite_tac[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
    (drule bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >> simp[]) >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn'` by
    (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` mp_tac >>
     qpat_assum `!p. not_fresh_at s1 p ==> _` mp_tac >>
     qpat_assum `sa.cs_next_var <= s1.cs_next_var` mp_tac >>
     qpat_assum `tn'.t_mem = tn1.t_mem` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     gvs[ghost_kept_at_def] >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  simp[expr_type_def, exprSimMemDefsTheory.expr_store_bound_word] >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >> simp[loweringPostsTheory.expr_post_def] >> strip_tac >>
  simp[loweringPostsTheory.expr_post_def, expr_type_def, loweringPostsTheory.expr_val_at_def] >>
  rpt conj_tac
  >~ [`loweringPosts$expr_val_rel _ _ _ _ _`]
  >- (`?tv. evaluate_type (get_tenv cx) (account_item_type item) = SOME tv` by
        (Cases_on `item` >> fs[account_item_type_def, vyperValueTheory.evaluate_type_def]) >>
      simp[loweringPostsTheory.expr_val_rel_def] >>
      qpat_assum `!tv. evaluate_type _ (account_item_type item) = SOME tv ==> _`
        (drule_then assume_tac) >>
      goal_assum (drule_at Any) >> fs[])
  >- (qx_genl_tac [`p`,`w`] >> strip_tac >>
      `not_fresh_at s1 p` by
        (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
      qpat_assum `!p. not_fresh_at s1 p ==> lookup_var p t' = _ /\ _`
        (drule_then strip_assume_tac) >>
      qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> _`
        (qspecl_then [`p`,`w`] mp_tac) >> fs[])
  >- (qx_genl_tac [`aid`,`off`,`sz`] >> strip_tac >>
      qpat_assum `!aid off sz. _ ==> mem_bytes_at _ _ _ = _`
        (qspecl_then [`aid`,`off`,`sz`] mp_tac) >> fs[] >>
      disch_then irule >> first_assum ACCEPT_TAC)
  >- (irule exprSimPropsTheory.locals_kept_mem_tail >> qexists_tac `t` >> simp[])
  >- (strip_tac >> irule exprSimPropsTheory.pure_frame_mem_tail >>
      qexists_tac `t` >> fs[]) >>
  `expr_accesses cenv.ce_modules (Builtin (account_item_type item) (Acc item) [e]) =
   expr_accesses cenv.ce_modules e` by
    simp[NoAsms, vyperSubscriptOverlapTheory.expr_accesses_def,
         vyperSubscriptOverlapTheory.accesses_expr_def,
         vyperTypeCallGraphTheory.int_calls_expr_def,
         vyperSubscriptOverlapTheory.risky_builtin_def,
         vyperSubscriptOverlapTheory.reached_functions_def] >>
  qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s0 tn0 t tn1`
    mp_tac >>
  qpat_assum `t'.vs_memory = t.vs_memory` (fn mem =>
    qpat_assum `tn'.t_mem = tn1.t_mem` (fn taint =>
      simp[NoAsms, ctor_immutable_kept_def, mem, taint] >>
      fs[]))
QED

Finalise account_full_from_suffix
