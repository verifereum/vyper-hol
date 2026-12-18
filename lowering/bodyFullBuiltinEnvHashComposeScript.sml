Theory bodyFullBuiltinEnvHashCompose
Ancestors bodyFullPostsMods[qualified,ignore_grammar]
  bodyFullShadowBodyInv bodyFullHashKeccakFixed[qualified,ignore_grammar]
 bodyFullPreds bodySimFull gasOutcomeFullCompose bodyFullGhostFrame
 gasShadowCompileStmtHelpers gasShadowState exprSimSource exprSimHypsDefs
 exprSimWordBuiltins exprSimUnopComposeProps exprSimUnopProps exprUnopSimDefs exprSimWordArgs exprSimProps exprSimOperands
 exprLoweringProps exprLowering exprBopLowering loweringPosts valueEncoding
 bodyPtrDefs ptrDiscipline ptrSafeRun loweringStateRelDefs
 vyperStorageTrace vyperStorageFootprint vyperInterpreter vyperTypeSystem
 builtinProps builtinSimple compileEnv emitHelperProps allocaHistory
 codegenRel contextCodegenRel fragExec list pair finite_map
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  bodyFullWordNotSource exprBodyPreProps exprSimBuiltins
  gasOutcomeFullBindMods gasExemptCertMods
  bodyFullBuiltinEnvHashPost bodyFullUnwrapRun[qualified,ignore_grammar]
  bodyGhostSiteFragment compilerInstructionSuffix ctorCallFreeOps ctorCallFreeRules

val hash_suffix_placement_tac =
  qpat_assum `gas_origin_ptr_path _ (t,G1,tn1) [] (OK t',G',tn')`
    (fn path =>
       let val rule = REWRITE_RULE [GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment
           val tail = PART_MATCH (fst o dest_imp) rule (concl path)
       in
         mp_tac (MP (Q.INST [`sa` |-> `sm`, `sb` |-> `sb`, `mods` |-> `mods`,
           `exps` |-> `exps`, `ce` |-> `cenv`, `cx` |-> `cx`] tail) path)
       end) >>
  `alloca_inv t` by
    (qpat_assum `expr_post H ctx func cenv cx e es sa sm s0 mid _ _ t`
       (ACCEPT_TAC o cj 2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o
        cj 1 o REWRITE_RULE [expr_post_def])) >>
  simp[]

Theorem hash_builtin_value_from_suffixes:
 (!arg sa op sb func st0 cenv cx mid s ctx DF lo d G tn explicit PG i.
 compile_blockhash arg sa = (op,sb) /\ fn_has_code sa sb func /\
 fn_inst_ids_distinct func /\ storage_trace_domain cx st0 mid.storage_trace /\
 local_ptrs_reserved cenv sa /\
 (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
 (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
 0 <= i /\ i < 2 ** 256 /\
 eval_operand arg s = SOME (typed_val_to_w256 (BaseTV (UintT 256)) (IntV i)) /\
 op_taint tn arg = {} /\ op_prov G arg = NONE /\
 (!p. arg = Var p ==> not_fresh_at sa p) /\
 ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
 s.vs_inst_idx = LENGTH sa.cs_current_insts /\ alloca_history func s /\
 (!H. valid_horizon cx st0 H mid.storage_trace ==>
   stmt_state_rel H ctx func cenv cx mid s /\
   storage_well_formed_on cx mid (FST H) /\
   ghost_inv_at (DF H) lo d cenv cx mid G tn s) ==>
 ?r G' tn'.
 (!H. valid_horizon cx st0 H mid.storage_trace ==>
   gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (r,G',tn') /\
   case unop_result cx (BaseT (BytesT (Fixed 32))) BlockHash
          [BaseT (UintT 256)] (IntV i) mid of
   | INL v => ?t. r = OK t /\
       ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
       t.vs_inst_idx = LENGTH sb.cs_current_insts /\
       expr_val_rel cx (BaseT (BytesT (Fixed 32))) v op t /\
       op_taint tn' op = {} /\ op_prov G' op = NONE /\
       stmt_state_rel H ctx func cenv cx mid t /\
       storage_well_formed_on cx mid (FST H) /\
       ghost_inv_at (DF H) lo d cenv cx mid G' tn' t /\
       alloca_history func t /\
       t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
       t.vs_alloca_next = s.vs_alloca_next /\
       tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
       tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
       (!p. not_fresh_at sa p ==> lookup_var p t = lookup_var p s /\
          FLOOKUP G' p = FLOOKUP G p /\
          op_taint tn' (Var p) = op_taint tn (Var p))
   | INR ex => expr_exit (INR ex) r /\ halt_exit H cx mid (INR ex) r /\
               create_size_exit_ok ctx (INR ex) r)) /\
 (!arg sa op sb func st0 cenv cx mid s ctx DF lo d G tn explicit PG i.
 emit_op BLOBHASH [arg] sa = (op,sb) /\
 fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
 storage_trace_domain cx st0 mid.storage_trace /\
 0 <= i /\ i < 2 ** 256 /\ local_ptrs_reserved cenv sa /\
 (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
 (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
 eval_operand arg s = SOME (typed_val_to_w256 (BaseTV (UintT 256)) (IntV i)) /\
 op_taint tn arg = {} /\ op_prov G arg = NONE /\
 ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
 s.vs_inst_idx = LENGTH sa.cs_current_insts /\ alloca_history func s /\
 (!H. valid_horizon cx st0 H mid.storage_trace ==>
 stmt_state_rel H ctx func cenv cx mid s /\ storage_well_formed_on cx mid (FST H) /\
 ghost_inv_at (DF H) lo d cenv cx mid G tn s)
 ==>
 ?t G' tn'.
 unop_result cx (BaseT (BytesT (Fixed 32))) BlobHash [BaseT (UintT 256)] (IntV i) mid =
   INL (evaluate_blob_hash cx.txn (Num i)) /\
 ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
 t.vs_inst_idx = LENGTH sb.cs_current_insts /\ local_ptrs_reserved cenv sb /\
 alloca_history func t /\ t.vs_memory = s.vs_memory /\
 t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
 tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
 tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
 (!p. not_fresh_at sa p ==> lookup_var p t = lookup_var p s /\
   FLOOKUP G' p = FLOOKUP G p /\ op_taint tn' (Var p) = op_taint tn (Var p)) /\
 (!rb. return_buf_frame rb cenv sa s ==> return_buf_frame rb cenv sb t) /\
 expr_val_rel cx (BaseT (BytesT (Fixed 32))) (evaluate_blob_hash cx.txn (Num i)) op t /\
 op_taint tn' op = {} /\ op_prov G' op = NONE /\
 (!H. valid_horizon cx st0 H mid.storage_trace ==>
 gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn') /\
 stmt_state_rel H ctx func cenv cx mid t /\ storage_well_formed_on cx mid (FST H) /\
 ghost_inv_at (DF H) lo d cenv cx mid G' tn' t)) ==>
 !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a bt args es.
 (bt = BlockHash \/ bt = BlobHash) /\
 builtin_args_length_ok bt (LENGTH args) /\ body_exprs_full_ok_mods mods exps cx args /\
 (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
 shadow_body_inv_mods mods exps ctx shadow_ctx /\
 body_const_cells_agree mods cx env es /\
 expr_body_pre_mods mods cenv cx env (Builtin a bt args) es ==>
 expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
   cenv cx ty (Builtin a bt args) es
Proof
  strip_tac >> rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `?e. args = [e] /\ a = BaseT (BytesT (Fixed 32)) /\
       expr_type e = BaseT (UintT 256)` by
    (drule expr_body_pre_mods_well_typed >>
     Cases_on `bt = BlockHash` >> gvs[cj 9 well_typed_expr_def, well_typed_builtin_app_def] >>
     Cases_on `args` >> gvs[] >> rename1 `e::rest` >> Cases_on `rest` >> gvs[]) >>
  qpat_x_assum `args = [e]` SUBST_ALL_TAC >>
  qpat_x_assum `a = BaseT _` SUBST_ALL_TAC >>
  `body_expr_full_ok_mods mods exps cx e` by
    fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule expr_body_pre_mods_builtin_arg >>
     conj_tac >- metis_tac[expr_body_pre_mods_inv] >>
     qexistsl [`BaseT (BytesT (Fixed 32))`,`[e]`,`bt`,`es`] >>
     Cases_on `bt = BlockHash` >> gvs[]) >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx ty e es` by
    (qpat_x_assum `body_expr_full_ok_mods _ _ _ _` mp_tac >>
     simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
          bodyFullPostsModsTheory.expr_sim_full_mods_widened] >> strip_tac >>
     qpat_assum `!DF lo d PG src tops ctx shctx fn shfn ce en ty st. _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,
          `shadow_ctx`,`func`,`shadow_func`,`cenv`,`env`,`ty`,`es`] mp_tac) >> simp[]) >>
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  `?x sm. lower_value compile_expr cenv ty e sa = (x,sm) /\
          (if bt = BlockHash then compile_blockhash x else emit_op BLOBHASH [x]) sm = (op,sb)` by
    (Cases_on `bt = BlockHash` >> gvs[] >> metis_tac[lower_value_blockhash,lower_value_blobhash]) >>
  `?shadow_sm.
     lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e)
       shadow_sa = (x,shadow_sm) /\ gas_shadow_state sm shadow_sm` by
    (`gas_shadow_compiles (lower_value compile_expr cenv ty e)
       (lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e))` by
       irule gas_shadow_stmt_lower_value_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o REWRITE_RULE [gas_shadow_compiles_def]) >>
     Cases_on `lower_value compile_expr (gas_shadow_env T cenv) ty (gas_shadow_expr e) shadow_sa` >>
     simp[]) >>
  `(if bt = BlockHash then compile_blockhash x else emit_op BLOBHASH [x]) shadow_sm = (op,shadow_sb)` by
    (qpat_assum `lower_value _ _ _ (gas_shadow_expr (Builtin _ _ _)) _ = _` mp_tac >>
     Cases_on `bt = BlockHash` >> gvs[gasShadowTheory.gas_shadow_expr_def,
       gasShadowTheory.gas_shadow_builtin_def] >-
       (qpat_assum `lower_value _ _ _ (Builtin _ BlockHash [gas_shadow_expr e]) shadow_sa = _`
          (strip_assume_tac o MATCH_MP lower_value_blockhash) >> gvs[]) >>
     qpat_assum `lower_value _ _ _ (Builtin _ BlobHash [gas_shadow_expr e]) shadow_sa = _`
       (strip_assume_tac o MATCH_MP lower_value_blobhash) >> gvs[]) >>
  `cs_extends sa sm /\ sa.cs_next_var <= sm.cs_next_var` by
    metis_tac[cj 2 compile_expr_grows] >>
  `cs_extends shadow_sa shadow_sm` by metis_tac[cj 2 compile_expr_grows] >>
  `cs_extends sm sb /\ cs_extends shadow_sm shadow_sb` by
    (`cs_appends (if bt = BlockHash then compile_blockhash x else emit_op BLOBHASH [x])` by
       (Cases_on `bt = BlockHash` >> simp[builtinMiscTheory.compile_blockhash_def, cs_appends_emit_helpers] >>
        rpt (rpt gen_tac >> FIRST [irule cs_appends_bind, irule cs_appends_ignore_bind] >>
             simp[cs_appends_emit_helpers])) >>
     metis_tac[cs_appends_def]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func /\ fn_has_code shadow_sa shadow_sm shadow_func` by
    metis_tac[fn_has_code_split] >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (irule unop_operand_admissible >>
     qexistsl [`BaseT (BytesT (Fixed 32))`,`bt`] >>
     Cases_on `bt = BlockHash` >>
     gvs[precompile_builtin_def, vyperContextTheory.is_self_codesize_def]) >>
  qpat_x_assum `expr_sim_full _ _ _ _ e es` (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sm`,`shadow_sa`,`shadow_sm`,`x`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  suspend "bind"
QED

Resume hash_builtin_value_from_suffixes[bind]:
  qmatch_assum_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ childQ childR` >>
  `bind (eval_expr cx (Builtin (BaseT (BytesT (Fixed 32))) bt [e])) (read_result cx) =
   bind (bind (eval_expr cx e) (read_result cx))
     (\v es. (unop_result cx (BaseT (BytesT (Fixed 32))) bt [expr_type e] v es, es))` by
    (irule eval_expr_unop_action_general >> Cases_on `bt = BlockHash` >>
     gvs[precompile_builtin_def, vyperContextTheory.is_self_codesize_def]) >>
  pop_assum SUBST1_TAC >>
  irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- ((rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >> goal_assum (drule_at Any) >> simp[] >> (bossLib.gvs [])))
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- simp[storage_trace_frame_bind_all, cj 5 evaluate_storage_trace_frame, storage_trace_frame_read_result]
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> Cases_on `bt = BlockHash` >> gvs[] >> simp[storage_trace_frame_def,unop_result_def]) >>
  qexists `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (qunabbrev_tac `childR` >>
      irule gas_outcome_full_mods_post_source >>
      first_assum (irule_at Any) >> simp[exprSimDefsTheory.expr_exit_def] >>
      rpt strip_tac >> Cases_on `res` >> gvs[exprSimDefsTheory.expr_exit_def]) >>
  suspend "suffix"
QED

Resume hash_builtin_value_from_suffixes[suffix]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  qunabbrev_tac `childQ` >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (fn th => assume_tac (BETA_RULE th) >>
              drule_then strip_assume_tac (BETA_RULE th)) >>
  qpat_x_assum `res = INL _` SUBST_ALL_TAC >>
  disj1_tac >> qexists `v` >> simp[] >>
  `bind (eval_expr cx e) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
     (INL v, mid with gas_obs := [])` by
    (qpat_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
     pure_rewrite_tac[APPEND_NIL] >> disch_then ACCEPT_TAC) >>
  `is_word_type (expr_type e)` by simp[is_word_type_def] >>
  drule_all expr_body_pre_mods_word_value >> strip_tac >>
  `value_has_type (BaseTV (UintT 256)) v` by gvs[vyperValueTheory.evaluate_type_def] >>
  `?i. v = IntV i /\ 0 <= i /\ i < 2 ** 256` by
    (qpat_assum `value_has_type (BaseTV _) v` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `v` >> simp[vyperTypingTheory.value_has_type_def] >> intLib.COOPER_TAC) >>
  qpat_x_assum `v = IntV i` SUBST_ALL_TAC >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `eval_operand x t = SOME (typed_val_to_w256 (BaseTV (UintT 256)) (IntV i)) /\
   op_taint tn1 x = {} /\ op_prov G1 x = NONE` by
    gvs[expr_post_def, expr_val_rel_def, ptr_val_ok_def, is_word_type_def,
        post_value_type_word, vyperValueTheory.evaluate_type_def] >>
  `(!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p) /\
   (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sm p)` by
    metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `!p. x = Var p ==> not_fresh_at sm p` by
    (drule_all expr_body_pre_mods_lower_value_word_shape >> strip_tac >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx mid t /\
     storage_well_formed_on cx mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (gen_tac >> disch_tac >>
     qpat_assum `!K. valid_horizon _ _ K mid.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (strip_assume_tac o REWRITE_RULE [sumTheory.INL_11]) >>
     gvs[expr_post_def]) >>
  Cases_on `bt = BlockHash` >> gvs[]
  >- suspend "block" >>
  suspend "blob"
QED

Resume hash_builtin_value_from_suffixes[block]:
  qpat_x_assum `!arg sa' op' sb' func' st0' cenv' cx' mid' s ctx' DF' lo' d' G tn explicit PG' i'. emit_op BLOBHASH _ _ = _ /\ _ ==> _` kall_tac >>
  qpat_x_assum `!arg sa' op' sb' func' st0' cenv' cx' mid' s ctx' DF' lo' d' G tn explicit PG' i'. compile_blockhash _ _ = _ /\ _ ==> _` drule_all >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`] strip_assume_tac) >>
  `mid with gas_obs := [] = mid` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  rewrite_tac[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists `[]` >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`unop_result cx (BaseT (BytesT (Fixed 32))) BlockHash [BaseT (UintT 256)] (IntV i) mid`, `mid`, `r`, `G'`, `tn'`] >>
  simp[unop_result_gas_obs] >>
  gen_tac >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  Cases_on `unop_result cx (BaseT (BytesT (Fixed 32))) BlockHash [BaseT (UintT 256)] (IntV i) mid`
  >- suspend "block_success" >>
  suspend "block_exit"
QED

Resume hash_builtin_value_from_suffixes[block_success]:
  disch_then (strip_assume_tac o BETA_RULE o REWRITE_RULE [sumTheory.sum_case_def]) >>
  disj1_tac >> qexists `t'` >> simp[] >>
  suspend "block_post"
QED

Resume hash_builtin_value_from_suffixes[block_exit]:
  disch_then (strip_assume_tac o BETA_RULE o REWRITE_RULE [sumTheory.sum_case_def]) >>
  `y <> HaltException` by
    (qpat_assum `unop_result _ _ BlockHash _ _ _ = INR y` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[unop_result_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  disj2_tac >>
  `exit_result r /\ (!u. r <> Halt u)` by
    (qpat_assum `expr_exit _ r` mp_tac >>
     qpat_assum `y <> HaltException` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `y` >> Cases_on `r` >>
     simp[exprSimDefsTheory.expr_exit_def, exit_result_def] >>
     gen_tac >> Cases_on `e'` >> simp[exprSimDefsTheory.expr_exit_def, exit_result_def]) >>
  simp[Abbr `childR`, exprSimDefsTheory.halt_exit_def] >>
  qpat_assum `expr_exit _ r` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
  metis_tac[stmtSimPropsTheory.expr_exit_INR_type]
QED

Resume hash_builtin_value_from_suffixes[blob]:
  qpat_x_assum `!arg sa' op' sb' func' st0' cenv' cx' mid' s ctx' DF' lo' d' G tn explicit PG' i'. compile_blockhash _ _ = _ /\ _ ==> _` kall_tac >>
  qpat_x_assum `!arg sa' op' sb' func' st0' cenv' cx' mid' s ctx' DF' lo' d' G tn explicit PG' i'. emit_op BLOBHASH _ _ = _ /\ _ ==> _` drule_all >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`] strip_assume_tac) >>
  `mid with gas_obs := [] = mid` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  rewrite_tac[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists `[]` >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`INL (evaluate_blob_hash cx.txn (Num i))`, `mid`, `OK t'`, `G'`, `tn'`] >>
  simp[unop_result_gas_obs] >>
  gen_tac >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then strip_assume_tac >>
  simp[exit_result_def] >> suspend "blob_post"
QED

Resume hash_builtin_value_from_suffixes[blob_post]:
  qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_tac >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
    (qpat_assum `emit_op BLOBHASH _ sm = (op,sb)`
       (strip_assume_tac o MATCH_MP added_insts_emit_op) >>
     simp[venomInstTheory.mk_inst_def]) >>
  `ghost_sites_placed ctx G' t'` by hash_suffix_placement_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
    (qpat_assum `stmt_state_rel _ ctx _ _ _ _ t'`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       exprSimMemDefsTheory.expr_store_bound_word, ptr_val_ok_def] >>
  conj_tac
  >- (irule unary_word_builtin_suffix_expr_post >>
      first_assum (irule_at Any) >>
      simp[is_word_type_def] >> metis_tac[]) >>
  conj_tac
  >- (irule bodyFullUnwrapRunTheory.ghost_kept_at_clean_suffix >>
      first_assum (irule_at Any) >> simp[] >>
      metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  fs[bodyPtrDefsTheory.ctor_immutable_kept_def,
     vyperSubscriptOverlapTheory.expr_accesses_def,
     vyperSubscriptOverlapTheory.accesses_expr_def,
     vyperSubscriptOverlapTheory.risky_builtin_def,
     vyperSubscriptOverlapTheory.reached_functions_def,
     vyperTypeCallGraphTheory.int_calls_expr_def] >> first_assum ACCEPT_TAC
QED

Resume hash_builtin_value_from_suffixes[block_post]:
  qpat_x_assum `r = OK t'` SUBST_ALL_TAC >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_tac >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
    (qpat_assum `compile_blockhash x sm = (op,sb)` mp_tac >>
     mp_tac (Q.INST [`P` |-> `\opc. opc <> PARAM`, `allow_params` |-> `F`,
       `prefix_len` |-> `LENGTH (state_insts sm)`, `st` |-> `sm`, `v` |-> `x`]
       opcode_every_blockhash) >>
     simp[loweringShapeDefsTheory.added_insts_def, state_inst_suffix_def,
          rich_listTheory.DROP_LENGTH_NIL]) >>
  `ghost_sites_placed ctx G' t'` by hash_suffix_placement_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t'` by
    (qpat_assum `stmt_state_rel _ ctx _ _ _ _ t'`
      (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp)) >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       exprSimMemDefsTheory.expr_store_bound_word, ptr_val_ok_def] >>
  conj_tac
  >- (irule unary_word_builtin_suffix_expr_post >>
      first_assum (irule_at Any) >>
      simp[is_word_type_def] >> metis_tac[]) >>
  conj_tac
  >- (irule bodyFullUnwrapRunTheory.ghost_kept_at_clean_suffix >>
      first_assum (irule_at Any) >> simp[] >>
      metis_tac[loweringShapeDefsTheory.not_fresh_at_mono]) >>
  fs[bodyPtrDefsTheory.ctor_immutable_kept_def,
     vyperSubscriptOverlapTheory.expr_accesses_def,
     vyperSubscriptOverlapTheory.accesses_expr_def,
     vyperSubscriptOverlapTheory.risky_builtin_def,
     vyperSubscriptOverlapTheory.reached_functions_def,
     vyperTypeCallGraphTheory.int_calls_expr_def] >> first_assum ACCEPT_TAC
QED

Finalise hash_builtin_value_from_suffixes
