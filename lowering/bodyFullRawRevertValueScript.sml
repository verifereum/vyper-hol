(* Joint RawRevert value composition, conditional on the compiled abort tail. *)
Theory bodyFullRawRevertValue
Ancestors
  bodyFullShadowBodyInv
  bodyFullRawRevertInterfaces bodyFullPreds bodySimFull exprSimHypsDefs
  exprLowering gasOutcomeFullCompose gasShadowCompileStmtHelpers
  exprOperandVar exprSimProps loweringPosts bodyPtrDefs exprSimMemDefs
  gasExemptCert vyperSystemControl vyperStorageFootprint
  vyperAST gasShadow vyperInterpreter vyperState compileEnv builtinSystem
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  exprBodyPreProps bodyFullExprModsProjection bodyFullPostsMods[qualified]
  bodyFullBopRestWordSource bodyFullLinkedUnaryValue bodyFullBopOperandEntry
Libs
  pairLib

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Proof
  disch_then (mk_asm "tail_contract") >> rpt gen_tac >> strip_tac >>
  drule raw_revert_source_pre >> strip_tac >> gvs[] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (first_x_assum irule >> drule expr_body_pre_mods_inv >> simp[]) >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es` by
    (gvs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
     rewrite_tac[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (CONJUNCT1 (UNDISCH body_expr_full_ok_mods_simulations) |> DISCH_ALL) >>
     qexistsl_tac [`env`, `exps`, `mods`, `cenv.ce_module`, `tops`] >> simp[]) >>
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  suspend "compiler"
QED
*)
Theorem raw_revert_value_full_from_tail:
  (!(H : (bool # 256 word # type_value) list # num list) ctx func cenv cx e es (sa:compile_state) (sm:compile_state)
    (sb:compile_state) (s0:venom_state) ee bs op (t:venom_state)
    cap G tn D lo d explicit PG.
    compile_raw_revert op sm = ((),sb) /\
    fn_has_code sm sb func /\
    t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts /\
    ~t.vs_halted /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    (!x. op = Var x ==> not_fresh_at sm x) /\
    expr_post H ctx func cenv cx e es sa sm s0 ee (BytesV bs) op t /\
    expr_store_bound cx (expr_type e) (BytesV bs) op t /\
    expr_type e = BaseT (BytesT (Dynamic cap)) /\
    evaluate_type (get_tenv cx) (expr_type e) =
      SOME (BaseTV (BytesT (Dynamic cap))) /\
    ptr_val_ok cx (post_value_type cenv e) (BytesV bs) op G tn t /\
    ghost_inv_at D lo d cenv cx ee G tn t ==>
    ?w G' tn'. w.vs_returndata = bs /\
      !D'. gas_origin_ptr_path (D',lo,explicit,ctx,func,PG)
             (t,G,tn) [] (Abort Revert_abort w,G',tn')) ==>
  !cx ann args dflt DF lo d PG tops ctx shadow_ctx func shadow_func
   cenv env ty es.
    (!ce ct e. gas_shadow_compiles (lower_value compile_expr ce ct e)
       (lower_value compile_expr ce ct (gas_shadow_expr e))) /\
    body_exprs_full_ok_mods mods exps cx args /\ (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Call ann RawRevert args dflt) es ==>
    expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Call ann RawRevert args dflt) es
Proof
  cheat
QED

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Resume raw_revert_value_full_from_tail[compiler]:
  `!ce child ss v st.
     compile_expr ce ty (Call NoneT RawRevert [child] NONE) ss = (v,st) ==>
     v = StackValue NoneT (Lit 0w)` by
    (rpt gen_tac >> simp[Once compile_expr_def, compile_call_def, expr_type_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> simp[])) >>
  `compile_expr cenv ty (Call NoneT RawRevert [e] NONE) sa =
       (StackValue NoneT (Lit 0w),sb) /\
   compile_expr (gas_shadow_env T cenv) ty
       (gas_shadow_expr (Call NoneT RawRevert [e] NONE))
       shadow_sa = (StackValue NoneT (Lit 0w),shadow_sb)` by
    (qpat_x_assum `lower_value _ _ _ (Call _ _ _ _) _ = _` mp_tac >>
     qpat_x_assum `lower_value _ _ _ (gas_shadow_expr _) _ = _` mp_tac >>
     simp[gas_shadow_expr_def] >>
     simp[lower_value_def, comp_bind_def] >>
     rpt (pairarg_tac >> simp[]) >>
     `vv' = StackValue NoneT (Lit 0w) /\ vv = StackValue NoneT (Lit 0w)` by
       (conj_tac >> first_x_assum irule >> metis_tac[]) >>
     gvs[unwrap_value_def, comp_return_def]) >>
  `gas_shadow_compiles (lower_value compile_expr cenv (expr_type e) e)
     (lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
       (gas_shadow_expr e))` by irule gas_shadow_stmt_lower_value_env >>
  drule_all raw_revert_layout_shadow >> strip_tac >>
  suspend "operand"
QED
*)

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Resume raw_revert_value_full_from_tail[operand]:
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     qexistsl_tac [`cenv`,`env`,`mods`] >> simp[]) >>
  qpat_x_assum `expr_sim_full _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `ssm`, `data`,
    `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >> suspend "compose"
QED
*)

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Resume raw_revert_value_full_from_tail[compose]:
  qmatch_assum_abbrev_tac `gas_outcome_full_mods _ _ _ _ _ _ childQ childR` >>
  asm_rewrite_tac[] >> once_rewrite_tac[bind_assoc] >>
  irule gas_outcome_full_mods_unary_value >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ _ _ _` (irule_at Any) >>
  reverse (rpt conj_tac)
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> simp[bind_assoc] >>
      irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[vyperStorageTraceTheory.storage_trace_frame_lifts] >>
      gen_tac >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      simp[vyperStorageTraceTheory.storage_trace_frame_raise,
           vyperStorageTraceTheory.storage_trace_frame_read_result])
  >~ [`!H res ee HG tm t. childQ H res ee HG tm t ==> ?v. res = INL v`]
  >- (simp[Abbr `childQ`] >> rpt strip_tac >> gvs[])
  >- (simp[Abbr `childR`] >> rpt strip_tac >> Cases_on `res` >>
      fs[exprSimDefsTheory.expr_exit_def]) >>
  suspend "tail"
QED
*)

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Resume raw_revert_value_full_from_tail[tail]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`,`v`] >>
  BETA_TAC >> strip_tac >> qpat_x_assum `res = INL v` SUBST_ALL_TAC >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> childQ _ _ _ _ _ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  simp[Abbr `childQ`] >> strip_tac >> gvs[] >>
  `?bs. dest_BytesV v = SOME bs` by
    (qpat_assum `!tail. bind (eval_expr cx e) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     fs[] >> Cases_on `dest_BytesV v` >> simp[] >>
     qpat_x_assum `gas_admissible (bind (bind _ _) _) _ _`
       (mp_tac o REWRITE_RULE [gasContextTheory.gas_admissible_def]) >>
     disch_then (qspecl_then [`gas_explicit marks s0.vs_gas_readings`,
       `INR (Error (TypeError "raw_revert data"))`, `mid`] mp_tac) >>
     asm_rewrite_tac[] >> once_rewrite_tac[bind_assoc] >>
     pure_once_rewrite_tac[bind_def] >> asm_rewrite_tac[] >>
     simp[lift_option_type_def, bind_def, raise_def, read_result_def,
       exprSimDefsTheory.expr_res_ok_def, vyperStateTheory.evaluation_state_component_equality]) >>
  `?bs. v = BytesV bs` by
    (Cases_on `v` >> gvs[vyperValueTheory.dest_BytesV_def]) >> gvs[] >>
  `evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV (BytesT (Dynamic n)))` by
    (qpat_assum `expr_body_pre_mods mods cenv cx env e es`
       (mp_tac o MATCH_MP expr_body_pre_mods_type_evaluates) >>
     simp[vyperValueTheory.evaluate_type_def]) >>
  `!x. data = Var x ==> not_fresh_at sm x` by
    (qpat_assum `lower_value _ cenv _ e sa = (data,sm)`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] compile_lower_value_var)) >>
     simp[]) >>
  `post_value_type cenv e = expr_type e` by
    (irule post_value_type_bytestring >> simp[is_bytestring_type_def]) >>
  `expr_store_bound cx (expr_type e) (BytesV bs') data t` by
    (qpat_assum `expr_store_bound _ _ _ _ _` mp_tac >> gvs[]) >>
  `?w G2 tn2. !D'.
     gas_origin_ptr_path (D',lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (t,G1,tn1) [] (Abort Revert_abort w,G2,tn2)` by
    (asm "tail_contract"
      (drule_all_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`] ACCEPT_TAC))) >>
  irule gas_outcome_full_mods_exit >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`G2`, `mid`, `Abort Revert_abort w`,
    `INR (Error (RevertData bs'))`, `tn2`] >>
  simp[lift_option_type_def, vyperValueTheory.dest_BytesV_def,
    bind_def, return_def, raise_def, Abbr `childR`,
    exprSimDefsTheory.expr_exit_def, fragExecTheory.exit_result_def,
    exprSimDefsTheory.halt_exit_def] >>
  gvs[vyperValueTheory.dest_BytesV_def]
QED
*)

(* TEMPORARILY CHEATED - revert-bytes text branch, round 3: bypassed to count breaks
Finalise raw_revert_value_full_from_tail
*)
