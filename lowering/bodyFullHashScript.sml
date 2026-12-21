(* Joint hash execution: the argument's value judgment, followed by the
   hash suffix, with one endpoint before all valid storage horizons. *)
Theory bodyFullHash
Ancestors
  bodyFullHashKeccak bodyFullHashSha
  bodyFullOfVV bodyFullPreds bodyFullSimProjection bodySimFull
  exprSimHyps exprSimHypsDefs exprSimSource
  bodyPtrHashBuiltinsCases gasShadowCompile gasShadowState
  loweringPosts exprLowering exprLoweringProps compileEnv valueEncoding
  vyperTyping vyperTypeSystem vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  bodyFullBopOperandEntry[qualified] bodyFullWordNotSource[qualified]
  bodySimFullMainWidenedFacts[qualified] bodyInvSplit[qualified]
  exprBodyPreProps[qualified] exprSimHash[qualified]

val _ = Parse.hide "body";

(* The singleton lowering uses lower_value at expr_type e. The argument
   judgment already includes its memory read. The hash suffix adds zero
   explicit source GAS observations, including SHA256's internal GAS. *)
Theorem hash_vv_sim_full:
  !DF lo d ctx shadow_ctx PG func shadow_func cenv cx env ty ann bt e es.
    (bt = Keccak256 \/ bt = Sha256) /\
    expr_body_pre_mods mods cenv cx env (Builtin ann bt [e]) es /\
    expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx (expr_type e) e es ==>
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin ann bt [e]) es
Proof
  metis_tac[keccak_vv_sim_full, sha_vv_sim_full]
QED

Theorem hash_expr_full_ok:
  !cx ty bt es.
    (bt = Keccak256 \/ bt = Sha256) /\
    (builtin_args_length_ok bt (LENGTH es) ==> body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (Builtin ty bt es)
Proof
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  ONCE_REWRITE_TAC[bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  reverse conj_tac
  >- (qpat_assum `bt = Keccak256 \/ bt = Sha256` strip_assume_tac >> simp[]) >>
  qx_genl_tac [`DF`,`lo`,`d`,`PG`,`src`,`tops`,`ctx`,`shadow_ctx`,
               `func`,`shadow_func`,`cenv`,`env`,`result_ty`,`st`] >>
  strip_tac >>
  `well_typed_builtin_app ty bt (MAP expr_type es)` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[well_typed_expr_def]) >>
  `?e. es = [e] /\ ty = BaseT (BytesT (Fixed 32))` by
    (drule_at Any exprSimHashTheory.hash_builtin_types >>
     (impl_tac >- metis_tac[]) >>
     `bt <> MethodId` by
       (qpat_assum `bt = Keccak256 \/ bt = Sha256` strip_assume_tac >> simp[]) >>
     Cases_on `es` >> simp[] >> Cases_on `t` >> simp[]) >>
  qpat_x_assum `es = [e]` SUBST_ALL_TAC >>
  qpat_x_assum `ty = BaseT (BytesT (Fixed 32))` SUBST_ALL_TAC >>
  `builtin_args_length_ok bt 1` by
    (qpat_assum `bt = Keccak256 \/ bt = Sha256` strip_assume_tac >>
     simp[vyperContextTheory.builtin_args_length_ok_def]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    (qpat_x_assum `builtin_args_length_ok _ _ ==> _` mp_tac >>
     simp[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  `expr_body_pre_mods mods cenv cx env e st` by
    (`expr_sim_inv_mods mods cenv cx env st` by
       (drule_then ACCEPT_TAC exprBodyPrePropsTheory.expr_body_pre_mods_inv) >>
     irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ bt _) _` (irule_at Any) >>
     qpat_assum `bt = Keccak256 \/ bt = Sha256` strip_assume_tac >> gvs[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type e) e st` by
    (irule bodyFullBopOperandEntryTheory.bop_operand_sim_full_mods >> metis_tac[]) >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx result_ty (Builtin (BaseT (BytesT (Fixed 32))) bt [e]) st` by
    (irule hash_vv_sim_full >> metis_tac[]) >>
  reverse conj_tac
  >- (`cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
      drule_all bodySimFullMainWidenedFactsTheory.expr_vv_sim_full_mods_wide >>
      disch_then (fn th => simp[th])) >>
  rewrite_tac[bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  irule expr_sim_full_of_vv >>
  simp[post_value_type_def, expr_type_def, is_word_type_def] >>
  qexists_tac `BaseTV (BytesT (Fixed 32))` >>
  simp[vyperValueTheory.evaluate_type_def] >>
  rpt gen_tac >> strip_tac >>
  `bind (eval_expr cx (Builtin (BaseT (BytesT (Fixed 32))) bt [e]))
     (read_result cx) (st with gas_obs := gs) = (INL v,ee)` by simp[bind_def] >>
  `is_word_type (expr_type (Builtin (BaseT (BytesT (Fixed 32))) bt [e]))` by
    simp[expr_type_def, is_word_type_def] >>
  drule_all bodyFullWordNotSourceTheory.expr_body_pre_mods_word_value >>
  simp[expr_type_def, vyperValueTheory.evaluate_type_def]
QED
