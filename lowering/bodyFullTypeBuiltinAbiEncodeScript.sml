Theory bodyFullTypeBuiltinAbiEncode
Ancestors
  bodyFullPreds bodyFullOfVV bodyFullExprGeneric
  bodyFullAbiEncodeWordFull bodyFullAbiEncodeNonwordFull bodyFullAbiEncodeTupleFull
  exprSimAbiEncodeRuntimeInputs exprSimHyps exprSimSource bodySimFull
  vyperContext vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  bodySimFullMainWidenedScratch[qualified] bodyInvSplit[qualified]
  bodyFullExprModsProjection[qualified] bodyTypeBuiltinAbiMods[qualified]
  exprBodyPreProps[qualified] bodyFullBopRestWordSource[qualified]
  bodyFullConvertDynamicSource[qualified]

Theorem abi_encode_expr_full_ok:
  !cx v11 b m typ es.
    (!s'' x t.
       type_check (type_builtin_args_length_ok (AbiEncode b m) (LENGTH es))
         "TypeBuiltin args" s'' = (INL x,t) ==>
       body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (TypeBuiltin v11 (AbiEncode b m) typ es)
Proof
  rpt gen_tac >> strip_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
       bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  rpt gen_tac >> strip_tac >>
  `src = cenv.ce_module` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  qpat_x_assum `src = _` SUBST_ALL_TAC >>
  rename1 `expr_body_pre_mods mods cenv cx env _ st` >>
  `expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx ty (TypeBuiltin v11 (AbiEncode b m) typ es) st` by suspend "packaging" >>
  reverse conj_tac >- (
    `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
    drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >> simp[]) >>
  irule expr_sim_full_of_vv >> simp[loweringPostsTheory.post_value_type_def] >>
  conj_tac
  >- (rpt strip_tac >>
      drule_all bodyFullConvertDynamicSourceTheory.convert_operand_mods_copy_ok >> simp[]) >>
  drule bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >>
  qexists_tac `x` >> simp[] >> rpt gen_tac >> strip_tac >>
  irule bodyFullConvertDynamicSourceTheory.convert_operand_mods_read_typed >>
  goal_assum (drule_at Any) >>
  qexistsl_tac [`cenv`, `ee`, `env`, `st`, `gs`, `mods`] >>
  simp[bind_def]
QED

Resume abi_encode_expr_full_ok[packaging]:
  Cases_on `LENGTH es = 1 /\ ~b`
  >- suspend "singleton" >>
  irule abi_encode_tuple_vv_full_from_packaging >> metis_tac[]
QED

Resume abi_encode_expr_full_ok[singleton]:
  gvs[] >> Cases_on `es` >> gvs[] >>
  rename1 `TypeBuiltin _ (AbiEncode F _) _ [e]` >>
  `body_exprs_full_ok_mods mods exps cx [e]` by
    (first_x_assum irule >> simp[type_check_def,
      type_builtin_args_length_ok_def, assert_def, return_def]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  Cases_on `is_word_type (expr_type e)`
  >- suspend "word" >>
  irule abi_encode_nonword_vv_full_from_packaging >> metis_tac[]
QED

Resume abi_encode_expr_full_ok[word]:
  `expr_body_pre_mods mods cenv cx env e st` by
    (irule bodyTypeBuiltinAbiModsTheory.type_builtin_body_arg_pre_mods >>
     conj_tac >- metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_inv] >>
     qexistsl_tac [`v11`, `[e]`, `st`, `AbiEncode F m`, `typ`] >> simp[]) >>
  `expr_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type e) e st` by
    (rewrite_tac[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 bodyFullExprModsProjectionTheory.body_expr_full_ok_mods_simulations) >>
     metis_tac[]) >>
  irule abi_encode_word_vv_full_from_packaging >> metis_tac[]
QED

Finalise abi_encode_expr_full_ok
