Theory bodyFullTypeBuiltinConvert
Ancestors
  bodyFullPreds bodyFullOfVV bodyFullExprGeneric bodyFullAllocGeneric
  bodyFullConvertScalarJoint bodyFullConvertDynamicJoint bodyFullConvertBytesJoint
  bodyFullConvertValueBridge
  gasOutcomeFullCompose exprSimHyps exprSimSource exprSimConvert
  vyperContext vyperInterpreter vyperState vyperAST
  bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  bodySimFullMainWidenedScratch[qualified,ignore_grammar]
  exprBodyPreProps[qualified] vyperTypeSystem[qualified] bodyInvSplit[qualified]

Theorem convert_expr_full_ok:
  !cx v11 typ es.
    (!s'' x t.
       type_check (type_builtin_args_length_ok Convert (LENGTH es))
         "TypeBuiltin args" s'' = (INL x,t) ==>
       body_exprs_full_ok_mods mods exps cx es) ==>
    body_expr_full_ok_mods mods exps cx (TypeBuiltin v11 Convert typ es)
Proof
  rpt gen_tac >> disch_tac >>
  simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
       bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
  rpt gen_tac >> strip_tac >>
  `?e. es = [e]` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[Once vyperTypeSystemTheory.well_typed_expr_def,
          vyperTypeSystemTheory.well_typed_type_builtin_args_def,
          vyperTypeSystemTheory.type_builtin_result_ok_def,
          listTheory.LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  gvs[] >>
  `body_exprs_full_ok_mods mods exps cx [e]` by
    (first_x_assum irule >>
     simp[type_builtin_args_length_ok_def, type_check_def, check_def,
          assert_def, return_def]) >>
  `body_expr_full_ok_mods mods exps cx e` by
    fs[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def] >>
  `cenv.ce_module = src` by fs[bodyInvSplitTheory.module_body_inv_def] >>
  `module_body_inv mods cenv.ce_module tops cenv cx` by simp[] >>
  `expr_vv_sim_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (TypeBuiltin v11 Convert typ [e]) es'` by
    (Cases_on `is_bytestring_type typ`
     >- (irule convert_bytes_vv_sim_full >> metis_tac[]) >>
     Cases_on `is_bytestring_type (expr_type e)`
     >- (irule convert_dynamic_vv_sim_full >> metis_tac[]) >>
     irule convert_scalar_vv_sim_full >> metis_tac[]) >>
  conj_tac >- (irule convert_sim_full_of_vv >> metis_tac[]) >>
  `cenv_module_pins_mods mods cenv` by fs[bodyInvSplitTheory.contract_inv_def] >>
  drule_all bodySimFullMainWidenedScratchTheory.expr_vv_sim_full_mods_wide >>
  disch_then (fn th => rewrite_tac[th]) >> simp[]
QED
