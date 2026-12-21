Theory bodyFullAbiEncodeNonwordFull
Ancestors
  bodyFullAbiEncodeArgs bodyFullPreds bodySimFull
  exprSimHyps exprSimHypsDefs exprSimAbiEncodeRuntimeInputs aggregateEvaluatedLayout
  vyperState vyperAST list
  bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified]
  bodyTypeBuiltinAbiMods[qualified] bodyCopyReadPhysicalTypeMods[qualified]
  exprBodyPreProps[qualified]
Theorem abi_encode_nonword_vv_full_from_packaging:
  (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  body_const_cells_agree mods cx env es /\
  expr_body_pre_mods mods ce cx env (TypeBuiltin ann (AbiEncode F mid) ty [e]) es /\
  body_expr_full_ok_mods mods exps cx e /\ ~is_word_type (expr_type e)
  ==> expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        ce cx cty (TypeBuiltin ann (AbiEncode F mid) ty [e]) es
Proof
  strip_tac >>
  `expr_body_pre_mods mods ce cx env e es` by
    (irule bodyTypeBuiltinAbiModsTheory.type_builtin_body_arg_pre_mods >>
     conj_tac >- metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_inv] >>
     qexistsl_tac [`ann`, `[e]`, `es`, `AbiEncode F mid`, `ty`] >> simp[]) >>
  `arg_type_fits (lowered_value_type ce e) (expr_type e)` by
    metis_tac[bodyCopyReadPhysicalTypeModsTheory.copy_lowered_fits_mods,
              exprBodyPrePropsTheory.expr_body_pre_mods_inv,
              exprBodyPrePropsTheory.expr_body_pre_mods_well_typed] >>
  `~is_word_type (lowered_value_type ce e)` by
    metis_tac[arg_type_fits_word_type] >>
  `body_exprs_full_ok_mods mods exps cx [e]` by
    simp[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
  irule abi_encode_vv_full_from_packaging >> simp[] >>
  qexistsl_tac [`env`, `exps`, `mods`, `tops`] >> asm_rewrite_tac[]
QED
