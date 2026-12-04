(* Linked source typing for an append to a local word array. *)
Theory bodyAppendLocalSource
Ancestors
  bodyInvCodeProps bodyExprPreFacts bodyFullPreds bodyAppendStorageFacts
  typedMemoryCopy allocLimitsProps supportedExprs vyperTypeCallGraph
  exprBodyPreProps exprWordOperand supportedExprTraverse
  bodyInvSplit exprSimHypsDefs list supportedStmts
  bodySim supportedStmtTraverse allocLimits bodyInvMetadataProps
  vyperTypeCallStackSoundness vyperTypeSystem exprSimSource[qualified]
  vyperTypeInvariants exprLowering exprLoweringProps supportedTypes
  vyperTyping finite_map bodyAppendMainSource[qualified]

Theorem append_local_word_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Append (NameTarget id) e) /\
  body_const_cells_agree mods cx env es /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Append (NameTarget id) e) = SOME env' /\
  stmt_exprs_ok cenv (Append (NameTarget id) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (NameTarget id) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (Append (NameTarget id) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append (NameTarget id) e)) /\
  is_word_type (expr_type e) ==>
  expr_body_pre_mods mods cenv cx env e es /\
  ?cap. FLOOKUP env.var_types id = SOME (ArrayT (expr_type e) (Dynamic cap))
Proof
  strip_tac >> conj_tac
  >- (irule bodyAppendMainSourceTheory.append_main_rhs_pre >>
      qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
      qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
      qpat_assum `supported_stmt _ _ _` (irule_at Any) >> simp[]) >>
  drule_then strip_assume_tac append_typing_target >>
  `elem = expr_type e` by metis_tac[return_source_word_widens_eq] >>
  gvs[Once well_typed_expr_def, AllCaseEqs()]
QED

Theorem expr_body_pre_mods_lower_value_word_shape:
  lower_value compile_expr cenv ty e sa = (op,sb) /\
  expr_body_pre_mods mods cenv cx env e es /\ is_word_type (expr_type e) ==>
  cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
  sa.cs_next_id <= sb.cs_next_id /\
  (!z. op = Var z ==> not_fresh_at sb z) /\ (!l. op <> Label l)
Proof
  strip_tac >> drule expr_body_pre_mods_well_typed >> strip_tac >>
  `env_consistent env cx es` by metis_tac[expr_body_pre_mods_inv, expr_sim_inv_mods_env] >>
  `env.type_defs = get_tenv cx` by
    fs[env_consistent_def, env_context_consistent_def] >>
  `!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t` by
    (simp[well_formed_type_def] >>
     metis_tac[exprSimSourceTheory.env_consistent_var_type_evaluates]) >>
  metis_tac[lower_value_word_shape]
QED
