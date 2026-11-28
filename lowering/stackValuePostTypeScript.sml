(* A stack result excludes the produced layouts of concat and ABI encoding. *)
Theory stackValuePostType
Ancestors
  exprLowering exprSimHypsDefs loweringPosts compileEnv vyperAST

Theorem stack_value_post_type_lowered:
  !cenv e ty sa t op sb.
    ~is_bytestring_type (post_value_type cenv e) ==>
    ~is_word_type (post_value_type cenv e) ==>
    compile_expr cenv ty e sa = (StackValue t op,sb) ==>
    post_value_type cenv e = lowered_value_type cenv e
Proof
  ho_match_mp_tac lowered_value_type_ind >>
  rw[post_value_type_def, lowered_value_type_def, expr_type_def,
     is_bytestring_type_def]
  >~ [`compile_expr _ _ (Builtin _ (Concat _) _) _ = _`]
  >- (qpat_x_assum `compile_expr _ _ (Builtin _ (Concat _) _) _ = _` mp_tac >>
      rpt (pop_assum kall_tac) >>
      `!n args. ~names_builtin (Concat n) args` by
        (`!bt args. names_builtin bt args ==> !n. bt <> Concat n`
           suffices_by metis_tac[] >>
         ho_match_mp_tac names_builtin_ind >> simp[names_builtin_def]) >>
      simp[compile_expr_builtin_dispatch] >>
      ONCE_REWRITE_TAC [compile_builtin_dispatch_component_eq] >>
      simp[] >> strip_tac >> rpt (pairarg_tac >> gvs[])) >>
  qpat_x_assum `compile_expr _ _ (TypeBuiltin _ (AbiEncode _ _) _ _) _ = _`
    mp_tac >> rpt (pop_assum kall_tac) >>
  ONCE_REWRITE_TAC [compile_expr_component_eq] >>
  simp[expr_type_def, expr_size_def] >>
  ONCE_REWRITE_TAC [compile_type_builtin_dispatch_component_eq] >>
  simp[AllCaseEqs(), as_ptr_val_def] >> rpt strip_tac >>
  rpt (pairarg_tac >> gvs[as_ptr_val_def]) >>
  qmatch_asmsub_abbrev_tac `as_ptr_val _ _ encoded` >>
  Cases_on `encoded` >> gvs[as_ptr_val_def]
QED
