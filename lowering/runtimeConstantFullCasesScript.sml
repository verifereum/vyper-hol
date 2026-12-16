(* Runtime-constant expressions use only the non-call expression cases. *)
Theory runtimeConstantFullCases
Ancestors
  bodyFullCases bodyFullPredsMods bodyFullPreds whitelistCheckerConsts
  vyperTypeContract exprCallBounds vyperInterpreter vyperState vyperAST vyperContext
  arithmetic list pair
Libs
  pairLib

Theorem every_body_expr_full_ok_mods[local]:
  EVERY (body_expr_full_ok_mods mods exps cx) es ==>
  body_exprs_full_ok_mods mods exps cx es
Proof
  Induct_on `es` >> simp[cj 2 body_expr_full_ok_mods_def, cj 3 body_expr_full_ok_mods_def]
QED

Theorem runtime_constant_expr_body_full_ok_mods:
  runtime_constant_expr source_mods e ==> body_expr_full_ok_mods mods exps cx e
Proof
  completeInduct_on `expr_size e` >> Cases_on `e` >> rpt strip_tac >>
  gvs[PULL_FORALL, runtime_constant_expr_def, EVERY_MEM]
  >~ [`body_expr_full_ok_mods _ _ _ (TopLevelName _ _)`] >-
    (irule body_expr_full_ok_leaf >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (Literal _ _)`] >-
    (irule body_expr_full_ok_leaf >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (FlagMember _ _ _)`] >-
    simp[bodyFullExprCoreTheory.flag_member_expr_full_ok]
  >~ [`body_expr_full_ok_mods _ _ _ (IfExp _ _ _ _)`] >-
    (irule bodyFullIfExpTheory.ifexp_expr_full_ok >> rpt strip_tac >> first_x_assum irule >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (IfExp _ _ _ _)`] >-
    (irule bodyFullIfExpTheory.ifexp_expr_full_ok >> rpt strip_tac >> first_x_assum irule >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (IfExp _ _ _ _)`] >-
    (irule bodyFullIfExpTheory.ifexp_expr_full_ok >> rpt strip_tac >>
     first_x_assum irule >> simp[constant_expr_runtime_constant])
  >~ [`body_expr_full_ok_mods _ _ _ (Subscript _ _ _)`] >-
    (irule body_subscript_case_full >> rpt strip_tac >> first_x_assum irule >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (Attribute _ _ _)`] >-
    (irule bodyFullAttributeTheory.attribute_expr_full_ok >> first_x_assum irule >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (StructLit _ _ _)`] >-
    (rename1 `StructLit ann nsid fs` >> PairCases_on `nsid` >>
     irule bodyFullStructLitTheory.structlit_expr_full_ok >> rpt strip_tac >>
     irule every_body_expr_full_ok_mods >> simp[EVERY_MEM, MEM_MAP, EXISTS_PROD] >>
     rpt strip_tac >> first_x_assum irule >>
     conj_tac
     >- (drule expr_struct_field_bound >> simp[]) >>
     first_x_assum irule >> simp[MEM_MAP, EXISTS_PROD] >>
     qexists `p_1` >> simp[])
  >~ [`body_expr_full_ok_mods _ _ _ (TypeBuiltin _ _ _ _)`] >-
    (irule body_type_builtin_case_full >> rpt strip_tac >>
     irule every_body_expr_full_ok_mods >> simp[EVERY_MEM] >>
     rpt strip_tac >> first_x_assum irule >>
     drule expr_list_member_bound >> simp[expr_size_def]) >>
  rename1 `Builtin ann bt es` >>
  `EVERY (body_expr_full_ok_mods mods exps cx) es` by
    (simp[EVERY_MEM] >> rpt strip_tac >> first_x_assum irule >>
     conj_tac >- (drule expr_list_member_bound >> simp[expr_size_def]) >>
     metis_tac[constant_expr_runtime_constant]) >>
  `!ct addr. code_slice_source bt es <> SOME (ct,addr)` by
    (simp[code_slice_source_SOME] >> rpt strip_tac >>
     gvs[runtime_constant_builtin_def, constant_builtin_def]) >>
  irule body_builtin_case_full >> rpt strip_tac >> gvs[every_body_expr_full_ok_mods] >>
  Cases_on `es` >> fs[builtin_args_length_ok_def, type_check_def, assert_def]
QED
