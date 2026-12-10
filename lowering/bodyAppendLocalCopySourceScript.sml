(* Linked source inputs for the local aggregate append cut. *)
Theory bodyAppendLocalCopySource
Ancestors
  bodyAppendMainSource bodyAppendStorageFacts bodySim supportedStmtTraverse
  supportedStmts vyperTypeCallStackSoundness vyperTypeSystem exprSimHypsDefs

Theorem append_local_copy_pre_mods:
  contract_inv mods exps ctx cenv cx /\
  supported_stmt (main_module mods) bindings (Append (NameTarget id) e) /\
  expr_sim_inv_mods mods cenv cx env es /\
  type_stmt env ret_ty (Append (NameTarget id) e) = SOME env' /\
  type_place_target env (NameTarget id) = SOME (Type (ArrayT elem (Dynamic cap))) /\
  stmt_exprs_ok cenv (Append (NameTarget id) e) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root cenv env)
    (Append (NameTarget id) e) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
    (Append (NameTarget id) e) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (Append (NameTarget id) e)) ==>
  expr_body_pre_mods mods cenv cx env e es /\
  FLOOKUP env.var_types id = SOME (ArrayT elem (Dynamic cap)) /\
  type_widens_to env.type_defs (expr_type e) elem
Proof
  strip_tac >>
  conj_tac
  >- (irule append_main_rhs_pre >>
      qpat_assum `contract_inv _ _ _ _ _` (irule_at Any) >>
      qpat_assum `type_stmt _ _ _ = SOME _` (irule_at Any) >>
      qpat_assum `supported_stmt _ _ _` (irule_at Any) >> simp[]) >>
  drule_then strip_assume_tac append_typing_target >>
  gvs[Once well_typed_expr_def, AllCaseEqs()]
QED

Theorem append_local_copy_element_bound:
  expr_sim_inv_mods mods cenv cx env es /\
  FLOOKUP env.var_types id = SOME (ArrayT elem (Dynamic cap)) /\
  evaluate_type (get_tenv cx) elem = SOME tv /\
  stmt_exprs_ok cenv (Append (NameTarget id) e) ==>
  type_memory_bytes cenv elem = type_memory_size tv /\
  type_memory_bytes cenv elem < 2 ** 64
Proof
  strip_tac >> conj_tac
  >- (irule typedMemoryCopyTheory.typed_copy_memory_size >>
      qexists_tac `get_tenv cx` >> fs[expr_sim_inv_mods_def] >>
      rpt strip_tac >> first_x_assum drule >> simp[]) >>
  Cases_on `is_word_type elem`
  >- (drule_all stmtSimReturnTheory.word_type_sizes >> simp[]) >>
  `cenv.ce_var_type id = SOME (ArrayT elem (Dynamic cap))` by
    fs[expr_sim_inv_mods_def] >>
  fs[stmt_exprs_ok_def, allocLimitsTheory.alloc_limits_stmt_def,
     allocLimitsTheory.target_place_type_def]
QED
