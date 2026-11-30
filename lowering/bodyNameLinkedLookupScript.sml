(* Source and compiler lookups for locals in a linked expression precondition. *)
Theory bodyNameLinkedLookup
Ancestors
  exprBodyPreTypingProps exprBodyPreProps vyperTypeEnv vyperTypeExprSoundness
  vyperTyping vyperTypeSystem vyperTypeInvariants compileEnv finite_map
  exprSimHypsDefs

Theorem linked_name_lookup:
  expr_body_pre_mods mods cenv cx env (Name ann id) es ==>
  (?entry. lookup_scopes id es.scopes = SOME entry /\
           evaluate_type (get_tenv cx) ann = SOME entry.type /\
           value_has_type entry.type entry.value) /\
  (?p sz. FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var p) sz)) /\
  cenv.ce_var_type id = SOME ann
Proof
  strip_tac >>
  drule expr_body_pre_mods_runtime_typing >> simp[runtime_consistent_def] >>
  strip_tac >> conj_tac
  >- (drule_all well_typed_Name_lookup >>
      fs[env_consistent_def, env_context_consistent_def] >> metis_tac[]) >>
  drule expr_body_pre_mods_inv >> simp[expr_sim_inv_mods_def] >>
  fs[well_typed_expr_def] >> metis_tac[]
QED
