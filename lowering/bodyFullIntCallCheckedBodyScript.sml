Theory bodyFullIntCallCheckedBody
Ancestors constSubstMods
  bodyFullPreds bodySim exprSimHypsDefs
  constSubstStmtsPreserve constSubstStmts constSubst
  compileEnv supportedStmts alist
  bodyLinkedSubstConstRootsMods bodyIntCallDefaultSliceConstRootsMods
  constSubstModsCorrect

Theorem intcall_checked_body_const_name_free:
  contract_inv mods exps ctx ce cx /\
  body_const_cells_agree mods cx env st ==>
  ~supported_stmts_expr_exists (const_name_root_mods mods)
    (subst_consts_stmts_mods (consts_env_mods mods) ss)
Proof
  strip_tac >>
  qpat_x_assum `contract_inv _ _ _ _ _` kall_tac >>
  qpat_x_assum `body_const_cells_agree _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [body_const_cells_agree_def]) >>
  `!key. cx_const_name_mods mods key ==>
     IS_SOME (ALOOKUP (consts_env_mods mods) key)` by simp[checked_const_key] >>
  `!key rhs. ALOOKUP (consts_env_mods mods) key = SOME rhs ==>
     ~supported_expr_exists (const_name_root_mods mods) rhs` by
    (rpt gen_tac >> disch_tac >> irule (cj 1 fixed_const_root_free) >>
     drule_then drule checked_consts_env_mods_closed >> simp[]) >>
  drule_all_then strip_assume_tac subst_const_roots_eliminated >>
  irule linked_subst_stmts_no_const_roots_mods >> simp[]
QED
