Theory linkedTypedBodySupport
Ancestors
  whitelistLinkedBodyStmts whitelistLinkedBodyExprs
  whitelistLinkedBodyStmtForms whitelistLinkedBodyRange whitelistLinkedBodyEnv
  constSubstMods vyperTypeContract vyperImportRefs supportedProgram
  supportedStmtTraverse vyperTypeSystem vyperAST finite_map list pair

Triviality linked_typed_leaf_supported:
  ((src:num option) = NONE ==> ALOOKUP mods NONE = SOME tops) /\
  (src = NONE ==> !name. ~MEM (StructDecl name []) tops) /\
  linked_body_env tops src tenv env /\
  (src = NONE \/ imported_stmt_refs_ok s) /\
  FDOM env.var_types SUBSET set (MAP FST bindings) /\
  custom_errors_stmt_ok mods s /\ type_stmt env ret s = SOME out /\
  (!c yes no. s <> If c yes no) /\ (!x ty it n b. s <> For x ty it n b) ==>
  supported_stmt tops bindings s
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule linked_well_typed_expr_supported >>
  disch_then (qspec_then `tenv` (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  irule linked_stmt_leaf_supported_on_main >> simp[] >>
  qexistsl_tac [`env`, `out`, `mods`, `ret`, `src`, `tenv`] >>
  simp[] >> rpt conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!env tgt. IS_SOME (type_place_target env tgt) ==> _`
        (qspecl_then [`env`, `bt`] mp_tac) >> simp[])
  >- (rpt strip_tac >>
      qpat_assum `!env e. well_typed_expr env e ==> _`
        (qspecl_then [`env`, `e`] mp_tac) >> simp[])
  >- (rpt strip_tac >>
      qpat_assum `!env es. well_typed_exprs env es ==> _`
        (qspecl_then [`env`, `es`] mp_tac) >> simp[]) >>
  fs[linked_body_env_def]
QED

Theorem checked_linked_typed_body_supported_on_main:
  check_contract mode layouts addr mods = SOME art /\
  ((src:num option) = NONE ==> ALOOKUP mods NONE = SOME tops) /\
  (src = NONE ==> !name. ~MEM (StructDecl name []) tops) /\
  linked_body_env tops src (type_env_all_modules mods) env /\
  (src = NONE \/ imported_stmts_refs_ok ss) /\
  FDOM env.var_types = set (MAP FST args) /\ ALL_DISTINCT (MAP FST args) /\
  type_stmts env ret ss = SOME out /\
  IS_SOME (type_stmts env ret (subst_consts_stmts_mods (consts_env_mods mods) ss)) /\
  custom_errors_stmts_ok mods ss ==>
  supported_function_body tops vis args ss
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  irule (INST_TYPE [alpha |-> numSyntax.num] linked_typed_body_supported) >>
  simp[] >>
  qexistsl_tac [`env`, `mods`, `out`, `ret`, `src`, `type_env_all_modules mods`] >>
  simp[] >> rpt conj_tac
  >- (rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      drule linked_well_typed_expr_supported >>
      disch_then (qspec_then `type_env_all_modules mods`
        (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
      qpat_assum `!env e. well_typed_expr env e ==> _`
        (qspecl_then [`env'`,`e`] mp_tac) >> simp[])
  >- (rpt gen_tac >>
      rewrite_tac[subst_consts_stmt_mods_def, subst_consts_iter_mods_def] >>
      disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
      drule_all linked_checked_range_literals_on_main >> simp[]) >>
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  irule linked_typed_leaf_supported >> simp[] >>
  qexistsl_tac [`env'`, `mods`, `out'`, `ret'`, `src`, `type_env_all_modules mods`] >>
  pure_asm_rewrite_tac[] >> simp[]
QED

Theorem checked_linked_typed_body_supported:
  check_contract mode layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  (src = NONE ==> !name. ~MEM (StructDecl name []) tops) /\
  linked_body_env tops src (type_env_all_modules mods) env /\
  (src = NONE \/ imported_stmts_refs_ok ss) /\
  FDOM env.var_types = set (MAP FST args) /\ ALL_DISTINCT (MAP FST args) /\
  type_stmts env ret ss = SOME out /\
  IS_SOME (type_stmts env ret (subst_consts_stmts_mods (consts_env_mods mods) ss)) /\
  custom_errors_stmts_ok mods ss ==>
  supported_function_body tops vis args ss
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `src = NONE ==> ALOOKUP mods NONE = SOME tops` by (strip_tac >> gvs[]) >>
  drule_at (Pat `type_stmts _ _ _ = SOME _`) checked_linked_typed_body_supported_on_main >>
  disch_then drule_all >> simp[]
QED
