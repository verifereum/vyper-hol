Theory bodyIntCallDefaultMachineMods
Ancestors
  bodyIntCallDefaultCompilePinMods bodyIntCallDefaultErasureMods
  runtimeDefaultCompile gasShadowShape gasShadowCompileBase
  exprLoweringProps loweringStateRelDefs sourceLogFrames
  vyperTypeEvalProofs vyperTypeInvariants alist list
  gasShadow vyperContext compileEnv

(* Repinning changes which of the linked immutable clauses is active.
   The stack push leaves the physical state and the immutable clauses intact. *)
Theorem intcall_default_machine_repin:
  IS_SOME (ALOOKUP ce.ce_modules src) /\
  stmt_state_rel H ctx func ce cx es s ==>
  stmt_state_rel H ctx func (ce with ce_module := src)
    (cx with stk updated_by f) es s
Proof
  Cases_on `ALOOKUP ce.ce_modules src` >> simp[] >>
  simp[stmt_state_rel_def, state_rel_def, accounts_rel_def,
       storage_vars_rel_def, transient_vars_rel_def, immutable_alloca_sep_def,
       immutable_decl_sep_alt, local_region_def, local_ptrs_rel_def,
       immutable_base_zero_def, immutables_rel_def, logs_rel_eq,
       get_module_code_stk_irrelevant, get_tenv_stk_irrelevant,
       lookup_var_slot_from_layout_context] >>
  strip_tac >>
  qpat_assum `!owner tops. ALOOKUP ce.ce_modules owner = SOME tops ==>
      !name tv v off. _` (drule_then assume_tac) >>
  qpat_assum `!owner tops. ALOOKUP ce.ce_modules owner = SOME tops ==>
      (_ ==> !name ty tv off. _) /\ _` (drule_then strip_assume_tac) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem intcall_default_compile_repin:
  EVERY (runtime_constant_expr mods) ds /\
  ~supported_exprs_exists (\e. case e of
      Builtin _ bt args => ~builtin_args_length_ok bt (LENGTH args)
    | TypeBuiltin _ bt _ args => ~type_builtin_args_length_ok bt (LENGTH args)
    | _ => F) ds ==>
  (compile_stage_intcall_args compile_expr (ce with ce_module := src) ds flags tys si =
   compile_stage_intcall_args compile_expr (cenv_without_defaults ce tag) ds flags tys si) /\
  (compile_stage_intcall_args compile_expr (gas_shadow_env T (ce with ce_module := src))
      (MAP gas_shadow_expr ds) flags tys shi =
   compile_stage_intcall_args compile_expr (gas_shadow_env T (cenv_without_defaults ce tag))
      (MAP gas_shadow_expr ds) flags tys shi)
Proof
  strip_tac >> conj_tac
  >- (`compile_stage_intcall_args compile_expr (ce with ce_module := src) ds flags tys si =
       compile_stage_intcall_args compile_expr ce ds flags tys si` by
        (irule compile_stage_intcall_args_module_pin >> simp[] >> qexists_tac `mods` >> simp[]) >>
      simp[] >> sym_tac >> irule compile_stage_default_erasure_mods >> simp[] >>
      qexists_tac `mods` >> simp[]) >>
  qpat_assum `~supported_exprs_exists _ ds` (fn th =>
    qmatch_asmsub_abbrev_tac `supported_exprs_exists bad ds`) >>
  `~supported_exprs_exists bad (MAP gas_shadow_expr ds)` by
    (`supported_exprs_exists bad (MAP gas_shadow_expr ds) = supported_exprs_exists bad ds` by
       (irule (cj 3 gas_shadow_expr_exists_invariant) >> simp[Abbr `bad`] >>
        Cases >> simp[gas_shadow_expr_def] >>
        rw[gas_shadow_builtin_def] >> simp[builtin_args_length_ok_def]) >> simp[]) >>
  `gas_shadow_env T (ce with ce_module := src) = (gas_shadow_env T ce) with ce_module := src` by
    simp[gas_shadow_env_def, compile_env_component_equality] >>
  `compile_stage_intcall_args compile_expr ((gas_shadow_env T ce) with ce_module := src)
      (MAP gas_shadow_expr ds) flags tys shi =
   compile_stage_intcall_args compile_expr (gas_shadow_env T ce)
      (MAP gas_shadow_expr ds) flags tys shi` by
    (irule compile_stage_intcall_args_module_pin >> gvs[Abbr `bad`] >>
     qexists_tac `mods` >> fs[EVERY_MAP, EVERY_MEM, runtime_constant_expr_gas_shadow]) >>
  simp[] >> sym_tac >> irule compile_stage_default_erasure_shadow_mods >>
  gvs[Abbr `bad`] >> qexists_tac `mods` >> simp[]
QED
