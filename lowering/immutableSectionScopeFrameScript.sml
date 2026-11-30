(* Adding a local scope does not change the linked immutable section. *)
Theory immutableSectionScopeFrame
Ancestors immSectionDead loweringPosts compileEnv

Theorem imm_section_dead_mods_top_ext:
  cenv_top_ext c bc scopes ==>
  (imm_section_dead_mods bc sec i <=> imm_section_dead_mods c sec i)
Proof
  rewrite_tac[loweringPostsTheory.cenv_top_ext_def] >> strip_tac >>
  `bc.ce_modules = c.ce_modules /\ bc.ce_module_vars = c.ce_module_vars` by
    (qpat_assum `(bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|>) = c`
       mp_tac >>
     simp[NoAsms,compile_env_component_equality]) >>
  simp[imm_section_dead_mods_def]
QED
