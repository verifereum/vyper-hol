(* Constructor argument registration changes only the variables of the env. *)
Theory gasShadowDeployRegisterEnv
Ancestors
  gasShadowCompileBase moduleLowering compileEnv pair

Theorem compile_register_abi_arg_gas_shadow_env:
  compile_register_abi_arg (gas_shadow_env sd ce) name prim dyn info n off opc hi base_adj s =
  (gas_shadow_env sd ## I) (compile_register_abi_arg ce name prim dyn info n off opc hi base_adj s)
Proof
  `!f. (gas_shadow_env sd ce with ce_vars updated_by f) =
       gas_shadow_env sd (ce with ce_vars updated_by f)` by
    rw[gas_shadow_env_def, compile_env_component_equality] >>
  simp[compile_register_abi_arg_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, LET_THM] >>
  Cases_on `prim` >> Cases_on `dyn` >> simp[] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem compile_register_constructor_args_gas_shadow_env:
  !args ce off size s.
    compile_register_constructor_args (gas_shadow_env sd ce) args off size s =
    (gas_shadow_env sd ## I) (compile_register_constructor_args ce args off size s)
Proof
  Induct >> rpt gen_tac
  >- simp[compile_register_constructor_args_def, comp_return_def] >>
  PairCases_on `h` >> simp[compile_register_constructor_args_def] >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  rename1 `SOME loc` >> Cases_on `var_location_memory_size loc` >>
  simp[compile_register_abi_arg_gas_shadow_env, comp_bind_def] >>
  Cases_on `compile_register_abi_arg ce h0 h1 h2 h4 x off DLOAD (Lit (n2w size')) 0 s` >> simp[]
QED
