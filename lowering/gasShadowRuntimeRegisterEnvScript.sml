(* Shadow correspondence for positional registration, which returns an env. *)
Theory gasShadowRuntimeRegisterEnv
Ancestors
  gasShadowModuleArgs gasShadowCompileStmtBase gasShadowCompileContext
  gasShadowCompileBase gasShadowDeployRegisterEnv gasShadowState moduleLowering compileEnv

Theorem compile_decode_args_gas_shadow_env[simp]:
  !args ce off opc hi base.
    compile_decode_args (gas_shadow_env sd ce) args off opc hi base =
    compile_decode_args ce args off opc hi base
Proof
  Induct >> rpt gen_tac
  >- simp[compile_decode_args_def] >>
  PairCases_on `h` >> simp[compile_decode_args_def]
QED

Theorem gas_shadow_compiles_env_register_positional_args:
  !args ce off.
    gas_shadow_compiles_env sd (compile_register_positional_args ce args off)
      (compile_register_positional_args (gas_shadow_env sd ce) args off)
Proof
  Induct >> rpt gen_tac
  >- simp[compile_register_positional_args_def, gas_shadow_compiles_env_return] >>
  PairCases_on `h` >> simp[compile_register_positional_args_def] >>
  Cases_on `FLOOKUP ce.ce_vars h0` >> simp[] >>
  rename1 `SOME loc` >> Cases_on `var_location_memory_size loc` >> simp[] >>
  ho_match_mp_tac gas_shadow_compiles_env_bind_env >> reverse conj_tac
  >- simp[] >>
  simp[gas_shadow_compiles_env_def, compile_register_abi_arg_gas_shadow_env] >>
  mp_tac (Q.INST [`name` |-> `h0`, `prim` |-> `h1`, `dyn` |-> `h2`,
    `info` |-> `h4`, `sz` |-> `x`, `opc` |-> `CALLDATALOAD`,
    `hi` |-> `Lit 0w`, `base_adj` |-> `4`] gas_shadow_compiles_register_abi_arg) >>
  simp[gas_shadow_compiles_def] >> rpt strip_tac >>
  qpat_x_assum `!s t. gas_shadow_state s t ==> _` drule >> simp[]
QED
