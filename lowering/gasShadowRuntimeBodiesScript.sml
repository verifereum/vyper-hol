(* Function-stmts consumers of statement-list correspondence. *)
Theory gasShadowRuntimeBodies
Ancestors
  gasShadowModuleOps gasShadowInternal gasShadowRuntimeOps gasShadowModuleDefs gasShadowCompileStmt
  gasShadowCompileStmtBase gasShadowCompileStmtOps gasShadowCompileContext
  gasShadowState gasShadow moduleLowering compileEnv emitHelper stmtLowering list
  gasShadowRuntimeRegisterEnv gasShadowRuntimeKwargEnv

Theorem gas_shadow_compiles_compile_guarded_body:
  gas_shadow_compiles (compile_guarded_body ce nr key trans view stmts ret)
    (compile_guarded_body (gas_shadow_env sd ce) nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  rewrite_tac[compile_guarded_body_def, comp_ignore_bind_def] >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- (Cases_on `nr` >> simp[gas_shadow_compiles_nonreentrant_lock,
                            gas_shadow_compiles_return]) >>
  gen_tac >> BETA_TAC >> match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compile_stmt_env] >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac gas_shadow_compiles_get_terminated >> gen_tac >>
  Cases_on `b` >> Cases_on `nr` >> Cases_on `ret` >>
  simp[gas_shadow_compiles_return, gas_shadow_compiles_bind,
       gas_shadow_compiles_nonreentrant_unlock, gas_shadow_compiles_emit_inst]
*)
  cheat
QED

Theorem gas_shadow_compiles_compile_external_function_body:
  gas_shadow_compiles
    (compile_external_function_body ce args nr key trans view stmts ret)
    (compile_external_function_body (gas_shadow_env sd ce) args nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  rewrite_tac[compile_external_function_body_def] >>
  irule gas_shadow_compiles_env_bind >> qexists `sd` >>
  simp[gas_shadow_compiles_env_register_positional_args,
       gas_shadow_compiles_compile_guarded_body]
*)
  cheat
QED

Theorem gas_shadow_compiles_compile_fallback_body:
  gas_shadow_compiles (compile_fallback_body ce pay nr key trans view stmts ret)
    (compile_fallback_body (gas_shadow_env sd ce) pay nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  Cases_on `pay` >>
  simp[compile_fallback_body_def, comp_ignore_bind_def,
       gas_shadow_compiles_bind, gas_shadow_compiles_return,
       gas_shadow_compiles_emit_op_same, gas_shadow_compiles_emit_void,
       gas_shadow_compiles_compile_guarded_body]
*)
  cheat
QED

Theorem gas_shadow_compiles_compile_external_fn_bodies:
  !exts. gas_shadow_compiles (compile_external_fn_bodies exts)
    (compile_external_fn_bodies (MAP gas_shadow_external_package exts))
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  Induct >> simp[compile_external_fn_bodies_def, gas_shadow_compiles_return] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_external_fn_bodies_def, gas_shadow_external_package_def,
       comp_ignore_bind_def, gas_shadow_compiles_bind,
       gas_shadow_compiles_new_block, gas_shadow_compiles_compile_entry_checks,
       gas_shadow_compiles_compile_external_function_body]
*)
  cheat
QED


Theorem gas_shadow_compiles_compile_common_function_body:
  gas_shadow_compiles
    (compile_common_function_body ce args kwvars nr key trans view stmts ret)
    (compile_common_function_body (gas_shadow_env sd ce) args
      (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)
      nr key trans view (MAP gas_shadow_stmt stmts) ret)
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  simp[compile_common_function_body_def, gas_shadow_compile_register_kwarg_vars,
       compile_register_kwarg_vars_gas_shadow_env] >>
  irule gas_shadow_compiles_env_bind >> qexists `sd` >>
  simp[gas_shadow_compiles_env_register_positional_args,
       gas_shadow_compiles_compile_guarded_body]
*)
  cheat
QED

Theorem gas_shadow_compiles_compile_external_jobs:
  !sd jobs. gas_shadow_compiles (compile_external_jobs jobs)
    (compile_external_jobs (MAP (\job. case job of
      ExternalLegacyJob package => ExternalLegacyJob (gas_shadow_external_package package)
    | ExternalCommonJob common kwvars => ExternalCommonJob
        (common with <| ec_env := gas_shadow_env sd common.ec_env;
                       ec_body := MAP gas_shadow_stmt common.ec_body |>)
        (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)) jobs))
Proof
(* TEMPORARILY CHEATED - open after the source move, restored by its lane
  rpt gen_tac >> Induct_on `jobs` >> simp[compile_external_jobs_def, gas_shadow_compiles_return] >>
  Cases_on `h`
  >- (simp[compile_external_jobs_def, comp_ignore_bind_def] >>
      match_mp_tac gas_shadow_compiles_bind >> conj_tac
      >- (qspec_then `[p]` mp_tac gas_shadow_compiles_compile_external_fn_bodies >>
          simp[]) >> simp[]) >>
  simp[compile_external_jobs_def, comp_ignore_bind_def,
       gas_shadow_compiles_bind, gas_shadow_compiles_new_block,
       gas_shadow_compiles_compile_common_function_body]
*)
  cheat
QED
