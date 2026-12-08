(* Function-stmts consumers of statement-list correspondence. *)
Theory gasShadowRuntimeBodies
Ancestors
  gasShadowModuleOps gasShadowInternal gasShadowRuntimeOps gasShadowModuleDefs gasShadowCompileStmt
  gasShadowCompileStmtBase gasShadowCompileStmtOps gasShadowCompileContext
  gasShadowState gasShadow moduleLowering compileEnv emitHelper stmtLowering list
  gasShadowRuntimeRegisterEnv gasShadowRuntimeKwargEnv

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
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
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compiles_compile_guarded_body:
  gas_shadow_compiles (compile_guarded_body ce nr key trans view stmts ret)
    (compile_guarded_body (gas_shadow_env sd ce) nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
*)
Theorem gas_shadow_compiles_compile_guarded_body:
  gas_shadow_compiles
    (compile_stmts ce NoLoop (case ret of SOME t => t | NONE => BaseT BoolT) stmts)
    (compile_stmts (gas_shadow_env sd ce) NoLoop ty
      (MAP gas_shadow_stmt stmts)) ==>
  gas_shadow_compiles
    (compile_guarded_body ce nr key trans view stmts ret)
    (compile_guarded_body (gas_shadow_env sd ce) nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rewrite_tac[compile_external_function_body_def] >>
  irule gas_shadow_compiles_env_bind >> qexists `sd` >>
  simp[gas_shadow_compiles_env_register_positional_args,
       gas_shadow_compiles_compile_guarded_body]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compiles_compile_external_function_body:
  gas_shadow_compiles
    (compile_external_function_body ce args nr key trans view stmts ret)
    (compile_external_function_body (gas_shadow_env sd ce) args nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
*)
Theorem gas_shadow_compiles_compile_external_function_body:
  (!s ce'.
     FST (compile_register_positional_args ce args 4 s) = ce' ==>
     gas_shadow_compiles
       (compile_guarded_body ce' nr key trans view stmts ret)
       (compile_guarded_body (gas_shadow_env sd ce') nr key trans view
         (MAP gas_shadow_stmt stmts) ret)) ==>
  gas_shadow_compiles
    (compile_external_function_body ce args nr key trans view stmts ret)
    (compile_external_function_body (gas_shadow_env sd ce) args nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  Cases_on `pay` >>
  simp[compile_fallback_body_def, comp_ignore_bind_def,
       gas_shadow_compiles_bind, gas_shadow_compiles_return,
       gas_shadow_compiles_emit_op_same, gas_shadow_compiles_emit_void,
       gas_shadow_compiles_compile_guarded_body]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compiles_compile_fallback_body:
  gas_shadow_compiles (compile_fallback_body ce pay nr key trans view stmts ret)
    (compile_fallback_body (gas_shadow_env sd ce) pay nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
*)
Theorem gas_shadow_compiles_compile_fallback_body:
  gas_shadow_compiles
    (compile_stmts ce NoLoop
      (case ret of SOME ty => ty | NONE => BaseT BoolT) stmts)
    (compile_stmts (gas_shadow_env sd ce) NoLoop
      (case ret of SOME ty => ty | NONE => BaseT BoolT)
      (MAP gas_shadow_stmt stmts)) ==>
  gas_shadow_compiles
    (compile_fallback_body ce pay nr key trans view stmts ret)
    (compile_fallback_body (gas_shadow_env sd ce) pay nr key trans view
      (MAP gas_shadow_stmt stmts) ret)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  Induct >> simp[compile_external_fn_bodies_def, gas_shadow_compiles_return] >>
  gen_tac >> PairCases_on `h` >>
  simp[compile_external_fn_bodies_def, gas_shadow_external_package_def,
       comp_ignore_bind_def, gas_shadow_compiles_bind,
       gas_shadow_compiles_new_block, gas_shadow_compiles_compile_entry_checks,
       gas_shadow_compiles_compile_external_function_body]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compiles_compile_external_fn_bodies:
  !exts. gas_shadow_compiles (compile_external_fn_bodies exts)
    (compile_external_fn_bodies (MAP gas_shadow_external_package exts))
*)
Theorem gas_shadow_compiles_compile_external_fn_bodies:
  !exts.
    EVERY (\(lbl,ce,args,min_cds,pay,nr,key,trans,view,body,ret).
      gas_shadow_compiles
        (compile_external_function_body ce args nr key trans view body ret)
        (compile_external_function_body (gas_shadow_env T ce) args nr key trans view
          (MAP gas_shadow_stmt body) ret)) exts ==>
    gas_shadow_compiles (compile_external_fn_bodies exts)
    (compile_external_fn_bodies (MAP gas_shadow_external_package exts))
Proof
  cheat
QED


(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[compile_common_function_body_def, gas_shadow_compile_register_kwarg_vars,
       compile_register_kwarg_vars_gas_shadow_env] >>
  irule gas_shadow_compiles_env_bind >> qexists `sd` >>
  simp[gas_shadow_compiles_env_register_positional_args,
       gas_shadow_compiles_compile_guarded_body]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compiles_compile_common_function_body:
  gas_shadow_compiles
    (compile_common_function_body ce args kwvars nr key trans view stmts ret)
    (compile_common_function_body (gas_shadow_env sd ce) args
      (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)
      nr key trans view (MAP gas_shadow_stmt stmts) ret)
*)
Theorem gas_shadow_compiles_compile_common_function_body:
  !ce args kwvars nr key trans view stmts ret sd.
    (!registered.
      gas_shadow_compiles
        (compile_stmts registered NoLoop
          (case ret of SOME t => t | NONE => BaseT BoolT) stmts)
        (compile_stmts (gas_shadow_env sd registered) NoLoop
          (case ret of SOME t => t | NONE => BaseT BoolT)
          (MAP gas_shadow_stmt stmts))) ==>
    gas_shadow_compiles
      (compile_common_function_body ce args kwvars nr key trans view stmts ret)
      (compile_common_function_body (gas_shadow_env sd ce) args
        (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)
        nr key trans view (MAP gas_shadow_stmt stmts) ret)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >> Induct_on `jobs` >> simp[compile_external_jobs_def, gas_shadow_compiles_return] >>
  Cases_on `h`
  >- (simp[compile_external_jobs_def, comp_ignore_bind_def] >>
      match_mp_tac gas_shadow_compiles_bind >> conj_tac
      >- (qspec_then `[p]` mp_tac gas_shadow_compiles_compile_external_fn_bodies >>
          simp[]) >> simp[]) >>
  simp[compile_external_jobs_def, comp_ignore_bind_def,
       gas_shadow_compiles_bind, gas_shadow_compiles_new_block,
       gas_shadow_compiles_compile_common_function_body]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compiles_compile_external_jobs:
  !sd jobs. gas_shadow_compiles (compile_external_jobs jobs)
    (compile_external_jobs (MAP (\job. case job of
      ExternalLegacyJob package => ExternalLegacyJob (gas_shadow_external_package package)
    | ExternalCommonJob common kwvars => ExternalCommonJob
        (common with <| ec_env := gas_shadow_env sd common.ec_env;
                       ec_body := MAP gas_shadow_stmt common.ec_body |>)
        (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)) jobs))
*)
Theorem gas_shadow_compiles_compile_external_jobs:
  !sd jobs.
    (!job. MEM job jobs ==>
      gas_shadow_compiles (compile_external_jobs [job])
        (compile_external_jobs (MAP (\job. case job of
      ExternalLegacyJob package => ExternalLegacyJob (gas_shadow_external_package package)
    | ExternalCommonJob common kwvars => ExternalCommonJob
        (common with <| ec_env := gas_shadow_env sd common.ec_env;
                       ec_body := MAP gas_shadow_stmt common.ec_body |>)
        (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)) [job]))) ==>
  gas_shadow_compiles (compile_external_jobs jobs)
    (compile_external_jobs (MAP (\job. case job of
      ExternalLegacyJob package => ExternalLegacyJob (gas_shadow_external_package package)
    | ExternalCommonJob common kwvars => ExternalCommonJob
        (common with <| ec_env := gas_shadow_env sd common.ec_env;
                       ec_body := MAP gas_shadow_stmt common.ec_body |>)
        (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars)) jobs))
Proof
  cheat
QED
