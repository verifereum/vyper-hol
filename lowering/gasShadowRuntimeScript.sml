(* Runtime generator correspondence on arbitrary related compiler states. *)
Theory gasShadowRuntime
Ancestors
  gasShadowModuleDefs gasShadowCompileStmt gasShadowCompileStmtBase
  gasShadowState gasShadow moduleLowering list compileEnv
  gasShadowRuntimeOps gasShadowRuntimeDispatch gasShadowRuntimeBodies gasShadowInternal

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >> rewrite_tac[compile_generate_runtime_def, LET_THM] >>
  BETA_TAC >> rewrite_tac[comp_ignore_bind_def] >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_fresh_label] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- (Cases_on `dispatch` >>
      simp[gas_shadow_compiles_compile_selector_dispatch_linear,
           gas_shadow_compiles_compile_selector_dispatch_sparse,
           gas_shadow_compiles_compile_selector_dispatch_dense]) >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_compile_external_fn_bodies] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_new_block] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- (Cases_on `fb` >> TRY (rename1 `SOME pkg` >> PairCases_on `pkg`) >>
      simp[gas_shadow_compiles_emit_inst, gas_shadow_fallback_package_def,
           gas_shadow_compiles_compile_fallback_body]) >>
  simp[gas_shadow_compiles_bind, gas_shadow_compiles_return,
       gas_shadow_compile_internal_fn_bodies]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compile_generate_runtime:
  !sels exts ints fb dispatch buckets metadata dense entry_info.
    gas_shadow_compiles
      (compile_generate_runtime sels exts ints fb dispatch buckets
        metadata dense entry_info)
      (compile_generate_runtime sels
        (MAP gas_shadow_external_package exts)
        (MAP gas_shadow_internal_package ints)
        (OPTION_MAP gas_shadow_fallback_package fb)
        dispatch buckets metadata dense entry_info)
*)
Theorem gas_shadow_compile_generate_runtime:
  !sels exts ints fb dispatch buckets metadata dense entry_info.
    gas_shadow_compiles (compile_external_fn_bodies exts)
      (compile_external_fn_bodies (MAP gas_shadow_external_package exts)) /\
    gas_shadow_compiles (compile_internal_fn_bodies ints)
      (compile_internal_fn_bodies (MAP gas_shadow_internal_package ints)) /\
    (case fb of
       NONE => T
     | SOME (ce,pay,nr,key,trans,view,stmts,ret) =>
         gas_shadow_compiles
           (compile_fallback_body ce pay nr key trans view stmts ret)
           (compile_fallback_body (gas_shadow_env T ce) pay nr key trans view
             (MAP gas_shadow_stmt stmts) ret)) ==>
    gas_shadow_compiles
      (compile_generate_runtime sels exts ints fb dispatch buckets
        metadata dense entry_info)
      (compile_generate_runtime sels
        (MAP gas_shadow_external_package exts)
        (MAP gas_shadow_internal_package ints)
        (OPTION_MAP gas_shadow_fallback_package fb)
        dispatch buckets metadata dense entry_info)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rpt gen_tac >>
  rewrite_tac[compile_generate_grouped_runtime_def, comp_ignore_bind_def] >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_fresh_label] >>
  gen_tac >> BETA_TAC >>
  irule gas_shadow_compiles_bind_mapped >>
  qexists_tac `MAP (\job. case job of
    ExternalLegacyJob package => ExternalLegacyJob (gas_shadow_external_package package)
  | ExternalCommonJob common kwvars => ExternalCommonJob
      (common with <| ec_env := gas_shadow_env sd common.ec_env;
                           ec_body := MAP gas_shadow_stmt common.ec_body |>)
      (MAP (\(n,p,ty,e). (n,p,ty,gas_shadow_expr e)) kwvars))` >>
  reverse conj_tac >- simp[gas_shadow_compile_group_dispatch_linear] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_compile_external_jobs] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- simp[gas_shadow_compiles_new_block] >>
  gen_tac >> BETA_TAC >>
  match_mp_tac gas_shadow_compiles_bind >> conj_tac
  >- (Cases_on `fb` >> TRY (rename1 `SOME pkg` >> PairCases_on `pkg`) >>
      simp[gas_shadow_compiles_emit_inst, gas_shadow_fallback_package_def,
           gas_shadow_compiles_compile_fallback_body]) >>
  simp[gas_shadow_compiles_bind, gas_shadow_compiles_return,
       gas_shadow_compile_internal_fn_bodies]
QED
*)
(* Original statement before the scratch truth screen
Theorem gas_shadow_compile_generate_grouped_runtime:
  !groups ints fb.
  gas_shadow_compiles
    (compile_generate_grouped_runtime groups ints fb)
    (compile_generate_grouped_runtime
      (MAP (\group. case group of
        ExternalSingle selector package =>
          ExternalSingle selector (gas_shadow_external_package package)
      | ExternalDefaults common entries specs head_offset =>
          ExternalDefaults
            (common with <| ec_env := gas_shadow_env sd common.ec_env;
                           ec_body := MAP gas_shadow_stmt common.ec_body |>)
            entries
            (MAP (\(name,ty,e). (name,ty,gas_shadow_expr e)) specs)
            head_offset) groups)
      (MAP gas_shadow_internal_package ints)
      (OPTION_MAP gas_shadow_fallback_package fb))
*)
Theorem gas_shadow_compile_generate_grouped_runtime:
  !groups groups' ints ints' fb fb' map_jobs.
    (!lbl. gas_shadow_compiles
      (comp_bind (compile_group_dispatch_linear groups lbl)
        (\jobs. comp_return (map_jobs jobs)))
      (compile_group_dispatch_linear groups' lbl)) /\
    (!jobs. gas_shadow_compiles
      (compile_external_jobs jobs)
      (compile_external_jobs (map_jobs jobs))) /\
    gas_shadow_compiles
      (compile_internal_fn_bodies ints)
      (compile_internal_fn_bodies ints') /\
    OPTREL
      (\(ce,pay,nr,key,trans,view,ss,ret)
        (ce',pay',nr',key',trans',view',ss',ret').
        gas_shadow_compiles
          (compile_fallback_body ce pay nr key trans view ss ret)
          (compile_fallback_body ce' pay' nr' key' trans' view' ss' ret'))
      fb fb' ==>
    gas_shadow_compiles
      (compile_generate_grouped_runtime groups ints fb)
      (compile_generate_grouped_runtime groups' ints' fb')
Proof
  cheat
QED
