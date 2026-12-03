(* Deploy-phase correctness (PLAN §5.11): e2e_deploy_correctness, the
 * constructor's run in a creation frame installs the runtime code and the
 * immutables section.  It is the one-module case of
 * e2e_deploy_correctness_mods (e2eModsTopsDraft). *)
Theory e2eDeployCorrectness
Ancestors
  e2eModsTopsDraft e2eDeployModsDefs e2eDeployDefs compileUnit compileVyper callTrace
Libs
  e2eSingletonLib

(* TOP-LEVEL: one theorem over the accepted finalizers (Python's -O none and
   O1 final assembly). *)
Theorem e2e_deploy_correctness:
  !fin policy tops deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    deploy_typing_ok tops am tx /\
    deploy_state_rel tops deploy_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (creation_resource_starved es r es' \/
       deploy_call_result_rel tops runtime_bc am tx es r es')
Proof
  rpt gen_tac >>
  rename1 `deploy_typing_ok module_tops _ _` >>
  qspecl_then [`fin`, `policy`, `[(NONE : num option, module_tops)]`, `[]`,
    `deploy_bc`, `runtime_bc`, `am`, `tx`, `es`]
    mp_tac e2e_deploy_correctness_mods >>
  simp[compile_vyper_mods_singleton, deploy_typing_ok_mods_singleton,
       deploy_state_rel_mods_singleton, deploy_call_result_rel_mods_singleton]
QED

Theorem e2e_deploy_correctness_mods_singleton:
  ^(singleton_equivalence e2e_deploy_correctness_mods e2e_deploy_correctness)
Proof
  simp[compile_vyper_mods_singleton,
       deploy_typing_ok_mods_singleton, deploy_state_rel_mods_singleton,
       deploy_call_result_rel_mods_singleton]
QED

(* Typed kernel schema gate. This is an ML check, not a proved alias, and adds
 * no theorem dependency. The clean result-case definition must expand to
 * precisely the literal 5.11 conclusion above, including its explicit failure
 * cases and no-prefix guard. Whether the theorem depends on a cheat is
 * checked with `holbuild check`.
 *)
val savedDeploymentAdmission = DB.fetch "e2eDeployCorrectness" "e2e_deploy_correctness";
val _ =
  let
    val expected = ``!fin policy tops deploy_bc runtime_bc am tx es.
      fin IN accepted_finalizers /\
      compile_vyper fin policy tops = SOME (deploy_bc,runtime_bc) /\
      deploy_typing_ok tops am tx /\
      deploy_state_rel tops deploy_bc am tx es /\
      LENGTH (call_trace es) < 2 ** 64 ==>
      ?r es'. run_call es = SOME (r,es') /\
        (creation_resource_starved es r es' \/
         deploy_call_result_rel tops runtime_bc am tx es r es')``;
    val expanded = concl (ASSUME expected);
  in
    if aconv expanded (concl savedDeploymentAdmission) then ()
    else raise Fail "PLAN 5.11 deployment schema mismatch"
  end;
