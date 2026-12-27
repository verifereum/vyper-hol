(*
 * Scratch statements: the phases of an O2 compile, and the rejected-selector
 * arm of the first O2 top, vyper_call_correct_mods_o2
 * (o2StaticHeadlineStatements).  STATED, NOT PROVED.
 *)
Theory o2IdleFwdTop
Ancestors
  o2UntiedResult o2CompileEntry e2eModsDefs e2eDefs
  e2eCorrectness[qualified] compileUnit vyperCompiler asmOptimizer
  callTrace frameOutcome vfmExecution venomCompilerTypes venomPolicyTypes

(* The phases of a successful O2 compile: compile_vyper_with_mods_success_phases
   (linkedCompilePhases) at compile_vyper_o2_mods.  The counts and room checks
   follow by o2_unit_pipeline_success. *)
Theorem compile_vyper_o2_mods_success_phases_idle_fwd:
  compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc,runtime_bc) ==>
  ?rpolicy runtime_unit runtime_out deploy_unit deploy_out.
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit_mods mods exps rpolicy = SOME runtime_unit /\
    run_venom_pipeline (K T) (K T) (K T) rpolicy
      o2_pipeline_spec runtime_unit = SOME runtime_out /\
    o2_unit_pipeline rpolicy runtime_unit = SOME runtime_out /\
    runtime_out.po_final_assembly = rpolicy.rpol_final_assembly /\
    finalize_codegen fin rpolicy runtime_out.po_unit = SOME runtime_bc /\
    lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc = SOME deploy_unit /\
    o2_unit_pipeline rpolicy deploy_unit = SOME deploy_out /\
    deploy_out.po_final_assembly = rpolicy.rpol_final_assembly /\
    finalize_codegen fin rpolicy deploy_out.po_unit = SOME deploy_bc
Proof
  cheat
QED

(* The top's case of a call whose selector the dispatch rejects, the counterpart
   of linked_runtime_rejection in vyper_call_correct_guarded_mods.  The premises
   are the top's without the two on storage, which this case does not read; the
   conclusion is the NONE case of calldata_result_rel_mods_o2_untied.  Static
   and non-static entries.  Givers: lower_vyper_runtime_unit_reverts_mods
   (linkedRuntimeCalldataReject) for the lowered run, a revert with no data;
   o2_run_venom_pipeline_some_fuel_idle_fwd (o2IdleFwdSomeFuel) for the
   compiled revert and its data, and o2_code_end_offset_ok_idle_fwd_nonstatic
   (o2IdleFwdDriver) for the non-static codegen bound. *)
Theorem vyper_call_rejected_mods_o2_idle_fwd:
  !fin policy mods exps deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    source_typing_ok_mods mods exps am tx /\
    call_state_rel_mods mods exps runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    calldata_dispatch_mods mods exps tx.calldata = NONE ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       frame_raises es Reverted /\
       ?lgs. frame_outcome es r es' (SOME Reverted) [] lgs)
Proof
  cheat
QED
