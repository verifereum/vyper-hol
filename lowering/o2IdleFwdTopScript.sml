(*
 * Scratch statement: the first O2 top with the guarded-run premise.
 * STATED, NOT PROVED.  Apart from o2IdleFwdTexts because the source premises
 * need the end-to-end theories.
 *)
Theory o2IdleFwdTop
Ancestors
  o2IdleFwdTexts o2UntiedResult o2CompileEntry e2eModsDefs e2eDefs
  e2eCorrectness[qualified] compileUnit vyperCompiler asmOptimizer
  callTrace frameOutcome vfmExecution venomCompilerTypes venomPolicyTypes

(* vyper_call_correct_mods_o2 with the premise added after the compile
   equation.  The compile equation already gives rpolicy and unit; the
   premise asks that the guarded run on them succeeds. *)
Theorem vyper_call_correct_mods_o2_idle_fwd:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    (!rpolicy unit.
       resolve_o1_policy policy = SOME rpolicy /\
       lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
       IS_SOME (o2_unit_pipeline_with idle_fwd_runner rpolicy unit)) /\
    source_typing_ok_mods mods exps am tx /\
    call_state_rel_mods mods exps runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    e2eCorrectness$storage_ok H am tx /\
    call_within_mods H mods exps am tx es ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied H mods exps am tx es r es')
Proof
  cheat
QED
