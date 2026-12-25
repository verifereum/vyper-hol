(*
 * Scratch statements: the first O2 top with the guarded-run premise, and its
 * entry relation.  STATED, NOT PROVED.  Apart from o2IdleFwdTexts because the source premises
 * need the end-to-end theories.
 *)
Theory o2IdleFwdTop
Ancestors
  o2IdleFwdTexts o2UntiedResult o2CompileEntry e2eModsDefs e2eDefs
  e2eCorrectness[qualified] compileUnit vyperCompiler asmOptimizer
  callTrace frameOutcome vfmExecution venomCompilerTypes venomPolicyTypes
  linkedCallEntry codegenSymO2Mode

(* The entry relation at O2's label map.  Giver:
   opt_entry_initial_venom_state_rel_mods (linkedCallEntry), the same state at
   O1's map: initial_venom_state_rel_mods does not read vs_labels.  Citer:
   vyper_call_correct_mods_o2_idle_fwd. *)
Theorem o2_entry_initial_venom_state_rel_mods:
  !mods exps prog prog' am tx es cplan.
    call_state_rel_mods mods exps (assemble prog') am tx es ==>
    initial_venom_state_rel_mods mods am tx
      (entry_venom_state prog' cplan es with
         vs_labels := n2w o_f lo_reloc_o2 prog prog')
Proof
  cheat
QED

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

(* The top's case of a call whose selector the dispatch rejects, the counterpart
   of linked_runtime_rejection in vyper_call_correct_guarded_mods.  The premises
   are the top's without the two on storage, which this case does not read; the
   conclusion is the NONE case of calldata_result_rel_mods_o2_untied.  Static
   and non-static entries.  Givers: lower_vyper_runtime_unit_reverts_mods
   (linkedRuntimeCalldataReject) for the lowered run, a revert with no data;
   o2_run_venom_pipeline_correct_idle_fwd_full (o2IdleFwdDriver) for the
   compiled one, and o2_run_venom_pipeline_some_fuel_idle_fwd
   (o2IdleFwdSomeFuel) for its revert data. *)
Theorem vyper_call_rejected_mods_o2_idle_fwd:
  !fin policy mods exps deploy_bc runtime_bc am tx es.
    fin IN accepted_finalizers /\
    compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
    (!rpolicy unit.
       resolve_o1_policy policy = SOME rpolicy /\
       lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
       IS_SOME (o2_unit_pipeline_with idle_fwd_runner rpolicy unit)) /\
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
