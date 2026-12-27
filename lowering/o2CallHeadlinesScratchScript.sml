Theory o2CallHeadlinesScratch
Ancestors
  o2StaticHeadlineStatements o2IdleFwdTop o2GasTopLinkScratch
  o2CallSimLinkScratch[qualified,ignore_grammar]
  o2UntiedMaskResultScratch o2CompileEntry e2eModsDefs e2eDefs
  e2eCorrectness[qualified] compileUnit compileVyper asmOptimizer
  callTrace frameOutcome vfmExecution

val _ = Parse.hide "tops";

(* Share the premises of the static headline without moving its ML terms. *)
val headline_premises =
  o2StaticHeadlineStatementsTheory.vyper_call_correct_static_requests_mods_o2
  |> concl |> strip_forall |> snd |> dest_imp |> fst;

(* First O2 result. *)
Theorem vyper_call_correct_mods_o2:
  !fin policy mods exps deploy_bc runtime_bc am tx es H.
    ^headline_premises ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied_mask H mods exps am tx es r es')
Proof
  cheat
QED

(* The one-module headline needs no sibling of its own: it is the instance
   at the one-module list. *)
Theorem vyper_call_correct_o2:
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper_with o2_unit_pipeline fin policy tops =
      SOME (deploy_bc, runtime_bc) /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    e2eCorrectness$storage_ok H am tx /\
    e2eCorrectness$call_within H tops am tx es ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel_mods_o2_untied_mask H [(NONE, tops)] [] am tx es r es')
Proof
  cheat
QED
