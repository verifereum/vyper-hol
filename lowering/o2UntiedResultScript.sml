(*
 * Scratch statements: siblings of the O2 call-result relations whose freed
 * static arm does not relate the requests.  The signed relations of
 * e2eO2Result are cited, not changed.  Every Theorem whose proof is `cheat`
 * is a statement only, not a result.
 *)
Theory o2UntiedResult
Ancestors
  e2eO2Result e2eDefs e2eModsDefs e2eCorrectness[qualified]
  vyperInterpreter vyperCalldata vyperStorageFootprint callTrace frameOutcome
  frameGas vfmExecution

(* ===== The three siblings a fixed-region headline needs ===== *)

(* call_result_rel_at_mods_o2 without its LIST_REL request_agree conjunct. *)
Definition call_result_rel_at_mods_o2_untied_def:
  call_result_rel_at_mods_o2_untied gobs mods exps am tx es r es' <=>
    let os = MAP SND (call_trace es) in
    let touched = storage_trace_horizon (source_storage_trace am tx os gobs) in
    let (res, am', rqs) = call_external (SOME os) gobs am tx in
    case res of
      INL v => ?out. tx_return_bytes_mods mods exps tx v out /\
                     frame_outcome es r es' NONE out am'.logs /\
                     effects_agree touched tx (am', rqs) es es'
    | INR HaltException => frame_outcome es r es' NONE [] am'.logs /\
                           effects_agree touched tx (am', rqs) es es'
    | INR exc =>
        (tx.is_static /\
         (exc = Error (RuntimeError "write in static context") \/
          exc = Error (RuntimeError "create initcode too large")) /\
         ?fexc out lgs. frame_outcome es r es' fexc out lgs) \/
        exception_outcome_rel exc es r es'
End

Definition call_result_rel_mods_o2_untied_def:
  call_result_rel_mods_o2_untied H mods exps am tx es r es' <=>
    let os = MAP SND (call_trace es) in
    gas_readings_rel (gas_readings es)
      (\gobs. call_result_rel_at_mods_o2_untied gobs mods exps am tx es r es' /\
              let (res, am', rqs) = call_external (SOME os) gobs am tx in
                e2eCorrectness$storage_ok H am' tx)
End

Definition calldata_result_rel_mods_o2_untied_def:
  calldata_result_rel_mods_o2_untied H mods exps am tx es r es' <=>
    case calldata_dispatch_mods mods exps tx.calldata of
      NONE => frame_raises es Reverted /\
              ?lgs. frame_outcome es r es' (SOME Reverted) [] lgs
    | SOME (f, vals) =>
        call_result_rel_mods_o2_untied H mods exps am
          (tx with <| function_name := f; args := vals |>) es r es'
End

Theorem call_result_rel_at_mods_o2_implies_untied:
  call_result_rel_at_mods_o2 gobs mods exps am tx es r es' ==>
  call_result_rel_at_mods_o2_untied gobs mods exps am tx es r es'
Proof
  cheat
QED

Theorem call_result_rel_mods_o2_implies_untied:
  call_result_rel_mods_o2 H mods exps am tx es r es' ==>
  call_result_rel_mods_o2_untied H mods exps am tx es r es'
Proof
  cheat
QED

Theorem calldata_result_rel_mods_o2_implies_untied:
  calldata_result_rel_mods_o2 H mods exps am tx es r es' ==>
  calldata_result_rel_mods_o2_untied H mods exps am tx es r es'
Proof
  cheat
QED

