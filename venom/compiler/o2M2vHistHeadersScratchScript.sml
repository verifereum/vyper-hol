(* Scratch, statement only: the next rule under the AssignElimination history
   bundle ae_hist_thread_steps.  Its conclusion is taken from the bundle's own
   conclusion, so it is that conjunct exactly.  The Theorem is admitted. *)
Theory o2M2vHistHeadersScratch
Ancestors
  o2RunStagesScratch o2PassContract passSharedDefs venomPassDispatcher
  contextCodegenRel venomWf venomInst venomState list

val (ae_premises, ae_steps) = dest_imp (concl ae_hist_thread_steps);
(* The bundle's conjuncts: lockstep form, entry, next, block, call, return. *)
val ae_next = List.nth (strip_conj ae_steps, 2);

Theorem ae_hist_thread_next:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\ EVERY wf_function C'.ctx_functions ==>
  ^ae_next
Proof
  cheat
QED

(* Instance line: the header is the bundle's premises and next conjunct. *)
val () =
  if aconv (concl ae_hist_thread_next) (mk_imp (ae_premises, ae_next)) then
    print ("INSTANCE ae_hist_thread_next\n" ^
           term_to_string (concl ae_hist_thread_next) ^ "\n")
  else raise mk_HOL_ERR "o2M2vHistHeadersScratch" "ae_hist_thread_next"
         "not the bundle's conjunct";
