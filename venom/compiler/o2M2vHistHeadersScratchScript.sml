(* Scratch, statements only: stale agreement at a substituted operand, and the
   next rule under the AssignElimination history bundle ae_hist_thread_steps.
   The next rule's conclusion is taken from the bundle's own conclusion, so it
   is that conjunct exactly.  Both Theorems are admitted. *)
Theory o2M2vHistHeadersScratch
Ancestors
  o2RunStagesScratch o2PassContract venomPassDispatcher
  contextCodegenRel venomWf venomInst venomState list
  assignElimDefs passSharedDefs frameExecutionHistory o2DseStale

val (ae_premises, ae_steps) = dest_imp (concl ae_hist_thread_steps);
(* The bundle's conjuncts: lockstep form, entry, next, block, call, return. *)
val ae_next = List.nth (strip_conj ae_steps, 2);

(* ae_copy_agree's shape with the point's history: the substituted operand of
   the reached instruction is stale exactly when the operand is. *)
Theorem ae_copy_stale_agree:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  inst.inst_opcode <> PHI /\ MEM (Var x) inst.inst_operands /\
  subst_op_map (assign_elim_copies fn) (Var x) = Var r ==>
  (r IN dse_stale_vars fn PG h <=> x IN dse_stale_vars fn PG h)
Proof
  cheat
QED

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

val () = print ("HEADER ae_copy_stale_agree\n" ^
  term_to_string (concl ae_copy_stale_agree) ^ "\n");
