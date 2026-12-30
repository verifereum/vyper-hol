(* Scratch, statements only: the MakeSSA history bundle restated from the
   input context C to the pre-sort context C0, its next rule, and the
   parameter layout from C to C0.  The history conclusions are the landed
   bundle's own terms with C0 for C'.  Every Theorem is admitted. *)
Theory o2MssaHistHeadersScratch
Ancestors
  o2RunStagesScratch o1ContractMakeSsaPresortDefs paramLayout
  makeSsaCurrentLockstep o1FrameLockstep o2FnRowCheck o2PassContract
  contextCodegenRel venomWf venomInst venomState list

val (_, landed_steps) = dest_imp (concl make_ssa_hist_thread_steps);
val presort_steps =
  subst [``C':venom_context`` |-> ``C0:venom_context``] landed_steps;
val (cert, presort_body) = dest_exists presort_steps;
(* The body's conjuncts: certified lockstep, certificate, lockstep form,
   entry, next, block, call, return. *)
val presort_conjs = strip_conj presort_body;
val cert_conjs = list_mk_conj (List.take (presort_conjs, 2));
val presort_next = List.nth (presort_conjs, 4);

Theorem make_ssa_presort_param_layout:
  o1_ctx_shape_at ShapeO2 C /\ EVERY param_layout_ok C.ctx_functions /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions ==>
  EVERY param_layout_ok C0.ctx_functions
Proof
  cheat
QED

Theorem make_ssa_presort_hist_thread_steps:
  MEM j [1; 9] /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  EVERY param_layout_ok C.ctx_functions /\
  C0.ctx_entry = C.ctx_entry /\
  LIST_REL make_ssa_presort_run C.ctx_functions C0.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
  ctx_invoke_param_arity_ok C ==>
  ^presort_steps
Proof
  cheat
QED

val (presort_premises, _) = dest_imp (concl make_ssa_presort_hist_thread_steps);

(* The next rule for any certificate of the bundle's form; its paired and
   unpaired arms are the two cases of the threaded pair. *)
Theorem make_ssa_presort_hist_thread_next:
  ^presort_premises /\ ^cert_conjs ==> ^presort_next
Proof
  cheat
QED

fun instance name th tm =
  if aconv (concl th) tm then
    print ("INSTANCE " ^ name ^ "\n" ^ term_to_string (concl th) ^ "\n")
  else raise mk_HOL_ERR "o2MssaHistHeadersScratch" name "not the bundle's term";

val () = instance "make_ssa_presort_hist_thread_steps"
  make_ssa_presort_hist_thread_steps (mk_imp (presort_premises, presort_steps));
val () = instance "make_ssa_presort_hist_thread_next"
  make_ssa_presort_hist_thread_next
  (mk_imp (mk_conj (presort_premises, cert_conjs), presort_next));
