(*
 * Scratch statements: a run aborts exactly when an instruction it reaches
 * does, and the chain of simulations asked only of sources that do not halt
 * exceptionally.  Every Theorem here is a statement only, its proof is
 * `cheat`.
 *)
Theory o2AbortLift
Ancestors
  requestCutAbortBound dftFinitePacketReachability dftGasFromListTraceDefs
  contextRawReachable contextCodegenRel loadElimOccurrence o1PassContract venomWf
  venomExecSemantics venomInst venomState list

(* ===== Aborts of a run ===== *)

(* From any function's start, for an instruction reached there or inside a
   function it calls.  The reached instruction may itself be an INVOKE. *)
Theorem run_blocks_abort_iff_reached:
  EVERY wf_function C.ctx_functions /\ MEM g C.ctx_functions /\
  s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE ==>
  ((?k. run_blocks k C g s0 = Abort a u) <=>
   ?fn i s k. frag_reachable C g s0 fn i s /\ step_inst k C i s = Abort a u)
Proof
  cheat
QED

(* Right to left inside one function: the reached instruction is in g itself,
   and only g has to be well formed.  An INVOKE that aborts counts as the
   aborting instruction. *)
Theorem le_occ_prefix_abort_run_blocks:
  wf_function g /\ le_occ_prefix C g s0 es i s /\ step_inst k C i s = Abort a u ==>
  ?n. run_blocks n C g s0 = Abort a u
Proof
  cheat
QED

(* An instruction reached from the entry of the context is reached from the
   start of its entry function.  The converse is raw_reachable_frag_reachable,
   proved and local in runtimeDynamicPeakMemory. *)
Theorem raw_reachable_entry_frag_reachable:
  C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME g /\
  fn_entry_label g = SOME lbl /\ raw_reachable vs C fn i s ==>
  frag_reachable C g
    (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
    fn i s
Proof
  cheat
QED

(* From the context's run to a function it enters, the entry function or a
   callee: if the context's run never halts exceptionally, neither does the
   function's.  The functions entered are those fn_entry_inv admits, from the
   entry and callee rules of raw_reachable. *)
Theorem run_context_no_exceptional_halt_entry:
  EVERY wf_function C.ctx_functions /\ MEM g C.ctx_functions /\
  fn_entry_state g s0 /\ fn_entry_inv (raw_reachable vs) C g s0 /\
  (!fuel u. run_context fuel C vs <> Abort ExHalt_abort u) ==>
  !fuel u. run_blocks fuel C g s0 <> Abort ExHalt_abort u
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `run_blocks _ _ _ _ = Abort ExHalt_abort _`
    (strip_assume_tac o Q.SPECL [`[]`, `0`] o MATCH_MP (cj 3 shadow_abort_visit_exists)) >>
  rename1 `i.inst_opcode <> INVOKE` >>
  rename1 `step_inst_base i s = Abort ExHalt_abort u` >>
  `raw_reachable vs C fn i s` by metis_tac[cj 3 trace_raw_reachable] >>
  `step_inst 0 C i s = Abort ExHalt_abort u` by simp[step_inst_non_invoke] >>
  drule_all raw_reachable_abort_run_context >> metis_tac[]
QED

(* ===== The condition along the chain ===== *)

(* The condition is asked of the first source only.  ctx_sim speaks only of
   terminating source runs, and dead_result_rel lets a source exceptional halt
   pair with any abort, so the middle's condition does not come from a pairing
   rule alone.  It comes because the source's terminated result is a halt or a
   revert, the middle then terminates at some fuel in a halt or a revert, and a
   terminated result is the same at every terminating fuel
   (run_context_terminates_mono).  A source that never terminates makes the
   conclusion empty. *)
Theorem ctx_sim_no_exceptional_halt_trans:
  dead_wf D /\
  ((!fuel u. run_context fuel C s <> Abort ExHalt_abort u) ==>
   ctx_sim D C C1 s s1) /\
  ((!fuel u. run_context fuel C1 s1 <> Abort ExHalt_abort u) ==>
   ctx_sim D C1 C2 s1 s2) ==>
  (!fuel u. run_context fuel C s <> Abort ExHalt_abort u) ==>
  ctx_sim D C C2 s s2
Proof
  cheat
QED
