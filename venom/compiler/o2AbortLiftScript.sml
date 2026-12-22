(*
 * Scratch statements: a run aborts exactly when an instruction it reaches
 * does, and the chain of simulations asked only of sources that do not halt
 * exceptionally.  Every Theorem here is a statement only, its proof is
 * `cheat`.
 *)
Theory o2AbortLift
Ancestors
  contextRawReachable contextCodegenRel o1PassContract venomWf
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

(* The context form, a corollary: its entry function's start.  The words are
   those of shadow_raw_reachable_abort, local in o2StaticShadowRow, which this
   is to replace. *)
Theorem raw_reachable_abort_run_context:
  EVERY wf_function C.ctx_functions /\ raw_reachable vs C fn i s /\
  step_inst k C i s = Abort a u ==>
  ?n. run_context n C vs = Abort a u
Proof
  cheat
QED

(* ===== The condition along the chain ===== *)

(* The condition is asked of the first source only.  At the middle run it
   follows from the first simulation: dead_result_rel pairs a halt only with a
   halt and a revert only with a revert. *)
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
