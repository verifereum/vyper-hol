(*
 * Scratch statements: what a pass's simulation between two static runs says
 * of their shadows, and which facts of a shadow hold at every static state
 * that has it.  Every Theorem whose proof is `cheat` is a statement only.
 *)
Theory o2StaticShadowLift
Ancestors
  o2StaticShadowRow o2StaticStageLift staticShadowDefs o2PtrRunDriver
  ptrDiscipline unitMemInv o1PassContract contextRawReachable
  passSimulationDefs venomWf venomExecSemantics venomState

(* The carry from a simulation between the two static runs themselves, for
   any two static entries and any dead set. *)
Theorem static_shadow_carry_of_static_sim:
  vs.vs_call_ctx.cc_static /\ vs'.vs_call_ctx.cc_static /\
  EVERY wf_function C'.ctx_functions /\ ctx_sim D C C' vs vs' ==>
  static_shadow_carry C (static_shadow vs) C' (static_shadow vs')
Proof
  cheat
QED

(* The lowered memory facts do not read the static flag.  Nothing is assumed
   of static-write aborts. *)
Theorem static_shadow_lowered_mem_inv:
  vs.vs_call_ctx.cc_static ==>
  (!eom. mem_inv (lowered_mem_fact eom) C (static_shadow vs) ==>
         mem_inv (lowered_mem_fact eom) C vs) /\
  (o1_lowered_inv C (static_shadow vs) ==> o1_lowered_inv C vs)
Proof
  cheat
QED

(* The pointer row does not read it.  ptr_discipline and ptr_discipline_of
   are ptr_run_ok with a condition on the code alone. *)
Theorem static_shadow_ptr_run_ok:
  vs.vs_call_ctx.cc_static /\ ptr_run_ok F lo C (static_shadow vs) ==>
  ptr_run_ok F lo C vs
Proof
  cheat
QED

(* A static frame never taints storage or transient storage. *)
Theorem static_frame_no_store_taint:
  vs.vs_call_ctx.cc_static /\
  frame_reachable F vs C stk PG G tn fn inst s ==>
  tn.t_stor = {} /\ tn.t_trans = {}
Proof
  cheat
QED

Theorem static_shadow_taint_within:
  vs.vs_call_ctx.cc_static /\ taint_within F D C (static_shadow vs) ==>
  taint_within F D C vs
Proof
  cheat
QED
