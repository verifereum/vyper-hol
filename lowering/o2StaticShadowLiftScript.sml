(*
 * Scratch statements: what a pass's simulation between two static runs says
 * of their shadows, and which facts of a shadow hold at every static state
 * that has it.  Every Theorem whose proof is `cheat` is a statement only.
 *)
Theory o2StaticShadowLift
Ancestors
  o2StaticShadowRow o2StaticStageLift staticShadowDefs o2PtrRunDriver
  ptrDiscipline decodeAbortDefs unitMemInv unitTransformDefs lowerDloadDefs
  gasEventPadding dftGasOracleDefs dftContractGas o1PassContract
  venomPassSchedule contextRawReachable passSimulationDefs venomWf
  loadElimSites o1PassLift
  venomExecSemantics venomState

(* The carry from a simulation between the two static runs themselves, for
   any two static entries and any dead set. *)
Theorem static_shadow_carry_of_static_sim:
  vs.vs_call_ctx.cc_static /\ vs'.vs_call_ctx.cc_static /\
  EVERY wf_function C'.ctx_functions /\ ctx_sim D C C' vs vs' ==>
  static_shadow_carry C (static_shadow vs) C' (static_shadow vs')
Proof
  cheat
QED

(* ===== What a static run reaches, its shadow reaches ===== *)

(* The one forward transport: same function, instruction, provenance and
   taint, with the states and the saved frames related.  A fact of every
   state the shadow reaches is so one of every state the static run
   reaches.  It assumes nothing of static-write aborts.  A stop condition
   has to pass from a static state to its shadow.  With no stop condition
   it covers frame_reachable (frame_reachable_unguarded).
   The taint is the same one: in a static run only storage and transient
   taint stay empty (static_frame_no_store_taint), while memory, variable
   and immutable taint can be nonempty and are equal. *)
Theorem static_shadow_frame_reachable_while:
  vs.vs_call_ctx.cc_static /\
  (!G tn fn inst s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ Q G tn fn inst s ==>
     Q G tn fn inst sh) /\
  frame_reachable_while retaint Q vs C stk PG G tn fn inst s ==>
  s.vs_call_ctx.cc_static /\
  ?stk' sh.
    frame_reachable_while retaint Q (static_shadow vs) C stk' PG G tn fn inst sh /\
    static_shadow_rel s sh /\
    LIST_REL (\f f'. f with cf_state := f'.cf_state = f' /\
                     f.cf_state.vs_call_ctx.cc_static /\
                     static_shadow_rel f.cf_state f'.cf_state) stk stk'
Proof
  cheat
QED

(* The two decode conditions do not read the flag, nor what a shadow masks. *)
Theorem static_shadow_rel_decode:
  static_shadow_rel s sh ==>
  (decode_stop G tn fn sh <=> decode_stop G tn fn s) /\
  (decode_read_at fn inst sh <=> decode_read_at fn inst s)
Proof
  cheat
QED

(* ===== The readings ===== *)

(* A padding of the shadow's gas reads is one of the static run's: that run
   reads gas at a prefix of the same places (static_shadow_gas_events_prefix,
   with gas_event_pad_prefix).  With s and sh the entry
   states of a static state and its shadow, the readings a stage chose at
   the shadow pair serve the pair with the flag set. *)
Theorem static_shadow_gas_event_pad:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ MEM fn C.ctx_functions /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel C fn sh) src tgt) ==>
  !fuel. gas_event_pad del (gas_events_blocks fuel C fn s) src tgt
Proof
  cheat
QED

(* One oracle and one reading list serve DFT at a static state and at its
   shadow. *)
Theorem dft_gas_replay_witness_static_shadow:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_call_ctx.cc_static ==>
  ?orc rds. FINITE {e | orc e <> 0w} /\
    !s. s = vs \/ s = static_shadow vs ==>
      (!fuel. gas_res_rel (run_context fuel C' s) (ev_context orc fuel C' s)) /\
      (!fn inst t. raw_reachable s C' fn inst t ==>
         ?p d. ev_reachable orc s C' p d fn inst
                 (t with vs_gas_readings := s.vs_gas_readings) /\
               gas_ahead_agree orc p d fn t) /\
      (!fuel. gas_res_rel (run_context fuel C (s with vs_gas_readings := rds))
                (ev_context orc fuel C s)) /\
      (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
         ?ws. raw_reachable (s with vs_gas_readings := rds) C fn inst
                (t with vs_gas_readings := ws))
Proof
  cheat
QED

(* ===== Facts of the shadow that hold at the static state ===== *)

(* The memory rows of a stage do not read the static flag. *)
Theorem static_shadow_memory_rows:
  vs.vs_call_ctx.cc_static ==>
  (raw_unit_memory_ok C (static_shadow vs) ==> raw_unit_memory_ok C vs) /\
  (mem_inv raw_mem_ok C (static_shadow vs) ==> mem_inv raw_mem_ok C vs) /\
  (!eom. mem_inv (static_mem_ok eom) C (static_shadow vs) ==>
         mem_inv (static_mem_ok eom) C vs) /\
  (mem_inv dload_offset_ok C (static_shadow vs) ==>
   mem_inv dload_offset_ok C vs) /\
  (mem_inv dload_headroom_ok C (static_shadow vs) ==>
   mem_inv dload_headroom_ok C vs)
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

(* An entry state is one for its shadow too: none of the fields it reads is
   masked. *)
Theorem static_shadow_rel_fn_entry_state:
  static_shadow_rel s sh ==> (fn_entry_state fn sh <=> fn_entry_state fn s)
Proof
  cheat
QED

(* The LoadElimination site facts, from the shadow to the static state.  Both
   are read along a trace, and a trace steps instructions, which read the
   flag, so this goes one way only. *)
Theorem static_shadow_le_sites_ok:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ MEM fn C.ctx_functions /\
  le_sites_ok C fn sh ==>
  le_sites_ok C fn s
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
