(*
 * Scratch statements: the static row's step 4 (a static run and its
 * non-static shadow agree visit by visit until a static-write abort, a
 * fact of the Venom semantics) with its GAS-event corollary, and step 3
 * (the entry rows hold at the shadow of a static entry whose run is free
 * of static-write aborts).  Every Theorem whose proof is `cheat` is a
 * statement only.
 *)
Theory o2StaticShadowRow
Ancestors
  o2StaticStageLift staticShadowDefs staticWriteExit gasEvents
  dftGasFromListTraceDefs contextRawReachable ptrDiscipline unitMemInv
  memSafeRun unitTransformDefs lowerDloadDefs venomWf venomExecSemantics
  venomState rich_list

(* Same result constructor, the same abort kind, internal return and
   error, and static_shadow_rel on the states.  An abbreviation, not a
   constant. *)
Overload static_shadow_kind_exact = ``\r r'.
  case r of
    OK s => ?sh. r' = OK sh /\ static_shadow_rel s sh
  | IntRet ir s => ?sh. r' = IntRet ir sh /\ static_shadow_rel s sh
  | Halt s => ?sh. r' = Halt sh /\ static_shadow_rel s sh
  | Abort a s => ?sh. r' = Abort a sh /\ static_shadow_rel s sh
  | Error e => r' = Error e``

(* static_shadow_kind_exact, and both runs have consumed the same number
   of outcomes since s and sh.  An abbreviation, not a constant. *)
Overload static_shadow_run_agree = ``\s sh r r'.
  case r of
    OK s' => ?sh'. r' = OK sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | IntRet ir s' => ?sh'. r' = IntRet ir sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | Halt s' => ?sh'. r' = Halt sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | Abort a s' => ?sh'. r' = Abort a sh' /\ static_shadow_rel s' sh' /\
      ?k. s'.vs_outcomes = DROP k s.vs_outcomes /\
          sh'.vs_outcomes = DROP k sh.vs_outcomes
  | Error e => r' = Error e``

(* The static run's visits are the first visits of the shadow's, with the
   same key, function and instruction and related states. *)
Overload static_shadow_visit_prefix = ``\(vs:list_visit list) vs'.
  ?pre rest. vs' = pre ++ rest /\
    LIST_REL (\(e,f,i,t) (e',f',i',t').
                e = e' /\ f = f' /\ i = i' /\ static_shadow_rel t t') vs pre``

(* ===== Step 4: the dichotomy ===== *)

(* The CALL case, the hardest: a CALL with a nonzero value aborts the
   static run; any other CALL sends a request the shadow sends with
   cr_static cleared, and both runs take the same answer. *)
Theorem static_shadow_call_step_dichotomy:
  inst.inst_opcode = CALL /\
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh ==>
  (step_inst fuel C inst s =
     Abort ExHalt_abort (halt_state (set_returndata [] s)) /\
   static_write_instruction inst s) \/
  static_shadow_kind_exact (step_inst fuel C inst s) (step_inst fuel C inst sh)
Proof
  cheat
QED

(* A fact of the Venom semantics, for any context and state.  An abort is
   a static write at a located instruction of C, the run's own or a
   callee's through INVOKE; every other result is the shadow's, kind for
   kind, with the same outcomes consumed.  The static run's visits are a
   prefix of the shadow's. *)
Theorem static_shadow_dichotomy:
  (!p d fuel C fn inst s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
     (?f bb. MEM f C.ctx_functions /\
             lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
             get_instruction bb s.vs_inst_idx = SOME inst) ==>
     ((?inst' reached.
         static_write_abort_at C (step_inst fuel C inst s) inst' reached) \/
      static_shadow_run_agree s sh (step_inst fuel C inst s)
                                   (step_inst fuel C inst sh)) /\
     static_shadow_visit_prefix (trace_step p d fuel C fn inst s)
                                (trace_step p d fuel C fn inst sh)) /\
  (!p d fuel C fn bb s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
     (?f. MEM f C.ctx_functions /\
          lookup_block s.vs_current_bb f.fn_blocks = SOME bb) ==>
     ((?inst' reached.
         static_write_abort_at C (exec_block fuel C bb s) inst' reached) \/
      static_shadow_run_agree s sh (exec_block fuel C bb s)
                                   (exec_block fuel C bb sh)) /\
     static_shadow_visit_prefix (trace_block p d fuel C fn bb s)
                                (trace_block p d fuel C fn bb sh)) /\
  (!p d fuel C fn s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
     MEM fn C.ctx_functions ==>
     ((?inst' reached.
         static_write_abort_at C (run_blocks fuel C fn s) inst' reached) \/
      static_shadow_run_agree s sh (run_blocks fuel C fn s)
                                   (run_blocks fuel C fn sh)) /\
     static_shadow_visit_prefix (trace_blocks p d fuel C fn s)
                                (trace_blocks p d fuel C fn sh))
Proof
  cheat
QED

(* A function's GAS events are its traced GAS visits, by owner and id. *)
Theorem gas_events_blocks_trace:
  gas_events_blocks fuel C fn s =
  MAP (\(e,f,i,t). (f.fn_name, i.inst_id))
    (FILTER (\(e,f,i,t). i.inst_opcode = GAS) (trace_blocks p d fuel C fn s))
Proof
  cheat
QED

(* Corollary of the visit prefix: the static run's GAS events are the
   first GAS events of the shadow's. *)
Theorem static_shadow_gas_events_prefix:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ MEM fn C.ctx_functions ==>
  isPREFIX (gas_events_blocks fuel C fn s) (gas_events_blocks fuel C fn sh)
Proof
  cheat
QED

(* The run-level use: a static entry free of static-write aborts runs as
   its shadow does, kind for kind. *)
Theorem static_write_free_shadow_run:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs ==>
  static_shadow_run_agree vs (static_shadow vs) (run_context fuel C vs)
    (run_context fuel C (static_shadow vs))
Proof
  cheat
QED

(* The identification, both ends of the pipeline at once.  The input: a
   static run free of static-write aborts has a shadow that executes no
   static-write instruction (distinct labels let the abort name it).  The
   output: a static run whose shadow executes none is that shadow's run,
   kind for kind. *)
Theorem static_shadow_identification:
  vs.vs_call_ctx.cc_static ==>
  (EVERY wf_function C.ctx_functions /\ static_write_free C vs ==>
   ~static_write_executed C (static_shadow vs)) /\
  (~static_write_executed C (static_shadow vs) ==>
   !fuel. static_shadow_run_agree vs (static_shadow vs) (run_context fuel C vs)
            (run_context fuel C (static_shadow vs)))
Proof
  cheat
QED

(* ===== Step 3: the entry converse ===== *)

(* Every frame-reachable shadow state is the shadow of a frame-reachable
   static state, with related saved frames, the same provenance and
   variable taint, the same outcomes consumed, and no more storage or
   transient taint: only the
   shadow can adopt a call's outcome, which clears those two. *)
Theorem static_shadow_frame_reachable_converse:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  frame_reachable F (static_shadow vs) C stk PG G tn fn inst sh ==>
  ?stk0 tn0 s.
    frame_reachable F vs C stk0 PG G tn0 fn inst s /\ static_shadow_rel s sh /\
    (?k. s.vs_outcomes = DROP k vs.vs_outcomes /\
         sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes) /\
    LIST_REL (\f0 f. f0 with cf_state := f.cf_state = f /\
                     static_shadow_rel f0.cf_state f.cf_state) stk0 stk /\
    tn0.t_mem = tn.t_mem /\ tn0.t_var = tn.t_var /\ tn0.t_imm = tn.t_imm /\
    tn.t_stor SUBSET tn0.t_stor /\ tn.t_trans SUBSET tn0.t_trans
Proof
  cheat
QED

(* The same for raw reachability, by induction on the shadow's
   reachability; a static-write abort on the way would be a run's abort by
   raw_reachable_primitive_abort. *)
Theorem static_shadow_raw_reachable_converse:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  raw_reachable (static_shadow vs) C fn inst sh ==>
  ?s. raw_reachable vs C fn inst s /\ static_shadow_rel s sh /\
      ?k. s.vs_outcomes = DROP k vs.vs_outcomes /\
          sh.vs_outcomes = DROP k (static_shadow vs).vs_outcomes
Proof
  cheat
QED

(* The entry rows selected_raw_memory gives at a static entry hold at its
   shadow, where the cleared chain starts. *)
Theorem static_shadow_entry_rows:
  vs.vs_call_ctx.cc_static /\ static_write_free C vs /\
  EVERY wf_function C.ctx_functions /\
  raw_unit_memory_ok C vs /\ ptr_discipline F 0 C vs /\ taint_within F D C vs /\
  mem_inv dload_offset_ok C vs /\ mem_inv dload_headroom_ok C vs /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section) C vs ==>
  raw_unit_memory_ok C (static_shadow vs) /\
  ptr_discipline F 0 C (static_shadow vs) /\
  taint_within F D C (static_shadow vs) /\
  mem_inv dload_offset_ok C (static_shadow vs) /\
  mem_inv dload_headroom_ok C (static_shadow vs) /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
    C (static_shadow vs)
Proof
  cheat
QED

(* ===== The request flag, at one place ===== *)

(* A static run records only static requests: a call takes the frame's
   flag (venom_call_request), and a CREATE aborts at the static guard
   before it records one. *)
Theorem static_run_new_requests_static:
  vs.vs_call_ctx.cc_static /\
  (run_context fuel C vs = Halt t \/ ?a. run_context fuel C vs = Abort a t) ==>
  ?new. t.vs_requests = vs.vs_requests ++ new /\ EVERY (\rq. rq.cr_static) new
Proof
  cheat
QED

(* So the static run's requests are the shadow's with the flag set back,
   and a request relation proved against the shadow's requests is read
   against the static run's here, once. *)
Theorem static_shadow_run_requests:
  vs.vs_call_ctx.cc_static /\
  (run_context fuel C vs = Halt t \/ ?a. run_context fuel C vs = Abort a t) /\
  static_shadow_rel t t' ==>
  t.vs_requests =
    vs.vs_requests ++
    MAP (\rq. rq with cr_static := T) (DROP (LENGTH vs.vs_requests) t'.vs_requests)
Proof
  cheat
QED
