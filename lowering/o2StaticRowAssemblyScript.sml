(*
 * Scratch statements around the O2 static row
 * (o2_run_venom_pipeline_static_row, o2StaticHeadlineStatements): the
 * readings of its arms at the static entries.  Every Theorem whose proof
 * is `cheat` is a statement only.
 *)
Theory o2StaticRowAssembly
Ancestors
  o2StaticShadowLift o2StaticShadowRow o2StaticStageLift staticShadowDefs
  staticAbortDefs unitMemInv e2eO2Result e2eO2StaticExit callTrace frameOutcome codegenStaticAbort
  createHaltDefs frameJointTrace frameJointTransition

(* At a non-static entry no reachable state is in a static-abort prefix. *)
Theorem mem_inv_nonstatic_static_abort_prefix:
  ~vs.vs_call_ctx.cc_static /\
  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/ M ctx fn inst s)
    C vs ==>
  mem_inv M C vs
Proof
  simp[mem_inv_raw_reachable, in_static_abort_prefix_def] >>
  metis_tac[dftGasInvOracleFrameTheory.raw_reachable_call_ctx]
QED

(* ===== The row's memory arm at the static entries ===== *)

(* The driver's conclusion at the static entries themselves, the
   memory disjunct without the static-abort prefix; from here the static
   case is consumed as a non-static entry's.  The output's run may end at a
   static-write abort where the input's halts exceptionally. *)
Theorem o2_static_row_free_at_entry:
  vs_out.vs_call_ctx.cc_static /\ raw_variant fmp vs_in vs_out /\
  EVERY wf_function C.ctx_functions /\
  static_write_free C vs_in /\
  static_shadow_carry C (static_shadow vs_in) C' (static_shadow vs_out) /\
  ctx_sim D C C' (static_shadow vs_in) (static_shadow vs_out) /\
  (o1_lowered_inv C' (static_shadow vs_out) \/
   ((?eom. max_live_eom C' = SOME eom /\
           mem_inv (lowered_mem_fact eom) C' (static_shadow vs_out)) /\
    !fuel. terminates (run_context fuel C (static_shadow vs_in)) ==>
           ?u. run_context fuel C (static_shadow vs_in) = Abort ExHalt_abort u)) ==>
  ctx_sim D C C' vs_in vs_out /\
  (o1_lowered_inv C' vs_out \/
   ((?eom. max_live_eom C' = SOME eom /\
           mem_inv (lowered_mem_fact eom) C' vs_out) /\
    !fuel. terminates (run_context fuel C vs_in) ==>
           ?u. run_context fuel C vs_in = Abort ExHalt_abort u))
Proof
  cheat
QED

(* Starting at the matched cut, every surviving static visit stays in the
   block at or before the first static write. *)
Theorem static_shadow_create_halt_joint_suffix:
  wf_function fn /\ s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  create_halt_exempt M fn sh /\
  joint_chain C (JointConfig stk PG G tn fn inst s oms om hs h) es qs qlast ==>
  ?bb j. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY (\q. case q of JointConfig _ _ _ _ g _ t _ _ _ _ =>
      g = fn /\ t.vs_current_bb = s.vs_current_bb /\ t.vs_call_ctx.cc_static /\
      static_abort_pair bb t.vs_inst_idx j)
      (JointConfig stk PG G tn fn inst s oms om hs h::qs)
Proof
  cheat
QED

(* The memory arm's third disjunct.  create_halt_exempt needs a non-static state, so
   at the static entry the shadow's exempt halt is read as the static
   abort prefix of the old memory disjunct. *)
Theorem static_shadow_joint_arm_abort_prefix:
  vs.vs_call_ctx.cc_static /\
  EVERY wf_function C.ctx_functions /\
  max_live_eom C = SOME eom /\
  joint_trace (static_shadow vs) C q0 evs qs qlast /\
  j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < j0 /\
     EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     lowered_mem_fact eom C fn inst s /\ inst_create_size_ok inst s) /\
  ~lowered_mem_fact eom C fn0 inst0 s0 /\
  create_halt_exempt M fn0 s0 ==>
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C vs
Proof
  cheat
QED
