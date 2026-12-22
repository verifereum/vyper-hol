(*
 * Scratch statements: the static form of an O2 stage whose pass theorem
 * reads the non-static conjunct, stated once as a lift through the
 * non-static shadow, and its LoadElimination instance at position 44.
 * Every Theorem whose proof is `cheat` is a statement only.
 *)
Theory o2StaticStageLift
Ancestors
  o2PassContract o1PassContract staticShadowDefs staticShadowO1State
  staticWriteExit venomPassSchedule venomExecSemantics venomState
  unitTransformDefs lowerDloadDefs

(* No run of C from vs ends at a static-write abort. *)
Definition static_write_free_def:
  static_write_free C vs <=>
    !fuel inst reached. ~static_write_abort_at C (run_context fuel C vs) inst reached
End

(* The pass's own static obligation: from a static entry whose input run
   is free of static-write aborts, the output run is free of them. *)
Definition static_write_carry_def:
  static_write_carry rpolicy pass view pre inv_in <=>
    !C C' vs.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\
      o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok (static_shadow vs) /\
      vs.vs_call_ctx.cc_static /\ inv_in C vs /\ static_write_free C vs ==>
      static_write_free C' vs
End

(* o1_stage_contract_at_shape ShapeO2 at a static entry whose input run is
   free of static-write aborts; the output run is free of them too. *)
Definition o2_static_stage_contract_at_def:
  o2_static_stage_contract_at rpolicy D pass view pre inv_in inv_out <=>
    !C C' vs.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\ dead_wf D /\
      o1_ctx_shape_at ShapeO2 C /\
      o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
      code_layout_valid vs /\ vs.vs_call_ctx.cc_static /\
      inv_in C vs /\ static_write_free C vs ==>
      ctx_sim_fuel (pass_fuel pass C') D C C' vs vs /\ inv_out C' vs /\
      (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
         ?t. run_context (pass_fuel pass C' fuel) C' vs = Abort Revert_abort t /\
             t.vs_returndata = s.vs_returndata) /\
      static_write_free C' vs
End

(* Owed by the proof: a run free of static-write aborts agrees with its
   shadow's run at every result (static_shadow_runs makes no claim at an
   abort), and dead_result_rel follows static_shadow_rel on both sides. *)
Theorem o2_static_stage_lift:
  o1_stage_contract_at_shape ShapeO2 rpolicy D pass view pre inv_in inv_out /\
  static_write_carry rpolicy pass view pre inv_in /\
  (!C s. inv_in C s ==> inv_in C (static_shadow s)) /\
  (!C s. inv_out C (static_shadow s) ==> inv_out C s) ==>
  o2_static_stage_contract_at rpolicy D pass view pre inv_in inv_out
Proof
  cheat
QED

(* LoadElimination turns a store of a known value into a no-op and adds
   no static-write instruction. *)
Theorem le_static_write_carry:
  static_write_carry rpolicy (CFP_Simple VP_LoadElimination) view pre inv_in
Proof
  cheat
QED

Theorem o2_fn_passes_44_load_elim:
  EL 43 o2_fn_passes = CFP_Simple VP_LoadElimination
Proof
  simp[o2_fn_passes_def]
QED

Theorem le_static_stage_44:
  o1_stage_contract_at_shape ShapeO2 rpolicy D (EL 43 o2_fn_passes) view pre inv_in inv_out /\
  (!C s. inv_in C s ==> inv_in C (static_shadow s)) /\
  (!C s. inv_out C (static_shadow s) ==> inv_out C s) ==>
  o2_static_stage_contract_at rpolicy D (EL 43 o2_fn_passes) view pre inv_in inv_out
Proof
  metis_tac[o2_static_stage_lift, le_static_write_carry, o2_fn_passes_44_load_elim]
QED
