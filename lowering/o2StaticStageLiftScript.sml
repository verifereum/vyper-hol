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
  unitTransformDefs lowerDloadDefs contextRawReachable passSimulationDefs
  ptrDiscipline[qualified] ctorDeployRunBounded[qualified]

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

(* ===== The same obligation on the non-static shadow ===== *)

(* A static-write instruction: one at which step_inst_base stops a static
   frame.  static_write_instruction without its test of the flag, which the
   shadow has cleared. *)
Definition static_write_op_def:
  static_write_op inst s <=>
    ?operands. eval_operands inst.inst_operands s = SOME operands /\
      (MEM inst.inst_opcode [SSTORE; TSTORE; LOG; SELFDESTRUCT; CREATE; CREATE2] \/
       inst.inst_opcode = CALL /\ LENGTH operands = 7 /\ EL 2 operands <> 0w)
End

Theorem static_write_instruction_op:
  static_write_instruction inst s <=>
  s.vs_call_ctx.cc_static /\ static_write_op inst s
Proof
  simp[static_write_instruction_def, static_write_op_def]
QED

(* The run of C from s comes to a static-write instruction, in the entry
   function or in a callee. *)
Definition static_write_executed_def:
  static_write_executed C s <=>
    ?fn inst t. raw_reachable s C fn inst t /\ static_write_op inst t
End

(* Whole contexts, at the shadows s and s' of the input's and the output's
   entry: a static-write instruction executed by the output has one executed
   by the input, or the input's run halts exceptionally. *)
Definition static_shadow_carry_def:
  static_shadow_carry C s C' s' <=>
    (?fuel. terminates (run_context fuel C s)) /\ static_write_executed C' s' ==>
    static_write_executed C s \/
    ?fuel u. run_context fuel C s = Abort ExHalt_abort u
End

(* One pass, its input and output run from one state, with
   static_write_carry's hypotheses read at the shadow. *)
Definition static_shadow_pass_carry_def:
  static_shadow_pass_carry rpolicy pass view pre inv_in <=>
    !C C' vs.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\
      o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok (static_shadow vs) /\
      inv_in C (static_shadow vs) ==>
      static_shadow_carry C (static_shadow vs) C' (static_shadow vs)
End

(* One pass whose input may run from another state than its output.  The
   input state is chosen before the dead set; the invariants take the dead
   set as an argument.  The conclusions are those of
   o1_stage_contract_gas_at_shape at the shadow, and the carry. *)
Definition static_shadow_gas_stage_def:
  static_shadow_gas_stage rpolicy fo pass view pre inv_in inv_out <=>
    !C C' vs'.
      ctx_pass_stage rpolicy pass view C C' /\ pre C C' /\
      o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok (static_shadow vs') ==>
      ?vs. fmp_variant fo vs (static_shadow vs') /\
           !D.
            dead_wf D /\ inv_in D C vs /\
            fmp_variant_room fo C' (static_shadow vs') ==>
            ctx_sim_fuel (pass_fuel pass C') D C C' vs (static_shadow vs') /\
            inv_out D C' (static_shadow vs') /\
            (!fuel s. run_context fuel C vs = Abort Revert_abort s ==>
               ?t. run_context (pass_fuel pass C' fuel) C' (static_shadow vs') =
                     Abort Revert_abort t /\
                   t.vs_returndata = s.vs_returndata) /\
            static_shadow_carry C vs C' (static_shadow vs')
End

(* The input state a gas stage chooses is a shadow again, of a state that
   varies from the output's own in the same way. *)
Theorem static_shadow_fmp_variant:
  fmp_variant fo vs (static_shadow vs') ==>
  ?vs0. vs = static_shadow vs0 /\ fmp_variant fo vs0 vs'
Proof
  cheat
QED

(* A shadow with the static flag set has that shadow. *)
Theorem static_shadow_static_lift:
  static_shadow (static_shadow vs with <|
    vs_call_ctx := (static_shadow vs).vs_call_ctx with cc_static := T |>) =
  static_shadow vs
Proof
  cheat
QED

(* The carries chain along the stage simulations, which hand on the guard. *)
Theorem static_shadow_carry_trans:
  static_shadow_carry C s C1 s1 /\ ctx_sim_fuel f D C C1 s s1 /\
  static_shadow_carry C1 s1 C2 s2 ==>
  static_shadow_carry C s C2 s2
Proof
  rw[static_shadow_carry_def, ctx_sim_fuel_def] >>
  rename1 `terminates (run_context n C s)` >>
  `dead_result_rel D (run_context n C s) (run_context (f n) C1 s1)` by metis_tac[] >>
  `terminates (run_context (f n) C1 s1)` by metis_tac[dead_result_rel_terminates] >>
  `static_write_executed C1 s1 \/ ?m u. run_context m C1 s1 = Abort ExHalt_abort u` by
    metis_tac[]
  >- metis_tac[] >>
  `run_context (f n) C1 s1 = Abort ExHalt_abort u` by
    (`terminates (run_context m C1 s1)` by simp[terminates_def] >>
     `f n <= m \/ m <= f n` by decide_tac >>
     metis_tac[ctorDeployRunBoundedTheory.run_context_terminates_mono]) >>
  disj2_tac >> qexists_tac `n` >>
  Cases_on `run_context n C s` >> gvs[ptrDisciplineTheory.dead_result_rel_def] >>
  Cases_on `a` >> gvs[]
QED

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
