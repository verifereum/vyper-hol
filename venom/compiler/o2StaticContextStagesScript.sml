(*
 * Scratch statements: the whole-context run stages of the O2 walk that hold
 * at a static entry as well.  Every Theorem here is a statement only, its
 * proof is `cheat`.
 *
 * Where a pass deletes an instruction that a static state cannot execute,
 * the stage asks that a static run of its own input never halts
 * exceptionally.  The condition is on the input run alone; it passes from
 * stage to stage by ctx_sim_no_exceptional_halt_trans (o2AbortLift).  At a
 * non-static entry it is empty, so each text gives the non-static one.
 * Positions count from 0, as in EL k o2_fn_passes.
 *)
Theory o2StaticContextStages
Ancestors
  o2FnRowCheck o2PtrRow o2PassContract o1PassContract o2DseStale
  o2DseKeyRound loadElimFrozenLattice fcgDefs ptrDiscipline
  venomPassSchedule passSimulationDefs gasEvents
  venomExecSemantics venomInst venomState venomWf list

(* ===== Clauses ===== *)

(* o1_run_state_ok without its last conjunct, ~cc_static. *)
val any_static = ``o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs``;

val no_exceptional_halt = ``vs.vs_call_ctx.cc_static ==>
  !fuel u. run_context fuel C vs <> Abort ExHalt_abort u``;

(* A landed text with one premise replaced; fails if the premise is absent. *)
fun with_premise old new th =
  let val text = subst [old |-> new] (concl th) in
    if aconv text (concl th) then raise Fail "premise not found" else text
  end;

(* The clauses of the per-pass run stages: the invariant at the output, a
   revert with the same payload, and entry events that extend the input's. *)
val stage_results = ``
  ctx_sim_fuel I D C C' vs vs /\ src_inv_of F o2_ptr_ok D C' vs /\
  (!fuel u. run_context fuel C vs = Abort Revert_abort u ==>
     ?u'. run_context fuel C' vs = Abort Revert_abort u' /\
          u'.vs_returndata = u.vs_returndata) /\
  (!name fn fn' lbl lbl' fuel.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl /\
     lookup_function name C'.ctx_functions = SOME fn' /\
     fn_entry_label fn' = SOME lbl' ==>
     ?fuel' extra.
       gas_events_blocks fuel' C' fn'
         (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0|>) =
       gas_events_blocks fuel C fn
         (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
         ++ extra)``;

(* ===== LoadElimination ===== *)

(* The one step that reads the flag: a store found redundant.  The words of
   le_frozen_aligned_source_store_at, with ~cc_static replaced by a condition
   on the result of this same step. *)
Theorem le_frozen_aligned_source_store_at_result:
  ^(with_premise ``~(s:venom_state).vs_call_ctx.cc_static``
      ``!u. step_inst k C i s <> Abort ExHalt_abort u``
      le_frozen_aligned_source_store_at)
Proof
  cheat
QED

(* Positions 16 and 25.  The separation of static sites is derived inside, as
   at a non-static entry. *)
Theorem le_run_stage_cond:
  MEM j [16; 25] /\
  ctx_pass_stage rpolicy (CFP_Simple VP_LoadElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  dead_wf D /\ ^any_static /\ (^no_exceptional_halt) /\
  src_inv_of F o2_ptr_ok D C vs /\ o2_stale_run_ok C vs ==>
  ^stage_results
Proof
  cheat
QED

(* ===== Dead stores ===== *)

(* Memory, position 28.  No condition on the run: no rule of the memory round
   reads the flag. *)
Theorem dse_memory_run_stage_any_static:
  ctx_pass_stage rpolicy (CFP_DeadStoreElimination AddrSp_Memory) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 28) C.ctx_functions /\
  dead_wf D /\ ^any_static /\
  src_inv_of F o2_ptr_ok D C vs /\ o2_stale_run_ok C vs /\
  (!fn i. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) ==>
     i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
  (!fn i l. MEM fn C.ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==>
     IS_SOME (FLOOKUP vs.vs_labels l)) ==>
  ^stage_results
Proof
  cheat
QED

(* The rows of dse_store_stage_run's output that no run gives: the rounds keep
   them whatever the input's run does. *)
val store_shape_rows = strip_conj ``
  o1_ctx_shape_at ShapeO2 C' /\ EVERY wf_ssa C'.ctx_functions /\
  (!fn i. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) ==>
     i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) /\
  (!fn i l. MEM fn C'.ctx_functions /\ MEM i (fn_insts fn) /\
     MEM (Label l) (inst_value_operands i) ==>
     IS_SOME (FLOOKUP vs.vs_labels l))``;

(* The words of dse_store_stage_run with ~cc_static dropped, and its results
   other than the shape rows under the condition. *)
val dse_store_stage_run_cond_text =
  let
    val (premises, results) =
      dest_imp (with_premise ``o1_run_state_ok vs`` any_static dse_store_stage_run)
    val (shape, run) =
      List.partition (fn c => List.exists (aconv c) store_shape_rows)
        (strip_conj results)
    val _ = length shape = length store_shape_rows orelse
      raise Fail "shape row not found"
  in
    mk_imp (premises, mk_conj (list_mk_conj shape,
      mk_imp (no_exceptional_halt, list_mk_conj run)))
  end;

(* Storage and transient storage, positions 29 and 30. *)
Theorem dse_store_stage_run_cond:
  ^dse_store_stage_run_cond_text
Proof
  cheat
QED

(* ===== FmpLowering to FmpPrune, positions 37 to 55 ===== *)

(* o2_context_stage_37_56 with a static entry allowed.  The condition is on
   the run of stage 37 from v, the input of the first of these passes. *)
Theorem o2_context_stage_37_56_cond:
  (!k. 37 <= k /\ k < 56 ==>
     ctx_pass_stage rpolicy (EL k o2_fn_passes)
       (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
          (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  (!k. 37 <= k /\ k <= 56 ==>
     o1_ctx_shape_at ShapeO2 (stage k) /\
     EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions /\
     ctx_labels_bound (stage k) w.vs_labels) /\
  callee_first names (stage 37).ctx_functions /\
  o1_initial_state_ok w /\ w.vs_fmp = w.vs_initial_fmp /\ code_layout_valid w /\
  LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) /\
  fmp_variant_room (SOME fmp) (stage 56) w ==>
  ?v.
    raw_variant fmp v w /\
    !D. dead_wf D /\ o1_static_inv D (stage 37) v /\
        (w.vs_call_ctx.cc_static ==>
         !fuel u. run_context fuel (stage 37) v <> Abort ExHalt_abort u) ==>
        ctx_sim_fuel I D (stage 37) (stage 56) v w /\
        (!fuel u.
           run_context fuel (stage 37) v = Abort Revert_abort u ==>
           ?u'. run_context fuel (stage 56) w = Abort Revert_abort u' /\
                u'.vs_returndata = u.vs_returndata) /\
        ((!eom. max_live_eom (stage 56) = SOME eom ==>
            w2n w.vs_initial_fmp = 0 \/ eom < w2n w.vs_initial_fmp) ==>
         o1_lowered_inv (stage 56) w)
Proof
  cheat
QED
