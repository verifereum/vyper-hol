(*
 * Scratch statements: the two parts of ru_tail_stage (o2TailStagesScratch),
 * RemoveUnusedVariables at position 57 of the O2 walk, form 56 to form 57.
 * STATED, NOT PROVED.  Both take ru_tail_stage's premises as they stand.
 *)
Theory o2RuTailLeavesScratch
Ancestors
  o2FnRowCheck o2PassContract o1PassContract gasEventPadding gasEvents
  venomPassSchedule venomPipelineRunner venomExecSemantics venomWf venomInst
  venomState unitMemInv dftRunRel passSimulationDefs list

(* A GAS event of C whose instruction C' no longer has. *)
val removed = ``\e. ~?fn i. MEM fn C'.ctx_functions /\ fn.fn_name = FST e /\
                            MEM i (fn_insts fn) /\ i.inst_id = SND e``;

val premises = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_RemoveUnusedVariables) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_no_djmp 56) C.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ gas_variant vs w /\
  (!name fn lbl fuel.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     gas_event_pad ^removed
       (gas_events_blocks fuel C fn
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>))
       vs.vs_gas_readings w.vs_gas_readings)``;

(* The runs.  Reads ru_keep_sim_padding, for the variant that keeps ALLOCA.
   C' is that variant's context by ru45_actual_pass at each function, row 56
   having no ALLOCA; the padding is the variant's by o2_ru_deleted_bridge,
   widened to this position. *)
Theorem ru_tail_sim_revert:
  ^premises ==>
  ctx_sim_fuel I D C C' vs w /\
  !fuel u. run_context fuel C vs = Abort Revert_abort u ==>
    ?u'. run_context (I fuel) C' w = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata
Proof
  cheat
QED

(* The memory row, as ru_tail_stage asks it. *)
Theorem ru_tail_lowered_inv:
  ^premises ==>
  ctx_labels_bound C vs.vs_labels /\ o1_lowered_inv C vs ==>
  o1_lowered_inv C' w
Proof
  cheat
QED
