(*
 * Scratch statements: what the whole-context stage at 37 to 56 needs beside
 * the stretch stage, to apply it and to use its conclusion.
 * Statements only, each proof is `cheat`.
 *)
Theory o2StretchContextFitScratch
Ancestors
  o2FmpLoweringHandoffDefs o2MiddleStretchDefs o2LateRow o2DynRootsDefs
  o2FnRowCheck o1PassContract o2PassContract o1PassLift o2UnitShapeDefs
  unitShapeDefs unitTransformDefs ptrStaticDiscipline ptrDiscipline
  pointerConfinedDefs callLayoutDefs fmpWfDefs dftRunRel
  venomFnScheduleRunner venomPassSchedule venomPassDispatcher venomWf
  gasEventPadding gasEvents gasCount passSimulationDefs
  venomExecSemantics venomInst venomState pred_set finite_map list

(* ===== Labels in the mixed context ===== *)

(* stretch_ctx takes each function from position p or from 56. *)
Theorem ctx_labels_bound_stretch_ctx:
  ctx_labels_bound (all_at C form p) L /\
  ctx_labels_bound (all_at C form 56) L /\
  MEM g (ctx_fn_names C) ==>
  ctx_labels_bound (stretch_ctx C form p g) L
Proof
  cheat
QED

(* The stretch stage's `sections`: one section for each label read. *)
Theorem stretch_label_sections:
  (!p. 38 <= p /\ p <= 56 ==> ctx_labels_bound (all_at C form p) L0) ==>
  ?sections : data_section list.
    (!ds. MEM ds sections ==> ds.ds_label IN FDOM L0) /\
    !p g (L : string |-> bytes32).
      38 <= p /\ p < 56 /\ MEM g (ctx_fn_names C) /\
      (!ds. MEM ds sections ==> ds.ds_label IN FDOM L) ==>
      ctx_labels_bound (stretch_ctx C form p g) L
Proof
  cheat
QED

(* ===== The late pointer row at 38 ===== *)

(* The four clauses of fmp_lower_late_ptr_row. *)
Theorem fn_static_ptr_ok_late_clauses:
  fn_static_ptr_ok P fn ==>
  affine_pointer_ops fn (ptr_roots P fn) /\
  non_mem_addr_ok fn (ptr_roots P fn) /\
  non_ptr_store_ok fn (ptr_roots P fn) /\
  (!inst v. MEM inst (fn_insts fn) /\ inst.inst_opcode = DALLOCA /\
            MEM (Var v) inst.inst_operands ==> v NOTIN fn_pv P fn)
Proof
  cheat
QED

Theorem static_inv_late_ptr_row:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) view X X' /\
  o1_static_inv D X v ==>
  o2_late_ptr_row X'
Proof
  cheat
QED

(* ===== FMP signatures, 38 to 56 ===== *)

Theorem stretch_signature_constant:
  (!p. 39 <= p /\ p <= 55 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  !p. 38 <= p /\ p <= 55 ==>
      (form p g).fn_fmp_signature = (form 55 g).fn_fmp_signature
Proof
  cheat
QED

Theorem stretch_signature_nonpublishing:
  (!k. MEM k (ctx_fn_names C) ==>
     (form 37 k).fn_name = k /\ (form 38 k).fn_name = k) /\
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) view
    (all_at C form 37) (all_at C form 38) /\
  fmp_free_ctx (all_at C form 37) /\
  MEM g (ctx_fn_names C) /\
  (!p. 39 <= p /\ p <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  ?sig. (form 56 g).fn_fmp_signature = SOME sig /\ ~sig.fms_publishes
Proof
  cheat
QED

(* The context entry has no FMP parameter: fmp_stretch_entry asks it of the
   target when no frame is saved. *)
Theorem stretch_entry_no_fmp_param:
  (form 37 g).fn_fmp_signature = NONE /\ pre_fmp_syntax_ok (form 37 g) /\
  entry_fn_no_params (form 38 g) /\
  (!p. 38 <= p /\ p <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) ==>
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) (form 56 g)
Proof
  cheat
QED

(* ===== The user PARAM count, 37 to 56 ===== *)

Theorem stretch_user_param_count:
  (!p. 38 <= p /\ p <= 56 ==>
     ?observed sp out.
       fn_pass_step rpolicy (EL (p - 1) o2_fn_passes) observed sp
         (form (p - 1) g) out /\
       out.fpo_function = form p g) /\
  (!p. 37 <= p /\ p < 56 ==>
     o1_fn_shape_at ShapeO2 (all_at C form p) (form p g) /\
     o2_fn_row_djmp_inv p (form p g)) ==>
  LENGTH (fn_user_param_insts (form 56 g)) =
    LENGTH (fn_user_param_insts (form 37 g))
Proof
  cheat
QED

(* ===== The view at 56 ===== *)

(* fn calls functions that it observes finished, at 60.  X' is the context at
   56, and each callee's last four passes start from its function there. *)
Theorem fmp_lowering_view_from_finished:
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fn out /\
  fn.fn_fmp_signature = NONE /\
  observed.cu_context.ctx_entry = X'.ctx_entry /\
  (!nm h'.
     MEM nm (fn_invoke_targets fn) /\
     lookup_function nm X'.ctx_functions = SOME h' ==>
     ?h. lookup_function nm observed.cu_context.ctx_functions = SOME h /\
         fn_steps_from
           (\m f. o1_fn_shape_at ShapeO2 (stage m) f /\ o2_fn_row_no_djmp m f)
           rpolicy 56 (DROP 56 o2_fn_passes) h' h) ==>
  fmp_lowering_view X' fn observed
Proof
  cheat
QED

(* ===== The input of the stretch root at 37 ===== *)

(* Row 37 has wf_ssa, and phi_edge_uses_wf inside it covers every edge. *)
Theorem o2_fn_row_37_reach_cover:
  o2_fn_row 37 fn /\ wf_function fn ==>
  fn_defs_reach_uses fn /\ fn_phis_cover_preds fn
Proof
  cheat
QED

Theorem o2_fn_row_37_stage_input:
  o1_ctx_shape_at ShapeO2 X /\ EVERY (o2_fn_row 37) X.ctx_functions /\
  callee_first names X.ctx_functions /\ o1_static_inv D X v ==>
  fmp_stage_input D X v
Proof
  cheat
QED

(* ===== From the functions to the whole context ===== *)

(* One source state v for every D, its gas readings chosen by o2_gas_fill.
   At a non-static entry static_run_cond is empty, so this serves both
   context statements.  Everything but their last conjunct. *)
Theorem fmp_stretch_fn_rel_ctx:
  o1_ctx_shape_at ShapeO2 X /\ o1_ctx_shape_at ShapeO2 X' /\
  X'.ctx_entry = X.ctx_entry /\ max_live_eom X' = max_live_eom X /\
  EVERY (o2_fn_row 37) X.ctx_functions /\
  callee_first names X.ctx_functions /\
  X.ctx_entry = SOME name /\
  lookup_function name X.ctx_functions = SOME g /\
  lookup_function name X'.ctx_functions = SOME g' /\
  fn_entry_label g = SOME lbl /\
  ~fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' /\
  o1_initial_state_ok w /\ w.vs_fmp = w.vs_initial_fmp /\
  code_layout_valid w /\ fmp_variant_room (SOME fmp) X' w /\
  (!eom. max_live_eom X = SOME eom ==>
         fmp_stretch_fn_rel del X X' w fmp eom g g') ==>
  ?v.
    raw_variant fmp v w /\
    (!fuel.
       gas_event_pad del
         (gas_events_blocks fuel X g
            (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
         v.vs_gas_readings w.vs_gas_readings) /\
    !D. dead_wf D /\ o1_static_inv D X v /\ static_run_cond X v ==>
        ctx_sim_fuel I D X X' v w /\
        (!fuel u.
           run_context fuel X v = Abort Revert_abort u ==>
           ?u'. run_context fuel X' w = Abort Revert_abort u' /\
                u'.vs_returndata = u.vs_returndata)
Proof
  cheat
QED

(* The last conjunct.  fmp_stretch_fn_rel relates results only and says
   nothing of the memory accesses at 56, so this needs its own walk.  v is
   the state fmp_stretch_fn_rel_ctx returns. *)
Theorem o2_stretch_lowered_inv:
  (!k. 37 <= k /\ k < 56 ==>
     ctx_pass_stage rpolicy (EL k o2_fn_passes)
       (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
          (DROP (SUC k) o2_fn_passes)) (all_at C form k) (all_at C form (SUC k))) /\
  (!k. 37 <= k /\ k <= 56 ==>
     o1_ctx_shape_at ShapeO2 (all_at C form k) /\
     EVERY (o2_fn_row_no_djmp k) (all_at C form k).ctx_functions /\
     ctx_labels_bound (all_at C form k) w.vs_labels) /\
  callee_first names (all_at C form 37).ctx_functions /\
  o1_initial_state_ok w /\ w.vs_fmp = w.vs_initial_fmp /\ code_layout_valid w /\
  LENGTH w.vs_call_ctx.cc_calldata < dimword (:256) /\
  fmp_variant_room (SOME fmp) (all_at C form 56) w /\
  C.ctx_entry = SOME name /\ fn_entry_label (form 37 name) = SOME lbl /\
  raw_variant fmp v w /\
  (!fuel.
     gas_event_pad
       (\e. ?p. MEM p [45; 50; 55] /\
                ~?i. MEM i (fn_insts (form p (FST e))) /\ i.inst_id = SND e)
       (gas_events_blocks fuel (all_at C form 37) (form 37 name)
          (v with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>))
       v.vs_gas_readings w.vs_gas_readings) /\
  dead_wf D /\ o1_static_inv D (all_at C form 37) v /\
  static_run_cond (all_at C form 37) v /\
  (!eom. max_live_eom (all_at C form 56) = SOME eom ==>
         w2n w.vs_initial_fmp = 0 \/ eom < w2n w.vs_initial_fmp) ==>
  o1_lowered_inv (all_at C form 56) w
Proof
  cheat
QED
