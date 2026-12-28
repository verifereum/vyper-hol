(*
 * Scratch statements: o2_schedule_stages with the supply fact and with what
 * each step observes, and the step clause of positions 37 to 55 that both
 * whole-context stages take.  The landed theorem is o2_schedule_stages_supply
 * without the ir_supply_inst_ok sk and observed_steps conjuncts.
 *)
Theory o2ScheduleSupplyScratch
Ancestors
  o2ScheduleDecomp o2ScheduleDataStages o2DataLabelRefs o2PassDataRefs
  o2PassContract o1PassContract o1ScheduleDecompHelpers fnScheduleRowContract
  fnScheduleContextShape unitShapeDefs unitLabelMap irSupply
  venomFnScheduleRunner venomPipelineRunner venomPassDispatcher
  venomCompilerWf venomInst venomWf fcgDefs o1PartialSchedule
  o2FmpLoweringHandoffDefs o2FnRowCheck list

(* One witness for each step of the walk: its supply, and the unit it
   observes, which has the stage's entry and names and shows every function
   scheduled earlier in its final form.  chain_facts_at gives the last three
   from the schedule's own chains. *)
Definition observed_steps_def:
  observed_steps rp passes names stage <=>
    !k i.
      k < LENGTH passes /\ i < LENGTH (stage k).ctx_functions ==>
      ?observed s out.
        fn_pass_step rp (EL k passes) observed s
          (EL i (stage k).ctx_functions) out /\
        out.fpo_function = EL i (stage (SUC k)).ctx_functions /\
        ir_supply_inst_ok s /\
        observed.cu_context.ctx_entry = (stage k).ctx_entry /\
        ctx_fn_names observed.cu_context = ctx_fn_names (stage k) /\
        !nm. list_precedes nm (EL i (stage k).ctx_functions).fn_name names ==>
             lookup_function nm observed.cu_context.ctx_functions =
             lookup_function nm (stage (LENGTH passes)).ctx_functions
End

(* The step clause of positions 37 to 55, with FmpLowering's view of its
   callees at 37.  Both whole-context stages take this one text. *)
Definition o2_stretch_steps_def:
  o2_stretch_steps rp stage <=>
    !k i.
      37 <= k /\ k < 56 /\ i < LENGTH (stage k).ctx_functions ==>
      ?observed s out.
        fn_pass_step rp (EL k o2_fn_passes) observed s
          (EL i (stage k).ctx_functions) out /\
        out.fpo_function = EL i (stage (SUC k)).ctx_functions /\
        ir_supply_inst_ok s /\
        observed.cu_context.ctx_entry = (stage k).ctx_entry /\
        ctx_fn_names observed.cu_context = ctx_fn_names (stage k) /\
        (k = 37 ==>
         fmp_lowering_view (stage 56) (EL i (stage 37).ctx_functions) observed)
End

Theorem o2_schedule_stages_supply:
  rows_step_contracts_from_with_shape ShapeO2 R rp 0 passes /\
  EVERY (pass_data_refs_ok rp) passes /\
  EVERY (R 0) u.cu_context.ctx_functions /\
  run_named_fn_schedules execute_configured_fn_pass rp passes names u s =
    SOME (u',s') /\
  o1_ctx_shape_at ShapeO2 u.cu_context /\
  unit_labels_wf u /\ unit_data_refs_ok u /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  ir_supply_inst_ok s ==>
  unit_labels_wf u' /\ unit_data_refs_ok u' /\ ir_supply_inst_ok s' /\
  ?stage relss.
    observed_steps rp passes names stage /\
    stage 0 = u.cu_context /\ stage (LENGTH passes) = u'.cu_context /\
    u'.cu_data_segment =
      (apply_unit_data_relabels
         (FLAT (GENLIST (FLAT o relss) (LENGTH passes))) u).cu_data_segment /\
    (!k. k <= LENGTH passes ==>
      o1_ctx_shape_at ShapeO2 (stage k) /\
      (stage k).ctx_entry = u.cu_context.ctx_entry /\
      (stage k).ctx_global_reserved = u.cu_context.ctx_global_reserved /\
      ctx_fn_names (stage k) = ctx_fn_names u.cu_context /\
      EVERY (R k) (stage k).ctx_functions /\
      unit_labels_wf
        (u with <| cu_context := stage k;
                   cu_data_segment := (apply_unit_data_relabels
                     (FLAT (GENLIST (FLAT o relss) k)) u).cu_data_segment |>) /\
      unit_data_refs_ok
        (u with <| cu_context := stage k;
                   cu_data_segment := (apply_unit_data_relabels
                     (FLAT (GENLIST (FLAT o relss) k)) u).cu_data_segment |>)) /\
    (!k. k < LENGTH passes ==>
      LENGTH (relss k) = LENGTH (stage k).ctx_functions /\
      (!i. i < LENGTH (stage k).ctx_functions ==>
         ?obs sk out resolved.
           fn_pass_step rp (EL k passes) obs sk
             (EL i (stage k).ctx_functions) out /\
           ir_supply_inst_ok sk /\
           out.fpo_function = EL i (stage (SUC k)).ctx_functions /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL i (relss k) = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL i (stage k).ctx_functions)) /\
                      (MEM (SND e) (fn_labels (EL i (stage k).ctx_functions)) \/
                       MEM (SND e) (fn_labels (EL i (stage (SUC k)).ctx_functions))))
             (EL i (relss k))) /\
      ctx_pass_stage rp (EL k passes) any_view (stage k) (stage (SUC k)) /\
      (callee_first names u.cu_context.ctx_functions ==>
       ctx_pass_stage rp (EL k passes)
         (walk_view_at ShapeO2 R rp (SUC k) (DROP (SUC k) passes))
         (stage k) (stage (SUC k))))
Proof
  strip_tac >> drule_all o2_schedule_stages >>
  disch_then strip_assume_tac >> simp[] >>
  qexistsl_tac [`stage`,`relss`] >> simp[observed_steps_def] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!k. k < LENGTH passes ==> _ /\ _` (drule_then strip_assume_tac) >>
      qpat_assum `!i. _ ==> ?obs sk out resolved. _` (drule_then strip_assume_tac) >>
      qexistsl_tac [`obs`,`sk`,`out`] >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!k. k <= LENGTH passes ==> _ /\ _` (drule_then strip_assume_tac) >>
      Cases_on `u` >> fs[]) >>
  qx_gen_tac `k` >> strip_tac >>
  qpat_assum `!k. k < LENGTH passes ==> _ /\ _` (drule_then strip_assume_tac) >>
  simp[] >> qx_gen_tac `i` >> strip_tac >>
  qpat_assum `!i. _ ==> ?obs sk out resolved. _` (drule_then strip_assume_tac) >>
  qexistsl_tac [`obs`,`sk`,`out`,`resolved`] >> simp[]
QED

(* The clause from the schedule's own stage.  A callee is observed finished,
   at 60, and its last four passes start from its function at 56: the view by
   fmp_lowering_view_from_finished (o2StretchContextFitScratch).  The premises
   are conclusions of o2_schedule_stages_supply at o2_fn_passes, but
   callee_first and the signatures, which are row and call-graph facts at 37. *)
Theorem o2_stretch_steps_from_schedule:
  observed_steps rp o2_fn_passes names stage /\
  callee_first names (stage 37).ctx_functions /\
  (!k. 37 <= k /\ k <= 60 ==>
     o1_ctx_shape_at ShapeO2 (stage k) /\
     (stage k).ctx_entry = (stage 37).ctx_entry /\
     ctx_fn_names (stage k) = ctx_fn_names (stage 37) /\
     EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions) /\
  EVERY (\fn. fn.fn_fmp_signature = NONE) (stage 37).ctx_functions ==>
  o2_stretch_steps rp stage
Proof
  cheat
QED

(* The count and arity parts of the callee line of
   fmp_lowering_view_from_finished: a function at the last stage against its
   form at stage 56.  stage is the schedule's own, read off
   o2_schedule_stages_supply. *)
Theorem fmp_view_callee_line_from_schedule:
  rows_step_contracts_from_with_shape ShapeO2 o2_fn_row_no_djmp rp 0
    o2_fn_passes /\
  EVERY (pass_data_refs_ok rp) o2_fn_passes /\
  ALL_DISTINCT names /\
  observed_steps rp o2_fn_passes names stage /\
  (!k. k <= LENGTH o2_fn_passes ==>
     o1_ctx_shape_at ShapeO2 (stage k) /\
     ctx_fn_names (stage k) = ctx_fn_names (stage 0) /\
     EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions) /\
  EVERY (\fn. (stage 0).ctx_entry <> SOME fn.fn_name ==>
              IS_SOME fn.fn_call_abi.ica_user_return_count)
    (stage 0).ctx_functions ==>
  !nm h' h.
    lookup_function nm (stage 56).ctx_functions = SOME h' /\
    lookup_function nm (stage (LENGTH o2_fn_passes)).ctx_functions = SOME h ==>
    LENGTH (fn_user_param_insts h) = LENGTH (fn_user_param_insts h') /\
    ((stage 0).ctx_entry <> SOME nm ==>
     !sig. h'.fn_fmp_signature = SOME sig ==>
           fmp_expected_user_return_arity sig h =
             fmp_expected_user_return_arity sig h')
Proof
  cheat
QED
