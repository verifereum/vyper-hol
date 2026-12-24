(*
 * Scratch statement: o2_schedule_stages with the supply fact at every step.
 * The landed theorem is this one without the ir_supply_inst_ok sk conjunct.
 *)
Theory o2ScheduleSupplyScratch
Ancestors
  o2ScheduleDecomp o2ScheduleDataStages o2DataLabelRefs o2PassDataRefs
  o2PassContract o1PassContract o1ScheduleDecompHelpers fnScheduleRowContract
  fnScheduleContextShape unitShapeDefs unitLabelMap irSupply
  venomFnScheduleRunner venomPipelineRunner venomPassDispatcher
  venomCompilerWf venomInst venomWf list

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
  cheat
QED
