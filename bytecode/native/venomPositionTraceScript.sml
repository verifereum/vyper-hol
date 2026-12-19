Theory venomPositionTrace
Ancestors
  venomPipelineRunner venomCompilerTypes venomPassSchedule venomPassDispatcher venomInst

Definition trace_venom_unit_def:
  trace_venom_unit (position : num) (unit : compilation_unit) = unit
End

Definition trace_venom_function_def:
  trace_venom_function (func : ir_function) = func
End

Definition trace_configured_fn_pass_def:
  trace_configured_fn_pass rpolicy pass unit supply func =
    case execute_configured_fn_pass rpolicy pass unit supply func of
      NONE => NONE
    | SOME out =>
        SOME (out with fpo_function :=
          trace_venom_function out.fpo_function)
End

Definition trace_pipeline_stage_def:
  trace_pipeline_stage rpolicy stage unit supply =
    case stage of
      PS_DiscardAnalyses => SOME (unit,supply)
    | PS_InlineFunctions threshold => run_pipeline_stage rpolicy stage unit supply
    | PS_MapFunctions passes =>
        let (input, position) =
          case MAP fn_pass_tag passes of
            [VP_SimplifyCFG] => (trace_venom_unit 0 unit, 1)
          | [VP_DretDesugar] => (unit, 2)
          | _ => (unit, 0)
        in
          case run_mapped_functions rpolicy passes input supply of
            NONE => NONE
          | SOME (out,supply') =>
              SOME ((if position = 0 then out
                     else trace_venom_unit position out),supply')
End

Definition trace_callee_first_def:
  trace_callee_first rpolicy passes frozen_names unit supply =
    case run_named_fn_schedules trace_configured_fn_pass rpolicy passes
           frozen_names (trace_venom_unit 3 unit) supply of
      NONE => NONE
    | SOME (out,supply') => SOME (trace_venom_unit 12 out,supply')
End
