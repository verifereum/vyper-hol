(*
 * Scratch statements for the first O2 result's staging by step tests.
 * STATED, NOT PROVED: every Theorem here ends in `cheat`.
 *
 * The compiler definition is unchanged.  The first top gets one premise for
 * all step tests: the O2 pipeline run with a guarded step runner also succeeds
 * (o2IdleFwdTop).  That runner fails where one of the two copy forwarding
 * passes changes its function, and where the function Mem2Var is given fails
 * the check of Mem2Var's two text premises (mem2varCheck).  The definitions
 * below named `_with` are the landed ones with the step runner as a parameter.
 *)
Theory o2IdleFwdTexts
Ancestors
  o2CompileEntry o2PolicySpec o2NoFwdList
  venomPipelineDriver venomPipelineRunner venomFnScheduleRunner
  venomPassDispatcher venomPassSchedule venomCompilerTypes venomPolicyTypes
  irSupply mem2varDefs mem2varCheck internalReturnCopyFwdDefs[qualified]
  readonlyInvokeCopyFwdDefs[qualified] readonlyMemoryArgsDefs[qualified]

(* ===== 1. The guarded step runner ===== *)

(* The ordinary step, failing when a copy forwarding pass returns a function
   record other than its input, and when Mem2Var's input fails either check. *)
Definition idle_fwd_runner_def:
  idle_fwd_runner rpolicy pass observed s fn =
    case execute_configured_fn_pass rpolicy pass observed s fn of
      NONE => NONE
    | SOME out =>
        if MEM (fn_pass_tag pass)
             [VP_InternalReturnCopyForwarding;
              VP_ReadonlyInvokeArgCopyForwarding] /\
           out.fpo_function <> fn \/
           fn_pass_tag pass = VP_Mem2Var /\
           ~(m2v_promotable_wf_check fn /\ m2v_return_size_check fn)
        then NONE
        else SOME out
End

(* ===== 2. The pipeline runners with the step runner as a parameter ===== *)

Definition run_mapped_functions_with_def:
  run_mapped_functions_with runner rpolicy passes unit supply =
    run_named_fn_schedules runner rpolicy passes
      (ctx_fn_names unit.cu_context) unit supply
End

Definition run_pipeline_stage_with_def:
  run_pipeline_stage_with runner rpolicy (PS_MapFunctions passes) unit supply =
    run_mapped_functions_with runner rpolicy passes unit supply /\
  run_pipeline_stage_with runner rpolicy (PS_InlineFunctions threshold)
    unit supply =
    run_pipeline_stage rpolicy (PS_InlineFunctions threshold) unit supply /\
  run_pipeline_stage_with runner rpolicy PS_DiscardAnalyses unit supply =
    run_pipeline_stage rpolicy PS_DiscardAnalyses unit supply
End

Definition run_pipeline_stages_with_def:
  run_pipeline_stages_with runner rpolicy [] unit supply =
    SOME (unit,supply) /\
  run_pipeline_stages_with runner rpolicy (stage::stages) unit supply =
    case run_pipeline_stage_with runner rpolicy stage unit supply of
      NONE => NONE
    | SOME (unit1,supply1) =>
        run_pipeline_stages_with runner rpolicy stages unit1 supply1
End

Definition run_callee_first_with_def:
  run_callee_first_with runner rpolicy passes frozen_names unit supply =
    run_named_fn_schedules runner rpolicy passes frozen_names unit supply
End

(* The body of run_venom_pipeline_def, word for word but for the runner. *)
Definition run_venom_pipeline_with_def:
  run_venom_pipeline_with runner mem_ok calling_ok post_ok rpolicy spec unit =
    if ~pipeline_spec_wf rpolicy spec then NONE
    else if ~unit_wf unit then NONE
    else if ~raw_static_inputs_wf unit.cu_context then NONE
    else if ~mem_ok unit.cu_context then NONE
    else if ~calling_ok unit.cu_context then NONE
    else
      case run_pipeline_stages_with runner rpolicy spec.ps_pre_walk_stages unit
             (init_ir_supply unit) of
        NONE => NONE
      | SOME (pre_unit,pre_supply) =>
          let frozen_fcg = fcg_analyze pre_unit.cu_context;
              walk_unit =
                if spec.ps_prune_unreachable then
                  prune_unit_fcg_unreachable pre_unit frozen_fcg
                else pre_unit
          in
            if spec.ps_require_acyclic_calls /\
               ~reachable_fcg_acyclic pre_unit.cu_context frozen_fcg
            then NONE
            else
              case pre_unit.cu_context.ctx_entry of
                NONE => NONE
              | SOME entry =>
                  case run_callee_first_with runner rpolicy spec.ps_fn_passes
                         (fcg_postorder frozen_fcg entry)
                         walk_unit pre_supply of
                    NONE => NONE
                  | SOME (walked_unit,walked_supply) =>
                      case run_pipeline_stages_with runner rpolicy
                             spec.ps_post_walk_stages
                             walked_unit walked_supply of
                        NONE => NONE
                      | SOME (final_unit,final_supply) =>
                          if unit_wf final_unit /\
                             unit_labels_wf final_unit /\
                             context_target_safe rpolicy.rpol_target
                               final_unit.cu_context /\
                             concretized_static_layouts_wf
                               final_unit.cu_context /\
                             fmp_lowered_context_wf final_unit.cu_context /\
                             mem_ok final_unit.cu_context /\
                             calling_ok final_unit.cu_context /\
                             post_ok final_unit.cu_context /\
                             reachable_fcg_acyclic final_unit.cu_context
                               (fcg_analyze final_unit.cu_context) /\
                             codegen_ready final_unit.cu_context
                          then SOME <|po_unit := final_unit;
                                      po_final_assembly :=
                                        spec.ps_final_assembly|>
                          else NONE
End

(* The body of o2_unit_pipeline_def, word for word but for the runner. *)
Definition o2_unit_pipeline_with_def:
  o2_unit_pipeline_with runner rpolicy unit =
    if ~o2_unit_inst_count_check unit then NONE
    else if ~o2_fmp_room_check (2 ** 128) (unit_alloca_budget unit.cu_context)
          unit.cu_context
    then NONE
    else
      case run_pipeline_stages_with runner rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
             (init_ir_supply unit) of
        NONE => NONE
      | SOME (pre,pre_supply) =>
          if o2_fmp_room_check o2_dynamic_fmp_reserve
               (unit_alloca_budget (reachable_ctx pre.cu_context))
               pre.cu_context
          then run_venom_pipeline_with runner (K T) (K T) (K T) rpolicy o2_pipeline_spec unit
          else NONE
End

(* The landed definitions are the instances at the ordinary step runner. *)

Theorem run_mapped_functions_with_ordinary:
  run_mapped_functions_with execute_configured_fn_pass = run_mapped_functions
Proof
  cheat
QED

Theorem run_pipeline_stage_with_ordinary:
  run_pipeline_stage_with execute_configured_fn_pass = run_pipeline_stage
Proof
  cheat
QED

Theorem run_pipeline_stages_with_ordinary:
  run_pipeline_stages_with execute_configured_fn_pass = run_pipeline_stages
Proof
  cheat
QED

Theorem run_callee_first_with_ordinary:
  run_callee_first_with execute_configured_fn_pass = run_callee_first
Proof
  cheat
QED

Theorem run_venom_pipeline_with_ordinary:
  run_venom_pipeline_with execute_configured_fn_pass = run_venom_pipeline
Proof
  cheat
QED

Theorem o2_unit_pipeline_with_ordinary:
  o2_unit_pipeline_with execute_configured_fn_pass = o2_unit_pipeline
Proof
  cheat
QED

(* ===== 3. Guarded success gives the same ordinary run ===== *)

(* A guarded step that succeeds is the ordinary step, a forwarding pass there
   returned its input, and Mem2Var's input passed both checks. *)
Theorem idle_fwd_runner_some:
  !rpolicy pass observed s fn out.
    idle_fwd_runner rpolicy pass observed s fn = SOME out <=>
    execute_configured_fn_pass rpolicy pass observed s fn = SOME out /\
    (MEM (fn_pass_tag pass)
       [VP_InternalReturnCopyForwarding;
        VP_ReadonlyInvokeArgCopyForwarding] ==>
     out.fpo_function = fn) /\
    (fn_pass_tag pass = VP_Mem2Var ==>
     m2v_promotable_wf_check fn /\ m2v_return_size_check fn)
Proof
  cheat
QED

(* If every successful step of one runner is the same step of another, so is
   every successful schedule. *)
Theorem run_named_fn_schedules_runner_mono:
  !runner runner' rpolicy passes names unit supply res.
    (!pass observed s fn out.
       runner rpolicy pass observed s fn = SOME out ==>
       runner' rpolicy pass observed s fn = SOME out) /\
    run_named_fn_schedules runner rpolicy passes names unit supply =
      SOME res ==>
    run_named_fn_schedules runner' rpolicy passes names unit supply = SOME res
Proof
  cheat
QED

Theorem run_pipeline_stages_idle_fwd_same:
  !rpolicy stages unit supply res.
    run_pipeline_stages_with idle_fwd_runner rpolicy stages unit supply =
      SOME res ==>
    run_pipeline_stages rpolicy stages unit supply = SOME res
Proof
  cheat
QED

Theorem run_venom_pipeline_idle_fwd_same:
  !mem_ok calling_ok post_ok rpolicy spec unit out.
    run_venom_pipeline_with idle_fwd_runner mem_ok calling_ok post_ok rpolicy
      spec unit = SOME out ==>
    run_venom_pipeline mem_ok calling_ok post_ok rpolicy spec unit = SOME out
Proof
  cheat
QED

Theorem o2_unit_pipeline_idle_fwd_same:
  !rpolicy unit out.
    o2_unit_pipeline_with idle_fwd_runner rpolicy unit = SOME out ==>
    o2_unit_pipeline rpolicy unit = SOME out
Proof
  cheat
QED

(* ===== The premise's first consequence, before the per-function list ===== *)

(* What the premise gives before the per-function list: the first SimplifyCFG
   stage succeeds, every function it outputs is a fixed point of both
   transforms at that output context, and the forwarding stage returns its
   input unit and supply. *)
Theorem o2_idle_fwd_pre_list:
  !rpolicy unit.
    IS_SOME (o2_unit_pipeline_with idle_fwd_runner rpolicy unit) ==>
    ?scfg supply.
      run_pipeline_stage rpolicy (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
        unit (init_ir_supply unit) = SOME (scfg, supply) /\
      (!fn.
         MEM fn scfg.cu_context.ctx_functions ==>
         internalReturnCopyFwdDefs$ircf_transform_function
           (readonlyMemoryArgsDefs$icf_fn_meta_of scfg.cu_context)
           scfg.cu_context.ctx_functions
           (readonlyMemoryArgsDefs$readonly_mem_analyze scfg.cu_context) fn =
           fn /\
         readonlyInvokeCopyFwdDefs$ricf_transform_function
           (readonlyMemoryArgsDefs$icf_fn_meta_of scfg.cu_context)
           scfg.cu_context.ctx_functions
           (readonlyMemoryArgsDefs$readonly_mem_analyze scfg.cu_context) fn =
           fn) /\
      run_pipeline_stage rpolicy
        (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                          CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
        scfg supply = SOME (scfg, supply)
Proof
  cheat
QED

(* The inliner's first statements take this equation as a premise, in these
   units: u1 leaves the pre-walk's SimplifyCFG stage and u2 its forwarding
   stage.  Success of the guarded pre-walk run gives it, so no top asks it. *)
Theorem o2_idle_fwd_pre_walk_context:
  !rp unit u1 s1 u2 s2.
    IS_SOME (run_pipeline_stages_with idle_fwd_runner rp
               o2_pipeline_spec.ps_pre_walk_stages unit
               (init_ir_supply unit)) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      u1 s1 = SOME (u2,s2) ==>
    u2.cu_context = u1.cu_context
Proof
  cheat
QED

(* ===== The driver's walk, guarded, over the full list ===== *)

(* The run premise of the schedule theorems in either form that carries the
   step tests (o2StepRunnerSchedule, o2StepFactSchedule). *)
Theorem run_venom_pipeline_idle_fwd_walk:
  !mem_ok calling_ok post_ok rpolicy unit out.
    run_venom_pipeline_with idle_fwd_runner mem_ok calling_ok post_ok rpolicy
      o2_pipeline_spec unit = SOME out ==>
    ?pre supply entry supply'.
      run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
        (init_ir_supply unit) = SOME (pre,supply) /\
      pre.cu_context.ctx_entry = SOME entry /\
      run_named_fn_schedules idle_fwd_runner rpolicy o2_fn_passes
        (fcg_postorder (fcg_analyze pre.cu_context) entry)
        (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) supply =
        SOME (out.po_unit,supply')
Proof
  cheat
QED

(* ===== The list without the two passes (paused) ===== *)

(* A guarded schedule that succeeds is the ordinary schedule of the list with
   the two forwarding passes left out: at each of them the step returns its
   function and supply and an empty label map. *)
Theorem run_named_fn_schedules_idle_fwd_dropped:
  !rpolicy names unit supply res.
    run_named_fn_schedules idle_fwd_runner rpolicy o2_fn_passes names unit
      supply = SOME res ==>
    run_named_fn_schedules execute_configured_fn_pass rpolicy
      o2_fn_passes_no_fwd names unit supply = SOME res
Proof
  cheat
QED

(* Guarded success of the driver: its walk is an ordinary schedule run of the
   shorter list from the pruned pre-walk output to the driver's output.  This
   is the run premise of o2_schedule_stages at that list. *)
Theorem run_venom_pipeline_idle_fwd_schedule:
  !mem_ok calling_ok post_ok rpolicy unit out.
    run_venom_pipeline_with idle_fwd_runner mem_ok calling_ok post_ok rpolicy
      o2_pipeline_spec unit = SOME out ==>
    ?pre supply entry supply'.
      run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
        (init_ir_supply unit) = SOME (pre,supply) /\
      pre.cu_context.ctx_entry = SOME entry /\
      run_named_fn_schedules execute_configured_fn_pass rpolicy
        o2_fn_passes_no_fwd (fcg_postorder (fcg_analyze pre.cu_context) entry)
        (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) supply =
        SOME (out.po_unit,supply')
Proof
  cheat
QED
