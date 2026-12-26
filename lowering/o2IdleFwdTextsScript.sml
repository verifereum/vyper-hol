(*
 * Scratch statements for the first O2 result's staging by step tests.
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
  o2CompileEntry o2PolicySpec
  venomPipelineDriver venomPipelineRunner venomFnScheduleRunner
  venomPassDispatcher venomPassSchedule venomCompilerTypes venomPolicyTypes
  unitLabelMapIdentity venomFnScheduleRunnerProps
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
  simp[FUN_EQ_THM, run_mapped_functions_with_def, run_mapped_functions_def]
QED

Theorem run_pipeline_stage_with_ordinary:
  run_pipeline_stage_with execute_configured_fn_pass = run_pipeline_stage
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Cases >>
  simp[run_pipeline_stage_with_def, run_pipeline_stage_def,
       run_mapped_functions_with_ordinary]
QED

Theorem run_pipeline_stages_with_ordinary:
  run_pipeline_stages_with execute_configured_fn_pass = run_pipeline_stages
Proof
  simp[FUN_EQ_THM] >> gen_tac >> Induct >>
  simp[run_pipeline_stages_with_def, run_pipeline_stages_def,
       run_pipeline_stage_with_ordinary] >>
  rpt gen_tac >> CASE_TAC >> simp[] >> pairarg_tac >> simp[]
QED

Theorem run_callee_first_with_ordinary:
  run_callee_first_with execute_configured_fn_pass = run_callee_first
Proof
  simp[FUN_EQ_THM, run_callee_first_with_def, run_callee_first_def]
QED

Theorem run_venom_pipeline_with_ordinary:
  run_venom_pipeline_with execute_configured_fn_pass = run_venom_pipeline
Proof
  simp[FUN_EQ_THM, run_venom_pipeline_with_def, run_venom_pipeline_def,
       run_pipeline_stages_with_ordinary, run_callee_first_with_ordinary]
QED

Theorem o2_unit_pipeline_with_ordinary:
  o2_unit_pipeline_with execute_configured_fn_pass = o2_unit_pipeline
Proof
  simp[FUN_EQ_THM, o2_unit_pipeline_with_def, o2_unit_pipeline_def,
       run_pipeline_stages_with_ordinary, run_venom_pipeline_with_ordinary]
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
  rpt gen_tac >> simp[Once idle_fwd_runner_def] >> CASE_TAC >> simp[] >>
  metis_tac[]
QED

Theorem guarded_fold_runner_mono[local]:
  !passes unit supply fn labels rels res.
    (!pass obs s g out. runner rp pass obs s g = SOME out ==>
                         runner' rp pass obs s g = SOME out) /\
    run_configured_fn_pass_fold runner rp passes unit supply fn labels rels = SOME res ==>
    run_configured_fn_pass_fold runner' rp passes unit supply fn labels rels = SOME res
Proof
  Induct >- simp[run_configured_fn_pass_fold_def] >>
  simp[Once run_configured_fn_pass_fold_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >>
  simp[Once run_configured_fn_pass_fold_def] >>
  qpat_assum `!p u z g o'. _` (drule_then assume_tac) >>
  simp[] >> first_x_assum irule >> simp[]
QED

Theorem guarded_configured_runner_mono[local]:
  (!pass obs s g out. runner rp pass obs s g = SOME out ==>
                       runner' rp pass obs s g = SOME out) /\
  run_configured_fn_passes runner rp passes name unit supply = SOME res ==>
  run_configured_fn_passes runner' rp passes name unit supply = SOME res
Proof
  simp[run_configured_fn_passes_def, AllCaseEqs()] >>
  strip_tac >> drule_all guarded_fold_runner_mono >> simp[]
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
  ntac 4 gen_tac >> Induct >- simp[run_named_fn_schedules_def] >>
  simp[Once run_named_fn_schedules_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >>
  drule_all guarded_configured_runner_mono >> strip_tac >>
  simp[Once run_named_fn_schedules_def] >> metis_tac[]
QED

Theorem idle_fwd_named_same[local]:
  run_named_fn_schedules idle_fwd_runner rp passes names unit supply = SOME res ==>
  run_named_fn_schedules execute_configured_fn_pass rp passes names unit supply = SOME res
Proof
  strip_tac >> irule run_named_fn_schedules_runner_mono >>
  qexists_tac `idle_fwd_runner` >> simp[idle_fwd_runner_some]
QED

Theorem idle_fwd_stage_same[local]:
  run_pipeline_stage_with idle_fwd_runner rp stage unit supply = SOME res ==>
  run_pipeline_stage rp stage unit supply = SOME res
Proof
  Cases_on `stage` >>
  simp[run_pipeline_stage_with_def, run_pipeline_stage_def,
       run_mapped_functions_with_def, run_mapped_functions_def, idle_fwd_named_same]
QED

Theorem run_pipeline_stages_idle_fwd_same:
  !rpolicy stages unit supply res.
    run_pipeline_stages_with idle_fwd_runner rpolicy stages unit supply =
      SOME res ==>
    run_pipeline_stages rpolicy stages unit supply = SOME res
Proof
  gen_tac >> Induct >- simp[run_pipeline_stages_with_def, run_pipeline_stages_def] >>
  simp[Once run_pipeline_stages_with_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> drule idle_fwd_stage_same >> strip_tac >>
  simp[Once run_pipeline_stages_def] >> first_x_assum irule >> simp[]
QED

Theorem run_venom_pipeline_idle_fwd_same:
  !mem_ok calling_ok post_ok rpolicy spec unit out.
    run_venom_pipeline_with idle_fwd_runner mem_ok calling_ok post_ok rpolicy
      spec unit = SOME out ==>
    run_venom_pipeline mem_ok calling_ok post_ok rpolicy spec unit = SOME out
Proof
  qx_genl_tac [`mem_ok`,`calling_ok`,`post_ok`,`rpolicy`,`spec`,`unit`,`out`] >>
  simp[run_venom_pipeline_with_def, run_callee_first_with_def, AllCaseEqs()] >>
  strip_tac >>
  qpat_assum `run_pipeline_stages_with _ _ spec.ps_pre_walk_stages _ _ = _`
    (mp_tac o MATCH_MP (SPEC_ALL run_pipeline_stages_idle_fwd_same)) >> strip_tac >>
  qpat_assum `run_pipeline_stages_with _ _ spec.ps_post_walk_stages _ _ = _`
    (mp_tac o MATCH_MP (SPEC_ALL run_pipeline_stages_idle_fwd_same)) >> strip_tac >>
  drule idle_fwd_named_same >> strip_tac >>
  simp[run_venom_pipeline_def, run_callee_first_def]
QED

Theorem o2_unit_pipeline_idle_fwd_same:
  !rpolicy unit out.
    o2_unit_pipeline_with idle_fwd_runner rpolicy unit = SOME out ==>
    o2_unit_pipeline rpolicy unit = SOME out
Proof
  rpt gen_tac >> simp[o2_unit_pipeline_with_def, AllCaseEqs()] >>
  strip_tac >> drule run_pipeline_stages_idle_fwd_same >> strip_tac >>
  simp[o2_unit_pipeline_def] >> metis_tac[run_venom_pipeline_idle_fwd_same]
QED

(* ===== The premise's first consequence, before the per-function list ===== *)

Triviality idle_fwd_scfg_same:
  !names unit supply.
    run_named_fn_schedules idle_fwd_runner rp [CFP_Simple VP_SimplifyCFG]
      names unit supply =
    run_named_fn_schedules execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
      names unit supply
Proof
  `!u s f. idle_fwd_runner rp (CFP_Simple VP_SimplifyCFG) u s f =
           execute_configured_fn_pass rp (CFP_Simple VP_SimplifyCFG) u s f` by
    (simp[idle_fwd_runner_def, fn_pass_tag_def] >> rpt gen_tac >> CASE_TAC >> simp[]) >>
  Induct >> simp[run_named_fn_schedules_def, run_configured_fn_passes_def,
                 run_configured_fn_pass_fold_def]
QED

Triviality idle_fwd_named_fixed:
  !names unit s unit' s'.
    run_named_fn_schedules idle_fwd_runner rp
      [CFP_Simple VP_InternalReturnCopyForwarding;
       CFP_Simple VP_ReadonlyInvokeArgCopyForwarding] names unit s = SOME (unit',s') ==>
    run_named_fn_schedules execute_configured_fn_pass rp
      [CFP_Simple VP_InternalReturnCopyForwarding;
       CFP_Simple VP_ReadonlyInvokeArgCopyForwarding] names unit s = SOME (unit,s) /\
    unit' = unit /\ s' = s /\
    !fn. MEM fn unit.cu_context.ctx_functions /\ MEM fn.fn_name names ==>
      internalReturnCopyFwdDefs$ircf_transform_function
        (readonlyMemoryArgsDefs$icf_fn_meta_of unit.cu_context)
        unit.cu_context.ctx_functions
        (readonlyMemoryArgsDefs$readonly_mem_analyze unit.cu_context) fn = fn /\
      readonlyInvokeCopyFwdDefs$ricf_transform_function
        (copyForwardingBlockDefs$icf_pin_block unit.cu_context.ctx_functions)
        (readonlyMemoryArgsDefs$icf_fn_meta_of unit.cu_context)
        unit.cu_context.ctx_functions
        (readonlyMemoryArgsDefs$readonly_mem_analyze unit.cu_context) fn = SOME fn
Proof
  Induct >> simp[run_named_fn_schedules_def, AllCaseEqs()] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_configured_fn_passes _ _ _ _ _ _ = _` mp_tac >>
  simp[run_configured_fn_passes_def, AllCaseEqs()] >> strip_tac >>
  drule lookup_unique_function_FILTER >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  rename1 `lookup_unique_function name _ = SOME fn` >>
  `replace_unique_function name fn unit.cu_context.ctx_functions =
     SOME unit.cu_context.ctx_functions` by
    (simp[replace_unique_function_def] >> irule MAP_eq_self >>
     rw[] >> metis_tac[lookup_unique_function_unique]) >>
  `unit_with_current_fn unit fn = SOME unit` by simp[unit_with_current_fn_def] >>
  fs[run_configured_fn_pass_fold_def, AllCaseEqs(), idle_fwd_runner_some,
     fn_pass_tag_def, execute_configured_fn_pass_def, fn_pass_output_def,
     optionTheory.OPTION_MAP_EQ_SOME,
     unitLabelMapTheory.resolve_label_map_def, unitLabelMapTheory.resolve_label_entries_def] >>
  gvs[unitLabelMapTheory.resolve_label_entries_def] >> rename1 `apply_unit_label_map [] input = SOME relabelled` >>
  drule apply_unit_label_map_context >> simp[] >> strip_tac >>
  `relabelled with cu_data_segment := input.cu_data_segment = input` by
    simp[venomCompilerTypesTheory.compilation_unit_component_equality] >>
  gvs[unitLabelMapTheory.apply_unit_data_relabels_def] >>
  first_x_assum (drule_then strip_assume_tac) >> gvs[] >>
  simp[run_configured_fn_passes_def, run_configured_fn_pass_fold_def,
       execute_configured_fn_pass_def, fn_pass_output_def,
       unitLabelMapTheory.apply_unit_data_relabels_def,
       unitLabelMapTheory.resolve_label_map_def, unitLabelMapTheory.resolve_label_entries_def] >>
  metis_tac[lookup_unique_function_unique]
QED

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
           (copyForwardingBlockDefs$icf_pin_block scfg.cu_context.ctx_functions)
           (readonlyMemoryArgsDefs$icf_fn_meta_of scfg.cu_context)
           scfg.cu_context.ctx_functions
           (readonlyMemoryArgsDefs$readonly_mem_analyze scfg.cu_context) fn =
           SOME fn) /\
      run_pipeline_stage rpolicy
        (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                          CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
        scfg supply = SOME (scfg, supply)
Proof
  simp[optionTheory.IS_SOME_EXISTS, o2_unit_pipeline_with_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >>
  gvs[o2_pipeline_spec_def, Once run_pipeline_stages_with_def, AllCaseEqs()] >>
  gvs[Once run_pipeline_stages_with_def, AllCaseEqs()] >>
  fs[run_pipeline_stage_with_def, run_mapped_functions_with_def, idle_fwd_scfg_same] >>
  rename1 `run_named_fn_schedules execute_configured_fn_pass _ [CFP_Simple VP_SimplifyCFG]
     _ unit _ = SOME (scfg,supply)` >>
  drule idle_fwd_named_fixed >> strip_tac >> gvs[] >>
  qexistsl_tac [`scfg`,`supply`] >>
  simp[run_pipeline_stage_def, run_mapped_functions_def] >>
  fs[venomInstTheory.ctx_fn_names_def, listTheory.MEM_MAP] >> metis_tac[]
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
  simp[optionTheory.IS_SOME_EXISTS] >> rpt gen_tac >> strip_tac >>
  gvs[o2_pipeline_spec_def, Once run_pipeline_stages_with_def, AllCaseEqs()] >>
  gvs[Once run_pipeline_stages_with_def, AllCaseEqs()] >>
  gvs[run_pipeline_stage_with_def, run_mapped_functions_with_def,
      idle_fwd_scfg_same, run_pipeline_stage_def, run_mapped_functions_def] >>
  drule idle_fwd_named_fixed >> strip_tac >> gvs[]
QED

(* ===== The driver's walk, guarded ===== *)

(* The run premise of the schedule theorems that carry the step tests
   (o2StepFactSchedule). *)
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
  rpt gen_tac >>
  `o2_pipeline_spec.ps_post_walk_stages = []` by simp[o2_pipeline_spec_def] >>
  `o2_pipeline_spec.ps_prune_unreachable /\ o2_pipeline_spec.ps_fn_passes = o2_fn_passes`
    by simp[o2_pipeline_spec_def] >>
  simp[run_venom_pipeline_with_def, run_callee_first_with_def] >>
  simp[Once run_pipeline_stages_with_def] >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule run_pipeline_stages_idle_fwd_same >> strip_tac >> metis_tac[]
QED
