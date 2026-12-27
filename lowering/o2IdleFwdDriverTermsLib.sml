structure o2IdleFwdDriverTermsLib =
struct
open HolKernel Parse boolLib bossLib
open o2CompileEntryTheory o2PolicySpecTheory vyperCompilerTheory vyperTypeContractTheory
open compileUnitTheory immSectionDeadTheory
open o1PassContractTheory o2PassContractTheory o2UnitShapeDefsTheory
open o2DataLayoutTheory unitMemInvTheory unitTransformDefsTheory unitShapeDefsTheory
open staticAbortDefsTheory createHaltDefsTheory contextRawReachableTheory
open lowerDloadDefsTheory ptrDisciplineTheory staticLayoutDefsTheory
open frameJointTraceTheory venomRunBoundedTheory stackPlanGenTheory
open venomPipelineRunnerTheory venomPassScheduleTheory irSupplyTheory fcgDefsTheory
open venomExecSemanticsTheory venomInstTheory venomStateTheory

(* The walk reaches, at the input of DFT, its last pass but one, a CREATE whose
   size is not ok. *)
fun create_reached entry_state = ``
  ?pre supply entry stage R gs f j u.
  run_pipeline_stages rpolicy
    o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\
  pre.cu_context.ctx_entry = SOME entry /\
  stage 0 =
  (prune_unit_fcg_unreachable pre
     (fcg_analyze pre.cu_context)).cu_context /\
  (!k. k < LENGTH o2_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o2_fn_passes)
         (walk_view_at ShapeO2 R rpolicy (SUC k) (DROP (SUC k) o2_fn_passes))
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o2_fn_passes ==> o1_ctx_shape_at ShapeO2 (stage k)) /\
  (!k. k <= LENGTH o2_fn_passes ==>
       EVERY (R k) (stage k).ctx_functions) /\
  stage (LENGTH o2_fn_passes) = out.po_unit.cu_context /\
  raw_reachable (^entry_state with vs_gas_readings := gs)
    (stage (LENGTH o2_fn_passes - 2)) f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
  ~inst_create_size_ok j u``;

val full_driver_hyps = ``
  resolve_o1_policy policy = SOME rpolicy /\
  run_venom_pipeline (K T) (K T) (K T) rpolicy
    o2_pipeline_spec unit = SOME out /\
  (if deploy then lower_vyper_deploy_unit_mods mods exps rpolicy runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rpolicy) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  (!fn. MEM fn unit.cu_context.ctx_functions ==>
        LENGTH (fn_insts fn) < dimword (:256)) /\
  o2_fmp_room_check (2 ** 128) (unit_alloca_budget unit.cu_context)
    unit.cu_context /\
  run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (walk_pre,walk_supply) /\
  o2_fmp_room_check o2_dynamic_fmp_reserve
    (unit_alloca_budget (reachable_ctx walk_pre.cu_context))
    walk_pre.cu_context /\
  o1_source_unit_ok unit /\
  unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\ o1_initial_state_ok vs_out /\
  LENGTH vs_out.vs_call_ctx.cc_calldata < dimword (:256) /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  unit_data_layout out.po_unit vs_out /\
  (vs_out.vs_call_ctx.cc_static ==>
   !fn inst.
     MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
     ~MEM (Label "runtime_begin") inst.inst_operands) /\
  reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
  EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
  fixed_region_reserved (if deploy then imm_len_mods mods else 0) unit.cu_context /\ dead_wf D /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out``;

val memory_arm = ``
  ((!eom.
      max_live_eom out.po_unit.cu_context = SOME eom ==>
      w2n vs_out.vs_initial_fmp = 0 \/ eom < w2n vs_out.vs_initial_fmp) ==>
   o1_lowered_inv out.po_unit.cu_context vs_out \/
   ((?eom.
      max_live_eom out.po_unit.cu_context = SOME eom /\
      mem_inv
        (\ctx fn inst s.
           in_static_abort_prefix fn s \/
           lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context
        vs_out) /\
   !fuel.
     terminates (run_context fuel unit.cu_context vs_in) ==>
     ?u. run_context fuel unit.cu_context vs_in = Abort ExHalt_abort u) \/
  (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0.
     max_live_eom out.po_unit.cu_context = SOME eom /\
     joint_trace vs_out out.po_unit.cu_context q0 evs qs qlast /\
     j0 <= LENGTH evs /\
     EL j0 (q0::qs) =
     JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
     (!i stk PG G tn fn inst s oms om hs h.
        i < j0 /\
        EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
        lowered_mem_fact eom out.po_unit.cu_context fn inst s /\
        inst_create_size_ok inst s) /\
     ~lowered_mem_fact eom out.po_unit.cu_context fn0 inst0 s0 /\
     create_halt_exempt
       (\fn' i u.
          lowered_mem_fact eom out.po_unit.cu_context fn' i u /\
          (^(create_reached ``vs_out:venom_state``) \/ inst_create_size_ok i u)) fn0 s0) /\
  !n. terminates (run_context n unit.cu_context vs_in) ==>
      ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u)``;

end;
