(*
 * Scratch statements: the O2 driver texts for a guarded run.  STATED, NOT
 * PROVED: every Theorem here ends in `cheat`.
 *
 * Every text is written out here; none reads an ordinary-run text.  Where a
 * text names the pass list, the list is a parameter `passes`: o2_fn_passes in
 * the theorems named `_full`, o2_fn_passes_no_fwd in the paused ones.
 *
 * Positions.  The chain of stages in o2_run_venom_pipeline_fuel_idle_fwd,
 * o2_run_venom_pipeline_correct_idle_fwd and
 * o2_run_venom_pipeline_static_row_idle_fwd counts in the shorter list's
 * numbers: stages 0 to 58, and the CREATE is reached at DFT's input, stage
 * 56, written LENGTH passes - 2.  To join it to a text that names stage 58 of
 * the full list, go through o2_no_fwd_stages_full_positions.  The one other
 * text with positions, o2_no_label_pointer_step_any_view, counts in the full
 * list's.
 *)
Theory o2IdleFwdDriver
Ancestors
  o2IdleFwdTexts o2NoFwdList o2CompileEntry o2PolicySpec
  e2eModsDefs e2eDefs e2eEntry compileUnit vyperCompiler vyperTypeContract
  sourceUnitExecutionMods immSectionDead gasSummary staticWriteExit
  callTrace frameOutcome vfmExecution
  functionInlinerContract functionInlinerFuel o1PassContract o2PassContract
  o2FnRowCheck o2UnitShapeDefs o2StaticStageLift o2DataLayout
  staticShadowDefs staticAbortDefs unitMemInv unitTransformDefs
  createHaltDefs contextRawReachable lowerDloadDefs ptrDiscipline
  frameJointTrace mem2varDefs unitShapeDefs unitLabelMap venomRunBounded codegenSymO2Mode codegenSymO2Rel
  codegenO2Vars asmOptimizer stackPlanGen venomPipelineRunner
  venomPassSchedule venomCompilerTypes irSupply venomExecSemantics venomInst
  venomState

val _ = Parse.hide "tops";

(* ===== The driver ===== *)

(* The walk over `passes` reaches, at the input of DFT, its last pass but one,
   a CREATE whose size is not ok. *)
fun create_reached passes entry_state = ``
  ?pre supply entry stage R gs f j u.
  run_pipeline_stages rpolicy
    o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\
  pre.cu_context.ctx_entry = SOME entry /\
  stage 0 =
  (prune_unit_fcg_unreachable pre
     (fcg_analyze pre.cu_context)).cu_context /\
  (!k. k < LENGTH ^passes ==>
       ctx_pass_stage rpolicy (EL k ^passes)
         (walk_view_at ShapeO2 R rpolicy (SUC k) (DROP (SUC k) ^passes))
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH ^passes ==> o1_ctx_shape_at ShapeO2 (stage k)) /\
  (!k. k <= LENGTH ^passes ==>
       EVERY (R k) (stage k).ctx_functions) /\
  stage (LENGTH ^passes) = out.po_unit.cu_context /\
  raw_reachable (^entry_state with vs_gas_readings := gs)
    (stage (LENGTH ^passes - 2)) f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
  ~inst_create_size_ok j u``;

fun fuel_text passes = ``
  !deploy mods exps runtime_bc layouts addr art walk_pre walk_supply mid mid_supply
   policy rpolicy unit out vs_out fmp.
    resolve_o1_policy policy = SOME rpolicy /\
    run_venom_pipeline_with idle_fwd_runner (K T) (K T) (K T) rpolicy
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
    run_pipeline_stages rpolicy (TAKE 3 o2_pipeline_spec.ps_pre_walk_stages) unit
      (init_ir_supply unit) = SOME (mid,mid_supply) /\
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
    fixed_region_reserved (if deploy then imm_len_mods mods else 0) unit.cu_context /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ?vs_in.
      raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==>
          raw_unit_memory_ok unit.cu_context vs_in /\
          ptr_discipline F (if deploy then imm_len_mods mods else 0) unit.cu_context vs_in /\
          taint_within F D unit.cu_context vs_in /\
          mem_inv dload_offset_ok unit.cu_context vs_in /\
          mem_inv dload_headroom_ok unit.cu_context vs_in /\
          (vs_out.vs_call_ctx.cc_static ==>
           static_write_free unit.cu_context vs_in) ==>
          ctx_sim_fuel
            (cfg_norm_fuel out.po_unit.cu_context o
             function_inliner_fuel 15 mid.cu_context) D unit.cu_context
            out.po_unit.cu_context vs_in vs_out /\
          (!fuel post.
             run_context fuel unit.cu_context vs_in = Abort Revert_abort post ==>
             ?tpost.
               run_context
                 (cfg_norm_fuel out.po_unit.cu_context
                    (function_inliner_fuel 15 mid.cu_context fuel))
                 out.po_unit.cu_context vs_out = Abort Revert_abort tpost /\
               tpost.vs_returndata = post.vs_returndata) /\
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
          (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0
               h0.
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
                  (^(create_reached passes ``vs_out:venom_state``) \/ inst_create_size_ok i u)) fn0
               s0) /\
          (!n. terminates (run_context n unit.cu_context vs_in) ==>
               ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u))``;

Theorem o2_run_venom_pipeline_fuel_idle_fwd:
  ^(fuel_text ``o2_fn_passes_no_fwd``)
Proof
  cheat
QED

fun correct_text passes = ``
  !D deploy mods exps runtime_bc layouts addr art walk_pre walk_supply
   policy rpolicy unit out vs_out fmp.
    resolve_o1_policy policy = SOME rpolicy /\
    run_venom_pipeline_with idle_fwd_runner (K T) (K T) (K T) rpolicy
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
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ?vs_in.
      raw_variant fmp vs_in vs_out /\
      (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline F (if deploy then imm_len_mods mods else 0) unit.cu_context vs_in /\
       taint_within F D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in /\
       (vs_out.vs_call_ctx.cc_static ==>
        static_write_free unit.cu_context vs_in) ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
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
               (^(create_reached passes ``vs_out:venom_state``) \/ inst_create_size_ok i u)) fn0 s0) /\
       !n. terminates (run_context n unit.cu_context vs_in) ==>
           ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u))``;

Theorem o2_run_venom_pipeline_correct_idle_fwd:
  ^(correct_text ``o2_fn_passes_no_fwd``)
Proof
  cheat
QED

Theorem o2_run_venom_pipeline_correct_idle_fwd_full:
  ^(correct_text ``o2_fn_passes``)
Proof
  cheat
QED

(* This one, the gas link and the two output texts name no pass list. *)
Theorem o2_run_venom_pipeline_run_bounded_idle_fwd:
  !deploy mods exps runtime_bc layouts addr art walk_pre walk_supply
   policy rpolicy unit out fuel.
    resolve_o1_policy policy = SOME rpolicy /\
    run_venom_pipeline_with idle_fwd_runner (K T) (K T) (K T) rpolicy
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
      walk_pre.cu_context ==>
    ?fuel' M. !D vs_out fmp.
      (o1_source_unit_ok unit /\ unit_entry_no_params unit /\
       unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
       o1_initial_state_ok vs_out /\
       LENGTH vs_out.vs_call_ctx.cc_calldata < dimword (:256) /\
       vs_out.vs_fmp = vs_out.vs_initial_fmp /\
       code_layout_valid vs_out /\ unit_data_layout out.po_unit vs_out /\
       (vs_out.vs_call_ctx.cc_static ==>
        !fn inst.
          MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
          ~MEM (Label "runtime_begin") inst.inst_operands) /\
       reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
       EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
       fixed_region_reserved (if deploy then imm_len_mods mods else 0) unit.cu_context /\ dead_wf D /\
       fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out) /\
      (!vs_in.
         raw_variant fmp vs_in vs_out ==>
         (raw_unit_memory_ok unit.cu_context vs_in /\
          ptr_discipline F (if deploy then imm_len_mods mods else 0) unit.cu_context vs_in /\
          taint_within F D unit.cu_context vs_in /\
          mem_inv dload_offset_ok unit.cu_context vs_in /\
          mem_inv dload_headroom_ok unit.cu_context vs_in /\
          (vs_out.vs_call_ctx.cc_static ==>
           static_write_free unit.cu_context vs_in)) /\
         terminates (run_context fuel unit.cu_context vs_in)) ==>
      venom_run_bounded fuel' M out.po_unit.cu_context vs_out
Proof
  cheat
QED

(* ===== The driver at a static entry ===== *)

(* The compile equation stays the ordinary one. *)
val link_premises = ``
  fin IN accepted_finalizers /\
  compile_vyper_o2_mods fin policy mods exps = SOME (deploy_bc, runtime_bc) /\
  source_typing_ok_mods mods exps am txp /\
  call_state_rel_mods mods exps (assemble prog') am tx es /\
  LENGTH (call_trace es) < 2 ** 64 /\
  resolve_o1_policy policy = SOME rpolicy /\
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit /\
  o2_unit_pipeline_with idle_fwd_runner rpolicy unit = SOME out /\
  codegen_assembly rpolicy out.po_unit = SOME prog /\
  generate_context_plan out.po_unit.cu_context = SOME cplan /\
  fin rpolicy prog = SOME prog' /\
  vs0 = entry_venom_state prog' cplan es with
          vs_labels := n2w o_f lo_reloc_o2 prog prog' /\
  txp = tx with code := vs0.vs_code /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
  w2n fmp < 2 ** 254 /\
  unit_alloca_budget unit.cu_context +
    32 * ctx_dload_count unit.cu_context <= w2n fmp /\
  external_return_type_mods mods exps txp.function_name = ret /\
  (?shadow_ctx. !vs.
     raw_variant fmp vs vs0 ==>
     ?marks.
       source_unit_execution_correct_with_mods shadow_ctx marks
         mods exps ret am txp unit vs) /\
  txp.is_static /\
  run_call es = SOME (r, es') /\
  ~frame_resource_starved es r es'``;

fun static_row_text passes = ``
  ^link_premises ==>
  gas_readings_rel (gas_readings es)
    (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
       ?vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         !D.
           dead_wf D /\
           (?fr. terminates (run_context fr unit.cu_context vs)) /\
           raw_unit_memory_ok unit.cu_context vs /\
           ptr_discipline F 0 unit.cu_context vs /\
           taint_within F D unit.cu_context vs /\
           mem_inv dload_offset_ok unit.cu_context vs /\
           mem_inv dload_headroom_ok unit.cu_context vs /\
           mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
             s.vs_code = vs.vs_code /\
             s.vs_data_section = vs.vs_data_section) unit.cu_context vs ==>
           (?fuel inst reached.
              static_write_abort_at unit.cu_context
                (run_context fuel unit.cu_context vs) inst reached) \/
           static_write_free unit.cu_context vs /\
           static_shadow_carry unit.cu_context (static_shadow vs)
             out.po_unit.cu_context (static_shadow vs0) /\
           ctx_sim D unit.cu_context out.po_unit.cu_context
             (static_shadow vs) (static_shadow vs0) /\
           (!fuel fuel' post tpost.
              run_context fuel unit.cu_context vs = Abort Revert_abort post /\
              run_context fuel' out.po_unit.cu_context vs0 =
                Abort Revert_abort tpost ==>
              tpost.vs_returndata = post.vs_returndata) /\
           (fin = asm_opt_finalizer ==>
              code_end_offset_ok_at ShapeO2
                (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                   ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
           ((o1_lowered_inv out.po_unit.cu_context (static_shadow vs0) /\
             (fin = asm_opt_finalizer ==>
                code_end_offset_ok_at ShapeO2 (raw_reachable vs0)
                  out.po_unit.cu_context)) \/
            ((?eom.
                max_live_eom out.po_unit.cu_context = SOME eom /\
                mem_inv (lowered_mem_fact eom) out.po_unit.cu_context
                  (static_shadow vs0)) /\
             !fuel.
               terminates
                 (run_context fuel unit.cu_context (static_shadow vs)) ==>
               ?u. run_context fuel unit.cu_context (static_shadow vs) =
                   Abort ExHalt_abort u) \/
            (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0
                 h0.
               max_live_eom out.po_unit.cu_context = SOME eom /\
               joint_trace (static_shadow vs0) out.po_unit.cu_context
                 q0 evs qs qlast /\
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
                    (^(create_reached passes ``static_shadow vs0``) \/ inst_create_size_ok i u))
                 fn0 s0) /\
            !n. terminates
                  (run_context n unit.cu_context (static_shadow vs)) ==>
                ?u. run_context n unit.cu_context (static_shadow vs) =
                    Abort ExHalt_abort u))``;

Theorem o2_run_venom_pipeline_static_row_idle_fwd:
  ^(gen_all (static_row_text ``o2_fn_passes_no_fwd``))
Proof
  cheat
QED

Theorem o2_run_venom_pipeline_static_row_idle_fwd_full:
  ^(gen_all (static_row_text ``o2_fn_passes``))
Proof
  cheat
QED

val gas_link_text = ``
  ^link_premises ==>
  gas_readings_rel (gas_readings es)
    (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
       ?vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
         raw_variant fmp vs vs0 /\
         (?shadow_ctx. source_unit_execution_correct_with_mods shadow_ctx
            marks mods exps ret am txp unit vs) /\
         (!fuel inst reached.
            static_write_abort_at unit.cu_context
              (run_context fuel unit.cu_context vs) inst reached ==>
            ?fexc fout lgs.
              frame_outcome es r es' fexc fout lgs) /\
         ((!fuel inst reached.
             ~static_write_abort_at unit.cu_context
                (run_context fuel unit.cu_context vs) inst reached) ==>
          call_result_rel_at_mods gs mods exps am txp es r es'))``;

Theorem o2_static_call_gas_link_idle_fwd:
  ^(gen_all gas_link_text)
Proof
  cheat
QED

(* ===== The walk's output ===== *)

(* The antecedents on the walk's input are facts of the pruned pre-walk
   output, which the walk-input text concludes. *)
val output_hyps = ``
  resolve_o1_policy policy = SOME rpolicy /\
  run_venom_pipeline_with idle_fwd_runner (K T) (K T) (K T) rpolicy
      o2_pipeline_spec unit = SOME out /\
  run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,supply) /\
  walk = prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context) /\
  o1_ctx_shape_at ShapeO2 walk.cu_context /\
  unit_labels_wf walk /\ unit_data_refs_ok walk /\ ir_supply_inst_ok supply /\
  EVERY (o2_fn_row_no_djmp 0) walk.cu_context.ctx_functions``;

Theorem o2_output_shape_idle_fwd:
  ^(gen_all ``^output_hyps ==> o1_ctx_shape_at ShapeO2 out.po_unit.cu_context``)
Proof
  cheat
QED

Theorem o2_output_data_refs_ok_idle_fwd:
  ^(gen_all ``^output_hyps ==>
              unit_labels_wf out.po_unit /\ unit_data_refs_ok out.po_unit``)
Proof
  cheat
QED

(* ===== What the walk reads from the tests ===== *)

(* The stages of a guarded walk over the full list.  Both forms that carry the
   step tests give this one text: the two copy forwarding stages return their
   input context, and Mem2Var's input functions have its two text premises. *)
Theorem o2_walk_stages_idle_fwd:
  !policy rp names u s u' s'.
  resolve_o1_policy policy = SOME rp /\
  EVERY (o2_fn_row_no_djmp 0) u.cu_context.ctx_functions /\
  run_named_fn_schedules idle_fwd_runner rp o2_fn_passes names u s =
    SOME (u',s') /\
  o1_ctx_shape_at ShapeO2 u.cu_context /\
  unit_labels_wf u /\ unit_data_refs_ok u /\
  ALL_DISTINCT names /\ (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  ir_supply_inst_ok s ==>
  unit_labels_wf u' /\ unit_data_refs_ok u' /\ ir_supply_inst_ok s' /\
  ?stage relss.
    stage 24 = stage 23 /\ stage 25 = stage 24 /\
    EVERY (\fn. m2v_promotable_wf fn /\ m2v_return_size_bounded fn)
      (stage 8).ctx_functions /\
    stage 0 = u.cu_context /\ stage (LENGTH o2_fn_passes) = u'.cu_context /\
    u'.cu_data_segment =
      (apply_unit_data_relabels
         (FLAT (GENLIST (FLAT o relss) (LENGTH o2_fn_passes))) u).cu_data_segment /\
    (!k. k <= LENGTH o2_fn_passes ==>
      o1_ctx_shape_at ShapeO2 (stage k) /\
      (stage k).ctx_entry = u.cu_context.ctx_entry /\
      (stage k).ctx_global_reserved = u.cu_context.ctx_global_reserved /\
      ctx_fn_names (stage k) = ctx_fn_names u.cu_context /\
      EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions /\
      unit_labels_wf
        (u with <| cu_context := stage k;
                   cu_data_segment := (apply_unit_data_relabels
                     (FLAT (GENLIST (FLAT o relss) k)) u).cu_data_segment |>) /\
      unit_data_refs_ok
        (u with <| cu_context := stage k;
                   cu_data_segment := (apply_unit_data_relabels
                     (FLAT (GENLIST (FLAT o relss) k)) u).cu_data_segment |>)) /\
    (!k. k < LENGTH o2_fn_passes ==>
      LENGTH (relss k) = LENGTH (stage k).ctx_functions /\
      (!i. i < LENGTH (stage k).ctx_functions ==>
         ?obs sk out resolved.
           fn_pass_step rp (EL k o2_fn_passes) obs sk
             (EL i (stage k).ctx_functions) out /\
           out.fpo_function = EL i (stage (SUC k)).ctx_functions /\
           resolve_label_map out.fpo_label_map = SOME resolved /\
           EL i (relss k) = resolved ++ out.fpo_data_relabels /\
           EVERY (\e. MEM (FST e) (fn_labels (EL i (stage k).ctx_functions)) /\
                      (MEM (SND e) (fn_labels (EL i (stage k).ctx_functions)) \/
                       MEM (SND e) (fn_labels (EL i (stage (SUC k)).ctx_functions))))
             (EL i (relss k))) /\
      ctx_pass_stage rp (EL k o2_fn_passes) any_view (stage k) (stage (SUC k)) /\
      (callee_first names u.cu_context.ctx_functions ==>
       ctx_pass_stage rp (EL k o2_fn_passes)
         (walk_view_at ShapeO2 o2_fn_row_no_djmp rp (SUC k) (DROP (SUC k) o2_fn_passes))
         (stage k) (stage (SUC k))))
Proof
  cheat
QED

(* ===== Steps for any pass list ===== *)

(* o2_stage_no_djmp for any list of the walk's passes. *)
Theorem o2_stage_no_djmp_any_list:
  !passes rpolicy stage.
    EVERY (\pass. MEM pass o2_fn_passes) passes ==>
    (!k. k < LENGTH passes ==>
       ?view. ctx_pass_stage rpolicy (EL k passes) view (stage k) (stage (SUC k))) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn)) (stage 0).ctx_functions ==>
    !k. k <= LENGTH passes ==>
        EVERY (\fn. EVERY (\i. i.inst_opcode <> DJMP) (fn_insts fn)) (stage k).ctx_functions
Proof
  cheat
QED

(* At any view of the callees, so for any list of later passes.  Before
   LowerDload no variable holds a label pointer; the two copy forwarding
   passes, 23 and 24, are held. *)
Theorem o2_no_label_pointer_step_any_view:
  !C' C view rpolicy k.
    k < 26 /\ k <> 23 /\ k <> 24 /\
    ctx_pass_stage rpolicy (EL k o2_fn_passes) view C C' /\
    o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
    EVERY (o2_fn_row_no_djmp k) C.ctx_functions /\
    EVERY (o2_fn_row_no_djmp (SUC k)) C'.ctx_functions /\
    label_flow_own_ok_at ShapeO2 C /\
    (!fn l z x. MEM fn C.ctx_functions ==> ~data_ptr_var fn l z x) ==>
    label_flow_own_ok_at ShapeO2 C' /\
    (!fn l z x. MEM fn C'.ctx_functions ==> ~data_ptr_var fn l z x)
Proof
  cheat
QED
