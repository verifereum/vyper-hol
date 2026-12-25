(*
 * O2 driver texts for a guarded run. Positions
 * count in o2_fn_passes: stages 0 to 60, and the CREATE is reached at DFT's
 * input, stage 58, written LENGTH o2_fn_passes - 2.
 *)
Theory o2IdleFwdDriver
Ancestors
  o2IdleFwdTexts o2CompileEntry o2PolicySpec
  o2DriverOwedRows[qualified] o2PipelineStatements[qualified]
  e2eModsDefs e2eDefs e2eEntry compileUnit vyperCompiler vyperTypeContract
  sourceUnitExecutionMods immSectionDead gasSummary staticWriteExit
  callTrace frameOutcome vfmExecution
  functionInlinerContract functionInlinerFuel o1PassContract o2PassContract
  o2FnRowCheck o2UnitShapeDefs o2StaticStageLift o2DataLayout
  o2ScheduleSupplyScratch
  staticShadowDefs staticAbortDefs unitMemInv unitTransformDefs
  createHaltDefs contextRawReachable lowerDloadDefs ptrDiscipline
  frameJointTrace mem2varDefs unitShapeDefs unitLabelMap venomRunBounded codegenSymO2Mode codegenSymO2Rel
  codegenO2Vars asmOptimizer stackPlanGen venomPipelineRunner
  venomPassSchedule venomCompilerTypes irSupply venomExecSemantics venomInst
  venomState

val _ = Parse.hide "tops";

(* ===== The driver ===== *)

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

(* The last conclusion is the bound on label pointers at a non-static entry; a
   static entry has it from the static row.  Its owed proof route is
   o2_code_end_offset_ok_walk (o2CodeEndTransport) at the vs_in chosen here. *)
Theorem o2_run_venom_pipeline_correct_idle_fwd_full:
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
               (^(create_reached ``vs_out:venom_state``) \/ inst_create_size_ok i u)) fn0 s0) /\
       !n. terminates (run_context n unit.cu_context vs_in) ==>
           ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u) /\
       (~vs_out.vs_call_ctx.cc_static /\
        LENGTH vs_out.vs_data_section < dimword (:256) DIV 2 /\
        mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
          s.vs_code = vs_in.vs_code /\
          s.vs_data_section = vs_in.vs_data_section) unit.cu_context vs_in ==>
        code_end_offset_ok_at ShapeO2 (raw_reachable vs_out)
          out.po_unit.cu_context))
Proof
  cheat
QED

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
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac run_venom_pipeline_idle_fwd_same >>
  drule_all o2PipelineStatementsTheory.o2_run_venom_pipeline_run_bounded >> simp[]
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
          vs_labels := n2w o_f lo_reloc prog prog' /\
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

val static_row_text = ``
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
                    (^(create_reached ``static_shadow vs0``) \/ inst_create_size_ok i u))
                 fn0 s0) /\
            !n. terminates
                  (run_context n unit.cu_context (static_shadow vs)) ==>
                ?u. run_context n unit.cu_context (static_shadow vs) =
                    Abort ExHalt_abort u))``;

Theorem o2_run_venom_pipeline_static_row_idle_fwd_full:
  ^(gen_all static_row_text)
Proof
  cheat
QED

(* The gas link asks more room for fmp than the static row: the margin of the
   start state and the budget of the pre-walk's output.  Both are
   o2_start_state_fmp's, where the reserved end is 0 at runtime. *)
val gas_link_premises =
  let
    val below = ``w2n (fmp:bytes32) < 2 ** 254``
    val room = ``
      w2n (fmp:bytes32) + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
      (!pre supply.
         run_pipeline_stages rpolicy o2_pipeline_spec.ps_pre_walk_stages unit
           (init_ir_supply unit) = SOME (pre,supply) /\
         ctx_has_dalloca pre.cu_context ==>
         unit_alloca_budget (reachable_ctx pre.cu_context) +
           32 * ctx_dload_count pre.cu_context <= w2n fmp)``
  in subst [below |-> room] link_premises end;

val gas_link_text = ``
  ^gas_link_premises ==>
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
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac run_venom_pipeline_idle_fwd_same >>
  drule_all o2DriverOwedRowsTheory.o2_output_shape >> simp[]
QED

Theorem o2_output_data_refs_ok_idle_fwd:
  ^(gen_all ``^output_hyps ==>
              unit_labels_wf out.po_unit /\ unit_data_refs_ok out.po_unit``)
Proof
  rpt gen_tac >> strip_tac >>
  drule_then assume_tac run_venom_pipeline_idle_fwd_same >>
  drule_all o2DriverOwedRowsTheory.o2_output_data_refs_ok >> simp[]
QED

(* ===== What the walk reads from the tests ===== *)

(* The stages of a guarded walk: the two copy forwarding stages return their
   input context, and Mem2Var's input functions have its two text premises.
   It follows from o2_schedule_stages_if at first_o2_step_fact, and
   observed_steps from chain_facts_at, as in o2_schedule_stages_supply. *)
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
    observed_steps rp o2_fn_passes names stage /\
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
