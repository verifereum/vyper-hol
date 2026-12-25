(* The O2 pipeline statements over resolve_o1_policy and o2_pipeline_spec,
   in the form of the three O1 theorems of o1StaticPipelineCorrect.
   Differences from O1:
   - At a static entry each asks that the lowered run is free of
     static-write aborts.
   - The memory cases of the fuel and correct forms are under the premise of
     disjoint_ranges_lowered_mem_ok on the static end and the initial fmp,
     which plan success gives.
   - The unit is a lowered one, and the target fuel of the fuel form goes
     through the inliner's fuel map on the context `mid` it is given.
   Suppliers of the antecedents O1 does not have:
   - lowering, the pre-walk run to `walk_pre`, the instruction count and the
     two room checks: success of o2_unit_pipeline (o2CompileEntry);
   - the run to `mid`: success of the pre-walk run;
   - check_contract and exports_ok: source_typing_ok_mods for a call,
     deploy_typing_ok_mods for a deployment, which the top theorems carry;
   - the calldata bound: raw_variant_call_entry_calldata_bound_mods for a
     call, raw_variant_deploy_entry_calldata_bound_mods for a deployment
     (both o2DriverOwedRows, admitted);
   - code_layout_valid at a label map with the final program's "code_end":
     o2_call_entry_code_layout_valid_mods and
     o2_deploy_entry_code_layout_valid_mods (both o2DriverOwedRows);
   - unit_data_layout of the output unit at the entry:
     o2_call_entry_data_layout_mods and o2_deploy_entry_data_layout_mods
     (both o2DriverOwedRows, admitted).
   Scratch: the proofs are cheated and owed. *)
Theory o2PipelineStatements
Ancestors
  vyperTypeContract compileUnit vyperCompiler immSectionDead irSupply
  functionInlinerContract functionInlinerFuel venomPipelineRunner o2CompileEntry
  o1StaticPipelineCorrect o2PassContract o2UnitShapeDefs venomPipelineDriver
  venomPassSchedule venomCompilerTypes venomPolicyTypes o2ScheduleDecomp
  o2MiddleStretchDefs o2PolicySpec o2StaticStageLift o2DataLayout venomCompilerWf

Theorem o2_pipeline_spec_wf_resolved:
  resolve_o1_policy policy = SOME rpolicy ==>
  pipeline_spec_wf rpolicy o2_pipeline_spec
Proof
  simp [resolve_o1_policy_def, pipeline_spec_wf_def,
        pipeline_stage_wf_def, pipeline_spec_tags_def,
        pipeline_stage_tags_def, o2_pipeline_spec_def,
        o2_fn_passes_def, fn_pass_tag_def, configured_fn_pass_wf_def,
        dret_before_fmp_def, dret_before_fmp_aux_def,
        pass_target_supported_def, target_capabilities_wf_def] >>
  strip_tac >>
  gvs [] >>
  EVAL_TAC
QED

(* o1_driver_runs (o1ComposeSupport) at o2_pipeline_spec: what a successful
   plain run gives. *)
Theorem o2_driver_runs:
  run_venom_pipeline mem_ok calling_ok post_ok rp o2_pipeline_spec u = SOME out ==>
  unit_wf u /\ ALL_DISTINCT (unit_label_namespace u) /\
  ?pre t entry t'.
    run_pipeline_stages rp o2_pipeline_spec.ps_pre_walk_stages u (init_ir_supply u) =
      SOME (pre,t) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) /\
    run_callee_first rp o2_fn_passes (fcg_postorder (fcg_analyze pre.cu_context) entry)
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)) t =
      SOME (out.po_unit,t')
Proof
  sg `o2_pipeline_spec.ps_prune_unreachable /\
      o2_pipeline_spec.ps_require_acyclic_calls /\
      o2_pipeline_spec.ps_fn_passes = o2_fn_passes /\
      o2_pipeline_spec.ps_post_walk_stages = []`
  >- simp[o2_pipeline_spec_def] >>
  simp[run_venom_pipeline_def, run_pipeline_stages_def, LET_THM] >>
  simp[AllCaseEqs()] >> rpt strip_tac >> gvs[unit_wf_def, unit_labels_wf_def] >> metis_tac[]
QED

Theorem o2_run_venom_pipeline_fuel:
  !deploy mods exps runtime_bc layouts addr art walk_pre walk_supply mid mid_supply
   policy rpolicy unit out vs_out fmp.
    resolve_o1_policy policy = SOME rpolicy /\
    run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit = SOME out /\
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
                  ((?pre supply entry stage R gs f j u.
                      run_pipeline_stages rpolicy
                        o2_pipeline_spec.ps_pre_walk_stages unit
                        (init_ir_supply unit) = SOME (pre,supply) /\
                      pre.cu_context.ctx_entry = SOME entry /\
                      stage 0 =
                      (prune_unit_fcg_unreachable pre
                         (fcg_analyze pre.cu_context)).cu_context /\
                      (!k. k < LENGTH o2_fn_passes ==>
                           ctx_pass_stage rpolicy (EL k o2_fn_passes)
                             (walk_view_at ShapeO2 R rpolicy (SUC k) (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
                      (!k. k <= LENGTH o2_fn_passes ==> o1_ctx_shape_at ShapeO2 (stage k)) /\
                      (!k. k <= LENGTH o2_fn_passes ==>
                           EVERY (R k) (stage k).ctx_functions) /\
                      stage (LENGTH o2_fn_passes) = out.po_unit.cu_context /\
                      raw_reachable (vs_out with vs_gas_readings := gs)
                        (stage 58) f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                      ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0
               s0) /\
          (!n. terminates (run_context n unit.cu_context vs_in) ==>
               ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u))
Proof
  cheat
QED

Theorem o2_run_venom_pipeline_correct:
  !D deploy mods exps runtime_bc layouts addr art walk_pre walk_supply
   policy rpolicy unit out vs_out fmp.
    resolve_o1_policy policy = SOME rpolicy /\
    run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit = SOME out /\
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
               ((?pre supply entry stage R gs f j u.
                   run_pipeline_stages rpolicy
                     o2_pipeline_spec.ps_pre_walk_stages unit
                     (init_ir_supply unit) = SOME (pre,supply) /\
                   pre.cu_context.ctx_entry = SOME entry /\
                   stage 0 =
                   (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).
                   cu_context /\
                   (!k. k < LENGTH o2_fn_passes ==>
                        ctx_pass_stage rpolicy (EL k o2_fn_passes)
                          (walk_view_at ShapeO2 R rpolicy (SUC k) (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
                   (!k. k <= LENGTH o2_fn_passes ==> o1_ctx_shape_at ShapeO2 (stage k)) /\
                   (!k. k <= LENGTH o2_fn_passes ==>
                        EVERY (R k) (stage k).ctx_functions) /\
                   stage (LENGTH o2_fn_passes) = out.po_unit.cu_context /\
                   raw_reachable (vs_out with vs_gas_readings := gs) (stage 58)
                     f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                   ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0 s0) /\
       !n. terminates (run_context n unit.cu_context vs_in) ==>
           ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u))
Proof
  cheat
QED

Theorem o2_run_venom_pipeline_run_bounded:
  !deploy mods exps runtime_bc layouts addr art walk_pre walk_supply
   policy rpolicy unit out fuel.
    resolve_o1_policy policy = SOME rpolicy /\
    run_venom_pipeline (K T) (K T) (K T) rpolicy o2_pipeline_spec unit = SOME out /\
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


(* The walk's final functions are the last forms of its chains, read
   through all_at by function name.  Suppliers: the walk's decomposition
   run_named_fn_schedules_data_decomp (o2ScheduleDecomp) gives the
   partial_schedule_at hypothesis, partial_schedule_final_context_at
   (o1PartialSchedule) the final context, ctx_wf in o1_ctx_shape_at the
   distinct names. *)
Theorem o2_walk_final_fns_all_at:
  partial_schedule_at ShapeO2 R rp passes u names names chains u' /\
  (!n. MEM n names <=> MEM n (ctx_fn_names u.cu_context)) /\
  o1_ctx_shape_at ShapeO2 u.cu_context ==>
  ?form.
    (!k i. i < LENGTH chains ==>
       form k (EL i u.cu_context.ctx_functions).fn_name =
         EL k (FST (EL i chains))) /\
    u'.cu_context.ctx_functions =
      (all_at u.cu_context form (LENGTH passes)).ctx_functions
Proof
  strip_tac >>
  drule_all o1PartialScheduleTheory.partial_schedule_final_context_at >> strip_tac >>
  `LENGTH chains = LENGTH u.cu_context.ctx_functions` by
    fs[o1PartialScheduleTheory.partial_schedule_at_def] >>
  qabbrev_tac `ns = ctx_fn_names u.cu_context` >>
  `ALL_DISTINCT ns` by
    fs[Abbr `ns`, o1_ctx_shape_at_def, venomWfTheory.ctx_wf_def,
       venomWfTheory.ctx_distinct_fn_names_def] >>
  `!i. i < LENGTH u.cu_context.ctx_functions ==>
    INDEX_OF (EL i u.cu_context.ctx_functions).fn_name ns = SOME i` by
    (rpt strip_tac >>
     `i < LENGTH ns` by simp[Abbr `ns`, venomInstTheory.ctx_fn_names_def] >>
     drule_all listTheory.ALL_DISTINCT_INDEX_OF_EL >>
     simp[Abbr `ns`, venomInstTheory.ctx_fn_names_def, listTheory.EL_MAP]) >>
  qexists_tac `\k n. EL k (FST (EL (THE (INDEX_OF n ns)) chains))` >>
  conj_tac >- (rpt strip_tac >> simp[]) >>
  qpat_x_assum `u'.cu_context = _` SUBST1_TAC >>
  simp[o1PartialScheduleTheory.stage_ctx_def, o1PartialScheduleTheory.stage_fns_def,
       all_at_def] >>
  irule listTheory.LIST_EQ >>
  simp[listTheory.EL_MAP]
QED
