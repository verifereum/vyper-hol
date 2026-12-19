(* The static pipeline reuses one walk input through both pre-walk stages. *)
Theory o1StaticPipelineCorrect
Ancestors
  o1MakeSsaArityBack
  o1CodeEndWalkCompose o1CodeEndSourceTransport o1CodeEndDftTransport
  o1DftStageSsa dftContractGas dftGasOracleFromList dftGasOracleToList dftGasOracleDefs
  o1StaticPipelineCompose o1PipelineCorrect o1LabelStages o1PipelineCompose
  o1LabelFlowStaticContracts
  o1DretDesugarContract o1ScheduleDecomp o1FnScheduleDecompHelpers
  o1ComposeSupport o1ContractSimplifyCfg o1PassContract o1RequestContract
  ctxLookupAgree ctxLookupAgreeHelpers venomPipelineDriver venomPipelineRunner
  venomFnScheduleRunner venomPassSchedule fcgDefs fcgAnalysisProps fcgBridge
  fcgPruning fcgPostorder ptrDiscipline rawReachableFmp unitTransformDefs
  unitShapeDefs unitMemInv irSupply stateEquivProps staticAbortDefs
  lowerDloadDefs venomState list rich_list codegenSymRel
  createHaltRun frameJointTrace frameRawProjection contextRawReachable
  venomRunBounded venomWf

Theorem o1_pre_walk_sim_static_abort[local]:
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit s =
    SOME (unit', s') /\
  o1_ctx_shape unit.cu_context /\
  ALL_DISTINCT (unit_label_namespace unit) /\ ir_supply_inst_ok s ==>
  o1_ctx_shape unit'.cu_context /\ unit_labels_wf unit' /\
  ir_supply_inst_ok s' /\
  unit'.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  unit'.cu_context.ctx_global_reserved = unit.cu_context.ctx_global_reserved /\
  ctx_fn_names unit'.cu_context = ctx_fn_names unit.cu_context /\
  !D vs. dead_wf D /\ o1_initial_state_ok vs /\
    vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
    o1_pre_walk_inv D unit.cu_context vs ==>
    ctx_sim_fuel I D unit.cu_context unit'.cu_context vs vs /\
    ctx_abort_rq D unit.cu_context unit'.cu_context vs vs /\
    o1_walk_src_inv D unit'.cu_context vs
Proof
  strip_tac >> drule_all o1_pre_walk_sim >> strip_tac >> simp[] >>
  drule_all o1_pre_walk_stage >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  `ctx_sim_fuel I D unit.cu_context unit'.cu_context vs vs /\
   o1_walk_src_inv D unit'.cu_context vs` by
    (mp_tac (Q.SPECL [`unit.cu_context`, `unit'.cu_context`, `vs`]
       (Q.INST [`view` |-> `any_view`] o1_static_pre_walk_simplify_cfg)) >>
     simp[no_pre_def, pass_fuel_def]) >>
  simp[] >> irule ctx_bisim_ctx_abort_rq >>
  fs[o1_initial_state_ok_def] >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions` by
    (gvs[o1_ctx_shape_def, o1_pre_walk_inv_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_no_phi >>
     simp[EVERY_MEM] >> metis_tac[o1_fn_shape_def]) >>
  metis_tac[simplify_cfg_stage_bisim]
QED

Theorem joint_trace_fn_inst_wf[local]:
  o1_ctx_shape C /\ joint_trace vs C q0 evs qs qlast /\ j <= LENGTH evs /\
  EL j (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
  fn_inst_wf fn
Proof
  strip_tac >>
  `joint_config_reachable vs C (JointConfig stk PG G tn fn inst s oms om hs h)` by
    (drule_all joint_trace_reachable_at >> simp[]) >>
  `raw_reachable vs C fn inst s` by
    (irule joint_config_raw >>
     conj_tac >- metis_tac[o1_ctx_shape_wf_functions] >>
     qexistsl [`G`, `PG`, `h`, `hs`, `om`, `oms`, `stk`, `tn`] >> simp[]) >>
  imp_res_tac raw_reachable_members >>
  fs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]
QED

Theorem o1_walk_sim_static_abort:
  !s' unit' s rpolicy entry unit fcg.
    fcg = fcg_analyze unit.cu_context /\ o1_ctx_shape unit.cu_context /\
    unit.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic unit.cu_context fcg /\
    ALL_DISTINCT (unit_label_namespace unit) /\
    run_callee_first rpolicy o1_fn_passes (fcg_postorder fcg entry)
      (prune_unit_fcg_unreachable unit fcg) s = SOME (unit',s') /\
    ir_supply_inst_ok s /\ EVERY (o1_fn_row 0) unit.cu_context.ctx_functions ==>
    !fmp vs_out.
      o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
      code_layout_valid vs_out /\
      (vs_out.vs_call_ctx.cc_static ==>
       !fn inst.
         MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
         ~MEM (Label "runtime_begin") inst.inst_operands) ==>
      ?vs_in.
        raw_variant fmp vs_in vs_out /\
        !D. dead_wf D ==>
            o1_walk_src_inv D (prune_unit_fcg_unreachable unit fcg).cu_context
              vs_in /\ fmp_variant_room (SOME fmp) unit'.cu_context vs_out ==>
            ctx_sim_fuel (cfg_norm_fuel unit'.cu_context) D
              (prune_unit_fcg_unreachable unit fcg).cu_context unit'.cu_context
              vs_in vs_out /\
            (!fuel post.
               run_context fuel
                 (prune_unit_fcg_unreachable unit fcg).cu_context vs_in =
               Abort Revert_abort post ==>
               ?tpost.
                 run_context (cfg_norm_fuel unit'.cu_context fuel)
                   unit'.cu_context vs_out = Abort Revert_abort tpost /\
                 tpost.vs_returndata = post.vs_returndata) /\
            (o1_lowered_inv unit'.cu_context vs_out \/
             (?eom.
                max_live_eom unit'.cu_context = SOME eom /\
                mem_inv
                  (\ctx fn inst s.
                     in_static_abort_prefix fn s \/
                     lowered_mem_fact eom ctx fn inst s) unit'.cu_context
                  vs_out) /\
             !fuel.
               terminates
                 (run_context fuel
                    (prune_unit_fcg_unreachable unit fcg).cu_context vs_in) ==>
               ?u. run_context fuel
                     (prune_unit_fcg_unreachable unit fcg).cu_context vs_in =
                   Abort ExHalt_abort u) \/
            (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0
                 h0.
               max_live_eom unit'.cu_context = SOME eom /\
               joint_trace vs_out unit'.cu_context q0 evs qs qlast /\
               j0 <= LENGTH evs /\
               EL j0 (q0::qs) =
               JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
               (!i stk PG G tn fn inst s oms om hs h.
                  i < j0 /\
                  EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
                  lowered_mem_fact eom unit'.cu_context fn inst s /\
                  inst_create_size_ok inst s) /\
               ~lowered_mem_fact eom unit'.cu_context fn0 inst0 s0 /\
               create_halt_exempt
                 (\fn' i u.
                    lowered_mem_fact eom unit'.cu_context fn' i u /\
                    ((?stage gs f j u.
                        stage 0 =
                        (prune_unit_fcg_unreachable unit fcg).cu_context /\
                        ((!k. k < LENGTH o1_fn_passes ==>
                              ctx_pass_stage rpolicy (EL k o1_fn_passes)
                                (o1_walk_view rpolicy k) (stage k)
                                (stage (SUC k))) /\
                         (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                         !k. k <= LENGTH o1_fn_passes ==>
                             EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                        stage (LENGTH o1_fn_passes) = unit'.cu_context /\
                        raw_reachable (vs_out with vs_gas_readings := gs)
                          (stage 7) f j u /\
                        MEM j.inst_opcode [CREATE; CREATE2] /\
                        ~inst_create_size_ok j u) \/ inst_create_size_ok i u))
                 fn0 s0) /\
            (!n. terminates
                   (run_context n
                      (prune_unit_fcg_unreachable unit fcg).cu_context vs_in) ==>
                 ?u. run_context n
                       (prune_unit_fcg_unreachable unit fcg).cu_context vs_in =
                     Abort ExHalt_abort u) /\
            !fuel.
              terminates
                (run_context fuel
                   (prune_unit_fcg_unreachable unit fcg).cu_context vs_in) ==>
              terminates
                (run_context (cfg_norm_fuel unit'.cu_context fuel)
                   unit'.cu_context vs_out)
Proof
  rpt gen_tac >> strip_tac >> drule_all o1_ctx_shape_prune >> strip_tac >>
  drule_all o1_walk_callee_first >> strip_tac >>
  fs[run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  impl_tac
  >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every] >>
  strip_tac >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  `!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))` by
    (rpt strip_tac >> first_x_assum drule >> simp[o1_walk_view_def]) >>
  `(!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
   (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions)` by
    (conj_tac >> rpt strip_tac >>
     qpat_assum `!k. k <= LENGTH _ ==> o1_ctx_shape _ /\ _`
       (qspec_then `k` mp_tac) >> simp[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs_out.vs_call_ctx.cc_static ==> !fn inst l.
      MEM fn (stage 7).ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs_out.vs_labels` by
    (strip_tac >>
     mp_tac (Q.INST [`C` |-> `stage 7`, `vs` |-> `vs_out`]
       o1_runtime_codecopy_labels_bound) >>
     impl_tac
     >- (conj_tac >- metis_tac[DECIDE ``7 <= 9:num``] >>
         `!fn inst. MEM fn (stage 0).ctx_functions /\ MEM inst (fn_insts fn) ==>
            ~MEM (Label "runtime_begin") inst.inst_operands` by
           (gvs[prune_unit_fcg_unreachable_def] >>
            fs[MEM_FILTER] >> metis_tac[]) >>
         rpt gen_tac >> strip_tac >>
         irule (Q.INST [`n` |-> `LENGTH o1_fn_passes`, `passes` |-> `o1_fn_passes`,
                        `rpolicy` |-> `rpolicy`]
                  o1_stage_chain_no_runtime_begin) >>
         metis_tac[DECIDE ``7 <= 9:num``]) >>
     disch_then ACCEPT_TAC) >>
  qspecl_then [`fmp`, `vs_out`, `stage`, `rpolicy`] mp_tac
    o1_walk_stages_sim_static_abort >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `stage 0 = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `stage (LENGTH o1_fn_passes) = _` (fn th => PURE_REWRITE_TAC [th]) >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qexists_tac `vi` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_invoke_param_arity_ok (stage 0)` by
    (irule (Q.INST [`rp` |-> `rpolicy`] o1_walk_stage_zero_invoke_param_arity) >>
     fs[o1_walk_src_inv_def, o1_src_inv_def, o1_walk_view_def] >> metis_tac[]) >>
  `o1_inv D 0 (prune_unit_fcg_unreachable unit fcg).cu_context vi` by
    (simp[o1_inv_def] >> conj_tac
     >- (qpat_assum `stage 0 = _` (fn th =>
           qpat_assum `ctx_invoke_param_arity_ok (stage 0)`
             (mp_tac o PURE_REWRITE_RULE [th])) >> gvs[]) >>
     qexists_tac `fcg_postorder fcg entry` >> gvs[]) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `fcg = fcg_analyze _` (fn th => PURE_REWRITE_TAC [th]) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- (DISJ1_TAC >> first_assum ACCEPT_TAC) >>
  DISJ2_TAC >> rpt conj_tac
  >- suspend "create" >>
  first_assum ACCEPT_TAC
QED

Resume o1_walk_sim_static_abort[create]:
  `stage 9 = unit'.cu_context` by metis_tac[] >>
  qexistsl [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`, `G0`,
            `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`] >>
  asm_rewrite_tac [] >>
  irule create_halt_exempt_mono >> conj_tac
  >- (`fn_inst_wf fn0` suffices_by (simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
      irule joint_trace_fn_inst_wf >>
      qexistsl [`unit'.cu_context`, `G0`, `PG0`, `evs`, `h0`, `hs0`, `inst0`,
                `j0`, `om0`, `oms0`, `q0`, `qlast`, `qs`, `s0`, `stk0`, `tn0`, `vs_out`] >>
      simp[] >>
      qpat_assum `!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)`
        (qspec_then `LENGTH o1_fn_passes` (assume_tac o REWRITE_RULE [arithmeticTheory.LESS_EQ_REFL])) >>
      metis_tac[]) >>
  qpat_assum `create_halt_exempt _ fn0 s0`
    (EXISTS_TAC o hd o snd o strip_comb o concl) >>
  simp[] >> rpt gen_tac >> strip_tac >> simp[] >>
  DISJ1_TAC >>
  rename1 `raw_reachable (vs_out with vs_gas_readings := gs) (stage 7) reached_fn j reached` >>
  qexistsl [`stage`, `gs`, `reached_fn`, `j`, `reached`] >> simp[]
QED

Finalise o1_walk_sim_static_abort[local]

Theorem o1_pre_walk_prune_static_abort[local]:
  o1_ctx_shape pre.cu_context /\ pre.cu_context.ctx_entry = SOME entry /\
  ctx_sim_fuel I D unit.cu_context pre.cu_context vs vs /\
  ctx_abort_rq D unit.cu_context pre.cu_context vs vs /\
  o1_walk_src_inv D pre.cu_context vs ==>
    ctx_sim_fuel I D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs /\
    ctx_abort_rq D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs /\
    o1_walk_src_inv D
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs
Proof
  strip_tac >> simp[LET_THM] >>
  `(!fuel vs. run_context fuel pre.cu_context vs =
      run_context fuel (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context vs) /\
   !vs. mem_inv raw_mem_ok pre.cu_context vs ==>
     mem_inv raw_mem_ok (prune_unit_fcg_unreachable pre
       (fcg_analyze pre.cu_context)).cu_context vs` by
    (irule o1_prune_sim >> metis_tac[raw_mem_ok_ctx_free]) >>
  `o1_walk_src_inv D (prune_unit_fcg_unreachable pre
      (fcg_analyze pre.cu_context)).cu_context vs` by
    (qpat_x_assum `o1_walk_src_inv D pre.cu_context vs` mp_tac >>
     rewrite_tac[o1_walk_src_inv_def] >> strip_tac >> conj_tac
     >- (irule o1_src_inv_prune >> metis_tac[])
     >> conj_tac >> irule o1_prune_every >> first_assum ACCEPT_TAC) >>
  `ctx_sim_fuel I D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs` by
    (irule ctx_sim_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  `ctx_abort_rq D unit.cu_context
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context vs vs` by
    (irule ctx_abort_rq_run_context_eq >> qexists_tac `pre.cu_context` >> simp[]) >>
  simp[]
QED

(* Use the walk contexts supplied by the caller's packet schedule. *)

Theorem o1_pipeline_pre_dft_source_facts_static_abort_fixed:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
  unit_entry_no_params unit /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out ==>
    o1_pre_walk_inv D unit.cu_context
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ctx_sim_fuel I D unit.cu_context (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    (!fuel fuel' post tpost.
       run_context fuel unit.cu_context ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
       run_context fuel' (stage 7) (vs_out with vs_gas_readings := rds) = Abort Revert_abort tpost ==>
       tpost.vs_returndata = post.vs_returndata) /\
    ctx_abort_rq D unit.cu_context (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    o1_inv D 0 (stage 0)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 7 (stage 7) (vs_out with vs_gas_readings := rds)
Proof
  strip_tac >>
  qabbrev_tac `vs_in = (vs_out with vs_gas_readings := rds) with
    <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  strip_tac >>
  `unit_wf unit /\ ALL_DISTINCT (unit_label_namespace unit) /\
   reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context)` by
    (qpat_assum `o1PipelineCorrect$o1_pipeline _ _ = _`
       (mp_tac o MATCH_MP o1_driver_runs o REWRITE_RULE [o1PipelineCorrectTheory.o1_pipeline_def]) >>
     strip_tac >> gvs[]) >>
  `o1_ctx_shape unit.cu_context /\ ir_supply_inst_ok (init_ir_supply unit)` by
    (simp[init_ir_supply_inst_ok] >> metis_tac[o1_source_unit_ok_ctx_shape]) >>
  drule_all o1_pre_walk_sim_static_abort >> strip_tac >>
  `o1_initial_state_ok vs_in /\ vs_in.vs_fmp = vs_in.vs_initial_fmp` by
    fs[Abbr `vs_in`, o1_initial_state_ok_def] >>
  `code_layout_valid vs_in` by
    (qpat_assum `code_layout_valid vs_out`
       (mp_tac o REWRITE_RULE [code_layout_valid_def]) >>
     simp[Abbr `vs_in`, code_layout_valid_def]) >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vs_in vs_in /\
   ctx_abort_rq D unit.cu_context pre.cu_context vs_in vs_in /\
   o1_walk_src_inv D pre.cu_context vs_in` by
    (first_x_assum (qspecl_then [`D`, `vs_in`] mp_tac) >> simp[]) >>
  drule_all o1_pre_walk_prune_static_abort >> strip_tac >>
  `ctx_invoke_param_arity_ok (stage 0)` by
    (irule (Q.INST [`rp` |-> `rpolicy`] o1_walk_stage_zero_invoke_param_arity) >>
     fs[o1_walk_src_inv_def, o1_src_inv_def, o1_walk_view_def] >> metis_tac[]) >>
  `o1_inv D 0 (stage 0) vs_in` by
    (simp[o1_inv_def] >> metis_tac[o1_walk_callee_first]) >>
  mp_tac (Q.INST [`rpolicy` |-> `rpolicy`, `stage` |-> `stage`, `D` |-> `D`,
    `vs_out` |-> `vs_out`, `rds` |-> `rds`, `fmp` |-> `fmp`]
    o1_walk_pre_dft_sim_static_abort_fixed) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (vs_in = _)`
    (pure_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  impl_tac >- simp[] >> strip_tac >>
  `ctx_sim_fuel (I o I) D unit.cu_context (stage 7) vs_in
     (vs_out with vs_gas_readings := rds)` by
    (irule ctx_sim_fuel_trans >> simp[] >> metis_tac[]) >>
  `ctx_abort_rq D unit.cu_context (stage 7) vs_in
     (vs_out with vs_gas_readings := rds)` by
    (irule ctx_abort_rq_trans >> simp[] >> metis_tac[]) >>
  qpat_x_assum `ctx_sim_fuel (I o I) _ _ _ _ _`
    (assume_tac o REWRITE_RULE [combinTheory.I_o_ID]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  drule_all o1_pre_walk_revert_payload >>
  disch_then (qx_choose_then `midpost` strip_assume_tac) >>
  `run_context fuel (stage 0) vs_in = Abort Revert_abort midpost` by
    (mp_tac (Q.INST [`M` |-> `raw_mem_ok`, `unit` |-> `pre`,
       `fcg` |-> `fcg_analyze pre.cu_context`, `entry` |-> `entry`] o1_prune_sim) >>
     impl_tac >- (simp[] >> metis_tac[raw_mem_ok_ctx_free]) >>
     strip_tac >> metis_tac[]) >>
  qpat_x_assum `!fuel fuel' post tpost. _`
    (qspecl_then [`fuel`, `fuel'`, `midpost`, `tpost`] mp_tac) >>
  simp[]
QED

Theorem o1_pipeline_pre_dft_sim_static_abort_fixed:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
  unit_entry_no_params unit /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out ==>
    o1_pre_walk_inv D unit.cu_context
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ctx_sim_fuel I D unit.cu_context (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    (!fuel fuel' post tpost.
       run_context fuel unit.cu_context ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
       run_context fuel' (stage 7) (vs_out with vs_gas_readings := rds) = Abort Revert_abort tpost ==>
       tpost.vs_returndata = post.vs_returndata) /\
    ctx_abort_rq D unit.cu_context (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    o1_inv D 7 (stage 7) (vs_out with vs_gas_readings := rds)
Proof
  ntac 2 strip_tac >>
  drule_all o1_pipeline_pre_dft_source_facts_static_abort_fixed >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ctx_sim_fuel_exhalt_back[local]:
  ctx_sim_fuel fuel_map D C C' vs vs' /\
  (!fuel. terminates (run_context fuel C' vs') ==>
     ?u. run_context fuel C' vs' = Abort ExHalt_abort u) ==>
  !fuel. terminates (run_context fuel C vs) ==>
     ?u. run_context fuel C vs = Abort ExHalt_abort u
Proof
  rpt strip_tac >>
  `dead_result_rel D (run_context fuel C vs) (run_context (fuel_map fuel) C' vs')` by
    fs[ctx_sim_fuel_def] >>
  `terminates (run_context (fuel_map fuel) C' vs')` by metis_tac[dead_result_rel_terminates] >>
  `?u. run_context (fuel_map fuel) C' vs' = Abort ExHalt_abort u` by metis_tac[] >>
  Cases_on `run_context fuel C vs` >>
  gvs[dead_result_rel_def] >> rename1 `reason <> Revert_abort` >>
  Cases_on `reason` >> gvs[]
QED

Theorem o1_pipeline_stage_facts_static_abort:
  !out unit rpolicy post_ok calling_ok mem_ok.
    run_venom_pipeline mem_ok calling_ok post_ok rpolicy o1_pipeline_spec unit =
    SOME out /\ o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit ==>
    o1_ctx_shape out.po_unit.cu_context /\
    entry_fn_first out.po_unit.cu_context /\
    !fmp vs_out.
      o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
      code_layout_valid vs_out /\
      (vs_out.vs_call_ctx.cc_static ==>
       !fn inst.
         MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
         ~MEM (Label "runtime_begin") inst.inst_operands) ==>
      ?vs_in.
        raw_variant fmp vs_in vs_out /\
        !D. dead_wf D ==>
            o1_pre_walk_inv D unit.cu_context vs_in /\
            fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
            ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D
              unit.cu_context out.po_unit.cu_context vs_in vs_out /\
            (!fuel post.
               run_context fuel unit.cu_context vs_in = Abort Revert_abort post ==>
               ?tpost.
                 run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                   out.po_unit.cu_context vs_out = Abort Revert_abort tpost /\
                 tpost.vs_returndata = post.vs_returndata) /\
            (o1_lowered_inv out.po_unit.cu_context vs_out \/
             (?eom.
                max_live_eom out.po_unit.cu_context = SOME eom /\
                mem_inv
                  (\ctx fn inst s.
                     in_static_abort_prefix fn s \/
                     lowered_mem_fact eom ctx fn inst s) out.po_unit.cu_context
                  vs_out) /\
             !fuel.
               terminates (run_context fuel unit.cu_context vs_in) ==>
               ?u. run_context fuel unit.cu_context vs_in =
                   Abort ExHalt_abort u) \/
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
                    ((?pre supply entry stage gs f j u.
                        run_pipeline_stages rpolicy
                          o1_pipeline_spec.ps_pre_walk_stages unit
                          (init_ir_supply unit) = SOME (pre,supply) /\
                        pre.cu_context.ctx_entry = SOME entry /\
                        stage 0 =
                        (prune_unit_fcg_unreachable pre
                           (fcg_analyze pre.cu_context)).cu_context /\
                        (!k. k < LENGTH o1_fn_passes ==>
                             ctx_pass_stage rpolicy (EL k o1_fn_passes)
                               (o1_walk_view rpolicy k) (stage k)
                               (stage (SUC k))) /\
                        (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                        (!k. k <= LENGTH o1_fn_passes ==>
                             EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                        stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                        raw_reachable (vs_out with vs_gas_readings := gs)
                          (stage 7) f j u /\
                        MEM j.inst_opcode [CREATE; CREATE2] /\
                        ~inst_create_size_ok j u) \/ inst_create_size_ok i u))
                 fn0 s0) /\
            (!n. terminates (run_context n unit.cu_context vs_in) ==>
                 ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u) /\
            !fuel.
              terminates (run_context fuel unit.cu_context vs_in) ==>
              terminates
                (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                   out.po_unit.cu_context vs_out)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim_static_abort >> strip_tac >>
  `o1_ctx_shape out.po_unit.cu_context /\ entry_fn_first out.po_unit.cu_context` by
    (`ALL_DISTINCT (unit_label_namespace pre)` by metis_tac[unit_labels_wf_namespace] >>
     mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`]
       o1_ctx_shape_prune) >>
     simp[] >> strip_tac >>
     mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`,
                     `entry` |-> `entry`] o1_walk_callee_first) >>
     impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
     fs[run_callee_first_def] >>
     drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
     impl_tac >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every] >>
     strip_tac >>
     qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> _`
       (qspec_then `LENGTH o1_fn_passes` mp_tac) >>
     simp[] >> strip_tac >> simp[] >>
     `entry_fn_first pre.cu_context` by
       metis_tac[source_entry_first, entry_fn_first_names] >>
     `entry_fn_first
        (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` by
       (simp[prune_unit_fcg_unreachable_def] >>
        irule entry_fn_first_filter >> simp[] >>
        metis_tac[fcg_analyze_entry_reachable, o1_ctx_shape_wf]) >>
     irule entry_fn_first_names >>
     qexists_tac `(prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` >>
     gvs[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qspecl_then [`t'`, `out.po_unit`, `t`, `rpolicy`, `entry`,
    `pre`, `fcg_analyze pre.cu_context`] mp_tac o1_walk_sim_static_abort >>
  impl_tac >- (gvs[] >> metis_tac[unit_labels_wf_namespace]) >>
  disch_then assume_tac >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs_out.vs_call_ctx.cc_static ==>
     !fn inst. MEM fn pre.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
       ~MEM (Label "runtime_begin") inst.inst_operands` by
    (strip_tac >>
     mp_tac (Q.INST [`unit'` |-> `pre`, `s` |-> `init_ir_supply unit`,
                      `s'` |-> `t`] o1_pre_walk_no_runtime_begin) >>
     impl_tac >- metis_tac[] >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `!fmp vs_out. _` (qspecl_then [`fmp`, `vs_out`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `vs` strip_assume_tac) >>
  qexists_tac `vs` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs` by
    (gvs[raw_variant_def, gas_variant_def, venom_state_component_equality,
         o1_initial_state_ok_def, code_layout_valid_def] >> metis_tac[]) >>
  `ctx_sim_fuel I D unit.cu_context pre.cu_context vs vs /\
   ctx_abort_rq D unit.cu_context pre.cu_context vs vs /\
   o1_walk_src_inv D pre.cu_context vs` by metis_tac[] >>
  qabbrev_tac `C0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context` >>
  `ctx_sim_fuel I D unit.cu_context C0 vs vs /\
   ctx_abort_rq D unit.cu_context C0 vs vs /\ o1_walk_src_inv D C0 vs` by
    (drule_all o1_pre_walk_prune_static_abort >> simp[Abbr `C0`, LET_THM]) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- suspend "simulation" >>
  suspend "create"
QED

Resume o1_pipeline_stage_facts_static_abort[simulation]:
  qpat_x_assum `ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D C0 _ _ _ /\ _`
    (fn th => map_every assume_tac (CONJUNCTS th)) >>
  DISJ1_TAC >> rpt conj_tac
  >- (`ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context o I) D
         unit.cu_context out.po_unit.cu_context vs vs_out`
        suffices_by simp[combinTheory.I_o_ID] >>
      irule ctx_sim_fuel_trans >> metis_tac[])
  >- (rpt gen_tac >> strip_tac >>
      drule_all o1_pre_walk_revert_payload >>
      disch_then (qx_choose_then `midpost` strip_assume_tac) >>
      `run_context fuel C0 vs = Abort Revert_abort midpost` by
        (mp_tac (Q.INST [`M` |-> `raw_mem_ok`, `unit` |-> `pre`,
           `fcg` |-> `fcg_analyze pre.cu_context`, `entry` |-> `entry`] o1_prune_sim) >>
         impl_tac >- (simp[] >> metis_tac[raw_mem_ok_ctx_free]) >>
         simp[Abbr `C0`] >> metis_tac[]) >>
      qpat_assum `!fuel post. run_context _ C0 _ = Abort Revert_abort _ ==> _`
        (drule_then (qx_choose_then `endpost` strip_assume_tac)) >>
      qexists_tac `endpost` >> simp[]) >>
  qpat_x_assum `o1_lowered_inv _ _ \/ _` strip_assume_tac
  >- (DISJ1_TAC >> first_assum ACCEPT_TAC) >>
  DISJ2_TAC >> conj_tac
  >- (qexists_tac `eom` >> simp[]) >>
  mp_tac (Q.INST [`fuel_map` |-> `I`, `D` |-> `D`, `C` |-> `unit.cu_context`,
                  `C'` |-> `C0`, `vs` |-> `vs`, `vs'` |-> `vs`]
    ctx_sim_fuel_exhalt_back) >> impl_tac >- simp[] >> disch_then ACCEPT_TAC
QED

Resume o1_pipeline_stage_facts_static_abort[create]:
  DISJ2_TAC >>
  `!fuel. terminates (run_context fuel unit.cu_context vs) ==>
     terminates (run_context fuel C0 vs)` by
    (rpt strip_tac >>
     qpat_assum `ctx_sim_fuel I D unit.cu_context C0 vs vs`
       (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
     metis_tac[dead_result_rel_terminates, combinTheory.I_THM]) >>
  rpt conj_tac
  >- (qexistsl [`eom`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`, `G0`,
                `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`] >>
      asm_rewrite_tac [] >>
      irule create_halt_exempt_mono >> conj_tac
      >- (`fn_inst_wf fn0` suffices_by (simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
          irule joint_trace_fn_inst_wf >>
          qexistsl [`out.po_unit.cu_context`, `G0`, `PG0`, `evs`, `h0`, `hs0`, `inst0`,
                    `j0`, `om0`, `oms0`, `q0`, `qlast`, `qs`, `s0`, `stk0`, `tn0`, `vs_out`] >>
          simp[]) >>
      qpat_assum `create_halt_exempt _ fn0 s0`
        (EXISTS_TAC o hd o snd o strip_comb o concl) >>
      simp[] >> rpt gen_tac >> strip_tac >> simp[] >>
      DISJ1_TAC >>
      rename1 `raw_reachable (vs_out with vs_gas_readings := gs) (stage 7) reached_fn j reached` >>
      qexistsl [`entry`, `stage`, `gs`, `reached_fn`, `j`, `reached`] >>
      simp[Abbr `C0`] >> metis_tac[])
  >- (mp_tac (Q.INST [`fuel_map` |-> `I`, `D` |-> `D`,
                      `C` |-> `unit.cu_context`, `C'` |-> `C0`, `vs` |-> `vs`,
                      `vs'` |-> `vs`]
        ctx_sim_fuel_exhalt_back) >> impl_tac >- simp[] >> disch_then ACCEPT_TAC) >>
  rpt strip_tac >> metis_tac[]
QED

Finalise o1_pipeline_stage_facts_static_abort

Theorem run_venom_pipeline_fuel_static_abort:
  !lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
    unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\ o1_initial_state_ok vs_out /\
    vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
    (vs_out.vs_call_ctx.cc_static ==>
     !fn inst.
       MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
       ~MEM (Label "runtime_begin") inst.inst_operands) /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ?vs_in.
      raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==>
          raw_unit_memory_ok unit.cu_context vs_in /\
          ptr_discipline lo unit.cu_context vs_in /\
          taint_within D unit.cu_context vs_in /\
          mem_inv dload_offset_ok unit.cu_context vs_in /\
          mem_inv dload_headroom_ok unit.cu_context vs_in ==>
          ctx_sim_fuel (cfg_norm_fuel out.po_unit.cu_context) D unit.cu_context
            out.po_unit.cu_context vs_in vs_out /\
          (!fuel post.
             run_context fuel unit.cu_context vs_in = Abort Revert_abort post ==>
             ?tpost.
               run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                 out.po_unit.cu_context vs_out = Abort Revert_abort tpost /\
               tpost.vs_returndata = post.vs_returndata) /\
          (o1_lowered_inv out.po_unit.cu_context vs_out \/
           (?eom.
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
                  ((?pre supply entry stage gs f j u.
                      run_pipeline_stages rpolicy
                        o1_pipeline_spec.ps_pre_walk_stages unit
                        (init_ir_supply unit) = SOME (pre,supply) /\
                      pre.cu_context.ctx_entry = SOME entry /\
                      stage 0 =
                      (prune_unit_fcg_unreachable pre
                         (fcg_analyze pre.cu_context)).cu_context /\
                      (!k. k < LENGTH o1_fn_passes ==>
                           ctx_pass_stage rpolicy (EL k o1_fn_passes)
                             (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                      (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                      (!k. k <= LENGTH o1_fn_passes ==>
                           EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                      stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                      raw_reachable (vs_out with vs_gas_readings := gs)
                        (stage 7) f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                      ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0
               s0) /\
          (!n. terminates (run_context n unit.cu_context vs_in) ==>
               ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u) /\
          !fuel.
            terminates (run_context fuel unit.cu_context vs_in) ==>
            terminates
              (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                 out.po_unit.cu_context vs_out)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `fmp_free_ctx unit.cu_context` by (irule source_fmp_free >> fs[]) >>
  qpat_assum `o1_pipeline rpolicy unit = SOME out`
    (assume_tac o REWRITE_RULE [o1PipelineCorrectTheory.o1_pipeline_def]) >>
  drule_all o1_pipeline_stage_facts_static_abort >>
  disch_then (mp_tac o CONJUNCT2 o CONJUNCT2) >>
  disch_then (qspecl_then [`fmp`, `vs_out`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `vs_in` strip_assume_tac) >>
  qexists_tac `vs_in` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `mem_inv raw_mem_ok unit.cu_context vs_in` by
    (qpat_x_assum `raw_unit_memory_ok _ _` mp_tac >>
     simp[raw_unit_memory_ok_def, mem_inv_def, raw_mem_ok_def]) >>
  `o1_src_inv D unit.cu_context vs_in` by
    (simp[o1_src_inv_def] >> qexists_tac `lo` >> simp[]) >>
  `o1_pre_walk_inv D unit.cu_context vs_in` by
    (irule o1_source_pre_walk_inv >> simp[]) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

Theorem run_venom_pipeline_correct_static_abort:
  !D lo rpolicy unit out vs_out fmp.
    o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
    unit_entry_no_params unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\ o1_initial_state_ok vs_out /\
    vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
    (vs_out.vs_call_ctx.cc_static ==>
     !fn inst.
       MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
       ~MEM (Label "runtime_begin") inst.inst_operands) /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ?vs_in.
      raw_variant fmp vs_in vs_out /\
      (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       taint_within D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in ==>
       ctx_sim D unit.cu_context out.po_unit.cu_context vs_in vs_out /\
       (o1_lowered_inv out.po_unit.cu_context vs_out \/
        (?eom.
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
               ((?pre supply entry stage gs f j u.
                   run_pipeline_stages rpolicy
                     o1_pipeline_spec.ps_pre_walk_stages unit
                     (init_ir_supply unit) = SOME (pre,supply) /\
                   pre.cu_context.ctx_entry = SOME entry /\
                   stage 0 =
                   (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).
                   cu_context /\
                   (!k. k < LENGTH o1_fn_passes ==>
                        ctx_pass_stage rpolicy (EL k o1_fn_passes)
                          (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                   (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                   (!k. k <= LENGTH o1_fn_passes ==>
                        EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                   stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                   raw_reachable (vs_out with vs_gas_readings := gs) (stage 7)
                     f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                   ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0 s0) /\
       !n. terminates (run_context n unit.cu_context vs_in) ==>
           ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all run_venom_pipeline_fuel_static_abort >>
  disch_then (qx_choose_then `vs_in` strip_assume_tac) >>
  qexists_tac `vs_in` >> conj_tac >- first_assum ACCEPT_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN (map_every assume_tac o CONJUNCTS))
  >- (DISJ1_TAC >> conj_tac
      >- metis_tac[ctx_sim_fuel_imp_ctx_sim] >> first_assum ACCEPT_TAC) >>
  DISJ2_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem run_venom_pipeline_run_bounded_static_abort:
  !lo rpolicy unit out cp fuel.
    o1_pipeline rpolicy unit = SOME out /\
    generate_context_plan out.po_unit.cu_context = SOME cp ==>
    ?fuel' M. !D vs_out fmp.
      (o1_source_unit_ok unit /\ unit_entry_no_params unit /\
       unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
       o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
       code_layout_valid vs_out /\
       (vs_out.vs_call_ctx.cc_static ==>
        !fn inst.
          MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
          ~MEM (Label "runtime_begin") inst.inst_operands) /\
       reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
       EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
       fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
       fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out) /\
      vs_out.vs_initial_fmp = n2w cp.cp_initial_fmp /\
      (!vs_in.
         raw_variant fmp vs_in vs_out ==>
         (raw_unit_memory_ok unit.cu_context vs_in /\
          ptr_discipline lo unit.cu_context vs_in /\
          taint_within D unit.cu_context vs_in /\
          mem_inv dload_offset_ok unit.cu_context vs_in /\
          mem_inv dload_headroom_ok unit.cu_context vs_in) /\
         terminates (run_context fuel unit.cu_context vs_in)) ==>
      venom_run_bounded fuel' M out.po_unit.cu_context vs_out \/
      ?vs_in.
        raw_variant fmp vs_in vs_out /\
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
                ((?pre supply entry stage gs f j u.
                    run_pipeline_stages rpolicy
                      o1_pipeline_spec.ps_pre_walk_stages unit
                      (init_ir_supply unit) = SOME (pre,supply) /\
                    pre.cu_context.ctx_entry = SOME entry /\
                    stage 0 =
                    (prune_unit_fcg_unreachable pre
                       (fcg_analyze pre.cu_context)).cu_context /\
                    (!k. k < LENGTH o1_fn_passes ==>
                         ctx_pass_stage rpolicy (EL k o1_fn_passes)
                           (o1_walk_view rpolicy k) (stage k) (stage (SUC k))) /\
                    (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
                    (!k. k <= LENGTH o1_fn_passes ==>
                         EVERY (o1_fn_row k) (stage k).ctx_functions) /\
                    stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
                    raw_reachable (vs_out with vs_gas_readings := gs) (stage 7)
                      f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                    ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0
             s0) /\
        (!n. terminates (run_context n unit.cu_context vs_in) ==>
             ?u. run_context n unit.cu_context vs_in = Abort ExHalt_abort u) /\
        !fuel.
          terminates (run_context fuel unit.cu_context vs_in) ==>
          terminates
            (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
               out.po_unit.cu_context vs_out)
Proof
  rpt gen_tac >> strip_tac >>
  qexistsl [`cfg_norm_fuel out.po_unit.cu_context fuel`, `2 * dimword (:256)`] >>
  rpt gen_tac >> strip_tac >>
  drule_all run_venom_pipeline_fuel_static_abort >>
  disch_then (qx_choose_then `vi` strip_assume_tac) >>
  qpat_x_assum `!vs_in. raw_variant fmp vs_in vs_out ==> _`
    (qspec_then `vi` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!D. dead_wf D ==> _` (qspec_then `D` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 (map_every assume_tac o CONJUNCTS) assume_tac)
  >- suspend "bounded" >>
  DISJ2_TAC >> qexists_tac `vi` >> asm_rewrite_tac []
QED

Resume run_venom_pipeline_run_bounded_static_abort[bounded]:
  DISJ1_TAC >>
  `terminates (run_context (cfg_norm_fuel out.po_unit.cu_context fuel)
                 out.po_unit.cu_context vs_out)` by
    (qpat_assum `ctx_sim_fuel _ D unit.cu_context _ vi vs_out`
       (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
     metis_tac[dead_result_rel_terminates]) >>
  `?Inv. codegen_reachability_package Inv out.po_unit.cu_context vs_out` by
    (qpat_x_assum `o1_lowered_inv _ _ \/ _` strip_assume_tac >>
     fs[o1_lowered_inv_def, mem_inv_def] >>
     metis_tac[]) >>
  metis_tac[venom_run_bounded_word_ceiling]
QED

Finalise run_venom_pipeline_run_bounded_static_abort

Theorem o1_pipeline_pre_dft_raw_code_end_offset_fixed:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
  unit_entry_no_params unit /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  LENGTH vs_out.vs_data_section < dimword (:256) DIV 2 /\
  v7 = (vs_out with vs_gas_readings := rds) /\
  vi = (v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  o1_pre_walk_inv D unit.cu_context vi /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
    unit.cu_context vi /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
    ~MEM (Label "code_end") inst.inst_operands) ==>
  code_end_offset_ok (raw_reachable v7) (stage 7)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_pre_walk_inv D unit.cu_context
     ((vs_out with vs_gas_readings := rds) with
       <|vs_fmp := fmp; vs_initial_fmp := fmp|>)` by
    (qpat_assum `v7 = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `vi = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `o1_inv D 0 (stage 0) vi` by
    (drule_all o1_pipeline_pre_dft_source_facts_static_abort_fixed >> simp[]) >>
  `unit_wf unit /\ ALL_DISTINCT (unit_label_namespace unit)` by
    (qpat_assum `o1PipelineCorrect$o1_pipeline _ _ = _`
       (mp_tac o MATCH_MP o1_driver_runs o REWRITE_RULE [o1PipelineCorrectTheory.o1_pipeline_def]) >>
     simp[]) >>
  `o1_ctx_shape unit.cu_context /\ ir_supply_inst_ok (init_ir_supply unit)` by
    (simp[init_ir_supply_inst_ok] >> metis_tac[o1_source_unit_ok_ctx_shape]) >>
  `vi.vs_vars = FEMPTY /\ ~vi.vs_halted` by fs[o1_initial_state_ok_def] >>
  `EVERY simplify_cfg_fn_ok unit.cu_context.ctx_functions /\
   EVERY (\f. EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit.cu_context.ctx_functions` by
    (fs[o1_pre_walk_inv_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[o1_fn_shape_def, SRULE [EVERY_MEM] simplify_cfg_fn_ok_no_phi]) >>
  `EVERY make_ssa_input_ok (stage 0).ctx_functions` by fs[o1_inv_def, o1_walk_src_inv_def] >>
  qpat_assum `!k. k < LENGTH _ ==> _`
    (qspec_then `0` (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def])) >>
  qpat_assum `stage 0 = _` (fn th =>
    drule_all (REWRITE_RULE [GSYM th]
      (Q.INST [`pre` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`]
        code_end_source_prefix_transport))) >> strip_tac >>
  `fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out` by simp[] >>
  drule_all o1_code_end_pre_dft_bound_fixed >> simp[]
QED

Theorem o1_pipeline_code_end_offset_ok_static_abort_fixed:
  o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\ o1_source_unit_ok unit /\
  unit_entry_no_params unit /\
  run_pipeline_stages rpolicy o1_pipeline_spec.ps_pre_walk_stages unit
    (init_ir_supply unit) = SOME (pre,t) /\
  pre.cu_context.ctx_entry = SOME entry /\
  stage 0 = (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context /\
  stage (LENGTH o1_fn_passes) = out.po_unit.cu_context /\
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  LENGTH vs_out.vs_data_section < dimword (:256) DIV 2 /\
  v7 = (vs_out with vs_gas_readings := rds) /\
  vi = (v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
  (!fuel. gas_res_rel (run_context fuel (stage 7) v7)
     (ev_context orc fuel (stage 7) vs_out)) /\
  (!p d fn inst s. ev_reachable orc vs_out (stage 7) p d fn inst s ==>
     ?ws. raw_reachable v7 (stage 7) fn inst (s with vs_gas_readings := ws)) /\
  (!fn inst s. raw_reachable vs_out (stage 8) fn inst s ==>
     ?p d. ev_reachable orc vs_out (stage 8) p d fn inst
            (s with vs_gas_readings := vs_out.vs_gas_readings)) /\
  o1_pre_walk_inv D unit.cu_context vi /\
  fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = vi.vs_code /\ s.vs_data_section = vi.vs_data_section)
    unit.cu_context vi /\
  (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
    ~MEM (Label "code_end") inst.inst_operands) ==>
  code_end_offset_ok
    (\ctx fn inst s. raw_reachable vs_out ctx fn inst s /\ ~in_static_abort_prefix fn s)
    out.po_unit.cu_context /\
  (code_end_offset_ok (raw_reachable vs_out) out.po_unit.cu_context \/
   !fuel. terminates (run_context fuel unit.cu_context vi) ==>
     ?u. run_context fuel unit.cu_context vi = Abort ExHalt_abort u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_pre_walk_inv D unit.cu_context
     ((vs_out with vs_gas_readings := rds) with
       <|vs_fmp := fmp; vs_initial_fmp := fmp|>)` by
    (qpat_assum `v7 = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `vi = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `code_end_offset_ok (raw_reachable v7) (stage 7)` by
    (drule_all o1_pipeline_pre_dft_raw_code_end_offset_fixed >> simp[]) >>
  `LENGTH o1_fn_passes = 9` by EVAL_TAC >>
  map_every (fn k =>
    qpat_assum `!k. k < LENGTH _ ==> _`
      (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def])) >>
    qpat_assum `!k. k <= LENGTH _ ==> o1_ctx_shape _`
      (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def]))) [`7`, `8`] >>
  qpat_assum `!k. k <= LENGTH _ ==> EVERY _ _`
    (qspec_then `7` (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def])) >>
  `EVERY wf_ssa (stage 7).ctx_functions` by fs[o1_fn_row_def, EVERY_MEM] >>
  `o1_pre 7 (stage 7) (stage 8)` by simp[o1_pre_def] >>
  `stage 9 = out.po_unit.cu_context` by fs[] >>
  qpat_assum `stage 9 = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `v7 = _` (fn th =>
    drule_all (PURE_REWRITE_RULE [GSYM th]
      (Q.INST [`vs_out` |-> `vs_out`, `rds` |-> `rds`] o1_code_end_dft_exit_fixed))) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (DISJ_CASES_THEN assume_tac)) >>
  (conj_tac >- first_assum ACCEPT_TAC)
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> rpt strip_tac >>
  `ctx_sim_fuel I D unit.cu_context (stage 7) vi v7` by
    (drule_all o1_pipeline_pre_dft_source_facts_static_abort_fixed >> simp[]) >>
  `dead_result_rel D (run_context fuel unit.cu_context vi)
     (run_context fuel (stage 7) v7)` by fs[ctx_sim_fuel_def] >>
  `terminates (run_context fuel (stage 7) v7)` by metis_tac[dead_result_rel_terminates] >>
  `?u. run_context fuel (stage 7) v7 = Abort ExHalt_abort u` by metis_tac[] >>
  Cases_on `run_context fuel unit.cu_context vi` >>
  gvs[dead_result_rel_def] >> rename1 `reason <> Revert_abort` >>
  Cases_on `reason` >> gvs[]
QED

Theorem o1_pipeline_code_end_offset_ok_static_abort:
  !D lo rpolicy unit out vs_out fmp.
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    o1_source_unit_ok unit /\ unit_entry_no_params unit /\
    unit_defs_reach_uses unit /\ unit_fmp_unsealed unit /\
    o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
    code_layout_valid vs_out /\
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fixed_region_reserved lo unit.cu_context /\ dead_wf D /\
    (!fn inst. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) ==>
               ~MEM (Label "code_end") inst.inst_operands) /\
    LENGTH vs_out.vs_data_section < dimword (:256) DIV 2 /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs_out ==>
    ?vs_in. raw_variant fmp vs_in vs_out /\
      (raw_unit_memory_ok unit.cu_context vs_in /\
       ptr_discipline lo unit.cu_context vs_in /\
       taint_within D unit.cu_context vs_in /\
       mem_inv dload_offset_ok unit.cu_context vs_in /\
       mem_inv dload_headroom_ok unit.cu_context vs_in /\
       mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                               s.vs_code = vs_in.vs_code /\
                               s.vs_data_section = vs_in.vs_data_section)
         unit.cu_context vs_in ==>
       code_end_offset_ok
         (\ctx fn inst s. raw_reachable vs_out ctx fn inst s /\
                          ~in_static_abort_prefix fn s)
         out.po_unit.cu_context /\
       (code_end_offset_ok (raw_reachable vs_out) out.po_unit.cu_context \/
        !fuel. terminates (run_context fuel unit.cu_context vs_in) ==>
               ?u. run_context fuel unit.cu_context vs_in = Abort ExHalt_abort u))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out`
    (assume_tac o REWRITE_RULE [o1PipelineCorrectTheory.o1_pipeline_def]) >>
  drule o1_driver_runs >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by metis_tac[o1_source_unit_ok_ctx_shape] >>
  `ir_supply_inst_ok (init_ir_supply unit)` by simp[init_ir_supply_inst_ok] >>
  drule_all o1_pre_walk_rows >> strip_tac >>
  drule_all o1_pre_walk_sim_static_abort >> strip_tac >>
  `ALL_DISTINCT (unit_label_namespace pre)` by metis_tac[unit_labels_wf_namespace] >>
  mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`]
    o1_ctx_shape_prune) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`unit` |-> `pre`, `fcg` |-> `fcg_analyze pre.cu_context`,
    `entry` |-> `entry`] o1_walk_callee_first) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC))) >>
  strip_tac >>
  fs[run_callee_first_def] >>
  drule_at (Pos (el 3)) (Q.INST [`R` |-> `o1_fn_row`] o1_schedule_stages) >>
  impl_tac
  >- fs[o1_fn_passes_steps, o1_step_contracts_from_rows, o1_prune_every] >>
  strip_tac >>
  `!k. k < LENGTH o1_fn_passes ==>
      ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
        (stage k) (stage (SUC k))` by
    (rpt strip_tac >> first_x_assum drule >> simp[o1_walk_view_def]) >>
  `(!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
   (!k. k <= LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions)` by
    (conj_tac >> rpt strip_tac >>
     qpat_assum `!k. k <= LENGTH _ ==> o1_ctx_shape _ /\ _` (qspec_then `k` mp_tac) >>
     simp[]) >>
  `LENGTH o1_fn_passes = 9` by EVAL_TAC >>
  qpat_assum `!k. k < LENGTH _ ==> ctx_pass_stage rpolicy _ (o1_walk_view _ _) _ _`
    (qspec_then `7` (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def])) >>
  qpat_assum `!k. k <= LENGTH _ ==> o1_ctx_shape _`
    (qspec_then `7` (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def])) >>
  map_every (fn k =>
    qpat_assum `!k. k <= LENGTH _ ==> EVERY _ _`
      (qspec_then k (assume_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def])))
    [`7`, `8`] >>
  `o1_pre 7 (stage 7) (stage 8)` by simp[o1_pre_def] >>
  `EVERY wf_ssa (stage 7).ctx_functions` by fs[o1_fn_row_def, EVERY_MEM] >>
  drule_all dft_stage_fn_rel >> strip_tac >>
  drule_all dft_ctx_gas_replay_witness >>
  disch_then (qspec_then `vs_out`
    (qx_choosel_then [`orc`, `rds`] strip_assume_tac)) >>
  qabbrev_tac `v7 = vs_out with vs_gas_readings := rds` >>
  qabbrev_tac `vi = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  qexists_tac `vi` >> conj_tac
  >- simp[Abbr `vi`, Abbr `v7`, raw_variant_def, gas_variant_def,
          venom_state_component_equality] >>
  strip_tac >>
  `mem_inv raw_mem_ok unit.cu_context vi` by
    (simp[raw_unit_memory_ok_mem_inv] >> rpt strip_tac >>
     fs[raw_unit_memory_ok_def] >>
     metis_tac[contextRawReachableTheory.raw_reachable_least]) >>
  `fmp_free_ctx unit.cu_context` by (irule source_fmp_free >> fs[]) >>
  `o1_src_inv D unit.cu_context vi` by
    (simp[o1_src_inv_def] >> qexists_tac `lo` >> simp[]) >>
  `o1_pre_walk_inv D unit.cu_context vi` by
    (irule o1_source_pre_walk_inv >> simp[]) >>
  mp_tac (Q.INST [`D` |-> `D`, `rpolicy` |-> `rpolicy`, `unit` |-> `unit`,
    `out` |-> `out`, `vi` |-> `vi`, `v7` |-> `v7`, `pre` |-> `pre`,
    `stage` |-> `stage`, `t` |-> `t`, `entry` |-> `entry`,
    `vs_out` |-> `vs_out`, `rds` |-> `rds`, `orc` |-> `orc`, `fmp` |-> `fmp`]
    o1_pipeline_code_end_offset_ok_static_abort_fixed) >>
  simp[Abbr `vi`, Abbr `v7`] >> metis_tac[]
QED
