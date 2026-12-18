(* Static O1 uses one source oracle for simulation, requests and memory. *)
Theory o1StaticPipelineCompose
Ancestors
  o1ContractMakeSsaReplay
  o1PipelineCompose o1PassContract o1ContractMakeSsa o1ContractLowerDloadStage
  o1ContractConcretize o1ContractFmpLowering o1ContractSimplifyCfg o1ContractSue
  o1ContractCfgNorm o1LowerDloadRequests o1RequestContract dftWaveStaticGasContract
  o1DftStageSsa dftContractGas dftGasOracleDefs contextRawReachable o1ComposeSupport o1PassLift unitTransformDefs
  unitShapeDefs unitMemInv ptrDiscipline lowerDloadDefs venomPassSchedule
  venomState venomInst venomExecSemantics staticAbortDefs list rich_list
  requestCutTraceRoute jointRequestCut frameJointTransition venomRunBounded
  createHaltRun venomWf

Theorem ctx_sim_abort_rq_I_trans[local]:
  dead_wf D /\
  ctx_sim_fuel I D A B a b /\ ctx_abort_rq D A B a b /\
  ctx_sim_fuel I D B C b c /\ ctx_abort_rq D B C b c ==>
  ctx_sim_fuel I D A C a c /\ ctx_abort_rq D A C a c
Proof
  strip_tac >>
  `ctx_sim_fuel (I o I) D A C a c` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  fs[combinTheory.I_o_ID] >> metis_tac[ctx_abort_rq_trans]
QED

(* The prefix up to DFT keeps the readings chosen by the caller. *)
Theorem o1_walk_pre_dft_stage_facts_static_abort_payload[local]:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out ==>
    o1_inv D 0 (stage 0)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
    ctx_sim_fuel I D (stage 0) (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    ctx_abort_rq D (stage 0) (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    o1_inv D 1 (stage 1)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 2 (stage 2)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 3 (stage 3)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 4 (stage 4) (vs_out with vs_gas_readings := rds) /\
    o1_inv D 5 (stage 5) (vs_out with vs_gas_readings := rds) /\
    o1_inv D 6 (stage 6) (vs_out with vs_gas_readings := rds) /\
    o1_inv D 7 (stage 7) (vs_out with vs_gas_readings := rds) /\
    (!fuel fuel' post tpost.
       run_context fuel (stage 0) ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
       run_context fuel' (stage 7) (vs_out with vs_gas_readings := rds) = Abort Revert_abort tpost ==>
       tpost.vs_returndata = post.vs_returndata)
Proof
  strip_tac >> simp[LET_THM] >>
  qabbrev_tac `v7 = vs_out with vs_gas_readings := rds` >>
  qabbrev_tac `v3 = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  strip_tac >>
  drule o1_walk_stages_max_live_eom >> disch_tac >>
  `LENGTH o1_fn_passes = 9` by EVAL_TAC >>
  `!k. k < 9 ==> o1_pre k (stage k) (stage (SUC k))` by
    (rw[o1_pre_def] >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `!k. k < LENGTH o1_fn_passes ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >>
  qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape _`
    (fn th => assume_tac th >> map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def]
        (Q.SPEC n th))) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  qpat_x_assum `!k. k < 9 ==> o1_pre _ _ _`
    (fn th => assume_tac th >> map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC n th)))
      [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >>
  `code_layout_valid v7` by
    (qpat_assum `code_layout_valid vs_out`
       (mp_tac o REWRITE_RULE [code_layout_valid_def]) >>
     simp[Abbr `v7`, code_layout_valid_def]) >>
  `code_layout_valid v3` by
    (qpat_assum `code_layout_valid v7`
       (mp_tac o REWRITE_RULE [code_layout_valid_def]) >>
     simp[Abbr `v3`, code_layout_valid_def]) >>
  `o1_initial_state_ok v7 /\ v7.vs_fmp = v7.vs_initial_fmp /\
   v7.vs_initial_fmp = vs_out.vs_initial_fmp` by
    fs[Abbr `v7`, o1_initial_state_ok_def] >>
  `o1_initial_state_ok v3 /\ v3.vs_fmp = v3.vs_initial_fmp /\
   v3.vs_initial_fmp = fmp` by
    fs[Abbr `v3`, o1_initial_state_ok_def] >>
  `o1_inv D 0 (stage 0) v3` by fs[Abbr `v3`, Abbr `v7`] >>
  `max_live_eom (stage 3) = max_live_eom (stage 9) /\
   max_live_eom (stage 4) = max_live_eom (stage 9)` by
    (qpat_x_assum `!j. _ <= LENGTH o1_fn_passes ==> max_live_eom _ = _`
      (fn th => map_every
        (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def]
          (Q.SPEC n th))) [`1`, `6`]) >> metis_tac[]) >>
  `fmp_variant_room (SOME fmp) (stage 9) vs_out` by fs[] >>
  `fmp_variant_room NONE (stage 3) v3` by
    (mp_tac (Q.INST [`C` |-> `stage 9`, `C'` |-> `stage 3`,
      `target` |-> `vs_out`, `target'` |-> `v7`, `raw` |-> `v3`,
      `fmp` |-> `fmp`] fmp_variant_room_transport) >> simp[]) >>
  `fmp_variant_room (SOME fmp) (stage 4) v7` by fs[fmp_variant_room_def] >>
  `!eom. max_live_eom (stage 3) = SOME eom ==> eom < 2 ** 254` by
    (fs[fmp_variant_room_def] >> metis_tac[]) >>
  `ctx_sim_fuel I D (stage 0) (stage 1) v3 v3 /\
   o1_inv D 1 (stage 1) v3` by
    (mp_tac (Q.SPECL [`stage 0`, `stage 1`, `v3`] o1_static_stage_make_ssa_1) >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `ctx_sim_fuel I D (stage 1) (stage 2) v3 v3 /\
   o1_inv D 2 (stage 2) v3` by
    (mp_tac (Q.SPECL [`stage 1`, `stage 2`, `v3`] o1_static_stage_lower_dload) >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `ctx_sim_fuel I D (stage 2) (stage 3) v3 v3 /\
   ctx_abort_rq D (stage 2) (stage 3) v3 v3 /\ o1_inv D 3 (stage 3) v3` by
    (mp_tac (Q.SPECL [`stage 2`, `stage 3`, `v3`]
       o1_static_stage_concretize_mem_loc_headroom) >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `ctx_abort_rq D (stage 0) (stage 1) v3 v3` by
    (`ctx_bisim (stage 0) (stage 1)` by
       (irule make_ssa_stage_bisim >>
        fs[o1_inv_def, o1_walk_src_inv_def] >> metis_tac[]) >>
     irule ctx_bisim_ctx_abort_rq >>
     gvs[o1_initial_state_ok_def, ctx_pass_stage_def]) >>
  `ctx_abort_rq D (stage 1) (stage 2) v3 v3` by
    (irule lower_dload_stage_abort_rq_static >>
     fs[o1_inv_def] >> metis_tac[]) >>
  `ctx_sim_fuel I D (stage 0) (stage 3) v3 v3 /\
   ctx_abort_rq D (stage 0) (stage 3) v3 v3` by
    metis_tac[ctx_sim_abort_rq_I_trans] >>
  `o1_static_inv D (stage 3) v3` by fs[o1_inv_def] >>
  mp_tac (Q.INST [`C` |-> `stage 3`, `C'` |-> `stage 4`,
    `vs` |-> `v3`, `vs'` |-> `v7`, `D` |-> `D`, `fmp` |-> `fmp`,
    `rpolicy` |-> `rpolicy`] fmpStageRootRoomTheory.fmp_stage_installed_root_room) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >>
  `ctx_sim_fuel I D (stage 3) (stage 4) v3 v7 /\
   ctx_abort_rq D (stage 3) (stage 4) v3 v7 /\ o1_inv D 4 (stage 4) v7` by
    (mp_tac (Q.INST [`C` |-> `stage 3`, `C'` |-> `stage 4`, `vs'` |-> `v7`]
        o1_static_stage_fmp_lowering_fixed) >>
     simp[Abbr `v3`] >> metis_tac[]) >>
  `ctx_sim_fuel I D (stage 4) (stage 5) v7 v7 /\ o1_inv D 5 (stage 5) v7` by
    (mp_tac (Q.SPECL [`stage 4`, `stage 5`, `v7`] o1_static_stage_make_ssa_2) >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `ctx_sim_fuel I D (stage 5) (stage 6) v7 v7 /\ o1_inv D 6 (stage 6) v7` by
    (mp_tac (Q.SPECL [`stage 5`, `stage 6`, `v7`] o1_static_stage_simplify_cfg) >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `ctx_sim_fuel I D (stage 6) (stage 7) v7 v7 /\ o1_inv D 7 (stage 7) v7` by
    (mp_tac (Q.SPECL [`stage 6`, `stage 7`, `v7`] o1_static_stage_sue) >>
     simp[pass_fuel_def, o1_fn_passes_def]) >>
  `ctx_abort_rq D (stage 4) (stage 5) v7 v7 /\
   ctx_abort_rq D (stage 5) (stage 6) v7 v7 /\
   ctx_abort_rq D (stage 6) (stage 7) v7 v7` by
    (`ctx_bisim (stage 4) (stage 5)` by
       (irule make_ssa_stage_bisim >> fs[o1_inv_def] >> metis_tac[]) >>
     `EVERY simplify_cfg_fn_ok (stage 5).ctx_functions` by
       (qpat_x_assum `o1_ctx_shape (stage 5)` mp_tac >>
        qpat_x_assum `o1_inv D 5 (stage 5) v7` mp_tac >>
        rpt (pop_assum kall_tac) >>
        simp[o1_ctx_shape_def, o1_inv_def, o1_ssa_inv_def, EVERY_MEM] >>
        rpt strip_tac >> irule simplify_cfg_fn_ok_ssa >>
        metis_tac[o1_fn_shape_def]) >>
     `ctx_bisim (stage 5) (stage 6)` by
       (irule simplify_cfg_stage_bisim >> metis_tac[]) >>
     `ctx_bisim (stage 6) (stage 7)` by
       (irule sue_stage_bisim >> fs[o1_inv_def, o1_ssa_inv_def, o1_pre_def] >>
        metis_tac[]) >>
     rpt conj_tac >> irule ctx_bisim_ctx_abort_rq >>
     gvs[o1_initial_state_ok_def, ctx_pass_stage_def]) >>
  `ctx_sim_fuel I D (stage 0) (stage 7) v3 v7 /\
   ctx_abort_rq D (stage 0) (stage 7) v3 v7` by
    metis_tac[ctx_sim_abort_rq_I_trans] >>
  qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> EVERY _ _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def]
        (Q.SPEC n th))) [`0`, `1`, `2`, `4`, `5`, `6`]) >>
  `!fuel fuel' post tpost.
    run_context fuel (stage 0) v3 = Abort Revert_abort post /\
    run_context fuel' (stage 7) v7 = Abort Revert_abort tpost ==>
    tpost.vs_returndata = post.vs_returndata` suffices_by
    fs[Abbr `v3`, Abbr `v7`] >>
  rpt strip_tac >>
  let
    fun row (k, ctx, ctx', vs) =
      drule_all_then strip_assume_tac
        (SIMP_RULE (srw_ss()) [o1_fn_passes_def, pass_fuel_def]
          (Q.INST [`k` |-> k, `rp` |-> `rpolicy`, `D` |-> `D`,
                   `C` |-> ctx, `C'` |-> ctx', `vs` |-> vs]
            o1_deterministic_row_revert_payload))
  in
    map_every row
      [(`0`, `stage 0`, `stage 1`, `v3`),
       (`1`, `stage 1`, `stage 2`, `v3`),
       (`2`, `stage 2`, `stage 3`, `v3`)] >>
    qpat_assum `Abbrev (v3 = _)` (fn v3_def =>
      drule_all_then strip_assume_tac
        (SIMP_RULE (srw_ss()) [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] v3_def)]
          (Q.INST [`C` |-> `stage 3`, `C'` |-> `stage 4`, `vs'` |-> `v7`]
            fmp_lowering_stage_revert_payload))) >>
    map_every row
      [(`4`, `stage 4`, `stage 5`, `v7`),
       (`5`, `stage 5`, `stage 6`, `v7`),
       (`6`, `stage 6`, `stage 7`, `v7`)]
  end >>
  rename1 `run_context fuel (stage 7) v7 = Abort Revert_abort final` >>
  `tpost = final` by (irule run_context_revert_unique >> metis_tac[]) >>
  fs[]
QED

Theorem o1_walk_pre_dft_stage_facts_static_abort_fixed:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out ==>
    o1_inv D 0 (stage 0)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
    ctx_sim_fuel I D (stage 0) (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    ctx_abort_rq D (stage 0) (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    o1_inv D 1 (stage 1)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 2 (stage 2)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 3 (stage 3)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    o1_inv D 4 (stage 4) (vs_out with vs_gas_readings := rds) /\
    o1_inv D 5 (stage 5) (vs_out with vs_gas_readings := rds) /\
    o1_inv D 6 (stage 6) (vs_out with vs_gas_readings := rds) /\
    o1_inv D 7 (stage 7) (vs_out with vs_gas_readings := rds)
Proof
  ntac 2 strip_tac >>
  drule_all o1_walk_pre_dft_stage_facts_static_abort_payload >> simp[]
QED

Theorem o1_walk_pre_dft_sim_static_abort_fixed:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out ==>
    o1_inv D 0 (stage 0)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) /\
    fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
    ctx_sim_fuel I D (stage 0) (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    (!fuel fuel' post tpost.
       run_context fuel (stage 0) ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>) = Abort Revert_abort post /\
       run_context fuel' (stage 7) (vs_out with vs_gas_readings := rds) = Abort Revert_abort tpost ==>
       tpost.vs_returndata = post.vs_returndata) /\
    ctx_abort_rq D (stage 0) (stage 7)
      ((vs_out with vs_gas_readings := rds) with
        <|vs_fmp := fmp; vs_initial_fmp := fmp|>)
      (vs_out with vs_gas_readings := rds) /\
    o1_inv D 7 (stage 7) (vs_out with vs_gas_readings := rds)
Proof
  ntac 2 strip_tac >>
  drule_all o1_walk_pre_dft_stage_facts_static_abort_payload >> simp[] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

Theorem o1_cfg_norm_after_dft_static_abort[local]:
  ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) view C8 C9 /\
  o1_ctx_shape C8 /\ EVERY wf_ssa C8.ctx_functions /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  ctx_sim_fuel I D C7 C8 v7 vs_out /\ ctx_abort_rq D C7 C8 v7 vs_out /\
  (o1_lowered_inv C8 vs_out \/
   ((?eom. max_live_eom C8 = SOME eom /\
      mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                lowered_mem_fact eom ctx fn inst s) C8 vs_out) /\
    !fuel. terminates (run_context fuel C7 v7) ==>
           ?u. run_context fuel C7 v7 = Abort ExHalt_abort u)) ==>
  ctx_sim_fuel (cfg_norm_fuel C9) D C7 C9 v7 vs_out /\
  ctx_abort_rq D C7 C9 v7 vs_out /\
  (o1_lowered_inv C9 vs_out \/
   ((?eom. max_live_eom C9 = SOME eom /\
      mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                lowered_mem_fact eom ctx fn inst s) C9 vs_out) /\
    !fuel. terminates (run_context fuel C7 v7) ==>
           ?u. run_context fuel C7 v7 = Abort ExHalt_abort u))
Proof
  disch_then (fn th => map_every ASSUME_TAC (CONJUNCTS th)) >>
  `ctx_sim_fuel (cfg_norm_fuel C9) D C8 C9 vs_out vs_out /\
   ctx_abort_rq D C8 C9 vs_out vs_out` by
    (conj_tac
     >- (rw[ctx_sim_fuel_def] >> irule cfg_norm_stage_run_fuel >>
         fs[o1_initial_state_ok_def] >> metis_tac[]) >>
     irule ctx_bisim_ctx_abort_rq >> fs[o1_initial_state_ok_def] >>
     metis_tac[cfg_norm_stage_bisim, ctx_pass_stage_def]) >>
  `ctx_sim_fuel (cfg_norm_fuel C9 o I) D C7 C9 v7 vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  conj_tac >- metis_tac[combinTheory.I_o_ID] >>
  conj_tac >- metis_tac[ctx_abort_rq_trans] >>
  `max_live_eom C9 = max_live_eom C8` by metis_tac[cfg_norm_stage_max_live_eom] >>
  qpat_x_assum `o1_lowered_inv C8 vs_out \/ _` strip_assume_tac
  >- (disj1_tac >> fs[o1_lowered_inv_def] >>
      irule cfg_norm_stage_mem_inv >>
      fs[o1_initial_state_ok_def] >>
      metis_tac[mem_corr_closed_rf_lowered_mem_fact]) >>
  disj2_tac >> fs[] >>
  irule cfg_norm_stage_mem_inv_lowered_abort >>
  fs[o1_initial_state_ok_def] >> metis_tac[]
QED

Theorem o1_walk_dft_exit_static_abort_fixed:
  ctx_pass_stage rp (CFP_Simple VP_DFT) dft_view C7 C8 /\ o1_pre 7 C7 C8 /\
  ctx_pass_stage rp (CFP_Simple VP_CFGNormalization) cfg_view C8 C9 /\
  o1_ctx_shape C7 /\ EVERY wf_ssa C7.ctx_functions /\ o1_ctx_shape C8 /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  (vs_out.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn C7.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs_out.vs_labels) /\
  (!fuel. gas_res_rel
    (run_context fuel C7 (vs_out with vs_gas_readings := rds))
    (ev_context orc fuel C7 vs_out)) /\
  (!fuel. gas_res_rel (run_context fuel C8 vs_out) (ev_context orc fuel C8 vs_out)) /\
  (!p d fn inst t. ev_reachable orc vs_out C7 p d fn inst t ==>
     ?ws. raw_reachable (vs_out with vs_gas_readings := rds) C7 fn inst
              (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable vs_out C8 fn inst t ==>
     ?p d. ev_reachable orc vs_out C8 p d fn inst
              (t with vs_gas_readings := vs_out.vs_gas_readings)) /\
  o1_lowered_inv C7 (vs_out with vs_gas_readings := rds) ==>
  ctx_sim_fuel (cfg_norm_fuel C9) D C7 C9 (vs_out with vs_gas_readings := rds) vs_out /\
  (!fuel fuel' post tpost.
     run_context fuel C7 (vs_out with vs_gas_readings := rds) = Abort Revert_abort post /\
     run_context fuel' C9 vs_out = Abort Revert_abort tpost ==>
     tpost.vs_returndata = post.vs_returndata) /\
  ctx_abort_rq D C7 C9 (vs_out with vs_gas_readings := rds) vs_out /\
  (o1_lowered_inv C9 vs_out \/
   ((?eom. max_live_eom C9 = SOME eom /\
      mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                lowered_mem_fact eom ctx fn inst s) C9 vs_out) /\
    !fuel. terminates (run_context fuel C7 (vs_out with vs_gas_readings := rds)) ==>
           ?u. run_context fuel C7 (vs_out with vs_gas_readings := rds) = Abort ExHalt_abort u))
Proof
  strip_tac >> drule_all dft_stage_fn_rel >> strip_tac >>
  `EVERY wf_ssa C8.ctx_functions` by
    (irule dft_stage_wf_ssa >> metis_tac[]) >>
  `ctx_labels_bound C7 vs_out.vs_labels` by
    (irule dft_ctx_labels_bound >> simp[]) >>
  `C8.ctx_global_reserved = C7.ctx_global_reserved` by
    fs[ctx_pass_stage_def] >>
  mp_tac (Q.INST [`C` |-> `C7`, `C'` |-> `C8`, `vs'` |-> `vs_out`,
    `D` |-> `D`, `rds` |-> `rds`, `orc` |-> `orc`]
    dft_ctx_replay_gas_wave_static_abort) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all o1_cfg_norm_after_dft_static_abort >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[] >> rpt strip_tac >>
  `?mid. run_context fuel C8 vs_out = Abort Revert_abort mid` by
    (qpat_x_assum `ctx_sim_fuel I D C7 C8 _ _` mp_tac >>
     simp[ctx_sim_fuel_def] >> disch_then (qspec_then `fuel` mp_tac) >>
     simp[passSimulationDefsTheory.terminates_def] >>
     Cases_on `run_context fuel C8 vs_out` >> simp[dead_result_rel_def]) >>
  `mid.vs_returndata = post.vs_returndata` by
    (first_x_assum irule >> metis_tac[]) >>
  `?dst. run_context (cfg_norm_fuel C9 fuel) C9 vs_out = Abort Revert_abort dst /\
         dst.vs_returndata = mid.vs_returndata` by
    (irule cfg_norm_stage_revert_payload >>
     fs[o1_initial_state_ok_def] >> metis_tac[]) >>
  `tpost = dst` by (irule run_context_revert_unique >> metis_tac[]) >>
  simp[]
QED

Theorem o1_walk_stages_sim_static_abort:
  !fmp vs_out stage rpolicy.
    ((!k. k < LENGTH o1_fn_passes ==>
          ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
            (stage k) (stage (SUC k))) /\
     (!k. k ≤ LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
     !k. k ≤ LENGTH o1_fn_passes ==> EVERY (o1_fn_row k) (stage k).ctx_functions) /\
    o1_initial_state_ok vs_out /\ vs_out.vs_fmp = vs_out.vs_initial_fmp /\
    code_layout_valid vs_out /\
    (vs_out.vs_call_ctx.cc_static ==>
     !fn inst l.
       MEM fn (stage 7).ctx_functions /\ MEM inst (fn_insts fn) /\
       inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
       l IN FDOM vs_out.vs_labels) ==>
    ?vs_in.
      raw_variant fmp vs_in vs_out /\
      !D. dead_wf D ==>
          o1_inv D 0 (stage 0) vs_in /\
          fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
          ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D
            (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
          (!fuel post.
             run_context fuel (stage 0) vs_in = Abort Revert_abort post ==>
             ?tpost.
               run_context (cfg_norm_fuel (stage (LENGTH o1_fn_passes)) fuel)
                 (stage (LENGTH o1_fn_passes)) vs_out =
               Abort Revert_abort tpost /\
               tpost.vs_returndata = post.vs_returndata) /\
          (o1_lowered_inv (stage (LENGTH o1_fn_passes)) vs_out \/
           (?eom.
              max_live_eom (stage (LENGTH o1_fn_passes)) = SOME eom /\
              mem_inv
                (\ctx fn inst s.
                   in_static_abort_prefix fn s \/
                   lowered_mem_fact eom ctx fn inst s)
                (stage (LENGTH o1_fn_passes)) vs_out) /\
           !fuel.
             terminates (run_context fuel (stage 0) vs_in) ==>
             ?u. run_context fuel (stage 0) vs_in = Abort ExHalt_abort u) \/
          (?eom q0 evs qs qlast j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0
               h0.
             max_live_eom (stage (LENGTH o1_fn_passes)) = SOME eom /\
             joint_trace vs_out (stage (LENGTH o1_fn_passes)) q0 evs qs qlast /\
             j0 ≤ LENGTH evs /\
             EL j0 (q0::qs) =
             JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
             (!i stk PG G tn fn inst s oms om hs h.
                i < j0 /\
                EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
                lowered_mem_fact eom (stage (LENGTH o1_fn_passes)) fn inst s /\
                inst_create_size_ok inst s) /\
             ~lowered_mem_fact eom (stage (LENGTH o1_fn_passes)) fn0 inst0 s0 /\
             create_halt_exempt
               (\fn' i u.
                  lowered_mem_fact eom (stage (LENGTH o1_fn_passes)) fn' i u /\
                  ((?gs f j u.
                      raw_reachable (vs_out with vs_gas_readings := gs)
                        (stage 7) f j u /\ MEM j.inst_opcode [CREATE; CREATE2] /\
                      ~inst_create_size_ok j u) \/ inst_create_size_ok i u)) fn0
               s0) /\
          (!n. terminates (run_context n (stage 0) vs_in) ==>
               ?u. run_context n (stage 0) vs_in = Abort ExHalt_abort u) /\
          !fuel.
            terminates (run_context fuel (stage 0) vs_in) ==>
            terminates
              (run_context (cfg_norm_fuel (stage (LENGTH o1_fn_passes)) fuel)
                 (stage (LENGTH o1_fn_passes)) vs_out)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH o1_fn_passes = 9` by simp[o1_fn_passes_def] >>
  qpat_assum `!k. k < LENGTH o1_fn_passes ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`7`, `8`]) >>
  qpat_assum `!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`7`, `8`, `9`]) >>
  `EVERY wf_ssa (stage 7).ctx_functions` by
    (qpat_assum `!k. k <= LENGTH o1_fn_passes ==> EVERY _ _`
       (fn th => mp_tac (SIMP_RULE (srw_ss())
         [o1_fn_passes_def, o1_fn_row_def, EVERY_MEM] (Q.SPEC `7` th))) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `o1_pre 7 (stage 7) (stage 8)` by
    (rw[o1_pre_def] >> first_x_assum irule >> simp[]) >>
  drule_all dft_stage_fn_rel >> strip_tac >>
  `EVERY wf_ssa (stage 8).ctx_functions` by
    (irule dft_stage_wf_ssa >> metis_tac[]) >>
  `ctx_labels_bound (stage 7) vs_out.vs_labels` by
    (irule dft_ctx_labels_bound >> simp[]) >>
  `(stage 8).ctx_global_reserved = (stage 7).ctx_global_reserved` by
    fs[ctx_pass_stage_def] >>
  mp_tac (Q.INST [`C` |-> `stage 7`, `C'` |-> `stage 8`, `s` |-> `vs_out`]
    dft_ctx_gas_replay_witness) >>
  impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`orc`, `rds`] strip_assume_tac) >>
  qabbrev_tac `v7 = vs_out with vs_gas_readings := rds` >>
  qabbrev_tac `v0 = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  qexists_tac `v0` >>
  conj_tac >-
    simp[Abbr `v0`, Abbr `v7`, raw_variant_def, gas_variant_def,
         venom_state_component_equality] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  suspend "replay"
QED

Resume o1_walk_stages_sim_static_abort[replay]:
  mp_tac (Q.INST [`rds` |-> `rds`] o1_walk_pre_dft_sim_static_abort_fixed) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `Abbrev (v7 = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (v0 = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_lowered_inv (stage 7) v7` by fs[o1_inv_def, o1_ssa_inv_def] >>
  mp_tac (Q.INST [`C` |-> `stage 7`, `C'` |-> `stage 8`, `vs'` |-> `vs_out`,
    `D` |-> `D`, `rds` |-> `rds`, `orc` |-> `orc`]
    dft_ctx_replay_gas_wave_witness) >>
  qpat_assum `Abbrev (v7 = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_sim_fuel I D (stage 0) (stage 8) v0 vs_out` by
    (`ctx_sim_fuel (I o I) D (stage 0) (stage 8) v0 vs_out`
       suffices_by simp[combinTheory.I_o_ID] >>
     irule ctx_sim_fuel_trans >> metis_tac[]) >>
  `ctx_sim_fuel (cfg_norm_fuel (stage 9)) D (stage 8) (stage 9) vs_out vs_out` by
    (rw[ctx_sim_fuel_def] >> irule cfg_norm_stage_run_fuel >>
     fs[o1_initial_state_ok_def] >> metis_tac[]) >>
  `ctx_sim_fuel (cfg_norm_fuel (stage 9)) D (stage 0) (stage 9) v0 vs_out` by
    (`ctx_sim_fuel (cfg_norm_fuel (stage 9) o I) D (stage 0) (stage 9) v0 vs_out`
       suffices_by simp[combinTheory.I_o_ID] >>
     irule ctx_sim_fuel_trans >> metis_tac[]) >>
  qpat_assum `LENGTH o1_fn_passes = 9` (fn th => PURE_REWRITE_TAC [th]) >>
  suspend "end_to_end"
QED

Resume o1_walk_stages_sim_static_abort[end_to_end]:
  `!fuel post. run_context fuel (stage 0) v0 = Abort Revert_abort post ==>
     ?tpost. run_context (cfg_norm_fuel (stage 9) fuel) (stage 9) vs_out =
       Abort Revert_abort tpost /\ tpost.vs_returndata = post.vs_returndata` by
    (rpt strip_tac >>
     `terminates (run_context fuel (stage 0) v0)` by
       simp[passSimulationDefsTheory.terminates_def] >>
     `?a. run_context fuel (stage 7) v7 = Abort Revert_abort a` by
       (qpat_assum `ctx_sim_fuel I D (stage 0) (stage 7) v0 v7`
          (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
        Cases_on `run_context fuel (stage 7) v7` >> simp[dead_result_rel_def]) >>
     `?b. run_context fuel (stage 8) vs_out = Abort Revert_abort b` by
       (qpat_assum `ctx_sim_fuel I D (stage 0) (stage 8) v0 vs_out`
          (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
        Cases_on `run_context fuel (stage 8) vs_out` >> simp[dead_result_rel_def]) >>
     `?tpost. run_context (cfg_norm_fuel (stage 9) fuel) (stage 9) vs_out =
        Abort Revert_abort tpost /\ tpost.vs_returndata = b.vs_returndata` by
       (irule cfg_norm_stage_revert_payload >> fs[o1_initial_state_ok_def] >>
        metis_tac[]) >>
     `a.vs_returndata = post.vs_returndata` by metis_tac[] >>
     `b.vs_returndata = a.vs_returndata` by metis_tac[] >>
     metis_tac[]) >>
  `(!fuel. terminates (run_context fuel (stage 7) v7) ==>
       ?u. run_context fuel (stage 7) v7 = Abort ExHalt_abort u) ==>
    !fuel. terminates (run_context fuel (stage 0) v0) ==>
       ?u. run_context fuel (stage 0) v0 = Abort ExHalt_abort u` by
    (rpt strip_tac >>
     `dead_result_rel D (run_context fuel (stage 0) v0)
                        (run_context fuel (stage 7) v7)` by fs[ctx_sim_fuel_def] >>
     `terminates (run_context fuel (stage 7) v7)` by metis_tac[dead_result_rel_terminates] >>
     `?u. run_context fuel (stage 7) v7 = Abort ExHalt_abort u` by metis_tac[] >>
     Cases_on `run_context fuel (stage 0) v0` >>
     gvs[dead_result_rel_def] >> rename1 `reason <> Revert_abort` >>
     Cases_on `reason` >> gvs[]) >>
  qpat_x_assum `(o1_lowered_inv (stage 8) vs_out \/ _) \/ _` strip_assume_tac
  >- suspend "plain"
  >- suspend "static"
  >> suspend "create"
QED

Resume o1_walk_stages_sim_static_abort[plain]:
  DISJ1_TAC >> simp[] >> DISJ1_TAC >>
  `max_live_eom (stage 9) = max_live_eom (stage 8)` by
    metis_tac[cfg_norm_stage_max_live_eom] >>
  fs[o1_lowered_inv_def] >>
  irule cfg_norm_stage_mem_inv >>
  fs[o1_initial_state_ok_def] >>
  metis_tac[mem_corr_closed_rf_lowered_mem_fact]
QED

Resume o1_walk_stages_sim_static_abort[static]:
  DISJ1_TAC >> simp[] >> DISJ2_TAC >>
  `max_live_eom (stage 9) = max_live_eom (stage 8)` by
    metis_tac[cfg_norm_stage_max_live_eom] >>
  qexists_tac `eom` >> simp[] >>
  irule cfg_norm_stage_mem_inv_lowered_abort >>
  fs[o1_initial_state_ok_def] >> metis_tac[]
QED

Resume o1_walk_stages_sim_static_abort[create]:
  qabbrev_tac `X = ?gs f j u.
    raw_reachable (vs_out with vs_gas_readings := gs) (stage 7) f j u /\
    MEM j.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok j u` >>
  `!fuel. terminates (run_context fuel (stage 0) v0) ==>
     ?u. run_context fuel (stage 0) v0 = Abort ExHalt_abort u` by metis_tac[] >>
  `mem_inv (\ctx fn inst s. create_halt_exempt
       (\fn' i u. lowered_mem_fact eom ctx fn' i u /\ (X \/ inst_create_size_ok i u)) fn s \/
       lowered_mem_fact eom ctx fn inst s) (stage 8) vs_out` by
    (qpat_x_assum `mem_inv _ (stage 8) vs_out`
       (map_every assume_tac o CONJUNCTS o BETA_RULE o REWRITE_RULE [mem_inv_raw_reachable]) >>
     PURE_REWRITE_TAC [mem_inv_raw_reachable] >> BETA_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!fn inst s. raw_reachable _ _ _ _ _ ==> _` drule >> strip_tac
     >- (DISJ1_TAC >> irule create_halt_exempt_mono >> conj_tac
         >- (`MEM fn (stage 8).ctx_functions` by metis_tac[raw_reachable_members] >>
             `fn_inst_wf fn` by metis_tac[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
             fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
         qpat_assum `create_halt_exempt _ fn s`
           (EXISTS_TAC o hd o snd o strip_comb o concl) >>
         simp[] >> rpt gen_tac >> strip_tac >> simp[] >>
         DISJ1_TAC >> simp[Abbr `X`, Abbr `v7`] >>
         qexists_tac `rds` >> metis_tac[]) >>
     simp[]) >>
  qspecl_then [`X`, `vs_out`, `eom`, `stage 9`, `stage 8`,
    `o1_walk_view rpolicy 8`, `rpolicy`] mp_tac cfg_norm_create_exempt_join >>
  impl_tac >- fs[o1_initial_state_ok_def] >>
  strip_tac
  >- (DISJ1_TAC >> simp[] >> metis_tac[]) >>
  DISJ2_TAC >> rpt conj_tac
  >- (qexistsl [`eom'`, `q0`, `evs`, `qs`, `qlast`, `j0`, `stk0`, `PG0`,
              `G0`, `tn0`, `fn0`, `inst0`, `s0`, `oms0`, `om0`, `hs0`, `h0`] >>
      asm_rewrite_tac [] >>
      qpat_assum `create_halt_exempt _ fn0 s0` mp_tac >>
      unabbrev_all_tac >> SIMP_TAC (srw_ss()) []) >>
  rpt strip_tac >>
  qpat_assum `ctx_sim_fuel (cfg_norm_fuel (stage 9)) D (stage 0) (stage 9) _ _`
    (mp_tac o Q.SPEC `fuel` o REWRITE_RULE [ctx_sim_fuel_def]) >>
  metis_tac[dead_result_rel_terminates]
QED

Finalise o1_walk_stages_sim_static_abort
