(* Static O1 uses one source oracle for simulation, requests and memory. *)
Theory o1StaticPipelineCompose
Ancestors
  o1PipelineCompose o1PassContract o1ContractMakeSsa o1ContractLowerDloadStage
  o1ContractConcretize o1ContractFmpLowering o1ContractSimplifyCfg o1ContractSue
  o1ContractCfgNorm o1LowerDloadRequests o1RequestContract dftWaveStaticGasContract
  o1DftStageSsa dftContractGas dftGasOracleDefs contextRawReachable o1ComposeSupport o1PassLift unitTransformDefs
  unitShapeDefs unitMemInv ptrDiscipline lowerDloadDefs venomPassSchedule
  venomState venomInst venomExecSemantics staticAbortDefs list rich_list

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
  `fmp_variant_room NONE (stage 3) v3 /\
   fmp_variant_room (SOME fmp) (stage 4) v7` by
    (fs[fmp_variant_room_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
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
  fs[Abbr `v3`, Abbr `v7`]
QED

(* TEMPORARILY CHEATED - revert-bytes text branch, round 50: bypassed to count breaks
Proof
  ntac 2 strip_tac >>
  drule_all o1_walk_pre_dft_stage_facts_static_abort_fixed >> simp[]
QED
*)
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
  drule_all o1_walk_pre_dft_stage_facts_static_abort_fixed >> strip_tac >>
  qabbrev_tac `v7 = vs_out with vs_gas_readings := rds` >>
  qabbrev_tac `v3 = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  simp[] >>
  `o1_initial_state_ok v7 /\ v7.vs_fmp = v7.vs_initial_fmp /\
   v7.vs_initial_fmp = vs_out.vs_initial_fmp` by
    fs[Abbr `v7`, o1_initial_state_ok_def] >>
  `o1_initial_state_ok v3 /\ v3.vs_fmp = v3.vs_initial_fmp /\
   v3.vs_initial_fmp = fmp` by
    fs[Abbr `v3`, o1_initial_state_ok_def] >>
  `code_layout_valid v7 /\ code_layout_valid v3` by
    (qpat_assum `code_layout_valid vs_out`
       (mp_tac o REWRITE_RULE [code_layout_valid_def]) >>
     simp[Abbr `v3`, Abbr `v7`, code_layout_valid_def]) >>
  `max_live_eom (stage 4) = max_live_eom (stage 3) /\
   max_live_eom (stage 9) = max_live_eom (stage 3)` by
    (drule o1_walk_stages_max_live_eom >>
     disch_then (fn th => mp_tac (Q.SPEC `1` th) >> mp_tac (Q.SPEC `6` th)) >>
     simp[o1_fn_passes_def]) >>
  `fmp_variant_room (SOME fmp) (stage 4) v7 /\
   (!eom. max_live_eom (stage 3) = SOME eom ==> eom <= w2n v3.vs_initial_fmp)` by
    (qpat_assum `fmp_variant_room (SOME fmp) _ vs_out`
       (mp_tac o SIMP_RULE (srw_ss()) [o1_fn_passes_def, fmp_variant_room_def]) >>
     rewrite_tac[] >> strip_tac >>
     conj_tac >- simp[fmp_variant_room_def] >>
     rpt strip_tac >>
     `eom <= w2n vs_out.vs_initial_fmp` by simp[] >>
     fs[] >> decide_tac) >>
  `ctx_has_dalloca (stage 2) ==>
   ?eom. max_live_eom (stage 3) = SOME eom /\ eom <= w2n v3.vs_initial_fmp` by
    (qpat_assum `o1_inv D 3 (stage 3) v3`
       (mp_tac o SIMP_RULE (srw_ss()) [o1_inv_def, o1_static_inv_def]) >>
     strip_tac >> strip_tac >> qexists_tac `eom` >>
     qpat_assum `!eom. max_live_eom (stage 3) = SOME eom ==> _`
       (qspec_then `eom` mp_tac) >> simp[]) >>
  qpat_x_assum `!k. k < LENGTH o1_fn_passes ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >>
  qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`0`, `1`, `2`, `3`, `4`, `5`, `6`]) >>
  qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> EVERY _ _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`3`, `4`, `6`]) >>
  `o1_pre 3 (stage 3) (stage 4)` by simp[o1_pre_def] >>
  rpt strip_tac >>
  `?p1. run_context fuel (stage 1) v3 = Abort Revert_abort p1 /\
        p1.vs_returndata = post.vs_returndata` by
    (irule make_ssa_stage_revert_payload >>
     fs[o1_inv_def, o1_walk_src_inv_def, o1_initial_state_ok_def] >> metis_tac[]) >>
  `?p2. run_context fuel (stage 2) v3 = Abort Revert_abort p2 /\
        p2.vs_returndata = p1.vs_returndata` by
    (irule o1ContractLowerDloadSimTheory.lower_dload_stage_revert_payload >> fs[o1_inv_def] >> metis_tac[]) >>
  `?p3. run_context fuel (stage 3) v3 = Abort Revert_abort p3 /\
        dead_result_rel D (run_context fuel (stage 2) v3) (run_context fuel (stage 3) v3) /\
        p3.vs_returndata = p2.vs_returndata` by
    (`ctx_inst_ids_distinct (stage 2)` by fs[o1_ctx_shape_def] >>
     `EVERY all_reachable (stage 2).ctx_functions /\
      EVERY fn_defs_reach_uses (stage 2).ctx_functions` by
       (qpat_assum `o1_inv D 2 (stage 2) v3` mp_tac >>
        rpt (pop_assum kall_tac) >>
        simp[o1_inv_def, EVERY_MEM, make_ssa_input_ok_def] >> metis_tac[]) >>
     irule concretizeStageSimTheory.concretize_stage_revert_payload >>
     fs[o1_inv_def, o1_src_inv_def] >> metis_tac[]) >>
  `?p4. run_context fuel (stage 4) v7 = Abort Revert_abort p4 /\
        p4.vs_returndata = p3.vs_returndata` by
    (irule fmp_lowering_stage_revert_payload >> fs[Abbr `v3`] >> metis_tac[]) >>
  `?p5. run_context fuel (stage 5) v7 = Abort Revert_abort p5 /\
        p5.vs_returndata = p4.vs_returndata` by
    (irule make_ssa_stage_revert_payload >>
     fs[o1_inv_def, o1_initial_state_ok_def] >> metis_tac[]) >>
  `EVERY simplify_cfg_fn_ok (stage 5).ctx_functions` by
    (qpat_x_assum `o1_ctx_shape (stage 5)` mp_tac >>
     qpat_x_assum `o1_inv D 5 (stage 5) v7` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[o1_ctx_shape_def, o1_inv_def, o1_ssa_inv_def, EVERY_MEM] >>
     rpt strip_tac >> irule simplify_cfg_fn_ok_ssa >> metis_tac[o1_fn_shape_def]) >>
  `?p6. run_context fuel (stage 6) v7 = Abort Revert_abort p6 /\
        p6.vs_returndata = p5.vs_returndata` by
    (irule simplify_cfg_stage_revert_payload >> metis_tac[]) >>
  `?p7. run_context fuel (stage 7) v7 = Abort Revert_abort p7 /\
        p7.vs_returndata = p6.vs_returndata` by
    (irule sue_stage_revert_payload >>
     fs[o1_inv_def, o1_ssa_inv_def, o1_initial_state_ok_def] >> metis_tac[]) >>
  `tpost = p7` by
    (qpat_x_assum `run_context fuel' (stage 7) v7 = _` mp_tac >>
     qpat_x_assum `run_context fuel (stage 7) v7 = _` mp_tac >>
     Cases_on `(stage 7).ctx_entry` >> simp[run_context_def] >>
     rename1 `(stage 7).ctx_entry = SOME nm` >>
     Cases_on `lookup_function nm (stage 7).ctx_functions` >> simp[run_function_def] >>
     rename1 `lookup_function nm (stage 7).ctx_functions = SOME fn` >>
     Cases_on `fn_entry_label fn` >> simp[] >> rpt strip_tac >>
     qmatch_asmsub_abbrev_tac `run_blocks fuel' (stage 7) fn initial` >>
     `terminates (run_blocks fuel' (stage 7) fn initial) /\
      terminates (run_blocks fuel (stage 7) fn initial)` by
       simp[passSimulationDefsTheory.terminates_def] >>
     `fuel' <= fuel \/ fuel <= fuel'` by decide_tac >>
     pop_assum strip_assume_tac >> drule_all run_blocks_terminates_mono >> simp[]) >>
  simp[]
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

(* TEMPORARILY CHEATED - revert-bytes text branch, round 52: bypassed to count breaks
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
  strip_tac >> irule o1_cfg_norm_after_dft_static_abort >>
  metis_tac[]
QED
*)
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
  `tpost = dst` by
    (qpat_x_assum `run_context fuel' C9 vs_out = _` mp_tac >>
     qpat_x_assum `run_context (cfg_norm_fuel C9 fuel) C9 vs_out = _` mp_tac >>
     Cases_on `C9.ctx_entry` >> simp[run_context_def] >>
     rename1 `C9.ctx_entry = SOME nm` >>
     Cases_on `lookup_function nm C9.ctx_functions` >> simp[run_function_def] >>
     rename1 `lookup_function nm C9.ctx_functions = SOME fn` >>
     Cases_on `fn_entry_label fn` >> simp[] >> rpt strip_tac >>
     qmatch_asmsub_abbrev_tac `run_blocks fuel' C9 fn initial` >>
     `terminates (run_blocks fuel' C9 fn initial) /\
      terminates (run_blocks (cfg_norm_fuel C9 fuel) C9 fn initial)` by
       simp[passSimulationDefsTheory.terminates_def] >>
     `fuel' <= cfg_norm_fuel C9 fuel \/ cfg_norm_fuel C9 fuel <= fuel'` by
       decide_tac >>
     pop_assum strip_assume_tac >>
     drule_all run_blocks_terminates_mono >> simp[]) >>
  simp[]
QED

Theorem o1_walk_stages_sim_static_abort:
  (!k. k < LENGTH o1_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o1_fn_passes) (o1_walk_view rpolicy k)
         (stage k) (stage (SUC k))) /\
  (!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape (stage k)) /\
  (!k. k <= LENGTH o1_fn_passes ==>
       EVERY (o1_fn_row k) (stage k).ctx_functions) /\
  dead_wf D /\ o1_initial_state_ok vs_out /\
  vs_out.vs_fmp = vs_out.vs_initial_fmp /\ code_layout_valid vs_out /\
  (vs_out.vs_call_ctx.cc_static ==>
    !fn inst l. MEM fn (stage 7).ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = CODECOPY /\ MEM (Label l) inst.inst_operands ==>
      l IN FDOM vs_out.vs_labels) ==>
  ?vs_in. raw_variant fmp vs_in vs_out /\
    (o1_inv D 0 (stage 0) vs_in /\
     fmp_variant_room (SOME fmp) (stage (LENGTH o1_fn_passes)) vs_out ==>
     ctx_sim_fuel (cfg_norm_fuel (stage (LENGTH o1_fn_passes))) D (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
       ctx_abort_rq D (stage 0) (stage (LENGTH o1_fn_passes)) vs_in vs_out /\
       (o1_lowered_inv (stage (LENGTH o1_fn_passes)) vs_out \/
        ((?eom. max_live_eom (stage (LENGTH o1_fn_passes)) = SOME eom /\
           mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                     lowered_mem_fact eom ctx fn inst s) (stage (LENGTH o1_fn_passes)) vs_out) /\
         !fuel. terminates (run_context fuel (stage 0) vs_in) ==>
                ?u. run_context fuel (stage 0) vs_in = Abort ExHalt_abort u)))
Proof
  strip_tac >>
  `LENGTH o1_fn_passes = 9` by EVAL_TAC >>
  `!k. k < 9 ==> o1_pre k (stage k) (stage (SUC k))` by
    (rw[o1_pre_def] >> first_x_assum irule >> simp[]) >>
  qpat_assum `!k. k < LENGTH o1_fn_passes ==> ctx_pass_stage _ _ _ _ _`
    (fn th => map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def] (Q.SPEC n th)))
      [`7`, `8`]) >>
  `EVERY wf_ssa (stage 7).ctx_functions` by
    (qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> EVERY _ _`
       (fn th => assume_tac th >>
         mp_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def, o1_fn_row_def,
                     EVERY_MEM] (Q.SPEC `7` th))) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `!k. k <= LENGTH o1_fn_passes ==> o1_ctx_shape _`
    (fn th => assume_tac th >> map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [o1_fn_passes_def]
        (Q.SPEC n th))) [`7`, `8`]) >>
  qpat_x_assum `!k. k < 9 ==> o1_pre _ _ _`
    (fn th => assume_tac th >> map_every
      (fn n => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC n th)))
      [`7`]) >>
  `LIST_REL (\fn fn'. fn' = dft_fn fn) (stage 7).ctx_functions (stage 8).ctx_functions /\
   (stage 8).ctx_entry = (stage 7).ctx_entry /\
   LIST_REL dft_fn_rel (stage 7).ctx_functions (stage 8).ctx_functions` by
    (irule dft_stage_fn_rel >> simp[] >> metis_tac[]) >>
  `EVERY wf_ssa (stage 8).ctx_functions` by
    (irule dft_stage_wf_ssa >> simp[] >> metis_tac[]) >>
  `ctx_labels_bound (stage 7) vs_out.vs_labels` by
    (irule dft_ctx_labels_bound >> simp[]) >>
  `?v7. gas_variant v7 vs_out /\
     ctx_sim_fuel I D (stage 7) (stage 8) v7 vs_out /\
     (dead_wf D ==> ctx_abort_rq D (stage 7) (stage 8) v7 vs_out) /\
     (o1_lowered_inv (stage 7) v7 ==>
       o1_lowered_inv (stage 8) vs_out \/
       ((?eom. max_live_eom (stage 8) = SOME eom /\
          mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                    lowered_mem_fact eom ctx fn inst s) (stage 8) vs_out) /\
        !fuel. terminates (run_context fuel (stage 7) v7) ==>
           ?u. run_context fuel (stage 7) v7 = Abort ExHalt_abort u))` by
    (irule dft_ctx_sim_gas_wave_static_abort >>
     gvs[ctx_pass_stage_def] >> metis_tac[]) >>
  `(vs_out with vs_gas_readings := v7.vs_gas_readings) = v7` by
    (qpat_assum `gas_variant v7 vs_out`
       (mp_tac o REWRITE_RULE [gas_variant_def]) >>
     disch_then SUBST1_TAC >> simp[]) >>
  qabbrev_tac `v3 = v7 with <|vs_fmp := fmp; vs_initial_fmp := fmp|>` >>
  `raw_variant fmp v3 v7` by simp[Abbr `v3`, raw_variant_def, gas_variant_def] >>
  qexists_tac `v3` >> conj_tac >- metis_tac[raw_gas_variant_trans] >>
  strip_tac >>
  mp_tac (Q.INST [`rds` |-> `v7.vs_gas_readings`]
    o1_walk_pre_dft_sim_static_abort_fixed) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >>
  qpat_assum `(vs_out with vs_gas_readings := v7.vs_gas_readings) = v7`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `Abbrev (v3 = _)`
    (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `o1_lowered_inv (stage 7) v7` by fs[o1_inv_def, o1_ssa_inv_def] >>
  mp_tac (Q.INST [`C7` |-> `stage 7`, `C8` |-> `stage 8`, `C9` |-> `stage 9`,
    `D` |-> `D`, `v7` |-> `v7`, `vs_out` |-> `vs_out`, `rp` |-> `rpolicy`,
    `view` |-> `o1_walk_view rpolicy 8`] o1_cfg_norm_after_dft_static_abort) >>
  impl_tac >- metis_tac[] >>
  disch_then (fn th => map_every ASSUME_TAC (CONJUNCTS th)) >>
  `ctx_sim_fuel (cfg_norm_fuel (stage 9) o I) D (stage 0) (stage 9) v3 vs_out` by
    (irule ctx_sim_fuel_trans >> metis_tac[]) >>
  qpat_assum `LENGTH o1_fn_passes = 9` (fn th => REWRITE_TAC [th]) >>
  conj_tac >- metis_tac[combinTheory.I_o_ID] >>
  conj_tac >- metis_tac[ctx_abort_rq_trans] >>
  qpat_x_assum `o1_lowered_inv (stage 9) vs_out \/ _` strip_assume_tac
  >- simp[] >>
  disj2_tac >> conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `dead_result_rel D (run_context fuel (stage 0) v3)
                     (run_context fuel (stage 7) v7)` by
    fs[ctx_sim_fuel_def] >>
  `terminates (run_context fuel (stage 7) v7)` by
    metis_tac[dead_result_rel_terminates] >>
  `?u. run_context fuel (stage 7) v7 = Abort ExHalt_abort u` by metis_tac[] >>
  Cases_on `run_context fuel (stage 0) v3` >>
  gvs[dead_result_rel_def] >> rename1 `reason <> Revert_abort` >>
  Cases_on `reason` >> gvs[]
QED
