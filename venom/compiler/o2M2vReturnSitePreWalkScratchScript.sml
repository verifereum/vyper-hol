Theory o2M2vReturnSitePreWalkScratch
Ancestors
  o2M2vReturnSiteScratch o2M2vReturnSiteScfgScratch o2M2vReturnSiteInlineScratch
  o2PinWalkInput o2LoweredWalkFacts o2SimplifyCfgWalkInput o2WalkInputStatements
  o2ForwardingStageMap o2PassContract o1PassContract venomCompilerWf
  firstRepeatLinkedRuntime firstRepeatLinkedDeploy functionInlinerContract
  venomPipelineRunner fcgPruning list

Theorem m2v_return_site_lowering:
  !deploy layouts target mods art exps rp rbc unit.
    check_contract deploy layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit ==>
    EVERY (\fn. m2v_return_site_fact fn /\ fn_nonassign_outputs_single_def fn)
      unit.cu_context.ctx_functions
Proof
  cheat
QED

Theorem m2v_return_site_pre_walk:
  !deploy layouts target mods art exps rp rbc unit threshold pre supply.
    check_contract deploy layouts target mods = SOME art /\
    exports_ok layouts target mods exps /\
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp rbc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) ==>
    EVERY m2v_return_site_fact
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  drule_all m2v_return_site_lowering >> strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule_all o2_pin_walk_invokes_disjoint >> strip_tac >>
  drule_all o2_pin_walk_forwarded >> strip_tac >>
  drule_all o2_pin_walk_ready >> strip_tac >>
  fs[] >>
  `EVERY fn_first_repeat_preds_bounded unit.cu_context.ctx_functions` by
    (Cases_on `deploy` >> fs[] >>
     metis_tac[lower_vyper_deploy_unit_mods_first_repeat_preds_bounded,
               lower_vyper_runtime_unit_mods_first_repeat_preds_bounded]) >>
  `EVERY (\f. m2v_return_site_fact f /\ fn_defs_reach_uses f) unit.cu_context.ctx_functions` by
    fs[unit_defs_reach_uses_def, EVERY_CONJ] >>
  drule_all m2v_return_site_simplify_cfg_stage >> strip_tac >>
  `EVERY (\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f)
    unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  drule_all o2_simplify_cfg_stage_first_repeat_rows >> strip_tac >>
  `!c. o1_ctx_shape_at ShapeO2 c ==> EVERY wf_function c.ctx_functions /\ EVERY no_dret c.ctx_functions` by
    (POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_components] >> metis_tac[]) >>
  `EVERY (\f. wf_function f /\ (m2v_return_site_fact f /\ fn_nonassign_outputs_single_def f))
    cfg.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\f. m2v_return_site_fact f /\ fn_nonassign_outputs_single_def f`,
    `unit` |-> `cfg`, `supply` |-> `cfg_supply`, `out` |-> `forwarded`, `supply'` |-> `forwarded_supply`, `rp` |-> `rp`]
    o2_forwarding_stage_map)) >> impl_tac
  >- (rpt conj_tac >- (rpt strip_tac >> metis_tac[m2v_return_site_ircf_carry])
      >- (rpt strip_tac >> metis_tac[m2v_return_site_ricf_carry]) >>
      first_assum ACCEPT_TAC) >>
  strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by metis_tac[] >>
  drule_all dret_desugar_mapped_identity >> strip_tac >>
  `EVERY m2v_return_site_fact (reachable_ctx ready.cu_context).ctx_functions` by
    (fs[reachable_ctx_def, EVERY_CONJ, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx ready.cu_context).ctx_functions` by
    (simp_tac bool_ss [EVERY_MEM, EVERY_APPEND] >>
     fs[reachable_ctx_def, EVERY_MEM, MEM_FILTER] >> metis_tac[MEM_unit_label_namespace]) >>
  `run_pipeline_stage rp (PS_InlineFunctions threshold) ready ready_supply = SOME (pre,supply)` by
    (qpat_x_assum `run_pipeline_stages rp [PS_InlineFunctions _; PS_DiscardAnalyses] _ _ = _` mp_tac >>
     simp[run_pipeline_stages_def, run_pipeline_stage_def] >> strip_tac >> gvs[]) >>
  drule_all m2v_return_site_inline_stage >> strip_tac >>
  irule m2v_return_site_prune >> first_assum ACCEPT_TAC
QED
