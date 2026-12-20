Theory o2PinWalkInput
Ancestors
  o2WalkInputStatements o2PreWalkSingleWriters o2PreInlineAddOrder
  o2WalkInputInvariant o2PassContract venomPipelineRunner venomPipelineRunnerProps
  venomPassDispatcher venomFnScheduleRunner irSupply icfOutputsSingle
  compileUnit vyperTypeContract fcgDefs list

val forwarded_row =
  let
    val (premises, _) = dest_imp (snd (strip_forall (concl o2_pin_walk_dret_row)))
  in
    subst [``unit:compilation_unit`` |-> ``forwarded:compilation_unit``]
      (List.nth (strip_conj premises, 1))
  end

val walk_input_result =
  let
    val (_, result) = dest_imp (snd (strip_forall (concl o2_pin_walk_inline_suffix)))
  in
    subst [``pre_supply:ir_supply`` |-> ``supply:ir_supply``] result
  end

Triviality o2_pin_walk_from_forwarded_row:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]]
    unit (init_ir_supply unit) = SOME (forwarded,forwarded_supply) /\
  walk_input_invariant forwarded forwarded_supply /\ ^forwarded_row /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_DretDesugar];
     PS_InlineFunctions threshold; PS_DiscardAnalyses]
    forwarded forwarded_supply = SOME (pre,supply) /\
  pre.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) ==>
  ^walk_input_result
Proof
  strip_tac >>
  qpat_assum `run_pipeline_stages _ [_;_;_] forwarded _ = _`
    (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
  rename1 `run_pipeline_stage _ _ forwarded _ = SOME (ready,ready_supply)` >>
  `run_pipeline_stages rp
     [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
      PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                       CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
      PS_MapFunctions [CFP_Simple VP_DretDesugar]]
     unit (init_ir_supply unit) = SOME (ready,ready_supply)` by
    (qpat_x_assum `run_pipeline_stages _ [_;_] unit _ = _` mp_tac >>
     simp[run_pipeline_stages_def, AllCaseEqs()] >>
     strip_tac >> gvs[]) >>
  drule_all o2_pre_inline_single_writers >> strip_tac >>
  drule_all o2_pre_inline_pin_opcodes >> strip_tac >>
  drule_all o2_pin_walk_dret_row >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`rp`, `threshold`, `ready`, `ready_supply`,
    `pre`, `supply`, `entry`] o2_pin_walk_inline_suffix)) >>
  asm_rewrite_tac [] >>
  impl_tac >- (fs[EVERY_MEM] >> metis_tac[]) >>
  BETA_TAC >> REWRITE_TAC []
QED
