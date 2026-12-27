Theory o2PinWalkInput
Ancestors
  o2WalkInputStatements o2PreWalkSingleWriters o2PreInlineAddOrder
  o2PreInlineCallLayout o2LoweredWalkFacts o2LoweredWalkInput o2SimplifyCfgWalkInput
  o2WalkInputInvariant o2PassContract venomPipelineRunner venomPipelineRunnerProps
  venomPassDispatcher venomFnScheduleRunner irSupply icfOutputsSingle
  compileUnit vyperTypeContract fcgDefs list loweringInvokeIndex o2FnRowCheck
  o2LoweredWalkShape o2PreWalkOpcodes functionInlinerStageOpcodes unitShapeDefs
  functionInlinerContract functionInlinerSiteShape functionInlinerSnapshotFoldShape
  functionInlinerDefs firstRepeatLinkedRuntime firstRepeatLinkedDeploy firstRepeatPhi
  firstRepeatNonassignOutputs loweringOutputFreshness o1PassContract
  cfgTransformProps fnOutputNames venomInst venomWf venomCompilerWf venomFnInstsProofs pred_set
  loadElimActionFreshness
val (ready_row, ready_opcodes) =
  let
    val (premises, _) = dest_imp (snd (strip_forall (concl o2_pin_walk_inline_suffix)))
    val rename = subst [``unit:compilation_unit`` |-> ``ready:compilation_unit``]
    val facts = strip_conj premises
    val (_, predicates) = strip_comb (List.nth (facts, 3))
  in
    (rename (List.nth (facts, 1)), hd predicates)
  end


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

Triviality o2_pin_walk_ready:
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
    forwarded forwarded_supply = SOME (pre,supply) ==>
  ?ready ready_supply.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      forwarded forwarded_supply = SOME (ready,ready_supply) /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar]]
      unit (init_ir_supply unit) = SOME (ready,ready_supply) /\
    run_pipeline_stages rp [PS_InlineFunctions threshold; PS_DiscardAnalyses]
      ready ready_supply = SOME (pre,supply) /\
    walk_input_invariant ready ready_supply /\ ^ready_row /\
    EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx ready.cu_context).ctx_functions /\
    EVERY ^ready_opcodes ready.cu_context.ctx_functions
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
  qexistsl_tac [`ready`,`ready_supply`] >>
  asm_simp_tac bool_ss [] >>
  fs[EVERY_MEM] >> metis_tac[]
QED

val disjoint_invokes =
  let
    val (premises, _) = dest_imp (concl o2_lowered_inline_support_from_disjoint_invokes)
  in
    List.last (strip_conj premises)
  end

Triviality o2_pin_walk_forwarded:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit /\ ^disjoint_invokes /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar];
     PS_InlineFunctions threshold; PS_DiscardAnalyses]
    unit (init_ir_supply unit) = SOME (pre,supply) ==>
  ?cfg cfg_supply forwarded forwarded_supply.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (cfg,cfg_supply) /\
    run_pipeline_stage rp
      (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                       CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
      cfg cfg_supply = SOME (forwarded,forwarded_supply) /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]]
      unit (init_ir_supply unit) = SOME (forwarded,forwarded_supply) /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_DretDesugar]; PS_InlineFunctions threshold; PS_DiscardAnalyses]
      forwarded forwarded_supply = SOME (pre,supply) /\
    o1_ctx_shape_at ShapeO2 cfg.cu_context /\
    walk_input_invariant forwarded forwarded_supply /\ ^forwarded_row
Proof
  BETA_TAC >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  mp_tac (BETA_RULE o2_lowered_inline_support_from_disjoint_invokes) >>
  asm_rewrite_tac [] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`cfg`, `cfg_supply`] strip_assume_tac) >>
  qpat_assum `run_pipeline_stages _ [_;_;_;_] cfg _ = _`
    (mp_tac o MATCH_MP run_pipeline_stages_cons_success) >>
  disch_then (qx_choosel_then [`forwarded`, `forwarded_supply`] strip_assume_tac) >>
  `run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]]
    unit (init_ir_supply unit) = SOME (forwarded,forwarded_supply)` by
    simp[run_pipeline_stages_def] >>
  drule_all o2_simplify_cfg_walk_input_carry >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`rp`, `unit`, `init_ir_supply unit`,
    `cfg`, `cfg_supply`] o2_simplify_cfg_inline_support)) >>
  asm_rewrite_tac [] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  drule_all o2_forwarding_walk_input_carry >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`rp`, `cfg`, `cfg_supply`,
    `forwarded`, `forwarded_supply`] o2_forwarding_inline_support)) >>
  asm_rewrite_tac [] >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qexistsl_tac [`cfg`,`cfg_supply`,`forwarded`,`forwarded_supply`] >>
  asm_simp_tac (srw_ss()) [Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"] >>
  conj_tac >> rpt strip_tac >> metis_tac[]
QED

Triviality o2_pin_walk_invokes_disjoint:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps ==>
  ^disjoint_invokes
Proof
  BETA_TAC >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
  qx_gen_tac `func` >> disch_tac >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> BETA_TAC >>
  qx_gen_tac `inst` >> rpt strip_tac >>
  `MEM func unit.cu_context.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  drule_all lower_vyper_unit_shaped_invoke_origin >>
  CONV_TAC (TOP_DEPTH_CONV BETA_CONV) >>
  disch_then (ACCEPT_TAC o HO_MATCH_MP
    (CONV_RULE (TOP_DEPTH_CONV BETA_CONV) shaped_invoke_cut_disjoint))
QED

Theorem o2_pin_walk_input:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar];
     PS_InlineFunctions threshold; PS_DiscardAnalyses]
    unit (init_ir_supply unit) = SOME (pre,supply) /\
  pre.cu_context.ctx_entry = SOME entry /\
  reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) ==>
  ^walk_input_result
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_invokes_disjoint) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_forwarded) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_ready) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_inline_suffix) >> simp_tac bool_ss []
QED

val no_memtop_or_djmp = ``\fn.
  EVERY (\i. i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DJMP) (fn_insts fn)``

Theorem o2_pin_walk_input_opcodes:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar];
     PS_InlineFunctions threshold; PS_DiscardAnalyses]
    unit (init_ir_supply unit) = SOME (pre,supply) ==>
  EVERY ^no_memtop_or_djmp pre.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >> drule_all o2_lowered_walk_shapes >> strip_tac >>
  `EVERY ^no_memtop_or_djmp unit.cu_context.ctx_functions` by
    (drule o2_source_unit_no_memtop >> strip_tac >>
     fs[o1_source_unit_ok_def, unit_shape_ok_def, fn_shape_ok_def,
        inst_shape_ok_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `run_pipeline_stages _ [_;_;_;_;_] _ _ = _`
    (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
  rename1 `run_pipeline_stage _ _ unit _ = SOME (cfg,cfg_supply)` >>
  qpat_assum `run_pipeline_stages _ [_;_;_;_] cfg _ = _`
    (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
  rename1 `run_pipeline_stage _ _ cfg _ = SOME (forwarded,forwarded_supply)` >>
  qpat_assum `run_pipeline_stages _ [_;_;_] forwarded _ = _`
    (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
  rename1 `run_pipeline_stage _ _ forwarded _ = SOME (ready,ready_supply)` >>
  `EVERY ^no_memtop_or_djmp cfg.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST [`op_ok` |-> `\op. op <> MEMTOP /\ op <> DJMP`,
       `s` |-> `init_ir_supply unit`, `out` |-> `cfg`, `s'` |-> `cfg_supply`]
       o2_simplify_cfg_stage_opcode_every)) >> simp[]) >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule_all o2_simplify_cfg_walk_input_carry >> strip_tac >>
  `EVERY ^no_memtop_or_djmp forwarded.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST [`op_ok` |-> `\op. op <> MEMTOP /\ op <> DJMP`,
       `unit` |-> `cfg`, `s` |-> `cfg_supply`, `out` |-> `forwarded`, `s'` |-> `forwarded_supply`]
       o2_forwarding_stage_opcode_every)) >>
     simp[EVERY_MEM] >> impl_tac
     >- (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
     metis_tac[]) >>
  drule_all o2_forwarding_walk_input_carry >> strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dret_desugar_mapped_identity >> strip_tac >>
  gvs[] >>
  `run_pipeline_stage rp (PS_InlineFunctions threshold) forwarded forwarded_supply =
     SOME (pre,supply)` by
    (qpat_assum `run_pipeline_stages _ [_;_] _ _ = _`
       (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
     fs[run_pipeline_stages_def, run_pipeline_stage_def]) >>
  mp_tac (Q.SPECL [`rp`,`threshold`,`forwarded`,`forwarded_supply`,`pre`,`supply`,
    `\op. op <> MEMTOP /\ op <> DJMP`] run_inline_stage_selected_opcodes) >>
  simp[]
QED

val no_alloca_vars = ``\f.
  EVERY (inst_vars_in (\v. ~isPREFIX "alloca_" v)) (fn_insts f)``

val nonassign_site_step = BETA_RULE (Q.SPECL [`UNIV:opcode set`, `F`]
  inline_at_site_nonassign_single_writers)

val site_writers =
  let val (_, result) = dest_imp (snd (strip_forall (concl nonassign_site_step)))
  in hd (snd (strip_comb result)) end

Triviality site_writers_nonassign:
  ^site_writers = fn_nonassign_outputs_single_def
Proof
  simp[FUN_EQ_THM, fn_nonassign_outputs_single_def_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  metis_tac[]
QED

Triviality inliner_stage_first_repeat_vars:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\f. EVERY (\l. ~isPREFIX "inl" l) (fn_labels f ++ fn_all_vars f))
    (reachable_ctx C).ctx_functions /\
  EVERY fn_first_repeat_preds_bounded C.ctx_functions /\
  EVERY (\f. ^no_alloca_vars f /\ fn_nonassign_outputs_single_def f)
    (reachable_ctx C).ctx_functions ==>
  EVERY (\f. ^no_alloca_vars f /\ fn_first_repeat_preds_bounded f /\
    fn_nonassign_outputs_single_def f)
    (reachable_ctx (function_inliner_ctx threshold C)).ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  drule_all function_inliner_ctx_first_repeat_preds_bounded >>
  disch_then (qspec_then `threshold` assume_tac) >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\A.
     EVERY (\f. ^no_alloca_vars f /\ fn_nonassign_outputs_single_def f) A.ctx_functions`]
     function_inliner_ctx_reachable_invariant_o2)) >>
  asm_rewrite_tac [] >> impl_tac
  >- (rpt gen_tac >> simp_tac bool_ss [EVERY_CONJ] >> strip_tac >> conj_tac
      >- (irule inline_at_site_preserves_vars_in >>
          asm_simp_tac bool_ss [] >> conj_tac >- simp[inline_prefix_def] >>
          conj_tac >- (qexistsl_tac [`callee`,`j`,`k`,`reach`,`site`] >> simp[]) >>
          qexists_tac `ShapeO2` >> simp[]) >>
      irule (REWRITE_RULE [site_writers_nonassign] nonassign_site_step) >>
      asm_simp_tac bool_ss [] >>
      qexistsl_tac [`callee`,`j`,`k`,`reach`,`site`] >> simp[]) >>
  fs[reachable_ctx_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Triviality o2_ready_first_repeat_vars:
  o1_ctx_shape_at ShapeO2 forwarded.cu_context /\
  EVERY (o1_fn_row 0) forwarded.cu_context.ctx_functions /\
  EVERY (\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f)
    forwarded.cu_context.ctx_functions /\
  EVERY ^ready_opcodes ready.cu_context.ctx_functions /\
  EVERY (\f. EVERY (\i. EVERY (isPREFIX "%") i.inst_outputs) (fn_insts f))
    ready.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
    forwarded forwarded_supply = SOME (ready,ready_supply) ==>
  EVERY fn_first_repeat_preds_bounded ready.cu_context.ctx_functions /\
  EVERY (\f. ^no_alloca_vars f /\ fn_nonassign_outputs_single_def f)
    (reachable_ctx ready.cu_context).ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all dret_desugar_mapped_identity >> strip_tac >> gvs[] >>
  conj_tac >- fs[EVERY_MEM] >>
  simp[reachable_ctx_def, MEM_FILTER, Once EVERY_MEM, Excl "isPREFIX"] >>
  qx_gen_tac `f` >> strip_tac >> conj_tac
  >- (rewrite_tac[GSYM fn_all_vars_in] >>
      mp_tac (Q.SPECL [`isPREFIX "%"`, `f`] fn_all_vars_every_of_outputs) >>
      impl_tac >-
        (fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM] >> metis_tac[]) >>
      simp_tac bool_ss [EVERY_MEM] >> strip_tac >> gen_tac >> strip_tac >>
      first_x_assum drule >> rename1 `MEM v (cfgTransform$fn_all_vars f)` >>
      Cases_on `v` >> simp[]) >>
  fs[EVERY_MEM]
QED

val lowering_succeeds = ``\deploy mods exps rp runtime_bc unit.
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME (unit : compilation_unit)``

val o2_pre_walk_stages = ``\threshold.
  [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
   PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                    CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
   PS_MapFunctions [CFP_Simple VP_DretDesugar];
   PS_InlineFunctions threshold;
   PS_DiscardAnalyses]``

(* The O2 row's fourteenth conjunct, for one function. *)
val no_alloca_names = ``\fn. EVERY (\v. ~isPREFIX "alloca_" v) (fn_ir_vars fn)``

Triviality o2_pre_walk_first_repeat_vars:
  ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
  check_contract deploy layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\ unit_wf unit /\
  run_pipeline_stages rp (^o2_pre_walk_stages threshold) unit
    (init_ir_supply unit) = SOME (pre,supply) ==>
  EVERY (\f. ^no_alloca_vars f /\ fn_first_repeat_preds_bounded f /\
    fn_nonassign_outputs_single_def f)
    (reachable_ctx pre.cu_context).ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_invokes_disjoint) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_forwarded) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_ready) >> strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  `EVERY (\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f)
    unit.cu_context.ctx_functions` by
    (Cases_on `deploy` >> fs[EVERY_CONJ, EVERY_MEM, fn_nonassign_outputs_single_def_filter] >>
     metis_tac[lower_vyper_deploy_unit_mods_first_repeat_preds_bounded,
       lower_vyper_runtime_unit_mods_first_repeat_preds_bounded,
       BETA_RULE lowering_deploy_unique_nonassign_outputs, BETA_RULE lowering_runtime_unique_nonassign_outputs,
       REWRITE_RULE [EVERY_MEM] lower_vyper_deploy_unit_mods_first_repeat_preds_bounded,
       REWRITE_RULE [EVERY_MEM] lower_vyper_runtime_unit_mods_first_repeat_preds_bounded]) >>
  drule_all o2_simplify_cfg_stage_first_repeat_rows >> strip_tac >>
  `EVERY (\f. wf_function f /\ (fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f))
    cfg.cu_context.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all o2_forwarding_stage_first_repeat_rows >> strip_tac >>
  drule (BETA_RULE lower_vyper_unit_output_names) >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`isPREFIX "%"`, `rp`, `unit`, `init_ir_supply unit`, `ready`, `ready_supply`]
    o2_pre_inline_output_names)) >>
  asm_rewrite_tac [] >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 forwarded.cu_context` by fs[] >>
  `EVERY (o1_fn_row 0) forwarded.cu_context.ctx_functions` by fs[] >>
  drule_all (BETA_RULE o2_ready_first_repeat_vars) >> strip_tac >>
  fs[Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"] >>
  `EVERY (\f. EVERY (\l. ~isPREFIX "inl" l) (fn_labels f ++ fn_all_vars f))
    (reachable_ctx ready.cu_context).ctx_functions` by
    (simp_tac bool_ss [EVERY_MEM, EVERY_APPEND] >>
     fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >> metis_tac[MEM_unit_label_namespace]) >>
  drule_all (BETA_RULE inliner_stage_first_repeat_vars) >>
  disch_then (qspec_then `threshold` assume_tac) >>
  `pre.cu_context = function_inliner_ctx threshold ready.cu_context` by
    (qpat_assum `run_pipeline_stages _ [_;_] ready _ = _`
       (strip_assume_tac o MATCH_MP run_pipeline_stages_cons_success) >>
     gvs[run_pipeline_stages_def, run_pipeline_stage_def]) >>
  asm_rewrite_tac []
QED

Theorem o2_walk_input_no_alloca_names[local]:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply.
    ^lowering_succeeds deploy mods exps rp runtime_bc unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    unit_wf unit /\
    run_pipeline_stages rp (^o2_pre_walk_stages threshold) unit
      (init_ir_supply unit) = SOME (pre,supply) ==>
    EVERY ^no_alloca_names
      (prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  drule_all (BETA_RULE o2_pre_walk_first_repeat_vars) >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM f (prune_unit_fcg_unreachable pre _).cu_context.ctx_functions` >>
  `MEM f (reachable_ctx pre.cu_context).ctx_functions` by
    fs[prune_unit_fcg_unreachable_def, reachable_ctx_def, MEM_FILTER] >>
  qpat_x_assum `EVERY _ (reachable_ctx pre.cu_context).ctx_functions`
    (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  disch_then drule >> disch_then (mp_tac o CONJUNCT1) >> BETA_TAC >>
  rewrite_tac[le_fn_ir_vars_eq, fn_all_vars_in] >> rewrite_tac[EVERY_MEM]
QED

Theorem o2_pin_walk_input_row:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply entry.
    (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
     else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
    check_contract deploy layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\ unit_wf unit /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit (init_ir_supply unit) = SOME (pre,supply) /\
    pre.cu_context.ctx_entry = SOME entry /\
    reachable_fcg_acyclic pre.cu_context (fcg_analyze pre.cu_context) ==>
    EVERY (o2_fn_row_no_djmp 0)
      (prune_unit_fcg_unreachable pre
        (fcg_analyze pre.cu_context)).cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_input) >> strip_tac >>
  drule_all (BETA_RULE o2_pin_walk_input_opcodes) >> strip_tac >>
  drule_all (BETA_RULE o2_pre_walk_first_repeat_vars) >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [EVERY_MEM] >> gen_tac >> strip_tac >>
  rename1 `MEM f (prune_unit_fcg_unreachable pre _).cu_context.ctx_functions` >>
  drule_all (BETA_RULE o2_walk_input_no_alloca_names) >>
  disch_then (mp_tac o ONCE_REWRITE_RULE [EVERY_MEM]) >>
  disch_then drule >> strip_tac >>
  `MEM f walk.cu_context.ctx_functions` by
    (qpat_assum `walk = prune_unit_fcg_unreachable pre _`
       (fn eq => rewrite_tac [eq]) >> first_assum ACCEPT_TAC) >>
  `MEM f pre.cu_context.ctx_functions /\
   MEM f (reachable_ctx pre.cu_context).ctx_functions` by
    (qpat_x_assum `MEM f (prune_unit_fcg_unreachable pre _).cu_context.ctx_functions` mp_tac >>
     asm_simp_tac (srw_ss()) [prune_unit_fcg_unreachable_def, reachable_ctx_def, MEM_FILTER]) >>
  qpat_x_assum `EVERY (λf. fn_defs_reach_uses f /\ _) walk.cu_context.ctx_functions`
    (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  disch_then drule >> strip_tac >>
  qpat_x_assum `EVERY (λf. EVERY (λi. i.inst_opcode <> MEMTOP /\ i.inst_opcode <> DJMP)
    (fn_insts f)) pre.cu_context.ctx_functions`
    (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  disch_then drule >> strip_tac >>
  qpat_x_assum `EVERY (λf. EVERY (inst_vars_in _) (fn_insts f) /\ _)
    (reachable_ctx _).ctx_functions`
    (mp_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  disch_then drule >> disch_then (strip_assume_tac o CONJUNCT2) >>
  simp[o2_fn_row_no_djmp_def, o2_fn_row_def] >>
  fs[EVERY_MEM] >>
  rw[fn_first_repeat_phis_non_degenerate_def] >>
  `MEM inst (fn_insts f)` by metis_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
  res_tac
QED
