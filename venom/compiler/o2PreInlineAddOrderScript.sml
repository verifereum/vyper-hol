Theory o2PreInlineAddOrder
Ancestors
  list rich_list venomWf venomInst venomInstIdsProps venomFnInstsProofs cfgTransform
  venomCompilerWf venomPipelineRunner venomPipelineRunnerProps venomFnScheduleRunner
  venomPassDispatcher o2ForwardingStageMap o2PreWalkOpcodes
  simplifyCfgParamPrefix simplifyCfgPhiProps simplifyCfgAddOrder simplifyCfgCorrectness
  internalReturnCopyFwdAddOrder readonlyInvokeCopyFwdLabels
  o2LoweredWalkFacts o2LoweredWalkShape o2WalkInputStatements o2WalkInputInvariant o2SimplifyCfgWalkInput o2ForwardingWalkInput
  compileUnit vyperTypeContract irSupply unitShapeDefs o2UnitShapeDefs o2PassContract

val pin_opcodes = ``\fn.
  EVERY (\i. i.inst_opcode <> PHI /\ (i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l])) (fn_insts fn)``

Triviality relabel_pin_opcodes:
  ^pin_opcodes fn ==> ^pin_opcodes (subst_label_map_fn lm fn)
Proof
  simp[fn_insts_def, fn_insts_blocks_flat, EVERY_FLAT, EVERY_MAP,
       MAP_MAP_o, combinTheory.o_DEF,
       subst_label_map_fn_def, subst_label_map_block_def, subst_label_map_inst_def] >> simp[EVERY_MEM] >>
  rpt gen_tac >> strip_tac >> qx_gen_tac `bb` >> strip_tac >> qx_gen_tac `inst` >> strip_tac >>
  `inst.inst_opcode <> PHI /\ (inst.inst_opcode = ADD ==>
     !op l. inst.inst_operands <> [op; Label l])` by metis_tac[] >>
  simp[] >> strip_tac >> rpt gen_tac >>
  simp[MAP_EQ_CONS] >> rpt strip_tac >>
  rename1 `Label l = subst_label_map_op lm second` >>
  Cases_on `second` >> gvs[subst_label_map_op_def] >> metis_tac[]
QED

val cfg_opcodes = ``\fn. wf_function fn /\ ^pin_opcodes fn``

Triviality simplify_cfg_stage_pin_opcodes:
  ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY ^cfg_opcodes unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY ^cfg_opcodes out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^cfg_opcodes`] run_pre_walk_simplify_cfg_every)) >>
  simp[] >> impl_tac
  >- (conj_tac >- simp[wf_function_def] >>
      conj_tac >-
        (rpt gen_tac >> simp[EVERY_CONJ] >> strip_tac >>
         fs[simplify_cfg_preserves_wf_function, simplify_cfg_fn_no_phi,
            SIMP_RULE (srw_ss()) [] simplify_cfg_fn_add_label_first]) >>
      rpt gen_tac >> strip_tac >>
      simp[subst_label_map_preserves_wf_function] >>
      drule (SIMP_RULE (srw_ss()) [] (BETA_RULE relabel_pin_opcodes)) >> simp[]) >>
  simp[]
QED

Triviality forwarding_stage_pin_opcodes:
  EVERY ^cfg_opcodes unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^cfg_opcodes out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  `EVERY (\fn. wf_function fn /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn))
    out.cu_context.ctx_functions` by
    (mp_tac (Q.INST [`op_ok` |-> `\op. op <> PHI`] o2_forwarding_stage_opcode_every) >>
     BETA_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
  mp_tac (Q.INST [`P` |-> `\fn. EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn)`,
    `supply` |-> `s`, `supply'` |-> `s'`] o2_forwarding_stage_map) >>
  BETA_TAC >> simp[] >> impl_tac
  >- (conj_tac >- simp[SIMP_RULE (srw_ss()) [] ircf_transform_function_add_label_first] >>
      conj_tac >- (rpt strip_tac >> fs[wf_function_def] >>
        drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] ricf_transform_function_add_label_first)) >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem o2_pre_inline_pin_opcodes:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar]]
    unit (init_ir_supply unit) = SOME (pre,supply) ==>
  EVERY ^pin_opcodes pre.cu_context.ctx_functions
Proof
  strip_tac >> drule_all o2_lowered_walk_input >> strip_tac >>
  drule_all o2_lowered_walk_shapes >> strip_tac >>
  drule_all (BETA_RULE lowered_unit_add_label_first) >> strip_tac >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`cfg`, `cfg_supply`] strip_assume_tac) >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`forwarded`, `forwarded_supply`] strip_assume_tac) >>
  fs[run_pipeline_stages_def, AllCaseEqs()] >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[walk_input_invariant_def, unit_labels_wf_def] >>
  `EVERY ^cfg_opcodes unit.cu_context.ctx_functions` by
    (simp[EVERY_CONJ, EVERY_MEM] >> rpt strip_tac
     >- fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM]
     >- (fs[o1_source_unit_ok_at_def, EVERY_MEM] >>
         `raw_opcode_ok i.inst_opcode \/ i.inst_opcode = SETFMP` by metis_tac[] >>
         fs[raw_opcode_ok_def]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  RULE_ASSUM_TAC BETA_RULE >>
  drule_all (BETA_RULE simplify_cfg_stage_pin_opcodes) >> strip_tac >>
  drule_all (BETA_RULE forwarding_stage_pin_opcodes) >> strip_tac >>
  drule_all o2_simplify_cfg_walk_input_carry >> strip_tac >>
  drule_all o2_forwarding_walk_input_carry >> strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all dret_desugar_mapped_identity >> strip_tac >> gvs[EVERY_MEM] >> metis_tac[]
QED
