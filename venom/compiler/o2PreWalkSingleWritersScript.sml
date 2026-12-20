Theory o2PreWalkSingleWriters
Ancestors
  cfgTransform icfOutputsSingle internalReturnCopyFwdAddOrder list mappedFnProperty
  readonlyInvokeCopyFwdLabels rich_list passSharedList unitLabelMap venomFnInstsProofs venomFnScheduleRunner
  venomInst venomInstIdsProps venomPassDispatcher venomPipelineRunner venomWf
  simplifyCfgAddOrder simplifyCfgCorrectness simplifyCfgParamPrefix simplifyCfgPhiProps
  loweringDallocaSingleWriters o2LoweredWalkInput o2SimplifyCfgWalkInput
  o2WalkInputStatements o2WalkInputInvariant o2PassContract o2UnitShapeDefs
  compileUnit vyperTypeContract venomPipelineRunnerProps functionInlinerContract
  unitShapeDefs venomCompilerWf irSupply copyForwardingBlockDefs simplifyCfgLabelProps

val opcode_writers_with_distinct_ids = ``\fn.
  fn_inst_ids_distinct fn /\ icf_outputs_single_def ops fn``

Triviality relabel_opcode_writers_with_distinct_ids:
  ^opcode_writers_with_distinct_ids fn ==> ^opcode_writers_with_distinct_ids (subst_label_map_fn labels fn)
Proof
  BETA_TAC >> strip_tac >> conj_tac
  >- fs[fn_inst_ids_distinct_def, subst_label_map_fn_def, subst_label_map_block_def,
        subst_label_map_inst_def, MAP_MAP_o, combinTheory.o_DEF] >>
  irule icf_outputs_single_def_list_rel >> qexists_tac `fn` >> simp[] >>
  simp[fn_insts_def, fn_insts_blocks_flat, subst_label_map_fn_def] >>
  irule list_rel_flat >>
  simp[LIST_REL_MAP1, LIST_REL_MAP2] >> irule LIST_REL_refl >> gen_tac >> strip_tac >>
  simp[subst_label_map_block_def, LIST_REL_MAP2] >>
  irule LIST_REL_refl >> simp[subst_label_map_inst_def]
QED

val simplify_cfg_opcode_writers = ``\fn.
  wf_function fn /\ icf_outputs_single_def ops fn /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  EVERY (\i. i.inst_opcode IN ops ==> LENGTH i.inst_outputs = 1) (fn_insts fn)``

Triviality relabel_simplify_cfg_opcode_writers:
  ^simplify_cfg_opcode_writers fn /\
  (!l. MEM l (fn_labels fn) ==> ~MEM l (MAP FST lm)) ==>
  ^simplify_cfg_opcode_writers (subst_label_map_fn lm fn)
Proof
  BETA_TAC >> strip_tac >>
  `wf_function (subst_label_map_fn lm fn)` by
    metis_tac[subst_label_map_preserves_wf_function] >>
  `icf_outputs_single_def ops (subst_label_map_fn lm fn)` by
    (mp_tac (Q.INST [`labels` |-> `lm`] relabel_opcode_writers_with_distinct_ids) >>
     simp[] >> fs[wf_function_def]) >>
  gvs[fn_insts_def, fn_insts_blocks_flat, subst_label_map_fn_def,
      EVERY_FLAT, EVERY_MAP, subst_label_map_block_def, subst_label_map_inst_def]
QED

Theorem o2_simplify_cfg_stage_opcode_writers:
  JMP NOTIN ops /\ ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY ^simplify_cfg_opcode_writers unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY ^opcode_writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `^simplify_cfg_opcode_writers`] run_pre_walk_simplify_cfg_every) >>
  BETA_TAC >> simp[] >> impl_tac >-
    (conj_tac >- simp[wf_function_def] >>
     conj_tac >-
       (rpt strip_tac >>
        drule simplify_cfg_preserves_wf_function >>
        drule simplify_cfg_fn_no_phi >>
        mp_tac (Q.INST [`fn` |-> `f`] simplify_cfg_fn_singleton_writers) >> simp[]) >>
     rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE relabel_simplify_cfg_opcode_writers)) >>
  simp[EVERY_MEM, wf_function_def]
QED

Triviality forwarding_passes_writers:
  NOP NOTIN ops /\ ^opcode_writers_with_distinct_ids f /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
    unit s f [] [] = SOME (g,labels,relabels,s') ==>
  ^opcode_writers_with_distinct_ids g
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  disch_then strip_assume_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `ricf_transform_function _ _ _ _ mid` >>
  `fn_inst_ids_distinct mid /\ icf_outputs_single_def ops mid` by
    simp[Abbr `mid`, ircf_transform_function_inst_ids_distinct,
         ircf_transform_function_single_writers] >>
  mp_tac (Q.INST [`fn` |-> `mid`,
    `rule` |-> `copyForwardingBlockDefs$icf_pin_block observed'.cu_context.ctx_functions`,
    `fn_meta` |-> `icf_fn_meta_of observed'.cu_context`,
    `ctx_fns` |-> `observed'.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze observed'.cu_context`]
    ricf_transform_function_single_writers_and_ids) >> simp[]
QED

Theorem o2_forwarding_stage_opcode_writers:
  NOP NOTIN ops /\ EVERY ^opcode_writers_with_distinct_ids unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^opcode_writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `^opcode_writers_with_distinct_ids`,
    `passes` |-> `[CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`]
    run_pipeline_stage_preserves_fn_every) >>
  BETA_TAC >> simp[] >> impl_tac >-
    (conj_tac
     >- (rpt gen_tac >> strip_tac >>
         rename1 `run_configured_fn_pass_fold _ _ _ visit input _ _ _ =
           SOME (_,_,_,output)` >>
         mp_tac (BETA_RULE (Q.INST [`unit` |-> `visit`, `s` |-> `input`, `s'` |-> `output`]
           forwarding_passes_writers)) >>
         asm_rewrite_tac []) >>
     rpt gen_tac >> MATCH_ACCEPT_TAC (BETA_RULE relabel_opcode_writers_with_distinct_ids)) >>
  simp[]
QED

val writers_with_distinct_ids = subst [``ops:opcode -> bool`` |-> ``{DALLOCA}``]
  opcode_writers_with_distinct_ids

val simplify_cfg_writers = subst [``ops:opcode -> bool`` |-> ``{DALLOCA}``]
  simplify_cfg_opcode_writers

Theorem o2_simplify_cfg_stage_single_writers:
  ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY ^simplify_cfg_writers unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY ^writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  mp_tac (Q.INST [`ops` |-> `{DALLOCA}`] o2_simplify_cfg_stage_opcode_writers) >>
  simp[]
QED

Theorem o2_forwarding_stage_single_writers:
  EVERY ^writers_with_distinct_ids unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  mp_tac (Q.INST [`ops` |-> `{DALLOCA}`] o2_forwarding_stage_opcode_writers) >>
  simp[]
QED

Theorem o2_pre_inline_single_writers:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar]]
    unit (init_ir_supply unit) = SOME (pre,supply) ==>
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx pre.cu_context).ctx_functions
Proof
  strip_tac >>
  drule_all o2_lowered_walk_input >> strip_tac >>
  drule_all lowered_unit_dalloca_single_writers >> strip_tac >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`cfg`, `cfg_supply`] strip_assume_tac) >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`forwarded`, `forwarded_supply`] strip_assume_tac) >>
  fs[run_pipeline_stages_def, AllCaseEqs()] >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[walk_input_invariant_def, unit_labels_wf_def] >>
  `EVERY ^simplify_cfg_writers unit.cu_context.ctx_functions` by
    (simp[EVERY_MEM] >> qx_gen_tac `fn` >> strip_tac >>
     `wf_function fn /\ fn_inst_wf fn` by
       fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> PHI` by
       (fs[o1_source_unit_ok_at_def, EVERY_MEM] >> rpt strip_tac >>
        `raw_opcode_ok i.inst_opcode \/ i.inst_opcode = SETFMP` by metis_tac[] >>
        fs[raw_opcode_ok_def]) >>
     simp[] >> conj_tac >- fs[EVERY_MEM] >>
     rpt strip_tac >>
     `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, fn_insts_blocks_mem] >>
     gvs[inst_wf_def, opcode_case_def]) >>
  drule_all (BETA_RULE o2_simplify_cfg_stage_single_writers) >> strip_tac >>
  drule_all (BETA_RULE o2_forwarding_stage_single_writers) >> strip_tac >>
  drule_all o2_simplify_cfg_walk_input_carry >> strip_tac >>
  drule_all o2_forwarding_walk_input_carry >> strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all dret_desugar_mapped_identity >> strip_tac >> gvs[] >>
  fs[reachable_ctx_def, EVERY_MEM, MEM_FILTER]
QED
