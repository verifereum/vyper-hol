Theory o2PreWalkSingleWriters
Ancestors
  cfgTransform icfOutputsSingle internalReturnCopyFwdAddOrder internalReturnCopyFwdDefs list mappedFnProperty
  readonlyInvokeCopyFwdLabels rich_list passSharedList unitLabelMap venomFnInstsProofs venomFnScheduleRunner
  venomInst venomInstIdsProps venomPassDispatcher venomPipelineRunner venomWf
  simplifyCfgAddOrder simplifyCfgCorrectness simplifyCfgParamPrefix simplifyCfgPhiProps
  loweringDallocaSingleWriters o2LoweredWalkFacts o2SimplifyCfgWalkInput
  o2WalkInputStatements o2WalkInputInvariant o2PassContract o2UnitShapeDefs
  compileUnit vyperTypeContract venomPipelineRunnerProps functionInlinerContract
  unitShapeDefs venomCompilerWf irSupply copyForwardingBlockDefs simplifyCfgLabelProps
  o2WalkInputRankStatements fcgDefs pred_set
  readonlyInvokeCopyFwdPlan simplifyCfgStruct
  readonlyMemoryArgsProps passSharedDefs passSharedProps firstRepeatPhi firstRepeatNonassignOutputs
  firstRepeatCfg firstRepeatCarry o2RowCopyForwarding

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

val scoped_cfg_writers = ``\scope fn.
  wf_function fn /\ (scope fn.fn_name ==> ^simplify_cfg_opcode_writers fn)``

Triviality simplify_cfg_scoped_writers:
  JMP NOTIN ops /\ ^scoped_cfg_writers scope f ==>
  ^scoped_cfg_writers scope (simplify_cfg_fn f)
Proof
  `(simplify_cfg_fn f).fn_name = f.fn_name` by
    metis_tac[simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
  BETA_TAC >> simp[] >> strip_tac >>
  drule simplify_cfg_preserves_wf_function >> strip_tac >> simp[] >>
  strip_tac >>
  qpat_x_assum `scope f.fn_name ==> _` (strip_assume_tac o UNDISCH) >>
  drule simplify_cfg_fn_no_phi >>
  mp_tac (Q.INST [`fn` |-> `f`] simplify_cfg_fn_singleton_writers) >> simp[]
QED

Triviality simplify_cfg_stage_scoped_writers:
  JMP NOTIN ops /\ ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY (^scoped_cfg_writers scope) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY (\fn. scope fn.fn_name ==> ^opcode_writers_with_distinct_ids fn)
    out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `^scoped_cfg_writers scope`] run_pre_walk_simplify_cfg_every) >>
  BETA_TAC >> simp[] >> impl_tac >-
    (conj_tac >- simp[wf_function_def] >>
     conj_tac >-
       (rpt gen_tac >> strip_tac >> metis_tac[BETA_RULE simplify_cfg_scoped_writers]) >>
     rpt gen_tac >> strip_tac >>
     `(subst_label_map_fn lm f).fn_name = f.fn_name` by simp[subst_label_map_fn_def] >>
     `wf_function (subst_label_map_fn lm f)` by
       metis_tac[subst_label_map_preserves_wf_function] >>
     simp[] >> strip_tac >>
     mp_tac (BETA_RULE (Q.INST [`fn` |-> `f`] relabel_simplify_cfg_opcode_writers)) >>
     simp[]) >>
  simp[EVERY_MEM, wf_function_def]
QED

Theorem o2_simplify_cfg_stage_opcode_writers:
  JMP NOTIN ops /\ ALL_DISTINCT (unit_label_namespace unit) /\
  EVERY ^simplify_cfg_opcode_writers unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY ^opcode_writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  mp_tac (BETA_RULE (Q.INST [`scope` |-> `K (T : bool)`] simplify_cfg_stage_scoped_writers)) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

val scoped_writers = ``\scope fn.
  scope fn.fn_name ==> ^opcode_writers_with_distinct_ids fn``

Triviality forwarding_passes_writers:
  NOP NOTIN ops /\ ^scoped_writers scope f /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
    unit s f [] [] = SOME (g,labels,relabels,s') ==>
  ^scoped_writers scope g
Proof
  BETA_TAC >> simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  disch_then strip_assume_tac >>
  `!meta fns rma f. (ircf_transform_function meta fns rma f).fn_name = f.fn_name` by
    (simp[ircf_transform_function_def, pairTheory.UNCURRY, LET_THM] >>
     rpt strip_tac >> pairarg_tac >> simp[]) >>
  gvs[ricf_transform_function_fn_name] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `ricf_transform_function _ _ _ _ mid` >>
  rename1 `ricf_transform_function _ _ _ _ mid = SOME next_fn` >>
  `fn_inst_ids_distinct mid /\ icf_outputs_single_def ops mid` by
    simp[Abbr `mid`, ircf_transform_function_inst_ids_distinct,
         ircf_transform_function_single_writers] >>
  mp_tac (Q.INST [`fn` |-> `mid`, `fn'` |-> `next_fn`,
    `rule` |-> `copyForwardingBlockDefs$icf_pin_block observed'.cu_context.ctx_functions`,
    `fn_meta` |-> `icf_fn_meta_of observed'.cu_context`,
    `ctx_fns` |-> `observed'.cu_context.ctx_functions`,
    `rma` |-> `readonly_mem_analyze observed'.cu_context`]
    ricf_transform_function_single_writers_and_ids) >> simp[]
QED

Triviality forwarding_stage_scoped_writers:
  NOP NOTIN ops /\ EVERY (^scoped_writers scope) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY (^scoped_writers scope) out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `^scoped_writers scope`,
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
     rpt gen_tac >> strip_tac >>
     `(subst_label_map_fn labels f).fn_name = f.fn_name` by simp[subst_label_map_fn_def] >>
     metis_tac[BETA_RULE relabel_opcode_writers_with_distinct_ids]) >>
  simp[]
QED

Theorem o2_forwarding_stage_opcode_writers:
  NOP NOTIN ops /\ EVERY ^opcode_writers_with_distinct_ids unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^opcode_writers_with_distinct_ids out.cu_context.ctx_functions
Proof
  mp_tac (BETA_RULE (Q.INST [`scope` |-> `K (T : bool)`] forwarding_stage_scoped_writers)) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

val writer_edit = ``\a b. b.inst_outputs = [] \/
  (b.inst_outputs = a.inst_outputs /\ (b.inst_opcode <> ASSIGN ==> a.inst_opcode <> ASSIGN))``

Triviality writer_edit_filter_length:
  !old new. LIST_REL ^writer_edit old new ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) new) <=
  LENGTH (FILTER (\i. MEM v i.inst_outputs) old)
Proof
  Induct >> Cases_on `new` >> simp[] >> rpt strip_tac >>
  res_tac >> fs[] >> rw[] >> fs[]
QED

Triviality nonassign_writers_edit:
  LIST_REL ^writer_edit (fn_insts f) (fn_insts g) /\
  fn_nonassign_outputs_single_def f ==> fn_nonassign_outputs_single_def g
Proof
  simp[fn_nonassign_outputs_single_def_filter] >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[] >>
  rename1 `MEM old (fn_insts f)` >>
  `FILTER (\i. MEM v i.inst_outputs) (fn_insts f) = [old]` by metis_tac[] >>
  drule writer_edit_filter_length >> disch_then (qspec_then `v` mp_tac) >> simp[] >>
  `MEM inst (FILTER (\i. MEM v i.inst_outputs) (fn_insts g))` by simp[MEM_FILTER] >>
  Cases_on `FILTER (\i. MEM v i.inst_outputs) (fn_insts g)` >> fs[] >>
  Cases_on `t` >> fs[]
QED

Triviality ircf_nonassign_writers:
  fn_nonassign_outputs_single_def f ==>
  fn_nonassign_outputs_single_def (ircf_transform_function meta fns rma f)
Proof
  strip_tac >> irule nonassign_writers_edit >> qexists_tac `f` >> simp[] >>
  mp_tac (Q.INST [`fn` |-> `f`, `metadata` |-> `meta`, `funcs` |-> `fns`]
    ircf_function_insts_compatible) >>
  simp[LIST_REL_EL_EQN, icf_inst_cfg_compat_def, icf_inst_compat_def, mk_nop_inst_def] >>
  strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `!n. _` (qspec_then `n` mp_tac) >> fs[] >> strip_tac >> gvs[]
QED

Triviality ricf_nonassign_writers:
  fn_inst_ids_distinct f /\ fn_nonassign_outputs_single_def f /\
  ricf_transform_function rule meta fns rma f = SOME out ==>
  fn_nonassign_outputs_single_def out
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`keep` |-> `\cur.
      fn_inst_ids_distinct cur /\ fn_nonassign_outputs_single_def cur`,
    `out_ok` |-> `fn_nonassign_outputs_single_def`] ricf_transform_invariant)) >>
  first_assum (irule_at Any) >> simp[] >> conj_tac
  >- (simp[fn_nonassign_outputs_single_def_filter, fn_insts_clear_nops_filter,
           MEM_FILTER] >> rpt strip_tac >>
      once_rewrite_tac[FILTER_COMM] >>
      `FILTER (\j. MEM v j.inst_outputs) (fn_insts cur) = [inst]` by metis_tac[] >> simp[]) >>
  rpt gen_tac >> strip_tac >> drule_all_then strip_assume_tac ricf_step_edits >>
  conj_tac
  >- (drule ricf_function_edit_ids >> fs[fn_inst_ids_distinct_def, fn_insts_def,
        fn_insts_blocks_map_id]) >>
  irule nonassign_writers_edit >> qexists_tac `cur` >> simp[] >>
  drule ricf_function_edit_insts >>
  fs[LIST_REL_EL_EQN, ricf_inst_edit_def, ricf_outputs_edit_def] >>
  strip_tac >> gen_tac >> strip_tac >> res_tac >> gvs[]
QED

Triviality first_repeat_preds_cfg:
  MAP (\bb. (bb.bb_label,bb_succs bb)) f'.fn_blocks =
    MAP (\bb. (bb.bb_label,bb_succs bb)) f.fn_blocks /\
  wf_function f /\ fn_first_repeat_preds_bounded f ==>
  fn_first_repeat_preds_bounded f'
Proof
  strip_tac >> drule copy_row_cfg_labels_edges >> strip_tac >>
  `fn_entry_label f' = fn_entry_label f` by metis_tac[simplifyCfgMergeStaticTheory.scfg_entry_labels] >>
  fs[wf_function_def, fn_first_repeat_preds_bounded_def] >> rpt strip_tac >>
  `fn_first_repeat_label f lbl` by metis_tac[fn_first_repeat_label_edge_mono] >>
  `num_preds f' lbl <= num_preds f lbl` by metis_tac[num_preds_same_labels_mono] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem o2_forwarding_stage_first_repeat_rows:
  EVERY (\f. wf_function f /\ (fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f))
    unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY (\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f)
    out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f`,
    `supply` |-> `s`, `supply'` |-> `s'`] o2ForwardingStageMapTheory.o2_forwarding_stage_map)) >>
  simp[] >> impl_tac
  >- (rpt strip_tac >> drule_then strip_assume_tac ircf_transform_wf_cfg_opcodes >>
      metis_tac[first_repeat_preds_cfg, ircf_nonassign_writers, ricf_nonassign_writers,
        ricf_transform_wf_cfg_opcodes, wf_function_def]) >>
  simp[EVERY_MEM] >> metis_tac[]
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

Triviality scoped_writers_on_reachable:
  set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET names /\
  EVERY (\fn. fn.fn_name IN names ==> P fn) out.cu_context.ctx_functions ==>
  EVERY P (reachable_ctx out.cu_context).ctx_functions
Proof
  simp[SUBSET_DEF, EVERY_MEM, reachable_ctx_def, ctx_fn_names_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Triviality pre_inline_scoped_writers:
  JMP NOTIN ops /\ NOP NOTIN ops /\
  walk_input_invariant unit supply /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\
  EVERY (^scoped_cfg_writers
    (\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))))
    unit.cu_context.ctx_functions /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar]]
    unit supply = SOME (out,supply') ==>
  EVERY (icf_outputs_single_def ops) (reachable_ctx out.cu_context).ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`cfg`, `cfg_supply`] strip_assume_tac) >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`forwarded`, `forwarded_supply`] strip_assume_tac) >>
  fs[run_pipeline_stages_def, AllCaseEqs()] >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[walk_input_invariant_def, unit_labels_wf_def] >>
  mp_tac (BETA_RULE (Q.INST
    [`scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
     `s` |-> `supply`, `s'` |-> `cfg_supply`, `out` |-> `cfg`]
       simplify_cfg_stage_scoped_writers)) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac []) >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST
    [`scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
     `unit` |-> `cfg`, `s` |-> `cfg_supply`, `s'` |-> `forwarded_supply`,
     `out` |-> `forwarded`]
       forwarding_stage_scoped_writers)) >>
  impl_tac >- (BETA_TAC >> asm_rewrite_tac []) >> strip_tac >>
  drule_all o2_simplify_cfg_walk_input_carry >> strip_tac >>
  drule_all o2_forwarding_walk_input_carry >> strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all dret_desugar_mapped_identity >> strip_tac >>
  qpat_x_assum `out = forwarded` SUBST_ALL_TAC >>
  `set (ctx_fn_names (reachable_ctx cfg.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`out` |-> `cfg`, `supply'` |-> `cfg_supply`,
       `passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  `set (ctx_fn_names (reachable_ctx forwarded.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx cfg.cu_context))` by
    (mp_tac (Q.INST [`unit` |-> `cfg`, `supply` |-> `cfg_supply`,
       `out` |-> `forwarded`, `supply'` |-> `forwarded_supply`,
       `passes` |-> `[CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  irule scoped_writers_on_reachable >>
  qexists_tac `set (ctx_fn_names (reachable_ctx unit.cu_context))` >>
  reverse conj_tac
  >- (irule SUBSET_TRANS >>
      qexists_tac `set (ctx_fn_names (reachable_ctx cfg.cu_context))` >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[]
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
  mp_tac (BETA_RULE (Q.INST [`ops` |-> `{DALLOCA}`,
     `supply` |-> `init_ir_supply unit`, `out` |-> `pre`,
     `supply'` |-> `supply`] pre_inline_scoped_writers)) >>
  RULE_ASSUM_TAC BETA_RULE >> fs[EVERY_MEM] >> metis_tac[]
QED

val param_single_writers = ``\fn.
  EVERY (\x. LENGTH (FILTER (\i. MEM x i.inst_outputs) (fn_insts fn)) = 1)
    (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. i.inst_opcode = PARAM) (fn_insts fn))))``

val param_cfg_writers = subst [``ops:opcode -> bool`` |-> ``{PARAM}``] scoped_cfg_writers

Triviality param_writer_shape:
  fn_inst_wf fn /\ ^param_single_writers fn ==>
  icf_outputs_single_def {PARAM} fn /\
  EVERY (\i. i.inst_opcode = PARAM ==> LENGTH i.inst_outputs = 1) (fn_insts fn)
Proof
  BETA_TAC >> strip_tac >>
  `!i. MEM i (fn_insts fn) /\ i.inst_opcode = PARAM ==> LENGTH i.inst_outputs = 1` by
    (rpt strip_tac >> `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_mem_block] >>
     gvs[inst_wf_def, opcode_case_def]) >>
  simp[EVERY_MEM] >> irule icf_outputs_single_def_from_singletons >> simp[] >>
  rpt strip_tac >>
  `LENGTH (FILTER (\j. MEM v j.inst_outputs) (fn_insts fn)) = 1` by
    (qpat_x_assum `EVERY _ (FLAT _)` (mp_tac o SIMP_RULE (srw_ss())
       [EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS]) >>
     disch_then irule >> qexists_tac `inst` >> simp[]) >>
  `MEM inst (FILTER (\j. MEM v j.inst_outputs) (fn_insts fn))` by simp[MEM_FILTER] >>
  `LENGTH inst.inst_outputs = 1` by simp[] >>
  gvs[LENGTH_EQ_NUM_compute] >> res_tac >> gvs[]
QED

Triviality param_cfg_writers_from_shape:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
  EVERY ^param_single_writers (reachable_ctx unit.cu_context).ctx_functions /\
  names = ctx_fn_names (reachable_ctx unit.cu_context) ==>
  EVERY (^param_cfg_writers (\name. MEM name names)) unit.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >> simp[Once EVERY_MEM] >> qx_gen_tac `fn` >> strip_tac >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  simp[] >> strip_tac >>
  `MEM fn (reachable_ctx unit.cu_context).ctx_functions` by
    (gvs[ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `^param_single_writers fn` by fs[EVERY_MEM] >>
  RULE_ASSUM_TAC BETA_RULE >>
  drule_all (BETA_RULE param_writer_shape) >> simp[] >>
  fs[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >> metis_tac[]
QED

Triviality param_writers_from_icf:
  EVERY (icf_outputs_single_def {PARAM}) fns ==> EVERY ^param_single_writers fns
Proof
  BETA_TAC >>
  simp[EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
  rpt strip_tac >>
  `icf_outputs_single_def {PARAM} fn` by simp[] >>
  drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`ops` |-> `{PARAM}`]
    icf_outputs_single_def_writer_filter)) >> simp[]
QED

Theorem o2_simplify_cfg_stage_param_single_writers:
  walk_input_invariant unit supply /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
  EVERY ^param_single_writers (reachable_ctx unit.cu_context).ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit supply = SOME (out,supply') ==>
  EVERY ^param_single_writers (reachable_ctx out.cu_context).ctx_functions
Proof
  strip_tac >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[walk_input_invariant_def, unit_labels_wf_def] >>
  mp_tac (BETA_RULE (Q.INST [`ops` |-> `{PARAM}`,
    `scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
    `s` |-> `supply`, `s'` |-> `supply'`] simplify_cfg_stage_scoped_writers)) >>
  simp[] >> impl_tac
  >- (mp_tac (BETA_RULE (Q.INST [`names` |-> `ctx_fn_names (reachable_ctx unit.cu_context)`]
        param_cfg_writers_from_shape)) >> simp[]) >>
  strip_tac >>
  `set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  irule (BETA_RULE param_writers_from_icf) >>
  fs[EVERY_MEM, SUBSET_DEF, ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Theorem o2_forwarding_stage_param_single_writers:
  walk_input_invariant unit supply /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
  EVERY ^param_single_writers (reachable_ctx unit.cu_context).ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit supply = SOME (out,supply') ==>
  EVERY ^param_single_writers (reachable_ctx out.cu_context).ctx_functions
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`ops` |-> `{PARAM}`,
    `scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
    `s` |-> `supply`, `s'` |-> `supply'`] forwarding_stage_scoped_writers)) >>
  simp[] >> impl_tac
  >- (mp_tac (BETA_RULE (Q.INST [`names` |-> `ctx_fn_names (reachable_ctx unit.cu_context)`]
        param_cfg_writers_from_shape)) >> simp[EVERY_MEM, wf_function_def] >> metis_tac[]) >>
  strip_tac >>
  `set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`passes` |->
       `[CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  irule (BETA_RULE param_writers_from_icf) >>
  fs[EVERY_MEM, SUBSET_DEF, ctx_fn_names_def, reachable_ctx_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

Theorem o2_pre_inline_param_single_writers:
  walk_input_invariant unit supply /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  unit_fmp_unsealed unit /\
  EVERY ^param_single_writers (reachable_ctx unit.cu_context).ctx_functions /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar]]
    unit supply = SOME (out,supply') ==>
  EVERY ^param_single_writers (reachable_ctx out.cu_context).ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts unit.cu_context.ctx_functions))` by
    (fs[o1_source_unit_ok_at_def, EVERY_FLAT, EVERY_MAP, EVERY_MEM] >>
     rpt strip_tac >> res_tac >> gvs[raw_opcode_ok_def]) >>
  `EVERY (^param_cfg_writers (\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))))
      unit.cu_context.ctx_functions` by
    (mp_tac (BETA_RULE (Q.INST [`names` |-> `ctx_fn_names (reachable_ctx unit.cu_context)`]
        param_cfg_writers_from_shape)) >> simp[]) >>
  mp_tac (BETA_RULE (Q.INST [`ops` |-> `{PARAM}`] pre_inline_scoped_writers)) >>
  impl_tac >- (BETA_TAC >> fs[EVERY_MEM] >> metis_tac[]) >>
  metis_tac[BETA_RULE param_writers_from_icf]
QED
