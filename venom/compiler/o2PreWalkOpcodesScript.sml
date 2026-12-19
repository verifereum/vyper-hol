Theory o2PreWalkOpcodes
Ancestors
  cfgTransform icfOutputsSingle internalReturnCopyFwdAddOrder internalReturnCopyFwdSim
  list mappedFnProperty
  readonlyInvokeCopyFwdLabels readonlyInvokeCopyFwdPlan passSharedDefs
  simplifyCfgDefs simplifyCfgInvariant unitLabelMap
  unitShapeDefs o2UnitShapeDefs venomFnScheduleRunner venomPipelineRunnerProps
  venomInst venomPassDispatcher venomPipelineRunner venomWf

val forwarding_opcodes = ``\fn.
  fn_inst_ids_distinct fn /\ EVERY (\i. op_ok fn.fn_name i.inst_opcode) (fn_insts fn)``

Triviality forwarding_passes_opcodes:
  (!name. op_ok name NOP) /\ ^forwarding_opcodes f /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp
    [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
    unit s f [] [] = SOME (g,labels,relabels,s') ==>
  ^forwarding_opcodes g
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, unitLabelMapTheory.resolve_label_map_def,
       unitLabelMapTheory.resolve_label_entries_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  qmatch_goalsub_abbrev_tac `ricf_transform_function _ _ _ mid` >>
  `fn_inst_ids_distinct mid` by
    simp[Abbr `mid`, ircf_transform_function_inst_ids_distinct] >>
  `mid.fn_name = f.fn_name` by
    (simp[Abbr `mid`] >> metis_tac[ircf_transform_function_blocks]) >>
  `EVERY (\i. op_ok f.fn_name i.inst_opcode) (fn_insts mid)` by
    (simp[Abbr `mid`] >>
     irule (BETA_RULE (Q.INST [`P` |-> `\i. op_ok f.fn_name i.inst_opcode`]
       ircf_transform_function_every)) >>
     simp[mk_nop_inst_def]) >>
  conj_tac >-
    (irule (cj 2 (Q.INST [`ops` |-> `{}`] ricf_transform_function_single_writers_and_ids)) >>
     simp[icf_outputs_single_def_def]) >>
  simp[ricf_transform_function_fn_name] >>
  irule (BETA_RULE (Q.INST [`P` |-> `\i. op_ok f.fn_name i.inst_opcode`]
    ricf_transform_function_every)) >>
  simp[ricf_inst_edit_def] >> rpt strip_tac >> gvs[]
QED

Theorem o2_forwarding_stage_named_opcode_every:
  (!name. op_ok name NOP) /\ EVERY ^forwarding_opcodes unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^forwarding_opcodes out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `^forwarding_opcodes`,
    `passes` |-> `[CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]`]
    run_pipeline_stage_preserves_fn_every) >>
  BETA_TAC >> simp[] >> impl_tac >-
    (conj_tac >-
       (rpt gen_tac >> strip_tac >> drule_all (BETA_RULE forwarding_passes_opcodes) >> simp[]) >>
     simp[fn_inst_ids_distinct_def, fn_insts_def, subst_label_map_fn_def,
          subst_label_map_block_def, subst_label_map_inst_def, MAP_MAP_o, combinTheory.o_DEF,
          subst_label_map_blocks_opcode_every]) >>
  simp[]
QED

Theorem o2_forwarding_stage_opcode_every:
  op_ok NOP /\
  EVERY (\fn. fn_inst_ids_distinct fn /\ EVERY (\i. op_ok i.inst_opcode) (fn_insts fn))
    unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY (\fn. fn_inst_ids_distinct fn /\ EVERY (\i. op_ok i.inst_opcode) (fn_insts fn))
    out.cu_context.ctx_functions
Proof
  mp_tac (BETA_RULE (Q.INST [`op_ok` |-> `\name opcode. opcode_ok opcode`]
    o2_forwarding_stage_named_opcode_every)
    |> Q.INST [`opcode_ok` |-> `op_ok`]) >> simp[]
QED

Theorem o2_source_unit_no_memtop:
  o1_source_unit_ok_at ShapeO2 unit ==>
  EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn))
    unit.cu_context.ctx_functions
Proof
  simp[o1_source_unit_ok_at_def, raw_opcode_ok_def, EVERY_MEM] >>
  rpt strip_tac >> res_tac >> gvs[]
QED

Theorem o2_simplify_cfg_stage_opcode_every:
  op_ok NOP /\ op_ok ASSIGN /\ op_ok JMP /\
  EVERY (\f. EVERY (\i. op_ok i.inst_opcode) (fn_insts f))
    unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit s = SOME (out,s') ==>
  EVERY (\f. EVERY (\i. op_ok i.inst_opcode) (fn_insts f))
    out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`P` |-> `\f. EVERY (\i. op_ok i.inst_opcode) (fn_insts f)`,
    `passes` |-> `[CFP_Simple VP_SimplifyCFG]`] run_pipeline_stage_preserves_fn_every) >>
  BETA_TAC >> simp[fn_insts_def, subst_label_map_fn_def,
                   subst_label_map_blocks_opcode_every] >>
  impl_tac >-
    (simp[GSYM fn_insts_def, run_configured_fn_pass_fold_def, AllCaseEqs()] >>
     rpt gen_tac >> strip_tac >> gvs[] >>
     mp_tac (Q.INST [`R` |-> `op_ok`] simplify_cfg_fn_with_labels_opcodes) >> simp[]) >>
  simp[]
QED
