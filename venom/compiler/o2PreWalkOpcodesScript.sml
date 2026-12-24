Theory o2PreWalkOpcodes
Ancestors
  cfgTransform copyFwdLabels o2ForwardingStageMap o2RowCopyForwarding
  list mappedFnProperty
  simplifyCfgDefs simplifyCfgInvariant unitLabelMap
  unitShapeDefs o2UnitShapeDefs venomFnScheduleRunner venomPipelineRunnerProps
  venomInst venomPassDispatcher venomPipelineRunner venomWf

val forwarding_opcodes = ``\fn.
  wf_function fn /\ EVERY (\i. op_ok fn.fn_name i.inst_opcode) (fn_insts fn)``

Triviality forwarding_opcode_projection:
  (!opcode. opcode <> NOP /\ EVERY (\i. i.inst_opcode <> opcode) (fn_insts f) ==>
            EVERY (\i. i.inst_opcode <> opcode) (fn_insts g)) /\
  g.fn_name = f.fn_name /\ op_ok f.fn_name NOP /\
  EVERY (\i. op_ok f.fn_name i.inst_opcode) (fn_insts f) ==>
  EVERY (\i. op_ok g.fn_name i.inst_opcode) (fn_insts g)
Proof
  simp[EVERY_MEM] >> strip_tac >> qx_gen_tac `i` >> strip_tac >> CCONTR_TAC >>
  qpat_x_assum `!opcode. _` (qspec_then `i.inst_opcode` mp_tac) >>
  metis_tac[]
QED

Theorem o2_forwarding_stage_named_opcode_every:
  (!name. op_ok name NOP) /\ EVERY ^forwarding_opcodes unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY ^forwarding_opcodes out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |->
    `\fn. EVERY (\i. op_ok fn.fn_name i.inst_opcode) (fn_insts fn)`,
    `supply` |-> `s`, `supply'` |-> `s'`] o2_forwarding_stage_map)) >>
  simp[] >> impl_tac >-
    (conj_tac >> rpt gen_tac >> strip_tac
     >- (mp_tac (Q.INST [`f` |-> `fn`] ircf_transform_wf_cfg_opcodes) >>
         simp[] >> strip_tac >>
         `(ircf_transform_function meta fns rma fn).fn_name = fn.fn_name` by
           (once_rewrite_tac[ircf_transform_function_with_blocks] >> simp[]) >>
         mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `ircf_transform_function meta fns rma fn`]
           forwarding_opcode_projection) >> simp[])
     >> mp_tac (Q.INST [`f` |-> `fn`] ricf_transform_wf_cfg_opcodes) >>
     simp[] >> strip_tac >>
     `(ricf_transform_function rule meta fns rma fn).fn_name = fn.fn_name` by
       (once_rewrite_tac[ricf_transform_function_with_blocks] >> simp[]) >>
     mp_tac (Q.INST [`f` |-> `fn`, `g` |-> `ricf_transform_function rule meta fns rma fn`]
       forwarding_opcode_projection) >> simp[]) >>
  simp[]
QED

Theorem o2_forwarding_stage_opcode_every:
  op_ok NOP /\
  EVERY (\fn. wf_function fn /\ EVERY (\i. op_ok i.inst_opcode) (fn_insts fn))
    unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions
      [CFP_Simple VP_InternalReturnCopyForwarding; CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit s = SOME (out,s') ==>
  EVERY (\fn. wf_function fn /\ EVERY (\i. op_ok i.inst_opcode) (fn_insts fn))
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
