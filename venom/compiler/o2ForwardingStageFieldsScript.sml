Theory o2ForwardingStageFields
Ancestors
  o2ForwardingStageMap o2RowCopyForwarding unitLabelMap
  o2DataLayout o2PassContract o2UnitShapeDefs unitShapeDefs venomCompilerWf venomWf
  o2WalkInputInvariant o2PreWalkOpcodes venomPipelineRunnerProps
  stackPlanTypes dretDesugarDefs
  venomCompilerTypes venomInst venomFnScheduleRunner venomFnScheduleRunnerProps
  venomPassDispatcher venomPipelineRunner passSharedDefs venomState list

val forwarding_pair = ``
  [CFP_Simple VP_InternalReturnCopyForwarding;
   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Theorem o2_forwarding_stage_fields:
  EVERY wf_function unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply
Proof
  mp_tac (Q.INST [`P` |-> `K (T : bool)`] o2_forwarding_stage_map) >> simp[ETA_AX]
QED

Triviality function_labels_map_namespace:
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions ==>
  unit_label_namespace out = unit_label_namespace unit
Proof
  disch_then (mp_tac o AP_TERM ``\xs : (string # string list) list. FLAT (MAP SND xs)``) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, unit_label_namespace_def, ETA_AX]
QED

Triviality mem_label_get_label:
  MEM (Label l) ops <=> MEM (SOME l) (MAP get_label ops)
Proof
  Induct_on `ops` >> simp[] >> Cases_on `h` >> simp[get_label_def]
QED

Triviality phi_value_label_projection:
  !xs ys. MAP get_label xs = MAP get_label ys ==>
    MAP get_label (phi_value_operands xs) = MAP get_label (phi_value_operands ys)
Proof
  recInduct phi_value_operands_ind >>
  simp[phi_value_operands_def] >> rpt strip_tac >>
  namedCases_on `ys` ["", "head tail"] >> gvs[phi_value_operands_def] >>
  namedCases_on `tail` ["", "value rest"] >> gvs[phi_value_operands_def] >>
  Cases_on `head` >> gvs[get_label_def, phi_value_operands_def] >> metis_tac[]
QED

Triviality instruction_value_label_projection:
  j.inst_opcode = i.inst_opcode /\
  MAP get_label j.inst_operands = MAP get_label i.inst_operands ==>
  MAP get_label (inst_value_operands j) = MAP get_label (inst_value_operands i)
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  simp[inst_value_operands_def, phi_value_label_projection] >>
  namedCases_on `i.inst_operands` ["", "head tail"] >>
  namedCases_on `j.inst_operands` ["", "new_head new_tail"] >>
  gvs[inst_value_operands_def]
QED

val label_uses = ``\i.
  (i.inst_opcode = DJMP ==>
    !l. MEM (Label l) (DROP 1 i.inst_operands) ==> listed_ok l) /\
  (!l. MEM (Label l) (inst_value_operands i) ==> value_ok l)``

Triviality instruction_label_uses_from_projection:
  ^label_uses i /\
  (j.inst_opcode = i.inst_opcode /\
   MAP get_label j.inst_operands = MAP get_label i.inst_operands \/
   i.inst_opcode = MCOPY /\ j = mk_nop_inst i) ==>
  ^label_uses j
Proof
  BETA_TAC >> strip_tac
  >- (drule_all instruction_value_label_projection >> strip_tac >>
      fs[mem_label_get_label, MAP_DROP]) >>
  simp[mk_nop_inst_def, inst_value_operands_def]
QED

val forwarding_label_shape = ``\fn.
  fn_inst_wf fn /\ no_dret fn /\
  EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn) /\
  EVERY (\i. i.inst_opcode = MCOPY ==> i.inst_outputs = []) (fn_insts fn)``

val function_label_uses_ok = ``\fn.
  ^forwarding_label_shape fn /\ EVERY ^label_uses (fn_insts fn)``

Triviality forwarding_label_uses:
  EVERY ^label_uses (fn_insts f) /\
  (!j. MEM j (fn_insts g) ==>
    ?i. MEM i (fn_insts f) /\
      (j.inst_opcode = i.inst_opcode /\
       MAP get_label j.inst_operands = MAP get_label i.inst_operands \/
       i.inst_opcode = MCOPY /\ j = mk_nop_inst i)) ==>
  EVERY ^label_uses (fn_insts g)
Proof
  PURE_REWRITE_TAC[EVERY_MEM] >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >> gen_tac >> disch_tac >>
  rename1 `MEM j (fn_insts g)` >>
  qpat_x_assum `!j. MEM j (fn_insts g) ==> _` (qspec_then `j` mp_tac) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `!e. MEM e (fn_insts f) ==> _` (qspec_then `i` mp_tac) >>
  simp[] >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`i` |-> `i`, `j` |-> `j`]
    instruction_label_uses_from_projection)) >> simp[]
QED

Triviality forwarding_stage_label_uses:
  EVERY (\fn. wf_function fn /\ ^function_label_uses_ok fn) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply = SOME (out,supply') ==>
  EVERY ^function_label_uses_ok out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^function_label_uses_ok`] o2_forwarding_stage_map)) >>
  simp[] >> impl_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac
      >- (mp_tac (BETA_RULE (Q.INST [`f` |-> `fn`, `extra` |-> `K (K T)`]
            ircf_transform_inst_shape_with)) >>
          simp[] >> strip_tac >> metis_tac[BETA_RULE forwarding_label_uses])
      >> mp_tac (BETA_RULE (Q.INST [`f` |-> `fn`, `extra` |-> `K (K T)`]
           ricf_transform_inst_shape_with)) >>
      simp[] >> strip_tac >> metis_tac[BETA_RULE forwarding_label_uses]) >>
  disch_then (mp_tac o List.last o CONJUNCTS) >>
  PURE_REWRITE_TAC[EVERY_MEM] >> metis_tac[]
QED

val listed_ok = ``\l. MEM l (unit_data_label_refs unit)``
val value_ok = ``\l. ~MEM l (unit_label_namespace unit) /\
  (l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)``

val unit_label_uses_ok = subst
  [``listed_ok : string -> bool`` |-> listed_ok,
   ``value_ok : string -> bool`` |-> value_ok] function_label_uses_ok

Triviality shape_and_data_refs_label_uses:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_data_refs_ok unit ==>
  EVERY (\fn. wf_function fn /\ ^unit_label_uses_ok fn) unit.cu_context.ctx_functions
Proof
  simp[Once EVERY_MEM] >> rpt strip_tac >>
  `o1_fn_shape_at ShapeO2 unit.cu_context fn` by
    (fs[o1_ctx_shape_at_def, Once EVERY_MEM] >> metis_tac[]) >>
  fs[o1_fn_shape_at_def, fn_shape_ok_at_def]
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      `inst_wf i` by (fs[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
      qpat_x_assum `inst_wf i` mp_tac >> simp[Once inst_wf_def]) >>
  simp[Once EVERY_MEM] >> rpt strip_tac
  >- (Cases_on `i.inst_operands` >> fs[unit_data_refs_ok_def, ctx_djmp_listed_def] >>
      first_x_assum irule >> metis_tac[]) >>
  fs[unit_data_refs_ok_def] >> metis_tac[]
QED

Theorem o2_forwarding_stage_data_refs_ok:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_data_refs_ok unit /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  unit_data_refs_ok out
Proof
  strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all o2_forwarding_stage_fields >> strip_tac >>
  drule function_labels_map_namespace >> strip_tac >>
  drule_all (BETA_RULE shape_and_data_refs_label_uses) >> strip_tac >>
  `EVERY ^unit_label_uses_ok out.cu_context.ctx_functions` by
    (BETA_TAC >> mp_tac (BETA_RULE (Q.INST
       [`listed_ok` |-> `^listed_ok`, `value_ok` |-> `^value_ok`,
        `rp` |-> `rp`, `supply` |-> `supply`, `supply'` |-> `supply'`]
       forwarding_stage_label_uses)) >> simp[]) >>
  qpat_x_assum `unit_data_refs_ok unit`
    (strip_assume_tac o PURE_REWRITE_RULE [unit_data_refs_ok_def]) >>
  `unit_data_label_refs out = unit_data_label_refs unit` by simp[unit_data_label_refs_def] >>
  ASM_REWRITE_TAC[unit_data_refs_ok_def, ctx_djmp_listed_def] >>
  rpt strip_tac >> fs[EVERY_MEM]
  >- (`DROP 1 inst.inst_operands = ops` by simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem o2_forwarding_stage_invariant:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_ctx_shape_at ShapeO2 (reachable_ctx out.cu_context) /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  walk_input_invariant out supply'
Proof
  strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all o2_forwarding_stage_fields >> strip_tac >>
  drule function_labels_map_namespace >> strip_tac >>
  qpat_x_assum `walk_input_invariant _ _`
    (strip_assume_tac o REWRITE_RULE [walk_input_invariant_def]) >>
  drule_all o2_forwarding_stage_data_refs_ok >> strip_tac >>
  `unit_data_label_refs out = unit_data_label_refs unit` by simp[unit_data_label_refs_def] >>
  `ctx_fn_names out.cu_context = ctx_fn_names unit.cu_context` by
    (qpat_assum `MAP _ _ = MAP _ _`
       (mp_tac o AP_TERM ``MAP FST : (string # string list) list -> string list``) >>
     simp[MAP_MAP_o, combinTheory.o_DEF, ctx_fn_names_def]) >>
  `list_subset (unit_invoke_targets out) (unit_invoke_targets unit)` by
    (drule (SIMP_RULE (srw_ss()) [] (Q.INST [`stage` |-> `PS_MapFunctions ^forwarding_pair`]
       run_pipeline_stage_structural)) >> simp[]) >>
  `EVERY (\fn. wf_function fn /\
      EVERY (\i. i.inst_opcode = DJMP ==> unit.cu_context.ctx_entry = SOME fn.fn_name) (fn_insts fn))
    unit.cu_context.ctx_functions` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  drule_all (BETA_RULE (Q.INST [`op_ok` |-> `\name opcode.
    opcode = DJMP ==> unit.cu_context.ctx_entry = SOME name`]
    o2_forwarding_stage_named_opcode_every)
    |> SIMP_RULE (srw_ss()) []) >> strip_tac >>
  `ctx_wf out.cu_context` by
    (asm_simp_tac bool_ss [ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
     fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def]) >>
  `unit_labels_wf out` by
    (ASM_REWRITE_TAC[unit_labels_wf_def, unit_data_labels_consistent_def] >>
     fs[unit_labels_wf_def, unit_data_labels_consistent_def]) >>
  asm_simp_tac bool_ss [walk_input_invariant_def] >>
  rpt conj_tac
  >- (fs[EVERY_MEM] >> metis_tac[])
  >- (fs[list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  rpt strip_tac >>
  `?fn. MEM fn unit.cu_context.ctx_functions /\
        unit.cu_context.ctx_entry = SOME fn.fn_name /\ MEM l (fn_labels fn)` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  qpat_assum `MAP _ _ = MAP _ _`
    (mp_tac o AP_TERM ``MEM (fn.fn_name,fn_labels fn)``) >>
  simp[MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED
