Theory o2ForwardingStageFields
Ancestors
  internalReturnCopyFwdAddOrder internalReturnCopyFwdSim
  readonlyInvokeCopyFwdLabels readonlyInvokeCopyFwdPlan
  mappedFnProperty o1FnScheduleDecompHelpers unitLabelMap unitLabelMapEmpty
  o2DataLayout o2PassContract o2UnitShapeDefs unitShapeDefs venomCompilerWf venomWf
  o2WalkInputInvariant o2PreWalkOpcodes venomPipelineRunnerProps
  stackPlanTypes icfOutputsSingle
  venomCompilerTypes venomInst venomFnScheduleRunner venomFnScheduleRunnerProps
  venomPassDispatcher venomPipelineRunner passSharedDefs list

val forwarding_pair = ``
  [CFP_Simple VP_InternalReturnCopyForwarding;
   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Triviality ircf_function_labels:
  fn_labels (ircf_transform_function meta fns rma fn) = fn_labels fn
Proof
  mp_tac (Q.SPECL [`meta`, `fns`, `rma`, `fn`] ircf_transform_function_blocks) >>
  simp[fn_labels_def] >> strip_tac >>
  Cases_on `ch` >> simp[MAP_MAP_o, combinTheory.o_DEF, clear_nops_block_def]
QED

Triviality forwarding_pair_fields:
  run_configured_fn_pass_fold execute_configured_fn_pass rp ^forwarding_pair
    unit supply fn [] [] = SOME (out,labels,data_relabels,supply') ==>
  labels = [] /\ data_relabels = [] /\ supply' = supply /\
  fn_labels out = fn_labels fn
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[ircf_function_labels, ricf_transform_fn_labels]
QED

Triviality forwarding_pair_visit_fields:
  run_configured_fn_passes execute_configured_fn_pass rp ^forwarding_pair
    name unit supply = SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule (BETA_RULE forwarding_pair_fields) >> strip_tac >>
  drule replace_unique_function_MAP >> strip_tac >>
  drule lookup_unique_function_unique >> strip_tac >>
  gvs[no_ctor_empty_label_map, apply_unit_data_relabels_def, MAP_MAP_o,
      combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[]
QED

Theorem o2_forwarding_stage_fields:
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  out.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
  out.cu_data_segment = unit.cu_data_segment /\ supply' = supply
Proof
  strip_tac >>
  mp_tac (Q.INST [`holds` |-> `\u s.
     u.cu_context.ctx_entry = unit.cu_context.ctx_entry /\
     MAP (\fn. (fn.fn_name,fn_labels fn)) u.cu_context.ctx_functions =
       MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions /\
     u.cu_data_segment = unit.cu_data_segment /\ s = supply`,
     `passes` |-> `^forwarding_pair`, `s` |-> `supply`, `s'` |-> `supply'`]
    run_pipeline_stage_mapped_invariant) >>
  BETA_TAC >> simp[] >> disch_then irule >>
  rpt strip_tac >> drule (BETA_RULE forwarding_pair_visit_fields) >> simp[]
QED

Triviality function_labels_map_namespace:
  MAP (\fn. (fn.fn_name,fn_labels fn)) out.cu_context.ctx_functions =
    MAP (\fn. (fn.fn_name,fn_labels fn)) unit.cu_context.ctx_functions ==>
  unit_label_namespace out = unit_label_namespace unit
Proof
  disch_then (mp_tac o AP_TERM ``\xs : (string # string list) list. FLAT (MAP SND xs)``) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, unit_label_namespace_def, ETA_AX]
QED

val label_uses_ok = ``\i.
  (i.inst_opcode = DJMP ==>
     !l. MEM (Label l) (DROP 1 i.inst_operands) ==> listed_ok l) /\
  (!l. MEM (Label l) (inst_value_operands i) ==> value_ok l) /\
  (i.inst_opcode = MCOPY \/ i.inst_opcode = INVOKE ==>
     EVERY (\op. ~is_label_operand op) (DROP 1 i.inst_operands))``

val function_label_uses_ok = ``\fn.
  fn_inst_ids_distinct fn /\ EVERY ^label_uses_ok (fn_insts fn)``

val rename_vars = ``\op. case op of Var v => Var (rename v) | _ => op``

Triviality rename_vars_labels:
  (!op. is_label_operand (^rename_vars op) = is_label_operand op) /\
  (!l ops. MEM (Label l) (MAP ^rename_vars ops) <=> MEM (Label l) ops)
Proof
  conj_tac >- (Cases >> simp[is_label_operand_def]) >>
  simp[MEM_MAP] >> rpt gen_tac >> eq_tac >> rpt strip_tac
  >- (Cases_on `op` >> gvs[]) >>
  qexists_tac `Label l` >> simp[]
QED

Triviality phi_values_rename_vars:
  !ops. phi_value_operands (MAP ^rename_vars ops) =
        MAP ^rename_vars (phi_value_operands ops)
Proof
  recInduct phi_value_operands_ind >>
  rw[phi_value_operands_def] >> Cases_on `h` >> fs[phi_value_operands_def]
QED

Triviality value_operands_rename_vars:
  inst_value_operands
    (i with inst_operands := MAP ^rename_vars i.inst_operands) =
  MAP ^rename_vars (inst_value_operands i)
Proof
  Cases_on `i.inst_opcode` >> simp[inst_value_operands_def, phi_values_rename_vars] >>
  Cases_on `i.inst_operands` >> simp[inst_value_operands_def]
QED

Triviality ircf_label_uses:
  EVERY ^label_uses_ok (fn_insts fn) ==>
  EVERY ^label_uses_ok (fn_insts (ircf_transform_function meta fns rma fn))
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST [`P` |-> `^label_uses_ok`] ircf_transform_function_every)) >>
  simp[] >> reverse conj_tac
  >- simp[mk_nop_inst_def, inst_value_operands_def] >>
  simp[value_operands_rename_vars, GSYM MAP_DROP, EVERY_MAP,
       rename_vars_labels, combinTheory.o_DEF, EVERY_MEM] >>
  rpt strip_tac >> Cases_on `op` >> gvs[rename_vars_labels, is_label_operand_def] >>
  res_tac >> gvs[is_label_operand_def]
QED

Triviality ricf_label_uses:
  ^function_label_uses_ok fn ==>
  ^function_label_uses_ok (ricf_transform_function meta fns rma fn)
Proof
  BETA_TAC >> strip_tac >>
  conj_tac
  >- (irule (cj 2 (Q.INST [`ops` |-> `{}`] ricf_transform_function_single_writers_and_ids)) >>
      simp[icfOutputsSingleTheory.icf_outputs_single_def_def]) >>
  `EVERY (\i. i.inst_opcode = MCOPY \/ i.inst_opcode = INVOKE ==>
            EVERY (\op. ~is_label_operand op) (DROP 1 i.inst_operands))
     (fn_insts (ricf_transform_function meta fns rma fn))` by
    (irule (BETA_RULE (Q.INST
      [`Q` |-> `\opcode. opcode = MCOPY \/ opcode = INVOKE`,
       `P` |-> `\op. ~is_label_operand op`] ricf_transform_function_arg_every)) >>
     simp[is_label_operand_def, EVERY_MEM] >> fs[EVERY_MEM] >> metis_tac[]) >>
  simp[Once EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (`EVERY (\op. ~is_label_operand op) (DROP 1 i.inst_operands)` by
        (qpat_x_assum `EVERY _ (fn_insts (ricf_transform_function _ _ _ _))`
           (qspec_then `i` mp_tac o REWRITE_RULE [Once EVERY_MEM]) >> simp[]) >>
      Cases_on `i.inst_operands` >>
      fs[inst_value_operands_def, EVERY_MEM] >> metis_tac[is_label_operand_def]) >>
  drule_all ricf_transform_function_noninvoke_origin >> strip_tac >>
  qpat_x_assum `EVERY _ (fn_insts fn)`
    (qspec_then `i` mp_tac o REWRITE_RULE [Once EVERY_MEM]) >> simp[]
QED

Triviality forwarding_pair_label_uses:
  ^function_label_uses_ok fn /\
  run_configured_fn_pass_fold execute_configured_fn_pass rp ^forwarding_pair
    unit supply fn [] [] = SOME (out,labels,data_relabels,supply') ==>
  ^function_label_uses_ok out
Proof
  simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def,
       fn_pass_output_def, resolve_label_map_def, resolve_label_entries_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  irule (BETA_RULE ricf_label_uses) >>
  simp[ircf_transform_function_inst_ids_distinct, ircf_label_uses]
QED

Triviality forwarding_pair_visit_label_uses:
  EVERY ^function_label_uses_ok unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp ^forwarding_pair
    name unit supply = SOME (out,supply') ==>
  EVERY ^function_label_uses_ok out.cu_context.ctx_functions
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule (BETA_RULE forwarding_pair_fields) >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `^function_label_uses_ok fn` by
    (qpat_x_assum `EVERY _ unit.cu_context.ctx_functions`
       (qspec_then `fn` mp_tac o REWRITE_RULE [Once EVERY_MEM]) >> simp[]) >>
  `^function_label_uses_ok fn'` by
     metis_tac[BETA_RULE forwarding_pair_label_uses] >>
  drule replace_unique_function_MAP >> strip_tac >>
  gvs[no_ctor_empty_label_map, apply_unit_data_relabels_def, EVERY_MAP, combinTheory.o_DEF] >>
  simp[Once EVERY_MEM] >> rpt strip_tac >> IF_CASES_TAC >> simp[] >>
  qpat_x_assum `EVERY _ unit.cu_context.ctx_functions` mp_tac >>
  simp[Once EVERY_MEM]
QED

Triviality forwarding_stage_label_uses:
  EVERY ^function_label_uses_ok unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply = SOME (out,supply') ==>
  EVERY ^function_label_uses_ok out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (Q.INST [`holds` |-> `\u (s : ir_supply).
     EVERY ^function_label_uses_ok u.cu_context.ctx_functions`,
     `passes` |-> `^forwarding_pair`, `s` |-> `supply`, `s'` |-> `supply'`]
    run_pipeline_stage_mapped_invariant) >>
  BETA_TAC >> simp[] >> disch_then irule >>
  metis_tac[BETA_RULE forwarding_pair_visit_label_uses]
QED

Triviality shaped_forwarding_arguments:
  inst_shape_ok_at ShapeO2 i /\
  (i.inst_opcode = MCOPY \/ i.inst_opcode = INVOKE) ==>
  EVERY (\op. ~is_label_operand op) (DROP 1 i.inst_operands)
Proof
  simp[inst_shape_ok_at_def] >> rpt strip_tac >>
  Cases_on `i.inst_operands` >> gvs[Once o2_label_positions_ok_def] >>
  Cases_on `h` >> fs[label_positions_ok_def]
QED

val listed_ok = ``\l. MEM l (unit_data_label_refs unit)``
val value_ok = ``\l. ~MEM l (unit_label_namespace unit) /\
  (l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)``

val unit_label_uses_ok = subst
  [``listed_ok : string -> bool`` |-> listed_ok,
   ``value_ok : string -> bool`` |-> value_ok] function_label_uses_ok

Triviality shape_and_data_refs_label_uses:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_data_refs_ok unit ==>
  EVERY ^unit_label_uses_ok unit.cu_context.ctx_functions
Proof
  simp[Once EVERY_MEM] >> rpt strip_tac >>
  `o1_fn_shape_at ShapeO2 unit.cu_context fn` by
    (fs[o1_ctx_shape_at_def, Once EVERY_MEM] >> metis_tac[]) >>
  fs[o1_fn_shape_at_def, wf_function_def, fn_shape_ok_at_def] >>
  simp[Once EVERY_MEM] >> rpt strip_tac
  >- (Cases_on `i.inst_operands` >> fs[unit_data_refs_ok_def, ctx_djmp_listed_def] >>
      first_x_assum irule >> metis_tac[])
  >- (fs[unit_data_refs_ok_def] >> metis_tac[])
  >- (fs[unit_data_refs_ok_def] >> metis_tac[])
  >> irule shaped_forwarding_arguments >> fs[EVERY_MEM]
QED

Theorem o2_forwarding_stage_data_refs_ok:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_data_refs_ok unit /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply =
    SOME (out,supply') ==>
  unit_data_refs_ok out
Proof
  strip_tac >> drule o2_forwarding_stage_fields >> strip_tac >>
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
  drule o2_forwarding_stage_fields >> strip_tac >>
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
  `EVERY (\fn. fn_inst_ids_distinct fn /\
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
