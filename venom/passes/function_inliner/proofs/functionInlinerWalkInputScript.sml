Theory functionInlinerWalkInput
Ancestors
  o2WalkInputInvariant functionInlinerSnapshotFoldShape functionInlinerLabelNamespace
  functionInlinerStageOpcodes functionInlinerPreFmpSyntax functionInlinerSiteShape
  functionInlinerContract o2FunctionInlinerContract o2UnitShapeDefs o2PassContract
  o2DataLabelRefs o2DataLayout venomPipelineRunner venomFnScheduleRunner venomCompilerWf irSupply
  venomInst venomWf fcgDefs fcgBridge ctxLookupAgree cfgTransform icfOutputsSingle
  unitShapeDefs string list arithmetic

Triviality unit_invoke_targets_origin:
  MEM entry (unit_invoke_targets unit) <=>
  ?fn i args. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
              i.inst_opcode = INVOKE /\ i.inst_operands = Label entry :: args
Proof
  simp[unit_invoke_targets_def, fn_invoke_targets_def, fcg_scan_function_def,
       mem_get_invoke_targets, MEM_FLAT, MEM_MAP, PULL_EXISTS]
QED

Triviality entry_in_unit_namespace:
  ctx_wf unit.cu_context /\ unit.cu_context.ctx_entry = SOME entry /\
  o1_ctx_shape_at ShapeO2 (reachable_ctx unit.cu_context) ==>
  MEM entry (unit_label_namespace unit)
Proof
  strip_tac >>
  `fcg_is_reachable (fcg_analyze unit.cu_context) entry` by metis_tac[fcg_analyze_entry_reachable] >>
  `?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = entry` by
    (fs[ctx_wf_def, ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
  `MEM fn (reachable_ctx unit.cu_context).ctx_functions` by simp[reachable_ctx_def, MEM_FILTER] >>
  `fn_entry_label fn = SOME fn.fn_name` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM] >> metis_tac[]) >>
  simp[MEM_unit_label_namespace] >> qexists_tac `fn` >>
  Cases_on `fn.fn_blocks` >> fs[fn_entry_label_def, fn_labels_def, entry_block_def]
QED

Theorem o2_inline_walk_input_carry:
  !rp threshold unit supply unit' supply'.
    walk_input_invariant unit supply /\
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    EVERY pre_fmp_syntax_ok (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (icf_outputs_single_def {DALLOCA})
      (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\label. ~isPREFIX "inl" label) (unit_label_namespace unit) /\
    EVERY (\fn. EVERY (\var. ~isPREFIX "inl" var) (cfgTransform$fn_all_vars fn))
      (reachable_ctx unit.cu_context).ctx_functions /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) unit supply =
      SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    EVERY (\fn. fn_defs_reach_uses fn /\ pre_fmp_syntax_ok fn)
      (reachable_ctx unit'.cu_context).ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  `unit'.cu_context = function_inliner_ctx threshold unit.cu_context /\
   unit'.cu_data_segment = unit.cu_data_segment /\
   supply' = ir_supply_join supply (init_ir_supply unit')` by
    gvs[run_pipeline_stage_def] >>
  `unit_data_label_refs unit' = unit_data_label_refs unit` by simp[unit_data_label_refs_def] >>
  `EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx unit.cu_context).ctx_functions` by
    (simp_tac bool_ss [EVERY_APPEND, EVERY_MEM] >>
     fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
     metis_tac[MEM_unit_label_namespace]) >>
  qpat_x_assum `walk_input_invariant _ _`
    (strip_assume_tac o REWRITE_RULE [walk_input_invariant_def]) >>
  `inliner_shape_ok_at ShapeO2 unit'.cu_context` by
    (drule_all function_inliner_ctx_shape_o2 >> asm_simp_tac bool_ss []) >>
  `EVERY pre_fmp_syntax_ok (reachable_ctx unit'.cu_context).ctx_functions` by
    (drule_all function_inliner_ctx_pre_fmp_syntax_o2 >> asm_simp_tac bool_ss []) >>
  `?entry. unit.cu_context.ctx_entry = SOME entry` by metis_tac[ctx_wf_def, ctx_has_entry_def] >>
  `~isPREFIX "inl" entry` by
    (drule_all entry_in_unit_namespace >>
     qpat_assum `EVERY _ (unit_label_namespace unit)`
       (mp_tac o Q.SPEC `entry` o REWRITE_RULE [EVERY_MEM]) >>
     simp_tac bool_ss []) >>
  `!fn i args. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
       i.inst_opcode = INVOKE ==> i.inst_operands <> Label entry :: args` by
    metis_tac[unit_invoke_targets_origin] >>
  `!fn i. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
       i.inst_opcode = DJMP ==> fn.fn_name = entry` by metis_tac[optionTheory.SOME_11] >>
  drule_all run_inline_stage_djmp_origins >> strip_tac >>
  `!l. MEM l (unit_data_label_refs unit') ==>
       ?fn. MEM fn unit'.cu_context.ctx_functions /\
            unit'.cu_context.ctx_entry = SOME fn.fn_name /\ MEM l (fn_labels fn)` by
    (rpt strip_tac >>
     `?fn. MEM fn unit.cu_context.ctx_functions /\ fn.fn_name = entry /\ MEM l (fn_labels fn)` by
       metis_tac[optionTheory.SOME_11] >>
     metis_tac[function_inliner_ctx_preserves_entry_label_o2]) >>
  `ALL_DISTINCT (unit_label_namespace unit')` by
    (qpat_assum `unit_labels_wf unit`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [unit_labels_wf_def, unit_label_namespace_def]) >>
     qpat_assum `EVERY _ (unit_label_namespace unit)`
       (assume_tac o REWRITE_RULE [unit_label_namespace_def]) >>
     drule_all function_inliner_ctx_distinct_labels_o2 >>
     asm_simp_tac bool_ss [unit_label_namespace_def]) >>
  `unit_labels_wf unit'` by
    (simp_tac bool_ss [unit_labels_wf_def, unit_data_labels_consistent_def, EVERY_MEM] >>
     metis_tac[MEM_unit_label_namespace]) >>
  `!l. ~isPREFIX "inl" l /\ ~MEM l (unit_label_namespace unit) ==>
       ~MEM l (unit_label_namespace unit')` by
    metis_tac[run_inline_stage_original_label, MEM_unit_label_namespace] >>
  qpat_x_assum `unit_data_refs_ok unit`
    (strip_assume_tac o REWRITE_RULE [unit_data_refs_ok_def]) >>
  qabbrev_tac `allowed = \l. l = "code_end" \/
    ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l` >>
  `!l. allowed l ==> ~isPREFIX "inl" l /\ ~MEM l (unit_label_namespace unit)` by
    (simp_tac bool_ss [Abbr `allowed`] >> rpt strip_tac >>
     gvs[EVERY_MEM, Excl "MEM_unit_label_namespace", Excl "isPREFIX", Excl "isPREFIX_def"] >>
     fs[isPREFIX_THM]) >>
  `!fn i l. MEM fn unit.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
      MEM (Label l) (inst_value_operands i) ==> allowed l` by
    (simp_tac bool_ss [Abbr `allowed`] >> metis_tac[]) >>
  `!fn i l. MEM fn unit'.cu_context.ctx_functions /\ MEM i (fn_insts fn) /\
      MEM (Label l) (inst_value_operands i) ==> ~MEM l (unit_label_namespace unit') /\ allowed l` by
    (qpat_assum `!l. allowed l ==> _`
       (assume_tac o REWRITE_RULE [unit_label_namespace_def]) >>
     drule_all (Q.INST [`P` |-> `allowed`, `C` |-> `unit.cu_context`]
       function_inliner_ctx_value_labels_o2) >>
     asm_simp_tac bool_ss [unit_label_namespace_def] >> metis_tac[]) >>
  `unit_data_refs_ok unit'` by
    (simp_tac bool_ss [unit_data_refs_ok_def] >> rpt conj_tac
     >- fs[]
     >- (first_x_assum irule >> simp[isPREFIX_THM])
     >- (first_x_assum irule >> simp[isPREFIX_THM])
     >- (asm_simp_tac bool_ss [] >> metis_tac[EVERY_MEM])
     >- (rpt strip_tac >>
         `ctx_djmp_listed unit.cu_context l` by
           (qpat_x_assum `ctx_djmp_listed unit'.cu_context l`
              (strip_assume_tac o REWRITE_RULE [ctx_djmp_listed_def]) >>
            simp_tac bool_ss [ctx_djmp_listed_def] >> metis_tac[]) >>
         metis_tac[])
     >- (asm_simp_tac bool_ss [Abbr `allowed`] >> metis_tac[])) >>
  `ir_supply_inst_ok supply'` by
    (assume_tac (Q.INST [`unit` |-> `unit'`] init_ir_supply_inst_ok) >>
     fs[ir_supply_inst_ok_def, ir_supply_join_def, EVERY_MEM, MEM_APPEND, MAX_LT] >>
     metis_tac[]) >>
  simp_tac bool_ss [walk_input_invariant_def, EVERY_MEM] >> rpt conj_tac
  >- metis_tac[inliner_shape_ctx_wf_at]
  >- fs[inliner_shape_ok_at_def]
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- metis_tac[]
  >- (asm_simp_tac bool_ss [unit_invoke_targets_origin, optionTheory.SOME_11] >> metis_tac[])
  >- first_assum ACCEPT_TAC
  >- metis_tac[] >>
  fs[inliner_shape_ok_at_def, EVERY_MEM] >> metis_tac[]
QED
