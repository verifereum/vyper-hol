Theory o2SimplifyCfgPreWalkVisit
Ancestors
  o2SimplifyCfgPreWalkFn o2PassContract o2UnitShapeDefs o2DataLayoutProofs
  o2DataLabelRefs o2DataLayout o1PassContract o1FnScheduleDecompHelpers unitLabelMapIdentity
  unitLabelMap simplifyCfgLabelProps simplifyCfgPhiProps simplifyCfgDefs
  venomPassDispatcher venomFnScheduleRunnerProps venomFnScheduleRunner
  venomCompilerWf venomInst venomWf stackPlanTypes unitShapeDefs list pred_set

Theorem o2_label_value_nonterminator:
  o2_label_positions_ok inst /\ inst.inst_opcode <> PHI /\
  MEM (Label l) (inst_value_operands inst) ==>
  ~is_terminator inst.inst_opcode /\ MEM (Label l) inst.inst_operands
Proof
  strip_tac >> Cases_on `inst.inst_opcode` >>
  fs[inst_value_operands_def, is_terminator_def, Once o2_label_positions_ok_def] >>
  gvs[CasePreds ["list", "operand"], EVERY_MEM, is_label_operand_def] >>
  fs[Once label_positions_ok_def] >>
  gvs[CasePreds ["list", "operand"], EVERY_MEM, is_label_operand_def] >>
  rpt (CASE_TAC >> gvs[EVERY_MEM, is_label_operand_def]) >>
  metis_tac[is_label_operand_def]
QED

Triviality o2_install_operand_source:
  fn_invoke_ok names f /\ wf_function f /\
  EVERY o2_label_positions_ok (fn_insts f) /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
  MEM i (fn_insts f) /\ MEM (Label l) i.inst_operands ==>
  MEM l names /\ i.inst_opcode = INVOKE \/
  MEM l (fn_labels f) /\ is_terminator i.inst_opcode \/
  MEM (Label l) (inst_value_operands i) /\ ~is_terminator i.inst_opcode
Proof
  strip_tac >> `o2_label_positions_ok i /\ i.inst_opcode <> PHI` by fs[EVERY_MEM] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (fs[fn_invoke_ok_def] >> res_tac >>
      `label_positions_ok i` by fs[Once o2_label_positions_ok_def] >>
      metis_tac[invoke_label_operand_target]) >>
  Cases_on `is_terminator i.inst_opcode`
  >- (fs[wf_function_def, fn_succs_closed_def, fn_insts_MEM] >>
      `i = LAST bb.bb_instructions /\ bb.bb_instructions <> []` by
        metis_tac[simplifyCfgStructTheory.bb_well_formed_terminator_last, bb_well_formed_def] >>
      first_x_assum irule >> qexists_tac `bb` >> simp[] >>
      Cases_on `bb.bb_instructions` >> gvs[] >>
      simp[bb_succs_def, get_successors_def, MEM_MAP, MEM_FILTER, PULL_EXISTS] >>
      qexists_tac `Label l` >> simp[venomStateTheory.get_label_def]) >>
  Cases_on `i.inst_opcode` >> gvs[inst_value_operands_def, is_terminator_def]
QED

Triviality simplify_cfg_label_map_names:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  unit_labels_wf unit /\ MEM f unit.cu_context.ctx_functions /\
  label_map_transition (fn_labels f) labels (fn_labels g) /\
  f.fn_name = g.fn_name /\ fn_entry_label g = SOME g.fn_name ==>
  !l. MEM l (MAP FST labels) ==> ~MEM l (ctx_fn_names unit.cu_context)
Proof
  strip_tac >>
  `!h. MEM h unit.cu_context.ctx_functions ==> fn_entry_label h = SOME h.fn_name` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM] >>
  `!h. fn_entry_label h = SOME h.fn_name ==> MEM h.fn_name (fn_labels h)` by
    (rpt gen_tac >> Cases_on `h.fn_blocks` >> simp[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  simp[ctx_fn_names_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `FST edge = h.fn_name` >>
  `MEM h.fn_name (fn_labels h)` by metis_tac[] >>
  fs[label_map_transition_def, EVERY_MEM, MEM_MAP, PULL_EXISTS, unit_labels_wf_def] >>
  `h = f` by metis_tac[unit_distinct_function_labels] >> gvs[] >> metis_tac[]
QED

Triviality simplify_cfg_candidate_labels:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_labels_wf unit /\ unit_data_refs_ok unit /\
  lookup_unique_function f.fn_name unit.cu_context.ctx_functions = SOME f /\
  label_map_transition (fn_labels f) labels (fn_labels g) /\
  g.fn_name = f.fn_name /\ o1_fn_shape_at ShapeO2 unit.cu_context g /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> PHI) (fn_insts h)) unit.cu_context.ctx_functions /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) ==>
  !h i l. MEM h (MAP (\old. if old.fn_name = f.fn_name then g else old)
                          unit.cu_context.ctx_functions) /\
    MEM i (fn_insts h) /\ MEM (Label l) i.inst_operands ==> ~MEM l (MAP FST labels)
Proof
  strip_tac >> drule lookup_unique_function_member >> strip_tac >>
  `fn_entry_label g = SOME g.fn_name` by fs[o1_fn_shape_at_def, fn_shape_ok_at_def] >>
  `!l. MEM l (MAP FST labels) ==> ~MEM l (ctx_fn_names unit.cu_context)` by
    metis_tac[simplify_cfg_label_map_names] >>
  `!l. MEM l (MAP FST labels) ==> MEM l (fn_labels f) /\ ~MEM l (fn_labels g)` by
    (fs[label_map_transition_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!h i l. MEM h unit.cu_context.ctx_functions /\ MEM i (fn_insts h) /\
      MEM (Label l) (inst_value_operands i) ==> ~MEM l (MAP FST labels)` by
    (fs[unit_data_refs_ok_def] >> metis_tac[MEM_unit_label_namespace]) >>
  `!h. MEM h unit.cu_context.ctx_functions \/ h = g ==>
       wf_function h /\ fn_invoke_ok (ctx_fn_names unit.cu_context) h /\
       EVERY o2_label_positions_ok (fn_insts h) /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts h)` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[inst_shape_ok_at_def]) >>
  simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM edge labels` >>
  `MEM (FST edge) (MAP FST labels)` by (simp[MEM_MAP] >> qexists_tac `edge` >> simp[]) >>
  `MEM (FST edge) (fn_labels f) /\ ~MEM (FST edge) (fn_labels g) /\
   ~MEM (FST edge) (ctx_fn_names unit.cu_context)` by (res_tac >> simp[]) >>
  `wf_function (if old.fn_name = f.fn_name then g else old) /\
   fn_invoke_ok (ctx_fn_names unit.cu_context) (if old.fn_name = f.fn_name then g else old) /\
   EVERY o2_label_positions_ok (fn_insts (if old.fn_name = f.fn_name then g else old)) /\
   EVERY (\i. i.inst_opcode <> PHI) (fn_insts (if old.fn_name = f.fn_name then g else old))` by
    (IF_CASES_TAC >> metis_tac[]) >>
  drule_all o2_install_operand_source >> strip_tac >>
  Cases_on `old.fn_name = f.fn_name` >> gvs[SUBSET_DEF, MEM_FILTER] >>
  fs[unit_labels_wf_def] >> metis_tac[unit_distinct_function_labels]
QED

Theorem o2_simplify_cfg_pre_walk_visit:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\ unit_labels_wf unit /\ unit_data_refs_ok unit /\
  EVERY (\f. fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
    name unit supply = SOME (out,supply') ==>
  supply' = supply /\ unit_labels_wf out /\
  ?f g labels resolved.
    MEM f unit.cu_context.ctx_functions /\ f.fn_name = name /\ g.fn_name = name /\
    simplify_cfg_fn_with_labels f = (g,labels) /\ resolve_label_map labels = SOME resolved /\
    o1_fn_shape_at ShapeO2 unit.cu_context g /\ o1_fn_row 0 g /\
    out.cu_context = unit.cu_context with ctx_functions :=
      MAP (\h. if h.fn_name = name then g else h) unit.cu_context.ctx_functions /\
    unit_data_label_refs out = MAP (relabel_label resolved) (unit_data_label_refs unit) /\
    MAP (\ds. ds.ds_label) out.cu_data_segment = MAP (\ds. ds.ds_label) unit.cu_data_segment /\
    EVERY (\e. MEM (FST e) (fn_labels f) /\ MEM (SND e) (fn_labels f)) resolved
Proof
  strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  rename1 `lookup_unique_function name _ = SOME f` >>
  Cases_on `simplify_cfg_fn_with_labels f` >>
  fs[run_configured_fn_pass_fold_def, AllCaseEqs()] >> gvs[] >>
  rename1 `simplify_cfg_fn_with_labels f = (g,log)` >>
  rename1 `resolve_label_map log = SOME resolved` >>
  `o1_fn_shape_at ShapeO2 unit.cu_context f /\ fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
   EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `o1_fn_shape_at ShapeO2 unit.cu_context g /\ o1_fn_row 0 g /\
   set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
     set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))` by
    (mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `f` |-> `f`] simplify_cfg_o2_pre_walk_fn) >>
     simp[simplify_cfg_fn_def]) >>
  `ALL_DISTINCT (fn_labels f)` by fs[o1_fn_shape_at_def, wf_function_def] >>
  `label_map_transition (fn_labels f) log (fn_labels g)` by
    (mp_tac (Q.INST [`func` |-> `f`] simplify_cfg_fn_with_labels_transition) >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) (fn_insts g)` by
    (mp_tac (Q.INST [`fn` |-> `f`] simplify_cfg_fn_no_phi) >> simp[simplify_cfg_fn_def]) >>
  drule replace_unique_function_MAP >> strip_tac >>
  `mapped.cu_context = unit.cu_context with ctx_functions := fns` by
    (drule apply_unit_label_map_context >> simp[] >> disch_then irule >>
     mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `labels` |-> `log`, `unit` |-> `unit`]
       simplify_cfg_candidate_labels) >> fs[EVERY_MEM] >> metis_tac[]) >>
  `?rs. resolve_label_map log = SOME rs /\
        EVERY (\entry. MEM (SND entry) (fn_labels f)) rs` by
    (irule chronological_label_map_resolves_endpoints >> fs[label_map_transition_def]) >>
  gvs[] >> fs[label_map_transition_def, MEM_MAP, EVERY_MEM] >>
  simp[apply_unit_data_relabels_context, apply_unit_data_relabels_refs,
       apply_unit_data_relabels_headers, unit_data_label_refs_def] >>
  qexistsl_tac [`f`, `g`, `log`, `resolved`] >> simp[] >> rpt strip_tac >>
  drule resolve_label_map_sources >> strip_tac >>
  `MEM (FST e) (MAP FST resolved)` by (simp[MEM_MAP] >> qexists_tac `e` >> simp[]) >>
  qpat_x_assum `MEM (FST e) (MAP FST resolved)` mp_tac >>
  qpat_assum `MAP FST resolved = MAP FST log` (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[MEM_MAP] >> metis_tac[]
QED
