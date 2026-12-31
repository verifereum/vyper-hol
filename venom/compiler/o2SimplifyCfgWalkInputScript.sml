Theory o2SimplifyCfgWalkInput
Ancestors
  o2DataLabelRefs
  o2SimplifyCfgPreWalkFields o2WalkInputInvariant o2UnitShapeDefs o2PassContract
  unitShapeDefs o1PassContract fmpRestoreCheck venomPipelineRunnerProps
  o2SimplifyCfgPreWalkFn o2SimplifyCfgPreWalkVisit o2ForwardingWalkInput o2DataLayout
  o2ForwardingStageMap o2ForwardingStageFields o2ForwardingFnShape
  o2RowCopyForwarding o2WalkInputStatements
  simplifyCfgDjumpDataOrigin simplifyCfgDefs simplifyCfgInvariant simplifyCfgPhiProps simplifyCfgLabelProps
  simplifyCfgPhiRepair o2ScfgDjumpLayout o2UnitShapeDefs o1ComposeSupport
  o1FnScheduleDecompHelpers venomFnScheduleRunnerProps venomCompilerWf
  venomPipelineRunner venomFnScheduleRunner venomPassDispatcher venomInst venomWf venomExecProofs
  venomFnInstsProofs stackPlanTypes callLayoutDefs rich_list list pred_set string
  o2WalkInputRankStatements functionInlinerContract fnOutputNames cfgTransformProps
  o2PreWalkOpcodes
  firstRepeatCfgCollapse firstRepeatSimplifyOrigins firstRepeatPhi

Triviality shape_o2_source_scfg_inputs:
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit ==>
  EVERY (\f. fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit.cu_context.ctx_functions
Proof
  simp[Once EVERY_MEM] >> rpt strip_tac >>
  fs[o1_source_unit_ok_at_def, unit_defs_reach_uses_def, EVERY_MEM]
  >~ [`pre_fmp_syntax_ok f`]
  >- (CCONTR_TAC >>
      `!i. MEM i (fn_insts f) ==> raw_opcode_ok i.inst_opcode` by metis_tac[] >>
      qpat_x_assum `~pre_fmp_syntax_ok f` mp_tac >>
      simp[pre_fmp_syntax_ok_def, EVERY_MEM] >>
      qx_gen_tac `inst` >> rpt strip_tac >>
      `raw_opcode_ok inst.inst_opcode` by metis_tac[] >>
      Cases_on `inst.inst_opcode` >> fs[raw_opcode_ok_def, pre_fmp_opcode_def]) >>
  qx_gen_tac `x` >> strip_tac >>
  `raw_opcode_ok x.inst_opcode \/ x.inst_opcode = SETFMP` by metis_tac[] >>
  fs[raw_opcode_ok_def]
QED

Triviality run_named_fn_schedules_suffix_invariant:
  (!name names u a v b. holds (name::names) u a /\
     run_configured_fn_passes execute_configured_fn_pass rp passes name u a =
       SOME (v,b) ==> holds names v b) ==>
  !names unit s out s'.
    holds names unit s /\
    run_named_fn_schedules execute_configured_fn_pass rp passes names unit s =
      SOME (out,s') ==> holds [] out s'
Proof
  strip_tac >> Induct >- simp[run_named_fn_schedules_def] >>
  rpt strip_tac >> drule run_named_fn_schedules_cons_success >> strip_tac >>
  `holds names unit1 supply1` by
    (qpat_assum `!name names u a v b. _ ==> _` irule >> metis_tac[]) >>
  qpat_x_assum `!unit s out s'. _ ==> _` irule >> metis_tac[]
QED

Triviality scfg_visit_djmp_refs:
  unit_labels_wf unit /\ unit_data_refs_ok unit /\
  EVERY wf_function unit.cu_context.ctx_functions /\
  MEM f unit.cu_context.ctx_functions /\ wf_function g /\
  scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks /\
  simplify_cfg_fn_with_labels f = (g,log) /\ resolve_label_map log = SOME resolved /\
  out.cu_context = unit.cu_context with ctx_functions :=
    MAP (\h. if h.fn_name = f.fn_name then g else h) unit.cu_context.ctx_functions /\
  unit_data_label_refs out = MAP (relabel_label resolved) (unit_data_label_refs unit) /\
  EVERY (\e. MEM (FST e) (fn_labels f) /\ MEM (SND e) (fn_labels f)) resolved ==>
  !l. ctx_djmp_listed out.cu_context l ==> MEM l (unit_data_label_refs out)
Proof
  strip_tac >>
  `!i l. MEM i (fn_insts f) /\ i.inst_opcode = DJMP /\
     MEM (Label l) (DROP 1 i.inst_operands) ==> MEM l (unit_data_label_refs unit)` by
    (fs[unit_data_refs_ok_def, ctx_djmp_listed_def, Excl "MEM_unit_data_label_refs"] >>
     rpt strip_tac >> Cases_on `i.inst_operands` >> gvs[Excl "MEM_unit_data_label_refs"] >>
     metis_tac[]) >>
  `!i l. MEM i (fn_insts g) /\ i.inst_opcode = DJMP /\
     MEM (Label l) (DROP 1 i.inst_operands) ==> MEM l (unit_data_label_refs out)` by
    (mp_tac (BETA_RULE (Q.INST [`targets` |-> `set (unit_data_label_refs unit)`]
        simplify_cfg_listed_target_from_data_relabel)) >>
     simp[EVERY_MEM, combinTheory.I_THM, IN_IMAGE, Excl "MEM_unit_data_label_refs",
          MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by metis_tac[unit_labels_wf_namespace] >>
  simp[ctx_djmp_listed_def, MEM_MAP, PULL_EXISTS, Excl "MEM_unit_data_label_refs"] >>
  map_every qx_gen_tac [`l`, `i`, `sel`, `ops`, `old`] >> strip_tac >>
  Cases_on `old.fn_name = f.fn_name` >> fs[Excl "MEM_unit_data_label_refs"]
  >- (qpat_assum `!i l. _ ==> MEM l (unit_data_label_refs out)`
        (qspecl_then [`i`, `l`] mp_tac) >>
      simp[MEM_MAP, Excl "MEM_unit_data_label_refs"]) >>
  `old <> f /\ wf_function old` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `MEM l (fn_labels old)` by
    (irule djmp_listed_operand_in_fn_labels >> simp[] >> qexists_tac `i` >> simp[]) >>
  `~MEM l (fn_labels f)` by metis_tac[unit_distinct_function_labels] >>
  `~MEM l (MAP FST resolved)` by (fs[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `relabel_label resolved l = l` by metis_tac[o2DataLabelRefsTheory.relabel_label_avoids_sources] >>
  qexists_tac `l` >> simp[Excl "MEM_unit_data_label_refs"] >>
  fs[unit_data_refs_ok_def, ctx_djmp_listed_def, Excl "MEM_unit_data_label_refs"] >>
  metis_tac[]
QED

Triviality scfg_visit_value_refs:
  EVERY o2_label_positions_ok (fn_insts g) /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts g) /\
  MEM f unit.cu_context.ctx_functions /\
  out.cu_context = unit.cu_context with ctx_functions :=
    MAP (\h. if h.fn_name = f.fn_name then g else h) unit.cu_context.ctx_functions /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) ==>
  !fn inst l. MEM fn out.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
    MEM (Label l) (inst_value_operands inst) ==>
    ?old_fn old_inst. MEM old_fn unit.cu_context.ctx_functions /\
      MEM old_inst (fn_insts old_fn) /\ MEM (Label l) (inst_value_operands old_inst)
Proof
  strip_tac >> simp[MEM_MAP, PULL_EXISTS] >>
  map_every qx_gen_tac [`inst`, `l`, `old`] >> strip_tac >>
  Cases_on `old.fn_name = f.fn_name` >> fs[]
  >- (`o2_label_positions_ok inst /\ inst.inst_opcode <> PHI` by fs[EVERY_MEM] >>
      drule_all o2_label_value_nonterminator >> strip_tac >>
      fs[SUBSET_DEF, MEM_FILTER] >> metis_tac[]) >>
  metis_tac[]
QED

val outputs_every = ``\P f. EVERY (\i. EVERY P i.inst_outputs) (fn_insts f)``

Triviality nonterminator_subset_outputs:
  fn_inst_wf g /\ ^outputs_every P f /\
  set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) ==>
  ^outputs_every P g
Proof
  BETA_TAC >> simp_tac bool_ss [EVERY_MEM] >> rpt strip_tac >>
  Cases_on `is_terminator i.inst_opcode`
  >- (`inst_wf i` by metis_tac[fn_insts_mem_block, fn_inst_wf_def] >>
      `i.inst_outputs = []` by metis_tac[terminator_no_outputs] >> fs[]) >>
  fs[SUBSET_DEF, MEM_FILTER] >> metis_tac[]
QED

val scfg_function_carry = ``\Q.
  !f. Q f /\ wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
    fn_shape_ok_at ShapeO2 f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f) /\
    fn_inst_wf (simplify_cfg_fn f) /\
    set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts (simplify_cfg_fn f))) SUBSET
      set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f)) ==>
    Q (simplify_cfg_fn f)``

Triviality o2_simplify_cfg_walk_visit:
  walk_input_invariant unit supply /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  ^scfg_function_carry Q /\ EVERY Q unit.cu_context.ctx_functions /\
  EVERY (\f. fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
    name unit supply = SOME (out,supply') ==>
  walk_input_invariant out supply' /\ o1_ctx_shape_at ShapeO2 out.cu_context /\
  EVERY Q out.cu_context.ctx_functions /\
  set (unit_label_namespace out) SUBSET set (unit_label_namespace unit) /\
  EVERY (\f. fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) out.cu_context.ctx_functions /\
  !h. MEM h out.cu_context.ctx_functions ==>
    (h.fn_name = name /\ o1_fn_row 0 h) \/
    (h.fn_name <> name /\ MEM h unit.cu_context.ctx_functions)
Proof
  BETA_TAC >> strip_tac >>
  qpat_x_assum `walk_input_invariant _ _`
    (strip_assume_tac o REWRITE_RULE [walk_input_invariant_def]) >>
  drule_all o2_simplify_cfg_pre_walk_visit >> strip_tac >>
  `o1_ctx_shape_at ShapeO2 out.cu_context` by metis_tac[shape_o2_replaced_visit] >>
  `lookup_unique_function name unit.cu_context.ctx_functions = SOME f` by
    (drule run_configured_fn_passes_success >> strip_tac >>
     metis_tac[lookup_unique_function_unique]) >>
  `o1_fn_shape_at ShapeO2 unit.cu_context f /\ fn_defs_reach_uses f /\
   pre_fmp_syntax_ok f /\ EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)` by
    (fs[o1_ctx_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  `EVERY wf_function unit.cu_context.ctx_functions /\ wf_function g /\
   EVERY o2_label_positions_ok (fn_insts g)` by
    (fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM] >>
     metis_tac[inst_shape_ok_at_def]) >>
  `scfg_reachuses_inv f /\ EVERY no_phis f.fn_blocks` by
    metis_tac[simplify_cfg_pre_walk_reachuses_inputs] >>
  `EVERY (\i. i.inst_opcode <> PHI) (fn_insts g)` by
    (mp_tac (Q.INST [`fn` |-> `f`] simplify_cfg_fn_no_phi) >> simp[simplify_cfg_fn_def]) >>
  `set (fn_labels g) SUBSET set (fn_labels f) /\
   set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts g)) SUBSET
     set (FILTER (\i. ~is_terminator i.inst_opcode) (fn_insts f))` by
    (mp_tac (Q.INST [`ctx` |-> `unit.cu_context`, `f` |-> `f`] simplify_cfg_o2_pre_walk_fn) >>
     simp[simplify_cfg_fn_def]) >>
  `Q g` by
    (qpat_assum `!f. Q f /\ _ ==> _` (qspec_then `f` mp_tac) >>
     fs[simplify_cfg_fn_def, o1_fn_shape_at_def, EVERY_MEM]) >>
  `EVERY Q out.cu_context.ctx_functions` by
    (simp[EVERY_MAP, combinTheory.o_DEF] >>
     simp_tac bool_ss [Once EVERY_MEM] >>
     qx_gen_tac `h` >> strip_tac >> Cases_on `h.fn_name = name` >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `set (unit_label_namespace out) SUBSET set (unit_label_namespace unit)` by
    metis_tac[replaced_visit_label_namespace] >>
  `unit_data_refs_ok out` by
    (irule data_refs_from_label_uses >> conj_tac
     >- (mp_tac (Q.INST [`unit` |-> `unit`, `out` |-> `out`, `f` |-> `f`,
           `g` |-> `g`, `log` |-> `labels`, `resolved` |-> `resolved`] scfg_visit_djmp_refs) >>
         simp[Excl "MEM_unit_data_label_refs", MEM_MAP]) >>
     qexists_tac `unit` >>
     mp_tac (Q.INST [`unit` |-> `unit`, `out` |-> `out`, `f` |-> `f`, `g` |-> `g`]
       scfg_visit_value_refs) >> simp[]) >>
  `!l. MEM l (unit_data_label_refs out) ==>
     ?fn. MEM fn out.cu_context.ctx_functions /\
       out.cu_context.ctx_entry = SOME fn.fn_name /\ MEM l (fn_labels fn)` by
    metis_tac[replaced_visit_data_ref_owner] >>
  `EVERY (\i. i.inst_opcode = DJMP ==> unit.cu_context.ctx_entry = SOME f.fn_name)
      (fn_insts g)` by
    (mp_tac (BETA_RULE (Q.INST [`f` |-> `f`,
        `R` |-> `\op. op = DJMP ==> unit.cu_context.ctx_entry = SOME f.fn_name`]
        simplify_cfg_fn_with_labels_opcodes)) >> simp[] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  drule run_configured_fn_passes_structural >> strip_tac >>
  `ctx_wf out.cu_context` by fs[o1_ctx_shape_at_def] >>
  drule_then assume_tac o2_ctx_shape_reachable >>
  `EVERY (\ds. ~isPREFIX "inl" ds.ds_label) out.cu_data_segment` by
    (qpat_assum `MAP (\ds. ds.ds_label) _ = _`
       (mp_tac o AP_TERM ``EVERY (\l. ~isPREFIX "inl" l)``) >> simp[EVERY_MAP]) >>
  asm_rewrite_tac[walk_input_invariant_def] >> rpt conj_tac
  >- (simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
      rename1 `MEM h unit.cu_context.ctx_functions` >>
      Cases_on `h.fn_name = name` >> fs[EVERY_MEM] >> metis_tac[])
  >- (fs[list_subset_def, EVERY_MEM] >> metis_tac[])
  >- (simp[EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> rename1 `MEM h unit.cu_context.ctx_functions` >>
      Cases_on `h.fn_name = name` >>
      fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM h unit.cu_context.ctx_functions` >>
  Cases_on `h.fn_name = name` >> simp[]
QED

val scfg_walk_pending = ``\labels original pending unit supply.
  unit.cu_context.ctx_functions =
    MAP (\f. if MEM f.fn_name pending then f else simplify_cfg_fn f) original /\
  ALL_DISTINCT pending /\
  walk_input_invariant unit supply /\ o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY Q unit.cu_context.ctx_functions /\
  set (unit_label_namespace unit) SUBSET labels /\
  EVERY (\f. fn_defs_reach_uses f /\ pre_fmp_syntax_ok f /\
    EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit.cu_context.ctx_functions /\
  EVERY (\f. ~MEM f.fn_name pending ==> o1_fn_row 0 f) unit.cu_context.ctx_functions``

Theorem o2_simplify_cfg_walk_input_with:
  !Q rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    ^scfg_function_carry Q /\ EVERY Q unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions /\
    EVERY Q unit'.cu_context.ctx_functions /\
    EVERY (\f. EVERY (\i. i.inst_opcode <> PHI) (fn_insts f)) unit'.cu_context.ctx_functions /\
    set (unit_label_namespace unit') SUBSET set (unit_label_namespace unit) /\
    unit'.cu_context.ctx_functions = MAP simplify_cfg_fn unit.cu_context.ctx_functions
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  drule_all shape_o2_source_scfg_inputs >> strip_tac >>
  `ALL_DISTINCT (ctx_fn_names unit.cu_context)` by
    fs[o1_ctx_shape_at_def, ctx_wf_def, ctx_distinct_fn_names_def] >>
  `MAP (\f. if MEM f.fn_name (ctx_fn_names unit.cu_context) then f else simplify_cfg_fn f)
      unit.cu_context.ctx_functions = MAP I unit.cu_context.ctx_functions` by
    (irule MAP_CONG >> rw[ctx_fn_names_def] >> fs[MEM_MAP] >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`holds` |-> `^scfg_walk_pending (set (unit_label_namespace unit)) unit.cu_context.ctx_functions`,
    `rp` |-> `rp`, `passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
    run_named_fn_schedules_suffix_invariant)) >>
  impl_tac
  >- (rpt gen_tac >> strip_tac >>
      `v.cu_context.ctx_functions =
         MAP (\h. if h.fn_name = name then simplify_cfg_fn h else h) u.cu_context.ctx_functions` by
        (`unit_labels_wf u /\ unit_data_refs_ok u` by fs[walk_input_invariant_def] >>
         drule_all o2_simplify_cfg_pre_walk_visit >> strip_tac >>
         `lookup_unique_function name u.cu_context.ctx_functions = SOME f` by
           (drule run_configured_fn_passes_success >> strip_tac >>
            metis_tac[lookup_unique_function_unique]) >>
         `g = simplify_cfg_fn f` by
           (mp_tac (Q.INST [`func` |-> `f`] simplify_cfg_fn_with_labels_fst) >> simp[]) >>
         simp[] >> irule MAP_CONG >> rw[] >> fs[] >> metis_tac[lookup_unique_function_unique]) >>
      drule_all (BETA_RULE o2_simplify_cfg_walk_visit) >> strip_tac >>
      conj_tac
      >- (simp[MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp[] >>
          gen_tac >> strip_tac >> rename1 `MEM h unit.cu_context.ctx_functions` >>
          `(simplify_cfg_fn h).fn_name = h.fn_name` by
            metis_tac[simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
          Cases_on `h.fn_name = name` >> fs[] >> Cases_on `MEM h.fn_name names` >> fs[]) >>
      conj_tac >- fs[] >>
      simp[EVERY_MEM] >> rpt strip_tac >> fs[EVERY_MEM] >> metis_tac[SUBSET_TRANS]) >>
  disch_then (mp_tac o Q.SPECL [`ctx_fn_names unit.cu_context`, `unit`, `supply`,
     `unit'`, `supply'`]) >>
  fs[run_pipeline_stage_def, run_mapped_functions_def, ctx_fn_names_def,
     EVERY_MEM, MEM_MAP, MAP_ID] >>
  metis_tac[]
QED

Triviality o2_simplify_cfg_walk_input_outputs:
  !P rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    EVERY (^outputs_every P) unit.cu_context.ctx_functions /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions /\
    EVERY (^outputs_every P) unit'.cu_context.ctx_functions /\
    set (unit_label_namespace unit') SUBSET set (unit_label_namespace unit)
Proof
  gen_tac >>
  mp_tac (BETA_RULE (Q.SPEC `^outputs_every P` o2_simplify_cfg_walk_input_with)) >>
  metis_tac[BETA_RULE nonterminator_subset_outputs]
QED

Theorem o2_simplify_cfg_stage_first_repeat_rows:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  EVERY (\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f)
    unit.cu_context.ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit supply = SOME (out,supply') ==>
  EVERY (\f. fn_first_repeat_preds_bounded f /\ fn_nonassign_outputs_single_def f)
    out.cu_context.ctx_functions
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`\f. fn_first_repeat_preds_bounded f /\
    fn_nonassign_outputs_single_def f`, `rp`, `unit`, `supply`, `out`, `supply'`]
    o2_simplify_cfg_walk_input_with)) >>
  simp[] >> impl_tac
  >- (gen_tac >> strip_tac >>
      `fn_phis_cover_preds f /\ fn_first_repeat_phis_non_degenerate f` by
        (fs[fn_phis_cover_preds_def, fn_first_repeat_phis_non_degenerate_def,
            EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
      Cases_on `simplify_cfg_fn_with_labels f` >>
      fs[simplify_cfg_fn_def] >>
      metis_tac[simplify_cfg_first_repeat_carry, simplify_cfg_unique_nonassign_defs]) >>
  simp[]
QED

val simplify_cfg_call_arity_origin = ``\f.
  ?old. MEM old unit.cu_context.ctx_functions /\ old.fn_name = f.fn_name /\
    EVERY (\i. i.inst_opcode = INVOKE ==> MEM i (fn_insts old)) (fn_insts f) /\
    (!n. EVERY (\i. raw_return_user_arity i = SOME n) (fn_return_insts old) ==>
         EVERY (\i. raw_return_user_arity i = SOME n) (fn_return_insts f))``

Theorem o2_simplify_cfg_stage_call_arity_origins:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit supply = SOME (out,supply') ==>
  EVERY ^simplify_cfg_call_arity_origin out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`^simplify_cfg_call_arity_origin`, `rp`, `unit`, `supply`,
    `out`, `supply'`] o2_simplify_cfg_walk_input_with)) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (gen_tac >> strip_tac >>
          `(simplify_cfg_fn f).fn_name = f.fn_name` by
            metis_tac[simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
          qexists_tac `old` >> simp[] >>
          conj_tac
          >- (fs[SUBSET_DEF, MEM_FILTER, EVERY_MEM] >>
              qx_gen_tac `i` >> rpt strip_tac >>
              `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
              metis_tac[]) >>
          metis_tac[simplify_cfg_fn_return_arity]) >>
      simp[Once EVERY_MEM] >> gen_tac >> strip_tac >>
      qexists_tac `f` >> simp[EVERY_MEM]) >>
  simp[]
QED

val scoped_inline_outputs = ``\f.
  MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context)) ==>
  ^outputs_every (\v. ~isPREFIX "inl" v) f``

Theorem o2_simplify_cfg_stage_inline_names:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  EVERY (\l. ~isPREFIX "inl" l) (unit_label_namespace unit) /\
  EVERY (\f. EVERY (\v. ~isPREFIX "inl" v) (cfgTransform$fn_all_vars f))
    (reachable_ctx unit.cu_context).ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit supply = SOME (out,supply') ==>
  EVERY (\l. ~isPREFIX "inl" l) (unit_label_namespace out) /\
  EVERY (\f. EVERY (\v. ~isPREFIX "inl" v) (cfgTransform$fn_all_vars f))
    (reachable_ctx out.cu_context).ctx_functions /\
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts out.cu_context.ctx_functions))
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`^scoped_inline_outputs`, `rp`, `unit`, `supply`,
    `out`, `supply'`] o2_simplify_cfg_walk_input_with)) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (qx_gen_tac `f` >> strip_tac >>
          `(simplify_cfg_fn f).fn_name = f.fn_name` by
            metis_tac[simplify_cfg_fn_metadata, fn_identity_metadata_eq_def] >>
          simp[] >> strip_tac >> metis_tac[BETA_RULE nonterminator_subset_outputs]) >>
      simp[Once EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >> strip_tac >>
      `MEM f (reachable_ctx unit.cu_context).ctx_functions` by
        (fs[ctx_fn_names_def, reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
      fs[EVERY_MEM, fn_all_vars_in, inst_vars_in_operands] >> metis_tac[]) >>
  strip_tac >>
  conj_tac >- (fs[EVERY_MEM, SUBSET_DEF] >> metis_tac[]) >>
  reverse conj_tac >- fs[EVERY_FLAT, EVERY_MAP] >>
  `set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
       o2_pre_inline_stage_reachable_names) >> simp[]) >>
  simp[Once EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >>
  `MEM f out.cu_context.ctx_functions /\
   MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (fs[SUBSET_DEF, ctx_fn_names_def, reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  irule (SPEC_ALL fn_all_vars_every_of_outputs) >>
  fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_MEM] >> metis_tac[]
QED

Triviality output_map_every:
  MAP (\i. i.inst_outputs) (fn_insts g) = MAP (\i. i.inst_outputs) (fn_insts f) ==>
  (^outputs_every P g <=> ^outputs_every P f)
Proof
  disch_then (mp_tac o AP_TERM ``EVERY (EVERY (P : string -> bool))``) >>
  simp[EVERY_MAP, combinTheory.o_DEF]
QED

val forwarding_output_row = ``\ctx scope P f.
  o1_fn_shape_at ShapeO2 ctx f /\ o1_fn_row 0 f /\
  (scope f.fn_name ==> ^outputs_every P f)``

Triviality forwarding_stage_scoped_output_names:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
  EVERY (\f. scope f.fn_name ==> ^outputs_every ok f) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit supply = SOME (out,supply') ==>
  EVERY (\f. scope f.fn_name ==> ^outputs_every ok f) out.cu_context.ctx_functions /\
  EVERY no_dret out.cu_context.ctx_functions
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`P` |-> `^forwarding_output_row unit.cu_context scope ok`]
    o2_forwarding_stage_map)) >>
  asm_simp_tac bool_ss [] >> impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >>
          drule_all_then strip_assume_tac (BETA_RULE ircf_pre_walk_fn_shape) >>
          mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `unit.cu_context`,
            `f` |-> `fn`, `extra` |-> `K (K T)`] ircf_transform_shape_with)) >>
          simp[] >> strip_tac >> simp[] >> metis_tac[BETA_RULE output_map_every])
      >- (rpt strip_tac >>
          drule_all_then strip_assume_tac (BETA_RULE ricf_pre_walk_fn_shape) >>
          rename1 `ricf_transform_function _ _ _ _ fn = SOME next_fn` >>
          mp_tac (BETA_RULE (Q.INST [`input_ctx` |-> `unit.cu_context`,
            `f` |-> `fn`, `out` |-> `next_fn`, `extra` |-> `K (K T)`] ricf_transform_shape_with)) >>
          simp[] >> strip_tac >> simp[] >> metis_tac[BETA_RULE output_map_every]) >>
      fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >> metis_tac[]) >>
  simp[EVERY_MEM, o1_fn_shape_at_def] >> metis_tac[]
QED

Triviality forwarding_stage_output_names:
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
  EVERY (^outputs_every ok) unit.cu_context.ctx_functions /\
  run_pipeline_stage rp
    (PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding])
    unit supply = SOME (out,supply') ==>
  EVERY (^outputs_every ok) out.cu_context.ctx_functions /\
  EVERY no_dret out.cu_context.ctx_functions
Proof
  mp_tac (BETA_RULE (Q.INST [`scope` |-> `K (T : bool)`] forwarding_stage_scoped_output_names)) >>
  simp[EVERY_MEM]
QED

val forwarding_pair = ``[CFP_Simple VP_InternalReturnCopyForwarding;
                           CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

Theorem o2_forwarding_stage_inline_names:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  EVERY (o1_fn_row 0) unit.cu_context.ctx_functions /\
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts unit.cu_context.ctx_functions)) /\
  EVERY (\l. ~isPREFIX "inl" l) (unit_label_namespace unit) /\
  EVERY (\f. EVERY (\v. ~isPREFIX "inl" v) (cfgTransform$fn_all_vars f))
    (reachable_ctx unit.cu_context).ctx_functions /\
  run_pipeline_stage rp (PS_MapFunctions ^forwarding_pair) unit supply = SOME (out,supply') ==>
  EVERY (\l. ~isPREFIX "inl" l) (unit_label_namespace out) /\
  EVERY (\f. EVERY (\v. ~isPREFIX "inl" v) (cfgTransform$fn_all_vars f))
    (reachable_ctx out.cu_context).ctx_functions /\
  EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts out.cu_context.ctx_functions))
Proof
  strip_tac >>
  `EVERY wf_function unit.cu_context.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all o2_forwarding_stage_fields >> strip_tac >>
  drule_all o2_forwarding_stage_shape >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (FLAT (MAP fn_insts out.cu_context.ctx_functions))` by
    (mp_tac (BETA_RULE (Q.INST [`op_ok` |-> `\op. op <> PHI`,
        `s` |-> `supply`, `s'` |-> `supply'`] o2_forwarding_stage_opcode_every)) >>
     simp[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >> fs[EVERY_FLAT, EVERY_MAP, EVERY_MEM] >>
     metis_tac[]) >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> conj_tac
  >- (qpat_assum `MAP (\f. (f.fn_name,fn_labels f)) _ = _`
        (mp_tac o AP_TERM ``\xs : (string # string list) list. FLAT (MAP SND xs)``) >>
      simp[MAP_MAP_o, combinTheory.o_DEF, GSYM unit_label_namespace_def, ETA_AX,
           Excl "isPREFIX", Excl "isPREFIX_def"]) >>
  mp_tac (BETA_RULE (Q.INST
    [`scope` |-> `\name. MEM name (ctx_fn_names (reachable_ctx unit.cu_context))`,
     `ok` |-> `\v. ~isPREFIX "inl" v`] forwarding_stage_scoped_output_names)) >>
  simp[Excl "isPREFIX", Excl "isPREFIX_def"] >> impl_tac
  >- (simp[Once EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >> strip_tac >>
      `MEM f (reachable_ctx unit.cu_context).ctx_functions` by
        (fs[ctx_fn_names_def, reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
      fs[EVERY_MEM, fn_all_vars_in, inst_vars_in_operands] >> metis_tac[]) >>
  strip_tac >>
  `set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
   set (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (mp_tac (Q.INST [`passes` |-> `^forwarding_pair`] o2_pre_inline_stage_reachable_names) >> simp[]) >>
  simp[Once EVERY_MEM, Excl "isPREFIX", Excl "isPREFIX_def"] >> qx_gen_tac `f` >> strip_tac >>
  `MEM f out.cu_context.ctx_functions /\
   MEM f.fn_name (ctx_fn_names (reachable_ctx unit.cu_context))` by
    (fs[SUBSET_DEF, ctx_fn_names_def, reachable_ctx_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  irule (SPEC_ALL fn_all_vars_every_of_outputs) >>
  fs[o1_fn_row_def, make_ssa_input_ok_def, EVERY_FLAT, EVERY_MAP, EVERY_MEM] >> metis_tac[]
QED

Theorem o2_pre_inline_output_names:
  !P rp unit supply out supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    EVERY (^outputs_every P) unit.cu_context.ctx_functions /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       PS_MapFunctions [CFP_Simple VP_DretDesugar]]
      unit supply = SOME (out,supply') ==>
    EVERY (^outputs_every P) out.cu_context.ctx_functions
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  ntac 2 (drule run_pipeline_stages_cons_success >> strip_tac) >>
  fs[run_pipeline_stages_def, AllCaseEqs()] >>
  drule_all (BETA_RULE (SPEC_ALL o2_simplify_cfg_walk_input_outputs)) >> strip_tac >>
  drule_all (BETA_RULE forwarding_stage_output_names) >> strip_tac >>
  drule_all (SPEC_ALL dret_desugar_mapped_identity) >> simp[]
QED

Theorem o2_simplify_cfg_walk_input_carry:
  !rp unit supply unit' supply'.
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
    unit_fmp_unsealed unit /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit supply = SOME (unit',supply') ==>
    walk_input_invariant unit' supply' /\
    o1_ctx_shape_at ShapeO2 unit'.cu_context /\
    EVERY (o1_fn_row 0) unit'.cu_context.ctx_functions
Proof
  mp_tac (Q.SPEC `K (T : bool)` o2_simplify_cfg_walk_input_outputs) >>
  simp[EVERY_MEM] >> metis_tac[]
QED

Theorem o2_pre_inline_label_namespace:
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  o1_source_unit_ok_at ShapeO2 unit /\ unit_defs_reach_uses unit /\
  run_pipeline_stages rp
    [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
     PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     PS_MapFunctions [CFP_Simple VP_DretDesugar]]
    unit supply = SOME (out,supply') ==>
  set (unit_label_namespace out) SUBSET set (unit_label_namespace unit)
Proof
  strip_tac >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`cfg`, `cfg_supply`] strip_assume_tac) >>
  drule run_pipeline_stages_cons_success >>
  disch_then (qx_choosel_then [`forwarded`, `forwarded_supply`] strip_assume_tac) >>
  fs[run_pipeline_stages_def, AllCaseEqs()] >>
  drule_all_then strip_assume_tac
    (SIMP_RULE (srw_ss()) [EVERY_MEM]
      (Q.SPEC `K (T : bool)` o2_simplify_cfg_walk_input_outputs)) >>
  `EVERY wf_function cfg.cu_context.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `EVERY (o1_fn_row 0) cfg.cu_context.ctx_functions` by simp[EVERY_MEM] >>
  drule_all o2_forwarding_stage_fields >> strip_tac >>
  drule_all o2_forwarding_walk_input_carry >> strip_tac >>
  `EVERY no_dret forwarded.cu_context.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all (SPEC_ALL dret_desugar_mapped_identity) >> strip_tac >>
  qpat_x_assum `MAP (\fn. (fn.fn_name,fn_labels fn)) _ = _`
    (mp_tac o AP_TERM ``\xs : (string # string list) list. FLAT (MAP SND xs)``) >>
  simp[MAP_MAP_o, combinTheory.o_DEF, GSYM unit_label_namespace_def, ETA_AX] >>
  metis_tac[]
QED
