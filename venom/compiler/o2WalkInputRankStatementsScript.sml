Theory o2WalkInputRankStatements
Ancestors
  o2WalkInputInvariant venomPipelineRunner venomPassDispatcher fcgDefs
  o2FunctionInlinerContract icfOutputsSingle cfgTransform paramLayout list string
  functionInlinerSnapshotFoldShape functionInlinerSiteShape functionInlinerOrigin
  fmpAnalysisProps venomWf venomInst venomInstProps fcgBridge fcgPruning
  fcgCorrectnessProof functionInlinerContract relation alist
  mappedFnProperty o1FnScheduleDecompHelpers venomFnScheduleRunner
  venomFnScheduleRunnerProps venomPipelineRunnerProps unitLabelMapIdentity unitLabelMapEmpty
  unitLabelMap o1PassContract o2PassContract o2UnitShapeDefs dretDesugarDefs unitShapeDefs
  simplifyCfgDefs simplifyCfgStruct simplifyCfgInvariant simplifyCfgWffn
  simplifyCfgMergeStatic simplifyCfgLabelProps simplifyCfgParamPrefix
  venomCompilerWf pred_set

val call_subgraph = ``\old new.
  new.ctx_entry = old.ctx_entry /\ ctx_fn_names new = ctx_fn_names old /\
  !caller callee. fn_directly_calls new caller callee ==>
                  fn_directly_calls old caller callee``

Triviality reachable_from_call_subgraph:
  ctx_wf old /\ ^call_subgraph old new /\
  MEM name (ctx_fn_names new) /\ fcg_is_reachable (fcg_analyze new) name ==>
  fcg_is_reachable (fcg_analyze old) name
Proof
  BETA_TAC >> strip_tac >>
  `ctx_wf new` by fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
  drule_all fcg_analyze_reachable_sound_proof >> strip_tac >>
  `fcg_path old entry_name name` by
    (fs[fcg_path_def] >> irule RTC_MONOTONE >> metis_tac[]) >>
  metis_tac[fcg_analyze_reachable_complete_proof]
QED

Triviality rank_from_context_call_subgraph:
  ctx_wf old /\ ^call_subgraph old new /\
  (!caller callee. fn_directly_calls (reachable_ctx old) caller callee ==>
                   rank callee < rank caller) ==>
  !caller callee. fn_directly_calls (reachable_ctx new) caller callee ==>
                  rank callee < rank caller
Proof
  BETA_TAC >> strip_tac >> rpt gen_tac >>
  simp[fn_directly_calls_scan, reachable_ctx_def] >> strip_tac >>
  `ctx_wf new` by fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
  `MEM func new.ctx_functions /\ func.fn_name = caller /\
   fcg_is_reachable (fcg_analyze new) caller` by
    (drule_then assume_tac lookup_function_MEM >>
     drule_then assume_tac lookup_function_name >> gvs[MEM_FILTER]) >>
  `lookup_function caller new.ctx_functions = SOME func` by
    (mp_tac (Q.INST [`unit` |-> `(<|cu_context := new; cu_data_segment := []|> : compilation_unit)`,
       `fcg` |-> `fcg_analyze new`, `name` |-> `caller`] lookup_function_prune_fcg_reachable) >>
     fs[prune_unit_fcg_unreachable_def]) >>
  `fn_directly_calls old caller callee` by
    metis_tac[fn_directly_calls_scan] >>
  `MEM caller (ctx_fn_names new)` by
    (pure_rewrite_tac[ctx_fn_names_def, MEM_MAP] >> qexists_tac `func` >> simp[]) >>
  `fcg_is_reachable (fcg_analyze old) caller` by
    metis_tac[BETA_RULE reachable_from_call_subgraph] >>
  `lookup_function caller (reachable_ctx old).ctx_functions =
   lookup_function caller old.ctx_functions` by
    (mp_tac (Q.INST [`unit` |-> `(<|cu_context := old; cu_data_segment := []|> : compilation_unit)`,
       `fcg` |-> `fcg_analyze old`, `name` |-> `caller`] lookup_function_prune_fcg_reachable) >>
     fs[prune_unit_fcg_unreachable_def, reachable_ctx_def]) >>
  fs[fn_directly_calls_scan] >> metis_tac[]
QED

Triviality configured_fold_call_targets:
  !passes u s f lm dr g lm' dr' s'.
    run_configured_fn_pass_fold runner rp passes u s f lm dr =
      SOME (g,lm',dr',s') ==>
    g.fn_name = f.fn_name /\ list_subset (fn_invoke_targets g) (fn_invoke_targets f)
Proof
  Induct >> simp[run_configured_fn_pass_fold_def, list_subset_def, EVERY_MEM] >> rpt gen_tac >>
  simp[AllCaseEqs()] >> strip_tac >>
  fs[introduces_no_invoke_edges_def, fn_invoke_targets_def, list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality call_targets_subst_label_map:
  list_subset (fn_invoke_targets f) names /\
  (!l. MEM l names ==> ~MEM l (MAP FST labels)) ==>
  list_subset (fn_invoke_targets (subst_label_map_fn labels f)) (fn_invoke_targets f)
Proof
  `fn_insts (subst_label_map_fn labels f) = MAP (subst_label_map_inst labels) (fn_insts f)` by
    (simp[fn_insts_def, subst_label_map_fn_def] >>
     qabbrev_tac `blocks = f.fn_blocks` >> pop_assum kall_tac >>
     Induct_on `blocks` >> simp[fn_insts_blocks_def, subst_label_map_block_def]) >>
  simp[fn_invoke_targets_def, fcg_scan_function_def, list_subset_def, EVERY_MEM,
       mem_get_invoke_targets, MEM_MAP, PULL_EXISTS, subst_label_map_inst_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM i (fn_insts f)` >>
  Cases_on `i.inst_operands` >> gvs[] >>
  rename1 `i.inst_operands = operand::ops` >> Cases_on `operand` >>
  gvs[subst_label_map_op_def] >>
  `MEM s names` by metis_tac[] >>
  `ALOOKUP labels s = NONE` by (simp[ALOOKUP_NONE, MEM_MAP] >> metis_tac[]) >>
  gvs[] >> metis_tac[]
QED

Triviality configured_visit_empty_map_calls:
  (!u s f g lm dr s'.
    run_configured_fn_pass_fold execute_configured_fn_pass rp passes u s f [] [] =
      SOME (g,lm,dr,s') ==> lm = []) /\
  ctx_wf u.cu_context /\
  run_configured_fn_passes execute_configured_fn_pass rp passes name u s = SOME (v,t) ==>
  v.cu_context.ctx_entry = u.cu_context.ctx_entry /\
  ctx_fn_names v.cu_context = ctx_fn_names u.cu_context /\
  !caller callee. fn_directly_calls v.cu_context caller callee ==>
                  fn_directly_calls u.cu_context caller callee
Proof
  strip_tac >> drule_then strip_assume_tac run_configured_fn_passes_structural >>
  drule_then strip_assume_tac run_configured_fn_passes_success >>
  drule configured_fold_call_targets >> strip_tac >>
  `labels = []` by metis_tac[] >>
  drule replace_unique_function_MAP >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  gvs[apply_unit_data_relabels_context, no_ctor_empty_label_map, fn_directly_calls_scan] >>
  rpt gen_tac >> strip_tac >>
  `MEM func (MAP (\f. if f.fn_name = fn.fn_name then fn' else f) u.cu_context.ctx_functions) /\
   func.fn_name = caller` by metis_tac[lookup_function_MEM, lookup_function_name] >>
  fs[MEM_MAP] >> rename1 `MEM original u.cu_context.ctx_functions` >>
  Cases_on `original.fn_name = fn.fn_name` >> gvs[]
  >- (qexists_tac `fn` >> conj_tac >- metis_tac[ctx_wf_lookup_function_self] >>
      fs[list_subset_def, EVERY_MEM, fn_invoke_targets_def, MEM_MAP] >> metis_tac[]) >>
  qexists_tac `func` >> simp[ctx_wf_lookup_function_self] >> metis_tac[]
QED

Triviality empty_map_stage_call_subgraph:
  (!u s f g lm dr s'.
    run_configured_fn_pass_fold execute_configured_fn_pass rp passes u s f [] [] =
      SOME (g,lm,dr,s') ==> lm = []) /\
  ctx_wf unit.cu_context /\
  run_pipeline_stage rp (PS_MapFunctions passes) unit s = SOME (out,s') ==>
  ^call_subgraph unit.cu_context out.cu_context
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`holds` |-> `\u (a : ir_supply).
    ^call_subgraph unit.cu_context u.cu_context`]
    run_pipeline_stage_mapped_invariant)) >>
  simp[] >> impl_tac >-
    (rpt gen_tac >> strip_tac >>
     `ctx_wf u.cu_context` by fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
     drule_all_then strip_assume_tac configured_visit_empty_map_calls >>
     rpt conj_tac >> metis_tac[]) >>
  simp[]
QED

val entry_structure = ``\entry f. wf_function f /\ first_block_no_preds f /\
  fn_entry_label f = entry``;

Triviality simplify_cfg_keeps_entry_structure:
  ^entry_structure entry f ==> ^entry_structure entry (simplify_cfg_fn f)
Proof
  BETA_TAC >> strip_tac >>
  `!g. ^entry_structure entry g ==> ^entry_structure entry (simplify_cfg_round g)` by
    (BETA_TAC >> rpt strip_tac
     >- simp[simplify_cfg_round_wf]
     >- simp[simplify_cfg_round_first_block_no_preds] >>
     namedCases_on `entry` ["", "lbl"] >>
     simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
     qabbrev_tac `clean = fix_all_phis (remove_unreachable_blocks g)` >>
     `^entry_structure (SOME lbl) clean` by
       (simp[Abbr `clean`, fix_all_phis_entry, remove_unreachable_blocks_entry] >>
        metis_tac[fix_all_phis_wf, remove_unreachable_blocks_wf,
          fix_all_phis_first_block_no_preds, remove_unreachable_blocks_first_block_no_preds]) >>
     namedCases_on `collapse_dfs clean [] [] lbl` ["merged labels visited"] >>
     `^entry_structure (SOME lbl) merged` by
       (mp_tac (BETA_RULE (Q.INST [`Q` |-> `^entry_structure (SOME lbl)`]
          collapse_dfs_preserves_predicate)) >>
        impl_tac >-
          (conj_tac
           >- (map_every qx_gen_tac [`src`, `lm`, `a`, `b`, `dst`, `lm'`] >> strip_tac >>
               `wf_function dst` by metis_tac[do_merge_jump_wf] >>
               `first_block_no_preds dst` by metis_tac[do_merge_jump_first_block_no_preds] >>
               `MEM a src.fn_blocks` by metis_tac[lookup_block_member_label] >>
               drule_all simplifyCfgStructTheory.do_merge_jump_entry_label >>
               Cases_on `src.fn_blocks` >> Cases_on `dst.fn_blocks` >>
               gvs[fn_entry_label_def, entry_block_def, wf_function_def, fn_has_entry_def] >>
               metis_tac[]) >>
           map_every qx_gen_tac [`src`, `prev`, `next`, `a`, `b`] >> strip_tac >>
           `a.bb_label = prev /\ b.bb_label = next` by metis_tac[lookup_block_member_label] >>
           gvs[] >> metis_tac[chain_merge_wf, chain_merge_first_block_no_preds,
             scfg_chain_entry, scfg_merge_not_entry, lookup_block_member_label]) >>
        disch_then (qspecl_then [`clean`, `[]`, `[]`, `lbl`] mp_tac) >> gvs[]) >>
     `!lm h. fn_entry_label (subst_block_labels_fn lm h) = fn_entry_label h` by
       (rpt gen_tac >> Cases_on `h.fn_blocks` >>
        simp[subst_block_labels_fn_def, subst_block_labels_block_def,
             fn_entry_label_def, entry_block_def]) >>
     fs[GSYM (Abbr `clean`), remove_unreachable_blocks_entry, fix_all_phis_entry] >>
     Cases_on `labels = []` >> fs[]) >>
  simp[simplify_cfg_fn_def, simplify_cfg_fn_with_labels_def] >>
  `!n g. ^entry_structure entry g ==>
         ^entry_structure entry (FST (simplify_cfg_iter_with_labels n g))` by
    (BETA_TAC >> Induct >> simp[simplify_cfg_iter_with_labels_def] >>
     rpt gen_tac >> strip_tac >> Cases_on `simplify_cfg_round_with_labels g` >>
     `^entry_structure entry q` by
       (RULE_ASSUM_TAC BETA_RULE >>
        qpat_x_assum `!g'. _ ==> wf_function (simplify_cfg_round g') /\ _`
          (qspec_then `g` mp_tac) >> simp[simplify_cfg_round_def]) >>
     simp[] >> IF_CASES_TAC >> simp[] >>
     Cases_on `simplify_cfg_iter_with_labels n q` >>
     qpat_x_assum `!g. _ ==> _` (qspec_then `q` mp_tac) >> fs[]) >>
  rule_assum_tac BETA_RULE >> metis_tac[]
QED

Triviality subst_preserves_entry_structure:
  ^entry_structure entry f /\
  (!l. MEM l (fn_labels f) ==> ~MEM l (MAP FST labels)) ==>
  ^entry_structure entry (subst_label_map_fn labels f)
Proof
  BETA_TAC >> strip_tac >> conj_tac >- metis_tac[subst_label_map_preserves_wf_function] >>
  `!bb. MEM bb f.fn_blocks ==> bb_succs (subst_label_map_block labels bb) = bb_succs bb` by
    (rpt strip_tac >> irule subst_label_map_succs >>
     fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  `fn_entry_label (subst_label_map_fn labels f) = fn_entry_label f` by
    (Cases_on `f.fn_blocks` >>
     fs[subst_label_map_fn_def, subst_label_map_block_def, fn_entry_label_def, entry_block_def]) >>
  simp[] >> Cases_on `f.fn_blocks` >> fs[wf_function_def, fn_has_entry_def] >>
  fs[first_block_no_preds_def, subst_label_map_fn_def,
      subst_label_map_block_def, EVERY_MAP, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> gvs[subst_label_map_block_def] >> metis_tac[]
QED

val call_scope = ``\names f.
  ^entry_structure (SOME f.fn_name) f /\ list_subset (fn_invoke_targets f) names``;

Triviality simplify_cfg_visit_call_subgraph:
  ctx_wf u.cu_context /\ unit_labels_wf u /\
  EVERY (^call_scope (ctx_fn_names u.cu_context)) u.cu_context.ctx_functions /\
  run_configured_fn_passes execute_configured_fn_pass rp [CFP_Simple VP_SimplifyCFG]
    name u a = SOME (v,b) ==>
  unit_labels_wf v /\ v.cu_context.ctx_entry = u.cu_context.ctx_entry /\
  ctx_fn_names v.cu_context = ctx_fn_names u.cu_context /\
  EVERY (^call_scope (ctx_fn_names u.cu_context)) v.cu_context.ctx_functions /\
  !caller callee. fn_directly_calls v.cu_context caller callee ==>
                  fn_directly_calls u.cu_context caller callee
Proof
  BETA_TAC >> strip_tac >>
  drule_then strip_assume_tac run_configured_fn_passes_structural >>
  drule_then strip_assume_tac run_configured_fn_passes_success >>
  drule configured_fold_call_targets >> strip_tac >>
  drule lookup_unique_function_member >> strip_tac >>
  `^call_scope (ctx_fn_names u.cu_context) fn` by (BETA_TAC >> fs[EVERY_MEM]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  namedCases_on `simplify_cfg_fn_with_labels fn` ["simplified events"] >>
  `fn' = simplified /\ labels = events` by
    (qpat_x_assum `run_configured_fn_pass_fold _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[run_configured_fn_pass_fold_def, execute_configured_fn_pass_def, AllCaseEqs()] >> metis_tac[]) >>
  `^entry_structure (SOME fn.fn_name) simplified` by
    (mp_tac (BETA_RULE (Q.INST [`f` |-> `fn`, `entry` |-> `SOME fn.fn_name`]
      simplify_cfg_keeps_entry_structure)) >> fs[simplify_cfg_fn_def]) >>
  `label_map_transition (fn_labels fn) labels (fn_labels fn')` by
    (mp_tac (Q.INST [`func` |-> `fn`] simplify_cfg_fn_with_labels_transition) >> simp[]) >>
  `!l. MEM l (MAP FST labels) ==> MEM l (fn_labels fn) /\ ~MEM l (fn_labels fn')` by
    (fs[label_map_transition_def, EVERY_MEM, MEM_MAP] >> metis_tac[]) >>
  `!f. MEM f u.cu_context.ctx_functions ==> MEM f.fn_name (fn_labels f)` by
    (rpt strip_tac >> `fn_entry_label f = SOME f.fn_name` by fs[EVERY_MEM] >>
     Cases_on `f.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  `MEM fn'.fn_name (fn_labels fn')` by
    (Cases_on `fn'.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def, fn_labels_def]) >>
  `!l. MEM l (ctx_fn_names u.cu_context) ==> ~MEM l (MAP FST labels)` by
    (fs[ctx_fn_names_def, MEM_MAP, PULL_EXISTS, unit_labels_wf_def] >>
     metis_tac[unit_distinct_function_labels]) >>
  drule replace_unique_function_MAP >> strip_tac >>
  qpat_x_assum `apply_unit_label_map _ _ = SOME _` mp_tac >>
  simp[apply_unit_label_map_def, AllCaseEqs()] >> strip_tac >>
  drule resolve_label_map_sources >> strip_tac >>
  `!edge. MEM edge resolved ==> MEM (FST edge) (fn_labels fn) /\
       ~MEM (FST edge) (fn_labels fn') /\ ~MEM (FST edge) (ctx_fn_names u.cu_context)` by
    (rpt strip_tac >> `MEM (FST edge) (MAP FST resolved)` by (simp[MEM_MAP] >> metis_tac[]) >>
     fs[] >> metis_tac[]) >>
  `!c. MEM c fns ==> ?origin. MEM origin u.cu_context.ctx_functions /\
      c.fn_name = origin.fn_name /\ ^call_scope (ctx_fn_names u.cu_context) c /\
      list_subset (fn_invoke_targets c) (fn_invoke_targets origin) /\
      (!l. MEM l (fn_labels c) ==> ~MEM l (MAP FST resolved))` by
    (BETA_TAC >> simp[MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM old u.cu_context.ctx_functions` >>
     Cases_on `old.fn_name = fn.fn_name` >> simp[]
     >- (`list_subset (fn_invoke_targets simplified) (ctx_fn_names u.cu_context)` by
           metis_tac[list_subset_trans] >>
         qexists_tac `fn` >> gvs[EVERY_MEM] >> fs[MEM_MAP] >> metis_tac[]) >>
     qexists_tac `old` >> fs[unit_labels_wf_def, EVERY_MEM, list_subset_def, MEM_MAP] >>
     metis_tac[unit_distinct_function_labels]) >>
  `!c. MEM c fns ==> ?origin.
      MEM origin u.cu_context.ctx_functions /\ c.fn_name = origin.fn_name /\
      ^call_scope (ctx_fn_names u.cu_context) (subst_label_map_fn resolved c) /\
      list_subset (fn_invoke_targets (subst_label_map_fn resolved c)) (fn_invoke_targets origin)` by
    (BETA_TAC >> rpt gen_tac >> strip_tac >> res_tac >>
     RULE_ASSUM_TAC BETA_RULE >>
     qpat_x_assum `(wf_function c /\ _) /\ _` strip_assume_tac >>
     drule_all_then strip_assume_tac (BETA_RULE subst_preserves_entry_structure) >>
     `!l. MEM l (ctx_fn_names u.cu_context) ==> ~MEM l (MAP FST resolved)` by
       (simp[MEM_MAP] >> metis_tac[]) >>
     drule_all_then assume_tac call_targets_subst_label_map >>
     `list_subset (fn_invoke_targets (subst_label_map_fn resolved c)) (ctx_fn_names u.cu_context) /\
      list_subset (fn_invoke_targets (subst_label_map_fn resolved c)) (fn_invoke_targets origin)` by
       metis_tac[list_subset_trans] >>
     qexists_tac `origin` >> fs[subst_label_map_fn_def]) >>
  gvs[apply_unit_data_relabels_context, apply_resolved_unit_label_map_def] >>
  conj_tac >- (fs[EVERY_MEM, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  simp[fn_directly_calls_scan, GSYM fn_invoke_targets_def] >> rpt strip_tac >>
  drule_then strip_assume_tac lookup_function_MEM >>
  drule_then strip_assume_tac lookup_function_name >>
  qpat_x_assum `MEM func (MAP (subst_label_map_fn resolved) _)` mp_tac >>
  PURE_REWRITE_TAC [MEM_MAP] >> BETA_TAC >> strip_tac >>
  rename1 `func = subst_label_map_fn resolved candidate` >>
  qpat_x_assum `!c. MEM c _ ==> ?origin. _ /\ _ /\ _ /\
      list_subset (fn_invoke_targets (subst_label_map_fn resolved c)) _`
    (qspec_then `candidate` mp_tac) >> impl_tac >- (simp[MEM_MAP] >> metis_tac[]) >> strip_tac >>
  qpat_x_assum `func = subst_label_map_fn resolved candidate` SUBST_ALL_TAC >>
  qexists_tac `origin` >>
  `origin.fn_name = caller` by (gvs[subst_label_map_fn_def] >> metis_tac[]) >>
  `lookup_function origin.fn_name u.cu_context.ctx_functions = SOME origin` by
    metis_tac[ctx_wf_lookup_function_self] >>
  gvs[list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Triviality o2_pre_inline_stage_call_subgraph:
  !rp passes unit supply out supply'.
    MEM passes
      [[CFP_Simple VP_SimplifyCFG];
       [CFP_Simple VP_InternalReturnCopyForwarding;
        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       [CFP_Simple VP_DretDesugar]] /\
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    run_pipeline_stage rp (PS_MapFunctions passes) unit supply =
      SOME (out,supply') ==>
    ^call_subgraph unit.cu_context out.cu_context
Proof
  BETA_TAC >>
  simp[walk_input_invariant_def, DISJ_IMP_THM] >> rpt gen_tac >> strip_tac >> gvs[]
  >- (`EVERY (^call_scope (ctx_fn_names unit.cu_context)) unit.cu_context.ctx_functions` by
        (BETA_TAC >> fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, fn_shape_ok_at_def, EVERY_MEM] >>
         rpt strip_tac >> res_tac >> simp[] >>
         fs[fn_invoke_ok_def, fn_invoke_targets_def, fcg_scan_function_def,
            list_subset_def, EVERY_MEM, mem_get_invoke_targets] >>
         rpt strip_tac >> res_tac >> gvs[]) >>
      RULE_ASSUM_TAC BETA_RULE >>
      mp_tac (BETA_RULE (Q.INST [`holds` |-> `\u (a : ir_supply).
        ctx_wf u.cu_context /\ unit_labels_wf u /\
        EVERY (^call_scope (ctx_fn_names u.cu_context)) u.cu_context.ctx_functions /\
        ^call_subgraph unit.cu_context u.cu_context`,
        `s` |-> `supply`, `s'` |-> `supply'`,
        `out` |-> `out`, `passes` |-> `[CFP_Simple VP_SimplifyCFG]`]
        run_pipeline_stage_mapped_invariant)) >>
      simp[] >> impl_tac >-
        (rpt gen_tac >> rpt (DISCH_THEN strip_assume_tac) >>
         drule_all_then strip_assume_tac (BETA_RULE simplify_cfg_visit_call_subgraph) >>
         conj_tac >- fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_has_entry_def] >>
         rpt conj_tac >> metis_tac[]) >>
      simp[])
  >> qmatch_asmsub_abbrev_tac `run_pipeline_stage rp (PS_MapFunctions configured) unit supply` >>
  mp_tac (BETA_RULE (Q.INST [`passes` |-> `configured`, `s` |-> `supply`, `s'` |-> `supply'`]
    empty_map_stage_call_subgraph)) >>
  (simp[] >> impl_tac >-
    (simp[Abbr `configured`, run_configured_fn_pass_fold_def,
          execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[]) >>
   simp[])
QED

Theorem o2_pre_inline_stage_rank:
  !rp passes unit supply out supply' (rank : string -> num).
    MEM passes
      [[CFP_Simple VP_SimplifyCFG];
       [CFP_Simple VP_InternalReturnCopyForwarding;
        CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
       [CFP_Simple VP_DretDesugar]] /\
    walk_input_invariant unit supply /\
    o1_ctx_shape_at ShapeO2 unit.cu_context /\
    (!caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                     rank callee < rank caller) /\
    run_pipeline_stage rp (PS_MapFunctions passes) unit supply =
      SOME (out,supply') ==>
    !caller callee. fn_directly_calls (reachable_ctx out.cu_context) caller callee ==>
                    rank callee < rank caller
Proof
  rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac (BETA_RULE o2_pre_inline_stage_call_subgraph) >>
  mp_tac (BETA_RULE (Q.INST [`old` |-> `unit.cu_context`, `new` |-> `out.cu_context`]
    rank_from_context_call_subgraph)) >>
  fs[walk_input_invariant_def]
QED

Theorem o2_pre_inline_stage_reachable_names:
  MEM passes
    [[CFP_Simple VP_SimplifyCFG];
     [CFP_Simple VP_InternalReturnCopyForwarding;
      CFP_Simple VP_ReadonlyInvokeArgCopyForwarding];
     [CFP_Simple VP_DretDesugar]] /\
  walk_input_invariant unit supply /\
  o1_ctx_shape_at ShapeO2 unit.cu_context /\
  run_pipeline_stage rp (PS_MapFunctions passes) unit supply = SOME (out,supply') ==>
  set (ctx_fn_names (reachable_ctx out.cu_context)) SUBSET
    set (ctx_fn_names (reachable_ctx unit.cu_context))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac (BETA_RULE o2_pre_inline_stage_call_subgraph) >>
  `ctx_wf unit.cu_context` by fs[walk_input_invariant_def] >>
  simp[SUBSET_DEF, ctx_fn_names_def, reachable_ctx_def, MEM_MAP, PULL_EXISTS, MEM_FILTER] >>
  rpt strip_tac >>
  `MEM f.fn_name (ctx_fn_names out.cu_context)` by
    (pure_rewrite_tac[ctx_fn_names_def, MEM_MAP] >> qexists_tac `f` >> simp[]) >>
  `fcg_is_reachable (fcg_analyze unit.cu_context) f.fn_name` by
    metis_tac[BETA_RULE reachable_from_call_subgraph] >>
  `MEM f.fn_name (ctx_fn_names unit.cu_context)` by metis_tac[] >>
  fs[ctx_fn_names_def, MEM_MAP] >> metis_tac[]
QED

Theorem o2_inline_discard_rank:
  !rp threshold unit supply out supply' (rank : string -> num).
    inliner_shape_ok_at ShapeO2 unit.cu_context /\
    EVERY (icf_outputs_single_def {DALLOCA})
      (reachable_ctx unit.cu_context).ctx_functions /\
    EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
      (reachable_ctx unit.cu_context).ctx_functions /\
    (!caller callee. fn_directly_calls (reachable_ctx unit.cu_context) caller callee ==>
                     rank callee < rank caller) /\
    run_pipeline_stages rp [PS_InlineFunctions threshold; PS_DiscardAnalyses]
      unit supply = SOME (out,supply') ==>
    !caller callee. fn_directly_calls (reachable_ctx out.cu_context) caller callee ==>
                    rank callee < rank caller
Proof
  (* o2_pre_inline_single_writers supplies the DALLOCA premise.
     lowered_unit_no_inl_vars and o2_pre_inline_output_names cover variables,
     with fn_all_vars_every_of_outputs. o2_inline_input_no_inl_fn_names
     covers function names.
     The label clause of o2_lowered_inline_support covers the namespace. *)
  simp[run_pipeline_stages_def, AllCaseEqs(), Excl "EVERY_APPEND",
    Excl "isPREFIX", Excl "isPREFIX_def", Excl "isPREFIX_THM"] >>
  rpt gen_tac >> strip_tac >>
  `out.cu_context = function_inliner_ctx threshold unit.cu_context` by
    gvs[run_pipeline_stage_def] >>
  asm_rewrite_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\ctx.
     !caller callee. fn_directly_calls ctx caller callee ==> rank callee < rank caller`,
     `C` |-> `unit.cu_context`, `threshold` |-> `threshold`]
     function_inliner_ctx_reachable_invariant_o2)) >>
  simp_tac bool_ss [] >> impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      qpat_x_assum `fn_directly_calls _ _ _`
        (strip_assume_tac o REWRITE_RULE [fn_directly_calls_def]) >>
      rename1 `lookup_function caller _ = SOME fn` >>
      `MEM fn (reachable_ctx (A with ctx_functions := fs)).ctx_functions /\
       fn.fn_name = caller` by metis_tac[lookup_function_MEM, lookup_function_name] >>
      drule_all inline_at_site_call_origin_at >> strip_tac >>
      qpat_assum `!caller callee. fn_directly_calls (reachable_ctx A) caller callee ==> _`
        (mp_tac o MATCH_MP (SPEC_ALL inliner_call_path_rank)) >>
      gvs[] >> metis_tac[]) >>
  simp[]
QED
