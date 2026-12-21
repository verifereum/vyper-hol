Theory firstRepeatLoadElim
Ancestors
  firstRepeatCfgWalk firstRepeatCarry firstRepeatCfg firstRepeatPhi
  cfgTransform cfgHelpers pred_set arithmetic
  loadElimDefs loadElimAllBlockPopulation loadElimPointReachability
  loadElimPhiCapture loadElimOriginHelpers
  loadElimOverwriteProofs loadElimPopulation loadElimSolverProvenance
  loadElimOrderHelpers loadElimRoundNames loadElimRoundStructure
  loadElimRoundWf loadElimRoundUniqueness loadElimStaticPhiClosure
  loadElimKeyShapeInvariant loadElimActionFreshness makeSsaCurrentAnalysis makeSsaCurrentWfSsa passTransform passSharedDefs indexedLists
  cfgAnalysisProps cfgCorrectnessProof unitShapeDefs
  venomExecProofs venomWfProps venomWf venomInst venomFnScheduleRunner
  list rich_list finite_map pair

Triviality load_multivalue_entry_lookup:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
  ?bb. lookup_block lbl fn.fn_blocks = SOME bb
Proof
  strip_tac >>
  `cfg_reachable_of (cfg_analyze fn) lbl` by
    (drule cfg_analyze_reachable_sets >> simp[pred_setTheory.EXTENSION] >>
     metis_tac[]) >>
  drule cfg_analyze_reachable_in_labels >>
  simp[fn_labels_def, MEM_MAP] >> strip_tac >>
  metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def]
QED

Triviality load_sole_predecessor_multivalue:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  cfg_preds_of (cfg_analyze fn) lbl = [pred] /\
  FLOOKUP (le_input_map fn (load_analyze ctx fn) lbl) key = SOME ops /\
  1 < LENGTH ops ==>
  MEM pred (cfg_analyze fn).cfg_dfs_pre /\
  FLOOKUP (le_input_map fn (load_analyze ctx fn) pred) key = SOME ops
Proof
  strip_tac >>
  `fn_entry_label fn <> SOME lbl` by
    (strip_tac >> fs[le_input_map_def]) >>
  `?entry. entry_block fn = SOME entry` by
    (fs[wf_function_def, fn_has_entry_def] >>
     Cases_on `fn.fn_blocks` >> fs[entry_block_def]) >>
  `lbl <> entry.bb_label` by gvs[fn_entry_label_def] >>
  `MEM pred (cfg_analyze fn).cfg_dfs_pre` by
    (drule_all le_reached_predecessor >> simp[]) >>
  `?bb. lookup_block pred fn.fn_blocks = SOME bb` by
    metis_tac[load_multivalue_entry_lookup] >>
  `df_boundary NONE (load_analyze ctx fn) pred =
   df_at NONE (load_analyze ctx fn) pred (LENGTH bb.bb_instructions)` by
    metis_tac[le_analyze_boundary_at_exit] >>
  simp[] >> irule le_analyze_all_block_multivalue_origin >> simp[] >>
  qexists_tac `LENGTH bb.bb_instructions` >>
  gvs[le_input_map_def, combinTheory.o_DEF]
QED

Triviality load_find_join_multivalue:
  !g visited lbl. wf_function fn /\ g = cfg_analyze fn /\
    MEM lbl g.cfg_dfs_pre /\
    FLOOKUP (le_input_map fn (load_analyze ctx fn) lbl) key = SOME ops /\
    1 < LENGTH ops ==>
    FLOOKUP (le_input_map fn (load_analyze ctx fn) (find_join_block g visited lbl)) key =
      SOME ops
Proof
  ho_match_mp_tac find_join_block_ind >> rpt gen_tac >> strip_tac >> strip_tac >>
  simp[Once find_join_block_def] >>
  Cases_on `lbl IN visited` >> gvs[] >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> simp[] >>
  Cases_on `t` >> gvs[] >>
  metis_tac[load_sole_predecessor_multivalue]
QED

Triviality load_elim_generated_two_inputs:
  wf_function original /\ fn_labels fn = fn_labels original /\
  MEM pa (FST (collect_phi_actions su m ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)) /\
  cfg_preds_of (cfg_analyze original) pa.pa_join_lbl = [p;q] ==>
  ?v w. pa.pa_phi_ops = [Label p; Var v; Label q; Var w] /\ v <> w
Proof
  strip_tac >> drule_then strip_assume_tac collect_phi_actions_member >>
  `?orig. lookup_block bb.bb_label original.fn_blocks = SOME orig` by
    (`MEM bb.bb_label (fn_labels original)` by
       (qpat_x_assum `fn_labels fn = fn_labels original` (rewrite_tac o single o SYM) >>
        simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     fs[fn_labels_def, MEM_MAP, wf_function_def] >> metis_tac[MEM_lookup_block]) >>
  `idx <= LENGTH orig.bb_instructions` by
    (fs[LENGTH_DROP] >> decide_tac) >>
  drule_then strip_assume_tac le_compute_phi_action_certificate >>
  `?v w. pairs = [(p,v);(q,w)]` by
    (Cases_on `pairs` >> gvs[] >> metis_tac[pairTheory.PAIR]) >>
  qpat_x_assum `pairs = _` SUBST_ALL_TAC >>
  qexistsl_tac [`v`, `w`] >> fs[mk_phi_ops_from_pairs_def] >>
  `1 < LENGTH vs` by fs[arithmeticTheory.GREATER_DEF] >>
  drule_all le_analyze_point_multivalue_reachable >> strip_tac >>
  drule_all le_analyze_all_block_multivalue_origin >> strip_tac >>
  `FLOOKUP (le_input_map original (load_analyze snapshot original) pa.pa_join_lbl)
      (load_get_read_key visit_dfg ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand visit_dfg []) inst) = SOME vs` by
    (qpat_x_assum `pa.pa_join_lbl = _` SUBST1_TAC >>
     irule load_find_join_multivalue >> simp[]) >>
  qpat_x_assum `[p;q] = cfg_preds_of _ _` (assume_tac o SYM) >>
  Cases_on `fn_entry_label original = SOME pa.pa_join_lbl` >>
  gvs[le_input_map_def, combinTheory.o_DEF, le_join_raw_lookup_eq,
      operand_list_union_def, AllCaseEqs()] >>
  Cases_on `v = w` >> gvs[]
QED

Triviality load_entry_has_no_edge:
  wf_function fn ==>
  (first_block_no_preds fn <=>
   !src entry. fn_entry_label fn = SOME entry ==> ~fn_cfg_edge fn src entry)
Proof
  Cases_on `fn.fn_blocks` >>
  fs[fn_entry_label_def, entry_block_def, first_block_no_preds_def, fn_cfg_edge_def, EVERY_MEM] >>
  metis_tac[]
QED

Triviality load_first_repeat_two_preds:
  wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_label fn lbl ==>
  ?p q. cfg_preds_of (cfg_analyze fn) lbl = [p;q]
Proof
  strip_tac >>
  `!src entry. fn_entry_label fn = SOME entry ==> ~fn_cfg_edge fn src entry` by
    metis_tac[load_entry_has_no_edge] >>
  drule_all fn_first_repeat_label_num_preds_lower_bound >> strip_tac >>
  `num_preds fn lbl = 2` by (fs[fn_first_repeat_preds_bounded_def] >> metis_tac[LESS_EQUAL_ANTISYM]) >>
  `set (cfg_preds_of (cfg_analyze fn) lbl) = set (MAP (\b. b.bb_label) (block_preds fn lbl))` by
    (simp[EXTENSION, block_preds_def, MEM_MAP, MEM_FILTER, fn_cfg_edge_def,
          Once (GSYM current_cfg_edge_preds)] >> metis_tac[]) >>
  `LENGTH (cfg_preds_of (cfg_analyze fn) lbl) <= 2` by
    (`CARD (set (cfg_preds_of (cfg_analyze fn) lbl)) =
      LENGTH (cfg_preds_of (cfg_analyze fn) lbl)` by
        simp[cfg_analyze_preds_distinct, ALL_DISTINCT_CARD_LIST_TO_SET] >>
     mp_tac (Q.ISPEC `MAP (\b. b.bb_label) (block_preds fn lbl)` (GEN_ALL CARD_LIST_TO_SET)) >>
     simp[GSYM num_preds_def] >> metis_tac[]) >>
  qpat_x_assum `set _ = set _` kall_tac >>
  `2 <= LENGTH (cfg_preds_of (cfg_analyze fn) lbl)` by
    (drule_all fn_first_repeat_label_two_incoming_edges >>
     simp[current_cfg_edge_preds] >> strip_tac >>
     Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> gvs[] >>
     Cases_on `t` >> gvs[]) >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> gvs[] >>
  Cases_on `t` >> gvs[] >>
  Cases_on `t'` >> gvs[]
QED


Triviality load_round_phis:
  collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
    ctx g result original fn = (actions,su',blocks) /\
  MEM bb' (FST (load_elim_one su ctx g result original fn)).fn_blocks /\
  MEM i bb'.bb_instructions /\ i.inst_opcode = PHI ==>
  (?bb. MEM bb fn.fn_blocks /\ bb.bb_label = bb'.bb_label /\ MEM i bb.bb_instructions) \/
  MEM i (phis_for_block actions bb'.bb_label)
Proof
  strip_tac >> drule_then assume_tac le_round_blocks >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[MEM_APPEND] >>
  drule_all_then strip_assume_tac LIST_REL_MEM_IMP_R >> gvs[]
  >- metis_tac[] >>
  rename1 `MEM (load_elim_inst (ctx with lctx_dfg := graph) selected ll src) tail` >>
  Cases_on `load_elim_inst (ctx with lctx_dfg := graph) selected ll src = src`
  >- metis_tac[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx with lctx_dfg := graph`, `selected`] mp_tac) >>
  simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

val round_facts = ``\original round.
  wf_function (FST round) /\ first_block_no_preds (FST round) /\
  fn_first_repeat_preds_bounded (FST round) /\
  fn_first_repeat_phis_non_degenerate (FST round) /\
  le_round_name_bound original (FST round) (SND round) /\
  fn_labels (FST round) = fn_labels original /\
  cfg_analyze (FST round) = cfg_analyze original``

Triviality load_round_first_repeat:
  wf_function original /\ le_configured_context ctx /\
  ^round_facts original current ==>
  ^round_facts original (load_elim_one (SND current) ctx (cfg_analyze original)
    (load_analyze snapshot original) original (FST current))
Proof
  Cases_on `current` >> rename1 `(_,su)` >> rename1 `(fn,su)` >>
  simp[] >> strip_tac >>
  qabbrev_tac `next = load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn` >>
  `wf_function (FST next)` by
    simp[Abbr `next`, le_round_inst_ids_distinct, le_round_wf_from_ids] >>
  `!a b. fn_cfg_edge (FST next) a b <=> fn_cfg_edge fn a b` by
    simp[Abbr `next`, le_round_cfg_edge] >>
  `fn_entry_label (FST next) = fn_entry_label fn` by simp[Abbr `next`, le_round_entry] >>
  `first_block_no_preds (FST next)` by metis_tac[load_entry_has_no_edge] >>
  `!l. fn_first_repeat_label (FST next) l ==> fn_first_repeat_label fn l` by
    metis_tac[fn_first_repeat_label_edge_mono] >>
  `fn_labels (FST next) = fn_labels fn` by simp[Abbr `next`] >>
  `fn_first_repeat_preds_bounded (FST next)` by
    (fs[fn_first_repeat_preds_bounded_def] >> rpt strip_tac >>
     `num_preds (FST next) lbl <= num_preds fn lbl` by
       (irule num_preds_same_labels_mono >> fs[wf_function_def]) >>
     metis_tac[LESS_EQ_TRANS]) >>
  `cfg_analyze (FST next) = cfg_analyze original` by simp[Abbr `next`, le_round_cfg] >>
  `le_round_name_bound original (FST next) (SND next)` by
    (simp[Abbr `next`] >> irule le_round_name_bound_step >> simp[] >>
     rpt strip_tac >>
     `MEM bb.bb_label (fn_labels original)` by
       (qpat_x_assum `fn_labels fn = fn_labels original` (rewrite_tac o single o SYM) >>
        simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     fs[fn_labels_def, MEM_MAP, wf_function_def] >> metis_tac[MEM_lookup_block]) >>
  simp[fn_first_repeat_phis_non_degenerate_def] >> rpt strip_tac >>
  `fn_first_repeat_label fn bb.bb_label` by metis_tac[] >>
  `MEM bb (FST (load_elim_one su ctx (cfg_analyze original)
    (load_analyze snapshot original) original fn)).fn_blocks` by fs[Abbr `next`] >>
  qabbrev_tac `collected = collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
     ctx (cfg_analyze original) (load_analyze snapshot original) original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  `(?src. MEM src fn.fn_blocks /\ src.bb_label = bb.bb_label /\
            MEM inst src.bb_instructions) \/
    MEM inst (phis_for_block collected0 bb.bb_label)` by
    (irule load_round_phis >> simp[] >> metis_tac[])
  >- (fs[fn_first_repeat_phis_non_degenerate_def] >> metis_tac[]) >>
  drule_then strip_assume_tac phis_for_block_member >> gvs[] >>
  `?p q. cfg_preds_of (cfg_analyze original) pa.pa_join_lbl = [p;q]` by
    metis_tac[load_first_repeat_two_preds] >>
  `MEM pa (FST (collect_phi_actions su (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
      ctx (cfg_analyze original) (load_analyze snapshot original) original fn))` by
    (qpat_x_assum `(_,_,_) = collect_phi_actions _ _ _ _ _ _ _`
       (once_rewrite_tac o single o SYM) >>
     fs[]) >>
  drule_all_then strip_assume_tac load_elim_generated_two_inputs >>
  `MEM v (fn_all_vars original) /\ MEM w (fn_all_vars original)` by
    (`MEM (Var v) pa.pa_phi_ops /\ MEM (Var w) pa.pa_phi_ops` by simp[] >>
     metis_tac[le_collected_phi_operand_source]) >>
  qpat_x_assum `(_,_,_) = collect_phi_actions _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP le_collected_action_freshness o SYM) >>
  fs[le_round_name_bound_def, DISJOINT_ALT, SUBSET_DEF, MEM_MAP] >>
  metis_tac[]
QED

Theorem load_elim_supplied_first_repeat_carry:
  wf_function func /\ fn_inst_wf func /\ first_block_no_preds func /\
  ir_supply_covers_fn s func /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func /\
  load_elim_function_supplied s func = (func',s') ==>
  fn_first_repeat_preds_bounded func' /\ fn_first_repeat_phis_non_degenerate func'
Proof
  strip_tac >>
  qsuff_tac `^round_facts func (load_elim_function_supplied s func)`
  >- fs[] >>
  PURE_REWRITE_TAC [load_elim_function_supplied_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >>
  let
    val round_rule = BETA_RULE load_round_first_repeat
    val initial_rule = REWRITE_RULE [FST, SND] (Q.INST [`current` |-> `(func,s)`] round_rule)
    fun apply_round rule = MATCH_MP_TAC rule >> conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
      conj_tac
      >- simp[le_configured_context_def, mk_load_context_def, config_addr_space_def,
              memory_config_def, transient_config_def, storage_config_def,
              dload_config_def, calldataload_config_def]
  in
    ntac 4 (apply_round round_rule) >>
    apply_round initial_rule >>
    fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, le_round_name_bound_def,
       le_fn_ir_vars_eq, SUBSET_DEF]
  end
QED
