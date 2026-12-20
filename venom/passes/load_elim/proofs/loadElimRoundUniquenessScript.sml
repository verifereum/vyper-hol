Theory loadElimRoundUniqueness
Ancestors
  loadElimRoundWf loadElimListInsertion loadElimTargetWrites
  loadElimDefs loadElimOriginHelpers loadElimActionFreshness passTransform
  venomWf venomInst passSharedDefs irSupply indexedLists list rich_list pred_set
  analysisSimDefs passSimulationDefs passSimulationProps cfgTransform
  venomFnScheduleRunner

Triviality le_visit_action_ids:
  MAP (\pa. pa.pa_phi_id)
    (FST (load_elim_visit_inst ctx cfg result m lbl (acts,su,dfg,insts) (n,i))) =
    MAP (\pa. pa.pa_phi_id) acts \/
  MAP (\pa. pa.pa_phi_id)
    (FST (load_elim_visit_inst ctx cfg result m lbl (acts,su,dfg,insts) (n,i))) =
    fresh_phi_id m i.inst_id :: MAP (\pa. pa.pa_phi_id) acts
Proof
  simp[load_elim_visit_inst_def, pairTheory.UNCURRY] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs[]) >>
  gvs[AllCaseEqs()] >>
  drule compute_phi_action_origin >> simp[]
QED

Triviality le_visit_action_ids_sublist:
  !items acts su dfg insts.
    ?ids. REVERSE (MAP (\pa. pa.pa_phi_id)
      (FST (FOLDL (load_elim_visit_inst ctx cfg result m lbl)
        (acts,su,dfg,insts) items))) =
      REVERSE (MAP (\pa. pa.pa_phi_id) acts) ++ ids /\
    sublist ids (MAP (\(_,i). fresh_phi_id m i.inst_id) items)
Proof
  Induct >- simp[sublist_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[] >>
  qabbrev_tac `visit = load_elim_visit_inst ctx cfg result m lbl (acts,su,dfg,insts) (h0,h1)` >>
  PairCases_on `visit` >>
  first_x_assum (qspecl_then [`visit0`, `visit1`, `visit2`, `visit3`] strip_assume_tac) >>
  qpat_x_assum `Abbrev (_ = load_elim_visit_inst _ _ _ _ _ _ _)`
    (fn th => mp_tac (Q.INST [`n` |-> `h0`, `i` |-> `h1`] le_visit_action_ids) >>
              REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[] >> strip_tac
  >- (qexists_tac `ids` >> simp[sublist_cons_include]) >>
  qexists_tac `fresh_phi_id m h1.inst_id :: ids` >> simp[GSYM sublist_cons]
QED

Triviality le_block_action_ids_sublist:
  FOLDL (load_elim_visit_inst ctx cfg result m lbl)
    (acts,su,dfg,REVERSE (TAKE cut xs))
    (MAPi (\n i. (n,i)) (DROP cut xs)) = (a,s,d,insts) ==>
  ?ids. REVERSE (MAP (\pa. pa.pa_phi_id) a) =
      REVERSE (MAP (\pa. pa.pa_phi_id) acts) ++ ids /\
    sublist ids (MAP (\i. fresh_phi_id m i.inst_id) xs)
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`MAPi (\n i. (n,i)) (DROP cut xs)`, `acts`, `su`, `dfg`,
    `REVERSE (TAKE cut xs)`] le_visit_action_ids_sublist) >>
  simp[MAP_MAPi, combinTheory.o_DEF, MAP_DROP] >> strip_tac >>
  qexists_tac `ids` >> simp[] >> metis_tac[sublist_trans, sublist_drop]
QED

Theorem le_collected_action_id_sublist:
  sublist (REVERSE (MAP (\pa. pa.pa_phi_id)
    (FST (collect_phi_actions su m ctx cfg result original fn))))
    (FLAT (MAP (\bb. MAP (\inst. fresh_phi_id m inst.inst_id)
                            bb.bb_instructions) fn.fn_blocks))
Proof
  simp[collect_phi_actions_def, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance ([],su,ctx.lctx_dfg,[]) _` >>
  `!bs a s graph prev.
    ?ids. REVERSE (MAP (\pa. pa.pa_phi_id)
      (FST (FOLDL advance (a,s,graph,prev) bs))) =
      REVERSE (MAP (\pa. pa.pa_phi_id) a) ++ ids /\
    sublist ids (FLAT (MAP (\bb. MAP (\i. fresh_phi_id m i.inst_id) bb.bb_instructions) bs))` suffices_by
    (disch_then (qspecl_then [`fn.fn_blocks`, `[]`, `su`, `ctx.lctx_dfg`, `[]`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  Induct >- simp[sublist_def] >> rpt gen_tac >>
  simp[Abbr `advance`, pairTheory.UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL advance (FST visited,_,_,_) _` >>
  PairCases_on `visited` >>
  first_x_assum (qspecl_then [`visited0`, `visited1`, `visited2`,
    `(h with bb_instructions := REVERSE visited3)::prev`] strip_assume_tac) >>
  qpat_x_assum `Abbrev (_ = FOLDL _ _ _)`
    (mp_tac o MATCH_MP le_block_action_ids_sublist o SYM o
     REWRITE_RULE [markerTheory.Abbrev_def]) >>
  strip_tac >> rename1 `sublist first_ids (MAP _ h.bb_instructions)` >>
  qexists_tac `first_ids ++ ids` >> simp[sublist_append_pair]
QED

Theorem le_collected_action_ids_distinct:
  wf_function fn ==>
  ALL_DISTINCT (MAP (\pa. pa.pa_phi_id)
    (FST (collect_phi_actions su m ctx cfg result original fn)))
Proof
  strip_tac >> ONCE_REWRITE_TAC[GSYM ALL_DISTINCT_REVERSE] >>
  irule sublist_ALL_DISTINCT >>
  irule_at Any le_collected_action_id_sublist >>
  `ALL_DISTINCT (FLAT (MAP (\bb. MAP (\i. i.inst_id)
                                    bb.bb_instructions) fn.fn_blocks))` by
    gvs[wf_function_def, fn_inst_ids_distinct_def] >>
  `ALL_DISTINCT (MAP (fresh_phi_id m)
     (FLAT (MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) fn.fn_blocks)))` by
    (irule ALL_DISTINCT_MAP_INJ >> simp[fresh_phi_id_def]) >>
  fs[MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem le_source_inst_id_bound:
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions ==>
  i.inst_id <= fn_max_inst_id fn
Proof
  strip_tac >> simp[fn_max_inst_id_def] >>
  irule foldl_max_bound >> simp[MEM_MAP, MEM_FLAT] >> metis_tac[]
QED

Theorem le_census_supply_covers_fn:
  ir_supply_covers_fn (load_elim_census_supply fn) fn
Proof
  simp[ir_supply_covers_fn_def, venomFnScheduleRunnerTheory.list_subset_def,
    load_elim_census_supply_def, EVERY_MEM, fn_ir_inst_ids_def,
    block_ir_inst_ids_def, MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
  metis_tac[le_source_inst_id_bound, arithmeticTheory.LESS_EQ_IFF_LESS_SUC]
QED

Theorem le_collected_action_id_bound:
  MEM pa (FST (collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx cfg result original fn)) ==>
  fn_max_inst_id fn < pa.pa_phi_id
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule compute_phi_action_origin >> simp[fresh_phi_id_def, arithmeticTheory.MAX_DEF] >> decide_tac
QED

Theorem le_inst_id_preserved:
  (load_elim_inst ctx actions ll i).inst_id = i.inst_id
Proof
  Cases_on `load_elim_inst ctx actions ll i = i` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem le_inst_outputs_preserved_or_empty:
  (load_elim_inst ctx actions ll i).inst_outputs = i.inst_outputs \/
  (load_elim_inst ctx actions ll i).inst_outputs = []
Proof
  Cases_on `load_elim_inst ctx actions ll i = i` >- simp[] >>
  drule_at (Pat `transformed <> inst`) load_elim_inst_changed >>
  disch_then (qspecl_then [`ll`, `ctx`, `actions`] mp_tac) >>
  simp[] >> strip_tac >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Theorem le_mapi_ids:
  !xs f. MAP (\i. i.inst_id)
    (MAPi (\n i. load_elim_inst ctx actions (f n) i) xs) =
    MAP (\i. i.inst_id) xs
Proof
  Induct >> simp[indexedListsTheory.MAPi_def, le_inst_id_preserved,
                 combinTheory.o_DEF] >> metis_tac[]
QED

Theorem le_mapi_outputs_sublist:
  !xs f. sublist
    (FLAT (MAP (\i. i.inst_outputs)
      (MAPi (\n i. load_elim_inst ctx actions (f n) i) xs)))
    (FLAT (MAP (\i. i.inst_outputs) xs))
Proof
  Induct >- simp[sublist_def] >> rpt gen_tac >>
  pure_rewrite_tac[indexedListsTheory.MAPi_def, combinTheory.o_DEF, MAP, FLAT] >>
  irule sublist_append_pair >> conj_tac
  >- (Cases_on `(load_elim_inst ctx actions (f 0) h).inst_outputs = []` >>
      simp[sublist_def] >> metis_tac[le_inst_outputs_preserved_or_empty, sublist_refl]) >>
  first_x_assum (qspec_then `f o SUC` mp_tac) >> simp[combinTheory.o_DEF]
QED

Theorem le_retained_outputs_sublist:
  !bs f. sublist
    (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs)
      (MAPi (\n i. load_elim_inst ctx actions (f bb n) i) bb.bb_instructions))) bs))
    (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bs))
Proof
  Induct >- simp[sublist_def] >> rpt gen_tac >>
  pure_rewrite_tac[MAP, FLAT] >> BETA_TAC >>
  irule sublist_append_pair >> simp[le_mapi_outputs_sublist]
QED

Theorem le_routed_phi_ids:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) bs) /\
  ALL_DISTINCT (MAP (\pa. pa.pa_phi_id) actions) ==>
  ALL_DISTINCT (FLAT (MAP (\bb. MAP (\i. i.inst_id)
    (phis_for_block actions bb.bb_label)) bs))
Proof
  simp[phis_for_block_def, MAP_MAP_o, combinTheory.o_DEF] >> strip_tac >>
  mp_tac (Q.ISPECL [`MAP (\bb:basic_block. bb.bb_label) bs`, `actions : phi_action list`,
    `\pa:phi_action. pa.pa_phi_id`, `\pa:phi_action. pa.pa_join_lbl`]
    le_filtered_routing_distinct) >>
  simp[MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem le_routed_phi_outputs:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) bs) /\
  ALL_DISTINCT (MAP (\pa. pa.pa_phi_out) actions) ==>
  ALL_DISTINCT (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs)
    (phis_for_block actions bb.bb_label))) bs))
Proof
  `!xs : phi_action list. FLAT (MAP (\pa. [pa.pa_phi_out]) xs) =
    MAP (\pa. pa.pa_phi_out) xs` by (Induct >> simp[]) >>
  simp[phis_for_block_def, MAP_MAP_o, combinTheory.o_DEF] >> strip_tac >>
  mp_tac (Q.ISPECL [`MAP (\bb:basic_block. bb.bb_label) bs`, `actions : phi_action list`,
    `\pa:phi_action. pa.pa_phi_out`, `\pa:phi_action. pa.pa_join_lbl`]
    le_filtered_routing_distinct) >>
  simp[MAP_MAP_o, combinTheory.o_DEF]
QED

Triviality le_related_block_ids:
  LIST_REL (\bb b. b.bb_label = bb.bb_label /\
    LIST_REL (\i j. i = j \/ ?graph selected ll.
      j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
      bb.bb_instructions b.bb_instructions) bs blocks ==>
  MAP (\bb. bb.bb_label) blocks = MAP (\bb. bb.bb_label) bs /\
  MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) blocks =
    MAP (\bb. MAP (\i. i.inst_id) bb.bb_instructions) bs
Proof
  simp[LIST_REL_EL_EQN, LIST_EQ_REWRITE, EL_MAP] >>
  rpt strip_tac >> first_x_assum (qspec_then `x` mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  first_x_assum (qspec_then `x'` mp_tac) >> simp[] >>
  strip_tac >> gvs[le_inst_id_preserved]
QED

Theorem le_round_inst_ids_distinct:
  wf_function fn ==>
  fn_inst_ids_distinct (FST (load_elim_one su ctx g result original fn))
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => assume_tac (SYM th) >>
              assume_tac (MATCH_MP le_collected_blocks_related (SYM th))) >>
  drule le_related_block_ids >> strip_tac >>
  simp[load_elim_one_def, function_map_transform_def, fn_inst_ids_distinct_def,
       load_elim_block_def, load_phi_prepend_def, MAP_MAP_o, combinTheory.o_DEF] >>
  `ALL_DISTINCT (FLAT (MAP (\bb.
    TAKE 0 (MAP (\i. i.inst_id) bb.bb_instructions) ++
    MAP (\i. i.inst_id) (phis_for_block collected0 bb.bb_label) ++
    DROP 0 (MAP (\i. i.inst_id) bb.bb_instructions)) collected2))` suffices_by
    simp[MAP_APPEND] >>
  ho_match_mp_tac le_flat_insert_distinct >>
  conj_tac >- gvs[wf_function_def, fn_inst_ids_distinct_def] >>
  conj_tac
  >- (irule le_routed_phi_ids >> simp[] >> conj_tac
      >- gvs[wf_function_def, fn_labels_def] >>
      `ALL_DISTINCT (MAP (\pa. pa.pa_phi_id)
        (FST (collect_phi_actions su
          (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)))` by
        simp[le_collected_action_ids_distinct] >> gvs[]) >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  spose_not_then strip_assume_tac >>
  rename1 `MEM i source.bb_instructions` >>
  `MEM i.inst_id (FLAT (MAP (\bb. MAP (\j. j.inst_id) bb.bb_instructions) collected2))` by
    (simp[NoAsms, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `i.inst_id <= fn_max_inst_id fn` by
    (simp[fn_max_inst_id_def, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
     irule foldl_max_bound >> disj2_tac >> metis_tac[]) >>
  drule phis_for_block_member >> strip_tac >> gvs[] >>
  `MEM pa (FST (collect_phi_actions su
      (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn))` by simp[] >>
  drule le_collected_action_id_bound >> simp[]
QED

Theorem le_round_preserves_wf_function:
  le_configured_context ctx /\ wf_function fn ==>
  wf_function (FST (load_elim_one su ctx g result original fn))
Proof
  metis_tac[le_round_wf_from_ids, le_round_inst_ids_distinct]
QED

Triviality le_related_inst_outputs:
  LIST_REL (\i j. i = j \/ ?graph selected ll.
    j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i) xs ys ==>
  sublist (FLAT (MAP (\i. i.inst_outputs) ys))
    (FLAT (MAP (\i. i.inst_outputs) xs))
Proof
  qid_spec_tac `ys` >> Induct_on `xs` >> Cases_on `ys` >> simp[sublist_def] >>
  rpt strip_tac >> irule sublist_append_pair >>
  simp[sublist_refl, sublist_nil] >>
  metis_tac[le_inst_outputs_preserved_or_empty, sublist_refl, sublist_nil]
QED

Triviality le_related_block_outputs:
  LIST_REL (\bb b. b.bb_label = bb.bb_label /\
    LIST_REL (\i j. i = j \/ ?graph selected ll.
      j = load_elim_inst (ctx with lctx_dfg := graph) selected ll i)
      bb.bb_instructions b.bb_instructions) bs blocks ==>
  sublist (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) blocks))
          (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs) bb.bb_instructions)) bs))
Proof
  qid_spec_tac `blocks` >> Induct_on `bs` >> Cases_on `blocks` >> simp[sublist_def] >>
  rpt strip_tac >> irule sublist_append_pair >>
  simp[] >> irule le_related_inst_outputs >> metis_tac[]
QED

Theorem le_round_preserves_ssa_form:
  wf_function fn /\ ssa_form fn /\
  (!pa i. MEM pa (FST (collect_phi_actions su
                   (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst))
                   ctx g result original fn)) /\ MEM i (fn_insts fn) ==>
          ~MEM pa.pa_phi_out i.inst_outputs) ==>
  ssa_form (FST (load_elim_one su ctx g result original fn))
Proof
  strip_tac >>
  qabbrev_tac `collected = collect_phi_actions su
    (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn` >>
  PairCases_on `collected` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `_ = collect_phi_actions _ _ _ _ _ _ _`
    (fn th => assume_tac (SYM th) >>
              assume_tac (MATCH_MP le_collected_blocks_related (SYM th))) >>
  drule le_related_block_ids >> strip_tac >>
  drule le_related_block_outputs >> strip_tac >>
  simp[load_elim_one_def, function_map_transform_def, ssa_form_def, fn_insts_def,
       venomWfPropsTheory.fn_insts_blocks_flat, load_elim_block_def, load_phi_prepend_def,
       MAP_MAP_o, combinTheory.o_DEF, MAP_FLAT, FLAT_FLAT] >>
  `ALL_DISTINCT (FLAT (MAP (\bb. FLAT (MAP (\i. i.inst_outputs)
    (TAKE 0 bb.bb_instructions ++ phis_for_block collected0 bb.bb_label ++
     DROP 0 bb.bb_instructions))) collected2))` suffices_by simp[] >>
  ho_match_mp_tac le_flat_insert_projection_distinct >>
  conj_tac
  >- (irule sublist_ALL_DISTINCT >>
      qpat_assum `sublist _ _` (irule_at Any) >>
      gvs[ssa_form_def, fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat,
          MAP_FLAT, FLAT_FLAT, MAP_MAP_o, combinTheory.o_DEF]) >>
  conj_tac
  >- (irule le_routed_phi_outputs >> simp[] >> conj_tac
      >- gvs[wf_function_def, fn_labels_def] >>
      `ALL_DISTINCT (MAP (\pa. pa.pa_phi_out)
        (FST (collect_phi_actions su
          (MAX (fn_max_inst_id fn) (PRE su.irs_next_inst)) ctx g result original fn)))` by
        simp[le_collected_action_outputs_distinct] >> gvs[]) >>
  rpt strip_tac >> spose_not_then strip_assume_tac >>
  gvs[MEM_FLAT, MEM_MAP] >>
  drule phis_for_block_member >> strip_tac >> gvs[] >>
  rename1 `MEM i bb.bb_instructions` >>
  qpat_x_assum `MEM bb' collected2` kall_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  qpat_x_assum `LIST_REL _ fn.fn_blocks collected2` kall_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >> gvs[] >>
  fs[fn_insts_def, venomWfPropsTheory.fn_insts_blocks_flat, MEM_FLAT, MEM_MAP] >>
  metis_tac[le_inst_outputs_preserved_or_empty, MEM]
QED
