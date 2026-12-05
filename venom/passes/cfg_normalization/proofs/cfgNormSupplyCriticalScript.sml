Theory cfgNormSupplyCritical
Ancestors
  cfgNormSupplySim cfgNormSupplyProofs cfgNormDefs cfgTransform cfgTransformProps
  venomExecProofs venomInst venomWf pred_set list relation ctxLookupAgreeHelpers
  rich_list venomState stackPlanTypes
Libs
  BasicProvers

Definition cfg_branching_preds_def:
  cfg_branching_preds f l =
    {p | fn_cfg_edge f p l /\
         ?bb. lookup_block p f.fn_blocks = SOME bb /\ 1 < num_succs bb}
End

Definition cfg_critical_edges_def:
  cfg_critical_edges f =
    {(p,l) | p IN cfg_branching_preds f l /\ 1 < num_preds f l}
End

Theorem insert_split_supply_branching_lookup[local]:
  wf_function f /\ ir_supply_covers_fn s f /\ ir_supply_inst_ok s /\
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
  insert_split_supply s f pred target = (g,t) ==>
  ((?bb. lookup_block p g.fn_blocks = SOME bb /\ 1 < num_succs bb) <=>
   (?bb. lookup_block p f.fn_blocks = SOME bb /\ 1 < num_succs bb))
Proof
  strip_tac >>
  drule insert_split_supply_labels >> strip_tac >>
  Cases_on `lookup_block p f.fn_blocks`
  >- (fs[lookup_block_NONE, GSYM fn_labels_def] >>
      Cases_on `p = split_bb.bb_label`
      >- (`lookup_block p g.fn_blocks = SOME split_bb` by
            (gvs[fn_labels_def] >> metis_tac[insert_split_supply_split_lookup]) >>
          drule build_split_block_supply_succs >> simp[num_succs_def]) >>
      `lookup_block p g.fn_blocks = NONE` by simp[lookup_block_NONE, GSYM fn_labels_def] >> simp[]) >>
  rename1 `lookup_block p f.fn_blocks = SOME old` >>
  `MEM old f.fn_blocks /\ old.bb_label = p` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?live. lookup_block old.bb_label g.fn_blocks = SOME live /\
    num_succs live = num_succs old` by metis_tac[insert_split_supply_old_outdegree] >>
  gvs[]
QED

Theorem insert_split_supply_branching_preds:
  wf_function f /\ ir_supply_covers_fn s f /\ ir_supply_inst_ok s /\
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\
  1 < num_succs pred /\ fn_cfg_edge f pred.bb_label target.bb_label /\
  build_split_block_supply s pred target = (split,repls,t) /\
  insert_split_supply s f pred target = (g,t) ==>
  cfg_branching_preds g l =
    if l = split.bb_label then {pred.bb_label}
    else if l = target.bb_label then cfg_branching_preds f l DELETE pred.bb_label
    else cfg_branching_preds f l
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels f)` by fs[wf_function_def] >>
  `~MEM split.bb_label (fn_labels f)` by metis_tac[supply_split_label_not_old] >>
  `(!a. ~fn_cfg_edge f a split.bb_label) /\ (!b. ~fn_cfg_edge f split.bb_label b)` by
    metis_tac[supply_fresh_label_no_edges] >>
  `MEM target.bb_label (fn_labels f)` by
    (simp[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  `split.bb_label <> target.bb_label` by metis_tac[] >>
  `fn_cfg_edge f pred.bb_label l <=> MEM l (bb_succs pred)` by
    (irule fn_cfg_edge_member_label >> simp[]) >>
  `MEM target.bb_label (bb_succs pred)` by metis_tac[fn_cfg_edge_member_label] >>
  `lookup_block pred.bb_label f.fn_blocks = SOME pred` by metis_tac[wf_lookup_block] >>
  `lookup_block split.bb_label f.fn_blocks = NONE` by
    simp[lookup_block_NONE, GSYM fn_labels_def] >>
  simp[pred_setTheory.EXTENSION] >> qx_gen_tac `p` >>
  `((?bb. lookup_block p g.fn_blocks = SOME bb /\ 1 < num_succs bb) <=>
    (?bb. lookup_block p f.fn_blocks = SOME bb /\ 1 < num_succs bb))` by
    (irule insert_split_supply_branching_lookup >> metis_tac[]) >>
  `fn_cfg_edge g p l <=>
    (p = split.bb_label /\ l = target.bb_label) \/
    (p = pred.bb_label /\ ?k. MEM k (bb_succs pred) /\
      l = (if k = target.bb_label then split.bb_label else k)) \/
    (p <> pred.bb_label /\ fn_cfg_edge f p l)` by
    (irule insert_split_supply_cfg_edges >> metis_tac[]) >>
  Cases_on `l = split.bb_label` >> Cases_on `l = target.bb_label` >>
  gvs[cfg_branching_preds_def, pred_setTheory.IN_DELETE] >>
  Cases_on `p = split.bb_label` >> Cases_on `p = pred.bb_label` >>
  gvs[]
  >- (qexists_tac `target.bb_label` >> simp[])
  >- (rpt strip_tac >> Cases_on `k = target.bb_label` >> gvs[]) >>
  eq_tac >> rpt strip_tac
  >- (Cases_on `k = target.bb_label` >> gvs[]) >>
  qexists_tac `l` >> simp[]
QED

Theorem cfg_fn_edges_list:
  {(p,l) | fn_cfg_edge f p l} =
    set (FLAT (MAP (\bb. MAP (\l. (bb.bb_label,l)) (bb_succs bb)) f.fn_blocks))
Proof
  simp[pred_setTheory.EXTENSION, pairTheory.FORALL_PROD, fn_cfg_edge_def,
       listTheory.MEM_FLAT, listTheory.MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem cfg_critical_edges_subset:
  cfg_critical_edges f SUBSET {(p,l) | fn_cfg_edge f p l}
Proof
  simp[pred_setTheory.SUBSET_DEF, pairTheory.FORALL_PROD, cfg_critical_edges_def,
       cfg_branching_preds_def]
QED

Theorem cfg_critical_edges_finite[simp]:
  FINITE (cfg_critical_edges f)
Proof
  irule pred_setTheory.SUBSET_FINITE >>
  qexists_tac `{(p,l) | fn_cfg_edge f p l}` >>
  conj_tac >- simp[cfg_fn_edges_list] >>
  ACCEPT_TAC cfg_critical_edges_subset
QED

Theorem insert_split_supply_critical_edges:
  wf_function f /\ ir_supply_covers_fn s f /\ ir_supply_inst_ok s /\
  MEM pred f.fn_blocks /\ MEM target f.fn_blocks /\ 1 < num_succs pred /\
  1 < num_preds f target.bb_label /\ fn_cfg_edge f pred.bb_label target.bb_label /\
  insert_split_supply s f pred target = (g,t) ==>
  (pred.bb_label,target.bb_label) IN cfg_critical_edges f /\
  cfg_critical_edges g = cfg_critical_edges f DELETE (pred.bb_label,target.bb_label)
Proof
  strip_tac >>
  `lookup_block pred.bb_label f.fn_blocks = SOME pred` by metis_tac[wf_lookup_block] >>
  conj_tac >- (simp[cfg_critical_edges_def, cfg_branching_preds_def] >> metis_tac[]) >>
  drule insert_split_supply_labels >> strip_tac >>
  drule_all insert_split_supply_num_preds >> strip_tac >>
  `!l. cfg_branching_preds g l =
    if l = split_bb.bb_label then {pred.bb_label}
    else if l = target.bb_label then cfg_branching_preds f l DELETE pred.bb_label
    else cfg_branching_preds f l` by
    (gen_tac >> irule insert_split_supply_branching_preds >> metis_tac[]) >>
  simp[pred_setTheory.EXTENSION, pairTheory.FORALL_PROD, cfg_critical_edges_def] >>
  map_every qx_gen_tac [`p`, `l`] >>
  Cases_on `l = split_bb.bb_label`
  >- (`!p. p NOTIN cfg_branching_preds f split_bb.bb_label` by
        (`~MEM split_bb.bb_label (fn_labels f)` by metis_tac[supply_split_label_not_old] >>
         simp[cfg_branching_preds_def] >> metis_tac[supply_fresh_label_no_edges]) >>
      simp[]) >>
  Cases_on `MEM l (fn_labels f)`
  >- (Cases_on `l = target.bb_label` >> simp[] >> Cases_on `p = pred.bb_label` >> simp[]) >>
  `MEM target.bb_label (fn_labels f)` by
    (simp[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  `p NOTIN cfg_branching_preds f l` by
    (simp[cfg_branching_preds_def] >> metis_tac[supply_fresh_label_no_edges]) >>
  `l <> target.bb_label` by metis_tac[] >> simp[]
QED

Theorem cfg_norm_split_steps_critical_count:
  supply_norm_inv s f /\ RTC cfg_norm_split_step (s,f) (t,g) ==>
  LENGTH g.fn_blocks + CARD (cfg_critical_edges g) =
  LENGTH f.fn_blocks + CARD (cfg_critical_edges f)
Proof
  `!x y. RTC cfg_norm_split_step x y ==>
    supply_norm_inv (FST x) (SND x) ==>
    LENGTH (SND y).fn_blocks + CARD (cfg_critical_edges (SND y)) =
    LENGTH (SND x).fn_blocks + CARD (cfg_critical_edges (SND x))` suffices_by
    (simp[pairTheory.FORALL_PROD] >> metis_tac[]) >>
  ho_match_mp_tac relationTheory.RTC_INDUCT >> simp[] >>
  Cases >> Cases >> Cases >> simp[cfg_norm_split_step_def] >> rpt strip_tac >>
  rename1 `insert_split_supply initial f pred target = (mid,next)` >>
  `supply_norm_inv next mid` by metis_tac[insert_split_supply_norm_inv] >>
  qpat_x_assum `supply_norm_inv initial f` (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  drule_all insert_split_supply_critical_edges >> strip_tac >>
  drule insert_split_supply_labels >> strip_tac >>
  `LENGTH mid.fn_blocks = SUC (LENGTH f.fn_blocks)` by
    (qpat_x_assum `fn_labels mid = _` (mp_tac o AP_TERM ``LENGTH : string list -> num``) >>
     simp[fn_labels_def]) >>
  `0 < CARD (cfg_critical_edges f)` by
    (simp[GSYM arithmeticTheory.NOT_ZERO_LT_ZERO, pred_setTheory.CARD_EQ_0] >>
     metis_tac[pred_setTheory.NOT_IN_EMPTY]) >>
  res_tac >> gvs[pred_setTheory.CARD_DELETE] >> decide_tac
QED

Theorem cfg_norm_iter_supply_steps:
  !n s f g rels t. supply_norm_inv s f /\
    cfg_norm_iter_supply n s f = SOME (g,rels,t) ==>
    RTC cfg_norm_split_step (s,f) (t,g)
Proof
  Induct_on `n` >> simp[cfg_norm_iter_supply_def] >>
  rpt gen_tac >> Cases_on `cfg_norm_round_supply s f` >> simp[] >>
  namedCases_on `x` ["mid changed round_rels next"] >>
  Cases_on `changed` >> simp[] >> rpt strip_tac
  >- (Cases_on `cfg_norm_iter_supply n next mid` >> gvs[] >>
      namedCases_on `x` ["out rest_rels final"] >> gvs[] >>
      `RTC cfg_norm_split_step (s,f) (next,mid)` by
        metis_tac[cfg_norm_round_supply_cases, supply_norm_inv_projections] >>
      `supply_norm_inv next mid` by metis_tac[cfg_norm_round_supply_norm_inv] >>
      metis_tac[relationTheory.RTC_TRANS]) >>
  gvs[] >> metis_tac[cfg_norm_round_supply_cases, supply_norm_inv_projections]
QED

Theorem no_djmp_num_succs[local]:
  EVERY inst_wf bb.bb_instructions /\ EVERY label_positions_ok bb.bb_instructions ==>
  num_succs bb <= 2
Proof
  strip_tac >> CCONTR_TAC >>
  `1 < num_succs bb` by decide_tac >>
  `bb.bb_instructions <> []` by (Cases_on `bb.bb_instructions` >> gvs[num_succs_def, bb_succs_def]) >>
  `inst_wf (LAST bb.bb_instructions) /\ label_positions_ok (LAST bb.bb_instructions)` by
    metis_tac[rich_listTheory.LAST_MEM, listTheory.EVERY_MEM] >>
  drule_all supply_multi_successor_jump >> strip_tac
  >- (qpat_x_assum `inst_wf _` mp_tac >> simp[inst_wf_def] >> rpt strip_tac >>
      gvs[num_succs_def, bb_succs_instructions, get_successors_def, is_terminator_def,
          venomStateTheory.get_label_def, listTheory.nub_def]) >>
  drule_all supply_label_safe_JNZ_shape >> strip_tac >>
  Cases_on `c` >>
  gvs[num_succs_def, bb_succs_instructions, get_successors_def, is_terminator_def,
      venomStateTheory.get_label_def, is_label_operand_def, listTheory.nub_def] >>
  every_case_tac >> gvs[]
QED

Theorem cfg_edges_length[local]:
  !bbs. EVERY (\bb. num_succs bb <= 2) bbs ==>
  LENGTH (FLAT (MAP (\bb. MAP (\l. (bb.bb_label,l)) (bb_succs bb)) bbs)) <= 2 * LENGTH bbs
Proof
  Induct >> simp[] >> gen_tac >> strip_tac >> res_tac >> fs[num_succs_def] >> decide_tac
QED

Theorem cfg_fn_edges_bound:
  fn_inst_wf f /\ EVERY label_positions_ok (fn_insts f) ==>
  CARD {(p,l) | fn_cfg_edge f p l} <= 2 * LENGTH f.fn_blocks
Proof
  strip_tac >>
  `EVERY (\bb. num_succs bb <= 2) f.fn_blocks` by
    (simp[listTheory.EVERY_MEM] >> rpt strip_tac >> irule no_djmp_num_succs >>
     metis_tac[listTheory.EVERY_MEM, fn_inst_wf_def, EVERY_fn_block]) >>
  drule cfg_edges_length >>
  rewrite_tac[cfg_fn_edges_list] >>
  metis_tac[listTheory.CARD_LIST_TO_SET, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem cfg_critical_edges_bound:
  fn_inst_wf f /\ EVERY label_positions_ok (fn_insts f) ==>
  CARD (cfg_critical_edges f) <= 2 * LENGTH f.fn_blocks
Proof
  strip_tac >> drule_all cfg_fn_edges_bound >> strip_tac >>
  `FINITE {(p,l) | fn_cfg_edge f p l}` by simp[cfg_fn_edges_list] >>
  metis_tac[cfg_critical_edges_subset, pred_setTheory.CARD_SUBSET,
            arithmeticTheory.LESS_EQ_TRANS]
QED
