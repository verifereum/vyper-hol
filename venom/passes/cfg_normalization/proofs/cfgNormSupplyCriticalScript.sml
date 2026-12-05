Theory cfgNormSupplyCritical
Ancestors
  cfgNormSupplySim cfgNormSupplyProofs cfgNormDefs cfgTransform cfgTransformProps
  venomExecProofs venomInst venomWf pred_set list relation ctxLookupAgreeHelpers
  option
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

Theorem insert_split_supply_branching_preds[local]:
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

Theorem cfg_fn_edges_list[local]:
  {(p,l) | fn_cfg_edge f p l} =
    set (FLAT (MAP (\bb. MAP (\l. (bb.bb_label,l)) (bb_succs bb)) f.fn_blocks))
Proof
  simp[pred_setTheory.EXTENSION, pairTheory.FORALL_PROD, fn_cfg_edge_def,
       listTheory.MEM_FLAT, listTheory.MEM_MAP, PULL_EXISTS] >> metis_tac[]
QED

Theorem cfg_critical_edges_subset[local]:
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

Theorem insert_split_supply_critical_edges[local]:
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
  drule insert_split_supply_block_count >> strip_tac >>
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

Theorem cfg_edges_length[local]:
  !bbs. EVERY (\bb. num_succs bb <= 2) bbs ==>
  LENGTH (FLAT (MAP (\bb. MAP (\l. (bb.bb_label,l)) (bb_succs bb)) bbs)) <= 2 * LENGTH bbs
Proof
  Induct >> simp[] >> gen_tac >> strip_tac >> res_tac >> fs[num_succs_def] >> decide_tac
QED

Theorem cfg_fn_edges_bound[local]:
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

Theorem cfg_norm_round_supply_no_djmp[local]:
  EVERY label_positions_ok (fn_insts f) ==> IS_SOME (cfg_norm_round_supply s f)
Proof
  strip_tac >>
  `!bb. MEM bb f.fn_blocks ==> MEM bb.bb_label (fn_labels f)` by
    (simp[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  simp[cfg_norm_round_supply_def, find_and_split_supply_success, listTheory.EVERY_MEM] >>
  rpt strip_tac >> disj2_tac >> rpt strip_tac >>
  `MEM pred f.fn_blocks /\ 1 < num_succs pred` by
    (drule venomExecPropsTheory.FIND_MEM >> drule venomExecPropsTheory.FIND_P >>
     simp[block_preds_def, listTheory.MEM_FILTER] >> decide_tac) >>
  `EVERY label_positions_ok pred.bb_instructions` by metis_tac[EVERY_fn_block] >>
  drule_all supply_multi_successor_jump >> strip_tac >> simp[bb_ends_in_djmp_def]
QED

Theorem cfg_critical_choice[local]:
  wf_function f /\ 1 < num_preds f l /\
  FIND (\bb. num_succs bb > 1) (block_preds f l) = SOME pred ==>
  (pred.bb_label,l) IN cfg_critical_edges f
Proof
  strip_tac >>
  imp_res_tac venomExecProofsTheory.FIND_MEM >>
  imp_res_tac venomExecProofsTheory.FIND_P >>
  gvs[block_preds_def, listTheory.MEM_FILTER] >>
  simp[cfg_critical_edges_def, cfg_branching_preds_def, fn_cfg_edge_def] >>
  metis_tac[wf_lookup_block, arithmeticTheory.GREATER_DEF]
QED

Theorem cfg_critical_target[local]:
  wf_function f /\ (p,l) IN cfg_critical_edges f ==>
  MEM l (fn_labels f) /\ 1 < num_preds f l /\
  IS_SOME (FIND (\bb. num_succs bb > 1) (block_preds f l))
Proof
  simp[cfg_critical_edges_def, cfg_branching_preds_def] >> strip_tac >>
  conj_tac
  >- (fs[wf_function_def, fn_succs_closed_def, fn_cfg_edge_def, listTheory.EVERY_MEM] >>
      metis_tac[]) >>
  simp[] >>
  `MEM bb f.fn_blocks /\ bb.bb_label = p` by metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM bb (block_preds f l)` by
    (simp[block_preds_def, listTheory.MEM_FILTER] >>
     metis_tac[fn_cfg_edge_member_label, wf_function_def]) >>
  `!bbs. MEM bb bbs ==> IS_SOME (FIND (\b. num_succs b > 1) bbs)` suffices_by
    metis_tac[] >>
  Induct >> simp[listTheory.FIND_thm] >> gen_tac >>
  Cases_on `num_succs h > 1` >> gvs[arithmeticTheory.GREATER_DEF] >> metis_tac[]
QED

Theorem find_and_split_supply_critical_targets[local]:
  !bbs snapshot f s g changed rels t.
    supply_norm_inv s f /\ ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs) /\
    (!bb p. MEM bb bbs /\ 1 < num_preds snapshot bb.bb_label /\
      FIND (\src. num_succs src > 1) (block_preds snapshot bb.bb_label) = SOME p ==>
      (p.bb_label,bb.bb_label) IN cfg_critical_edges f) /\
    find_and_split_supply snapshot f s bbs = SOME (g,changed,rels,t) ==>
    cfg_critical_edges g SUBSET cfg_critical_edges f /\
    (!bb p. MEM bb bbs /\ 1 < num_preds snapshot bb.bb_label /\
      FIND (\src. num_succs src > 1) (block_preds snapshot bb.bb_label) = SOME p ==>
      (p.bb_label,bb.bb_label) NOTIN cfg_critical_edges g) /\
    (changed ==> ?p l. (p,l) IN cfg_critical_edges f)
Proof
  Induct >- simp[find_and_split_supply_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `find_and_split_supply _ _ _ (_::_) = _` mp_tac >>
  simp[Once find_and_split_supply_def, AllCaseEqs(), GSYM num_preds_def] >>
  disch_then strip_assume_tac >> gvs[listTheory.MEM_MAP]
  >- (first_x_assum (qspecl_then [`snapshot`,`f`,`s`,`g`,`changed`,`rels`,`t`] mp_tac) >>
      impl_tac >- metis_tac[] >> metis_tac[arithmeticTheory.NOT_LESS])
  >- (first_x_assum (qspecl_then [`snapshot`,`f`,`s`,`g`,`changed`,`rels`,`t`] mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  rename1 `FIND _ (block_preds snapshot h.bb_label) = SOME source` >>
  rename1 `lookup_block source.bb_label f.fn_blocks = SOME pred` >>
  rename1 `lookup_block h.bb_label f.fn_blocks = SOME target` >>
  rename1 `insert_split_supply s f pred target = (mid,u)` >>
  `1 < num_preds snapshot h.bb_label` by decide_tac >>
  `(source.bb_label,h.bb_label) IN cfg_critical_edges f` by
    (qpat_assum `!bb p. (bb = h \/ _) /\ _ ==> _`
       (qspecl_then [`h`,`source`] mp_tac) >> simp[]) >>
  imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
  `1 < num_succs pred /\ 1 < num_preds f target.bb_label /\
    fn_cfg_edge f pred.bb_label target.bb_label` by
    (qpat_assum `(source.bb_label,h.bb_label) IN cfg_critical_edges f` mp_tac >>
     simp[NoAsms, cfg_critical_edges_def, cfg_branching_preds_def] >> strip_tac >> gvs[]) >>
  drule_all insert_split_supply_norm_inv >> strip_tac >>
  qpat_assum `supply_norm_inv s f`
    (strip_assume_tac o MATCH_MP supply_norm_inv_projections) >>
  `cfg_critical_edges mid = cfg_critical_edges f DELETE (source.bb_label,h.bb_label)` by
    (drule_all insert_split_supply_critical_edges >> simp[]) >>
  `!bb p. MEM bb bbs /\ 1 < num_preds snapshot bb.bb_label /\
    FIND (\src. num_succs src > 1) (block_preds snapshot bb.bb_label) = SOME p ==>
    (p.bb_label,bb.bb_label) IN cfg_critical_edges mid` by
    (simp[pred_setTheory.IN_DELETE] >> metis_tac[]) >>
  rename1 `find_and_split_supply snapshot mid u bbs = SOME (g,more,tail,t)` >>
  qpat_x_assum `!snapshot f s g changed rels t. _ ==> _`
    (qspecl_then [`snapshot`,`mid`,`u`,`g`,`more`,`tail`,`t`] mp_tac) >>
  simp[] >> strip_tac >>
  fs[pred_setTheory.SUBSET_DEF, pred_setTheory.IN_DELETE] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem cfg_norm_round_critical_targets[local]:
  supply_norm_inv s f /\ cfg_norm_round_supply s f = SOME (g,changed,rels,t) ==>
  cfg_critical_edges g SUBSET cfg_critical_edges f /\
  (!l. (?p. (p,l) IN cfg_critical_edges f) ==>
    ?p. (p,l) IN cfg_critical_edges f /\ (p,l) NOTIN cfg_critical_edges g) /\
  (changed ==> ?p l. (p,l) IN cfg_critical_edges f)
Proof
  strip_tac >> drule supply_norm_inv_projections >> strip_tac >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by
    fs[GSYM fn_labels_def, wf_function_def] >>
  `!bb p. MEM bb f.fn_blocks /\ 1 < num_preds f bb.bb_label /\
    FIND (\src. num_succs src > 1) (block_preds f bb.bb_label) = SOME p ==>
    (p.bb_label,bb.bb_label) IN cfg_critical_edges f` by metis_tac[cfg_critical_choice] >>
  mp_tac (Q.SPECL [`f.fn_blocks`,`f`,`f`,`s`,`g`,`changed`,`rels`,`t`]
    find_and_split_supply_critical_targets) >>
  simp[GSYM cfg_norm_round_supply_def] >> strip_tac >> simp[] >> rpt strip_tac >>
  dxrule_all cfg_critical_target >> strip_tac >>
  `?bb. MEM bb f.fn_blocks /\ bb.bb_label = l` by
    (fs[fn_labels_def, listTheory.MEM_MAP] >> metis_tac[]) >>
  Cases_on `FIND (\src. num_succs src > 1) (block_preds f l)` >> gvs[] >>
  metis_tac[cfg_critical_choice]
QED

Theorem cfg_critical_pred_subset[local]:
  {p | (p,l) IN cfg_critical_edges f} SUBSET set (fn_labels f)
Proof
  simp[pred_setTheory.SUBSET_DEF, cfg_critical_edges_def, cfg_branching_preds_def,
       fn_labels_def, listTheory.MEM_MAP] >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem cfg_critical_pred_bound[local]:
  CARD {p | (p,l) IN cfg_critical_edges f} <= LENGTH f.fn_blocks
Proof
  `CARD {p | (p,l) IN cfg_critical_edges f} <= CARD (set (fn_labels f))` by
    (irule pred_setTheory.CARD_SUBSET >> simp[cfg_critical_pred_subset]) >>
  `CARD (set (fn_labels f)) <= LENGTH f.fn_blocks` by
    (mp_tac (Q.ISPEC `fn_labels f` (GEN_ALL listTheory.CARD_LIST_TO_SET)) >> simp[fn_labels_def]) >>
  decide_tac
QED

Theorem cfg_norm_round_reduces_critical_preds[local]:
  supply_norm_inv s f /\ cfg_norm_round_supply s f = SOME (g,changed,rels,t) ==>
  (!l. (?p. (p,l) IN cfg_critical_edges f) ==>
    CARD {p | (p,l) IN cfg_critical_edges g} <
    CARD {p | (p,l) IN cfg_critical_edges f}) /\
  (!l. (?p. (p,l) IN cfg_critical_edges g) ==> ?p. (p,l) IN cfg_critical_edges f) /\
  (changed ==> ?p l. (p,l) IN cfg_critical_edges f)
Proof
  strip_tac >> drule_all cfg_norm_round_critical_targets >> strip_tac >>
  fs[pred_setTheory.SUBSET_DEF] >> conj_tac >- (
    rpt strip_tac >> res_tac >>
    irule pred_setTheory.CARD_PSUBSET >>
    conj_tac >- metis_tac[pred_setTheory.SUBSET_FINITE, cfg_critical_pred_subset,
                           listTheory.FINITE_LIST_TO_SET] >>
    simp[pred_setTheory.PSUBSET_DEF, pred_setTheory.SUBSET_DEF,
         pred_setTheory.EXTENSION] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem cfg_norm_iter_supply_pred_fuel[local]:
  !n s f. supply_norm_inv s f /\ EVERY label_positions_ok (fn_insts f) /\
    (!l. CARD {p | (p,l) IN cfg_critical_edges f} < n) ==>
    IS_SOME (cfg_norm_iter_supply n s f)
Proof
  Induct >> simp[cfg_norm_iter_supply_def] >> rpt strip_tac >>
  `IS_SOME (cfg_norm_round_supply s f)` by metis_tac[cfg_norm_round_supply_no_djmp] >>
  Cases_on `cfg_norm_round_supply s f` >> gvs[] >>
  namedCases_on `x` ["mid changed rels t"] >> Cases_on `changed` >> simp[] >>
  rename1 `cfg_norm_round_supply s f = SOME (mid,T,rels,t)` >>
  drule_all cfg_norm_round_reduces_critical_preds >> simp[] >> strip_tac >>
  `!g l. FINITE {p | (p,l) IN cfg_critical_edges g}` by
    metis_tac[pred_setTheory.SUBSET_FINITE, cfg_critical_pred_subset,
              listTheory.FINITE_LIST_TO_SET] >>
  `0 < n` by
    (rename1 `(p,l) IN cfg_critical_edges f` >>
     `{p | (p,l) IN cfg_critical_edges f} <> {}` by
       (simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
     `0 < CARD {p | (p,l) IN cfg_critical_edges f}` by
       simp[GSYM arithmeticTheory.NOT_ZERO_LT_ZERO, pred_setTheory.CARD_EQ_0] >>
     qpat_assum `!l. CARD _ < SUC n` (qspec_then `l` assume_tac) >> decide_tac) >>
  `!l. CARD {p | (p,l) IN cfg_critical_edges mid} < n` by
    (qx_gen_tac `label` >> Cases_on `?p. (p,label) IN cfg_critical_edges f`
     >- (qpat_assum `!l. (?p. (p,l) IN cfg_critical_edges f) ==> CARD _ < CARD _`
           (qspec_then `label` (fn th =>
              qpat_assum `?p. (p,label) IN cfg_critical_edges f`
                (assume_tac o MATCH_MP th))) >>
         qpat_assum `!l. CARD _ < SUC n` (qspec_then `label` assume_tac) >> decide_tac) >>
     `{p | (p,label) IN cfg_critical_edges mid} = {}` by
       (simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
     simp[]) >>
  `RTC cfg_norm_split_step (s,f) (t,mid)` by
    metis_tac[cfg_norm_round_supply_cases, supply_norm_inv_projections] >>
  `supply_norm_inv t mid /\ EVERY label_positions_ok (fn_insts mid)` by
    (mp_tac (Q.INST [`P` |-> `\s f. supply_norm_inv s f /\
        EVERY label_positions_ok (fn_insts f)`] cfg_norm_split_steps_invariant) >>
     simp[] >> impl_tac
     >- metis_tac[insert_split_supply_norm_inv, insert_split_supply_label_positions_ok,
                  supply_norm_inv_projections] >>
     disch_then (qspecl_then [`s`,`f`,`t`,`mid`] mp_tac) >> simp[]) >>
  `IS_SOME (cfg_norm_iter_supply n t mid)` by metis_tac[] >>
  Cases_on `cfg_norm_iter_supply n t mid` >> gvs[] >> PairCases_on `x` >> simp[]
QED

Theorem cfg_norm_function_supply_no_djmp:
  supply_norm_inv s f /\ EVERY label_positions_ok (fn_insts f) ==>
  IS_SOME (cfg_norm_function_supply s f)
Proof
  strip_tac >> drule supply_norm_inv_projections >> strip_tac >>
  `0 < LENGTH f.fn_blocks` by
    (Cases_on `f.fn_blocks` >> gvs[wf_function_def, fn_has_entry_def]) >>
  simp[cfg_norm_function_supply_def] >>
  irule cfg_norm_iter_supply_pred_fuel >> simp[] >>
  gen_tac >>
  `CARD {p | (p,l) IN cfg_critical_edges f} <= LENGTH f.fn_blocks` by
    irule cfg_critical_pred_bound >>
  decide_tac
QED
