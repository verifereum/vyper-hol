Theory firstRepeatCfgCollapse
Ancestors
  firstRepeatCfg firstRepeatCarry simplifyCfgInvariant venomWfProps simplifyCfgDataflow simplifyCfgBypassStatic
  simplifyCfgMergeStatic simplifyCfgPhiShape simplifyCfgPhiBlockSemantics
  simplifyCfgStruct simplifyCfgLabelProps simplifyCfgDefs cfgTransform cfgTransformProps unitShapeDefs venomInst venomWf list rich_list
  pred_set arithmetic firstRepeatPhi simplifyCfgWfssa o2UnitShapeDefs pair

Triviality path_unique_predecessor_count:
  (!x. fn_cfg_edge fn x b ==> x = a) ==>
  !xs. is_fn_path fn xs ==>
    LENGTH (FILTER ($= b) (TL xs)) <= LENGTH (FILTER ($= a) xs)
Proof
  strip_tac >> Induct >> simp[] >> namedCases_on `xs` ["", "y ys"] >>
  simp[is_fn_path_def] >> rpt strip_tac >>
  Cases_on `b = y` >> Cases_on `a = h` >> gvs[] >> metis_tac[]
QED

Triviality distinct_single_label_count:
  !xs. ALL_DISTINCT xs ==> LENGTH (FILTER ($= a) xs) <= 1
Proof
  Induct >> simp[] >> rpt strip_tac >> Cases_on `a = h` >> fs[] >>
  `FILTER ($= h) xs = []` by (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >> simp[]
QED

Triviality distinct_with_one_deleted_label:
  !xs. ALL_DISTINCT (FILTER (\x. x <> b) xs) /\ LENGTH (FILTER ($= b) xs) <= 1 ==>
    ALL_DISTINCT xs
Proof
  Induct >> simp[] >> qx_gen_tac `h` >> Cases_on `b = h`
  >- (gvs[] >> strip_tac >>
      `FILTER ($= b) xs = []` by (Cases_on `FILTER ($= b) xs` >> fs[]) >>
      `~MEM b xs` by fs[FILTER_EQ_NIL, EVERY_MEM] >> simp[]) >>
  gvs[MEM_FILTER] >> metis_tac[]
QED

Triviality simple_path_after_deletion:
  (!x. fn_cfg_edge fn x b ==> x = a) /\ a <> b /\ xs <> [] /\ HD xs <> b /\
  is_fn_path fn xs /\ ALL_DISTINCT (FILTER (\x. x <> b) xs) ==> ALL_DISTINCT xs
Proof
  strip_tac >> drule path_unique_predecessor_count >> disch_then drule >>
  Cases_on `xs` >> gvs[] >>
  `FILTER ($= a) (FILTER (\x. x <> b) (h::t)) = FILTER ($= a) (h::t)` by
    (PURE_ONCE_REWRITE_TAC [FILTER_FILTER] >> simp[FILTER_EQ] >> metis_tac[]) >>
  `LENGTH (FILTER ($= a) (h::t)) <= 1` by
    (mp_tac (Q.INST [`a` |-> `a : string`]
       (Q.ISPEC `FILTER (\x. x <> b) ((h::t) : string list)` distinct_single_label_count)) >>
     gvs[]) >>
  strip_tac >>
  `LENGTH (FILTER ($= b) (h::t)) <= 1` by (fs[] >> decide_tac) >>
  mp_tac (Q.INST [`b` |-> `b : string`]
    (Q.ISPEC `(h::t) : string list` distinct_with_one_deleted_label)) >>
  fs[]
QED

Triviality first_repeat_after_contraction:
  wf_function fn' /\ fn_entry_label fn' = fn_entry_label fn /\ fn_entry_label fn <> SOME b /\
  a <> b /\ fn_cfg_edge fn a b /\ (!x. fn_cfg_edge fn x b ==> x = a) /\
  (~MEM b (fn_labels fn')) /\
  (!x y. fn_cfg_edge fn' x y ==> fn_cfg_edge fn x y \/ (x = a /\ fn_cfg_edge fn b y)) /\
  fn_first_repeat_label fn' lbl ==> fn_first_repeat_label fn lbl
Proof
  PURE_REWRITE_TAC [fn_first_repeat_label_def] >> strip_tac >>
  qabbrev_tac `p = (entry::tail) ++ [lbl]` >>
  `HD p = entry /\ LAST p = lbl /\ FRONT p = entry::tail /\ p <> []` by simp[Abbr `p`, FRONT_DEF, FRONT_APPEND, LAST_CONS_cond] >>
  `fn_cfg_edge fn' (LAST (entry::tail)) lbl` by
    (mp_tac (Q.SPECL [`fn'`,`entry::tail`,`lbl`] is_fn_path_last_edge) >>
     PURE_REWRITE_TAC [SNOC_APPEND, NOT_CONS_NIL] >>
     qpat_assum `Abbrev (p = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     simp[]) >>
  `MEM lbl (fn_labels fn')` by
    (fs[wf_function_def, fn_succs_closed_def, fn_cfg_edge_def] >> metis_tac[]) >>
  `EVERY (\x. MEM x (fn_labels fn')) p` by metis_tac[is_fn_path_member_labels] >>
  `~MEM b p /\ lbl <> b` by (fs[EVERY_MEM] >> metis_tac[LAST_MEM]) >>
  drule_all bypass_path_lift >>
  strip_tac >>
  `FILTER (\x. x <> b) (FRONT q) = FRONT p` by
    (qpat_x_assum `FILTER _ q = p` (SUBST1_TAC o SYM) >>
     qpat_x_assum `q <> []` (fn th => PURE_ONCE_REWRITE_TAC [GSYM (MATCH_MP APPEND_FRONT_LAST th)]) >>
     simp[FILTER_APPEND_DISTRIB, FRONT_APPEND]) >>
  `FRONT q <> [] /\ HD (FRONT q) = entry` by
    (Cases_on `q` >> gvs[] >> Cases_on `t` >> gvs[FRONT_DEF]) >>
  `is_fn_path fn (FRONT q)` by simp[FRONT_BY_TAKE, is_fn_path_take] >>
  `ALL_DISTINCT (FRONT q)` by
    (irule simple_path_after_deletion >> simp[] >> qexistsl_tac [`a`,`b`,`fn`] >> simp[] >> metis_tac[]) >>
  `MEM lbl (FRONT q)` by metis_tac[] >>
  `is_fn_path fn (FRONT q ++ [lbl])` by metis_tac[APPEND_FRONT_LAST] >>
  namedCases_on `FRONT q` ["", "start rest"]
  >- fs[] >>
  qexistsl_tac [`start`,`rest`] >> fs[] >> metis_tac[]
QED

Triviality contraction_num_preds:
  wf_function fn /\ wf_function fn' /\ ~MEM b (fn_labels fn') /\
  (!x y. fn_cfg_edge fn' x y ==> fn_cfg_edge fn x y \/ (x = a /\ fn_cfg_edge fn b y)) ==>
  num_preds fn' lbl <= num_preds fn lbl
Proof
  strip_tac >>
  qabbrev_tac `pick = \x. if fn_cfg_edge fn x lbl then x else b` >>
  `!x. MEM x (pred_labels fn' lbl) ==> x <> b /\ fn_cfg_edge fn' x lbl` by
    (fs[pred_labels_mem, fn_cfg_edge_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `IMAGE pick (set (pred_labels fn' lbl)) SUBSET set (pred_labels fn lbl)` by
    (simp[SUBSET_DEF, PULL_EXISTS] >> rpt strip_tac >>
     fs[Abbr `pick`] >> IF_CASES_TAC >> gvs[pred_labels_mem, fn_cfg_edge_def] >> metis_tac[]) >>
  `!x y. MEM x (pred_labels fn' lbl) /\ MEM y (pred_labels fn' lbl) /\ pick x = pick y ==> x = y` by
    (simp[Abbr `pick`] >> rpt strip_tac >>
     Cases_on `fn_cfg_edge fn x lbl` >> Cases_on `fn_cfg_edge fn y lbl` >> fs[] >>
     metis_tac[]) >>
  `CARD (IMAGE pick (set (pred_labels fn' lbl))) = CARD (set (pred_labels fn' lbl))` by
    (irule CARD_IMAGE_INJ >> simp[] >> metis_tac[]) >>
  `CARD (IMAGE pick (set (pred_labels fn' lbl))) <= CARD (set (pred_labels fn lbl))` by
    (irule CARD_SUBSET >> simp[]) >>
  imp_res_tac scfg_pred_labels_distinct >>
  fs[ALL_DISTINCT_CARD_LIST_TO_SET, pred_labels_def, num_preds_def]
QED

Triviality first_repeat_preds_contraction:
  wf_function fn /\ wf_function fn' /\
  fn_entry_label fn' = fn_entry_label fn /\ fn_entry_label fn <> SOME b /\
  a <> b /\ fn_cfg_edge fn a b /\ (!x. fn_cfg_edge fn x b ==> x = a) /\
  (~MEM b (fn_labels fn')) /\
  (!x y. fn_cfg_edge fn' x y ==> fn_cfg_edge fn x y \/ (x = a /\ fn_cfg_edge fn b y)) /\
  fn_first_repeat_preds_bounded fn ==>
  fn_first_repeat_preds_bounded fn' /\
  (!lbl. fn_first_repeat_label fn' lbl ==> fn_first_repeat_label fn lbl)
Proof
  strip_tac >>
  `!lbl. fn_first_repeat_label fn' lbl ==> fn_first_repeat_label fn lbl` by
    metis_tac[first_repeat_after_contraction] >>
  fs[fn_first_repeat_preds_bounded_def] >> rpt strip_tac >>
  `num_preds fn lbl <= 2` by metis_tac[] >>
  `num_preds fn' lbl <= num_preds fn lbl` by
    (irule contraction_num_preds >> simp[] >> qexistsl_tac [`a`,`b`] >> simp[]) >>
  decide_tac
QED

Theorem first_repeat_preds_chain_merge:
  wf_function fn /\ wf_function fn' /\ first_block_no_preds fn /\
  lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\ can_merge_blocks fn a b /\
  fn' = fn with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label fn.fn_blocks))
    (bb_succs (merge_blocks a b)) /\ fn_first_repeat_preds_bounded fn ==>
  fn_first_repeat_preds_bounded fn' /\
  (!lbl. fn_first_repeat_label fn' lbl ==> fn_first_repeat_label fn lbl)
Proof
  strip_tac >> imp_res_tac lookup_block_member_label >>
  drule_all scfg_merge_not_entry >> strip_tac >>
  `a.bb_label <> b.bb_label /\ fn_cfg_edge fn a.bb_label b.bb_label` by
    (fs[can_merge_blocks_def, fn_cfg_edge_def] >> qexists_tac `a` >> simp[]) >>
  `fn_labels fn' = FILTER (\lbl. lbl <> b.bb_label) (fn_labels fn)` by
    (qpat_x_assum `fn' = _` SUBST1_TAC >> simp[chain_merge_fn_labels]) >>
  `!x y. fn_cfg_edge fn' x y ==> fn_cfg_edge fn x y \/
      (x = a.bb_label /\ fn_cfg_edge fn b.bb_label y)` by
    (rpt strip_tac >>
     `b.bb_instructions <> [] /\ ALL_DISTINCT (fn_labels fn)` by
       fs[wf_function_def, bb_well_formed_def] >>
     drule_all scfg_chain_edge >> disch_then (qspecl_then [`y`,`x`] assume_tac) >>
     qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
     Cases_on `x = a.bb_label` >> fs[]) >>
  `fn_entry_label fn' = fn_entry_label fn` by metis_tac[scfg_chain_entry] >>
  `!x. fn_cfg_edge fn x b.bb_label ==> x = a.bb_label` by
    (simp[fn_cfg_edge_def] >> metis_tac[scfg_merge_incoming]) >>
  irule first_repeat_preds_contraction >> simp[] >>
  qexistsl_tac [`a.bb_label`,`b.bb_label`] >> fs[MEM_FILTER]
QED

Theorem first_repeat_preds_jump_bypass:
  wf_function fn /\ wf_function fn' /\ first_block_no_preds fn /\
  lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\ can_bypass_jump fn a b /\
  do_merge_jump fn a b lm = SOME (fn',lm') /\ fn_first_repeat_preds_bounded fn ==>
  fn_first_repeat_preds_bounded fn' /\
  (!lbl. fn_first_repeat_label fn' lbl ==> fn_first_repeat_label fn lbl)
Proof
  strip_tac >> drule_all scfg_bypass_not_entry >> strip_tac >>
  drule_all scfg_bypass_preds >> strip_tac >>
  drule_all do_merge_jump_fn_labels >> strip_tac >>
  `fn_entry_label fn' = fn_entry_label fn` by metis_tac[scfg_bypass_entry] >>
  `a.bb_label <> b.bb_label /\ fn_cfg_edge fn a.bb_label b.bb_label` by
    metis_tac[can_bypass_jump_labels_distinct, can_bypass_jump_edge] >>
  `!x y. fn_cfg_edge fn' x y ==> fn_cfg_edge fn x y \/
      (x = a.bb_label /\ fn_cfg_edge fn b.bb_label y)` by
    (rpt strip_tac >> drule_all do_merge_jump_edge_input >> simp[]) >>
  irule first_repeat_preds_contraction >> simp[] >>
  qexistsl_tac [`a.bb_label`,`b.bb_label`] >> fs[MEM_FILTER] >>
  simp[fn_cfg_edge_def] >> rpt strip_tac >>
  `MEM bb (block_preds fn b.bb_label)` by
    (PURE_REWRITE_TAC [block_preds_def, MEM_FILTER] >> simp[]) >>
  `bb = a` by
    (qpat_x_assum `MEM bb (block_preds _ _)` mp_tac >>
     qpat_assum `block_preds _ _ = [a]` (PURE_REWRITE_TAC o single) >> simp[]) >>
  metis_tac[]
QED

Triviality first_repeat_preds_edge_removal:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  fn_entry_label fn' = fn_entry_label fn /\
  (!src dst. fn_cfg_edge fn' src dst ==> fn_cfg_edge fn src dst) /\
  (!lbl. num_preds fn' lbl <= num_preds fn lbl) ==>
  fn_first_repeat_preds_bounded fn'
Proof
  rw[fn_first_repeat_preds_bounded_def] >>
  metis_tac[fn_first_repeat_label_edge_mono, LESS_EQ_TRANS]
QED

Triviality remove_unreachable_num_preds:
  num_preds (remove_unreachable_blocks fn) lbl <= num_preds fn lbl
Proof
  Cases_on `fn_entry_label fn` >>
  simp[remove_unreachable_blocks_def, num_preds_def, block_preds_def, FILTER_FILTER] >>
  irule LENGTH_FILTER_LEQ_MONO >> simp[]
QED

Triviality first_repeat_preds_remove_unreachable:
  wf_function fn /\ fn_first_repeat_preds_bounded fn ==>
  fn_first_repeat_preds_bounded (remove_unreachable_blocks fn)
Proof
  strip_tac >> irule first_repeat_preds_edge_removal >> qexists_tac `fn` >>
  simp[remove_unreachable_blocks_entry, remove_unreachable_blocks_edge_input,
    remove_unreachable_num_preds]
QED

Triviality first_repeat_preds_fix_phis:
  wf_function fn /\ fn_first_repeat_preds_bounded fn ==>
  fn_first_repeat_preds_bounded (fix_all_phis fn)
Proof
  strip_tac >> irule first_repeat_preds_edge_removal >> qexists_tac `fn` >>
  fs[fix_all_phis_entry, fix_all_phis_edge, wf_function_def] >>
  gen_tac >> irule num_preds_same_labels_mono >>
  fs[fn_labels_fix_all_phis, wf_function_def, fix_all_phis_edge]
QED

Triviality first_repeat_preds_subst_absent:
  wf_function fn /\ fn_first_repeat_preds_bounded fn /\
  (!l. MEM l (fn_labels fn) ==> ~MEM l (MAP FST lm)) ==>
  fn_first_repeat_preds_bounded (subst_block_labels_fn lm fn)
Proof
  strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> bb_succs (subst_block_labels_block lm bb) = bb_succs bb` by
    (rpt strip_tac >> irule bb_succs_subst_block_labels_absent >>
     fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  `!src dst. fn_cfg_edge (subst_block_labels_fn lm fn) src dst ==> fn_cfg_edge fn src dst` by
    (simp[fn_cfg_edge_def, subst_block_labels_fn_def, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> qexists_tac `y` >>
     fs[subst_block_labels_block_def] >> metis_tac[]) >>
  `fn_labels (subst_block_labels_fn lm fn) = fn_labels fn /\
   fn_entry_label (subst_block_labels_fn lm fn) = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >>
     simp[subst_block_labels_fn_def, subst_block_labels_block_def, fn_labels_def,
          fn_entry_label_def, entry_block_def, MAP_MAP_o, combinTheory.o_DEF]) >>
  irule first_repeat_preds_edge_removal >> qexists_tac `fn` >> simp[] >>
  gen_tac >> irule num_preds_same_labels_mono >> fs[wf_function_def]
QED

Triviality first_repeat_preds_collapse_dfs:
  wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn ==>
  wf_function (FST (collapse_dfs fn lm visited lbl)) /\
  first_block_no_preds (FST (collapse_dfs fn lm visited lbl)) /\
  fn_first_repeat_preds_bounded (FST (collapse_dfs fn lm visited lbl))
Proof
  map_every qid_spec_tac [`lbl`,`visited`,`lm`,`fn`] >>
  ho_match_mp_tac collapse_dfs_preserves_predicate >>
  BETA_TAC >> conj_tac
  >- (rpt strip_tac >>
      `wf_function g` by metis_tac[do_merge_jump_wf] >>
      metis_tac[do_merge_jump_first_block_no_preds, first_repeat_preds_jump_bypass]) >>
  rpt gen_tac >> strip_tac >>
  `a.bb_label = lbl /\ b.bb_label = next` by metis_tac[lookup_block_member_label] >>
  qpat_x_assum `a.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `b.bb_label = next` (SUBST_ALL_TAC o SYM) >>
  imp_res_tac lookup_block_member_label >>
  imp_res_tac chain_merge_wf >>
  metis_tac[chain_merge_first_block_no_preds, first_repeat_preds_chain_merge]
QED

Triviality first_repeat_preds_simplify_round:
  wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn ==>
  wf_function (FST (simplify_cfg_round_with_labels fn)) /\
  first_block_no_preds (FST (simplify_cfg_round_with_labels fn)) /\
  fn_first_repeat_preds_bounded (FST (simplify_cfg_round_with_labels fn))
Proof
  strip_tac >> simp[GSYM simplify_cfg_round_def, simplify_cfg_round_wf,
                  simplify_cfg_round_first_block_no_preds] >>
  Cases_on `fn_entry_label fn` >> simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `ready = fix_all_phis (remove_unreachable_blocks fn)` >>
  `wf_function ready /\ first_block_no_preds ready /\ fn_first_repeat_preds_bounded ready` by
    (simp[Abbr `ready`, fix_all_phis_wf, remove_unreachable_blocks_wf,
          first_repeat_preds_fix_phis, first_repeat_preds_remove_unreachable] >>
     metis_tac[fix_all_phis_first_block_no_preds, remove_unreachable_blocks_first_block_no_preds,
       remove_unreachable_blocks_wf]) >>
  Cases_on `collapse_dfs ready [] [] x` >> PairCases_on `r` >> simp[] >>
  `wf_function q /\ fn_first_repeat_preds_bounded q` by
    (qpat_assum `collapse_dfs ready [] [] x = _` (fn th =>
       mp_tac (Q.INST [`fn` |-> `ready`,`lm` |-> `[]`, `visited` |-> `[]`, `lbl` |-> `x`]
         first_repeat_preds_collapse_dfs) >> PURE_REWRITE_TAC [th]) >> simp[]) >>
  `!l. MEM l (fn_labels q) ==> ~MEM l (MAP FST r0)` by
    (match_mp_tac (GEN_ALL simplifyCfgStructTheory.collapse_dfs_sources_absent) >>
     goal_assum (drule_at Any) >> fs[wf_function_def]) >>
  Cases_on `r0 = []` >> simp[] >>
  metis_tac[first_repeat_preds_fix_phis, first_repeat_preds_remove_unreachable,
    first_repeat_preds_subst_absent, remove_unreachable_blocks_wf, subst_block_labels_fn_wf]
QED

Triviality first_repeat_preds_simplify_iter:
  !n fn. wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn ==>
    fn_first_repeat_preds_bounded (FST (simplify_cfg_iter_with_labels n fn))
Proof
  Induct >> simp[simplify_cfg_iter_with_labels_def] >> rpt strip_tac >>
  Cases_on `simplify_cfg_round_with_labels fn` >> simp[] >>
  Cases_on `q.fn_blocks = fn.fn_blocks` >> simp[] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >> gvs[] >>
  metis_tac[first_repeat_preds_simplify_round, pairTheory.FST]
QED

Theorem first_repeat_preds_simplify_cfg:
  wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn /\
  simplify_cfg_fn_with_labels fn = (fn',lm) ==>
  fn_first_repeat_preds_bounded fn'
Proof
  simp[simplify_cfg_fn_with_labels_def] >> metis_tac[first_repeat_preds_simplify_iter, pairTheory.FST]
QED

val two_values = ``\i : instruction. ?p v q w out.
  i.inst_operands = [Label p;Var v;Label q;Var w] /\
  i.inst_outputs = [out] /\ v <> w /\ v <> out /\ w <> out``;

(* A bypass can remove one pair. The next repair converts such a PHI. *)
val one_or_two_values = ``\i : instruction. ^two_values i \/
  ?p v out. i.inst_operands = [Label p;Var v] /\
    i.inst_outputs = [out] /\ v <> out``;

val at_first_repeat = ``\P (fn : ir_function). !bb i.
  MEM bb fn.fn_blocks /\ fn_first_repeat_label fn bb.bb_label /\
  MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==> P i``;

Triviality repair_first_repeat_values:
  (i.inst_opcode = PHI ==> ^one_or_two_values i) /\
  (fix_phi_inst ps i).inst_opcode = PHI ==> ^two_values (fix_phi_inst ps i)
Proof
  Cases_on `i.inst_opcode = PHI` >> simp[fix_phi_inst_def] >>
  strip_tac >> gvs[filter_phi_ops_def] >> rpt CASE_TAC >> gvs[filter_phi_ops_def] >>
  metis_tac[]
QED

Triviality relabel_first_repeat_values:
  ^one_or_two_values i ==> ^one_or_two_values (subst_label_inst old new i)
Proof
  simp[] >> strip_tac >>
  simp[subst_label_inst_def, subst_label_op_def] >> metis_tac[]
QED

Triviality relabel_map_first_repeat_values:
  i.inst_opcode = PHI /\ ^one_or_two_values i ==>
  ^one_or_two_values (subst_block_labels_inst lm i)
Proof
  simp[] >> strip_tac >>
  simp[subst_block_labels_inst_def, is_block_label_opcode_def,
    subst_label_map_inst_def, subst_label_map_op_def] >>
  rpt CASE_TAC >> gvs[] >> metis_tac[]
QED

Triviality bypass_first_repeat_values:
  a <> b /\ i.inst_opcode = PHI /\ ^one_or_two_values i ==>
  ^one_or_two_values (update_phi_bypass a b i)
Proof
  simp[] >> strip_tac >>
  simp[update_phi_bypass_def, remove_phi_label_def] >>
  rpt CASE_TAC >> gvs[remove_phi_label_def] >> metis_tac[]
QED

Triviality first_repeat_prune_values:
  wf_function fn /\ ^at_first_repeat P fn ==>
  ^at_first_repeat P (remove_unreachable_blocks fn)
Proof
  BETA_TAC >> strip_tac >> rpt strip_tac >>
  `fn_first_repeat_label fn bb.bb_label` by
    metis_tac[fn_first_repeat_label_edge_mono, remove_unreachable_blocks_entry,
      remove_unreachable_blocks_edge_input] >>
  `MEM bb fn.fn_blocks` by metis_tac[simplifyCfgStructTheory.remove_unreachable_blocks_member] >>
  metis_tac[]
QED

Triviality first_repeat_repair_values:
  wf_function fn /\ ^at_first_repeat ^one_or_two_values fn ==>
  ^at_first_repeat ^two_values (fix_all_phis fn)
Proof
  BETA_TAC >> strip_tac >>
  `!lbl. fn_first_repeat_label (fix_all_phis fn) lbl ==> fn_first_repeat_label fn lbl` by
    simp[fn_first_repeat_label_def, fix_all_phis_entry, fix_all_phis_path_iff] >>
  simp[fix_all_phis_def, MEM_MAP, PULL_EXISTS, bb_label_fix_phis_in_block,
    fix_phis_in_block_mem] >> rpt strip_tac >> gvs[] >>
  irule (BETA_RULE repair_first_repeat_values) >> simp[] >>
  qpat_x_assum `fn_first_repeat_label (fn with fn_blocks := _) _`
    (assume_tac o REWRITE_RULE [GSYM fix_all_phis_def]) >> metis_tac[]
QED

Triviality first_repeat_subst_values:
  wf_function fn /\ ^at_first_repeat ^one_or_two_values fn /\
  (!l. MEM l (fn_labels fn) ==> ~MEM l (MAP FST lm)) ==>
  ^at_first_repeat ^one_or_two_values (subst_block_labels_fn lm fn)
Proof
  BETA_TAC >> strip_tac >>
  `!bb. MEM bb fn.fn_blocks ==> bb_succs (subst_block_labels_block lm bb) = bb_succs bb` by
    (rpt strip_tac >> irule bb_succs_subst_block_labels_absent >>
     fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]) >>
  `!src dst. fn_cfg_edge (subst_block_labels_fn lm fn) src dst ==> fn_cfg_edge fn src dst` by
    (simp[fn_cfg_edge_def, subst_block_labels_fn_def, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> qexists_tac `y` >> fs[subst_block_labels_block_def] >> metis_tac[]) >>
  `fn_entry_label (subst_block_labels_fn lm fn) = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >> simp[subst_block_labels_fn_def, subst_block_labels_block_def,
       fn_entry_label_def, entry_block_def]) >>
  `!lbl. fn_first_repeat_label (subst_block_labels_fn lm fn) lbl ==> fn_first_repeat_label fn lbl`
    by metis_tac[fn_first_repeat_label_edge_mono] >>
  simp[subst_block_labels_fn_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> gvs[] >>
  qpat_x_assum `MEM i (subst_block_labels_block lm _).bb_instructions` mp_tac >>
  simp[subst_block_labels_block_def, MEM_MAP] >> strip_tac >> gvs[] >>
  irule (BETA_RULE relabel_map_first_repeat_values) >>
  fs[subst_block_labels_inst_shape, subst_block_labels_block_def, subst_block_labels_fn_def] >> metis_tac[]
QED

val collapse_facts = ``\fn. wf_function fn /\ first_block_no_preds fn /\
  fn_first_repeat_preds_bounded fn /\ ^at_first_repeat ^one_or_two_values fn``;

Triviality first_repeat_chain_merge_values:
  ^collapse_facts fn /\ lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\ can_merge_blocks fn a b /\
  fn' = fn with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label fn.fn_blocks))
    (bb_succs (merge_blocks a b)) ==> ^collapse_facts fn'
Proof
  BETA_TAC >> strip_tac >> imp_res_tac lookup_block_member_label >>
  `wf_function fn'` by metis_tac[chain_merge_wf] >>
  `first_block_no_preds fn'` by metis_tac[chain_merge_first_block_no_preds] >>
  drule_all first_repeat_preds_chain_merge >> strip_tac >> simp[] >>
  rpt strip_tac >>
  `fn_first_repeat_label fn bb.bb_label` by metis_tac[] >>
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  drule_all chain_merge_phi_source_exact >>
  disch_then (qx_choose_then `source` (qx_choose_then `inst` strip_assume_tac)) >>
  `^one_or_two_values inst` by
    (qpat_x_assum `!bb i. MEM bb fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`source`,`inst`] mp_tac) >> fs[]) >>
  Cases_on `MEM bb.bb_label (bb_succs (merge_blocks a b))` >> fs[] >>
  irule (BETA_RULE relabel_first_repeat_values) >> fs[]
QED

Triviality first_repeat_jump_bypass_values:
  ^collapse_facts fn /\ lookup_block a.bb_label fn.fn_blocks = SOME a /\
  lookup_block b.bb_label fn.fn_blocks = SOME b /\ can_bypass_jump fn a b /\
  do_merge_jump fn a b lm = SOME (fn',lm') ==> ^collapse_facts fn'
Proof
  BETA_TAC >> strip_tac >>
  `wf_function fn'` by metis_tac[do_merge_jump_wf] >>
  `first_block_no_preds fn'` by metis_tac[do_merge_jump_first_block_no_preds] >>
  drule_all first_repeat_preds_jump_bypass >> strip_tac >> simp[] >>
  rpt strip_tac >>
  `fn_first_repeat_label fn bb.bb_label` by metis_tac[] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all do_merge_jump_phi_origin >>
  disch_then (qx_choose_then `orig` (qx_choose_then `oi` strip_assume_tac)) >>
  `^one_or_two_values oi` by
    (qpat_x_assum `!bb i. MEM bb fn.fn_blocks /\ _ ==> _`
       (qspecl_then [`orig`,`oi`] mp_tac) >> fs[]) >>
  `a.bb_label <> b.bb_label` by metis_tac[can_bypass_jump_labels_distinct] >>
  `^one_or_two_values (update_phi_bypass a.bb_label b.bb_label oi)` by
    (BETA_TAC >> irule (BETA_RULE bypass_first_repeat_values) >> fs[]) >>
  Cases_on `MEM orig.bb_label (bb_succs b)` >> gvs[]
QED

Triviality first_repeat_collapse_values:
  !fn lm vis lbl. ^collapse_facts fn ==> ^collapse_facts (FST (collapse_dfs fn lm vis lbl))
Proof
  BETA_TAC >> ho_match_mp_tac collapse_dfs_preserves_predicate >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >> fs[] >>
      mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`,`fn'` |-> `g`,
        `a` |-> `a`, `b` |-> `b`,`lm` |-> `lm`, `lm'` |-> `lm'`]
        first_repeat_jump_bypass_values)) >>
      impl_tac >- (simp[] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >> strip_tac >> simp[] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >>
  rpt gen_tac >> strip_tac >>
  `a.bb_label = lbl /\ b.bb_label = next` by metis_tac[lookup_block_member_label] >>
  qpat_x_assum `a.bb_label = lbl` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `b.bb_label = next` (SUBST_ALL_TAC o SYM) >>
  fs[] >> mp_tac (BETA_RULE (Q.INST [`fn` |-> `fn`, `a` |-> `a`, `b` |-> `b`,
    `fn'` |-> `fn with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label fn.fn_blocks))
      (bb_succs (merge_blocks a b))`] first_repeat_chain_merge_values)) >>
  impl_tac >- (simp[] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE)) >> strip_tac >> simp[] >> first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE)
QED

Triviality first_repeat_simplify_round_values:
  wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn /\
  fn_first_repeat_phis_non_degenerate fn ==>
  wf_function (FST (simplify_cfg_round_with_labels fn)) /\
  first_block_no_preds (FST (simplify_cfg_round_with_labels fn)) /\
  fn_first_repeat_preds_bounded (FST (simplify_cfg_round_with_labels fn)) /\
  fn_first_repeat_phis_non_degenerate (FST (simplify_cfg_round_with_labels fn))
Proof
  strip_tac >> simp[GSYM simplify_cfg_round_def, simplify_cfg_round_wf,
                  simplify_cfg_round_first_block_no_preds] >>
  Cases_on `fn_entry_label fn` >>
  simp[simplify_cfg_round_def, simplify_cfg_round_with_labels_def] >>
  qabbrev_tac `pruned = remove_unreachable_blocks fn` >>
  qabbrev_tac `ready = fix_all_phis pruned` >>
  `^collapse_facts ready` by
    (`wf_function pruned /\ first_block_no_preds pruned` by
       simp[Abbr `pruned`, remove_unreachable_blocks_wf, remove_unreachable_blocks_first_block_no_preds] >>
     `^at_first_repeat ^one_or_two_values pruned` by
       (simp[Abbr `pruned`] >>
        mp_tac (Q.INST [`P` |-> `^one_or_two_values`, `fn` |-> `fn`]
          first_repeat_prune_values) >> simp[] >> impl_tac
        >- (fs[fn_first_repeat_phis_non_degenerate_def] >> metis_tac[]) >>
        simp[]) >>
     `^at_first_repeat ^two_values ready` by
       (mp_tac (Q.INST [`fn` |-> `pruned`] first_repeat_repair_values) >>
        fs[Abbr `ready`] >> impl_tac
        >- first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) []) >> simp[]) >>
     `fn_first_repeat_preds_bounded ready` by
       (simp[Abbr `ready`, Abbr `pruned`] >>
        metis_tac[first_repeat_preds_fix_phis, first_repeat_preds_remove_unreachable]) >>
     BETA_TAC >>
     fs[fix_all_phis_wf, fix_all_phis_first_block_no_preds, Abbr `ready`] >>
     rpt strip_tac >> disj1_tac >> first_x_assum irule >> simp[] >> qexists_tac `bb` >> simp[]) >>
  Cases_on `collapse_dfs ready [] [] x` >> PairCases_on `r` >> simp[] >>
  `^collapse_facts q` by
    (mp_tac (Q.SPECL [`ready`,`[]`,`[]`,`x`] first_repeat_collapse_values) >> fs[] >> impl_tac
     >- first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE) >>
     simp[]) >>
  qpat_x_assum `^collapse_facts q` (strip_assume_tac o SIMP_RULE (srw_ss()) [] o BETA_RULE) >>
  `!l. MEM l (fn_labels q) ==> ~MEM l (MAP FST r0)` by
    (match_mp_tac (GEN_ALL simplifyCfgStructTheory.collapse_dfs_sources_absent) >>
     goal_assum (drule_at Any) >> fs[wf_function_def]) >>
  qabbrev_tac `closed = if r0 = [] then q else subst_block_labels_fn r0 q` >>
  `wf_function closed /\ fn_first_repeat_preds_bounded closed /\ ^at_first_repeat ^one_or_two_values closed` by
    (Cases_on `r0 = []` >> simp[Abbr `closed`]
     >- first_assum ACCEPT_TAC >>
     rpt conj_tac
     >- simp[subst_block_labels_fn_wf]
     >- metis_tac[first_repeat_preds_subst_absent] >>
     mp_tac (Q.INST [`fn` |-> `q`,`lm` |-> `r0`] first_repeat_subst_values) >>
     fs[] >> impl_tac
     >- first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE) >>
     simp[]) >>
  `^at_first_repeat ^one_or_two_values (remove_unreachable_blocks closed)` by
    (mp_tac (Q.INST [`P` |-> `^one_or_two_values`,`fn` |-> `closed`]
       first_repeat_prune_values) >> fs[] >> impl_tac
     >- first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE) >>
     simp[]) >>
  `^at_first_repeat ^two_values (fix_all_phis (remove_unreachable_blocks closed))` by
    (mp_tac (Q.INST [`fn` |-> `remove_unreachable_blocks closed`] first_repeat_repair_values) >>
     fs[remove_unreachable_blocks_wf] >> impl_tac
     >- first_assum (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o BETA_RULE) >>
     simp[]) >>
  fs[fn_first_repeat_phis_non_degenerate_def] >>
  metis_tac[first_repeat_preds_fix_phis, first_repeat_preds_remove_unreachable, remove_unreachable_blocks_wf]
QED

Triviality first_repeat_simplify_iter_values:
  !n fn. wf_function fn /\ first_block_no_preds fn /\ fn_first_repeat_preds_bounded fn /\
    fn_first_repeat_phis_non_degenerate fn ==>
    fn_first_repeat_preds_bounded (FST (simplify_cfg_iter_with_labels n fn)) /\
    fn_first_repeat_phis_non_degenerate (FST (simplify_cfg_iter_with_labels n fn))
Proof
  Induct >> simp[simplify_cfg_iter_with_labels_def] >> rpt strip_tac >>
  Cases_on `simplify_cfg_round_with_labels fn` >> simp[] >>
  Cases_on `q.fn_blocks = fn.fn_blocks` >> simp[] >>
  Cases_on `simplify_cfg_iter_with_labels n q` >> gvs[] >>
  metis_tac[first_repeat_simplify_round_values, pairTheory.FST]
QED

Theorem simplify_cfg_first_repeat_carry:
  wf_function func /\ fn_inst_wf func /\ first_block_no_preds func /\
  fn_shape_ok_at ShapeO2 func /\ fn_phis_cover_preds func /\
  fn_first_repeat_preds_bounded func /\ fn_first_repeat_phis_non_degenerate func /\
  simplify_cfg_fn_with_labels func = (func',labels) ==>
  fn_first_repeat_preds_bounded func' /\ fn_first_repeat_phis_non_degenerate func'
Proof
  simp[simplify_cfg_fn_with_labels_def] >>
  metis_tac[first_repeat_simplify_iter_values, pairTheory.FST]
QED
