Theory firstRepeatRevertToAssert
Ancestors
  firstRepeatCarry firstRepeatCfg firstRepeatPhi rtaDefs rtaSupplyProofs
  cfgTransform cfgTransformProps venomExecProps venomInst venomWf
  list rich_list

Triviality rta_insts_keep_phi:
  rta_transform_insts_supply lbl s xs = (ys,s') /\
  MEM i ys /\ i.inst_opcode = PHI ==> MEM i xs
Proof
  strip_tac >> qspec_then `xs` strip_assume_tac SNOC_CASES >>
  gvs[rta_transform_insts_supply_def, SNOC_APPEND, REVERSE_APPEND,
      pairTheory.pair_case_eq] >>
  drule rta_transform_inst_supply_shape >> strip_tac >>
  gvs[MEM_APPEND, EVERY_MEM] >> metis_tac[]
QED

Triviality rta_replace_carry:
  ALL_DISTINCT (fn_labels fn) /\ EVERY bb_well_formed fn.fn_blocks /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  lookup_block pred fn.fn_blocks = SOME bb /\
  rta_transform_insts_supply lbl s bb.bb_instructions = (insts,s') /\
  out = fn with fn_blocks :=
    replace_block pred (bb with bb_instructions := insts) fn.fn_blocks ==>
  ALL_DISTINCT (fn_labels out) /\ EVERY bb_well_formed out.fn_blocks /\
  fn_first_repeat_preds_bounded out /\ fn_first_repeat_phis_non_degenerate out
Proof
  strip_tac >>
  drule lookup_block_label >> strip_tac >>
  drule lookup_block_MEM >> strip_tac >>
  `bb_well_formed bb` by fs[EVERY_MEM] >>
  qspecl_then [`bb`, `lbl`, `s`, `bb with bb_instructions := insts`, `s'`]
    mp_tac (Q.GENL [`bb`, `fn`, `s`, `bb'`, `s'`]
      rta_transform_insts_supply_bb_well_formed) >>
  simp[] >> strip_tac >>
  `fn_labels out = fn_labels fn` by simp[fn_labels_def, fn_labels_replace_block] >>
  fs[fn_labels_def, fn_labels_replace_block] >> conj_tac
  >- (simp[replace_block_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> COND_CASES_TAC >> gvs[EVERY_MEM]) >>
  irule fn_first_repeat_carry >> qexists_tac `fn` >>
  fs[fn_labels_def, fn_labels_replace_block] >>
  simp[replace_block_def, MEM_MAP, PULL_EXISTS, fn_cfg_edge_def] >>
  conj_tac
  >- (rpt strip_tac >> COND_CASES_TAC >> gvs[] >>
      metis_tac[rta_insts_keep_phi]) >>
  rpt strip_tac >> COND_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem revert_to_assert_first_repeat_carry:
  wf_function fn /\
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn /\
  rta_transform_function_supply s fn = (fn',s') ==>
  fn_first_repeat_preds_bounded fn' /\ fn_first_repeat_phis_non_degenerate fn'
Proof
  simp[rta_transform_function_supply_def, pairTheory.pair_case_eq] >>
  strip_tac >> gvs[] >>
  qpat_x_assum `rta_transform_blocks_supply _ _ _ = _` mp_tac >>
  Cases_on `FILTER is_simple_revert_block fn.fn_blocks` >>
  simp[rta_transform_blocks_supply_def, Excl "FOLDL"]
  >- (strip_tac >> gvs[]) >>
  qmatch_goalsub_abbrev_tac `FOLDL outer_fold (fn.fn_blocks,s) reverts` >>
  qabbrev_tac `P = \(blocks,supply:ir_supply). let f = fn with fn_blocks := blocks in
     ALL_DISTINCT (fn_labels f) /\ EVERY bb_well_formed blocks /\
     fn_first_repeat_preds_bounded f /\ fn_first_repeat_phis_non_degenerate f` >>
  `P (fn.fn_blocks,s)` by fs[Abbr `P`, wf_function_def, EVERY_MEM] >>
  `!items acc. P acc ==> P (FOLDL outer_fold acc items)` by
    (Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     PairCases_on `acc` >> simp[Abbr `outer_fold`] >>
     qmatch_goalsub_abbrev_tac `FOLDL apply_pred _ _` >>
     `!ps a. P a ==> P (FOLDL apply_pred a ps)` suffices_by simp[] >>
     Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     PairCases_on `a` >> simp[Abbr `apply_pred`] >>
     CASE_TAC >> simp[] >> pairarg_tac >> simp[] >>
     IF_CASES_TAC >> gvs[Abbr `P`] >>
     rename1 `lookup_block source_label blocks = SOME bb` >>
     rename1 `rta_transform_insts_supply revert_label supply bb.bb_instructions =
       (insts,supply')` >>
     qspecl_then [`fn with fn_blocks := blocks`, `source_label`, `bb`,
         `revert_label`, `supply`, `insts`, `supply'`,
         `fn with fn_blocks :=
           replace_block source_label (bb with bb_instructions := insts) blocks`]
       mp_tac (Q.GENL [`fn`, `pred`, `bb`, `lbl`, `s`, `insts`, `s'`, `out`]
         rta_replace_carry) >>
     simp[]) >>
  strip_tac >>
  `P (bbs,s')` by metis_tac[] >>
  fs[Abbr `P`]
QED
