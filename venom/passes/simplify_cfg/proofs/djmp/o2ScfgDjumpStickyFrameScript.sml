Theory o2ScfgDjumpStickyFrame
Ancestors
  o2ScfgDjumpAnchors o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessClass o2ScfgDjumpWitnessSteps
  simplifyCfgDefs simplifyCfgStruct simplifyCfgBypassDataflow simplifyCfgChainDataflow
  simplifyCfgGraphShape simplifyCfgWfssa simplifyCfgLabelProps simplifyCfgShape
  cfgTransformProps passSimulationProps venomWf venomInst venomState venomExecProps cfgTransform
  o2UnitShapeDefs unitShapeDefs stackPlanTypes list rich_list pred_set

Triviality same_last_successors:
  out.bb_instructions <> [] /\ old.bb_instructions <> [] /\
  LAST out.bb_instructions = LAST old.bb_instructions ==>
  bb_succs out = bb_succs old
Proof
  Cases_on `out.bb_instructions` >> Cases_on `old.bb_instructions` >>
  simp[bb_succs_def]
QED

Theorem merge_lookup_combined:
  wf_function f /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ can_merge_blocks f a b /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) ==>
  ?out edit. lookup_block a.bb_label g.fn_blocks = SOME out /\
    out.bb_instructions = MAP edit (FRONT a.bb_instructions ++ b.bb_instructions) /\
    (!i. i.inst_opcode <> PHI ==> edit i = i) /\
    (!i. (edit i).inst_opcode = i.inst_opcode)
Proof
  strip_tac >>
  `a.bb_label <> b.bb_label` by metis_tac[can_merge_blocks_distinct] >>
  qabbrev_tac `mid_blocks = replace_block a.bb_label (merge_blocks a b)
                           (remove_block b.bb_label f.fn_blocks)` >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) mid_blocks)` by
    (simp[Abbr `mid_blocks`] >> irule chain_merge_base_labels >> fs[wf_function_def]) >>
  `lookup_block a.bb_label mid_blocks = SOME (merge_blocks a b)` by
    (simp[Abbr `mid_blocks`] >> irule lookup_block_replace_eq >>
     simp[merge_blocks_def, lookup_block_remove_neq] >> metis_tac[can_merge_blocks_distinct]) >>
  qabbrev_tac `retag = \i. if i.inst_opcode = PHI then subst_label_inst b.bb_label a.bb_label i else i` >>
  qabbrev_tac `map_block = \bb. if MEM bb.bb_label (bb_succs (merge_blocks a b)) then
                      bb with bb_instructions := MAP retag bb.bb_instructions else bb` >>
  `!bb. (map_block bb).bb_label = bb.bb_label` by rw[Abbr `map_block`] >>
  `g.fn_blocks = MAP map_block mid_blocks` by
    simp[Abbr `retag`, Abbr `map_block`, update_succ_phi_labels_exact] >>
  qexists_tac `map_block (merge_blocks a b)` >> simp[lookup_block_map] >>
  Cases_on `MEM a.bb_label (bb_succs (merge_blocks a b))`
  >- (qexists_tac `retag` >> rw[Abbr `map_block`, Abbr `retag`, subst_label_inst_def, merge_blocks_def] >> gvs[merge_blocks_def]) >>
  qexists_tac `I` >> gvs[Abbr `map_block`, combinTheory.I_DEF, merge_blocks_def]
QED

Theorem bypass_retained_lookup:
  wf_function f /\ wf_function g /\ do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block p f.fn_blocks = SOME old /\ p <> b.bb_label ==>
  ?out. lookup_block p g.fn_blocks = SOME out
Proof
  strip_tac >>
  `MEM p (fn_labels f)` by metis_tac[fn_labels_def, MEM_MAP, lookup_block_member_label] >>
  `MEM p (fn_labels g)` by (drule do_merge_jump_labels >> simp[MEM_FILTER]) >>
  fs[fn_labels_def, MEM_MAP] >>
  rename1 `MEM out g.fn_blocks` >> qexists_tac `out` >> irule MEM_lookup_block >>
  fs[wf_function_def, fn_labels_def]
QED

Triviality sticky_s1:
  lookup_block p g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\ bb_succs out = [] ==>
  djmp_sticky local g P p
Proof
  rw[djmp_sticky_def] >> qexists_tac `out` >> simp[]
QED

Theorem merge_sticky_s1:
  wf_function f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  lookup_block p f.fn_blocks = SOME old /\ old.bb_instructions <> [] /\ bb_succs old = [] ==>
  djmp_sticky local g (IMAGE (\l. if l = b.bb_label then a.bb_label else l) P)
    (if p = b.bb_label then a.bb_label else p)
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ MEM old f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  `is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `p <> a.bb_label` by
    (strip_tac >> `old = a` by metis_tac[optionTheory.SOME_11] >> gvs[can_merge_blocks_def]) >>
  Cases_on `p = b.bb_label` >> asm_rewrite_tac[]
  >- (`old = b` by metis_tac[optionTheory.SOME_11] >>
      drule_all merge_lookup_combined >>
      disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
      `LAST out.bb_instructions = LAST b.bb_instructions` by
        (gvs[LAST_MAP, LAST_APPEND_NOT_NIL] >> metis_tac[is_terminator_not_phi]) >>
      `out.bb_instructions <> []` by fs[MAP_EQ_NIL, APPEND_eq_NIL] >>
      metis_tac[same_last_successors, sticky_s1]) >>
  drule_all merge_lookup_unmerged >>
  disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
  `LAST out.bb_instructions = LAST old.bb_instructions` by
    (fs[LAST_MAP] >> metis_tac[is_terminator_not_phi]) >>
  `out.bb_instructions <> []` by fs[MAP_EQ_NIL] >>
  metis_tac[same_last_successors, sticky_s1]
QED

Theorem bypass_sticky_s1:
  wf_function f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block p f.fn_blocks = SOME old /\ old.bb_instructions <> [] /\ bb_succs old = [] ==>
  djmp_sticky local g P p
Proof
  strip_tac >>
  `p <> a.bb_label /\ p <> b.bb_label` by
    (fs[can_bypass_jump_def, num_succs_def] >> rpt strip_tac >>
     gvs[]) >>
  `MEM old f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `wf_function g` by metis_tac[do_merge_jump_wf] >>
  drule_all bypass_retained_lookup >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  drule_all bypass_lookup_block_map >>
  disch_then (qx_choose_then `target` (qx_choose_then `edit` strip_assume_tac)) >>
  `LAST out.bb_instructions = LAST old.bb_instructions` by
    (fs[LAST_MAP] >> metis_tac[is_terminator_not_phi]) >>
  `out.bb_instructions <> []` by fs[MAP_EQ_NIL] >>
  metis_tac[same_last_successors, sticky_s1]
QED
