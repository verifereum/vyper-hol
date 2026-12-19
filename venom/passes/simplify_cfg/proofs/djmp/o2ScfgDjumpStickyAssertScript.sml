Theory o2ScfgDjumpStickyAssert
Ancestors
  o2ScfgDjumpWitnessBranches o2UnitShapeDefs unitShapeDefs stackPlanTypes o2ScfgDjumpStickyFrame o2ScfgDjumpAnchors o2ScfgDjumpInvariantDefs o2ScfgDjumpWitnessClass
  simplifyCfgDefs simplifyCfgStruct simplifyCfgGraphShape simplifyCfgBypassDataflow
  venomWf venomInst venomExecProps cfgTransform list rich_list relation

Triviality mem_front_split:
  MEM i (FRONT xs) ==> ?pre post. xs = pre ++ [i] ++ post /\ post <> []
Proof
  Cases_on `xs = []` >> simp[] >>
  strip_tac >>
  qpat_x_assum `MEM i (FRONT xs)` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
  qexistsl [`l1`,`l2 ++ [LAST xs]`] >>
  `FRONT xs ++ [LAST xs] = xs` by simp[APPEND_FRONT_LAST] >>
  pop_assum (mp_tac o SYM) >> simp[APPEND_ASSOC]
QED

Triviality map_assert_front:
  i.inst_opcode = ASSERT /\ edit i = i /\ xs = pre ++ [i] ++ post /\ post <> [] ==>
  MEM i (FRONT (MAP edit xs))
Proof
  strip_tac >> simp[MAP_APPEND, FRONT_APPEND_NOT_NIL, MAP_EQ_NIL, MEM_APPEND]
QED

Theorem merge_assert_in_front:
  wf_function f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  lookup_block p f.fn_blocks = SOME old /\ i.inst_opcode = ASSERT /\ MEM i (FRONT old.bb_instructions) ==>
  ?out. lookup_block (if p = b.bb_label then a.bb_label else p) g.fn_blocks = SOME out /\
        MEM i (FRONT out.bb_instructions)
Proof
  strip_tac >> `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  drule mem_front_split >> disch_then (qx_choose_then `pre` (qx_choose_then `post` strip_assume_tac)) >>
  Cases_on `p = b.bb_label`
  >- (`old = b` by metis_tac[optionTheory.SOME_11] >>
      drule_all merge_lookup_combined >>
      disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
      qexists_tac `out` >> gvs[FRONT_APPEND_NOT_NIL, MAP_EQ_NIL, MEM_APPEND, APPEND_eq_NIL]) >>
  Cases_on `p = a.bb_label`
  >- (`old = a` by metis_tac[optionTheory.SOME_11] >>
      drule_all merge_lookup_combined >>
      disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
      `b.bb_instructions <> []` by metis_tac[wf_function_def, bb_well_formed_def] >>
      qexists_tac `out` >> gvs[MAP_APPEND, FRONT_APPEND_NOT_NIL, MAP_EQ_NIL, MEM_APPEND, MEM_MAP] >>
      metis_tac[]) >>
  drule_all merge_lookup_unmerged >>
  disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
  qexists_tac `out` >> gvs[FRONT_APPEND_NOT_NIL, MAP_EQ_NIL, MEM_APPEND, APPEND_eq_NIL]
QED

Theorem bypass_assert_in_front:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block p f.fn_blocks = SOME old /\ p <> b.bb_label /\
  i.inst_opcode = ASSERT /\ MEM i (FRONT old.bb_instructions) ==>
  ?out. lookup_block p g.fn_blocks = SOME out /\ MEM i (FRONT out.bb_instructions)
Proof
  strip_tac >> `wf_function g` by metis_tac[do_merge_jump_wf] >>
  drule_all bypass_retained_lookup >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  drule_all bypass_lookup_block_map >>
  disch_then (qx_choose_then `target` (qx_choose_then `edit` strip_assume_tac)) >>
  qexists_tac `out` >> simp[] >>
  drule mem_front_split >> strip_tac >>
  irule map_assert_front >> metis_tac[]
QED


Theorem merge_jnz_stays_last:
  wf_function f /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  lookup_block p f.fn_blocks = SOME old /\ old.bb_instructions <> [] /\
  (LAST old.bb_instructions).inst_opcode = JNZ /\
  (LAST old.bb_instructions).inst_operands = [c; Label t; Label e] /\ t <> e ==>
  ?out. lookup_block (if p = b.bb_label then a.bb_label else p) g.fn_blocks = SOME out /\
        out.bb_instructions <> [] /\ LAST out.bb_instructions = LAST old.bb_instructions
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `p <> a.bb_label` by
    (strip_tac >> `old = a` by metis_tac[optionTheory.SOME_11] >>
     `MEM t (bb_succs a) /\ MEM e (bb_succs a)` by
       (Cases_on `a.bb_instructions` >> gvs[bb_succs_def, get_successors_mem_label, is_terminator_def]) >>
     gvs[can_merge_blocks_def]) >>
  Cases_on `p = b.bb_label`
  >- (`old = b` by metis_tac[optionTheory.SOME_11] >>
      drule_all merge_lookup_combined >>
      disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
      qexists_tac `out` >> gvs[MAP_EQ_NIL, APPEND_eq_NIL, LAST_MAP, LAST_APPEND_NOT_NIL]) >>
  drule_all merge_lookup_unmerged >>
  disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
  qexists_tac `out` >> gvs[MAP_EQ_NIL, LAST_MAP]
QED

Triviality bypass_jnz_at_retained_label:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block p f.fn_blocks = SOME old /\ p <> b.bb_label /\ old.bb_instructions <> [] /\
  (LAST old.bb_instructions).inst_opcode = JNZ ==>
  ?out target. lookup_block p g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\
    bb_succs b = [target] /\
    LAST out.bb_instructions =
      if p = a.bb_label then canon_jnz_inst (subst_label_inst b.bb_label target (LAST old.bb_instructions))
      else LAST old.bb_instructions
Proof
  strip_tac >> `wf_function g` by metis_tac[do_merge_jump_wf] >>
  drule_all bypass_retained_lookup >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  drule_all bypass_lookup_block_map >>
  disch_then (qx_choose_then `target` (qx_choose_then `edit` strip_assume_tac)) >>
  qexistsl [`out`,`target`] >> simp[MAP_EQ_NIL, LAST_MAP]
QED


Theorem bypass_sticky_jnz:
  wf_function f /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  do_merge_jump f a b lm = SOME (g,lm') /\
  lookup_block p f.fn_blocks = SOME old /\ p <> b.bb_label /\ old.bb_instructions <> [] /\
  (LAST old.bb_instructions).inst_opcode = JNZ /\
  (LAST old.bb_instructions).inst_operands = [c; Label t; Label e] /\
  o2_label_positions_ok (LAST old.bb_instructions) /\ b.bb_label NOTIN P /\
  (!x. RTC (fn_succ f) t x ==> ~reach_avoiding f P e x) ==>
  ?out target. lookup_block p g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\
    bb_succs b = [target] /\ (LAST out.bb_instructions).inst_opcode = JNZ /\
    (LAST out.bb_instructions).inst_operands =
      [c; Label (if p = a.bb_label /\ t = b.bb_label then target else t);
          Label (if p = a.bb_label /\ e = b.bb_label then target else e)]
Proof
  strip_tac >>
  `~is_label_operand c /\ t <> e` by
    (qpat_x_assum `o2_label_positions_ok (LAST old.bb_instructions)` mp_tac >>
     asm_rewrite_tac[o2_label_positions_ok_def] >> simp[label_positions_ok_def]) >>
  drule_all bypass_jnz_at_retained_label >>
  disch_then (qx_choose_then `out` (qx_choose_then `target` strip_assume_tac)) >>
  `fn_succ f b.bb_label target` by simp[fn_succ_def] >>
  ` (if t = b.bb_label then target else t) <> (if e = b.bb_label then target else e)` by
    (irule bypass_sticky_s2_targets_distinct >> metis_tac[]) >>
  qexistsl [`out`,`target`] >> simp[] >>
  Cases_on `p = a.bb_label` >> Cases_on `c` >>
  gvs[is_label_operand_def, subst_label_inst_def, subst_label_op_def, canon_jnz_inst_def] >>
  Cases_on `t = b.bb_label` >> Cases_on `e = b.bb_label` >> gvs[]
QED
