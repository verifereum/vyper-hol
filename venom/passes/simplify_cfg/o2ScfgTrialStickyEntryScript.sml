Theory o2ScfgTrialStickyEntry
Ancestors
  o2ScfgTrialStickyFrame o2ScfgTrialAnchors o2ScfgTrialWitnessSteps o2ScfgTrialWitnessClass
  o2ScfgTrialWitness simplifyCfgDefs simplifyCfgStruct simplifyCfgGraphShape simplifyCfgWfssa
  simplifyCfgBypassDataflow simplifyCfgChainDataflow venomWf venomInst venomState venomExecProps venomExecProofs rich_list
  simplifyCfgLabelProps o2UnitShapeDefs unitShapeDefs stackPlanTypes cfgTransform list pred_set

Triviality s4_jnz_successors:
  bb.bb_instructions <> [] /\
  (LAST bb.bb_instructions).inst_opcode = JNZ /\
  (LAST bb.bb_instructions).inst_operands = [op; Label d; Label p] /\
  o2_label_positions_ok (LAST bb.bb_instructions) ==>
  bb_succs bb = [p;d] /\ d <> p
Proof
  strip_tac >>
  `~is_label_operand op /\ d <> p` by
    (qpat_x_assum `o2_label_positions_ok (LAST bb.bb_instructions)` mp_tac >>
     asm_rewrite_tac[o2_label_positions_ok_def] >> simp[label_positions_ok_def]) >>
  Cases_on `bb.bb_instructions` >> Cases_on `op` >>
  gvs[bb_succs_def, get_successors_def, is_label_operand_def, is_terminator_def, get_label_def, nub_def]
QED

Triviality s4_result:
  d <> p /\ djmp_lists g d p /\ fn_entry_label g = SOME e /\
  lookup_block e g.fn_blocks = SOME ebb /\ ebb.bb_instructions <> [] /\
  (LAST ebb.bb_instructions).inst_opcode = JNZ /\
  (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label p] /\
  cds_check local g op /\ lookup_block p g.fn_blocks = SOME out /\ out.bb_instructions <> [] ==>
  djmp_sticky local g P p
Proof
  simp[djmp_sticky_def] >> metis_tac[]
QED

Triviality djmp_lists_same_last:
  djmp_lists f d p /\ lookup_block d f.fn_blocks = SOME old /\
  lookup_block d g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\
  LAST out.bb_instructions = LAST old.bb_instructions ==>
  djmp_lists g d p
Proof
  gvs[djmp_lists_def] >> metis_tac[optionTheory.SOME_11]
QED

Triviality merge_unmerged_same_last:
  wf_function f /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  lookup_block l f.fn_blocks = SOME old /\ old.bb_instructions <> [] /\
  l <> a.bb_label /\ l <> b.bb_label ==>
  ?out. lookup_block l g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\
         LAST out.bb_instructions = LAST old.bb_instructions
Proof
  strip_tac >> drule_all merge_lookup_unmerged >>
  disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
  `is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[lookup_block_member_label, wf_function_def, bb_well_formed_def] >>
  qexists_tac `out` >> asm_rewrite_tac[] >>
  simp[MAP_EQ_NIL, LAST_MAP] >> metis_tac[is_terminator_not_phi]
QED

Theorem merge_sticky_s4:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\ EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_merge_blocks f a b /\
  g = f with fn_blocks :=
    update_succ_phi_labels b.bb_label a.bb_label
      (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
      (bb_succs (merge_blocks a b)) /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  lookup_block p f.fn_blocks = SOME old /\ old.bb_instructions <> [] /\
  d <> p /\ djmp_lists f d p /\ fn_entry_label f = SOME e /\
  lookup_block e f.fn_blocks = SOME ebb /\ ebb.bb_instructions <> [] /\
  (LAST ebb.bb_instructions).inst_opcode = JNZ /\
  (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label p] /\
  cds_check local f op ==>
  djmp_sticky local g P' (if p = b.bb_label then a.bb_label else p)
Proof
  strip_tac >>
  `MEM a f.fn_blocks /\ MEM b f.fn_blocks /\ MEM ebb f.fn_blocks` by
    metis_tac[lookup_block_member_label] >>
  drule djmp_lists_successor >> disch_then (qx_choose_then `table` strip_assume_tac) >>
  `2 <= LENGTH (bb_succs table)` by res_tac >>
  `p <> b.bb_label` by
    (strip_tac >> `table = a` by (irule can_merge_blocks_unique_pred >> qexistsl [`b`, `f`] >> gvs[]) >>
     gvs[can_merge_blocks_def]) >>
  `o2_label_positions_ok (LAST ebb.bb_instructions)` by
    (fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[LAST_MEM]) >>
  `bb_succs ebb = [p;d]` by metis_tac[s4_jnz_successors] >>
  `e <> a.bb_label` by
    (strip_tac >> `ebb = a` by metis_tac[optionTheory.SOME_11] >> gvs[can_merge_blocks_def]) >>
  `e <> b.bb_label /\ d <> b.bb_label` by
    (conj_tac
     >- (Cases_on `f.fn_blocks` >> fs[fn_entry_label_def, entry_block_def] >>
         metis_tac[can_merge_blocks_not_entry, NOT_CONS_NIL, HD]) >>
     strip_tac >> `ebb = a` by
       (irule can_merge_blocks_unique_pred >> qexistsl [`b`, `f`] >> gvs[]) >>
     metis_tac[optionTheory.SOME_11, lookup_block_member_label]) >>
  `lookup_block d f.fn_blocks = SOME table /\ table.bb_instructions <> []` by
    fs[is_djmp_block_def] >>
  `d <> a.bb_label` by
    (strip_tac >> `table = a` by metis_tac[optionTheory.SOME_11] >>
     res_tac >> gvs[can_merge_blocks_def]) >>
  `djmp_lists g d p` by
    (drule_all merge_unmerged_same_last >> metis_tac[djmp_lists_same_last]) >>
  `?ent. lookup_block e g.fn_blocks = SOME ent /\ ent.bb_instructions <> [] /\
         LAST ent.bb_instructions = LAST ebb.bb_instructions` by
    (irule merge_unmerged_same_last >> metis_tac[]) >>
  `?out. lookup_block p g.fn_blocks = SOME out /\ out.bb_instructions <> []` by
    (Cases_on `p = a.bb_label`
     >- (drule_all merge_lookup_combined >>
         disch_then (qx_choose_then `out` (qx_choose_then `edit` strip_assume_tac)) >>
         `b.bb_instructions <> []` by metis_tac[wf_function_def, bb_well_formed_def] >>
         qexists_tac `out` >> gvs[MAP_EQ_NIL, APPEND_eq_NIL]) >>
     metis_tac[merge_unmerged_same_last]) >>
  `fn_entry_label g = SOME e` by metis_tac[chain_merge_entry] >>
  `cds_check local g op` by
    (mp_tac (Q.INST [`f` |-> `f`, `g` |-> `g`, `local` |-> `local`] cds_check_transport) >>
     impl_tac
     >- (conj_tac >> rpt strip_tac
         >- (irule merge_nonphi_definition >> metis_tac[]) >>
         irule merge_cds_local >> simp[is_terminator_def] >> metis_tac[]) >>
     metis_tac[]) >>
  asm_rewrite_tac[] >> irule s4_result >> metis_tac[]
QED


Triviality bypass_unmodified_last:
  wf_function f /\ wf_function g /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
  do_merge_jump f a b lm = SOME (g,lm') /\ lookup_block l f.fn_blocks = SOME old /\
  old.bb_instructions <> [] /\ l <> a.bb_label /\ l <> b.bb_label ==>
  ?out. lookup_block l g.fn_blocks = SOME out /\ out.bb_instructions <> [] /\
         LAST out.bb_instructions = LAST old.bb_instructions
Proof
  strip_tac >>
  drule_all bypass_retained_lookup >> disch_then (qx_choose_then `out` strip_assume_tac) >>
  drule_all bypass_lookup_block_map >>
  disch_then (qx_choose_then `target` (qx_choose_then `edit` strip_assume_tac)) >>
  `is_terminator (LAST old.bb_instructions).inst_opcode` by
    metis_tac[lookup_block_member_label, wf_function_def, bb_well_formed_def] >>
  qexists_tac `out` >> simp[MAP_EQ_NIL, LAST_MAP] >> metis_tac[is_terminator_not_phi]
QED

Theorem bypass_sticky_s4:
  wf_function f /\ fn_inst_wf f /\ first_block_no_preds f /\
  EVERY o2_label_positions_ok (fn_insts f) /\
  lookup_block a.bb_label f.fn_blocks = SOME a /\
  lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
  ~is_djmp_block f a.bb_label a /\ do_merge_jump f a b lm = SOME (g,lm') /\
  (!d bb. is_djmp_block f d bb ==> 2 <= LENGTH (bb_succs bb)) /\
  b.bb_label NOTIN P /\ p IN P /\
  lookup_block p f.fn_blocks = SOME old /\ old.bb_instructions <> [] /\
  d <> p /\ djmp_lists f d p /\ fn_entry_label f = SOME e /\
  lookup_block e f.fn_blocks = SOME ebb /\ ebb.bb_instructions <> [] /\
  (LAST ebb.bb_instructions).inst_opcode = JNZ /\
  (LAST ebb.bb_instructions).inst_operands = [op; Label d; Label p] /\
  cds_check local f op ==>
  djmp_sticky local g P p
Proof
  strip_tac >>
  `p <> b.bb_label` by metis_tac[] >>
  `MEM ebb f.fn_blocks` by metis_tac[lookup_block_member_label] >>
  `wf_function g /\ fn_entry_label g = SOME e` by metis_tac[do_merge_jump_wf, do_merge_jump_entry] >>
  drule djmp_lists_successor >> disch_then (qx_choose_then `table` strip_assume_tac) >>
  `2 <= LENGTH (bb_succs table)` by res_tac >>
  `lookup_block d f.fn_blocks = SOME table /\ table.bb_instructions <> []` by
    fs[is_djmp_block_def] >>
  `d <> a.bb_label /\ d <> b.bb_label` by
    (conj_tac >> strip_tac
     >- (`table = a` by metis_tac[optionTheory.SOME_11] >> gvs[]) >>
     `table = b` by metis_tac[optionTheory.SOME_11] >> gvs[can_bypass_jump_def, num_succs_def]) >>
  `o2_label_positions_ok (LAST ebb.bb_instructions)` by
    (fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[LAST_MEM]) >>
  `bb_succs ebb = [p;d]` by metis_tac[s4_jnz_successors] >>
  `e <> a.bb_label /\ e <> b.bb_label` by
    (conj_tac >> strip_tac
     >- (`ebb = a` by metis_tac[optionTheory.SOME_11] >> gvs[can_bypass_jump_def]) >>
     `ebb = b` by metis_tac[optionTheory.SOME_11] >> gvs[can_bypass_jump_def, num_succs_def]) >>
  `djmp_lists g d p` by
    (drule_all bypass_unmodified_last >> metis_tac[djmp_lists_same_last]) >>
  `?ent. lookup_block e g.fn_blocks = SOME ent /\ ent.bb_instructions <> [] /\
         LAST ent.bb_instructions = LAST ebb.bb_instructions` by
    (irule bypass_unmodified_last >> metis_tac[]) >>
  `?out. lookup_block p g.fn_blocks = SOME out /\ out.bb_instructions <> []` by
    (`?out. lookup_block p g.fn_blocks = SOME out` by metis_tac[bypass_retained_lookup] >>
     qexists_tac `out` >> simp[] >>
     mp_tac (Q.INST [`e` |-> `p`, `ebb` |-> `old`] bypass_lookup_block_map) >>
     asm_rewrite_tac[] >> rw[MAP_EQ_NIL] >> fs[MAP_EQ_NIL]) >>
  `!op. cds_check local f op ==> cds_check local g op` by
    (mp_tac cds_check_transport >> simp[] >>
     disch_then match_mp_tac >> conj_tac >> rpt strip_tac
     >- (irule bypass_nonphi_definition >> metis_tac[]) >>
     irule bypass_cds_local >> metis_tac[]) >>
  irule s4_result >> metis_tac[]
QED
