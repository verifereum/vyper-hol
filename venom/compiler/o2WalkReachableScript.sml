Theory o2WalkReachable
Ancestors
  o1ContractMakeSsaPtrOk unitShapeDefs venomInst venomWf cfgWf list

Theorem walk_reachable_from_insts:
  all_reachable fn /\
  (!b i. MEM b fn.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI ==>
         reachable_inst fn b.bb_label i = i) ==>
  reachable_fn fn = fn
Proof
  strip_tac >>
  `FILTER (\bb. fn_reachable fn bb.bb_label) fn.fn_blocks = fn.fn_blocks` by
    fs[all_reachable_def, FILTER_EQ_ID, EVERY_MEM] >>
  simp[reachable_fn_def] >>
  qmatch_goalsub_abbrev_tac `MAP R fn.fn_blocks` >>
  `MAP R fn.fn_blocks = MAP I fn.fn_blocks` suffices_by simp[] >>
  irule MAP_CONG >> simp[Abbr `R`] >> rpt strip_tac >>
  rename1 `MEM b fn.fn_blocks` >>
  `MAP (reachable_inst fn b.bb_label) b.bb_instructions = MAP I b.bb_instructions`
    suffices_by simp[] >>
  irule MAP_CONG >> simp[] >> rpt strip_tac >>
  rename1 `MEM i b.bb_instructions` >>
  Cases_on `i.inst_opcode = PHI` >- metis_tac[] >>
  simp[reachable_inst_def]
QED

Theorem walk_reachable_preserved_phis:
  all_reachable fn /\ wf_ssa fn /\ fn_labels g = fn_labels fn /\
  fn_cfg_edge g = fn_cfg_edge fn /\ fn_entry_label g = fn_entry_label fn /\
  (!b i. MEM b g.fn_blocks /\ MEM i b.bb_instructions /\ i.inst_opcode = PHI ==>
    ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\ MEM i bb.bb_instructions) ==>
  reachable_fn g = g
Proof
  strip_tac >>
  `fn_reachable g = fn_reachable fn` by simp[FUN_EQ_THM, fn_reachable_def] >>
  `reachable_preds g = reachable_preds fn` by
    simp[FUN_EQ_THM, reachable_preds_def, GSYM fn_labels_def] >>
  match_mp_tac walk_reachable_from_insts >> conj_tac
  >- (fs[all_reachable_def, fn_labels_def] >> metis_tac[MEM_MAP]) >>
  rpt strip_tac >>
  `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = b.bb_label /\ MEM i bb.bb_instructions`
    by metis_tac[] >>
  `reachable_inst fn bb.bb_label i = i` by
    (irule mssa_reachable_inst_identity >>
     fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  qpat_x_assum `reachable_inst fn _ i = i` mp_tac >>
  asm_simp_tac bool_ss [reachable_inst_def]
QED
