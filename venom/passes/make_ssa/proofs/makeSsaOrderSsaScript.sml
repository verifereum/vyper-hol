Theory makeSsaOrderSsa
Ancestors
  makeSsaDefs makeSsaOrder makeSsaPresortShape makeSsaCurrentCfg
  dftSsaPreserve dftScheduleOrder dftCorrectness simplifyCfgDataflow
  venomWf venomInst list sorting arithmetic

Theorem make_ssa_order_def_before_use[local]:
  bb_well_formed bb /\ inst_wf u /\ u.inst_opcode <> PHI /\
  MEM (Var v) u.inst_operands /\ id_before bb.bb_instructions d u ==>
  id_before (make_ssa_order_block bb).bb_instructions d u
Proof
  strip_tac >>
  `~is_pseudo u.inst_opcode` by
    (Cases_on `u.inst_opcode` >>
     gvs[is_pseudo_def, inst_wf_def]) >>
  `~is_terminator d.inst_opcode` by
    (qpat_x_assum `id_before _ _ _`
       (strip_assume_tac o REWRITE_RULE [id_before_def]) >>
     gvs[bb_well_formed_def] >> rpt strip_tac >>
     qpat_x_assum `!i. _ /\ is_terminator _ ==> _` (qspec_then `i` mp_tac) >>
     simp[arithmeticTheory.LESS_TRANS] >> decide_tac) >>
  drule id_before_mem >> strip_tac >>
  simp[make_ssa_order_block_def, id_before_append, MEM_FILTER] >>
  Cases_on `is_pseudo d.inst_opcode` >>
  Cases_on `is_terminator u.inst_opcode` >> gvs[] >>
  `id_before
     (FILTER (\i. ~is_pseudo i.inst_opcode /\ ~is_terminator i.inst_opcode)
       bb.bb_instructions) d u` by
    (irule dftSsaPreserveTheory.id_before_filter >> simp[]) >>
  simp[]
QED

Theorem make_ssa_order_dominates[local]:
  EVERY bb_well_formed fn.fn_blocks ==>
  fn_dominates (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks) =
  fn_dominates fn
Proof
  strip_tac >>
  qabbrev_tac `sorted = fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks` >>
  `fn_cfg_edge sorted = fn_cfg_edge fn /\ fn_entry_label sorted = fn_entry_label fn` by
    (irule succs_map_cfg_edge >> simp[Abbr `sorted`, make_ssa_order_succs_map]) >>
  `!path. is_fn_path sorted path <=> is_fn_path fn path` by
    metis_tac[is_fn_path_edge_mono] >>
  simp[FUN_EQ_THM, fn_dominates_def, fn_reachable_def]
QED

Theorem make_ssa_order_inst_mem[local]:
  MEM i (make_ssa_order_block bb).bb_instructions <=>
  MEM i bb.bb_instructions
Proof
  simp[make_ssa_order_block_def, MEM_FILTER] >> metis_tac[]
QED

Theorem make_ssa_order_available[local]:
  EVERY bb_well_formed fn.fn_blocks /\ ALL_DISTINCT (fn_labels fn) /\
  MEM bb fn.fn_blocks /\ def_available_at fn bb use_at v /\
  (case use_at of NONE => T
   | SOME u => inst_wf u /\ u.inst_opcode <> PHI /\ MEM (Var v) u.inst_operands) ==>
  def_available_at (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks)
    (make_ssa_order_block bb) use_at v
Proof
  simp[def_available_at_def, GSYM id_before_def] >> strip_tac >>
  qexistsl_tac [`make_ssa_order_block def_bb`, `def_inst`] >>
  drule make_ssa_order_dominates >> strip_tac >>
  simp[make_ssa_order_block_label, make_ssa_order_inst_mem, MEM_MAP] >>
  conj_tac >- metis_tac[] >>
  strip_tac >>
  `def_bb.bb_label = bb.bb_label` by
    metis_tac[make_ssa_order_block_label] >>
  `def_bb = bb` by
    (fs[fn_labels_def] >> metis_tac[dftCorrectnessTheory.all_distinct_map_mem_inj]) >>
  gvs[] >> Cases_on `use_at` >> gvs[] >>
  irule make_ssa_order_def_before_use >>
  fs[EVERY_MEM] >> metis_tac[]
QED

Theorem make_ssa_order_wf_ssa:
  EVERY bb_well_formed fn.fn_blocks /\ ALL_DISTINCT (fn_labels fn) /\
  wf_ssa fn /\ fn_inst_wf fn ==>
  wf_ssa (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks)
Proof
  simp[wf_ssa_def] >> strip_tac >>
  simp[make_ssa_order_ssa_form] >>
  `fn_cfg_edge (fn with fn_blocks := MAP make_ssa_order_block fn.fn_blocks) =
    fn_cfg_edge fn` by
    (irule (cj 1 succs_map_cfg_edge) >> simp[make_ssa_order_succs_map]) >>
  simp[def_dominates_uses_def, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  gvs[make_ssa_order_inst_mem] >>
  qpat_x_assum `def_dominates_uses fn`
    (strip_assume_tac o REWRITE_RULE [def_dominates_uses_def]) >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `inst.inst_opcode = PHI`
  >- (gvs[phi_edge_uses_wf_def, make_ssa_order_block_label, MEM_MAP, PULL_EXISTS] >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >>
      qexistsl_tac [`pred_bb`, `(pred,v)`] >>
      simp[make_ssa_order_block_label] >>
      irule make_ssa_order_available >> simp[]) >>
  gvs[] >> rpt strip_tac >>
  irule make_ssa_order_available >>
  gvs[fn_inst_wf_def] >> metis_tac[]
QED
