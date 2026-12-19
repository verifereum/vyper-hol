Theory o2ScfgDjumpRoundShape
Ancestors
  o2ScfgDjumpPhiFixups o2ScfgDjumpBypassShape simplifyCfgReferences
  simplifyCfgInvariant simplifyCfgWfssa simplifyCfgLabelProps simplifyCfgStruct
  simplifyCfgDefs simplifyCfgShape cfgTransform venomWf venomInst
  o2UnitShapeDefs unitShapeDefs stackPlanTypes list

Theorem chain_merge_o2_label_positions_ok:
  EVERY o2_label_positions_ok (fn_insts f) /\ MEM a f.fn_blocks /\ MEM b f.fn_blocks /\
  g = (f with fn_blocks := update_succ_phi_labels b.bb_label a.bb_label
    (replace_block a.bb_label (merge_blocks a b) (remove_block b.bb_label f.fn_blocks))
    (bb_succs (merge_blocks a b))) ==>
  EVERY o2_label_positions_ok (fn_insts g)
Proof
  strip_tac >>
  `EVERY (\bb. EVERY o2_label_positions_ok bb.bb_instructions) f.fn_blocks` by
    (fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
  `EVERY (\bb. EVERY o2_label_positions_ok bb.bb_instructions) g.fn_blocks` by
    (gvs[] >> irule chain_merge_every_inst >> simp[] >> rpt strip_tac >>
     irule phi_o2_label_positions_ok >> simp[subst_label_inst_def]) >>
  fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]
QED

Theorem collapse_dfs_o2_label_positions_ok:
  !f lm vis lbl. EVERY o2_label_positions_ok (fn_insts f) ==>
    EVERY o2_label_positions_ok (fn_insts (FST (collapse_dfs f lm vis lbl)))
Proof
  ho_match_mp_tac collapse_dfs_preserves_predicate >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (irule do_merge_jump_o2_label_positions_ok >>
      metis_tac[lookup_block_member_label]) >>
  irule chain_merge_o2_label_positions_ok >>
  metis_tac[lookup_block_member_label]
QED

Triviality fix_phi_inst_o2_label_positions:
  inst_wf inst /\ o2_label_positions_ok inst ==>
  o2_label_positions_ok (fix_phi_inst ps inst)
Proof
  Cases_on `inst.inst_opcode = PHI` >-
    (strip_tac >>
     `label_positions_ok inst` by simp[label_positions_ok_def] >>
     `label_positions_ok (fix_phi_inst ps inst)` by
       metis_tac[fix_phi_inst_label_positions] >>
     `(fix_phi_inst ps inst).inst_opcode = NOP \/
      (fix_phi_inst ps inst).inst_opcode = ASSIGN \/
      (fix_phi_inst ps inst).inst_opcode = PHI` by
       (Cases_on `(fix_phi_inst ps inst).inst_opcode = NOP` >> simp[] >>
        Cases_on `(fix_phi_inst ps inst).inst_opcode = ASSIGN` >> simp[] >>
        metis_tac[fix_phi_inst_opcode_source]) >>
     pop_assum strip_assume_tac >> fs[o2_label_positions_ok_def]) >>
  simp[fix_phi_inst_def]
QED

Theorem fix_all_phis_o2_label_positions_ok:
  fn_inst_wf f /\ EVERY o2_label_positions_ok (fn_insts f) ==>
  EVERY o2_label_positions_ok (fn_insts (fix_all_phis f))
Proof
  simp[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem, fix_all_phis_def,
       MEM_MAP, PULL_EXISTS, fix_phis_in_block_mem] >> rpt strip_tac >> gvs[] >>
  irule fix_phi_inst_o2_label_positions >>
  fs[fn_inst_wf_def] >> metis_tac[]
QED

Theorem remove_unreachable_blocks_o2_label_positions_ok:
  EVERY o2_label_positions_ok (fn_insts f) ==>
  EVERY o2_label_positions_ok (fn_insts (remove_unreachable_blocks f))
Proof
  simp[EVERY_MEM] >> strip_tac >>
  ho_match_mp_tac (GEN_ALL remove_unreachable_blocks_inst_property) >> simp[]
QED
