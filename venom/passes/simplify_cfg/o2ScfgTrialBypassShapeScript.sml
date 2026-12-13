Theory o2ScfgTrialBypassShape
Ancestors
  o2UnitShapeDefs simplifyCfgDefs simplifyCfgWfssa simplifyCfgShape simplifyCfgStruct
  unitShapeDefs cfgTransform venomInst stackPlanTypes simplifyCfgLabelProps list

Triviality terminator_label_positions_non_djmp:
  is_terminator inst.inst_opcode /\ inst.inst_opcode <> DJMP ==>
  (o2_label_positions_ok inst <=> label_positions_ok inst)
Proof
  Cases_on `inst.inst_opcode` >> simp[is_terminator_def,
    o2_label_positions_ok_def]
QED

Triviality bypass_source_o2_label_positions_ok:
  o2_label_positions_ok inst ==>
  o2_label_positions_ok (if ~is_terminator inst.inst_opcode then inst
    else canon_jnz_inst (subst_label_inst old new inst))
Proof
  strip_tac >> IF_CASES_TAC >- simp[] >>
  Cases_on `inst.inst_opcode = DJMP`
  >- (`canon_jnz_inst (subst_label_inst old new inst) =
        subst_label_inst old new inst` by
        (spose_not_then (mp_tac o MATCH_MP canon_jnz_inst_changed) >>
         simp[subst_label_inst_def]) >>
      asm_rewrite_tac[] >>
      Cases_on `inst.inst_operands` >>
      gvs[o2_label_positions_ok_def, subst_label_inst_def,
          EVERY_MAP, subst_label_op_is_label, MAP_EQ_NIL, ETA_AX]) >>
  `label_positions_ok inst` by metis_tac[terminator_label_positions_non_djmp] >>
  `label_positions_ok (canon_jnz_inst (subst_label_inst old new inst))` by
    (drule bypass_source_label_positions_ok >>
     disch_then (qspecl_then [`old`, `new`] mp_tac) >> simp[]) >>
  `is_terminator (canon_jnz_inst (subst_label_inst old new inst)).inst_opcode /\
   (canon_jnz_inst (subst_label_inst old new inst)).inst_opcode <> DJMP` by
    (Cases_on `(canon_jnz_inst (subst_label_inst old new inst)).inst_opcode = JMP`
     >- simp[is_terminator_def] >>
     drule canon_jnz_inst_not_jmp >> gvs[subst_label_inst_def]) >>
  metis_tac[terminator_label_positions_non_djmp]
QED

Theorem phi_o2_label_positions_ok:
  inst.inst_opcode = PHI ==> o2_label_positions_ok inst
Proof
  simp[o2_label_positions_ok_def, label_positions_ok_def]
QED

Triviality update_phi_bypass_o2_label_positions:
  o2_label_positions_ok inst ==>
  o2_label_positions_ok (update_phi_bypass a b inst)
Proof
  Cases_on `inst.inst_opcode = PHI` >>
  rw[update_phi_bypass_def] >> irule phi_o2_label_positions_ok >> simp[]
QED

Theorem do_merge_jump_o2_label_positions_ok:
  EVERY o2_label_positions_ok (fn_insts fn) /\ MEM a fn.fn_blocks /\
  do_merge_jump fn a b lm = SOME (fn',lm') ==>
  EVERY o2_label_positions_ok (fn_insts fn')
Proof
  strip_tac >>
  `EVERY (\bb. EVERY o2_label_positions_ok bb.bb_instructions) fn.fn_blocks` by
    (fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]) >>
  `EVERY (\bb. EVERY o2_label_positions_ok bb.bb_instructions) fn'.fn_blocks` by
    (irule do_merge_jump_every_inst >> qexistsl [`a`, `b`, `fn`, `lm`, `lm'`] >>
     simp[update_phi_bypass_o2_label_positions] >> rpt strip_tac >>
     irule bypass_source_o2_label_positions_ok >> simp[]) >>
  fs[EVERY_MEM, fn_insts_def, fn_insts_blocks_mem] >> metis_tac[]
QED
