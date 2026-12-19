Theory makeSsaOrderBasic
Ancestors
  makeSsaDefs venomInst list sorting

Theorem make_ssa_order_block_insts_perm:
  PERM bb.bb_instructions (make_ssa_order_block bb).bb_instructions
Proof
  simp[make_ssa_order_block_def] >>
  qspec_tac (`bb.bb_instructions`, `insts`) >>
  Induct >- simp[] >> gen_tac >>
  Cases_on `is_pseudo h.inst_opcode`
  >- (`~is_terminator h.inst_opcode` by
        (Cases_on `h.inst_opcode` >> gvs[is_pseudo_def, is_terminator_def]) >>
      simp[]) >>
  Cases_on `is_terminator h.inst_opcode` >>
  simp[PERM_CONS_EQ_APPEND] >> metis_tac[APPEND_ASSOC]
QED
