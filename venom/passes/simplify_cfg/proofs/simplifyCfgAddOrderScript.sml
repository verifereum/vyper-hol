Theory simplifyCfgAddOrder
Ancestors
  simplifyCfgInvariant simplifyCfgDefs simplifyCfgPhiRepair
  cfgTransform venomInst list

Theorem simplify_cfg_fn_add_label_first:
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts fn) ==>
  EVERY (\i. i.inst_opcode = ADD ==>
    ~?op l. i.inst_operands = [op; Label l]) (fn_insts (simplify_cfg_fn fn))
Proof
  strip_tac >> simp[simplify_cfg_fn_def] >>
  irule simplify_cfg_fn_with_labels_every >>
  simp[fix_phi_inst_def, subst_label_inst_def, update_phi_bypass_def,
       canon_jnz_inst_def, subst_block_labels_inst_def, subst_label_map_inst_def] >>
  rpt conj_tac >> rpt gen_tac >>
  rpt (CASE_TAC >> gvs[]) >> gvs[]
  >- (strip_tac >> strip_tac >> qx_genl_tac [`op`, `label`] >> strip_tac >>
      fs[MAP_EQ_CONS] >> rename1 `Label label = subst_label_op al bl last` >>
      Cases_on `last` >> gvs[subst_label_op_def]) >>
  strip_tac >> strip_tac >> gvs[is_block_label_opcode_def, is_terminator_def]
QED
