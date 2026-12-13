Theory dftO2Labels
Ancestors
  dftContractGas dftRunRel o2UnitShapeDefs o2DataLayout unitShapeDefs
  venomExecSemantics contextCodegenRel venomState venomInst stackPlanTypes lowerDloadDefs
  list rich_list finite_map

Theorem o2_label_positions_value_label:
  o2_label_positions_ok inst /\ MEM (Label l) inst.inst_operands /\
  inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> CODECOPY /\
  ~is_terminator inst.inst_opcode /\ ~is_pseudo inst.inst_opcode ==>
  l = "code_end" \/ (inst.inst_opcode = OFFSET /\ ~reserved_label l)
Proof
  strip_tac >>
  qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
  Cases_on `inst.inst_opcode` >> gvs[is_terminator_def, is_pseudo_def] >>
  simp[Once o2_label_positions_ok_def] >>
  rpt (CASE_TAC >> gvs[is_label_operand_def]) >>
  gvs[label_positions_ok_def, EVERY_MEM] >>
  rpt (CASE_TAC >> gvs[is_label_operand_def, EVERY_MEM]) >>
  metis_tac[is_label_operand_def]
QED

Theorem dft_ctx_labels_bound_o2:
  unit_data_refs_ok unit /\ code_layout_valid vs /\
  EVERY (data_section_laid_out vs) unit.cu_data_segment ==>
  ctx_labels_bound unit.cu_context vs.vs_labels
Proof
  strip_tac >> rw[ctx_labels_bound_def] >>
  `inst_value_operands inst = inst.inst_operands` by
    (Cases_on `inst.inst_opcode` >>
     gvs[is_terminator_def, is_pseudo_def, inst_value_operands_def]) >>
  fs[unit_data_refs_ok_def, EVERY_MEM] >>
  `l = "code_end" \/ ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l`
    by metis_tac[] >>
  gvs[code_layout_valid_def] >>
  res_tac >> gvs[data_section_laid_out_def, FLOOKUP_DEF]
QED
