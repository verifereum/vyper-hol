Theory o2ScfgDjumpSccpO2Shape
Ancestors
  o2ScfgDjumpSccp o2ScfgDjumpSccpRetpc o2UnitShapeDefs unitShapeDefs stackPlanTypes
  venomInst venomWf sccpDefs sccpCorrectnessProofs dfAnalyzeDefs sccpProofsBase passSharedDefs
  list indexedLists rich_list pair

Overload sccp_ins_image[local] = ``\f b n i.
  if (df_at sccp_bottom (sccp_df_analyze f) b n).sl_executable then
    sccp_inst (df_at sccp_bottom (sccp_df_analyze f) b n).sl_vals i
  else i``

Triviality sccp_operand_is_label:
  is_label_operand (const_subst_op vals op) = is_label_operand op
Proof
  Cases_on `op` >> simp[const_subst_op_def, is_label_operand_def] >>
  CASE_TAC >> simp[is_label_operand_def]
QED

Triviality sccp_ordinary_o2_labels:
  ~MEM i.inst_opcode [DJMP; OFFSET; CODECOPY; ADD] ==>
  (o2_label_positions_ok i <=> label_positions_ok i)
Proof
  Cases_on `i.inst_opcode` >>
  CONV_TAC (RATOR_CONV (RAND_CONV EVAL)) >>
  PURE_REWRITE_TAC [IMP_CLAUSES] >>
  PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >>
  ASM_REWRITE_TAC [pair_case_thm] >> BETA_TAC >>
  PURE_ONCE_REWRITE_TAC [opcode_case_def] >> REFL_TAC
QED

Triviality sccp_ordinary_labels:
  ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; ADD; CODECOPY] ==>
  (label_positions_ok i <=> EVERY (\op. ~is_label_operand op) i.inst_operands)
Proof
  Cases_on `i.inst_opcode` >>
  CONV_TAC (RATOR_CONV (RAND_CONV EVAL)) >>
  PURE_REWRITE_TAC [IMP_CLAUSES] >>
  PURE_ONCE_REWRITE_TAC [label_positions_ok_def] >>
  ASM_REWRITE_TAC [pair_case_thm] >> BETA_TAC >>
  PURE_ONCE_REWRITE_TAC [opcode_case_def] >> REFL_TAC
QED

Triviality sccp_map_label_positions:
  inst_wf i /\ o2_label_positions_ok i ==>
  o2_label_positions_ok (i with inst_operands := MAP (const_subst_op vals) i.inst_operands)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = DJMP`
  >- (Cases_on `i.inst_operands` >>
      gvs[o2_label_positions_ok_def, EVERY_MAP, combinTheory.o_DEF, sccp_operand_is_label, EVERY_MEM, MEM_MAP] >> metis_tac[sccp_operand_is_label]) >>
  Cases_on `i.inst_opcode = OFFSET`
  >- (fs[inst_wf_def] >>
      `(i with inst_operands := MAP (const_subst_op vals) i.inst_operands) = i` by
        simp[const_subst_op_def, instruction_component_equality] >>
      pop_assum mp_tac >> simp[const_subst_op_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = JMP`
  >- (fs[inst_wf_def] >>
      `(i with inst_operands := MAP (const_subst_op vals) i.inst_operands) = i` by
        simp[const_subst_op_def, instruction_component_equality] >>
      pop_assum mp_tac >> simp[const_subst_op_def] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = JNZ`
  >- (fs[inst_wf_def] >>
      fs[sccp_ordinary_o2_labels] >>
      gvs[label_positions_ok_def, const_subst_op_def, sccp_operand_is_label]) >>
  Cases_on `i.inst_opcode = PHI`
  >- simp[sccp_ordinary_o2_labels, label_positions_ok_def] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (fs[inst_wf_def] >>
      fs[sccp_ordinary_o2_labels] >>
      gvs[label_positions_ok_def, const_subst_op_def,
          EVERY_MAP, combinTheory.o_DEF, sccp_operand_is_label]) >>
  Cases_on `i.inst_opcode = ADD`
  >- (gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [a; b]` >>
      Cases_on `a` >> Cases_on `b` >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >>
      ASM_REWRITE_TAC [instruction_accfupds, pair_case_thm] >> BETA_TAC >>
      PURE_ONCE_REWRITE_TAC [opcode_case_def] >>
      simp[const_subst_op_def, combinTheory.K_THM, is_label_operand_def] >>
      rpt CASE_TAC >> fs[] >>
      PURE_ONCE_REWRITE_TAC [label_positions_ok_def] >>
      ASM_REWRITE_TAC [instruction_accfupds, pair_case_thm] >> BETA_TAC >>
      PURE_ONCE_REWRITE_TAC [opcode_case_def] >>
      simp[combinTheory.K_THM, is_label_operand_def]) >>
  Cases_on `i.inst_opcode = CODECOPY`
  >- (gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      rename1 `i.inst_operands = [a; b; c]` >>
      Cases_on `b` >>
      qpat_x_assum `o2_label_positions_ok i` mp_tac >>
      PURE_ONCE_REWRITE_TAC [o2_label_positions_ok_def] >>
      ASM_REWRITE_TAC [instruction_accfupds, pair_case_thm] >> BETA_TAC >>
      PURE_ONCE_REWRITE_TAC [opcode_case_def] >>
      simp[const_subst_op_def, combinTheory.K_THM, sccp_operand_is_label] >>
      rpt CASE_TAC >> fs[] >>
      PURE_ONCE_REWRITE_TAC [label_positions_ok_def] >>
      ASM_REWRITE_TAC [instruction_accfupds, pair_case_thm] >> BETA_TAC >>
      PURE_ONCE_REWRITE_TAC [opcode_case_def] >>
      simp[combinTheory.K_THM, sccp_operand_is_label, is_label_operand_def]) >>
  fs[sccp_ordinary_o2_labels, sccp_ordinary_labels, EVERY_MAP, combinTheory.o_DEF, sccp_operand_is_label]
QED

Triviality sccp_image_inst_shape:
  inst_wf i /\ inst_shape_ok_at ShapeO2 i ==>
  inst_shape_ok_at ShapeO2 (sccp_ins_image f b n i)
Proof
  strip_tac >> Cases_on `i.inst_opcode = PHI` >>
  simp[sccp_inst_phi_identity] >>
  mp_tac (SPEC_ALL scfg_sccp_inst_form) >> simp[] >>
  disch_then (strip_assume_tac o CONJUNCT1) >> fs[]
  >- (fs[inst_shape_ok_at_def] >> metis_tac[sccp_map_label_positions]) >>
  simp[mk_nop_inst_def, inst_shape_ok_at_def, is_read0_opcode_def, sccp_ordinary_o2_labels] >>
  simp[label_positions_ok_def]
QED

Theorem scfg_sccp_shape_o2:
  wf_function f /\ fn_inst_wf f /\ wf_ssa f /\ first_block_no_phi f /\
  fn_shape_ok_at ShapeO2 f /\ sccp_function f = SOME g ==> fn_shape_ok_at ShapeO2 g
Proof
  strip_tac >> fs[fn_shape_ok_at_def] >> rpt conj_tac
  >- metis_tac[scfg_sccp_entry, sccp_function_fn_name]
  >- metis_tac[scfg_sccp_opaque_use]
  >- metis_tac[scfg_sccp_retpc_shape]
  >- (drule scfg_sccp_blocks >> strip_tac >> fs[EVERY_MAP, combinTheory.o_DEF, scfg_sccp_block_image]) >>
  drule scfg_sccp_blocks >> strip_tac >>
  fs[EVERY_MEM, fn_insts_def, MEM_fn_insts_blocks_iff, MEM_MAP, PULL_EXISTS,
     scfg_sccp_block_image, MEM_MAPi] >>
  metis_tac[sccp_image_inst_shape, fn_inst_wf_def, EL_MEM]
QED
