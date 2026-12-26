Theory algebraicOptCmpProvenanceProofs
Ancestors
  algebraicOptMainShapeProofs algebraicOptCmpSimulationProofs algebraicOptDefs
  algebraicOptShapeProofs algebraicOptCmpScanProofs list venomInst pred_set

Theorem ao_simple_comparator_outputs:
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_shift inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_signextend ra lbl idx inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_exp inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_addsub inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_and inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_muldiv inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_or dfg inst)
Proof
  Cases_on `inst.inst_operands` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `t'` >>
  simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >>
  rpt conj_tac >> rpt (IF_CASES_TAC >> simp[])
QED

Theorem ao_eq_comparator_outputs:
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_eq dfg fr inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_opt_eq_def] >>
  Cases_on `t` >> simp[ao_opt_eq_def] >>
  Cases_on `t'` >> simp[ao_opt_eq_def] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  gvs[passSharedDefsTheory.is_comparator_def]
QED

Theorem ao_prefer_iz_comparator_outputs:
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_cmp_prefer_iz_zero fr op1 inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_cmp_prefer_iz_max fr op1 inst) /\
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_cmp_prefer_iz_general fr op1 op2 inst)
Proof
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
       ao_cmp_prefer_iz_general_def, passSharedDefsTheory.is_comparator_def]
QED

Theorem ao_comparator_comparator_outputs:
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_opt_comparator dfg ra lbl idx fr inst)
Proof
  Cases_on `inst.inst_operands` >> simp[ao_opt_comparator_def] >>
  Cases_on `t` >> simp[ao_opt_comparator_def] >>
  Cases_on `t'` >> simp[ao_opt_comparator_def] >>
  Cases_on `h = h'` >> simp[] >>
  Cases_on `ao_opt_cmp_range ra lbl idx inst
    (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
    (inst.inst_opcode = SGT \/ inst.inst_opcode = SLT)` >> simp[] >>
  pairarg_tac >> simp[] >>
  rpt (IF_CASES_TAC >> simp[ao_prefer_iz_comparator_outputs]) >>
  Cases_on `fr "not"` >> Cases_on `fr "iz"` >>
  gvs[passSharedDefsTheory.is_comparator_def]
QED

Theorem ao_peephole_comparator_outputs:
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_peephole_inst dfg ra lbl idx fr inst)
Proof
  simp[ao_peephole_inst_def] >>
  rpt (IF_CASES_TAC >>
    simp[ao_simple_comparator_outputs, ao_eq_comparator_outputs,
         ao_comparator_comparator_outputs])
QED

Theorem ao_transform_inst_comparator_outputs:
  EVERY (\i. is_comparator i.inst_opcode ==> i.inst_outputs = inst.inst_outputs)
    (ao_transform_inst dfg ra lbl idx targets fr inst)
Proof
  simp[ao_transform_inst_def, ao_resolve_iszero_inst_fields] >>
  rpt (IF_CASES_TAC >> simp[ao_resolve_iszero_inst_fields]) >>
  Cases_on `ao_opt_producer dfg (ao_resolve_iszero_inst targets inst)`
  >- (simp[EVERY_MEM] >> rpt strip_tac >>
      drule ao_post_flip_result_mem >> strip_tac >>
      mp_tac (Q.SPEC `ao_pre_flip_inst (ao_resolve_iszero_inst targets inst)`
        (Q.GEN `inst` ao_peephole_comparator_outputs)) >>
      gvs[EVERY_MEM, ao_post_flip_inst_shape, ao_pre_flip_inst_shape,
          ao_resolve_iszero_inst_fields] >> metis_tac[]) >>
  drule ao_opt_producer_shape >> strip_tac >>
  gvs[ao_post_flip_result_def, ao_post_flip_inst_shape, ao_resolve_iszero_inst_fields]
QED
