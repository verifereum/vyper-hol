Theory passTransformProofs
Ancestors
  passTransform passSharedDefs venomExecSemantics venomInst venomWf list

Theorem get_instruction_block_map_transform:
  !f bb idx.
    get_instruction (block_map_transform f bb) idx =
    case get_instruction bb idx of NONE => NONE | SOME i => SOME (f i)
Proof
  simp[get_instruction_def, block_map_transform_def] >>
  rw[] >> simp[listTheory.EL_MAP]
QED

Theorem step_inst_base_comparator_swap:
  is_comparator i.inst_opcode /\ i.inst_operands = [a;b] ==>
  step_inst_base
    (i with <| inst_opcode := flip_comparison_opcode i.inst_opcode;
              inst_operands := [b;a] |>) s = step_inst_base i s
Proof
  strip_tac >> gvs[is_comparator_def] >>
  gvs[flip_comparison_opcode_def, step_inst_base_opcode_eqs, exec_pure2_def] >>
  Cases_on `eval_operand a s` >> Cases_on `eval_operand b s` >>
  simp[arithmeticTheory.GREATER_DEF, wordsTheory.WORD_GREATER]
QED

Theorem ao_main_nonphi_suffix:
  !insts.
  (!i j. i < j /\ j < LENGTH insts /\
    (EL j insts).inst_opcode = PHI ==> (EL i insts).inst_opcode = PHI) ==>
  EVERY (\i. i.inst_opcode <> PHI) (DROP (phi_prefix_length insts) insts)
Proof
  Induct >> simp[phi_prefix_length_def] >> rpt strip_tac >>
  Cases_on `h.inst_opcode = PHI`
  >- (simp[phi_prefix_length_def] >> first_x_assum irule >>
      rpt strip_tac >> first_x_assum (qspecl_then [`SUC i`, `SUC j`] mp_tac) >> simp[]) >>
  simp[phi_prefix_length_def, EVERY_MEM] >> rpt strip_tac >> gvs[] >>
  `?j. j < LENGTH insts /\ EL j insts = i` by metis_tac[MEM_EL] >>
  first_x_assum (qspecl_then [`0`, `SUC j`] mp_tac) >> simp[]
QED

Theorem ao_main_block_nonphi_suffix:
  bb_well_formed bb ==>
  EVERY (\i. i.inst_opcode <> PHI)
    (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)
Proof
  strip_tac >> irule ao_main_nonphi_suffix >> fs[bb_well_formed_def]
QED
