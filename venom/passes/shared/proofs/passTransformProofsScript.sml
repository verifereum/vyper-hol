Theory passTransformProofs
Ancestors
  passTransform passSharedDefs venomExecSemantics venomInst list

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
