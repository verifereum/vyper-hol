Theory passTransformProofs
Ancestors
  passTransform venomInst list

Theorem get_instruction_block_map_transform:
  !f bb idx.
    get_instruction (block_map_transform f bb) idx =
    case get_instruction bb idx of NONE => NONE | SOME i => SOME (f i)
Proof
  simp[get_instruction_def, block_map_transform_def] >>
  rw[] >> simp[listTheory.EL_MAP]
QED
