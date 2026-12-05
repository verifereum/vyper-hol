Theory venomInstructionLookup
Ancestors
  venomInstProps venomInst list rich_list

Theorem get_instruction_drop:
  DROP n bb.bb_instructions = inst::rest ==>
  get_instruction bb n = SOME inst /\
  DROP (SUC n) bb.bb_instructions = rest
Proof
  strip_tac >>
  `n < LENGTH bb.bb_instructions` by
    (Cases_on `n < LENGTH bb.bb_instructions` >> simp[] >>
     gvs[DROP_LENGTH_TOO_LONG]) >>
  gvs[DROP_CONS_EL, get_instruction_def]
QED
