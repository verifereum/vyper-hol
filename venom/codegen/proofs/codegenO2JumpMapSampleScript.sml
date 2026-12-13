Theory codegenO2JumpMapSample
Ancestors
  codegenSymO2Mode fnPlanPlaceRevertPostamble asmSymBridge asmIR asmSem asmSymSem codegen
  finite_map list rich_list words

Definition code_jump_map_ok_def:
  code_jump_map_ok prog lo o2pc <=>
    !i l. i < LENGTH prog /\ EL i prog = AsmLabel l ==>
      ?off. FLOOKUP lo l = SOME off /\ off < dimword (:256) /\
            FLOOKUP o2pc off = SOME i
End

Theorem labelled_asm_slice_placed_jump_map:
  !prog lo o2pc pre body post lbl.
    prog = pre ++ (AsmLabel lbl :: body) ++ post /\
    code_jump_map_ok prog lo o2pc ==>
    ?off. FLOOKUP lo lbl = SOME off /\ off < dimword (:256) /\
      FLOOKUP o2pc off = SOME (LENGTH pre) /\
      asm_block_at prog (LENGTH pre) (AsmLabel lbl :: body)
Proof
  rpt strip_tac >>
  `LENGTH pre < LENGTH prog /\ EL (LENGTH pre) prog = AsmLabel lbl`
    by simp[EL_APPEND_EQN] >>
  fs[code_jump_map_ok_def] >>
  res_tac >> simp[asm_block_at_def, EL_APPEND_EQN] >>
  rpt strip_tac >> Cases_on `j` >> simp[]
QED


Theorem sym_jump_dest_conc_jump_map:
  code_jump_map_ok p lo o2pc /\
  sym_jump_dest p dest = SOME i /\ sval_conc lo dest = SOME w ==>
  FLOOKUP o2pc (w2n w) = SOME i
Proof
  Cases_on `dest` >> simp[sym_jump_dest_def] >> strip_tac >>
  fs[INDEX_OF_eq_SOME, code_jump_map_ok_def] >>
  res_tac >> gvs[sval_conc_def] >>
  simp[arithmeticTheory.LESS_MOD]
QED
