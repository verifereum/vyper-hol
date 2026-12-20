(* Symbol resolution for generated immediate assertion exits. *)
Theory staticAbortPlacement
Ancestors
  fnPlanPlaceRevertPostamble codeJumpMap rich_list list asmSem words

Theorem assert_unreachable_end_placed_reloc:
  !prog lo o2pc pc lbl.
    code_jump_map_ok prog lo o2pc /\
    asm_block_at prog pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] ==>
    ?off.
      FLOOKUP lo lbl = SOME off /\
      off < dimword (:256) /\
      FLOOKUP o2pc off = SOME (pc + 3)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `asm_block_at _ _ _` mp_tac >>
  simp[asm_block_at_def] >> strip_tac >>
  qpat_x_assum `!j. j < 4 ==> _` (qspec_then `3` mp_tac) >> simp[] >> strip_tac >>
  fs[code_jump_map_ok_def] >>
  first_x_assum (qspecl_then [`pc + 3`, `lbl`] mp_tac) >> simp[]
QED

Theorem assert_unreachable_end_placed:
  !prog pc lbl.
    asm_symbols_ok prog /\
    asm_block_at prog pc
      [AsmPushLabel lbl; AsmOp "JUMPI"; AsmOp "INVALID"; AsmLabel lbl] ==>
    ?off.
      FLOOKUP (SND (compute_label_offsets prog)) lbl = SOME off /\
      off < dimword (:256) /\
      FLOOKUP (build_offset_to_pc prog) off = SOME (pc + 3)
Proof
  rpt gen_tac >> strip_tac >>
  metis_tac[assert_unreachable_end_placed_reloc,
            code_jump_map_ok_at_assembly_offsets]
QED
