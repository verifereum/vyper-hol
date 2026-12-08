Theory dftFmpReclaimWindowTrial
Ancestors
  decodeAbortDefs fmpStepReclaim fmpReclaimDefs finite_map arithmetic

Theorem read_window_has_no_fmp_reclaim:
  analyze_fmp_reclaims infos ctx fn = SOME plan /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  read_window_anchored bb.bb_instructions k m /\
  k <= p /\ p <= m ==>
  FLOOKUP plan (lbl,p) = NONE
Proof
  strip_tac >>
  Cases_on `FLOOKUP plan (lbl,p)` >> simp[] >>
  `fmp_is_reclaim_point infos (EL p bb.bb_instructions)` by
    (drule_all analyze_fmp_reclaims_position >> simp[]) >>
  drule fmp_reclaim_point_opcodes >>
  Cases_on `p = k`
  >- gvs[read_window_anchored_def] >>
  `k < p` by decide_tac >>
  fs[read_window_anchored_def] >>
  first_x_assum (qspec_then `p` mp_tac) >>
  simp[pure_decode_opcode_def, operand_only_opcode_def] >>
  strip_tac >> gvs[]
QED
