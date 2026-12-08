Theory dftReadWindowAnchorTrial
Ancestors
  decodeAbortDefs dftDefs dftWf dftTopoSort venomInst venomWf

Definition anchor_trial_block_def:
  anchor_trial_block = <|
    bb_label := "entry";
    bb_instructions := [mk_inst 0 MLOAD [Lit 0w] ["x"];
                        mk_inst 1 ASSERT [Lit 1w] [];
                        mk_inst 2 RETURN [Var "x"; Lit 0w] []]
  |>
End

Triviality index_lt_three:
  !i:num. i < 3 ==> i = 0 \/ i = 1 \/ i = 2
Proof
  decide_tac
QED

Theorem anchor_trial_source:
  bb_well_formed anchor_trial_block /\
  ALL_DISTINCT (MAP (\i. i.inst_id) anchor_trial_block.bb_instructions) /\
  non_pseudo_defs_before_uses anchor_trial_block.bb_instructions /\
  read_window_anchored anchor_trial_block.bb_instructions 0 1
Proof
  simp[anchor_trial_block_def, bb_well_formed_def,
       non_pseudo_defs_before_uses_def, np_defs_before_uses_def,
       read_window_anchored_def, mk_inst_def, is_terminator_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> drule index_lt_three >>
      strip_tac >> gvs[mk_inst_def, is_terminator_def])
  >- (rpt strip_tac >> drule index_lt_three >>
      strip_tac >> gvs[mk_inst_def])
  >- (rpt strip_tac >> drule index_lt_three >>
      strip_tac >> gvs[mk_inst_def, producing_inst_def] >>
      qexists_tac `0` >> simp[mk_inst_def])
  >- (rpt strip_tac >> `p = 1` by decide_tac >> gvs[mk_inst_def])
QED

Theorem anchor_trial_abort_run_deps:
  dft_eda anchor_trial_block.bb_instructions =
  build_eda anchor_trial_block.bb_instructions
Proof
  REWRITE_TAC[anchor_trial_block_def] >> EVAL_TAC >>
  rw[finite_mapTheory.FLOOKUP_EXT, FUN_EQ_THM, finite_mapTheory.FLOOKUP_UPDATE] >>
  Cases_on `x = 1` >> simp[]
QED

Theorem anchor_trial_schedule:
  (dft_block [] anchor_trial_block).bb_instructions =
    [mk_inst 1 ASSERT [Lit 1w] [];
     mk_inst 0 MLOAD [Lit 0w] ["x"];
     mk_inst 2 RETURN [Var "x"; Lit 0w] []]
Proof
  REWRITE_TAC[anchor_trial_block_def] >> EVAL_TAC
QED

Theorem anchor_trial_no_output_window:
  ~(?k m. read_window_anchored
           (dft_block [] anchor_trial_block).bb_instructions k m)
Proof
  strip_tac >>
  qpat_x_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [anchor_trial_schedule,
                                      read_window_anchored_def]) >>
  `m < 3` by fs[] >>
  drule index_lt_three >> strip_tac >> gvs[mk_inst_def]
QED

Theorem dft_block_read_window_anchored_false:
  ~(!order bb k m.
      bb_well_formed bb /\
      ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
      non_pseudo_defs_before_uses bb.bb_instructions /\
      read_window_anchored bb.bb_instructions k m ==>
      ?k' m'.
        EL k' (dft_block order bb).bb_instructions = EL k bb.bb_instructions /\
        EL m' (dft_block order bb).bb_instructions = EL m bb.bb_instructions /\
        read_window_anchored (dft_block order bb).bb_instructions k' m' /\
        !p. k' < p /\ p <= m' ==>
            (?q. k < q /\ q <= m /\
                 EL p (dft_block order bb).bb_instructions = EL q bb.bb_instructions) \/
            pure_decode_opcode (EL p (dft_block order bb).bb_instructions).inst_opcode)
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`[]`,`anchor_trial_block`,`0`,`1`] mp_tac) >>
  simp[anchor_trial_source] >>
  metis_tac[anchor_trial_no_output_window]
QED
