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

Definition window_dep_step_def:
  window_dep_step insts k i j <=> k < j /\ j < i /\ pure_dda_step insts i j
End

Definition read_feeds_def:
  read_feeds insts k m <=>
    ?u out. RTC (window_dep_step insts k) m u /\ k < u /\
            (EL k insts).inst_outputs = [out] /\
            MEM (Var out) (EL u insts).inst_operands /\
            ~writes_between insts out (SUC k) u
End

Definition reassigned_read_block_def:
  reassigned_read_block = <|
    bb_label := "entry";
    bb_instructions := [mk_inst 0 ASSIGN [Lit 1w] ["x"];
                        mk_inst 1 MLOAD [Lit 0w] ["x"];
                        mk_inst 2 ASSERT [Var "x"] [];
                        mk_inst 3 MSTORE [Lit 0w; Lit 0w] [];
                        mk_inst 4 STOP [] []]
  |>
End

Triviality index_lt_five:
  !i:num. i < 5 ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4
Proof
  decide_tac
QED

Theorem reassigned_read_source:
  bb_well_formed reassigned_read_block /\
  ALL_DISTINCT (MAP (\i. i.inst_id) reassigned_read_block.bb_instructions) /\
  non_pseudo_defs_before_uses reassigned_read_block.bb_instructions /\
  read_window_anchored reassigned_read_block.bb_instructions 1 2 /\
  read_feeds reassigned_read_block.bb_instructions 1 2
Proof
  simp[reassigned_read_block_def, bb_well_formed_def,
       non_pseudo_defs_before_uses_def, np_defs_before_uses_def,
       read_window_anchored_def, read_feeds_def, mk_inst_def, is_terminator_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> drule index_lt_five >>
      strip_tac >> gvs[mk_inst_def, is_terminator_def])
  >- (rpt strip_tac >> drule index_lt_five >>
      strip_tac >> gvs[mk_inst_def])
  >- (rpt strip_tac >> drule index_lt_five >>
      strip_tac >> gvs[mk_inst_def, producing_inst_def] >>
      qexists_tac `0` >> simp[mk_inst_def])
  >- (rpt strip_tac >> `p = 2` by decide_tac >> gvs[mk_inst_def] >>
      disj1_tac >> qexists_tac `1` >> simp[mk_inst_def])
  >- (qexists_tac `2` >> simp[mk_inst_def, writes_between_def] >>
      gen_tac >> Cases_on `i < 2` >> simp[] >> disj1_tac >> decide_tac)
QED

Theorem reassigned_read_schedule:
  (dft_block [] reassigned_read_block).bb_instructions =
    [mk_inst 0 ASSIGN [Lit 1w] ["x"];
     mk_inst 2 ASSERT [Var "x"] [];
     mk_inst 1 MLOAD [Lit 0w] ["x"];
     mk_inst 3 MSTORE [Lit 0w; Lit 0w] [];
     mk_inst 4 STOP [] []]
Proof
  REWRITE_TAC[reassigned_read_block_def] >> EVAL_TAC
QED

Theorem reassigned_read_dependencies:
  inst_data_deps reassigned_read_block.bb_instructions []
    (EL 2 reassigned_read_block.bb_instructions) =
      [EL 0 reassigned_read_block.bb_instructions] /\
  FLOOKUP (dft_eda reassigned_read_block.bb_instructions) 2 = SOME [] /\
  FLOOKUP (dft_eda reassigned_read_block.bb_instructions) 3 =
    SOME [EL 1 reassigned_read_block.bb_instructions]
Proof
  REWRITE_TAC[reassigned_read_block_def] >> EVAL_TAC
QED

Theorem reassigned_read_no_output_window:
  ~(?k m. read_window_anchored
           (dft_block [] reassigned_read_block).bb_instructions k m)
Proof
  strip_tac >>
  qpat_x_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [reassigned_read_schedule,
                                      read_window_anchored_def]) >>
  `m < 5` by fs[] >>
  drule index_lt_five >> strip_tac >> gvs[mk_inst_def] >>
  `k = 0` by decide_tac >> gvs[mk_inst_def]
QED

Theorem dft_block_read_feeds_anchored_false:
  ~(!order bb k m.
      bb_well_formed bb /\
      ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
      non_pseudo_defs_before_uses bb.bb_instructions /\
      read_window_anchored bb.bb_instructions k m /\
      read_feeds bb.bb_instructions k m ==>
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
  first_x_assum (qspecl_then [`[]`,`reassigned_read_block`,`1`,`2`] mp_tac) >>
  simp[reassigned_read_source] >>
  metis_tac[reassigned_read_no_output_window]
QED
