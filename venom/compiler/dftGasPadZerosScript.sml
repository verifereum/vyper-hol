Theory dftGasPadZeros
Ancestors
  dftGasAheadDefs venomInst venomState list rich_list arithmetic words

Triviality filter_position:
  !xs k. k < LENGTH (FILTER P xs) ==>
  ?m. m < LENGTH xs /\ P (EL m xs) /\
      EL k (FILTER P xs) = EL m xs /\ LENGTH (FILTER P (TAKE m xs)) = k
Proof
  Induct_on `xs` >> simp[] >> rpt gen_tac >>
  Cases_on `P h`
  >- (Cases_on `k` >> simp[]
      >- (qexists_tac `0` >> simp[]) >>
      strip_tac >> first_x_assum drule >>
      disch_then (qx_choose_then `m` strip_assume_tac) >>
      qexists_tac `SUC m` >> simp[]) >>
  simp[] >> strip_tac >> first_x_assum drule >>
  disch_then (qx_choose_then `m` strip_assume_tac) >>
  qexists_tac `SUC m` >> simp[]
QED

Theorem gas_pad_zeros:
  gas_ahead_agree (orc : (num # num) list # num # num -> 256 word) p d fn t /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bb ==>
  gas_pad orc p d bb t = REPLICATE (LENGTH (gas_pad orc p d bb t)) 0w
Proof
  strip_tac >>
  qabbrev_tac `xs = DROP t.vs_inst_idx bb.bb_instructions` >>
  Cases_on `SPLITP (\i. i.inst_opcode = INVOKE) xs` >>
  rename1 `SPLITP _ xs = (pre,rest)` >>
  `xs = pre ++ rest /\ EVERY (\i. i.inst_opcode <> INVOKE) pre` by
    (drule SPLITP_JOIN >> drule SPLITP_IMP >> simp[EVERY_MEM]) >>
  qpat_assum `Abbrev (xs = _)` (fn th =>
    PURE_REWRITE_TAC [gas_pad_def, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `SPLITP _ xs = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[LIST_EQ_REWRITE, EL_REPLICATE, EL_MAP, EL_DROP] >>
  qx_gen_tac `k` >> strip_tac >>
  qabbrev_tac `g = k + LENGTH t.vs_gas_readings` >>
  `g < LENGTH (FILTER (\i. i.inst_opcode = GAS) pre)` by
    (fs[Abbr `g`, LENGTH_DROP] >> decide_tac) >>
  drule filter_position >>
  disch_then (qx_choose_then `m` strip_assume_tac) >>
  `m < LENGTH xs /\ EL m xs = EL m pre /\ TAKE m xs = TAKE m pre` by
    simp[EL_APPEND_EQN, TAKE_APPEND1] >>
  `m + t.vs_inst_idx < LENGTH bb.bb_instructions` by
    (fs[Abbr `xs`, LENGTH_DROP] >> decide_tac) >>
  `EL (m + t.vs_inst_idx) bb.bb_instructions = EL m pre` by
    (qpat_assum `Abbrev (xs = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     strip_tac >> fs[EL_DROP, LENGTH_DROP]) >>
  qpat_assum `gas_ahead_agree _ _ _ _ _`
    (mp_tac o Q.SPECL [`bb`, `m + t.vs_inst_idx`] o REWRITE_RULE [gas_ahead_agree_def]) >>
  fs[Abbr `xs`, TAKE_APPEND1, EVERY_TAKE, Abbr `g`] >>
  `DROP (k + LENGTH t.vs_gas_readings) t.vs_gas_readings = []` by simp[DROP_EQ_NIL] >>
  simp[]
QED
