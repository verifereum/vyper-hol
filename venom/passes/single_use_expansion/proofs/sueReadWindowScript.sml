Theory sueReadWindow
Ancestors decodeAbortDefs singleUseExpansionSupplySim singleUseExpansionSupplyProofs
  singleUseExpansionDefs dfgDefs venomWf venomInst irSupply list rich_list arithmetic relation pred_set
  readWindowTransport stateEquiv stateFrame venomState venomExecSemantics
  analysisSimDefs venomExecProps finite_map singleUseExpansionBlockSegments

Triviality sue_segment_copy_provenance:
  ir_supply_inst_ok s /\ sue_expand_inst_supply dfg s inst = (out,s') ==>
  ?copies. out = copies ++ [LAST out] /\
    EVERY (\a. ?op v. MEM op inst.inst_operands /\ a.inst_opcode = ASSIGN /\
      a.inst_operands = [op] /\ a.inst_outputs = [v] /\
      ~MEM v s.irs_used_vars) copies /\
    ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) copies)) /\
    LIST_REL (\op dst. dst = op \/
       ?a v. MEM a copies /\ a.inst_operands = [op] /\ a.inst_outputs = [v] /\ dst = Var v)
      inst.inst_operands (LAST out).inst_operands
Proof
  strip_tac >> Cases_on `sue_should_skip inst.inst_opcode`
  >- (gvs[sue_expand_inst_supply_def, LIST_REL_EL_EQN]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  qabbrev_tac `ist = inst with inst_operands := stored` >>
  Cases_on `sue_expand_ops_supply dfg ist s stored 0` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg ist s stored 0 = (copies,ops,final_supply)` >>
  `stored = DROP 0 ist.inst_operands` by simp[Abbr `ist`] >>
  drule_all sue_expand_ops_supply_prefix >> strip_tac >>
  drule_all sue_expand_ops_supply_copies >> strip_tac >>
  drule_all sue_expand_ops_supply_provenance >> strip_tac >>
  `out = copies ++ [inst with inst_operands :=
                     python_stack_operands inst.inst_opcode ops]` by
    fs[sue_expand_inst_supply_def, Abbr `ist`, Abbr `stored`] >>
  `LENGTH ops = LENGTH inst.inst_operands` by
    (drule sue_expand_ops_supply_length >> simp[Abbr `stored`]) >>
  qexists_tac `copies` >> simp[] >>
  conj_tac
  >- (fs[EVERY_MEM, MEM_FLAT, MEM_MAP, Abbr `stored`] >> rpt strip_tac >>
      metis_tac[MEM]) >>
  qpat_x_assum `LIST_REL _ stored ops` mp_tac >>
  simp[Abbr `stored`, sue_stack_operands_rel] >> strip_tac >>
  irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Triviality sue_copy_outputs_separate:
  !copies i j. ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) copies)) /\
    i < j /\ j < LENGTH copies /\ MEM v (EL i copies).inst_outputs ==>
    ~MEM v (EL j copies).inst_outputs
Proof
  rpt strip_tac >>
  `i < LENGTH copies` by decide_tac >>
  `i = j` by metis_tac[venomWfPropsTheory.all_distinct_outputs_unique_pos] >>
  decide_tac
QED

Triviality sue_segment_copy_dda:
  i < LENGTH segs /\ EL i segs = copies ++ [end_inst] /\
  ALL_DISTINCT (FLAT (MAP (\a. a.inst_outputs) copies)) /\
  h < LENGTH copies /\ (EL h copies).inst_opcode = ASSIGN /\
  MEM v (EL h copies).inst_outputs /\ MEM (Var v) end_inst.inst_operands ==>
  pure_dda_step (FLAT segs) (sue_segment_offset segs i + LENGTH copies)
    (sue_segment_offset segs i + h)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `offset = sue_segment_offset segs i` >>
  `LENGTH (EL i segs) = SUC (LENGTH copies)` by simp[] >>
  `offset + LENGTH copies < LENGTH (FLAT segs)` by
    (unabbrev_all_tac >> irule sue_segment_position_bound >> simp[]) >>
  `!n. n < LENGTH copies ==> EL (offset + n) (FLAT segs) = EL n copies` by
    (rpt strip_tac >>
     `n < LENGTH (EL i segs)` by decide_tac >>
     drule_all sue_segment_offset_el >> simp[Abbr `offset`, EL_APPEND1]) >>
  `EL (offset + LENGTH copies) (FLAT segs) = end_inst` by
    (unabbrev_all_tac >>
     `LENGTH copies < LENGTH (EL i segs)` by decide_tac >>
     drule_all sue_segment_offset_el >> simp[EL_APPEND2]) >>
  `offset + h < offset + LENGTH copies` by decide_tac >>
  simp[pure_dda_step_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  qexists_tac `v` >> simp[] >> PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
  rename1 `i' < offset + LENGTH copies` >>
  `i' = offset + (i' - offset) /\ h < i' - offset /\ i' - offset < LENGTH copies`
    by decide_tac >>
  metis_tac[sue_copy_outputs_separate]
QED

Triviality sue_segment_end:
  i < LENGTH segs /\ EL i segs = copies ++ [end_inst] ==>
  sue_segment_offset segs (SUC i) - 1 = sue_segment_offset segs i + LENGTH copies /\
  EL (sue_segment_offset segs (SUC i) - 1) (FLAT segs) = end_inst
Proof
  strip_tac >> simp[sue_segment_offset_suc] >>
  `LENGTH copies < LENGTH (EL i segs)` by simp[] >>
  drule_all sue_segment_offset_el >> simp[EL_APPEND2]
QED

Triviality sue_read_segments_index:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\ i < LENGTH xs ==>
  i < LENGTH segs /\
  sue_block_seg_rel dfg s fn' (EL i xs) (EL i segs) /\
  EL i segs <> []
Proof
  simp[LIST_REL_EL_EQN] >> metis_tac[sue_block_seg_shape]
QED

Triviality sue_read_segment_expansion:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  sue_block_seg_rel dfg s fn' inst seg /\ ir_supply_inst_ok s ==>
  ?si sf. sue_supply_extends s si /\ ir_supply_inst_ok si /\
          sue_expand_inst_supply dfg si inst = (seg,sf)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule decode_window_opcode_facts >> strip_tac >>
  drule_all (iffLR sue_block_seg_ordinary_exact) >> strip_tac >>
  qexistsl [`si`, `sj`] >> fs[sue_supply_extends_def]
QED

Triviality sue_segment_paths:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  ir_supply_inst_ok s /\ i < LENGTH xs /\
  (pure_decode_opcode (EL i xs).inst_opcode \/
   MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  MEM (Var v) (EL i xs).inst_operands ==>
  ?h. h < LENGTH (EL i segs) /\
      MEM (Var v) (EL (sue_segment_offset segs i + h) (FLAT segs)).inst_operands /\
      RTC (pure_dda_step (FLAT segs))
        (sue_segment_offset segs (SUC i) - 1) (sue_segment_offset segs i + h)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule sue_block_segs_shape >> strip_tac >>
  drule_all sue_read_segments_index >> strip_tac >>
  drule_all sue_read_segment_expansion >> strip_tac >>
  drule_all sue_segment_copy_provenance >>
  disch_then (qx_choose_then `copies` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `end_inst = LAST (EL i segs)` >>
  `i < LENGTH segs` by simp[] >>
  drule_all sue_segment_end >> strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` (assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum `MEM (Var v) (EL i xs).inst_operands`
    (qx_choose_then `u` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `_ /\ !n. _` (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!n. n < LENGTH _ ==> _` (mp_tac o Q.SPEC `u`) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  BETA_TAC >> disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (qexists_tac `LENGTH copies` >>
      `LENGTH copies < LENGTH (EL i segs)` by simp[] >>
      `EL (sue_segment_offset segs i + LENGTH copies) (FLAT segs) = end_inst` by metis_tac[] >>
      asm_rewrite_tac[RTC_REFL] >>
      metis_tac[EL_MEM, LESS_TRANS]) >>
  rename1 `MEM copy copies` >>
  `?h. h < LENGTH copies /\ EL h copies = copy` by metis_tac[MEM_EL] >>
  pop_assum strip_assume_tac >>
  `h < LENGTH (EL i segs)` by simp[] >>
  `EL (sue_segment_offset segs i + h) (FLAT segs) = copy` by
    (drule_all sue_segment_offset_el >> simp[EL_APPEND1]) >>
  `copy.inst_opcode = ASSIGN` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `MEM (Var v') end_inst.inst_operands` by metis_tac[EL_MEM, LESS_TRANS] >>
  qexists_tac `h` >> asm_rewrite_tac[MEM] >>
  irule RTC_SINGLE >>
  irule sue_segment_copy_dda >> metis_tac[MEM]
QED

Triviality sue_segment_protected_write:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ MEM v s.irs_used_vars /\
  i < LENGTH xs /\ h < LENGTH (EL i segs) /\
  MEM v (EL (sue_segment_offset segs i + h) (FLAT segs)).inst_outputs ==>
  h = LENGTH (EL i segs) - 1 /\ MEM v (EL i xs).inst_outputs
Proof
  strip_tac >> drule_all sue_read_segments_index >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  fs[LIST_REL_EL_EQN] >>
  `sue_segment_copies fn s (EL i xs) (EL i segs)` by metis_tac[] >>
  drule_all sue_segment_offset_el >> strip_tac >>
  Cases_on `h < LENGTH (FRONT (EL i segs))`
  >- (`EL h (EL i segs) = EL h (FRONT (EL i segs))` by
        metis_tac[EL_FRONT, NULL_EQ] >>
      fs[sue_segment_copies_def, EVERY_EL] >> metis_tac[MEM]) >>
  `h = LENGTH (EL i segs) - 1` by (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
  `EL h (EL i segs) = LAST (EL i segs)` by simp[LAST_EL, PRE_SUB1] >>
  metis_tac[ADD_COMM]
QED

Triviality sue_segment_last_index_shift:
  i < LENGTH segs /\ (EL i segs) <> [] ==>
  sue_segment_offset segs (SUC i) - 1 =
    sue_segment_offset segs i + (LENGTH (EL i segs) - 1)
Proof
  strip_tac >> simp[sue_segment_offset_suc] >>
  Cases_on `EL i segs` >> fs[]
QED

Triviality sue_segments_protected_interval:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
  l <= n /\ n < LENGTH xs /\
  sue_segment_offset segs l <= lo /\
  hi <= sue_segment_offset segs (SUC n) - 1 /\
  ~writes_between xs v l n ==>
  ~writes_between (FLAT segs) v lo hi
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
  rename1 `lo <= p` >> drule sue_segment_interior >> strip_tac >>
  `i < LENGTH xs` by metis_tac[] >>
  `j = LENGTH (EL i segs) - 1 /\ MEM v (EL i xs).inst_outputs` by
    metis_tac[sue_segment_protected_write] >>
  `l <= i` by
    (CCONTR_TAC >> `i < l /\ l < LENGTH segs` by decide_tac >>
     `sue_segment_offset segs i + j < sue_segment_offset segs l + 0` by
       metis_tac[sue_segment_positions_ordered] >> decide_tac) >>
  `n < LENGTH segs` by simp[] >>
  `EL n segs <> []` by fs[EVERY_EL] >>
  drule_all sue_segment_last_index_shift >> strip_tac >>
  `LENGTH (EL n segs) - 1 < LENGTH (EL n segs)` by (Cases_on `EL n segs` >> fs[]) >>
  `i < n` by
    (CCONTR_TAC >> Cases_on `i = n` >- (gvs[] >> decide_tac) >>
     `n < i` by decide_tac >>
     `sue_segment_offset segs n + (LENGTH (EL n segs) - 1) <
       sue_segment_offset segs i + j` by metis_tac[sue_segment_positions_ordered] >>
     decide_tac) >>
  qpat_x_assum `~writes_between xs v l n` mp_tac >>
  PURE_REWRITE_TAC [writes_between_def, NOT_CLAUSES] >>
  metis_tac[]
QED

Triviality sue_segment_bounds:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\ i < LENGTH xs ==>
  (EL (sue_segment_offset segs (SUC i) - 1) (FLAT segs)).inst_opcode =
    (EL i xs).inst_opcode /\
  (EL (sue_segment_offset segs (SUC i) - 1) (FLAT segs)).inst_outputs =
    (EL i xs).inst_outputs /\
  sue_segment_offset segs (SUC i) - 1 < LENGTH (FLAT segs) /\
  SUC (sue_segment_offset segs (SUC i) - 1) = sue_segment_offset segs (SUC i) /\
  (!j. j < LENGTH (EL i segs) ==>
       sue_segment_offset segs i + j <= sue_segment_offset segs (SUC i) - 1)
Proof
  strip_tac >> drule_all sue_read_segments_index >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  `i < LENGTH segs` by simp[] >>
  drule_all sue_segment_last_index_shift >> strip_tac >>
  `0 < LENGTH (EL i segs)` by (Cases_on `EL i segs` >> fs[]) >>
  `LENGTH (EL i segs) - 1 < LENGTH (EL i segs)` by decide_tac >>
  `EL (sue_segment_offset segs (SUC i) - 1) (FLAT segs) = LAST (EL i segs)` by
    (drule_all sue_segment_offset_el >>
     simp[LAST_EL, PRE_SUB1] >> metis_tac[]) >>
  `sue_segment_offset segs (SUC i) <= LENGTH (FLAT segs)` by
    (irule sue_segment_offset_bound >> simp[]) >>
  `sue_segment_offset segs (SUC i) =
   sue_segment_offset segs i + LENGTH (EL i segs)` by
    (irule sue_segment_offset_suc >> simp[]) >>
  simp[] >> decide_tac
QED

Triviality sue_segments_dda_step:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
         MEM v s.irs_used_vars) /\ pure_dda_step xs p d /\
  (pure_decode_opcode (EL p xs).inst_opcode \/
   MEM (EL p xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
  RTC (pure_dda_step (FLAT segs))
    (sue_segment_offset segs (SUC p) - 1) (sue_segment_offset segs (SUC d) - 1)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `pure_dda_step xs p d` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  `d < LENGTH xs` by decide_tac >>
  drule sue_block_segs_shape >> strip_tac >>
  drule_all sue_segment_paths >> strip_tac >>
  `p < LENGTH segs` by simp[] >>
  `sue_segment_offset segs p + h < LENGTH (FLAT segs)` by
    metis_tac[sue_segment_position_bound] >>
  `sue_segment_offset segs p + h <= sue_segment_offset segs (SUC p) - 1` by
    metis_tac[sue_segment_bounds] >>
  `SUC d <= p /\ p <= LENGTH segs` by decide_tac >>
  `sue_segment_offset segs (SUC d) <= sue_segment_offset segs p` by
    metis_tac[sue_segment_offset_mono] >>
  `SUC (sue_segment_offset segs (SUC d) - 1) = sue_segment_offset segs (SUC d)` by
    metis_tac[sue_segment_bounds] >>
  `MEM v s.irs_used_vars` by metis_tac[] >>
  `~writes_between (FLAT segs) v (SUC (sue_segment_offset segs (SUC d) - 1))
     (sue_segment_offset segs p + h)` by
    (irule sue_segments_protected_interval >>
     qexistsl_tac [`dfg`, `fn`, `fn'`, `SUC d`, `p`, `s`, `xs`] >>
     asm_rewrite_tac[] >> decide_tac) >>
  `(EL (sue_segment_offset segs (SUC d) - 1) (FLAT segs)).inst_opcode =
    (EL d xs).inst_opcode /\
    (EL (sue_segment_offset segs (SUC d) - 1) (FLAT segs)).inst_outputs =
    (EL d xs).inst_outputs` by metis_tac[sue_segment_bounds] >>
  `sue_segment_offset segs (SUC d) - 1 < sue_segment_offset segs p + h` by decide_tac >>
  `pure_dda_step (FLAT segs) (sue_segment_offset segs p + h)
     (sue_segment_offset segs (SUC d) - 1)` by
    (asm_rewrite_tac[pure_dda_step_def] >> qexists_tac `v` >> metis_tac[]) >>
  metis_tac[RTC_TRANS, RTC_SINGLE]
QED

Triviality sue_segments_dda_path:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
         MEM v s.irs_used_vars) ==>
  !p d. RTC (pure_dda_step xs) p d ==>
    (pure_decode_opcode (EL p xs).inst_opcode \/
     MEM (EL p xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
    RTC (pure_dda_step (FLAT segs))
      (sue_segment_offset segs (SUC p) - 1) (sue_segment_offset segs (SUC d) - 1)
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_assum `pure_dda_step xs _ _`
    (assume_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [pure_dda_step_def]) >>
  drule_all_then assume_tac sue_segments_dda_step >>
  irule RTC_TRANS >> qexists_tac `sue_segment_offset segs (SUC p') - 1` >>
  simp[]
QED

Triviality sue_segment_use_or_copy:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  ir_supply_inst_ok s /\ i < LENGTH xs /\ h < LENGTH (EL i segs) /\
  (pure_decode_opcode (EL i xs).inst_opcode \/
   MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  MEM (Var v) (EL (sue_segment_offset segs i + h) (FLAT segs)).inst_operands ==>
  MEM (Var v) (EL i xs).inst_operands \/
  ?j. j < h /\
      pure_dda_step (FLAT segs) (sue_segment_offset segs i + h)
        (sue_segment_offset segs i + j) /\
      MEM v (EL (sue_segment_offset segs i + j) (FLAT segs)).inst_outputs /\
      ~writes_between (FLAT segs) v (SUC (sue_segment_offset segs i + j))
         (sue_segment_offset segs i + h) /\
      !w. MEM (Var w) (EL (sue_segment_offset segs i + j) (FLAT segs)).inst_operands ==>
          MEM (Var w) (EL i xs).inst_operands
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule sue_block_segs_shape >> strip_tac >>
  drule_all sue_read_segments_index >> strip_tac >>
  drule_all sue_read_segment_expansion >> strip_tac >>
  drule_all sue_segment_copy_provenance >>
  disch_then (qx_choose_then `copies` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `end_inst = LAST (EL i segs)` >>
  `i < LENGTH segs` by simp[] >>
  drule_all sue_segment_offset_el >> strip_tac >>
  Cases_on `h < LENGTH copies`
  >- (disj1_tac >> fs[EVERY_MEM, EL_APPEND1] >> metis_tac[EL_MEM, MEM]) >>
  `h = LENGTH copies` by (fs[] >> decide_tac) >>
  `MEM (Var v) end_inst.inst_operands` by fs[EL_APPEND2] >>
  qpat_x_assum `LIST_REL _ _ _` (map_every assume_tac o CONJUNCTS o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum `MEM (Var v) end_inst.inst_operands`
    (qx_choose_then `u` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  `u < LENGTH (EL i xs).inst_operands` by decide_tac >>
  qpat_x_assum `!n. n < LENGTH _ ==> _` (mp_tac o Q.SPEC `u`) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  BETA_TAC >> disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (disj1_tac >> metis_tac[EL_MEM]) >>
  disj2_tac >> rename1 `MEM copy copies` >>
  `?j. j < LENGTH copies /\ EL j copies = copy` by metis_tac[MEM_EL] >>
  pop_assum strip_assume_tac >>
  `j < h /\ j < LENGTH (EL i segs)` by (fs[] >> decide_tac) >>
  `EL (sue_segment_offset segs i + j) (FLAT segs) = copy` by
    (drule_all sue_segment_offset_el >> simp[EL_APPEND1]) >>
  `copy.inst_opcode = ASSIGN` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `pure_dda_step (FLAT segs) (sue_segment_offset segs i + LENGTH copies)
       (sue_segment_offset segs i + j)` by
    (irule sue_segment_copy_dda >> metis_tac[EL_MEM, MEM]) >>
  `v = v'` by metis_tac[venomStateTheory.operand_11] >>
  qexists_tac `j` >> asm_rewrite_tac[MEM] >> conj_tac
  >- metis_tac[pure_dda_step_def, MEM] >>
  simp[] >> metis_tac[EL_MEM]
QED

Triviality sue_segment_end_mono:
  i <= j /\ j < LENGTH segs ==>
  sue_segment_offset segs (SUC i) - 1 <= sue_segment_offset segs (SUC j) - 1
Proof
  strip_tac >>
  `SUC i <= SUC j /\ SUC j <= LENGTH segs` by decide_tac >>
  `sue_segment_offset segs (SUC i) <= sue_segment_offset segs (SUC j)` by
    metis_tac[sue_segment_offset_mono] >>
  decide_tac
QED

Triviality sue_segments_use_interval:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\ MEM v s.irs_used_vars /\
  u < LENGTH xs /\ p < LENGTH xs /\
  j < LENGTH (EL u segs) /\ h < LENGTH (EL p segs) /\
  ~writes_between xs v (MIN u p) (MAX u p) ==>
  ~writes_between (FLAT segs) v
    (MIN (sue_segment_offset segs u + j) (sue_segment_offset segs p + h))
    (MAX (sue_segment_offset segs u + j) (sue_segment_offset segs p + h))
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `MIN u p <= u /\ MIN u p <= p /\ u <= MAX u p /\ p <= MAX u p /\
    MAX u p < LENGTH xs /\ MIN u p <= MAX u p` by
    (simp[MIN_DEF, MAX_DEF] >> decide_tac) >>
  irule sue_segments_protected_interval >>
  qexistsl_tac [`dfg`, `fn`, `fn'`, `MIN u p`, `MAX u p`, `s`, `xs`] >>
  asm_rewrite_tac[] >>
  `sue_segment_offset segs (MIN u p) <= sue_segment_offset segs u /\
    sue_segment_offset segs (MIN u p) <= sue_segment_offset segs p` by
    metis_tac[sue_segment_offset_mono, LESS_IMP_LESS_OR_EQ] >>
  `sue_segment_offset segs u + j <= sue_segment_offset segs (SUC u) - 1 /\
    sue_segment_offset segs p + h <= sue_segment_offset segs (SUC p) - 1` by
    metis_tac[sue_segment_bounds] >>
  `sue_segment_offset segs (SUC u) - 1 <= sue_segment_offset segs (SUC (MAX u p)) - 1 /\
    sue_segment_offset segs (SUC p) - 1 <= sue_segment_offset segs (SUC (MAX u p)) - 1` by
    metis_tac[sue_segment_end_mono] >>
  Cases_on `u < p` >> fs[MIN_DEF, MAX_DEF] >> decide_tac
QED

Triviality sue_segments_anchor_use:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
         MEM v s.irs_used_vars) /\
  k < LENGTH xs /\ p < LENGTH xs /\ h < LENGTH (EL p segs) /\ u <= j /\ j <= k /\
  (j = k \/ (EL j xs).inst_opcode = ASSERT) /\
  MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] /\

  RTC (pure_dda_step xs) j u /\ MEM (Var v) (EL u xs).inst_operands /\
  ~writes_between xs v (MIN u p) (MAX u p) ==>
  anchored_before (FLAT segs) (sue_segment_offset segs (SUC k) - 1)
    (sue_segment_offset segs p + h) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule sue_block_segs_shape >> strip_tac >>
  `j < LENGTH xs /\ u < LENGTH xs` by decide_tac >>
  `MEM v s.irs_used_vars` by metis_tac[] >>
  Q.SUBGOAL_THEN `pure_decode_opcode (EL j xs).inst_opcode \/
    MEM (EL j xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` assume_tac
  >- (qpat_x_assum `j = k \/ _` DISJ_CASES_TAC >> fs[]) >>
  Q.SUBGOAL_THEN `pure_decode_opcode (EL u xs).inst_opcode \/
    MEM (EL u xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` assume_tac
  >- (qpat_assum `RTC (pure_dda_step xs) j u`
        (mp_tac o ONCE_REWRITE_RULE [RTC_CASES2]) >>
      strip_tac >> fs[pure_dda_step_def]) >>
  drule_all sue_segment_paths >> strip_tac >> rename1 `t < LENGTH (EL u segs)` >>
  `RTC (pure_dda_step (FLAT segs))
      (sue_segment_offset segs (SUC j) - 1) (sue_segment_offset segs (SUC u) - 1)`
    by metis_tac[sue_segments_dda_path] >>
  drule_all sue_segments_use_interval >> strip_tac >>
  `sue_segment_offset segs (SUC u) - 1 <= sue_segment_offset segs (SUC j) - 1 /\
    sue_segment_offset segs (SUC j) - 1 <= sue_segment_offset segs (SUC k) - 1` by
    metis_tac[sue_segment_end_mono] >>
  `sue_segment_offset segs u + t <= sue_segment_offset segs (SUC u) - 1` by
    metis_tac[sue_segment_bounds] >>
  irule (CONJUNCT1 anchored_before_rules) >>
  qexistsl_tac [`sue_segment_offset segs (SUC j) - 1`, `sue_segment_offset segs u + t`] >>
  asm_rewrite_tac[] >>
  metis_tac[RTC_TRANS, sue_segment_bounds, LESS_EQ_TRANS]
QED

Triviality sue_segment_end_before:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\ i < j /\ j < LENGTH xs ==>
  sue_segment_offset segs (SUC i) - 1 < sue_segment_offset segs j
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `SUC (sue_segment_offset segs (SUC i) - 1) = sue_segment_offset segs (SUC i)` by
    metis_tac[sue_segment_bounds, LESS_TRANS] >>
  `SUC i <= j /\ j <= LENGTH segs` by decide_tac >>
  `sue_segment_offset segs (SUC i) <= sue_segment_offset segs j` by
    metis_tac[sue_segment_offset_mono] >>
  decide_tac
QED

Triviality sue_segments_anchor_transport:
  !xs k p v. anchored_before xs k p v ==>
    LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\
    (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
           MEM v s.irs_used_vars) /\
    k < LENGTH xs /\ p < LENGTH xs /\
    MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] /\ MEM v s.irs_used_vars ==>
    !h. h < LENGTH (EL p segs) ==>
      anchored_before (FLAT segs) (sue_segment_offset segs (SUC k) - 1)
        (sue_segment_offset segs p + h) v
Proof
  ho_match_mp_tac anchored_before_ind >> rpt conj_tac
  >- metis_tac[sue_segments_anchor_use] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt strip_tac >> rename1 `d < MIN k p` >>
  `d < k /\ d < p /\ d < LENGTH xs` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
  drule sue_block_segs_shape >> strip_tac >>
  qabbrev_tac `read_pos = sue_segment_offset segs (SUC k) - 1` >>
  qabbrev_tac `def_pos = sue_segment_offset segs (SUC d) - 1` >>
  qabbrev_tac `use_pos = sue_segment_offset segs p + h` >>
  `sue_segment_offset segs k <= read_pos` by
    (`k < LENGTH segs` by simp[] >>
     `EL k segs <> []` by fs[EVERY_EL] >>
     drule_all sue_segment_last_index_shift >> simp[Abbr `read_pos`]) >>
  `def_pos < MIN read_pos use_pos` by
    (`sue_segment_offset segs (SUC d) - 1 < sue_segment_offset segs k /\
      sue_segment_offset segs (SUC d) - 1 < sue_segment_offset segs p` by
        metis_tac[sue_segment_end_before] >>
     simp[MIN_DEF, Abbr `def_pos`, Abbr `use_pos`] >> decide_tac) >>
  `pure_decode_opcode (EL def_pos (FLAT segs)).inst_opcode /\
   MEM v (EL def_pos (FLAT segs)).inst_outputs /\
   SUC def_pos = sue_segment_offset segs (SUC d) /\
   use_pos <= sue_segment_offset segs (SUC p) - 1` by
    (unabbrev_all_tac >> metis_tac[sue_segment_bounds]) >>
  `sue_segment_offset segs (SUC d) <= sue_segment_offset segs p` by
    (`SUC d <= p /\ p <= LENGTH segs` by decide_tac >>
     metis_tac[sue_segment_offset_mono]) >>
  `~writes_between (FLAT segs) v (SUC def_pos) use_pos` by
    (irule sue_segments_protected_interval >>
     qexistsl_tac [`dfg`, `fn`, `fn'`, `SUC d`, `p`, `s`, `xs`] >>
     fs[Abbr `use_pos`] >> decide_tac) >>
  irule (CONJUNCT2 anchored_before_rules) >> qexists_tac `def_pos` >>
  asm_rewrite_tac[] >> gen_tac >> strip_tac >>
  `d < LENGTH segs` by simp[] >>
  `EL d segs <> []` by fs[EVERY_EL] >>
  `LENGTH (EL d segs) - 1 < LENGTH (EL d segs)` by (Cases_on `EL d segs` >> fs[]) >>
  `def_pos = sue_segment_offset segs d + (LENGTH (EL d segs) - 1)` by
    (unabbrev_all_tac >> metis_tac[sue_segment_last_index_shift]) >>
  `MEM (Var w) (EL d xs).inst_operands \/
    ?j. j < LENGTH (EL d segs) - 1 /\
        pure_dda_step (FLAT segs) def_pos (sue_segment_offset segs d + j) /\
        MEM w (EL (sue_segment_offset segs d + j) (FLAT segs)).inst_outputs /\
        ~writes_between (FLAT segs) w (SUC (sue_segment_offset segs d + j)) def_pos /\
        !z. MEM (Var z) (EL (sue_segment_offset segs d + j) (FLAT segs)).inst_operands ==>
            MEM (Var z) (EL d xs).inst_operands` by
    (qpat_assum `def_pos = _` SUBST1_TAC >> irule sue_segment_use_or_copy >> metis_tac[])
  >- (unabbrev_all_tac >> metis_tac[]) >>
  `sue_segment_offset segs d + j < MIN read_pos def_pos` by
    (fs[MIN_DEF] >> decide_tac) >>
  `pure_decode_opcode (EL (sue_segment_offset segs d + j) (FLAT segs)).inst_opcode`
    by metis_tac[pure_dda_step_def] >>
  irule (CONJUNCT2 anchored_before_rules) >>
  qexists_tac `sue_segment_offset segs d + j` >> asm_rewrite_tac[] >>
  `j < LENGTH (EL d segs)` by decide_tac >>
  unabbrev_all_tac >> metis_tac[]
QED

Triviality sue_expand_no_operands:
  i.inst_operands = [] ==> sue_expand_inst_supply dfg s i = ([i],s)
Proof
  Cases_on `i` >>
  simp[sue_expand_inst_supply_def, sue_expand_ops_supply_def, python_stack_operands_def] >>
  rpt strip_tac >> Cases_on `sue_should_skip o'` >>
  simp[instruction_component_equality]
QED

Triviality sue_empty_nop_segment:
  sue_block_seg_rel dfg s fn' i seg /\ i.inst_opcode = NOP /\
  i.inst_operands = [] ==> seg = [i]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[sue_block_seg_rel_def, is_terminator_def] >>
  qpat_x_assum `sue_expand_inst_supply dfg si i = (out,sj)` mp_tac >>
  simp[sue_expand_no_operands] >> strip_tac >> gvs[]
QED

Triviality sue_segment_opcode:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  ir_supply_inst_ok s /\ i < LENGTH xs /\ h < LENGTH (EL i segs) ==>
  (EL (sue_segment_offset segs i + h) (FLAT segs)).inst_opcode = ASSIGN \/
  (EL (sue_segment_offset segs i + h) (FLAT segs)).inst_opcode = (EL i xs).inst_opcode
Proof
  strip_tac >> drule_all sue_read_segments_index >> strip_tac >>
  drule sue_block_seg_shape >> strip_tac >>
  drule_all sue_segment_offset_el >> strip_tac >>
  Cases_on `h < LENGTH (FRONT (EL i segs))`
  >- (`EL h (EL i segs) = EL h (FRONT (EL i segs))` by
        metis_tac[EL_FRONT, NULL_EQ] >>
      fs[EVERY_EL]) >>
  `h = LENGTH (EL i segs) - 1` by (fs[listTheory.LENGTH_FRONT] >> decide_tac) >>
  `EL h (EL i segs) = LAST (EL i segs)` by simp[LAST_EL, PRE_SUB1] >>
  metis_tac[ADD_COMM]
QED

Triviality sue_segments_read_window:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
  LIST_REL (sue_segment_copies fn s) xs segs /\ ir_supply_inst_ok s /\
  (!i v. i < LENGTH xs /\ MEM (Var v) (EL i xs).inst_operands ==>
         MEM v s.irs_used_vars) /\ read_window_anchored xs k m ==>
  read_window_anchored (FLAT segs)
    (sue_segment_offset segs (SUC k) - 1) (sue_segment_offset segs (SUC m) - 1)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `read_window_anchored xs k m`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
  `k < LENGTH xs` by decide_tac >>
  qabbrev_tac `a = sue_segment_offset segs (SUC k) - 1` >>
  qabbrev_tac `b = sue_segment_offset segs (SUC m) - 1` >>
  `a < sue_segment_offset segs m /\ sue_segment_offset segs m <= b` by
    (unabbrev_all_tac >> conj_tac >- metis_tac[sue_segment_end_before] >>
     drule sue_block_segs_shape >> strip_tac >>
     `m < LENGTH segs` by simp[] >>
     `EL m segs <> []` by fs[EVERY_EL] >>
     drule_all sue_segment_last_index_shift >> simp[]) >>
  `a < b` by decide_tac >>
  `b < LENGTH (FLAT segs) /\
    (EL a (FLAT segs)).inst_opcode = (EL k xs).inst_opcode /\
    (EL b (FLAT segs)).inst_opcode = (EL m xs).inst_opcode` by
    (unabbrev_all_tac >> metis_tac[sue_segment_bounds]) >>
  asm_rewrite_tac[read_window_anchored_def] >> gen_tac >> strip_tac >>
  `p < LENGTH (FLAT segs)` by decide_tac >>
  drule sue_segment_interior >> strip_tac >>
  drule sue_block_segs_shape >> strip_tac >>
  `i < LENGTH xs` by metis_tac[] >>
  `k < i /\ i <= m` by
    (conj_tac >> CCONTR_TAC
     >- (`i <= k` by decide_tac >>
         `p <= sue_segment_offset segs (SUC i) - 1` by metis_tac[sue_segment_bounds] >>
         `sue_segment_offset segs (SUC i) - 1 <= a` by
           (unabbrev_all_tac >> metis_tac[sue_segment_end_mono]) >>
         decide_tac) >>
     `m < i` by decide_tac >>
     `b < sue_segment_offset segs i` by
       (unabbrev_all_tac >> metis_tac[sue_segment_end_before]) >>
     decide_tac) >>
  `a < sue_segment_offset segs i` by
    (unabbrev_all_tac >> metis_tac[sue_segment_end_before]) >>
  qpat_x_assum `!u. k < u /\ u <= m ==> _` (mp_tac o Q.SPEC `i`) >>
  impl_tac >- simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `(EL i xs).inst_opcode = NOP`
  >- (`(EL i xs).inst_operands = [] /\ (EL i xs).inst_outputs = []` by
        fs[pure_decode_opcode_def, operand_only_opcode_def] >>
      `sue_block_seg_rel dfg s fn' (EL i xs) (EL i segs)` by metis_tac[LIST_REL_EL_EQN] >>
      `EL i segs = [EL i xs]` by metis_tac[sue_empty_nop_segment] >>
      `j = 0` by fs[] >>
      `EL p (FLAT segs) = EL i xs` by
        metis_tac[sue_segment_offset_el, EL, HD] >>
      simp[]) >>
  conj_tac
  >- (`pure_decode_opcode ASSIGN` by simp[pure_decode_opcode_def, operand_only_opcode_def] >>
      metis_tac[sue_segment_opcode]) >>
  gen_tac >> strip_tac >>
  `MEM (Var v) (EL (sue_segment_offset segs i + j) (FLAT segs)).inst_operands` by metis_tac[] >>
  Q.SUBGOAL_THEN `pure_decode_opcode (EL i xs).inst_opcode \/
    MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` assume_tac
  >- fs[] >>
  drule_all sue_segment_use_or_copy >> disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (qpat_x_assum `!v. MEM (Var v) (EL i xs).inst_operands ==> _` drule >>
      disch_then (DISJ_CASES_THEN strip_assume_tac)
      >- (disj1_tac >> rename1 `k <= d` >>
          qexists_tac `sue_segment_offset segs (SUC d) - 1` >>
          `sue_segment_offset segs (SUC d) - 1 < sue_segment_offset segs i` by
            metis_tac[sue_segment_end_before] >>
          `a <= sue_segment_offset segs (SUC d) - 1` by
            (unabbrev_all_tac >> metis_tac[sue_segment_end_mono, LESS_TRANS]) >>
          `(EL (sue_segment_offset segs (SUC d) - 1) (FLAT segs)).inst_outputs =
            (EL d xs).inst_outputs` by metis_tac[sue_segment_bounds, LESS_TRANS] >>
          simp[] >> decide_tac) >>
      disj2_tac >> unabbrev_all_tac >> metis_tac[sue_segments_anchor_transport]) >>
  disj1_tac >> rename1 `h < j` >>
  qexists_tac `sue_segment_offset segs i + h` >> simp[] >> decide_tac
QED

Theorem sue_segments_read_window_anchored:
  MEM bb fn.fn_blocks /\ ir_supply_inst_ok supply /\
  set (fn_ir_vars fn) SUBSET set supply.irs_used_vars /\
  LIST_REL (sue_block_seg_rel (dfg_build_function fn) supply fn') bb.bb_instructions segs /\
  LIST_REL (sue_segment_copies fn supply) bb.bb_instructions segs /\
  read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored (FLAT segs)
    (sue_segment_offset segs (SUC k) - 1)
    (sue_segment_offset segs (SUC m) - 1)
Proof
  strip_tac >> irule sue_segments_read_window >>
  goal_assum (drule_at Any) >>
  qexistsl_tac [`dfg_build_function fn`, `fn`, `fn'`, `supply`] >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  `v IN set (fn_ir_vars fn)` by
    (simp[irSupplyTheory.fn_ir_vars_member] >> metis_tac[EL_MEM, operand_var_in_inst_uses]) >>
  fs[SUBSET_DEF]
QED

Triviality sue_decode_operand_defined:
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (decode_fault_at inst u \/ ?u1. step_inst_base inst u = OK u1) /\
  MEM (Var v) inst.inst_operands ==> v IN FDOM u.vs_vars
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `decode_fault_at _ _ \/ _` DISJ_CASES_TAC
  >- (gvs[decode_fault_at_def, eval_operand_def, lookup_var_def, FLOOKUP_DEF] >>
      metis_tac[optionTheory.NOT_NONE_SOME]) >>
  Cases_on `inst.inst_opcode` >>
  fs[pure_decode_opcode_def, operand_only_opcode_def] >>
  qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
  simp[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def, exec_pure3_def,
       AllCaseEqs()] >>
  strip_tac >> gvs[eval_operand_def, lookup_var_def, FLOOKUP_DEF] >>
  metis_tac[optionTheory.NOT_NONE_SOME]
QED

Triviality sue_decode_prepend_assigns:
  !assigns t w tail.
    EVERY (\a. a.inst_opcode = ASSIGN) assigns /\
    run_insts 0 C assigns t = OK w /\ pure_decode_run tail w ==>
    pure_decode_run (assigns ++ tail) t
Proof
  Induct >> simp[run_insts_def] >> rpt gen_tac >> strip_tac >>
  `step_inst 0 C h t = step_inst_base h t` by simp[Once step_inst_def] >>
  Cases_on `step_inst_base h t` >> gvs[] >>
  rename1 `pure_decode_run (h::(assigns ++ tail)) t` >>
  rename1 `step_inst_base h t = OK t1` >>
  `pure_decode_run (assigns ++ tail) t1` by metis_tac[] >>
  once_rewrite_tac[pure_decode_run_def] >>
  disj2_tac >> simp[pure_decode_opcode_def, operand_only_opcode_def] >>
  irule pure_decode_run_execution_equiv >>
  qexistsl_tac [`{}:string set`, `t1`] >>
  simp[execution_equiv_def, lookup_var_def]
QED

Triviality sue_decode_operand_agreement:
  sue_state_rel P u t /\ (!v. MEM (Var v) ops ==> v IN P) ==>
  LIST_REL (\op op'. eval_operand op u = eval_operand op' t) ops ops
Proof
  simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
  sym_tac >> irule sue_state_rel_eval_operand >>
  qexists_tac `P` >> simp[] >> metis_tac[EL_MEM]
QED

Triviality sue_decode_segment:
  ir_supply_inst_ok s /\ P SUBSET set s.irs_used_vars /\
  sue_expand_inst_supply dfg s inst = (segment,s') /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\ inst_wf inst /\
  (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
  (decode_fault_at inst u \/ ?u1. step_inst_base inst u = OK u1) /\
  sue_state_rel P u t ==>
  ?copies i' w.
     segment = copies ++ [i'] /\
     EVERY (\a. a.inst_opcode = ASSIGN) copies /\ run_insts 0 C copies t = OK w /\
     (decode_fault_at inst u ==> decode_fault_at i' w) /\
     (!u1. step_inst_base inst u = OK u1 ==>
       ?w1. step_inst_base i' w = OK w1 /\ sue_state_rel P u1 w1) /\
     (pure_decode_opcode i'.inst_opcode \/ i'.inst_opcode = ASSERT)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_alloca_op inst.inst_opcode /\ inst.inst_opcode <> INVOKE` by
    (Cases_on `inst.inst_opcode` >>
     gvs[pure_decode_opcode_def, operand_only_opcode_def, is_alloca_op_def]) >>
  Cases_on `sue_should_skip inst.inst_opcode`
  >- (`decode_fault_at inst u ==> decode_fault_at inst t` by
        metis_tac[sue_decode_operand_agreement, read_window_paired_fault] >>
      `!u1. step_inst_base inst u = OK u1 ==>
         ?w1. step_inst_base inst t = OK w1 /\ sue_state_rel P u1 w1` by
        (rpt strip_tac >> drule_all sue_step_inst_preserves >>
         disch_then (qspecl_then [`0`, `C`] mp_tac) >>
         Cases_on `step_inst_base inst t` >>
         gvs[step_inst_non_invoke, sue_result_rel_def, lift_result_def]) >>
      gvs[sue_expand_inst_supply_def] >> qexists_tac `t` >> simp[run_insts_def]) >>
  qabbrev_tac `stored = python_stack_operands inst.inst_opcode inst.inst_operands` >>
  qabbrev_tac `ist = inst with inst_operands := stored` >>
  Cases_on `sue_expand_ops_supply dfg ist s stored 0` >> PairCases_on `r` >>
  rename1 `sue_expand_ops_supply dfg ist s stored 0 = (copies,ops,final_supply)` >>
  `stored = DROP 0 ist.inst_operands` by simp[Abbr `ist`] >>
  `!v. MEM (Var v) stored ==> v IN P` by simp[Abbr `stored`] >>
  `(!a v. MEM a copies /\ a.inst_operands = [Var v] ==> v IN FDOM u.vs_vars) /\
   EVERY (\a. a.inst_opcode = ASSIGN) copies` by
    (drule_all sue_expand_ops_supply_copies >>
     rw[EVERY_MEM, Abbr `stored`] >>
     metis_tac[sue_decode_operand_defined, operand_11, CONS_11]) >>
  drule_all sue_expand_ops_supply_sim >>
  disch_then (qspecl_then [`0`, `C`] strip_assume_tac) >>
  qabbrev_tac `i' = inst with inst_operands := python_stack_operands inst.inst_opcode ops` >>
  `segment = copies ++ [i']` by
    fs[sue_expand_inst_supply_def, Abbr `ist`, Abbr `stored`, Abbr `i'`] >>
  `LIST_REL (\op nop. eval_operand nop uu = eval_operand op u)
     inst.inst_operands i'.inst_operands` by
    (`LENGTH ops = LENGTH inst.inst_operands` by
       (drule sue_expand_ops_supply_length >> simp[Abbr `stored`]) >>
     qpat_x_assum `LIST_REL _ stored ops` mp_tac >>
     simp[Abbr `i'`, Abbr `stored`, sue_stack_operands_rel]) >>
  `i'.inst_opcode = inst.inst_opcode` by simp[Abbr `i'`] >>
  `decode_fault_at inst u ==> decode_fault_at i' uu` by
    (strip_tac >> irule read_window_paired_fault >>
     qexistsl_tac [`inst`, `u`] >> fs[LIST_REL_EL_EQN]) >>
  `sue_result_rel P (step_inst 0 C inst u) (step_inst 0 C i' uu)` by
    (`sue_result_rel P (step_inst 0 C inst u) (step_inst 0 C (LAST segment) uu)`
       suffices_by simp[LAST_APPEND_CONS] >>
     irule sue_expand_inst_supply_step_values >>
     simp[LAST_APPEND_CONS] >> metis_tac[]) >>
  qexistsl [`copies`, `i'`, `uu`] >> simp[] >> rpt strip_tac >>
  Cases_on `step_inst_base i' uu` >>
  gvs[step_inst_non_invoke, sue_result_rel_def, lift_result_def]
QED

Triviality sue_decode_run_segments:
  !xs segs u t.
    LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\
    ir_supply_inst_ok s /\ P SUBSET set s.irs_used_vars /\
    EVERY (\inst. inst_wf inst /\ (!v. MEM (Var v) inst.inst_operands ==> v IN P)) xs /\
    sue_state_rel P u t /\ pure_decode_run xs u ==>
    pure_decode_run (FLAT segs) t
Proof
  Induct >- simp[pure_decode_run_def] >>
  Cases_on `segs` >> simp[] >> rpt gen_tac >> strip_tac >>
  rename1 `pure_decode_run (inst::xs) u` >>
  rename1 `sue_state_rel P u target` >>
  rename1 `sue_block_seg_rel dfg s fn' inst seg` >>
  Cases_on `inst.inst_opcode = NOP`
  >- (`inst.inst_operands = [] /\ inst.inst_outputs = [] /\
        pure_decode_run xs (u with vs_inst_idx := SUC u.vs_inst_idx)` by
        (qpat_assum `pure_decode_run (inst::xs) u` (mp_tac o ONCE_REWRITE_RULE [pure_decode_run_def]) >>
         simp[decode_fault_at_def, pure_decode_opcode_def, operand_only_opcode_def, step_inst_base_opcode_eqs]) >>
      `seg = [inst]` by metis_tac[sue_empty_nop_segment] >>
      simp[Once pure_decode_run_def, decode_fault_at_def, step_inst_base_opcode_eqs] >>
      first_x_assum irule >> simp[] >>
      qexists_tac `u with vs_inst_idx := SUC u.vs_inst_idx` >>
      fs[sue_state_rel_def]) >>
  Q.SUBGOAL_THEN `pure_decode_opcode inst.inst_opcode \/
    MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` assume_tac
  >- (qpat_assum `pure_decode_run (inst::xs) u`
        (mp_tac o ONCE_REWRITE_RULE [pure_decode_run_def]) >>
      simp[decode_fault_at_def] >> metis_tac[]) >>
  drule_all sue_read_segment_expansion >> strip_tac >>
  `P SUBSET set si.irs_used_vars` by
    fs[sue_supply_extends_def, SUBSET_DEF] >>
  Q.SUBGOAL_THEN `(pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) /\
    (decode_fault_at inst u \/ ?u1. step_inst_base inst u = OK u1)` assume_tac
  >- (qpat_assum `pure_decode_run (inst::xs) u`
        (mp_tac o ONCE_REWRITE_RULE [pure_decode_run_def]) >>
      simp[decode_fault_at_def] >> metis_tac[]) >>
  `?copies i' w. seg = copies ++ [i'] /\
      EVERY (\a. a.inst_opcode = ASSIGN) copies /\ run_insts 0 C copies target = OK w /\
      (decode_fault_at inst u ==> decode_fault_at i' w) /\
      (!u1. step_inst_base inst u = OK u1 ==>
        ?w1. step_inst_base i' w = OK w1 /\ sue_state_rel P u1 w1) /\
      (pure_decode_opcode i'.inst_opcode \/ i'.inst_opcode = ASSERT)` by
    (irule sue_decode_segment >> fs[] >>
     qexistsl [`dfg`, `si`, `sf`] >> fs[]) >>
  qpat_assum `seg = copies ++ [i']`
    (fn th => PURE_REWRITE_TAC [th, GSYM APPEND_ASSOC, APPEND]) >>
  irule sue_decode_prepend_assigns >> simp[] >>
  qexistsl_tac [`C`, `w`] >> simp[] >>
  once_rewrite_tac[pure_decode_run_def] >>
  Cases_on `decode_fault_at inst u` >> simp[] >>
  fs[pure_decode_run_def] >>
  rename1 `step_inst_base inst u = OK u1` >>
  `?w1. step_inst_base i' w = OK w1 /\ sue_state_rel P u1 w1` by metis_tac[] >>
  disj2_tac >> qexists_tac `w1` >> simp[] >>
  first_x_assum irule >> simp[] >>
  qexists_tac `u1 with vs_inst_idx := SUC u.vs_inst_idx` >>
  fs[sue_state_rel_def]
QED

Triviality sue_decode_window_slice:
  k <= j /\ j < LENGTH segs ==>
  TAKE (sue_segment_offset segs (SUC j) - sue_segment_offset segs k)
       (DROP (sue_segment_offset segs k) (FLAT segs)) =
  FLAT (TAKE (SUC j - k) (DROP k segs))
Proof
  strip_tac >>
  `TAKE (SUC j) segs = TAKE k segs ++ TAKE (SUC j - k) (DROP k segs)` by
    (`k + (SUC j - k) = SUC j` by decide_tac >>
     metis_tac[TAKE_SUM]) >>
  `FLAT segs = FLAT (TAKE k segs) ++
      (FLAT (TAKE (SUC j - k) (DROP k segs)) ++
       FLAT (DROP (SUC j - k) (DROP k segs)))` by
    metis_tac[TAKE_DROP, FLAT_APPEND] >>
  simp[sue_segment_offset_def, FLAT_APPEND] >>
  qpat_x_assum `FLAT segs = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[DROP_APPEND, DROP_LENGTH_TOO_LONG, TAKE_APPEND1]
QED

Theorem sue_decode_window_run:
  LIST_REL (sue_block_seg_rel dfg s fn') xs segs /\ k < m /\ m < LENGTH xs /\
  ir_supply_inst_ok s /\ P SUBSET set s.irs_used_vars /\
  EVERY (\inst. inst_wf inst /\ (!v. MEM (Var v) inst.inst_operands ==> v IN P)) xs /\
  sue_state_rel P u t /\ pure_decode_run (TAKE (m - k) (DROP (SUC k) xs)) u ==>
  pure_decode_run
    (TAKE (sue_segment_offset segs (SUC m) - sue_segment_offset segs (SUC k))
          (DROP (sue_segment_offset segs (SUC k)) (FLAT segs))) t
Proof
  strip_tac >> drule sue_block_segs_shape >> strip_tac >>
  `SUC k <= m /\ m < LENGTH segs` by decide_tac >>
  drule_all sue_decode_window_slice >> strip_tac >>
  `SUC m - SUC k = m - k` by decide_tac >>
  simp[] >> irule sue_decode_run_segments >>
  qexistsl [`P`, `dfg`, `fn'`, `s`, `u`, `TAKE (m - k) (DROP (SUC k) xs)`] >>
  simp[LIST_REL_TAKE, LIST_REL_DROP, EVERY_TAKE, EVERY_DROP]
QED
