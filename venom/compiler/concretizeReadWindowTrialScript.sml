Theory concretizeReadWindowTrial
Ancestors
  readWindowTransportTrial decodeAbortDefs concretizeLayoutBlockPairing
  concretizeMemLocDefs concretizeStepStructure
  passTransform passSharedDefs venomInst finite_map list rich_list arithmetic

Triviality concretize_window_opcode:
  pure_decode_opcode inst.inst_opcode \/ MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT] ==>
  concretize_inst_with_positions p inst = inst /\ inst.inst_opcode <> NOP
Proof
  simp[concretize_inst_with_positions_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  strip_tac >> gvs[]
QED

Triviality concretize_output_source:
  MEM v (concretize_inst_with_positions p inst).inst_outputs ==> MEM v inst.inst_outputs
Proof
  simp[concretize_inst_with_positions_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs[mk_assign_inst_def, mk_nop_inst_def]
QED

Triviality layout_rank_mono:
  i <= j ==> layout_filter_rank R P xs i <= layout_filter_rank R P xs j
Proof
  strip_tac >>
  `j = i + (j - i)` by decide_tac >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[layout_filter_rank_def, TAKE_SUM, MAP_APPEND, FILTER_APPEND_DISTRIB]
QED

Triviality concretize_no_write_interval:
  R = concretize_inst_with_positions p /\ P = (\i. i.inst_opcode <> NOP) /\
  ys = FILTER P (MAP R xs) /\ pos = layout_filter_rank R P xs /\
  lo <= hi /\ hi < LENGTH xs /\ ~writes_between xs v lo hi ==>
  ~writes_between ys v (pos lo) (pos hi)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
  rename1 `pos lo <= t` >>
  qabbrev_tac `mid = TAKE (hi - lo) (DROP lo xs)` >>
  `TAKE hi xs = TAKE lo xs ++ mid` by
    (simp[Abbr `mid`, GSYM TAKE_SUM] >> `lo + (hi - lo) = hi` by decide_tac >> simp[]) >>
  `FILTER P (MAP R (TAKE hi xs)) =
    FILTER P (MAP R (TAKE lo xs)) ++ FILTER P (MAP R mid)` by
    (qpat_assum `TAKE hi xs = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[MAP_APPEND, FILTER_APPEND_DISTRIB]) >>
  `ys = FILTER P (MAP R (TAKE hi xs)) ++ FILTER P (MAP R (DROP hi xs))` by
    metis_tac[TAKE_DROP, MAP_APPEND, FILTER_APPEND_DISTRIB] >>
  `pos lo = LENGTH (FILTER P (MAP R (TAKE lo xs))) /\
    pos hi = LENGTH (FILTER P (MAP R (TAKE hi xs)))` by
    (qpat_assum `pos = _` (fn th => PURE_REWRITE_TAC [th, layout_filter_rank_def]) >> simp[]) >>
  `t - pos lo < LENGTH (FILTER P (MAP R mid))` by
    (qpat_x_assum `pos hi = _` mp_tac >>
     qpat_assum `FILTER P (MAP R (TAKE hi xs)) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     PURE_REWRITE_TAC [LENGTH_APPEND] >> decide_tac) >>
  `EL t ys = EL t (FILTER P (MAP R (TAKE hi xs)))` by
    (`t < LENGTH (FILTER P (MAP R (TAKE hi xs)))` by decide_tac >>
     metis_tac[EL_APPEND1]) >>
  `EL t ys = EL (t - pos lo) (FILTER P (MAP R mid))` by
    (`t = LENGTH (FILTER P (MAP R (TAKE lo xs))) + (t - pos lo)` by decide_tac >>
     metis_tac[EL_APPEND2]) >>
  `MEM (EL t ys) (FILTER P (MAP R mid))` by metis_tac[EL_MEM] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [MEM_FILTER, MEM_MAP]) >>
  rename1 `MEM inst mid` >>
  `MEM v inst.inst_outputs` by metis_tac[concretize_output_source] >>
  qpat_x_assum `MEM inst mid` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `n < LENGTH mid` >>
  `n < hi - lo /\ EL n mid = EL (n + lo) xs` by
    (qpat_x_assum `n < LENGTH mid` mp_tac >>
     simp[Abbr `mid`, LENGTH_TAKE_EQ, EL_TAKE, EL_DROP] >> decide_tac) >>
  qpat_x_assum `~writes_between xs v lo hi` mp_tac >>
  PURE_REWRITE_TAC [writes_between_def, NOT_CLAUSES] >>
  `lo <= n + lo /\ n + lo < hi /\ n + lo < LENGTH xs` by decide_tac >>
  metis_tac[]
QED

Triviality concretize_window_insts:
  R = concretize_inst_with_positions p /\ P = (\i. i.inst_opcode <> NOP) /\
  ys = FILTER P (MAP R xs) /\ pos = layout_filter_rank R P xs /\
  read_window_anchored xs k m ==>
  read_window_anchored ys (pos k) (pos m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`,
      `protected` |-> `FLAT (MAP (\i. inst_uses i) xs)`] read_window_kept_positions) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  `!i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
        pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\ pos (SUC i) = SUC (pos i)` by
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     `R (EL i xs) = EL i xs /\ P (R (EL i xs))` by
       (mp_tac (Q.INST [`inst` |-> `EL i xs`] concretize_window_opcode) >> simp[]) >>
     mp_tac (Q.INST [`k` |-> `i`]
       (INST_TYPE [alpha |-> ``:instruction``, beta |-> ``:instruction``]
         layout_filter_rank_lookup)) >>
     mp_tac (Q.INST [`k` |-> `i`]
       (INST_TYPE [alpha |-> ``:instruction``, beta |-> ``:instruction``]
         layout_filter_rank_step)) >>
     simp[]) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- simp[]
      >- (rpt strip_tac >>
          `SUC i <= j` by decide_tac >>
          `pos (SUC i) <= pos j` by metis_tac[layout_rank_mono] >>
          `pos (SUC i) = SUC (pos i)` by metis_tac[] >> decide_tac)
      >- first_assum ACCEPT_TAC
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i xs` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> rpt strip_tac >> metis_tac[concretize_no_write_interval]) >>
  disch_then ACCEPT_TAC
QED

Triviality concretize_window_lookup:
  !bs bb. lookup_block lbl bs = SOME bb ==>
    lookup_block lbl
      (MAP (\b. clear_nops_block (block_map_transform (concretize_inst_with_positions p) b)) bs) =
    SOME (clear_nops_block (block_map_transform (concretize_inst_with_positions p) bb))
Proof
  Induct >> simp[lookup_block_def, FIND_thm, concretize_positions_block_label] >>
  rpt gen_tac >> Cases_on `h.bb_label = lbl` >> fs[lookup_block_def]
QED

Theorem concretize_function_read_window_anchored:
  fn'.fn_blocks = (concretize_function_with_positions positions fn).fn_blocks /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m ==>
  ?bb' k' m'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    layout_block_pair positions bb bb' k k' /\
    layout_block_pair positions bb bb' m m' /\
    read_window_anchored bb'.bb_instructions k' m'
Proof
  strip_tac >>
  drule concretize_window_lookup >> disch_then (qspec_then `positions` assume_tac) >>
  fs[concretize_positions_blocks, layout_block_pair_def,
     clear_nops_block_def, block_map_transform_def] >>
  mp_tac (Q.INST [`p` |-> `positions`, `xs` |-> `bb.bb_instructions`,
      `R` |-> `concretize_inst_with_positions positions`,
      `P` |-> `\i. i.inst_opcode <> NOP`,
      `ys` |-> `FILTER (\i. i.inst_opcode <> NOP)
                 (MAP (concretize_inst_with_positions positions) bb.bb_instructions)`,
      `pos` |-> `layout_filter_rank (concretize_inst_with_positions positions)
                  (\i. i.inst_opcode <> NOP) bb.bb_instructions`] concretize_window_insts) >>
  simp[]
QED
