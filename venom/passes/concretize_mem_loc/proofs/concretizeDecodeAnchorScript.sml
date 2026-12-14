Theory concretizeDecodeAnchor
Ancestors
  concretizePtrLedgerAlignment concretizeMemLocDefs concretizeStepStructure
  readWindowTransport decodeAbortDefs passSharedDefs venomInst list rich_list arithmetic relation option

Theorem decode_alignment_order[local]:
  ptr_ledger_block_alignment positions src tgt indices /\
  i < LENGTH tgt /\ j < LENGTH tgt ==>
  (EL i indices < EL j indices <=> i < j)
Proof
  strip_tac >>
  `LENGTH tgt = LENGTH indices` by metis_tac[ptr_ledger_alignment_cursor] >>
  eq_tac >> strip_tac
  >- (Cases_on `i < j` >> simp[] >>
      Cases_on `i = j` >> fs[] >>
      `j < i` by decide_tac >>
      metis_tac[ptr_ledger_alignment_order, LESS_ANTISYM]) >>
  metis_tac[ptr_ledger_alignment_order]
QED

Theorem decode_alignment_retains[local]:
  ptr_ledger_block_alignment positions src tgt indices /\ i < LENGTH src /\
  (pure_decode_opcode (EL i src).inst_opcode \/
   (EL i src).inst_opcode = ASSERT \/
   MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3]) ==>
  ?it. it < LENGTH tgt /\ EL it indices = i /\ EL it tgt = EL i src
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(EL i src).inst_opcode <> ALLOCA /\ (EL i src).inst_opcode <> NOP` by
    fs[pure_decode_opcode_def, operand_only_opcode_def, MEM] >>
  `concretize_inst_with_positions positions (EL i src) = EL i src` by
    simp[concretize_positions_unchanged] >>
  `(concretize_inst_with_positions positions (EL i src)).inst_opcode <> NOP` by fs[] >>
  drule_all ptr_ledger_alignment_source >> strip_tac >>
  qexists_tac `j` >>
  metis_tac[ptr_ledger_alignment_cursor]
QED

Theorem decode_alignment_same_inst[local]:
  ptr_ledger_block_alignment positions src tgt indices /\ i < LENGTH tgt /\
  (pure_decode_opcode (EL (EL i indices) src).inst_opcode \/
   (EL (EL i indices) src).inst_opcode = ASSERT \/
   MEM (EL (EL i indices) src).inst_opcode [MLOAD; ILOAD; SHA3]) ==>
  EL i tgt = EL (EL i indices) src
Proof
  strip_tac >>
  `(EL (EL i indices) src).inst_opcode <> ALLOCA` by
    fs[pure_decode_opcode_def, operand_only_opcode_def, MEM] >>
  drule ptr_ledger_alignment_cursor >> strip_tac >>
  res_tac >> simp[concretize_positions_unchanged]
QED

Theorem decode_alignment_writes[local]:
  ptr_ledger_block_alignment positions src tgt indices /\ i < LENGTH tgt /\
  MEM v (EL i tgt).inst_outputs ==> MEM v (EL (EL i indices) src).inst_outputs
Proof
  strip_tac >>
  `EL i tgt = concretize_inst_with_positions positions (EL (EL i indices) src)` by
    metis_tac[ptr_ledger_alignment_cursor] >>
  qpat_x_assum `MEM v _` mp_tac >> asm_rewrite_tac[] >>
  qspec_tac (`EL (EL i indices) src`,`inst`) >>
  rpt (pop_assum kall_tac) >> gen_tac >>
  Cases_on `inst.inst_opcode = ALLOCA` >> simp[concretize_inst_with_positions_def] >>
  Cases_on `inst.inst_outputs` >> simp[] >>
  rename1 `inst.inst_outputs = out::rest` >> Cases_on `rest` >> simp[] >>
  Cases_on `FLOOKUP positions (Allocation inst.inst_id)` >>
  simp[mk_nop_inst_def, mk_assign_inst_def]
QED

Theorem decode_alignment_gap_writes[local]:
  ptr_ledger_block_alignment positions src tgt indices /\
  j < LENGTH tgt /\ i < LENGTH tgt /\
  ~writes_between src v (SUC (EL j indices)) (EL i indices) ==>
  ~writes_between tgt v (SUC j) i
Proof
  strip_tac >> spose_not_then (strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  rename1 `SUC j <= w` >>
  `j < w` by decide_tac >>
  `SUC (EL j indices) <= EL w indices /\ EL w indices < EL i indices` by
    (`EL j indices < EL w indices /\ EL w indices < EL i indices` by
       metis_tac[decode_alignment_order] >>
     decide_tac) >>
  `writes_between src v (SUC (EL j indices)) (EL i indices)` by
    (PURE_REWRITE_TAC [writes_between_def] >> qexists_tac `EL w indices` >>
     asm_rewrite_tac[] >> metis_tac[decode_alignment_writes, ptr_ledger_alignment_cursor]) >>
  fs[]
QED

Theorem decode_alignment_interval_writes[local]:
  ptr_ledger_block_alignment positions src tgt indices /\
  j < LENGTH tgt /\ i < LENGTH tgt /\
  ~writes_between src v (MIN (EL j indices) (EL i indices))
                       (MAX (EL j indices) (EL i indices)) ==>
  ~writes_between tgt v (MIN j i) (MAX j i)
Proof
  strip_tac >> spose_not_then (strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  rename1 `MIN j i <= w` >>
  `!a b. a < LENGTH tgt /\ b < LENGTH tgt ==>
       (EL a indices < EL b indices <=> a < b)` by
    metis_tac[decode_alignment_order] >>
  `MIN (EL j indices) (EL i indices) <= EL w indices /\
   EL w indices < MAX (EL j indices) (EL i indices)` by
    (Cases_on `j <= i` >> fs[MIN_DEF, MAX_DEF, GSYM NOT_LESS]) >>
  `writes_between src v (MIN (EL j indices) (EL i indices))
                        (MAX (EL j indices) (EL i indices))` by
    (PURE_REWRITE_TAC [writes_between_def] >> qexists_tac `EL w indices` >>
     asm_rewrite_tac[] >> metis_tac[decode_alignment_writes, ptr_ledger_alignment_cursor]) >>
  fs[]
QED

Theorem concretize_anchored_before[local]:
  anchored_before src k p v /\
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ pt < LENGTH tgt /\
  EL kt indices = k /\ EL pt indices = p /\
  (pure_decode_opcode (EL k src).inst_opcode \/
    MEM (EL k src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  (pure_decode_opcode (EL p src).inst_opcode \/
    MEM (EL p src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
  anchored_before tgt kt pt v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `rank = \i. LENGTH (FILTER (\inst. inst.inst_opcode <> NOP)
    (MAP (concretize_inst_with_positions positions) (TAKE i src)))` >>
  `!i. i < LENGTH tgt ==> rank (EL i indices) = i` by
    (rpt strip_tac >> simp[Abbr `rank`] >>
     metis_tac[ptr_ledger_alignment_cursor, ptr_ledger_alignment_prefix_count]) >>
  `!i. i < LENGTH src /\
        (pure_decode_opcode (EL i src).inst_opcode \/
         MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
    rank i < LENGTH tgt /\ EL (rank i) indices = i /\ EL (rank i) tgt = EL i src` by
    (rpt strip_tac >>
     `?j. j < LENGTH tgt /\ EL j indices = i /\ EL j tgt = EL i src` by
       metis_tac[decode_alignment_retains, MEM] >>
     metis_tac[]) >>
  `rank k = kt /\ rank p = pt /\ k < LENGTH src /\ p < LENGTH src` by
    metis_tac[ptr_ledger_alignment_cursor] >>
  mp_tac (BETA_RULE (Q.INST [`ys` |-> `tgt`, `pos` |-> `rank`,
    `ready` |-> `\i. i < LENGTH src /\
      (pure_decode_opcode (EL i src).inst_opcode \/
       MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`,
    `protected` |-> `v :: FLAT (MAP inst_uses src)`]
    (Q.SPECL [`src`, `k`, `p`, `v`] map_window_anchors))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac
  >- (rpt conj_tac
      >- (rpt strip_tac >> metis_tac[decode_alignment_order])
      >- metis_tac[]
      >- (simp[] >> metis_tac[])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          disj2_tac >> qexists_tac `EL i src` >> simp[EL_MEM, operand_var_in_inst_uses])
      >- (rpt strip_tac >> metis_tac[decode_alignment_gap_writes])
      >- (rpt strip_tac >> metis_tac[decode_alignment_interval_writes])
      >> simp[]) >>
  asm_rewrite_tac[]
QED

Theorem concretize_read_window_anchored:
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ mt < LENGTH tgt /\
  read_window_anchored src (EL kt indices) (EL mt indices) ==>
  read_window_anchored tgt kt mt
Proof
  strip_tac >>
  qpat_x_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  REWRITE_TAC [read_window_anchored_def] >>
  `EL kt tgt = EL (EL kt indices) src /\ EL mt tgt = EL (EL mt indices) src` by
    metis_tac[decode_alignment_same_inst] >>
  `kt < mt` by metis_tac[decode_alignment_order] >>
  asm_rewrite_tac[] >> qx_gen_tac `pt` >> strip_tac >>
  `pt < LENGTH tgt` by decide_tac >>
  `EL kt indices < EL pt indices /\ EL pt indices <= EL mt indices` by
    metis_tac[decode_alignment_order, NOT_LESS] >>
  qpat_assum `!p. EL kt indices < p /\ _ ==> _`
    (qspec_then `EL pt indices` mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EL pt tgt = EL (EL pt indices) src` by metis_tac[decode_alignment_same_inst] >>
  asm_rewrite_tac[] >> gen_tac >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac)
  >- (`i < LENGTH src` by metis_tac[ptr_ledger_alignment_cursor, LESS_TRANS] >>
      `pure_decode_opcode (EL i src).inst_opcode \/
        (EL i src).inst_opcode = ASSERT \/
        MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3]` by
        (Cases_on `i = EL kt indices` >> fs[] >>
         `EL kt indices < i /\ i <= EL mt indices` by decide_tac >>
         metis_tac[]) >>
      `?it. it < LENGTH tgt /\ EL it indices = i /\ EL it tgt = EL i src` by
        metis_tac[decode_alignment_retains] >>
      disj1_tac >> qexists_tac `it` >>
      metis_tac[decode_alignment_order, NOT_LESS]) >>
  disj2_tac >>
  `pure_decode_opcode (EL (EL pt indices) src).inst_opcode \/
   MEM (EL (EL pt indices) src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` by
    fs[MEM] >>
  metis_tac[concretize_anchored_before, MEM]
QED

Theorem concretize_read_window_anchored_offset:
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ EL kt indices = k /\
  read_window_anchored src k m ==>
  read_window_anchored tgt kt (kt + (m - k))
Proof
  strip_tac >>
  qpat_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `?mt. mt < LENGTH tgt /\ EL mt indices = m /\ EL mt tgt = EL m src` by
    metis_tac[decode_alignment_retains] >>
  qabbrev_tac `window = TAKE (m-k) (DROP k src)` >>
  `LENGTH window = m-k` by (simp[Abbr `window`, LENGTH_TAKE_EQ] >> decide_tac) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA /\ i.inst_opcode <> NOP) window` by
    (simp[Abbr `window`, EVERY_EL, EL_TAKE, EL_DROP] >>
     qx_gen_tac `j` >> strip_tac >>
     `j < m-k /\ k+j < LENGTH src` by decide_tac >>
     asm_simp_tac std_ss [EL_TAKE, EL_DROP] >>
     Cases_on `j = 0` >- fs[MEM] >>
     `k < k+j /\ k+j <= m` by decide_tac >>
     qpat_x_assum `!p. k < p /\ _ ==> _` (qspec_then `k+j` mp_tac) >>
     simp[pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >> gvs[]) >>
  `MAP (concretize_inst_with_positions positions) window = window` by
    (irule LIST_EQ >> simp[EL_MAP] >> rpt strip_tac >>
     irule concretize_positions_unchanged >> fs[EVERY_EL]) >>
  `FILTER (\i. i.inst_opcode <> NOP) window = window` by
    fs[FILTER_EQ_ID, EVERY_MEM] >>
  `TAKE m src = TAKE k src ++ window` by
    (`LENGTH (TAKE k src) = k` by
       simp[LENGTH_TAKE_EQ, LESS_IMP_LESS_OR_EQ, LESS_TRANS] >>
     CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [GSYM (Q.SPECL [`k`,`src`] TAKE_DROP)]))) >>
     simp[Abbr `window`, listTheory.TAKE_APPEND2]) >>
  `LENGTH tgt = LENGTH indices` by metis_tac[ptr_ledger_alignment_cursor] >>
  `LENGTH (FILTER (\i. i.inst_opcode <> NOP)
     (MAP (concretize_inst_with_positions positions) (TAKE k src))) = kt` by
    metis_tac[ptr_ledger_alignment_prefix_count] >>
  `LENGTH (FILTER (\i. i.inst_opcode <> NOP)
     (MAP (concretize_inst_with_positions positions) (TAKE m src))) = mt` by
    metis_tac[ptr_ledger_alignment_prefix_count] >>
  `mt = kt + (m-k)` by
    (qpat_assum `TAKE m src = _` (fn th =>
       qpat_x_assum `LENGTH (FILTER _ (MAP _ (TAKE m src))) = mt`
         (mp_tac o PURE_REWRITE_RULE [th, MAP_APPEND, FILTER_APPEND, LENGTH_APPEND])) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  metis_tac[concretize_read_window_anchored]
QED
