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

Triviality decode_rank_kept_suc:
  i < LENGTH xs /\ (EL i xs).inst_opcode <> NOP ==>
  LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) (TAKE (SUC i) xs)) =
  SUC (LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) (TAKE i xs)))
Proof
  simp[TAKE_SUC_BY_TAKE, SNOC_APPEND, FILTER_APPEND]
QED

Triviality decode_rank_mono:
  i <= j /\ j <= LENGTH xs ==>
  LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) (TAKE i xs)) <=
  LENGTH (FILTER (\inst. inst.inst_opcode <> NOP) (TAKE j xs))
Proof
  strip_tac >>
  `TAKE j xs = TAKE i xs ++ TAKE (j-i) (DROP i xs)` by
    (CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [GSYM (Q.SPECL [`i`,`xs`] TAKE_DROP)]))) >>
     simp[LENGTH_TAKE_EQ, TAKE_APPEND2] >> decide_tac) >>
  asm_rewrite_tac[FILTER_APPEND, LENGTH_APPEND] >> decide_tac
QED

Triviality concretize_kept_read_window:
  ptr_ledger_block_alignment positions src tgt indices /\
  read_window_anchored src k m ==>
  ?pos.
    read_window_anchored tgt (pos k) (pos m) /\
    pos m = pos k + (m-k) /\
    !i. i < LENGTH tgt ==> pos (EL i indices) = i
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `pos = \i. LENGTH (FILTER (\inst. inst.inst_opcode <> NOP)
    (TAKE i (MAP (concretize_inst_with_positions positions) src)))` >>
  `!i. i < LENGTH tgt ==> pos (EL i indices) = i` by
    (gen_tac >> disch_tac >> simp[Abbr `pos`, GSYM MAP_TAKE] >>
     metis_tac[ptr_ledger_alignment_cursor, ptr_ledger_alignment_prefix_count]) >>
  `!i. i < LENGTH src /\
        (pure_decode_opcode (EL i src).inst_opcode \/
         MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
      pos i < LENGTH tgt /\ EL (pos i) indices = i /\
      EL (pos i) tgt = EL i src` by
    (rpt strip_tac >>
     `?j. j < LENGTH tgt /\ EL j indices = i /\ EL j tgt = EL i src` by
       metis_tac[decode_alignment_retains, MEM] >>
     metis_tac[]) >>
  `!i. i < LENGTH tgt ==> pos (SUC (EL i indices)) = SUC i` by
    (gen_tac >> disch_tac >>
     `EL i indices < LENGTH src /\
       (concretize_inst_with_positions positions (EL (EL i indices) src)).inst_opcode <> NOP` by
       metis_tac[ptr_ledger_alignment_cursor] >>
     mp_tac (Q.INST [`i` |-> `EL i indices`,
         `xs` |-> `MAP (concretize_inst_with_positions positions) src`] decode_rank_kept_suc) >>
     simp[Abbr `pos`, EL_MAP] >> metis_tac[]) >>
  `!lo hi. lo <= hi /\ hi <= LENGTH src ==> pos lo <= pos hi` by
    (rpt gen_tac >> strip_tac >>
     simp[Abbr `pos`] >> irule decode_rank_mono >> simp[]) >>
  `!lo hi v. lo <= hi /\ hi < LENGTH src /\ ~writes_between src v lo hi ==>
       ~writes_between tgt v (pos lo) (pos hi)` by
    (rpt gen_tac >> strip_tac >>
     spose_not_then (strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
     rename1 `pos lo <= j` >>
     `EL j indices < LENGTH src` by metis_tac[ptr_ledger_alignment_cursor] >>
     `lo <= EL j indices` by
       (spose_not_then assume_tac >>
        `SUC (EL j indices) <= lo /\ lo <= LENGTH src` by decide_tac >>
        `SUC j <= pos lo` by metis_tac[] >>
        decide_tac) >>
     `EL j indices < hi` by
       (spose_not_then assume_tac >>
        `hi <= EL j indices /\ EL j indices <= LENGTH src` by decide_tac >>
        `pos hi <= j` by metis_tac[] >>
        decide_tac) >>
     `MEM v (EL (EL j indices) src).inst_outputs` by
       metis_tac[decode_alignment_writes] >>
     fs[writes_between_def] >> metis_tac[]) >>
  qexists_tac `pos` >> asm_rewrite_tac[] >>
  mp_tac (BETA_RULE (Q.INST [`xs` |-> `src`, `ys` |-> `tgt`,
    `protected` |-> `FLAT (MAP inst_uses src)`,
    `ready` |-> `\i. i < LENGTH src /\
      (pure_decode_opcode (EL i src).inst_opcode \/
       MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`]
    read_window_kept_positions)) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- (rpt strip_tac >> metis_tac[decode_alignment_order])
      >- (rpt strip_tac >> metis_tac[])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i src` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> metis_tac[]) >>
  strip_tac >> asm_rewrite_tac[] >>
  mp_tac (Q.INST [`pos` |-> `pos`, `k` |-> `k`, `m` |-> `m`]
    read_window_kept_offsets) >>
  impl_tac
  >- (qpat_assum `read_window_anchored src k m`
       (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
      rpt strip_tac >>
      `i < LENGTH src` by decide_tac >>
      `pure_decode_opcode (EL i src).inst_opcode \/
       MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` by
        (Cases_on `i = k` >> fs[MEM] >> metis_tac[LESS_OR_EQ]) >>
      metis_tac[]) >>
  disch_then (qspec_then `m` mp_tac) >>
  qpat_assum `read_window_anchored src k m`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >> simp[]
QED

Theorem concretize_read_window_anchored:
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ mt < LENGTH tgt /\
  read_window_anchored src (EL kt indices) (EL mt indices) ==>
  read_window_anchored tgt kt mt
Proof
  strip_tac >>
  drule_all concretize_kept_read_window >> metis_tac[]
QED

Theorem concretize_read_window_anchored_offset:
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ EL kt indices = k /\
  read_window_anchored src k m ==>
  read_window_anchored tgt kt (kt + (m - k))
Proof
  strip_tac >>
  drule_all concretize_kept_read_window >> metis_tac[]
QED
