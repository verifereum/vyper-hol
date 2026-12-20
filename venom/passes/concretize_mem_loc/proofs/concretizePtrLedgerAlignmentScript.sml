Theory concretizePtrLedgerAlignment
Ancestors
  passTransform concretizePtrPrefixLedger concretizeMemLocDefs
  list rich_list arithmetic

Theorem ptr_ledger_alignment_construct:
  ?indices. ptr_ledger_block_alignment positions src
    (MAP (concretize_inst_with_positions positions) src) indices
Proof
  simp[ptr_ledger_block_alignment_def]
QED

Theorem ptr_ledger_alignment_cursor:
  ptr_ledger_block_alignment positions src tgt indices ==>
  LENGTH tgt = LENGTH indices /\
  (!j. j < LENGTH tgt ==>
    EL j indices < LENGTH src /\
    EL j tgt = concretize_inst_with_positions positions (EL (EL j indices) src))
Proof
  simp[ptr_ledger_block_alignment_def, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST]
QED

Theorem ptr_ledger_alignment_order:
  ptr_ledger_block_alignment positions src tgt indices /\
  j < k /\ k < LENGTH indices ==> EL j indices < EL k indices
Proof
  strip_tac >> gvs[ptr_ledger_block_alignment_def, LENGTH_COUNT_LIST] >>
  `j < LENGTH src` by decide_tac >> simp[EL_COUNT_LIST]
QED

Theorem ptr_ledger_alignment_source:
  ptr_ledger_block_alignment positions src tgt indices /\ i < LENGTH src ==>
  ?j. j < LENGTH tgt /\ EL j indices = i /\
    (!k. k < LENGTH tgt /\ EL k indices = i ==> k = j)
Proof
  rw[ptr_ledger_block_alignment_def] >>
  qexists_tac `i` >> simp[EL_COUNT_LIST] >>
  rpt strip_tac >>
  drule (Q.SPECL [`k`, `LENGTH src`] EL_COUNT_LIST) >> simp[]
QED

Theorem ptr_ledger_alignment_gap:
  ptr_ledger_block_alignment positions src tgt indices /\
  j < LENGTH indices /\ i < EL j indices /\
  (j = 0 \/ EL (j-1) indices < i) ==>
  (concretize_inst_with_positions positions (EL i src)).inst_opcode = NOP
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `j = 0`
  >- (gvs[ptr_ledger_block_alignment_def, LENGTH_COUNT_LIST] >>
      Cases_on `LENGTH src` >> gvs[Once COUNT_LIST_def]) >>
  gvs[ptr_ledger_block_alignment_def, LENGTH_COUNT_LIST] >>
  `EL j (COUNT_LIST (LENGTH src)) = j` by (irule EL_COUNT_LIST >> simp[]) >>
  `EL (j-1) (COUNT_LIST (LENGTH src)) = j-1` by
    (irule EL_COUNT_LIST >> decide_tac) >>
  fs[] >> decide_tac
QED

Theorem ptr_ledger_alignment_tail:
  ptr_ledger_block_alignment positions src tgt indices /\
  i < LENGTH src /\ (indices = [] \/ LAST indices < i) ==>
  (concretize_inst_with_positions positions (EL i src)).inst_opcode = NOP
Proof
  rw[ptr_ledger_block_alignment_def] >>
  Cases_on `LENGTH src` >> gvs[COUNT_LIST_SNOC, LAST_APPEND]
QED

Theorem ptr_ledger_alignment_function:
  MEM bb fn.fn_blocks ==>
  ?bbt indices.
    MEM bbt (concretize_function_with_positions positions fn).fn_blocks /\
    bbt.bb_label = bb.bb_label /\
    ptr_ledger_block_alignment positions bb.bb_instructions bbt.bb_instructions indices
Proof
  strip_tac >>
  qexists_tac `block_map_transform (concretize_inst_with_positions positions) bb` >>
  simp[concretize_function_with_positions_def, function_map_transform_def,
       ptr_ledger_block_alignment_def, block_map_transform_def, MEM_MAP] >>
  qexists_tac `bb` >> simp[]
QED

Theorem ptr_ledger_alignment_image:
  ptr_ledger_block_alignment p src tgt indices ==>
  tgt = MAP (concretize_inst_with_positions p) src
Proof
  simp[ptr_ledger_block_alignment_def]
QED

Theorem ptr_ledger_alignment_prefix_count:
  ptr_ledger_block_alignment p src tgt indices /\ j < LENGTH indices ==>
  EL j indices = j
Proof
  strip_tac >> gvs[ptr_ledger_block_alignment_def, LENGTH_COUNT_LIST] >>
  irule EL_COUNT_LIST >> simp[]
QED
