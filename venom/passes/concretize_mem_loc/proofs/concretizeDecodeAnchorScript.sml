Theory concretizeDecodeAnchor
Ancestors
  concretizePtrLedgerAlignment concretizeMemLocDefs concretizeStepStructure
  readWindowTransport decodeAbortDefs passSharedDefs venomInst list rich_list arithmetic relation option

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

Triviality concretize_kept_read_window:
  ptr_ledger_block_alignment positions src tgt indices /\
  read_window_anchored src k m ==>
  read_window_anchored tgt k m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH tgt = LENGTH src /\ !i. i < LENGTH tgt ==> EL i indices = i` by
    fs[concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def, EL_COUNT_LIST] >>
  mp_tac (BETA_RULE (Q.INST [`xs` |-> `src`, `ys` |-> `tgt`,
    `pos` |-> `\i:num. i`, `protected` |-> `FLAT (MAP inst_uses src)`,
    `ready` |-> `\i. i < LENGTH src /\
      (pure_decode_opcode (EL i src).inst_opcode \/
       MEM (EL i src).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`]
    read_window_kept_positions)) >>
  impl_tac
  >- (asm_simp_tac (srw_ss()) [] >> rpt conj_tac
      >- (rpt strip_tac >>
          `(EL i src).inst_opcode <> ALLOCA` by
            fs[pure_decode_opcode_def, operand_only_opcode_def, MEM] >>
          fs[concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def, EL_MAP, concretize_positions_unchanged])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i src` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> rpt strip_tac >> fs[writes_between_def] >>
      metis_tac[decode_alignment_writes]) >>
  simp[]
QED

Theorem concretize_read_window_anchored:
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ mt < LENGTH tgt /\
  read_window_anchored src (EL kt indices) (EL mt indices) ==>
  read_window_anchored tgt kt mt
Proof
  strip_tac >>
  `!i. i < LENGTH tgt ==> EL i indices = i` by
    fs[concretizePtrPrefixLedgerTheory.ptr_ledger_block_alignment_def, EL_COUNT_LIST] >>
  metis_tac[concretize_kept_read_window]
QED

Theorem concretize_read_window_anchored_offset:
  ptr_ledger_block_alignment positions src tgt indices /\
  kt < LENGTH tgt /\ EL kt indices = k /\
  read_window_anchored src k m ==>
  read_window_anchored tgt kt (kt + (m - k))
Proof
  strip_tac >>
  `EL kt indices = kt` by
    metis_tac[ptr_ledger_alignment_cursor, ptr_ledger_alignment_prefix_count] >>
  `k < m` by fs[read_window_anchored_def] >>
  `kt = k /\ kt + (m - k) = m` by decide_tac >>
  metis_tac[concretize_kept_read_window]
QED
