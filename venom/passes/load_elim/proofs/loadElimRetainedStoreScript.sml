Theory loadElimRetainedStore
Ancestors memAliasProofs
  loadElimTransferRetention loadElimConfiguredGeneration loadElimAbsoluteKey
  loadElimKeyReadOperational loadElimKeyRead loadElimBPEmpty
  loadElimDefs basePtrDefs memLocDefs venomMemDefs venomState
  finite_map pred_set words memAliasProps venomEffects
  venomExecSemantics mem2varBlockSimHelpers deadStoreElimProofs
  loadElimGenerationSound loadElimMemoryRel regularCallEmitSim passSharedDefs
  deadStoreElimCopySteps deadStoreElimExternalCopySteps
  deadStoreElimReturnDataCopySteps deadStoreElimAccountCopySteps
  concretizePtrWriteClassification codegenRel venomInst list arithmetic

Theorem le_invalidation_member_nonalias:
  !dfg.
    key IN FDOM (load_invalidate dfg aliases bp space ll wk) ==>
    load_key_to_memloc dfg bp space key <> ml_undefined /\
    load_key_to_memloc dfg bp space wk <> ml_undefined /\
    ~ma_may_alias aliases (load_key_to_memloc dfg bp space key)
      (load_key_to_memloc dfg bp space wk)
Proof
  gen_tac >> simp[load_invalidate_def] >> IF_CASES_TAC >> simp[FDOM_DRESTRICT] >>
  metis_tac[]
QED

Theorem le_nonalias_absolute_offsets:
  wf_alias_sets sets /\ ~ma_may_alias sets l1 l2 /\
  l1.ml_alloca = NONE /\ l2.ml_alloca = NONE /\
  l1.ml_size <> SOME 0 /\ l2.ml_size <> SOME 0 ==>
  IS_SOME l1.ml_offset /\ IS_SOME l2.ml_offset
Proof
  strip_tac >>
  `~may_overlap l1 l2` by metis_tac[ma_may_alias_iff] >>
  Cases_on `l1.ml_offset` >> Cases_on `l2.ml_offset` >>
  gvs[may_overlap_def]
QED

Theorem le_empty_key_location_fields:
  !dfg.
    (!v. bp_get_ptrs bp v = []) /\ le_absolute_key space key ==>
    (load_key_to_memloc dfg bp space key).ml_alloca = NONE /\
    (load_key_to_memloc dfg bp space key).ml_size <> SOME 0
Proof
  gen_tac >> strip_tac >> Cases_on `key`
  >- (rename1 `LK_Op op` >>
      `bp_ptr_from_op bp op = NONE` by metis_tac[le_bp_empty_ptr_from_op] >>
      Cases_on `op` >>
      simp[load_key_to_memloc_def, operand_to_memloc_def,
           bp_segment_from_ops_def, ml_undefined_def] >>
      Cases_on `space` >> simp[addr_space_word_scale_def, dimword_def]) >>
  gvs[le_absolute_key_def, load_key_to_memloc_def] >>
  Cases_on `space` >> simp[addr_space_word_scale_def]
QED

Theorem le_empty_key_fixed_runtime:
  !dfg.
    (!v. bp_get_ptrs bp v = []) /\ le_absolute_key space key /\
    IS_SOME (load_key_to_memloc dfg bp space key).ml_offset /\
    le_key_address space key s = SOME a ==>
    memloc_runtime_region (load_key_to_memloc dfg bp space key) s =
      SOME (a,addr_space_word_scale space)
Proof
  gen_tac >> strip_tac >> Cases_on `key`
  >- (rename1 `LK_Op op` >>
      `bp_ptr_from_op bp op = NONE` by metis_tac[le_bp_empty_ptr_from_op] >>
      Cases_on `op` >>
      gvs[load_key_to_memloc_def, operand_to_memloc_def,
          bp_segment_from_ops_def, ml_undefined_def, le_key_address_def,
          eval_operand_def, memloc_runtime_region_def]) >>
  gvs[le_absolute_key_def, load_key_to_memloc_def,
      le_key_address_def, memloc_runtime_region_def]
QED

Theorem le_retained_store_regions:
  !dfg.
    (!v. bp_get_ptrs bp v = []) /\ wf_alias_sets aliases /\
    le_absolute_key space key /\ le_absolute_key space wk /\
    key IN FDOM (load_invalidate dfg aliases bp space ll wk) /\
    le_key_address space key s = SOME a /\
    le_key_address space wk s = SOME b ==>
    regions_disjoint (a,addr_space_word_scale space)
      (b,addr_space_word_scale space)
Proof
  gen_tac >> strip_tac >> drule le_invalidation_member_nonalias >> strip_tac >>
  ` (load_key_to_memloc dfg bp space key).ml_alloca = NONE /\
    (load_key_to_memloc dfg bp space key).ml_size <> SOME 0` by
    (irule le_empty_key_location_fields >> simp[]) >>
  ` (load_key_to_memloc dfg bp space wk).ml_alloca = NONE /\
    (load_key_to_memloc dfg bp space wk).ml_size <> SOME 0` by
    (irule le_empty_key_location_fields >> simp[]) >>
  drule_all le_nonalias_absolute_offsets >> strip_tac >>
  `memloc_runtime_region (load_key_to_memloc dfg bp space key) s =
    SOME (a,addr_space_word_scale space)` by
    (irule le_empty_key_fixed_runtime >> simp[]) >>
  `memloc_runtime_region (load_key_to_memloc dfg bp space wk) s =
    SOME (b,addr_space_word_scale space)` by
    (irule le_empty_key_fixed_runtime >> simp[]) >>
  gvs[memloc_runtime_region_def, AllCaseEqs()] >>
  drule ma_may_alias_sound_no_alloca >>
  disch_then (qspecl_then [`load_key_to_memloc dfg bp space key`,
                          `load_key_to_memloc dfg bp space wk`] mp_tac) >> simp[]
QED

Theorem le_store_read_disjoint_step:
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
  inst.inst_operands = [addr;value] /\ eval_operand addr s = SOME w /\
  step_inst fuel ctx inst s = OK t /\ a < dimword (:256) /\
  regions_disjoint (a,addr_space_word_scale space)
    (w2n w,addr_space_word_scale space) ==>
  le_read_address space a t = le_read_address space a s
Proof
  simp[] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  simp[step_inst_base_opcode_eqs, exec_write2_def, eval_operands_def] >>
  rpt IF_CASES_TAC >> gvs[AllCaseEqs()] >> strip_tac >> gvs[] >>
  fs[addr_space_word_scale_def]
  >- (irule mload_mstore_disjoint >> gvs[regions_disjoint_def])
  >- (irule sload_sstore_disjoint >> simp[n2w_11] >>
      gvs[regions_disjoint_def] >>
      spose_not_then assume_tac >> gvs[]) >>
  irule tload_tstore_disjoint >> simp[n2w_11] >>
  gvs[regions_disjoint_def] >>
  spose_not_then assume_tac >> gvs[]
QED

Theorem le_retained_store_read_step:
  !dfg.
    MEM (inst.inst_opcode,space)
      [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
    (!v. bp_get_ptrs bp v = []) /\ le_absolute_key space key /\
    inst.inst_operands = [addr;value] /\
    eval_operand addr s = SOME w /\ eval_operand (norm addr) s = SOME w /\
    wf_alias_sets aliases /\
    key IN FDOM (load_invalidate dfg aliases bp space ll
      (load_get_write_key dfg bp space norm inst)) /\
    le_key_address space key s = SOME a /\ a < dimword (:256) /\
    step_inst fuel ctx inst s = OK t ==>
    le_read_address space a t = le_read_address space a s
Proof
  gen_tac >> strip_tac >>
  `le_absolute_key space (load_get_write_key dfg bp space norm inst)` by
    (irule le_empty_write_key_shape >> simp[] >> metis_tac[]) >>
  `le_key_address space (load_get_write_key dfg bp space norm inst) s =
    SOME (w2n w)` by
    (irule le_empty_write_key_address >> simp[] >> metis_tac[]) >>
  drule_all le_retained_store_regions >> strip_tac >>
  irule le_store_read_disjoint_step >> metis_tac[]
QED

Theorem le_retained_store_key_read_step:
  !dfg.
    MEM (inst.inst_opcode,space)
      [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
    (!v. bp_get_ptrs bp v = []) /\ le_absolute_key space key /\
    inst.inst_operands = [addr;value] /\
    eval_operand addr s = SOME w /\ eval_operand (norm addr) s = SOME w /\
    wf_alias_sets aliases /\
    key IN FDOM (load_invalidate dfg aliases bp space ll
      (load_get_write_key dfg bp space norm inst)) /\
    le_key_address space key s = SOME a /\ a < dimword (:256) /\
    step_inst fuel ctx inst s = OK t ==>
    le_key_read space key t = le_key_read space key s
Proof
  gen_tac >> strip_tac >>
  drule_all le_retained_store_read_step >> strip_tac >>
  drule_all le_generating_store_state >> strip_tac >>
  `le_key_address space key t = le_key_address space key s` by
    (irule le_absolute_key_same_bindings >> simp[]) >>
  simp[le_key_read_def]
QED

Triviality le_mload_disjoint_copy:
  regions_disjoint (a,32) (dst,LENGTH bytes) ==>
  mload a (write_memory_with_expansion dst bytes s) = mload a s
Proof
  strip_tac >>
  `venomState$read_memory a 32 (write_memory_with_expansion dst bytes s) =
    venomState$read_memory a 32 s` by
    (irule listTheory.LIST_EQ >> simp[read_memory_length] >> rpt strip_tac >>
     simp[read_memory_read_byte, read_byte_write_memory_with_expansion] >>
     fs[regions_disjoint_def] >> IF_CASES_TAC >> gvs[] >> decide_tac) >>
  gvs[mload_def, venomStateTheory.read_memory_def]
QED

Theorem le_copy_write_range_operands:
  (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
  MEM (off,len) (source_memory_write_ranges inst s) ==>
  ?ops sz x z.
    mem_write_ops inst = SOME ops /\ ops.iao_size = SOME sz /\
    eval_operand ops.iao_ofst s = SOME x /\ eval_operand sz s = SOME z /\
    off = w2n x /\ len = w2n z /\
    bp_get_write_location dfg bp inst AddrSp_Memory = bp_segment_from_ops dfg bp ops
Proof
  strip_tac >>
  drule (iffLR ptr_source_write_classification) >>
  simp[ptr_classified_write_range_def] >> strip_tac >>
  fs[is_copy_opcode_def] >> gvs[] >>
  simp[mem_write_ops_def, bp_get_write_location_def, write_effects_def,
       is_raw_fmp_opcode_def]
QED

Theorem le_retained_key_ranges_disjoint:
  wf_alias_sets aliases /\
  key IN FDOM (load_invalidate dfg aliases bp space ll wk) /\
  le_location_range sites (load_key_to_memloc dfg bp space key) a n /\
  le_location_range sites (load_key_to_memloc dfg bp space wk) off len /\
  0 < n /\
  (!aid bid x z y w.
    (load_key_to_memloc dfg bp space key).ml_alloca = SOME (Allocation aid) /\
    (load_key_to_memloc dfg bp space wk).ml_alloca = SOME (Allocation bid) /\
    aid <> bid /\ sites aid = SOME (x,z) /\ sites bid = SOME (y,w) ==>
    regions_disjoint (x,z) (y,w)) ==>
  regions_disjoint (off,len) (a,n)
Proof
  strip_tac >> Cases_on `len = 0` >- simp[regions_disjoint_def] >>
  drule le_invalidation_member_nonalias >> strip_tac >>
  `regions_disjoint (a,n) (off,len)` by
    (irule le_site_nonalias_ranges >> metis_tac[DECIDE ``n <> 0n ==> 0 < n``]) >>
  fs[regions_disjoint_def] >> metis_tac[]
QED

Triviality le_copy_step_destination:
  (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
  step_inst fuel C inst s = OK t ==>
  ?dst size b n bytes.
    eval_operand dst s = SOME b /\ eval_operand size s = SOME n /\
    bp_get_write_location dfg bp inst AddrSp_Memory =
      bp_segment_from_ops dfg bp
        <|iao_ofst := dst; iao_size := SOME size; iao_max_size := SOME size|> /\
    LENGTH bytes = w2n n /\ t = write_memory_with_expansion (w2n b) bytes s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `inst.inst_opcode = EXTCODECOPY`
  >- (drule_all dse_extcodecopy_ok_shape >> strip_tac >>
      qexistsl [`op_dst`, `szop`, `a`, `n`, `bytes`] >>
      simp[] >> irule dse_copy_write_location >> simp[] >> metis_tac[]) >>
  Cases_on `inst.inst_opcode = MCOPY`
  >- (drule_all dse_mcopy_ok_shape >> strip_tac >>
      qexistsl [`op_dst`, `szop`, `a`, `n`,
                `venomState$read_memory (w2n b) (w2n n) s`] >>
      simp[read_memory_length] >> irule dse_copy_write_location >> simp[] >>
      metis_tac[]) >>
  Cases_on `inst.inst_opcode = RETURNDATACOPY`
  >- (drule_all dse_returndatacopy_ok_shape >> strip_tac >>
      qexistsl [`op_dst`, `szop`, `a`, `n`, `bytes`] >>
      simp[] >> irule dse_copy_write_location >> simp[] >> metis_tac[]) >>
  `!opc. is_copy_opcode opc <=>
       opc IN {MCOPY; CALLDATACOPY; CODECOPY; DLOADBYTES; RETURNDATACOPY}` by
    (Cases >> simp[is_copy_opcode_def]) >>
  `inst.inst_opcode IN {CALLDATACOPY; CODECOPY; DLOADBYTES}` by fs[] >>
  drule_all dse_external_copy_ok_shape >> strip_tac >>
  qexistsl [`op_dst`, `szop`, `a`, `n`, `bytes`] >>
  simp[] >> irule dse_copy_write_location >> fs[] >> metis_tac[]
QED

Theorem le_retained_copy_read_step:
  (is_copy_opcode inst.inst_opcode \/ inst.inst_opcode = EXTCODECOPY) /\
  (!v. bp_get_ptrs bp v = []) /\ wf_alias_sets aliases /\
  le_absolute_key AddrSp_Memory key /\
  key IN FDOM (load_invalidate dfg aliases bp AddrSp_Memory ll
    (LK_Loc (bp_get_write_location dfg bp inst AddrSp_Memory))) /\
  le_key_address AddrSp_Memory key s = SOME a /\
  step_inst fuel C inst s = OK t ==>
  le_read_address AddrSp_Memory a t = le_read_address AddrSp_Memory a s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all le_copy_step_destination >>
  disch_then (qspecl_then [`dfg`, `bp`] strip_assume_tac) >>
  rename1 `eval_operand szop s = SOME n` >>
  Cases_on `w2n n = 0`
  >- (gvs[le_read_address_def] >> irule le_mload_disjoint_copy >>
      simp[regions_disjoint_def]) >>
  drule le_invalidation_member_nonalias >> strip_tac >>
  qabbrev_tac `rd = load_key_to_memloc dfg bp AddrSp_Memory key` >>
  qabbrev_tac `wr = bp_get_write_location dfg bp inst AddrSp_Memory` >>
  `~ma_may_alias aliases rd wr` by
    fs[Abbr `rd`, Abbr `wr`, load_key_to_memloc_def] >>
  `rd.ml_alloca = NONE /\ rd.ml_size <> SOME 0` by
    (unabbrev_all_tac >> irule le_empty_key_location_fields >> simp[]) >>
  `bp_ptr_from_op bp dst = NONE` by metis_tac[le_bp_empty_ptr_from_op] >>
  `wr.ml_alloca = NONE /\ (wr.ml_size = NONE \/ wr.ml_size = SOME (w2n n)) /\
    (wr.ml_offset = NONE \/ wr.ml_offset = SOME (w2n b))` by
    (unabbrev_all_tac >> Cases_on `dst` >> Cases_on `szop` >>
     gvs[bp_segment_from_ops_def, ml_undefined_def, eval_operand_def]) >>
  `IS_SOME rd.ml_offset /\ IS_SOME wr.ml_offset` by
    (irule le_nonalias_absolute_offsets >> simp[] >> metis_tac[]) >>
  `memloc_runtime_region rd s = SOME (a,addr_space_word_scale AddrSp_Memory)` by
    (qpat_x_assum `IS_SOME rd.ml_offset` mp_tac >> simp[Abbr `rd`] >>
     strip_tac >> irule le_empty_key_fixed_runtime >> simp[]) >>
  `rd.ml_offset = SOME a /\ rd.ml_size = SOME 32` by
    gvs[memloc_runtime_region_def, addr_space_word_scale_def, AllCaseEqs()] >>
  `wr.ml_offset = SOME (w2n b)` by gvs[] >>
  `~may_overlap rd wr` by metis_tac[ma_may_alias_iff] >>
  simp[le_read_address_def] >> irule le_mload_disjoint_copy >>
  Cases_on `wr.ml_size` >> gvs[may_overlap_def, regions_disjoint_def]
QED
