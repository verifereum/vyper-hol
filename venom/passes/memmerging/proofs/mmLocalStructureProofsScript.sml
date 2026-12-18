(* Scan certificates and structure of the local phase prefix. *)
Theory mmLocalStructureProofs
Ancestors
  mmLocalPrefix mmDfgProofs mmSupplySsaProofs
  passSharedList venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  venomTransformStructureProps venomWriteReplayProps venomExecutionReplayProps irSupplyFreshProps
  alist arithmetic irSupply mmWfProofs
Libs
  wordsLib finite_mapLib stepInstBaseLib

Theorem mm_local_prefix_suc:
  k < 4 ==>
  mm_local_prefix fn0 supply index (SUC k) =
  mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (mm_local_prefix fn0 supply index k)
Proof
  strip_tac >>
  simp[mm_local_prefix_def, mm_local_prefix_dfg_def] >>
  qpat_abbrev_tac `prev = mm_local_prefix_state fn0 supply index k` >>
  `mm_local_prefix_state fn0 supply index (SUC k) =
     mm_local_phase_step prev
       (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])`
    by simp[Abbr `prev`, mm_local_prefix_state_def, TAKE_SUC_BY_TAKE, FOLDL_SNOC] >>
  PairCases_on `prev` >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
  simp[mm_local_phase_step_def, mm_local_phase_def, transform_block_mode_supply_def] >>
  pairarg_tac >> simp[]
QED

Definition mm_local_inst_covered_def:
  mm_local_inst_covered s i <=>
    MEM i.inst_id s.irs_used_inst_ids /\ i.inst_id < s.irs_next_inst /\
    list_subset (irSupply$inst_ir_vars i) s.irs_used_vars /\
    list_subset (irSupply$inst_ir_labels i) s.irs_used_labels
End

Theorem mm_local_phase_label[local]:
  mm_local_phase dfg phase (bb,s) = (cc,t) ==> cc.bb_label = bb.bb_label
Proof
  Cases_on `phase` >> simp[mm_local_phase_def] >> strip_tac >>
  metis_tac[transform_block_memzero_supply_label, transform_block_mode_supply_label]
QED

Definition mm_local_group_roles_def:
  mm_local_group_roles dfg mode xs cg <=>
    !id. MEM id cg.cg_inst_ids ==>
      (?st dst v. MEM st xs /\ st.inst_id = id /\ st.inst_opcode = MSTORE /\
                  st.inst_operands = [Lit dst; Var v]) \/
      (?cp dst src len. MEM cp xs /\ cp.inst_id = id /\
        cp.inst_opcode = mode_copy_opcode mode /\
        cp.inst_operands = [Lit dst; Lit src; Lit len]) \/
      (?pre q mid st post v addr dst li.
        xs = pre ++ [q] ++ mid ++ [st] ++ post /\
        q.inst_opcode = mode_load_opcode mode /\
        q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
        st.inst_opcode = MSTORE /\ st.inst_operands = [Lit dst; Var v] /\
        dfg_get_def dfg v = SOME li /\ li.inst_id = id /\
        MEM st.inst_id cg.cg_inst_ids)
End

Theorem mm_local_roles_merge[local]:
  mm_local_group_roles dfg mode xs a /\ mm_local_group_roles dfg mode xs b ==>
  mm_local_group_roles dfg mode xs (copy_merge a b)
Proof
  simp[mm_local_group_roles_def, copy_merge_def, MEM_APPEND] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >>
  rpt (qpat_x_assum `!id. _` kall_tac) >> metis_tac[]
QED

Theorem mm_local_insert_every:
  !cs cg. EVERY P cs /\ P cg ==> EVERY P (insert_sorted cs cg)
Proof
  Induct_on `cs` >> simp[insert_sorted_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[]
QED

Theorem mm_local_merge_every:
  (!a b. P a /\ P b ==> P (copy_merge a b)) ==>
  !cs. EVERY P cs ==> EVERY P (merge_adjacent cs)
Proof
  strip_tac >> recInduct merge_adjacent_ind >>
  simp[merge_adjacent_def] >> rpt strip_tac >>
  Cases_on `copy_can_merge c1 c2` >> gvs[] >> metis_tac[]
QED

Theorem mm_local_add_every:
  (!a b. P a /\ P b ==> P (copy_merge a b)) /\ EVERY P cs /\ P cg ==>
  EVERY P (add_copy cs cg)
Proof
  simp[add_copy_def] >> metis_tac[mm_local_insert_every, mm_local_merge_every]
QED

Definition mm_local_scan_every_def:
  mm_local_scan_every P ss <=> EVERY P ss.ss_copies /\ EVERY P ss.ss_flushed
End

Theorem mm_local_barrier_every:
  mm_local_scan_every P ss ==> mm_local_scan_every P (hard_barrier ss)
Proof
  simp[mm_local_scan_every_def, hard_barrier_def, EVERY_APPEND]
QED

Theorem mm_local_flush_every[local]:
  mm_local_scan_every P ss /\ EVERY P cs ==>
  mm_local_scan_every P (flush_copies ss cs)
Proof
  simp[mm_local_scan_every_def, flush_copies_def, EVERY_APPEND,
       EVERY_MEM, MEM_FILTER] >> metis_tac[]
QED

Theorem mm_local_hazards_every:
  mm_local_scan_every P ss ==>
  mm_local_scan_every P (flush_hazards mode ss cg)
Proof
  `!ss Q. mm_local_scan_every P ss ==>
    mm_local_scan_every P (flush_copies ss (FILTER Q ss.ss_copies))` by
    (rpt strip_tac >> irule mm_local_flush_every >>
     gvs[mm_local_scan_every_def, EVERY_MEM, MEM_FILTER]) >>
  simp[flush_hazards_def, waw_hazards_def, raw_hazards_def,
       war_hazards_def, copies_that_overwrite_def] >>
  rpt strip_tac >> rpt IF_CASES_TAC >> metis_tac[]
QED

Theorem mm_local_invalidate_every:
  mm_local_scan_every P (invalidate_loads ss iv) = mm_local_scan_every P ss
Proof
  simp[mm_local_scan_every_def, invalidate_loads_def]
QED

Theorem mm_local_load_every:
  mm_local_scan_every P ss ==> mm_local_scan_every P (scan_load mode ss inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >- simp[scan_load_def, mm_local_barrier_every] >>
  rename1 `inst.inst_operands = src::ops` >>
  Cases_on `ops`
  >- (
    Cases_on `operand_lit_val src`
    >- simp[scan_load_def, mm_local_barrier_every] >>
    Cases_on `inst.inst_outputs`
    >- simp[scan_load_def, mm_local_barrier_every] >>
    rename1 `inst.inst_outputs = out::outs` >>
    Cases_on `outs` >> simp[scan_load_def, mm_local_barrier_every] >>
    rpt IF_CASES_TAC >>
    gvs[mm_local_scan_every_def, flush_copies_def, copies_that_overwrite_def,
        EVERY_APPEND, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  simp[scan_load_def, mm_local_barrier_every]
QED

Theorem mm_local_store_group_roles[local]:
  MEM inst xs /\ inst.inst_opcode = MSTORE /\
  inst.inst_operands = [Lit dst; Var v] /\
  (?pre q mid post addr. xs = pre ++ [q] ++ mid ++ [inst] ++ post /\
    q.inst_opcode = mode_load_opcode mode /\
    q.inst_operands = [Lit addr] /\ q.inst_outputs = [v]) ==>
  mm_local_group_roles dfg mode xs
    <| cg_dst := w2n dst; cg_src := src; cg_length := 32;
       cg_inst_ids := inst.inst_id ::
         (case dfg_get_def dfg v of NONE => [] | SOME li => [li.inst_id]) |>
Proof
  strip_tac >> Cases_on `dfg_get_def dfg v` >>
  simp[mm_local_group_roles_def] >> rpt strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem mm_local_store_roles[local]:
  MEM inst xs /\ inst.inst_opcode = MSTORE /\
  (!v a. FLOOKUP ss.ss_loads v = SOME a ==>
    ?pre q mid post addr. xs = pre ++ [q] ++ mid ++ [inst] ++ post /\
      q.inst_opcode = mode_load_opcode mode /\
      q.inst_operands = [Lit addr] /\ q.inst_outputs = [v]) /\
  mm_local_scan_every (mm_local_group_roles dfg mode xs) ss ==>
  mm_local_scan_every (mm_local_group_roles dfg mode xs)
    (scan_store dfg mode ss inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands`
  >- simp[scan_store_def, mm_local_barrier_every] >>
  rename1 `inst.inst_operands = dst::ops` >>
  Cases_on `ops` >- simp[scan_store_def, mm_local_barrier_every] >>
  rename1 `inst.inst_operands = dst::value::ops` >>
  Cases_on `ops`
  >- (
    Cases_on `dst` >> Cases_on `value` >>
    simp[scan_store_def, operand_var_def, operand_lit_val_def,
         mm_local_barrier_every] >>
    rename1 `inst.inst_operands = [Lit addr; Var v]` >>
    Cases_on `FLOOKUP ss.ss_loads v`
    >- simp[mm_local_barrier_every] >>
    simp[] >>
    qmatch_goalsub_abbrev_tac `flush_hazards mode ss0 cg` >>
    `mm_local_group_roles dfg mode xs cg` by
      (simp[Abbr `cg`] >> irule mm_local_store_group_roles >>
       simp[] >> metis_tac[]) >>
    `mm_local_scan_every (mm_local_group_roles dfg mode xs) ss0` by
      (simp[Abbr `ss0`] >> IF_CASES_TAC >>
       simp[mm_local_invalidate_every]) >>
    drule mm_local_hazards_every >>
    disch_then (qspecl_then [`mode`, `cg`] assume_tac) >>
    gvs[mm_local_scan_every_def] >>
    irule mm_local_add_every >> simp[mm_local_roles_merge]) >>
  simp[scan_store_def, mm_local_barrier_every]
QED

Theorem mm_local_bulk_roles[local]:
  MEM inst xs /\ inst.inst_opcode = mode_copy_opcode mode /\
  mm_local_scan_every (mm_local_group_roles dfg mode xs) ss ==>
  mm_local_scan_every (mm_local_group_roles dfg mode xs)
    (scan_bulk_copy mode ss inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands`
  >- simp[scan_bulk_copy_def, mm_local_barrier_every] >>
  rename1 `inst.inst_operands = dst::ops` >>
  Cases_on `ops` >- simp[scan_bulk_copy_def, mm_local_barrier_every] >>
  rename1 `inst.inst_operands = dst::src::ops` >>
  Cases_on `ops` >- simp[scan_bulk_copy_def, mm_local_barrier_every] >>
  rename1 `inst.inst_operands = dst::src::len::ops` >>
  Cases_on `ops`
  >- (
    Cases_on `dst` >>
    simp[scan_bulk_copy_def, operand_lit_val_def, mm_local_barrier_every] >>
    Cases_on `src` >>
    simp[operand_lit_val_def, mm_local_barrier_every] >>
    Cases_on `len` >>
    simp[operand_lit_val_def, mm_local_barrier_every] >>
    qmatch_goalsub_abbrev_tac `flush_hazards mode ss0 cg` >>
    `mm_local_group_roles dfg mode xs cg` by
      (simp[Abbr `cg`, mm_local_group_roles_def] >> metis_tac[]) >>
    `mm_local_scan_every (mm_local_group_roles dfg mode xs) ss0` by
      (simp[Abbr `ss0`] >> IF_CASES_TAC >>
       simp[mm_local_invalidate_every]) >>
    drule mm_local_hazards_every >>
    disch_then (qspecl_then [`mode`, `cg`] assume_tac) >>
    gvs[mm_local_scan_every_def] >>
    irule mm_local_add_every >> simp[mm_local_roles_merge]) >>
  simp[scan_bulk_copy_def, mm_local_barrier_every]
QED

Theorem mm_local_inst_roles[local]:
  MEM inst xs /\
  (!v a. FLOOKUP ss.ss_loads v = SOME a ==>
    ?pre q mid post addr. xs = pre ++ [q] ++ mid ++ [inst] ++ post /\
      q.inst_opcode = mode_load_opcode mode /\
      q.inst_operands = [Lit addr] /\ q.inst_outputs = [v]) /\
  mm_local_scan_every (mm_local_group_roles dfg mode xs) ss ==>
  mm_local_scan_every (mm_local_group_roles dfg mode xs)
    (scan_inst dfg mode ss inst)
Proof
  strip_tac >> simp[scan_inst_def] >>
  rpt IF_CASES_TAC >>
  metis_tac[mm_local_load_every, mm_local_store_roles,
            mm_local_bulk_roles, mm_local_barrier_every]
QED


Definition mm_local_zero_every_def:
  mm_local_zero_every P mz <=>
    EVERY (\cg. EVERY P cg.cg_inst_ids) mz.mz_copies /\
    EVERY (\cg. EVERY P cg.cg_inst_ids) mz.mz_flushed
End

Theorem mm_local_zero_barrier_every[local]:
  mm_local_zero_every P mz ==> mm_local_zero_every P (memzero_barrier mz)
Proof
  simp[mm_local_zero_every_def, memzero_barrier_def, EVERY_APPEND]
QED

Theorem mm_local_zero_add_every[local]:
  mm_local_zero_every P mz /\ P id ==>
  mm_local_zero_every P
    (mz with mz_copies := add_copy mz.mz_copies (copy_memzero dst len [id]))
Proof
  simp[mm_local_zero_every_def] >> strip_tac >>
  irule mm_local_add_every >>
  simp[copy_merge_def, EVERY_APPEND, copy_memzero_def]
QED

Theorem mm_local_zero_inst_every[local]:
  mm_local_zero_every P mz /\
  ((is_zero_store inst \/ is_calldatasize_copy dfg inst) ==> P inst.inst_id) ==>
  mm_local_zero_every P (scan_inst_memzero dfg mz inst)
Proof
  strip_tac >> simp[scan_inst_memzero_def] >>
  rpt IF_CASES_TAC >> simp[mm_local_zero_barrier_every] >>
  rpt (CASE_TAC >> gvs[mm_local_zero_barrier_every, mm_local_zero_add_every])
QED

Theorem mm_local_zero_fold_every[local]:
  !is mz. mm_local_zero_every P mz /\
  EVERY (\inst. (is_zero_store inst \/ is_calldatasize_copy dfg inst) ==>
                P inst.inst_id) is ==>
  mm_local_zero_every P (FOLDL (scan_inst_memzero dfg) mz is)
Proof
  Induct_on `is` >> simp[] >> metis_tac[mm_local_zero_inst_every]
QED

Theorem mm_local_zero_inst_flushed_prefix[local]:
  scan_inst_memzero dfg (mz with mz_flushed := old ++ mz.mz_flushed) i =
  (scan_inst_memzero dfg mz i) with
    mz_flushed := old ++ (scan_inst_memzero dfg mz i).mz_flushed
Proof
  Cases_on `mz` >>
  simp[scan_inst_memzero_def, memzero_scan_state_fn_updates] >>
  rpt (IF_CASES_TAC >> simp[]) >>
  rpt (CASE_TAC >> simp[memzero_barrier_def, APPEND_ASSOC,
                       memzero_scan_state_fn_updates]) >>
  simp[memzero_scan_state_component_equality, memzero_barrier_def, APPEND_ASSOC]
QED

Theorem mm_local_zero_fold_flushed_prefix[local]:
  !is mz. FOLDL (scan_inst_memzero dfg)
    (mz with mz_flushed := old ++ mz.mz_flushed) is =
  (FOLDL (scan_inst_memzero dfg) mz is) with
    mz_flushed := old ++ (FOLDL (scan_inst_memzero dfg) mz is).mz_flushed
Proof
  Induct_on `is` >> simp[mm_local_zero_inst_flushed_prefix]
QED

Theorem mm_local_zero_fold_barrier[local]:
  (memzero_barrier (FOLDL (scan_inst_memzero dfg)
     (memzero_barrier mz) post)).mz_flushed =
  mz.mz_flushed ++ mz.mz_copies ++
    (memzero_barrier (FOLDL (scan_inst_memzero dfg)
       empty_memzero_state post)).mz_flushed
Proof
  `memzero_barrier mz = empty_memzero_state with mz_flushed :=
     (mz.mz_flushed ++ mz.mz_copies) ++ empty_memzero_state.mz_flushed` by
    simp[memzero_barrier_def, empty_memzero_state_def] >>
  pop_assum SUBST1_TAC >>
  rewrite_tac[mm_local_zero_fold_flushed_prefix] >>
  simp[memzero_barrier_def, APPEND_ASSOC]
QED

Theorem mm_local_memzero_barrier_localization:
  bb.bb_instructions = pre ++ [i] ++ post /\
  is_volatile_memory i /\ ~is_zero_store i /\
  ~is_calldatasize_copy dfg i /\
  MEM cg (scan_block_memzero dfg bb).mz_flushed ==>
  EVERY (\id. MEM id (MAP (\x. x.inst_id) pre)) cg.cg_inst_ids \/
  EVERY (\id. MEM id (MAP (\x. x.inst_id) post)) cg.cg_inst_ids
Proof
  strip_tac >>
  `mm_local_zero_every (\id. MEM id (MAP (\x. x.inst_id) pre))
    (FOLDL (scan_inst_memzero dfg) empty_memzero_state pre)` by
    (irule mm_local_zero_fold_every >>
     simp[mm_local_zero_every_def, empty_memzero_state_def, EVERY_MEM,
          MEM_MAP] >> metis_tac[]) >>
  `mm_local_zero_every (\id. MEM id (MAP (\x. x.inst_id) post))
    (memzero_barrier (FOLDL (scan_inst_memzero dfg) empty_memzero_state post))` by
    (irule mm_local_zero_barrier_every >>
     irule mm_local_zero_fold_every >>
     simp[mm_local_zero_every_def, empty_memzero_state_def, EVERY_MEM,
          MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `MEM cg _` mp_tac >>
  simp[scan_block_memzero_def, FOLDL_APPEND, scan_inst_memzero_def,
       mm_local_zero_fold_barrier, MEM_APPEND] >>
  gvs[mm_local_zero_every_def, EVERY_MEM] >> metis_tac[]
QED

Theorem mm_local_memzero_group_roles:
  MEM cg (scan_block_memzero dfg bb).mz_flushed /\ MEM id cg.cg_inst_ids ==>
  ?i. MEM i bb.bb_instructions /\ i.inst_id = id /\
      (is_zero_store i \/ is_calldatasize_copy dfg i)
Proof
  qabbrev_tac `P = \id. ?i. MEM i bb.bb_instructions /\ i.inst_id = id /\
                              (is_zero_store i \/ is_calldatasize_copy dfg i)` >>
  `mm_local_zero_every P (scan_block_memzero dfg bb)` by
    (simp[scan_block_memzero_def] >> irule mm_local_zero_barrier_every >>
     irule mm_local_zero_fold_every >>
     simp[mm_local_zero_every_def, empty_memzero_state_def, EVERY_MEM,
          Abbr `P`] >> metis_tac[]) >>
  gvs[mm_local_zero_every_def, EVERY_MEM, Abbr `P`] >> metis_tac[]
QED

Definition mm_local_group_ids_def:
  mm_local_group_ids cs = FLAT (MAP (\cg. cg.cg_inst_ids) cs)
End

Theorem mm_local_group_ids_append:
  mm_local_group_ids (a ++ b) = mm_local_group_ids a ++ mm_local_group_ids b
Proof
  simp[mm_local_group_ids_def, MAP_APPEND, FLAT_APPEND]
QED

Theorem mm_local_merge_ids_exact[local]:
  !cs. mm_local_group_ids (merge_adjacent cs) = mm_local_group_ids cs
Proof
  recInduct merge_adjacent_ind >>
  simp[merge_adjacent_def, mm_local_group_ids_def] >>
  rpt strip_tac >> Cases_on `copy_can_merge c1 c2` >>
  gvs[copy_merge_def, APPEND_ASSOC]
QED

Theorem mm_local_insert_ids_perm[local]:
  !cs cg. PERM (mm_local_group_ids (insert_sorted cs cg))
              (cg.cg_inst_ids ++ mm_local_group_ids cs)
Proof
  Induct_on `cs` >> simp[insert_sorted_def, mm_local_group_ids_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  irule PERM_TRANS >>
  qexists `h.cg_inst_ids ++ cg.cg_inst_ids ++
    FLAT (MAP (\cg. cg.cg_inst_ids) cs)` >>
  conj_tac >- (
    pure_rewrite_tac[GSYM APPEND_ASSOC, PERM_APPEND_IFF] >>
    gvs[mm_local_group_ids_def]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, PERM_SWAP_L_AT_FRONT] >> simp[]
QED

Theorem mm_local_add_ids_perm:
  PERM (mm_local_group_ids (add_copy cs cg))
       (cg.cg_inst_ids ++ mm_local_group_ids cs)
Proof
  simp[add_copy_def, mm_local_merge_ids_exact, mm_local_insert_ids_perm]
QED

Theorem mm_local_partition_ids_perm[local]:
  !cs. PERM (mm_local_group_ids (FILTER Q cs) ++
             mm_local_group_ids (FILTER (\cg. ~Q cg) cs))
            (mm_local_group_ids cs)
Proof
  Induct_on `cs` >> simp[mm_local_group_ids_def] >>
  Cases_on `Q h`
  >- (simp[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, PERM_APPEND_IFF] >>
      gvs[mm_local_group_ids_def]) >>
  simp[] >> irule PERM_TRANS >>
  qexists `h.cg_inst_ids ++
    (FLAT (MAP (\cg. cg.cg_inst_ids) (FILTER Q cs)) ++
     FLAT (MAP (\cg. cg.cg_inst_ids) (FILTER (\cg. ~Q cg) cs)))` >>
  conj_tac >- simp[PERM_SWAP_L_AT_FRONT] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, PERM_APPEND_IFF] >>
  gvs[mm_local_group_ids_def]
QED

Theorem mm_local_flush_ids_perm[local]:
  PERM (mm_local_group_ids (flush_copies ss (FILTER Q ss.ss_copies)).ss_flushed ++
        mm_local_group_ids (flush_copies ss (FILTER Q ss.ss_copies)).ss_copies)
       (mm_local_group_ids ss.ss_flushed ++ mm_local_group_ids ss.ss_copies)
Proof
  simp[flush_copies_def, mm_local_group_ids_append, MEM_FILTER] >>
  `FILTER (\cg. ~(Q cg /\ MEM cg ss.ss_copies)) ss.ss_copies =
   FILTER (\cg. ~Q cg) ss.ss_copies` by
    (simp[rich_listTheory.FILTER_EQ]) >>
  simp[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, PERM_APPEND_IFF] >>
  gvs[mm_local_partition_ids_perm]
QED

Definition mm_local_scan_unique_def:
  mm_local_scan_unique proj todo ss <=>
    ALL_DISTINCT (FILTER proj (mm_local_group_ids ss.ss_flushed ++
                               mm_local_group_ids ss.ss_copies ++ todo))
End

Theorem mm_local_flush_unique[local]:
  mm_local_scan_unique proj todo (flush_copies ss (FILTER Q ss.ss_copies)) =
  mm_local_scan_unique proj todo ss
Proof
  simp[mm_local_scan_unique_def, APPEND_ASSOC] >>
  irule venomTransformStructurePropsTheory.unique_perm >> irule mm_local_flush_ids_perm
QED

Theorem mm_local_barrier_unique[local]:
  mm_local_scan_unique proj todo (hard_barrier ss) = mm_local_scan_unique proj todo ss
Proof
  simp[mm_local_scan_unique_def, hard_barrier_def,
       mm_local_group_ids_append, mm_local_group_ids_def, APPEND_ASSOC]
QED

Theorem mm_local_invalidate_unique[local]:
  mm_local_scan_unique proj todo (invalidate_loads ss iv) = mm_local_scan_unique proj todo ss
Proof
  simp[mm_local_scan_unique_def, invalidate_loads_def]
QED

Theorem mm_local_hazards_unique[local]:
  mm_local_scan_unique proj todo (flush_hazards mode ss cg) =
  mm_local_scan_unique proj todo ss
Proof
  simp[flush_hazards_def, waw_hazards_def, raw_hazards_def, war_hazards_def,
       copies_that_overwrite_def] >>
  rpt IF_CASES_TAC >> simp[mm_local_flush_unique]
QED

Theorem mm_local_add_unique[local]:
  ALL_DISTINCT (FILTER proj (cg.cg_inst_ids ++ mm_local_group_ids ss.ss_flushed ++
                            mm_local_group_ids ss.ss_copies ++ todo)) ==>
  mm_local_scan_unique proj todo (ss with ss_copies := add_copy ss.ss_copies cg)
Proof
  strip_tac >> simp[mm_local_scan_unique_def] >>
  `PERM (mm_local_group_ids ss.ss_flushed ++
         mm_local_group_ids (add_copy ss.ss_copies cg))
        (cg.cg_inst_ids ++ mm_local_group_ids ss.ss_flushed ++
         mm_local_group_ids ss.ss_copies)` by
    (irule PERM_TRANS >>
     qexists `mm_local_group_ids ss.ss_flushed ++
       (cg.cg_inst_ids ++ mm_local_group_ids ss.ss_copies)` >>
     conj_tac >- simp[PERM_APPEND_IFF, mm_local_add_ids_perm] >>
     simp[PERM_SWAP_L_AT_FRONT]) >>
  drule venomTransformStructurePropsTheory.unique_perm >>
  simp[]
QED

Theorem mm_local_unique_drop[local]:
  mm_local_scan_unique proj (id::todo) ss ==> mm_local_scan_unique proj todo ss
Proof
  simp[mm_local_scan_unique_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND] >>
  Cases_on `proj id` >> simp[] >> metis_tac[]
QED

Theorem mm_local_add_current_unique:
  mm_local_scan_unique proj (id::todo) ss /\
  FILTER proj cg.cg_inst_ids = FILTER proj [id] ==>
  mm_local_scan_unique proj todo (ss with ss_copies := add_copy ss.ss_copies cg)
Proof
  strip_tac >> irule mm_local_add_unique >>
  gvs[mm_local_scan_unique_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND] >>
  Cases_on `proj id` >> gvs[MEM_FILTER] >> metis_tac[]
QED

Theorem mm_local_loads_update_unique[local]:
  mm_local_scan_unique proj todo (ss with ss_loads := loads) =
  mm_local_scan_unique proj todo ss
Proof
  simp[mm_local_scan_unique_def]
QED

Theorem mm_local_load_unique[local]:
  mm_local_scan_unique proj todo ss ==>
  mm_local_scan_unique proj todo (scan_load mode ss inst)
Proof
  strip_tac >>
  Cases_on `inst.inst_operands` >- simp[scan_load_def, mm_local_barrier_unique] >>
  rename1 `inst.inst_operands = src::ops` >>
  Cases_on `ops`
  >- (
    Cases_on `operand_lit_val src`
    >- simp[scan_load_def, mm_local_barrier_unique] >>
    Cases_on `inst.inst_outputs`
    >- simp[scan_load_def, mm_local_barrier_unique] >>
    rename1 `inst.inst_outputs = out::outs` >>
    Cases_on `outs` >> simp[scan_load_def, mm_local_barrier_unique] >>
    rpt IF_CASES_TAC >>
    simp[mm_local_loads_update_unique, copies_that_overwrite_def,
         mm_local_flush_unique]) >>
  simp[scan_load_def, mm_local_barrier_unique]
QED

Theorem mm_local_store_unique[local]:
  mm_local_scan_unique proj (inst.inst_id::todo) ss /\
  (!v li. dfg_get_def dfg v = SOME li ==> ~proj li.inst_id) ==>
  mm_local_scan_unique proj todo (scan_store dfg mode ss inst)
Proof
  strip_tac >>
  `mm_local_scan_unique proj todo ss` by metis_tac[mm_local_unique_drop] >>
  Cases_on `inst.inst_operands`
  >- simp[scan_store_def, mm_local_barrier_unique] >>
  rename1 `inst.inst_operands = dst::ops` >>
  Cases_on `ops` >- simp[scan_store_def, mm_local_barrier_unique] >>
  rename1 `inst.inst_operands = dst::value::ops` >>
  Cases_on `ops`
  >- (
    Cases_on `dst` >> Cases_on `value` >>
    simp[scan_store_def, operand_var_def, operand_lit_val_def,
         mm_local_barrier_unique] >>
    rename1 `inst.inst_operands = [Lit addr; Var v]` >>
    Cases_on `FLOOKUP ss.ss_loads v`
    >- simp[mm_local_barrier_unique] >>
    simp[] >> irule mm_local_add_current_unique >>
    qexists `inst.inst_id` >>
    conj_tac
    >- (Cases_on `dfg_get_def dfg v` >> simp[] >>
        rename1 `dfg_get_def dfg v = SOME li` >>
        `~proj li.inst_id` by metis_tac[] >> simp[]) >>
    simp[mm_local_hazards_unique] >>
    IF_CASES_TAC >> simp[mm_local_invalidate_unique]) >>
  simp[scan_store_def, mm_local_barrier_unique]
QED

Theorem mm_local_bulk_unique[local]:
  mm_local_scan_unique proj (inst.inst_id::todo) ss ==>
  mm_local_scan_unique proj todo (scan_bulk_copy mode ss inst)
Proof
  strip_tac >>
  `mm_local_scan_unique proj todo ss` by metis_tac[mm_local_unique_drop] >>
  Cases_on `inst.inst_operands`
  >- simp[scan_bulk_copy_def, mm_local_barrier_unique] >>
  rename1 `inst.inst_operands = dst::ops` >>
  Cases_on `ops` >- simp[scan_bulk_copy_def, mm_local_barrier_unique] >>
  rename1 `inst.inst_operands = dst::src::ops` >>
  Cases_on `ops` >- simp[scan_bulk_copy_def, mm_local_barrier_unique] >>
  rename1 `inst.inst_operands = dst::src::len::ops` >>
  Cases_on `ops`
  >- (
    Cases_on `dst` >>
    simp[scan_bulk_copy_def, operand_lit_val_def, mm_local_barrier_unique] >>
    Cases_on `src` >> simp[operand_lit_val_def, mm_local_barrier_unique] >>
    Cases_on `len` >> simp[operand_lit_val_def, mm_local_barrier_unique] >>
    irule mm_local_add_current_unique >> qexists `inst.inst_id` >>
    simp[mm_local_hazards_unique] >>
    IF_CASES_TAC >> simp[mm_local_invalidate_unique]) >>
  simp[scan_bulk_copy_def, mm_local_barrier_unique]
QED

Theorem mm_local_inst_unique[local]:
  mm_local_scan_unique proj (inst.inst_id::todo) ss /\
  (!v li. dfg_get_def dfg v = SOME li ==> ~proj li.inst_id) ==>
  mm_local_scan_unique proj todo (scan_inst dfg mode ss inst)
Proof
  strip_tac >> simp[scan_inst_def] >> rpt IF_CASES_TAC >>
  metis_tac[mm_local_store_unique, mm_local_bulk_unique,
            mm_local_load_unique, mm_local_unique_drop, mm_local_barrier_unique]
QED

Theorem mm_local_fold_unique[local]:
  !xs ss. mm_local_scan_unique proj (MAP (\i. i.inst_id) xs ++ todo) ss /\
  (!v li. dfg_get_def dfg v = SOME li ==> ~proj li.inst_id) ==>
  mm_local_scan_unique proj todo (FOLDL (scan_inst dfg mode) ss xs)
Proof
  Induct_on `xs` >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> metis_tac[mm_local_inst_unique]
QED

Theorem mm_local_scan_projected_unique:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  (!v li. dfg_get_def dfg v = SOME li ==> ~proj li.inst_id) ==>
  ALL_DISTINCT (FILTER proj
    (mm_local_group_ids (scan_block dfg mode bb).ss_flushed))
Proof
  strip_tac >>
  `mm_local_scan_unique proj [] (scan_block dfg mode bb)` by
    (simp[scan_block_def, mm_local_barrier_unique] >>
     irule mm_local_fold_unique >>
     simp[mm_local_scan_unique_def, empty_scan_state_def,
          mm_local_group_ids_def] >> metis_tac[FILTER_ALL_DISTINCT]) >>
  gvs[mm_local_scan_unique_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND]
QED

Theorem mm_local_projected_owner:
  !groups a b. ALL_DISTINCT (FILTER proj (mm_local_group_ids groups)) /\
  proj id /\ MEM a groups /\ MEM b groups /\
  MEM id a.cg_inst_ids /\ MEM id b.cg_inst_ids ==> a = b
Proof
  Induct_on `groups` >> simp[mm_local_group_ids_def,
    FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND, MEM_FILTER, MEM_FLAT, MEM_MAP] >>
  rpt strip_tac >> gvs[] >> metis_tac[mm_local_group_ids_def]
QED

Theorem mm_local_scan_group_owner:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  (!v li. dfg_get_def dfg v = SOME li ==> ~proj li.inst_id) /\
  proj id /\ MEM a (scan_block dfg mode bb).ss_flushed /\
  MEM b (scan_block dfg mode bb).ss_flushed /\
  MEM id a.cg_inst_ids /\ MEM id b.cg_inst_ids ==> a = b
Proof
  metis_tac[mm_local_scan_projected_unique, mm_local_projected_owner]
QED

Theorem mm_local_rep_member:
  rep_of_group xs cg = SOME (id,other) ==>
  other = cg /\ MEM id cg.cg_inst_ids /\ MEM id (MAP (\i. i.inst_id) xs)
Proof
  simp[rep_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block xs cg.cg_inst_ids)` >> simp[] >>
  strip_tac >> gvs[] >>
  rename1 `REVERSE (sort_ids_by_block xs cg.cg_inst_ids) = rep::tail` >>
  `MEM rep (REVERSE (sort_ids_by_block xs cg.cg_inst_ids))` by metis_tac[MEM] >>
  gvs[MEM_REVERSE, sort_ids_by_block_def, MEM_FILTER]
QED

Theorem mm_local_memzero_rep_before_barrier[local]:
  bb.bb_instructions = pre ++ [i] ++ post /\
  ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions) /\
  is_volatile_memory i /\ ~is_zero_store i /\
  ~is_calldatasize_copy dfg i /\
  MEM cg (scan_block_memzero dfg bb).mz_flushed /\
  MEM id cg.cg_inst_ids /\ MEM id (MAP (\x. x.inst_id) pre) ==>
  ?r. rep_of_group bb.bb_instructions cg = SOME (r,cg) /\
      MEM r (MAP (\x. x.inst_id) pre)
Proof
  strip_tac >>
  drule_all mm_local_memzero_barrier_localization >> strip_tac
  >- (
    `FILTER (\id. MEM id cg.cg_inst_ids)
       (MAP (\x. x.inst_id) (i::post)) = []` by
      (simp[FILTER_EQ_NIL, EVERY_MEM] >>
       gvs[EVERY_MEM, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
    `FILTER (\id. MEM id cg.cg_inst_ids)
       (MAP (\x. x.inst_id) pre) <> []` by
      (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
    gvs[AllCaseEqs()] >>
    simp[rep_of_group_def, sort_ids_by_block_def, MAP_APPEND,
         FILTER_APPEND_DISTRIB] >>
    Cases_on `REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
      (MAP (\x. x.inst_id) pre))` >> gvs[] >>
    `MEM h (REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
      (MAP (\x. x.inst_id) pre)))` by metis_tac[MEM] >>
    gvs[MEM_REVERSE, MEM_FILTER]) >>
  gvs[EVERY_MEM, ALL_DISTINCT_APPEND] >> metis_tac[]
QED
Theorem mm_local_rep_position_max:
  !xs j k. ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  j < LENGTH xs /\ k < LENGTH xs /\
  MEM (EL j xs).inst_id cg.cg_inst_ids /\
  rep_of_group xs cg = SOME ((EL k xs).inst_id,cg) ==> j <= k
Proof
  Induct_on `xs` >- simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `k` >- (
    Cases_on `j` >- simp[] >>
    gvs[] >>
    `FILTER (\id. MEM id cg.cg_inst_ids) (MAP (\i. i.inst_id) xs) <> []` by
      (simp[FILTER_EQ_NIL, EVERY_MEM] >> qexists `(EL n xs).inst_id` >>
       simp[MEM_MAP] >> qexists `EL n xs` >> simp[EL_MEM]) >>
    gvs[rep_of_group_def, sort_ids_by_block_def] >>
    Cases_on `REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
      (MAP (\i. i.inst_id) xs))` >>
    gvs[REVERSE_APPEND] >>
    Cases_on `MEM h.inst_id cg.cg_inst_ids` >> gvs[REVERSE_APPEND] >>
    `MEM h.inst_id (REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
      (MAP (\i. i.inst_id) xs)))` by metis_tac[MEM] >>
    gvs[MEM_REVERSE, MEM_FILTER]) >>
  Cases_on `j` >- simp[] >> gvs[] >>
  `rep_of_group xs cg = SOME ((EL n xs).inst_id,cg)` by
    (gvs[rep_of_group_def, sort_ids_by_block_def] >>
     Cases_on `MEM h.inst_id cg.cg_inst_ids` >> gvs[REVERSE_APPEND] >>
     Cases_on `REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
       (MAP (\i. i.inst_id) xs))` >> gvs[] >>
     qpat_x_assum `~MEM _ (MAP _ xs)` mp_tac >>
     simp[MEM_MAP] >> qexists `EL n xs` >> simp[EL_MEM]) >>
  metis_tac[]
QED
Theorem mm_local_memzero_barrier_position:
  bb.bb_instructions = pre ++ [i] ++ post /\
  ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions) /\
  is_volatile_memory i /\ ~is_zero_store i /\
  ~is_calldatasize_copy dfg i /\
  MEM cg (scan_block_memzero dfg bb).mz_flushed /\
  MEM id cg.cg_inst_ids /\ MEM id (MAP (\x. x.inst_id) pre) ==>
  ?k. k < LENGTH pre /\
      rep_of_group bb.bb_instructions cg =
        SOME ((EL k bb.bb_instructions).inst_id,cg) /\
      (!j. j < LENGTH bb.bb_instructions /\
           MEM (EL j bb.bb_instructions).inst_id cg.cg_inst_ids ==> j <= k)
Proof
  strip_tac >> drule_all mm_local_memzero_rep_before_barrier >>
  strip_tac >>
  qpat_x_assum `MEM r (MAP _ pre)` mp_tac >>
  simp[MEM_EL] >> strip_tac >>
  qexists `n` >>
  `n < LENGTH bb.bb_instructions /\
   (EL n bb.bb_instructions).inst_id = r` by
    (gvs[] >> simp[EL_APPEND_EQN, EL_MAP]) >>
  conj_tac >- simp[] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >> irule mm_local_rep_position_max >>
  qexistsl [`cg`, `bb.bb_instructions`] >>
  gvs[] >> simp[MEM_EL] >> metis_tac[]
QED



Theorem mm_local_rep_lookup:
  !groups cg. ALL_DISTINCT (FILTER proj (mm_local_group_ids groups)) /\
  proj id /\ MEM cg groups /\ rep_of_group xs cg = SOME (id,cg) ==>
  ALOOKUP (rep_map_of_groups xs groups) id = SOME cg
Proof
  Induct_on `groups` >- simp[] >>
  rpt gen_tac >> strip_tac >> Cases_on `cg = h`
  >- gvs[rep_map_of_groups_def] >>
  `MEM cg groups` by gvs[] >>
  `ALOOKUP (rep_map_of_groups xs groups) id = SOME cg` by
    (first_x_assum irule >>
     gvs[mm_local_group_ids_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND]) >>
  Cases_on `rep_of_group xs h`
  >- gvs[rep_map_of_groups_def] >>
  rename1 `rep_of_group xs h = SOME result` >>
  PairCases_on `result` >>
  drule mm_local_rep_member >> strip_tac >> gvs[] >>
  `result0 <> id` by
    (strip_tac >> gvs[] >>
     imp_res_tac mm_local_rep_member >>
     `h = cg` by (irule mm_local_projected_owner >>
       qexistsl [`h::groups`, `id`, `proj`] >> simp[]) >> gvs[]) >>
  gvs[rep_map_of_groups_def]
QED

Theorem mm_local_scan_rep_lookup:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  (!v li. dfg_get_def dfg v = SOME li ==> ~proj li.inst_id) /\
  proj id /\ MEM cg (scan_block dfg mode bb).ss_flushed /\
  rep_of_group bb.bb_instructions cg = SOME (id,cg) ==>
  ALOOKUP (rep_map_of_groups bb.bb_instructions
    (scan_block dfg mode bb).ss_flushed) id = SOME cg
Proof
  metis_tac[mm_local_scan_projected_unique, mm_local_rep_lookup]
QED

Theorem mm_local_retained_store_rep_or_pin[local]:
  MEM st xs /\ st.inst_opcode NOTIN {MLOAD; CALLDATALOAD; DLOAD} /\
  dfg_get_inst_by_id dfg st.inst_id = SOME st /\
  MEM cg groups /\ MEM st.inst_id cg.cg_inst_ids /\
  ~MEM st.inst_id (nop_ids_of_groups dfg mode xs groups) ==>
  ?rep. rep_of_group xs cg = SOME (rep,cg) /\
    (rep = st.inst_id \/ rep_pin_id dfg mode rep cg = SOME st.inst_id)
Proof
  strip_tac >>
  `MEM st.inst_id (sort_ids_by_block xs cg.cg_inst_ids)` by
    (simp[sort_ids_by_block_def, MEM_FILTER, MEM_MAP] >> metis_tac[]) >>
  `~MEM st.inst_id (nop_ids_of_group dfg mode xs cg)` by
    (gvs[nop_ids_of_groups_def, MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  Cases_on `REVERSE (sort_ids_by_block xs cg.cg_inst_ids)`
  >- metis_tac[MEM_REVERSE, MEM] >>
  rename1 `REVERSE (sort_ids_by_block xs cg.cg_inst_ids) = rep::earlier` >>
  qexists `rep` >> simp[rep_of_group_def] >>
  Cases_on `rep = st.inst_id` >- simp[] >>
  `MEM st.inst_id earlier` by metis_tac[MEM_REVERSE, MEM] >>
  qpat_x_assum `~MEM _ (nop_ids_of_group _ _ _ _)` mp_tac >>
  simp[nop_ids_of_group_def, MEM_FILTER, MEM_REVERSE] >>
  Cases_on `mode` >> gvs[mode_load_opcode_def]
QED

Theorem mm_local_retained_store_rep:
  MEM st xs /\ st.inst_opcode NOTIN {MLOAD; CALLDATALOAD; DLOAD} /\
  dfg_get_inst_by_id dfg st.inst_id = SOME st /\
  MEM cg groups /\ MEM st.inst_id cg.cg_inst_ids /\
  ~MEM st.inst_id (nop_ids_of_groups dfg mode xs groups) /\
  (!rep. rep_pin_id dfg mode rep cg <> SOME st.inst_id) ==>
  rep_of_group xs cg = SOME (st.inst_id,cg)
Proof
  metis_tac[mm_local_retained_store_rep_or_pin]
QED

Theorem mm_local_deleted_unpinned[local]:
  MEM id (nop_ids_of_group dfg mode insts cg) ==>
  ?rep. rep_of_group insts cg = SOME (rep,cg) /\
        rep_pin_id dfg mode rep cg <> SOME id
Proof
  simp[nop_ids_of_group_def, rep_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block insts cg.cg_inst_ids)` >>
  simp[MEM_FILTER] >> metis_tac[]
QED

Theorem mm_local_deleted_load_users[local]:
  dfg_get_inst_by_id dfg id = SOME load /\
  load.inst_opcode = mode_load_opcode mode /\
  load.inst_outputs = [v] /\
  MEM id (nop_ids_of_group dfg mode insts cg) ==>
  EVERY (\u. MEM u.inst_id cg.cg_inst_ids) (dfg_get_uses dfg v)
Proof
  simp[nop_ids_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block insts cg.cg_inst_ids)` >>
  simp[MEM_FILTER, load_safe_to_nop_def] >> strip_tac >> gvs[]
QED

Theorem mm_local_deleted_load_certificate[local]:
  dfg_get_inst_by_id dfg id = SOME load /\
  load.inst_opcode = mode_load_opcode mode /\
  load.inst_outputs = [v] /\
  MEM id (nop_ids_of_groups dfg mode insts groups) ==>
  ?cg rep. MEM cg groups /\
    rep_of_group insts cg = SOME (rep,cg) /\
    rep_pin_id dfg mode rep cg <> SOME id /\
    EVERY (\u. MEM u.inst_id cg.cg_inst_ids) (dfg_get_uses dfg v)
Proof
  strip_tac >>
  qpat_x_assum `MEM id (nop_ids_of_groups _ _ _ _)` mp_tac >>
  simp[nop_ids_of_groups_def, MEM_FLAT, MEM_MAP] >> strip_tac >> gvs[] >>
  drule mm_local_deleted_load_users >> simp[] >> strip_tac >>
  drule mm_local_deleted_unpinned >> strip_tac >>
  metis_tac[]
QED

Theorem mm_local_phase_expansion[local]:
  mm_local_phase dfg phase (bb,sk) = (bb',sk') ==>
  (phase = NONE ==>
    mm_flat_map_supply
      (UNCURRY apply_memzero_inst_supply
        (memzero_group_edits (scan_block_memzero dfg bb).mz_flushed))
      sk bb.bb_instructions = (bb'.bb_instructions,sk')) /\
  (!mode. phase = SOME mode ==>
    ?dfg'. FOLDL
      (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (bb.bb_instructions,dfg,sk) (scan_block dfg mode bb).ss_flushed =
      (bb'.bb_instructions,dfg',sk'))
Proof
  Cases_on `phase`
  >- (simp[mm_local_phase_def, transform_block_memzero_supply_def] >>
      pairarg_tac >> simp[AllCaseEqs()] >> strip_tac >> gvs[]) >>
  simp[mm_local_phase_def, transform_block_mode_supply_def, mm_transform_mode_def] >>
  Cases_on `FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) x)
    (bb.bb_instructions,dfg,sk) (scan_block dfg x bb).ss_flushed` >>
  rename1 `FOLDL _ _ _ = (insts,tail)` >> Cases_on `tail` >>
  simp[] >> strip_tac >> gvs[]
QED

Theorem mm_local_phase_other_load_origin[local]:
  mm_local_phase dfg phase (bb,s) = (cc,t) /\ phase <> SOME other /\
  MEM i cc.bb_instructions /\ i.inst_opcode = mode_load_opcode other ==>
  MEM i bb.bb_instructions
Proof
  Cases_on `phase` >> simp[mm_local_phase_def] >>
  metis_tac[transform_block_memzero_supply_load_origin,
    transform_block_mode_supply_other_load_origin]
QED

Theorem mm_local_pending_load_origin:
  !fn0 supply index k bb sk mode i.
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM (SOME mode) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  MEM i bb.bb_instructions /\ i.inst_opcode = mode_load_opcode mode ==>
  MEM i (EL index fn0.fn_blocks).bb_instructions
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >>
  gvs[] >>
  drule mm_local_phase_other_load_origin >>
  simp[] >> strip_tac >> metis_tac[merge_mode_distinct]
QED

Theorem mm_local_phase_ids[local]:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) cc.bb_instructions) /\
  s.irs_next_inst <= t.irs_next_inst /\
  EVERY (\i. i.inst_id < t.irs_next_inst) cc.bb_instructions /\
  (!i. MEM i cc.bb_instructions ==>
    MEM i.inst_id (MAP (\j. j.inst_id) bb.bb_instructions) \/
    (s.irs_next_inst <= i.inst_id /\ i.inst_id < t.irs_next_inst))
Proof
  Cases_on `phase` >> simp[mm_local_phase_def] >>
  metis_tac[transform_block_memzero_supply_ids, transform_block_mode_supply_ids]
QED

Theorem mm_local_prefix_ids[local]:
  !fn0 supply index k bb sk.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions) /\
  EVERY (\i. i.inst_id < supply.irs_next_inst)
    (EL index fn0.fn_blocks).bb_instructions ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  supply.irs_next_inst <= sk.irs_next_inst /\
  EVERY (\i. i.inst_id < sk.irs_next_inst) bb.bb_instructions /\
  (!i. MEM i bb.bb_instructions ==>
    MEM i.inst_id (MAP (\j. j.inst_id) (EL index fn0.fn_blocks).bb_instructions) \/
    (supply.irs_next_inst <= i.inst_id /\ i.inst_id < sk.irs_next_inst))
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- (simp[mm_local_prefix_zero] >> metis_tac[MEM_MAP]) >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) prev.bb_instructions) /\
   supply.irs_next_inst <= sp.irs_next_inst /\
   EVERY (\i. i.inst_id < sp.irs_next_inst) prev.bb_instructions /\
   (!i. MEM i prev.bb_instructions ==>
     MEM i.inst_id (MAP (\j. j.inst_id) (EL index fn0.fn_blocks).bb_instructions) \/
     (supply.irs_next_inst <= i.inst_id /\ i.inst_id < sp.irs_next_inst))`
    by (first_x_assum irule >> simp[]) >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  drule_all mm_local_phase_ids >> strip_tac >>
  conj_tac >- simp[] >>
  conj_tac >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  conj_tac >- simp[] >>
  rpt strip_tac >> irule inst_id_interval_compose >>
  qexistsl [`sp.irs_next_inst`, `prev.bb_instructions`, `bb.bb_instructions`] >> simp[]
QED

Theorem mm_local_prefix_id_distinct:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions) /\
  EVERY (\i. i.inst_id < supply.irs_next_inst) (EL index fn0.fn_blocks).bb_instructions ==>
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)
Proof
  metis_tac[mm_local_prefix_ids]
QED

Theorem mm_local_prefix_id_origin[local]:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions) /\
  EVERY (\i. i.inst_id < supply.irs_next_inst) (EL index fn0.fn_blocks).bb_instructions /\
  MEM i bb.bb_instructions ==>
  MEM i.inst_id (MAP (\j. j.inst_id) (EL index fn0.fn_blocks).bb_instructions) \/
  (supply.irs_next_inst <= i.inst_id /\ i.inst_id < sk.irs_next_inst)
Proof
  metis_tac[mm_local_prefix_ids]
QED

Theorem mm_local_prefix_phi_origin:
  !fn0 supply index k bb sk i.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
  MEM i (EL index fn0.fn_blocks).bb_instructions
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `MEM i prev.bb_instructions` by
    (Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
     gvs[mm_local_phase_def] >>
     metis_tac[transform_block_memzero_supply_phi_origin,
       transform_block_mode_supply_phi_origin]) >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem mm_local_prefix_label:
  !k bb sk. k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
    bb.bb_label = (EL index fn0.fn_blocks).bb_label
Proof
  Induct >> simp[mm_local_prefix_zero] >> rpt gen_tac >> strip_tac >>
  `k < 4 /\ k <= 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix _ _ _ k = (prev,sp)` >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  drule_all mm_local_phase_label >>
  first_x_assum (qspecl_then [`prev`,`sp`] mp_tac) >> simp[]
QED

Theorem mm_local_prefix_wf_last:
  wf_function fn0 /\ ssa_form fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  bb_well_formed bb /\
  LAST bb.bb_instructions = LAST (EL index fn0.fn_blocks).bb_instructions /\
  bb.bb_label = (EL index fn0.fn_blocks).bb_label
Proof
  strip_tac >>
  drule_all mm_local_prefix_label >> strip_tac >> simp[] >>
  irule mm_local_prefix_supply_wf_last >>
  goal_assum (drule_at Any) >>
  fs[ir_supply_covers_fn_def] >>
  metis_tac[mm_outputs_covered_fn, ir_supply_covers_fn_def]
QED

Theorem mm_local_prefix_cfg_shape[local]:
  wf_function fn0 /\ ssa_form fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  MAP (\b. (b.bb_label, bb_succs b)) (LUPDATE bb index fn0.fn_blocks) =
  MAP (\b. (b.bb_label, bb_succs b)) fn0.fn_blocks
Proof
  strip_tac >> drule_all mm_local_prefix_wf_last >> strip_tac >>
  `bb_succs bb = bb_succs (EL index fn0.fn_blocks)` by
    (`bb.bb_instructions <> [] /\
      (EL index fn0.fn_blocks).bb_instructions <> []` by
       (metis_tac[wf_function_def, MEM_EL, bb_well_formed_def]) >>
     simp[venomInstTheory.bb_succs_def] >>
     Cases_on `bb.bb_instructions` >>
     Cases_on `(EL index fn0.fn_blocks).bb_instructions` >> gvs[]) >>
  simp[LUPDATE_MAP] >>
  `((\b. (b.bb_label, bb_succs b)) bb) =
   EL index (MAP (\b. (b.bb_label, bb_succs b)) fn0.fn_blocks)` by
    simp[EL_MAP] >>
  gvs[LUPDATE_SAME]
QED

Theorem mm_local_prefix_cfg_transport[local]:
  wf_function fn0 /\ ssa_form fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks ==>
  fn_labels fn = fn_labels fn0 /\
  fn_entry_label fn = fn_entry_label fn0 /\
  fn_cfg_edge fn = fn_cfg_edge fn0 /\
  (!l. fn_reachable fn l <=> fn_reachable fn0 l) /\
  (!d n. fn_dominates fn d n <=> fn_dominates fn0 d n) /\
  (all_reachable fn <=> all_reachable fn0)
Proof
  strip_tac >>
  `MAP (\b. (b.bb_label, bb_succs b)) fn.fn_blocks =
   MAP (\b. (b.bb_label, bb_succs b)) fn0.fn_blocks` by
    (gvs[] >> irule mm_local_prefix_cfg_shape >> metis_tac[]) >>
  `fn_cfg_edge fn = fn_cfg_edge fn0` by
    (irule cfg_blocks_edges >> simp[]) >>
  `fn_labels fn = fn_labels fn0` by
    (pure_rewrite_tac[venomInstTheory.fn_labels_def] >>
     metis_tac[makeSsaCurrentCfgTheory.block_succs_map_labels]) >>
  `fn_entry_label fn = fn_entry_label fn0` by
    simp[makeSsaCurrentCfgTheory.succs_map_cfg_edge] >>
  `!l d n. (fn_reachable fn l <=> fn_reachable fn0 l) /\
    (fn_dominates fn d n <=> fn_dominates fn0 d n)` by
    (rpt gen_tac >> irule current_wf_cfg_dominance >> simp[]) >>
  `all_reachable fn <=> all_reachable fn0` by
    (qpat_x_assum `fn = _` kall_tac >>
     pure_rewrite_tac[all_reachable_def] >>
     `!l. MEM l (fn_labels fn) <=> MEM l (fn_labels fn0)` by simp[] >>
     fs[venomInstTheory.fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  simp[]
QED

Theorem mm_local_flat_map_supply_member:
  !xs s ys t q.
  mm_flat_map_supply f s xs = (ys,t) /\ MEM q xs /\
  (!r out z. f r q = (out,z) ==> MEM q out) ==> MEM q ys
Proof
  Induct_on `xs` >> simp[mm_flat_map_supply_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >> metis_tac[MEM_APPEND]
QED

Theorem mm_local_memzero_chunk_use[local]:
  apply_memzero_inst_supply ns rm s i = (out,t) /\
  j < LENGTH out /\ MEM v (venomInst$inst_uses (EL j out)) ==>
  (EL j out = i /\ MEM v (venomInst$inst_uses i)) \/
  (?a. a < j /\ MEM v (EL a out).inst_outputs)
Proof
  simp[apply_memzero_inst_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def,
      mk_memzero_calldatacopy_def, venomInstTheory.inst_uses_def,
      venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def] >>
  `j = 0 \/ j = 1` by decide_tac >>
  gvs[venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def] >>
  qexists_tac `0` >> simp[]
QED

Theorem mm_local_mode_chunk_use[local]:
  apply_groups_inst_supply mode ns rm s i = (out,t) /\
  j < LENGTH out /\ MEM v (venomInst$inst_uses (EL j out)) ==>
  (EL j out = i /\ MEM v (venomInst$inst_uses i)) \/
  (?a. a < j /\ MEM v (EL a out).inst_outputs)
Proof
  simp[apply_groups_inst_supply_def, AllCaseEqs()] >> strip_tac >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def, venomInstTheory.inst_uses_def,
      venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def] >>
  `j = 0 \/ j = 1` by decide_tac >>
  gvs[venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def] >>
  qexists_tac `0` >> simp[]
QED


Theorem mm_local_flat_map_supply_use_order[local]:
  (!s i out t j v.
    f s i = (out,t) /\ j < LENGTH out /\
    MEM v (venomInst$inst_uses (EL j out)) ==>
    (EL j out = i /\ MEM v (venomInst$inst_uses i)) \/
    (?a. a < j /\ MEM v (EL a out).inst_outputs)) ==>
  !xs s ys t j v.
  mm_flat_map_supply f s xs = (ys,t) /\ j < LENGTH ys /\
  MEM v (venomInst$inst_uses (EL j ys)) ==>
  (?b r chunk z. b < LENGTH xs /\ f r (EL b xs) = (chunk,z) /\
    MEM (EL j ys) chunk /\ EL j ys = EL b xs /\
    MEM v (venomInst$inst_uses (EL b xs)) /\
    (!q. MEM q (TAKE b xs) /\
      (!r out z. f r q = (out,z) ==> MEM q out) ==>
      ?c. c < j /\ EL c ys = q)) \/
  (?a. a < j /\ MEM v (EL a ys).inst_outputs)
Proof
  strip_tac >> Induct_on `xs` >- simp[mm_flat_map_supply_def] >>
  rpt gen_tac >>
  simp[Once mm_flat_map_supply_def, AllCaseEqs()] >> strip_tac >>
  rename1 `f s h = (out,s1)` >>
  Cases_on `j < LENGTH out`
  >- (gvs[EL_APPEND_EQN] >>
      qpat_x_assum `!s i out t j v. _` drule >>
      disch_then drule >> disch_then drule >> strip_tac
      >- (disj1_tac >> qexistsl [`0`, `s`, `out`, `s1`] >> simp[] >>
          metis_tac[MEM_EL]) >>
      disj2_tac >> qexists_tac `a` >> simp[EL_APPEND_EQN]) >>
  `j - LENGTH out < LENGTH outs` by (gvs[] >> decide_tac) >>
  `MEM v (venomInst$inst_uses (EL (j - LENGTH out) outs))` by
    gvs[EL_APPEND_EQN] >>
  first_x_assum drule >> disch_then drule >> disch_then drule >> strip_tac
  >- (disj1_tac >> qexistsl [`SUC b`, `r`, `chunk`, `z`] >>
      gvs[EL_APPEND_EQN] >> rpt strip_tac >>
      gvs[TAKE_def]
      >- (`MEM h out` by metis_tac[] >>
          qpat_x_assum `MEM h out` (mp_tac o REWRITE_RULE [MEM_EL]) >>
          disch_then (qx_choose_then `pos` strip_assume_tac) >>
          qexists_tac `pos` >> simp[EL_APPEND_EQN] >> decide_tac) >>
      first_x_assum drule >> disch_then drule >> strip_tac >>
      qexists_tac `LENGTH out + c` >> simp[EL_APPEND_EQN] >> decide_tac) >>
  disj2_tac >> qexists_tac `LENGTH out + a` >>
  gvs[EL_APPEND_EQN] >> decide_tac
QED

Theorem mm_local_use_order_transport:
  (!s i out t j v.
    f s i = (out,t) /\ j < LENGTH out /\ MEM v (inst_uses (EL j out)) ==>
    (EL j out = i /\ MEM v (inst_uses i)) \/
    (?a. a < j /\ MEM v (EL a out).inst_outputs)) /\
  mm_flat_map_supply f s xs = (ys,t) /\
  (!q u v. MEM q xs /\ MEM v q.inst_outputs /\
    MEM u ys /\ MEM v (inst_uses u) ==>
    !r out z. f r q = (out,z) ==> MEM q out) ==>
  !j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  drule mm_local_flat_map_supply_use_order >> disch_then drule_all >> strip_tac
  >- (disj2_tac >> qexists_tac `b` >> simp[] >> rpt strip_tac >>
      `MEM (EL a xs) (TAKE b xs)` by
        (simp[MEM_EL] >> qexists_tac `a` >> simp[LENGTH_TAKE, EL_TAKE]) >>
      `MEM (EL a xs) xs /\ MEM (EL j ys) ys` by metis_tac[EL_MEM, arithmeticTheory.LESS_TRANS] >>
      qpat_assum `!q. MEM q (TAKE b xs) /\ _ ==> _`
        (qspec_then `EL a xs` mp_tac) >>
      impl_tac >- metis_tac[] >> simp[]) >>
  metis_tac[]
QED

Theorem mm_local_mode_old_use:
  apply_groups_inst_supply mode ns rm s i = (out,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!j v. MEM j out /\ MEM v (venomInst$inst_uses j) /\
    MEM v s.irs_used_vars ==> j = i)
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def, venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def,
      irSupplyTheory.fresh_inst_id_def] >>
  drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >> gvs[]
QED

Theorem mm_local_memzero_old_use:
  apply_memzero_inst_supply ns rm s i = (out,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!j v. MEM j out /\ MEM v (venomInst$inst_uses j) /\
    MEM v s.irs_used_vars ==> j = i)
Proof
  rw[apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def,
      venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def, irSupplyTheory.fresh_inst_id_def] >>
  drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >> gvs[]
QED

Theorem mm_local_list_old_vars:
  !vars f xs s ys t.
  (!u i out w. f u i = (out,w) ==>
    (!v. MEM v u.irs_used_vars ==> MEM v w.irs_used_vars) /\
    (!j v. MEM j out /\ MEM v (vars j) /\
      MEM v u.irs_used_vars ==> j = i)) /\
  mm_flat_map_supply f s xs = (ys,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!j v. MEM j ys /\ MEM v (vars j) /\
    MEM v s.irs_used_vars ==> MEM j xs)
Proof
  ntac 2 gen_tac >> Induct >> simp[mm_flat_map_supply_def] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
  qpat_assum `!u i out w. _` drule >> strip_tac >>
  qpat_x_assum `!s ys t. _` (qspecl_then [`s1`, `outs`, `t`] mp_tac) >>
  (impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[])) >> strip_tac >>
  simp[MEM_APPEND] >> metis_tac[]
QED

Theorem mm_local_copy_group_old_vars[local]:
  (!u cg i out w. apply_groups_inst_supply mode [] [(i.inst_id,cg)] u i = (out,w) ==>
    (!v. MEM v u.irs_used_vars ==> MEM v w.irs_used_vars) /\
    (!j v. MEM j out /\ MEM v (vars j) /\ MEM v u.irs_used_vars ==> j = i)) /\
  (!i. vars (mk_nop_from i) = []) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!j v. MEM j ys /\ MEM v (vars j) /\ MEM v s.irs_used_vars ==> MEM j xs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def] >>
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)` >> simp[] >>
  rename1 `FIND _ _ = SOME rep` >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> strip_tac >> simp[] >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >>
  qpat_x_assum `MEM j (if _ then _ else _)` mp_tac >>
  rpt IF_CASES_TAC >> simp[] >-
    (strip_tac >> `j = rep` by metis_tac[] >> simp[]) >>
  strip_tac >> gvs[]
QED

Theorem mm_local_copy_groups_old_vars[local]:
  (!u cg i out w. apply_groups_inst_supply mode [] [(i.inst_id,cg)] u i = (out,w) ==>
    (!v. MEM v u.irs_used_vars ==> MEM v w.irs_used_vars) /\
    (!j v. MEM j out /\ MEM v (vars j) /\ MEM v u.irs_used_vars ==> j = i)) /\
  (!i. vars (mk_nop_from i) = []) ==>
  !groups xs dfg s ys g t.
    FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
      (xs,dfg,s) groups = (ys,g,t) ==>
    (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
    (!j v. MEM j ys /\ MEM v (vars j) /\ MEM v s.irs_used_vars ==> MEM j xs)
Proof
  strip_tac >> Induct >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid` >> fs[markerTheory.Abbrev_def] >>
  qpat_x_assum `(_,_,_) = mm_apply_copy_group _ _ _ _` (assume_tac o SYM) >>
  qpat_assum `mm_apply_copy_group _ _ _ _ = _` (fn eq =>
    qpat_x_assum `FOLDL _ _ _ = _` (assume_tac o REWRITE_RULE [eq])) >>
  drule_all mm_local_copy_group_old_vars >> strip_tac >>
  first_x_assum drule >> strip_tac >> metis_tac[]
QED

Theorem mm_local_phase_old_vars[local]:
  (!mode u cg i out w.
    apply_groups_inst_supply mode [] [(i.inst_id,cg)] u i = (out,w) ==>
    (!v. MEM v u.irs_used_vars ==> MEM v w.irs_used_vars) /\
    (!j v. MEM j out /\ MEM v (vars j) /\ MEM v u.irs_used_vars ==> j = i)) /\
  (!ns rm u i out w. apply_memzero_inst_supply ns rm u i = (out,w) ==>
    (!v. MEM v u.irs_used_vars ==> MEM v w.irs_used_vars) /\
    (!j v. MEM j out /\ MEM v (vars j) /\ MEM v u.irs_used_vars ==> j = i)) /\
  (!i. vars (mk_nop_from i) = []) /\
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!i v. MEM i cc.bb_instructions /\ MEM v (vars i) /\
    MEM v s.irs_used_vars ==> MEM i bb.bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule mm_local_phase_expansion >> strip_tac >>
  Cases_on `phase`
  >- (gvs[] >> Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
      gvs[] >> drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_local_list_old_vars >>
      disch_then (qspec_then `vars` irule) >>
      qpat_assum `!ns rm u i out w. _` (qspecl_then [`q`,`r`] ACCEPT_TAC)) >>
  gvs[] >>
  drule_at (Pat `FOLDL _ _ _ = _`) mm_local_copy_groups_old_vars >>
  disch_then (qspec_then `vars` irule) >>
  simp[] >> qpat_assum `!mode u cg i out w. _` (qspec_then `x` ACCEPT_TAC)
QED

Theorem mm_local_phase_old_use[local]:
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!i v. MEM i cc.bb_instructions /\ MEM v (venomInst$inst_uses i) /\
    MEM v s.irs_used_vars ==> MEM i bb.bb_instructions)
Proof
  strip_tac >>
  drule_at (Pat `mm_local_phase _ _ _ = _`) mm_local_phase_old_vars >>
  disch_then (qspec_then `venomInst$inst_uses` irule) >>
  rpt conj_tac
  >- simp[mk_nop_from_def, venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def]
  >- (rpt gen_tac >> MATCH_ACCEPT_TAC mm_local_memzero_old_use) >>
  rpt gen_tac >> MATCH_ACCEPT_TAC mm_local_mode_old_use
QED

Theorem mm_local_prefix_old_use[local]:
  !fn0 supply index k bb sk.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
  (!v. MEM v supply.irs_used_vars ==> MEM v sk.irs_used_vars) /\
  (!i v. MEM i bb.bb_instructions /\ MEM v (venomInst$inst_uses i) /\
    MEM v supply.irs_used_vars ==> MEM i (EL index fn0.fn_blocks).bb_instructions)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `(!v. MEM v supply.irs_used_vars ==> MEM v sp.irs_used_vars) /\
   (!i v. MEM i prev.bb_instructions /\ MEM v (venomInst$inst_uses i) /\
     MEM v supply.irs_used_vars ==> MEM i (EL index fn0.fn_blocks).bb_instructions)`
    by (first_x_assum irule >> simp[]) >>
  drule mm_local_phase_old_use >> strip_tac >> metis_tac[]
QED

Theorem mm_local_prefix_used_vars_mono:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM v supply.irs_used_vars ==> MEM v sk.irs_used_vars
Proof
  metis_tac[mm_local_prefix_old_use]
QED

Theorem mm_local_scan_lookup_step:
  FLOOKUP (scan_inst dfg mode ss inst).ss_loads v = SOME a ==>
  FLOOKUP ss.ss_loads v = SOME a \/
  (inst.inst_opcode = mode_load_opcode mode /\
   ?w. inst.inst_operands = [Lit w] /\ inst.inst_outputs = [v] /\ a = w2n w)
Proof
  simp[scan_inst_def] >> IF_CASES_TAC
  >- (simp[scan_load_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >>
        gvs[hard_barrier_def, operand_lit_val_def]) >>
      rpt IF_CASES_TAC >>
      gvs[flush_copies_def, finite_mapTheory.FLOOKUP_UPDATE,
          AllCaseEqs()] >> Cases_on `h` >>
      gvs[operand_lit_val_def] >> metis_tac[]) >>
  IF_CASES_TAC
  >- (simp[scan_store_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[hard_barrier_def]) >>
      simp[flush_hazards_def] >> rpt IF_CASES_TAC >>
      gvs[flush_copies_def, invalidate_loads_def,
          finite_mapTheory.FLOOKUP_DRESTRICT, AllCaseEqs()]) >>
  IF_CASES_TAC
  >- (simp[scan_bulk_copy_def] >>
      rpt (BasicProvers.TOP_CASE_TAC >> gvs[hard_barrier_def]) >>
      simp[flush_hazards_def] >> rpt IF_CASES_TAC >>
      gvs[flush_copies_def, invalidate_loads_def,
          finite_mapTheory.FLOOKUP_DRESTRICT, AllCaseEqs()]) >>
  IF_CASES_TAC >> simp[hard_barrier_def]
QED

Theorem mm_local_scan_lookup_fold[local]:
  !xs ss v a.
  FLOOKUP (FOLDL (scan_inst dfg mode) ss xs).ss_loads v = SOME a ==>
  FLOOKUP ss.ss_loads v = SOME a \/
  ?q w. MEM q xs /\ q.inst_opcode = mode_load_opcode mode /\
    q.inst_operands = [Lit w] /\ q.inst_outputs = [v] /\ a = w2n w
Proof
  Induct >> simp[] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac
  >- (drule mm_local_scan_lookup_step >> strip_tac >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem mm_local_scan_lookup_origin:
  FLOOKUP (FOLDL (scan_inst dfg mode) empty_scan_state xs).ss_loads v = SOME a ==>
  ?q w. MEM q xs /\ q.inst_opcode = mode_load_opcode mode /\
    q.inst_operands = [Lit w] /\ q.inst_outputs = [v] /\ a = w2n w
Proof
  strip_tac >> drule mm_local_scan_lookup_fold >>
  simp[empty_scan_state_def]
QED

Theorem mm_local_fold_roles:
  !is pre post xs. xs = pre ++ is ++ post /\
  mm_local_scan_every (mm_local_group_roles dfg mode xs)
    (FOLDL (scan_inst dfg mode) empty_scan_state pre) ==>
  mm_local_scan_every (mm_local_group_roles dfg mode xs)
    (FOLDL (scan_inst dfg mode) empty_scan_state (pre ++ is))
Proof
  Induct_on `is` >- (rpt strip_tac >> gvs[]) >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`pre ++ [h]`, `post`, `xs`] mp_tac) >>
  simp[APPEND_ASSOC, FOLDL_APPEND] >> disch_then irule >>
  irule mm_local_inst_roles >> simp[MEM_APPEND] >>
  reverse conj_tac >- metis_tac[GSYM APPEND_ASSOC] >>
  rpt strip_tac >> drule mm_local_scan_lookup_origin >> strip_tac >>
  gvs[MEM_SPLIT] >> metis_tac[APPEND_ASSOC, APPEND]
QED

Theorem mm_local_scan_group_roles[local]:
  MEM cg (scan_block dfg mode bb).ss_flushed ==>
  mm_local_group_roles dfg mode bb.bb_instructions cg
Proof
  `mm_local_scan_every (mm_local_group_roles dfg mode bb.bb_instructions)
    (scan_block dfg mode bb)` by
    (simp[scan_block_def] >> irule mm_local_barrier_every >>
     mp_tac (Q.SPECL [`bb.bb_instructions`, `[]`, `[]`, `bb.bb_instructions`]
       mm_local_fold_roles) >>
     simp[mm_local_scan_every_def, empty_scan_state_def]) >>
  gvs[mm_local_scan_every_def, EVERY_MEM]
QED

Theorem mm_local_scan_group_roles_elim[local]:
  MEM cg (scan_block dfg mode bb).ss_flushed /\ MEM id cg.cg_inst_ids ==>
  (?st dst v. MEM st bb.bb_instructions /\ st.inst_id = id /\
    st.inst_opcode = MSTORE /\ st.inst_operands = [Lit dst; Var v]) \/
  (?cp dst src len. MEM cp bb.bb_instructions /\ cp.inst_id = id /\
    cp.inst_opcode = mode_copy_opcode mode /\
    cp.inst_operands = [Lit dst; Lit src; Lit len]) \/
  (?pre q mid st post v addr dst li.
    bb.bb_instructions = pre ++ [q] ++ mid ++ [st] ++ post /\
    q.inst_opcode = mode_load_opcode mode /\
    q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
    st.inst_opcode = MSTORE /\ st.inst_operands = [Lit dst; Var v] /\
    dfg_get_def dfg v = SOME li /\ li.inst_id = id /\
    MEM st.inst_id cg.cg_inst_ids)
Proof
  strip_tac >> drule mm_local_scan_group_roles >>
  simp[mm_local_group_roles_def]
QED

Theorem mm_local_mode_old_output_var[local]:
  apply_groups_inst_supply mode ns rm s i = (out,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!j v. MEM j out /\ MEM v j.inst_outputs /\
    MEM v s.irs_used_vars ==> j = i)
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def, irSupplyTheory.fresh_inst_id_def] >>
  drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >> gvs[]
QED

Theorem mm_local_memzero_old_output_var[local]:
  apply_memzero_inst_supply ns rm s i = (out,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!j v. MEM j out /\ MEM v j.inst_outputs /\
    MEM v s.irs_used_vars ==> j = i)
Proof
  rw[apply_memzero_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_zero_store_inst_def, mk_memzero_calldatacopy_def,
      irSupplyTheory.fresh_inst_id_def] >>
  drule irSupplyTheory.fresh_ir_var_contract >> strip_tac >> gvs[]
QED

Theorem mm_local_phase_old_output_var[local]:
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!i v. MEM i cc.bb_instructions /\ MEM v i.inst_outputs /\
    MEM v s.irs_used_vars ==> MEM i bb.bb_instructions)
Proof
  strip_tac >>
  drule_at (Pat `mm_local_phase _ _ _ = _`) mm_local_phase_old_vars >>
  disch_then (qspec_then `\i:instruction. i.inst_outputs` (irule o CONV_RULE (DEPTH_CONV BETA_CONV))) >>
  rpt conj_tac
  >- simp[mk_nop_from_def]
  >- (rpt gen_tac >> MATCH_ACCEPT_TAC mm_local_memzero_old_output_var) >>
  rpt gen_tac >> MATCH_ACCEPT_TAC mm_local_mode_old_output_var
QED

Theorem mm_local_prefix_old_output_var[local]:
  !fn0 supply index k bb sk.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
  (!v. MEM v supply.irs_used_vars ==> MEM v sk.irs_used_vars) /\
  (!i v. MEM i bb.bb_instructions /\ MEM v i.inst_outputs /\
    MEM v supply.irs_used_vars ==> MEM i (EL index fn0.fn_blocks).bb_instructions)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `(!v. MEM v supply.irs_used_vars ==> MEM v sp.irs_used_vars) /\
   (!i v. MEM i prev.bb_instructions /\ MEM v i.inst_outputs /\
     MEM v supply.irs_used_vars ==> MEM i (EL index fn0.fn_blocks).bb_instructions)`
    by (first_x_assum irule >> simp[]) >>
  drule mm_local_phase_old_output_var >> strip_tac >> metis_tac[]
QED

Theorem mm_local_prefix_producer_identify:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM q bb.bb_instructions /\ MEM v q.inst_outputs /\
  dfg_get_def (dfg_build_function fn0) v = SOME li ==> q = li
Proof
  rpt strip_tac >>
  drule dfgCorrectnessProofTheory.dfg_build_function_correct_proof >> strip_tac >>
  `MEM v supply.irs_used_vars` by
    (mp_tac (Q.SPECL [`fn0.fn_blocks`, `supply.irs_used_vars`]
      mmSupplySsaProofsTheory.mm_outputs_covered_blocks) >>
     gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_vars_def,
         list_subset_def, EVERY_MEM, venomInstTheory.fn_insts_def, MEM_FLAT, MEM_MAP] >>
     metis_tac[]) >>
  `MEM q (EL index fn0.fn_blocks).bb_instructions` by
    metis_tac[mm_local_prefix_old_output_var] >>
  `MEM q (fn_insts fn0)` by
    (irule venomFnInstsProofsTheory.MEM_fn_insts >>
     qexists_tac `EL index fn0.fn_blocks` >> simp[EL_MEM]) >>
  irule allocaRemapSSATheory.ssa_unique_output >>
  conj_tac
  >- (qexists_tac `fn0` >> gvs[wf_ssa_def]) >>
  qexists_tac `v` >> simp[]
QED

Theorem mm_local_prefix_group_roles_elim:
  mm_dfg_matches dfg insts /\ EVERY (\i. MEM i insts) bb.bb_instructions /\
  MEM cg (scan_block dfg mode bb).ss_flushed /\
  MEM id cg.cg_inst_ids ==>
  (?st dst v. MEM st bb.bb_instructions /\ st.inst_id = id /\
    st.inst_opcode = MSTORE /\ st.inst_operands = [Lit dst; Var v]) \/
  (?cp dst src len. MEM cp bb.bb_instructions /\ cp.inst_id = id /\
    cp.inst_opcode = mode_copy_opcode mode /\
    cp.inst_operands = [Lit dst; Lit src; Lit len]) \/
  (?pre q mid st post v addr dst.
    bb.bb_instructions = pre ++ [q] ++ mid ++ [st] ++ post /\
    q.inst_opcode = mode_load_opcode mode /\
    q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
    st.inst_opcode = MSTORE /\ st.inst_operands = [Lit dst; Var v] /\
    dfg_get_def dfg v = SOME q /\ q.inst_id = id /\
    MEM st.inst_id cg.cg_inst_ids)
Proof
  rpt strip_tac >> drule_all mm_local_scan_group_roles_elim >> strip_tac
  >- metis_tac[]
  >- metis_tac[] >>
  `MEM q insts` by (fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  `dfg_get_def dfg v = SOME q` by metis_tac[mm_dfg_matches_defines, MEM] >>
  gvs[] >> metis_tac[]
QED

Theorem mm_local_rep_not_before_store[local]:
  xs = pre ++ [q] ++ mid ++ [st] ++ post /\
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
  MEM st.inst_id cg.cg_inst_ids ==>
  rep_of_group xs cg <> SOME (q.inst_id,cg)
Proof
  strip_tac >> gvs[] >>
  simp[rep_of_group_def, sort_ids_by_block_def, FILTER_APPEND_DISTRIB] >>
  Cases_on `REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
    (MAP (\i. i.inst_id) post))` >> simp[] >>
  gvs[REVERSE_APPEND, ALL_DISTINCT_APPEND] >>
  `MEM h (REVERSE (FILTER (\id. MEM id cg.cg_inst_ids)
    (MAP (\i. i.inst_id) post)))` by metis_tac[MEM] >>
  gvs[MEM_REVERSE, MEM_FILTER] >> metis_tac[]
QED

Theorem mm_local_prefix_load_not_rep:
  mm_dfg_matches dfg insts /\ EVERY (\i. MEM i insts) bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  MEM cg (scan_block dfg mode bb).ss_flushed ==>
  rep_of_group bb.bb_instructions cg <> SOME (q.inst_id,cg)
Proof
  strip_tac >> strip_tac >>
  drule mm_local_rep_member >> strip_tac >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      Cases_on `mode` >> gvs[mode_load_opcode_def])
  >- (rename1 `MEM copy_inst bb.bb_instructions` >>
      `copy_inst = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      Cases_on `mode` >> gvs[mode_load_opcode_def, mode_copy_opcode_def]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
  metis_tac[mm_local_rep_not_before_store]
QED

Theorem mm_local_prefix_load_rep_absent[local]:
  mm_dfg_matches dfg insts /\ EVERY (\i. MEM i insts) bb.bb_instructions /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode ==>
  ALOOKUP (rep_map_of_groups bb.bb_instructions
    (scan_block dfg mode bb).ss_flushed) q.inst_id = NONE
Proof
  strip_tac >> simp[alistTheory.ALOOKUP_NONE, rep_map_of_groups_def,
    MEM_MAP, MEM_FILTER] >> rpt strip_tac >>
  spose_not_then strip_assume_tac >>
  rename1 `MEM group (scan_block dfg mode bb).ss_flushed` >>
  Cases_on `rep_of_group bb.bb_instructions group` >> gvs[] >>
  rename1 `rep_of_group bb.bb_instructions group = SOME result` >>
  PairCases_on `result` >> gvs[] >>
  drule mm_local_rep_member >> strip_tac >> gvs[] >>
  metis_tac[mm_local_prefix_load_not_rep]
QED

Theorem mm_local_insert_sorted_mem:
  !cs c h. MEM h (insert_sorted cs c) <=> h = c \/ MEM h cs
Proof
  Induct >> simp[insert_sorted_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED

Theorem mm_local_insert_sorted_order:
  !cs c. SORTED (\a b. a.cg_dst <= b.cg_dst) cs ==>
    SORTED (\a b. a.cg_dst <= b.cg_dst) (insert_sorted cs c)
Proof
  Induct >> simp[insert_sorted_def] >>
  rpt gen_tac >>
  simp[sortingTheory.SORTED_EQ, relationTheory.transitive_def] >>
  strip_tac >> IF_CASES_TAC >>
  simp[sortingTheory.SORTED_EQ, relationTheory.transitive_def,
       mm_local_insert_sorted_mem] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,
       arithmeticTheory.LESS_IMP_LESS_OR_EQ, arithmeticTheory.NOT_LESS]
QED

Theorem mm_local_merge_adjacent_lower_bound[local]:
  !cs. EVERY (\g. d <= g.cg_dst) cs ==>
    EVERY (\g. d <= g.cg_dst) (merge_adjacent cs)
Proof
  ho_match_mp_tac mm_local_merge_every >> simp[copy_merge_def]
QED

Theorem mm_local_merge_adjacent_order[local]:
  !cs. SORTED (\a b. a.cg_dst <= b.cg_dst) cs ==>
    SORTED (\a b. a.cg_dst <= b.cg_dst) (merge_adjacent cs)
Proof
  recInduct merge_adjacent_ind >> simp[merge_adjacent_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `copy_can_merge c1 c2`
  >- (gvs[] >> first_x_assum match_mp_tac >>
      gvs[sortingTheory.SORTED_EQ, relationTheory.transitive_def,
          copy_merge_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  gvs[] >>
  simp[sortingTheory.SORTED_EQ, relationTheory.transitive_def] >>
  mp_tac (Q.SPEC `c2::rest`
    (Q.INST [`d` |-> `c1.cg_dst`] mm_local_merge_adjacent_lower_bound)) >>
  simp[EVERY_MEM] >>
  gvs[sortingTheory.SORTED_EQ, relationTheory.transitive_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem mm_local_merge_adjacent_ordered_every:
  (!a b. copy_can_merge a b /\ a.cg_dst <= b.cg_dst /\ P a /\ P b ==> P (copy_merge a b)) ==>
  !cs. SORTED (\a b. a.cg_dst <= b.cg_dst) cs /\ EVERY P cs ==>
    EVERY P (merge_adjacent cs)
Proof
  strip_tac >> recInduct merge_adjacent_ind >> simp[merge_adjacent_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `copy_can_merge c1 c2`
  >- (gvs[] >> first_x_assum irule >>
      gvs[sortingTheory.SORTED_EQ, relationTheory.transitive_def, copy_merge_def] >>
      metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  gvs[] >> first_x_assum irule >> gvs[sortingTheory.SORTED_DEF]
QED

Theorem mm_local_copy_merge_word_fields:
  copy_can_merge a b /\
  a.cg_dst < dimword (:256) /\ a.cg_src < dimword (:256) /\
  a.cg_length < dimword (:256) ==>
  (copy_merge a b).cg_dst < dimword (:256) /\
  (copy_merge a b).cg_src < dimword (:256) /\
  (copy_merge a b).cg_length < dimword (:256)
Proof
  simp[copy_can_merge_def, copy_merge_def, arithmeticTheory.MAX_LT,
       arithmeticTheory.SUB_RIGHT_LESS,
       wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
  decide_tac
QED

Theorem mm_local_add_copy_order:
  SORTED (\a b. a.cg_dst <= b.cg_dst) cs ==>
  SORTED (\a b. a.cg_dst <= b.cg_dst) (add_copy cs c)
Proof
  simp[add_copy_def] >>
  metis_tac[mm_local_insert_sorted_order, mm_local_merge_adjacent_order]
QED

Theorem mm_local_zero_inst_certificate[local]:
  SORTED (\a b. a.cg_dst <= b.cg_dst) mz.mz_copies /\
  EVERY P (mz.mz_flushed ++ mz.mz_copies) /\
  (!cs c. SORTED (\a b. a.cg_dst <= b.cg_dst) cs /\
    EVERY P cs /\ P c ==> EVERY P (add_copy cs c)) /\
  (!dst. is_zero_store i /\ i.inst_operands = [Lit dst; Lit 0w] ==>
    P (copy_memzero (w2n dst) 32 [i.inst_id])) /\
  (!dst v len. is_calldatasize_copy dfg i /\
    i.inst_operands = [Lit dst; Var v; Lit len] ==>
    P (copy_memzero (w2n dst) (w2n len) [i.inst_id])) ==>
  SORTED (\a b. a.cg_dst <= b.cg_dst) (scan_inst_memzero dfg mz i).mz_copies /\
  EVERY P ((scan_inst_memzero dfg mz i).mz_flushed ++
    (scan_inst_memzero dfg mz i).mz_copies)
Proof
  strip_tac >> simp[scan_inst_memzero_def] >>
  Cases_on `is_zero_store i`
  >- (fs[is_zero_store_def] >>
      rpt (CASE_TAC >> gvs[operand_lit_val_def, memzero_barrier_def, EVERY_APPEND]) >>
      gvs[oneline operand_lit_val_def, AllCaseEqs()] >>
      metis_tac[mm_local_add_copy_order]) >>
  Cases_on `is_calldatasize_copy dfg i`
  >- (fs[is_calldatasize_copy_def] >>
      rpt (CASE_TAC >> gvs[operand_lit_val_def, memzero_barrier_def, EVERY_APPEND]) >>
      gvs[oneline operand_lit_val_def, oneline operand_var_def, AllCaseEqs()] >>
      rename1 `i.inst_operands = [Lit dst; src; Lit len]` >>
      Cases_on `src` >> gvs[] >> metis_tac[mm_local_add_copy_order]) >>
  gvs[] >> IF_CASES_TAC >>
  gvs[memzero_barrier_def, EVERY_APPEND]
QED

Theorem mm_local_zero_fold_certificate:
  !xs mz. SORTED (\a b. a.cg_dst <= b.cg_dst) mz.mz_copies /\
  EVERY P (mz.mz_flushed ++ mz.mz_copies) /\
  (!cs c. SORTED (\a b. a.cg_dst <= b.cg_dst) cs /\
    EVERY P cs /\ P c ==> EVERY P (add_copy cs c)) /\
  EVERY (\i.
    (!dst. is_zero_store i /\ i.inst_operands = [Lit dst; Lit 0w] ==>
      P (copy_memzero (w2n dst) 32 [i.inst_id])) /\
    (!dst v len. is_calldatasize_copy dfg i /\
      i.inst_operands = [Lit dst; Var v; Lit len] ==>
      P (copy_memzero (w2n dst) (w2n len) [i.inst_id]))) xs ==>
  SORTED (\a b. a.cg_dst <= b.cg_dst)
    (FOLDL (scan_inst_memzero dfg) mz xs).mz_copies /\
  EVERY P ((FOLDL (scan_inst_memzero dfg) mz xs).mz_flushed ++
    (FOLDL (scan_inst_memzero dfg) mz xs).mz_copies)
Proof
  Induct_on `xs` >- simp[] >>
  pure_rewrite_tac[FOLDL, EVERY_DEF] >> rpt gen_tac >> strip_tac >>
  first_x_assum irule >>
  metis_tac[mm_local_zero_inst_certificate]
QED

Theorem mm_local_zero_group_word_fields:
  MEM g (scan_block_memzero dfg bb).mz_flushed ==>
  g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
  g.cg_length < dimword (:256)
Proof
  `32 < dimword (:256)` by
    simp[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >>
  `EVERY (\g. g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
      g.cg_length < dimword (:256)) (scan_block_memzero dfg bb).mz_flushed` by
    (simp[scan_block_memzero_def, memzero_barrier_def] >>
     mp_tac (Q.SPECL [`bb.bb_instructions`, `empty_memzero_state`]
       (Q.INST [`P` |-> `\g. g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\
         g.cg_length < dimword (:256)`] mm_local_zero_fold_certificate)) >>
     simp[empty_memzero_state_def] >> impl_tac
     >- (conj_tac
         >- (rpt strip_tac >> simp[add_copy_def] >>
             irule mm_local_merge_adjacent_ordered_every >>
             simp[mm_local_insert_sorted_order, mm_local_insert_every] >>
             rpt strip_tac >>
             drule_all (SRULE [] mm_local_copy_merge_word_fields) >> simp[]) >>
         simp[copy_memzero_def,
              SRULE [] (INST_TYPE [alpha |-> ``:256``] wordsTheory.w2n_lt)]) >>
     simp[]) >>
  fs[EVERY_MEM]
QED

Theorem mm_local_zero_producer_emit:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ q.inst_outputs <> [] ==>
  UNCURRY apply_memzero_inst_supply
    (memzero_group_edits (scan_block_memzero dfg bb).mz_flushed) r q = ([q],r)
Proof
  strip_tac >>
  `!cg. MEM cg (scan_block_memzero dfg bb).mz_flushed ==>
    ~MEM q.inst_id cg.cg_inst_ids` by
    (rpt strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
     `i = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
     gvs[is_zero_store_def, is_calldatasize_copy_def, inst_wf_def]) >>
  Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
  drule_all mmWfProofsTheory.mm_memzero_group_edits_avoids >>
  simp[apply_memzero_inst_supply_def]
QED

Theorem mm_local_zero_uses_transport:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  EVERY inst_wf bb.bb_instructions /\ mm_local_phase dfg NONE (bb,s) = (cc,t) ==>
  (!j v. j < LENGTH cc.bb_instructions /\ MEM v (inst_uses (EL j cc.bb_instructions)) ==>
    (?a. a < j /\ MEM v (EL a cc.bb_instructions).inst_outputs) \/
    (?b. b < LENGTH bb.bb_instructions /\ EL j cc.bb_instructions = EL b bb.bb_instructions /\
      !a. a < b /\ MEM v (EL a bb.bb_instructions).inst_outputs ==>
          ?k. k < j /\ EL k cc.bb_instructions = EL a bb.bb_instructions)) /\
  (!q v. MEM q bb.bb_instructions /\ MEM v q.inst_outputs ==>
    MEM q cc.bb_instructions)
Proof
  strip_tac >>
  drule (cj 1 mm_local_phase_expansion) >> simp[] >>
  qabbrev_tac `emit = UNCURRY apply_memzero_inst_supply
    (memzero_group_edits (scan_block_memzero dfg bb).mz_flushed)` >>
  strip_tac >>
  `!q v. MEM q bb.bb_instructions /\ MEM v q.inst_outputs ==>
     !r. emit r q = ([q],r)` by
    (rpt strip_tac >> simp[Abbr `emit`] >> irule mm_local_zero_producer_emit >>
     fs[EVERY_MEM] >> metis_tac[MEM]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      irule (INST_TYPE [alpha |-> ``:ir_supply``] mm_local_use_order_transport) >>
      simp[] >> qexistsl_tac [`emit`, `s`, `t`] >> simp[] >> conj_tac
      >- (rpt strip_tac >>
          qpat_assum `!q v. MEM q bb.bb_instructions /\ _ ==> _` drule_all >>
          disch_then (qspec_then `r` mp_tac) >> simp[]) >>
      simp[Abbr `emit`] >>
      Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
      simp[] >> rpt strip_tac >> drule_all mm_local_memzero_chunk_use >> simp[]) >>
  rpt strip_tac >>
  `!r. emit r q = ([q],r)` by metis_tac[] >>
  drule mm_local_flat_map_supply_member >>
  disch_then (qspec_then `q` mp_tac) >> simp[]
QED

Theorem mm_local_prefix_inst_wf:
  !fn0 supply index k bb sk.
  fn_inst_wf fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  fn_inst_wf (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero, LUPDATE_SAME] >>
  rpt gen_tac >> strip_tac >>
  `k < 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `fn_inst_wf (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks)` by
    (first_x_assum irule >> simp[]) >>
  `EVERY inst_wf prev.bb_instructions` by
    (gvs[fn_inst_wf_compute, EVERY_MEM] >> metis_tac[MEM_LUPDATE]) >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `EVERY inst_wf bb.bb_instructions` by
    (Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
     gvs[mm_local_phase_def] >>
     metis_tac[transform_block_mode_supply_inst_wf,
       transform_block_memzero_supply_inst_wf]) >>
  gvs[fn_inst_wf_compute, EVERY_MEM, MEM_LUPDATE] >> metis_tac[]
QED

Theorem mm_copy_emit_filter_id[local]:
  !lo mode ns reps s i out t.
    lo <= s.irs_next_inst /\
    apply_groups_inst_supply mode ns reps s i = (out,t) ==>
    FILTER (\id. id < lo) (MAP (\j. j.inst_id) out) =
    FILTER (\id. id < lo) [i.inst_id] /\
    s.irs_next_inst <= t.irs_next_inst
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
      mk_mstore_from_load_def, fresh_inst_id_def, fresh_ir_var_def, AllCaseEqs()] >>
  decide_tac
QED

Theorem mm_copy_flat_map_filter_ids[local]:
  !xs s ys t.
    lo <= s.irs_next_inst /\
    mm_flat_map_supply (apply_groups_inst_supply mode ns reps) s xs = (ys,t) ==>
    FILTER (\id. id < lo) (MAP (\i. i.inst_id) ys) =
    FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs)
Proof
  Induct >> simp[mm_flat_map_supply_def, AllCaseEqs()] >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule_all mm_copy_emit_filter_id >> strip_tac >>
  `lo <= s1.irs_next_inst` by decide_tac >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `h.inst_id < lo` >> simp[MAP_APPEND, FILTER_APPEND_DISTRIB]
QED

Theorem mm_copy_group_filter_ids:
  ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\ lo <= s.irs_next_inst /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) ys) =
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs)
Proof
  strip_tac >> drule_all mm_copy_group_supply_flat_map >> strip_tac >>
  metis_tac[mm_copy_flat_map_filter_ids]
QED

Theorem mm_find_mem_id_filter[local]:
  !xs. OPTION_MAP (\i:instruction. i.inst_id)
    (FIND (\i. MEM i.inst_id ids) xs) =
    oHD (FILTER (\id. MEM id ids) (MAP (\i. i.inst_id) xs))
Proof
  Induct >> simp[FIND_thm, oHD_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[oHD_def]
QED

Theorem mm_copy_group_rep_id:
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep ==>
  rep_of_group xs cg = SOME (rep.inst_id,cg)
Proof
  strip_tac >>
  mp_tac (Q.SPEC `REVERSE xs`
    (Q.INST [`ids` |-> `cg.cg_inst_ids`] mm_find_mem_id_filter)) >>
  simp[sort_ids_by_block_def, rep_of_group_def, MAP_REVERSE, FILTER_REVERSE] >>
  Cases_on `REVERSE (FILTER (\id. MEM id cg.cg_inst_ids) (MAP (\i. i.inst_id) xs))` >>
  simp[oHD_def]
QED

Theorem mm_copy_group_rep_project:
  EVERY (\id. id < lo) cg.cg_inst_ids /\
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) xs) =
  FILTER (\id. id < lo) (MAP (\i. i.inst_id) orig) ==>
  rep_of_group xs cg = rep_of_group orig cg
Proof
  strip_tac >>
  `!l:num list. FILTER (\id. MEM id cg.cg_inst_ids) (FILTER (\id. id < lo) l) =
                FILTER (\id. MEM id cg.cg_inst_ids) l` by
    (Induct >> simp[] >> rpt strip_tac >> fs[EVERY_MEM] >>
     rpt IF_CASES_TAC >> gvs[] >> metis_tac[]) >>
  simp[rep_of_group_def, sort_ids_by_block_def] >>
  qpat_x_assum `FILTER _ _ = FILTER _ _` (mp_tac o AP_TERM
    ``FILTER (\id. MEM id cg.cg_inst_ids)``) >>
  simp[]
QED

Theorem mm_copy_group_nop_member:
  MEM id (nop_ids_of_group dfg mode xs cg) ==>
  MEM id cg.cg_inst_ids
Proof
  simp[nop_ids_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block xs cg.cg_inst_ids)` >>
  simp[MEM_FILTER, MEM_REVERSE] >> strip_tac >>
  qpat_x_assum `REVERSE _ = _` (mp_tac o AP_TERM ``MEM (id:num)``) >>
  simp[MEM_FILTER, sort_ids_by_block_def, MEM_REVERSE]
QED

Theorem mm_copy_group_member_origin:
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_id < s.irs_next_inst /\ rep.inst_id <> j.inst_id /\
  j.inst_id < s.irs_next_inst /\ MEM j ys ==>
  ?i. MEM i xs /\ j.inst_id = i.inst_id /\
      (j = i \/ (MEM j.inst_id cg.cg_inst_ids /\ j = mk_nop_from i))
Proof
  strip_tac >>
  qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
  simp[mm_apply_copy_group_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `FLAT _ = ys` (SUBST_ALL_TAC o SYM) >>
  fs[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM i xs` >>
  qpat_x_assum `MEM j (if _ then _ else _)` mp_tac >>
  IF_CASES_TAC
  >- (strip_tac >>
     drule_all apply_groups_inst_supply_ids >> strip_tac >> metis_tac[NOT_LESS_EQUAL]) >>
  IF_CASES_TAC >> simp[] >> strip_tac >> gvs[mk_nop_from_def] >>
  metis_tac[mm_copy_group_nop_member]
QED

Theorem mm_copy_group_rep_graph:
  mm_supply_dfg_inv rest (xs,dfg,s) /\ MEM rep xs /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) ==>
  mm_supply_dfg_inv (FILTER (\i. i.inst_id <> rep.inst_id) xs ++ rest)
    (out, mm_replace_dfg_insts dfg [rep] out,t)
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `?pre post. xs = pre ++ rep :: post` by metis_tac[MEM_SPLIT] >>
  `EVERY (\i. i.inst_id <> rep.inst_id) (pre ++ post)` by
    (fs[MAP_APPEND, ALL_DISTINCT_APPEND, EVERY_MEM, MEM_MAP, MEM_APPEND] >>
     metis_tac[]) >>
  `FILTER (\i. i.inst_id <> rep.inst_id) xs = pre ++ post` by
    (fs[EVERY_APPEND] >>
     `FILTER (\i. i.inst_id <> rep.inst_id) pre = pre /\
      FILTER (\i. i.inst_id <> rep.inst_id) post = post` by simp[FILTER_EQ_ID] >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `PERM (xs ++ rest) ([rep] ++ (pre ++ post ++ rest))` by
    (ONCE_REWRITE_TAC[PERM_SYM] >> simp[PERM_CONS_EQ_APPEND] >>
     qexistsl_tac [`pre`,`post ++ rest`] >> simp[]) >>
  irule mm_supply_rep_dfg >> simp[] >>
  metis_tac[mm_supply_dfg_inv_perm]
QED

Theorem mm_copy_nonload_nopped:
  rep_of_group xs cg = SOME (rep.inst_id,cg) /\
  MEM u xs /\ u.inst_id <> rep.inst_id /\ MEM u.inst_id cg.cg_inst_ids /\
  u.inst_opcode <> mode_load_opcode mode /\
  dfg_get_inst_by_id g u.inst_id = SOME u /\
  rep_pin_id g mode rep.inst_id cg <> SOME u.inst_id ==>
  MEM u.inst_id (nop_ids_of_group g mode xs cg)
Proof
  simp[rep_of_group_def, nop_ids_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block xs cg.cg_inst_ids)` >> simp[] >>
  strip_tac >> gvs[MEM_FILTER] >>
  qpat_x_assum `REVERSE _ = _` (mp_tac o AP_TERM ``MEM (u:instruction).inst_id``) >>
  simp[sort_ids_by_block_def, MEM_REVERSE, MEM_FILTER, MEM_MAP] >> metis_tac[]
QED

Theorem mm_copy_rep_pin_has_output:
  mm_dfg_matches g arena /\ ALL_DISTINCT (MAP (\i. i.inst_id) arena) /\
  MEM u arena /\ u.inst_outputs = [] ==>
  rep_pin_id g mode rid cg <> SOME u.inst_id
Proof
  rpt strip_tac >>
  qpat_x_assum `rep_pin_id _ _ _ _ = _` mp_tac >>
  simp[rep_pin_id_def, AllCaseEqs()] >>
  Cases_on `mode = DloadMerge` >> simp[] >>
  rpt strip_tac >> gvs[] >>
  rename1 `dfg_get_def g v = SOME prod` >>
  `MEM prod arena /\ MEM v prod.inst_outputs` by metis_tac[mm_dfg_matches_def] >>
  `prod = u` by metis_tac[all_distinct_map_inv] >> gvs[]
QED

Theorem mm_copy_emitted_use_in_graph[local]:
  ys = FLAT (MAP (\i. if i.inst_id = rep.inst_id then out
                      else if MEM i.inst_id ns then [mk_nop_from i]
                      else [i]) xs) /\
  MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==>
  MEM u out \/ MEM u rest \/
  (MEM u xs /\ u.inst_id <> rep.inst_id /\ ~MEM u.inst_id ns)
Proof
  strip_tac >> gvs[MEM_APPEND, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rename1 `MEM i xs` >>
  qpat_x_assum `MEM u (if _ then _ else _)` mp_tac >>
  rpt IF_CASES_TAC >> simp[] >> strip_tac >>
  gvs[mk_nop_from_def, inst_uses_def, operand_vars_def]
QED

Theorem mm_local_surviving_store_supply[local]:
  u.inst_opcode = MSTORE /\ MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode ns rm s u = (out,t) /\ MEM u out ==>
  ~MEM u.inst_id ns /\
  (!cg. ALOOKUP rm u.inst_id = SOME cg ==> cg.cg_length = 32 /\ mode <> DloadMerge)
Proof
  rw[apply_groups_inst_supply_def, AllCaseEqs()] >>
  gvs[mk_nop_from_def, mk_bulk_copy_inst_def,
    venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
    venomInstTheory.operand_var_def] >>
  gvs[venomInstTheory.instruction_component_equality,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def]
QED

Theorem mm_copy_group_live_def:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_outputs = [] /\
  (!j. MEM j (xs ++ rest) /\ MEM j.inst_id cg.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))) /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  g = mm_replace_dfg_insts dfg [rep] out /\
  ns = nop_ids_of_group g mode xs cg /\
  ys = FLAT (MAP (\i. if i.inst_id = rep.inst_id then out
                      else if MEM i.inst_id ns then [mk_nop_from i]
                      else [i]) xs) /\
  MEM q xs /\ MEM v q.inst_outputs /\
  MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==>
  q.inst_id <> rep.inst_id /\ ~MEM q.inst_id ns
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  `rep_of_group xs cg = SOME (rep.inst_id,cg)` by metis_tac[mm_copy_group_rep_id] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (xs ++ rest))` by fs[mm_supply_dfg_inv_def] >>
  `q.inst_id <> rep.inst_id` by
    (strip_tac >> `q = rep` by metis_tac[all_distinct_map_inv, MEM_APPEND] >> gvs[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  `MEM q.inst_id (nop_ids_of_group g mode xs cg)` by metis_tac[] >>
  `MEM q.inst_id cg.cg_inst_ids` by metis_tac[mm_copy_group_nop_member] >>
  `q.inst_opcode = mode_load_opcode mode /\ q.inst_outputs = [v]` by
    (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _` (qspec_then `q` mp_tac) >>
     impl_tac >- metis_tac[MEM_APPEND] >> strip_tac >> gvs[]) >>
  qabbrev_tac `arena = out ++ (FILTER (\i. i.inst_id <> rep.inst_id) xs ++ rest)` >>
  `mm_dfg_matches g arena /\ ALL_DISTINCT (MAP (\i. i.inst_id) arena)` by
    (drule_all mm_copy_group_rep_graph >>
     simp[mm_supply_dfg_inv_def, Abbr `arena`]) >>
  drule_all mm_copy_emitted_use_in_graph >> disch_then assume_tac >>
  `MEM u arena` by (simp[Abbr `arena`, MEM_APPEND, MEM_FILTER] >> metis_tac[]) >>
  `dfg_get_inst_by_id g q.inst_id = SOME q /\ MEM u (dfg_get_uses g v)` by
    fs[mm_dfg_matches_def, Abbr `arena`, MEM_APPEND, MEM_FILTER, inst_uses_def] >>
  `EVERY (\i. MEM i.inst_id cg.cg_inst_ids) (dfg_get_uses g v)` by
    metis_tac[mm_local_deleted_load_users] >>
  `MEM u.inst_id cg.cg_inst_ids` by fs[EVERY_MEM] >>
  qpat_x_assum `MEM u out \/ _` strip_assume_tac
  >- (`MEM v s.irs_used_vars` by
        (fs[mm_supply_dfg_inv_def, list_subset_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
            PULL_EXISTS] >>
         qpat_assum `!x i. _ ==> MEM x s.irs_used_vars` (qspecl_then [`v`, `q`] mp_tac) >>
         simp[]) >>
      `u = rep` by (drule_all mm_local_mode_old_use >> metis_tac[]) >>
      qpat_x_assum `u = rep` SUBST_ALL_TAC >>
      `rep.inst_opcode = MSTORE /\ ?dst. rep.inst_operands = [Lit dst; Var v]` by
        (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _` (qspec_then `rep` mp_tac) >>
         impl_tac >- simp[MEM_APPEND] >> strip_tac >>
         gvs[inst_uses_def, operand_vars_def, operand_var_def]) >>
      drule_all mm_local_surviving_store_supply >> strip_tac >>
      `cg.cg_length = 32 /\ mode <> DloadMerge` by metis_tac[ALOOKUP_def] >>
      `dfg_get_inst_by_id g rep.inst_id = SOME rep /\ dfg_get_def g v = SOME q` by
        fs[mm_dfg_matches_def, Abbr `arena`, MEM_APPEND, MEM_FILTER] >>
      `rep_pin_id g mode rep.inst_id cg = SOME q.inst_id` by
        (qpat_x_assum `g = _` SUBST_ALL_TAC >> simp[rep_pin_id_def]) >>
      drule_all mm_local_deleted_unpinned >> strip_tac >> gvs[])
  >- (`MEM u xs` by (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _`
       (qspec_then `u` mp_tac) >> impl_tac >- simp[MEM_APPEND] >> strip_tac >> gvs[]) >>
      fs[MAP_APPEND, ALL_DISTINCT_APPEND, MEM_MAP] >> metis_tac[]) >>
  `u.inst_opcode = MSTORE /\ u.inst_outputs = []` by
    (qpat_assum `!j. MEM j (xs ++ rest) /\ _ ==> _` (qspec_then `u` mp_tac) >>
     impl_tac >- simp[MEM_APPEND] >> strip_tac >> gvs[]) >>
  `MEM u.inst_id (nop_ids_of_group g mode xs cg)` suffices_by metis_tac[] >>
  `mode_load_opcode mode <> MSTORE` by (Cases_on `mode` >> simp[mode_load_opcode_def]) >>
  `dfg_get_inst_by_id g u.inst_id = SOME u` by fs[mm_dfg_matches_def] >>
  `rep_pin_id g mode rep.inst_id cg <> SOME u.inst_id` by
    (drule_all mm_copy_rep_pin_has_output >> simp[]) >>
  metis_tac[mm_copy_nonload_nopped]
QED

Theorem mm_copy_scan_member:
  mm_dfg_matches seed (bb.bb_instructions ++ rest) /\
  EVERY inst_wf bb.bb_instructions /\
  MEM cg (scan_block seed mode bb).ss_flushed /\ MEM id cg.cg_inst_ids ==>
  ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\
      (q.inst_outputs = [] \/
       (q.inst_opcode = mode_load_opcode mode /\ ?a. q.inst_outputs = [a])) /\
      (inst_uses q = [] \/ (q.inst_opcode = MSTORE /\
        q.inst_outputs = [] /\ ?dst w. q.inst_operands = [Lit dst; Var w]))
Proof
  strip_tac >>
  `EVERY (\i. MEM i (bb.bb_instructions ++ rest)) bb.bb_instructions` by
    simp[EVERY_MEM, MEM_APPEND] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (qexists_tac `st` >> simp[] >>
      fs[EVERY_MEM] >> first_x_assum drule >>
      simp[inst_wf_def, LENGTH_NIL])
  >- (rename1 `MEM cpy bb.bb_instructions` >>
      qexists_tac `cpy` >> simp[] >>
      fs[EVERY_MEM] >> first_x_assum drule >>
      Cases_on `mode` >>
      gvs[inst_wf_def, mode_copy_opcode_def, LENGTH_NIL,
          inst_uses_def, operand_vars_def, operand_var_def]) >>
  qexists_tac `q` >>
  simp[MEM_APPEND, inst_uses_def, operand_vars_def, operand_var_def]
QED

Theorem mm_copy_group_rep_orig[local]:
  mm_supply_dfg_inv rest (orig,seed,s0) /\ orig = bb.bb_instructions /\
  EVERY inst_wf orig /\
  MEM cg (scan_block seed mode bb).ss_flushed /\
  FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) xs) =
    MAP (\i. i.inst_id) orig /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  (!i. MEM i xs /\ MEM i.inst_id cg.cg_inst_ids ==>
    ?q. MEM q orig /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) ==>
  MEM rep orig /\ rep.inst_outputs = []
Proof
  strip_tac >>
  `mm_dfg_matches seed (bb.bb_instructions ++ rest)` by metis_tac[mm_supply_dfg_inv_def] >>
  `EVERY inst_wf bb.bb_instructions` by metis_tac[] >>
  `MEM rep xs /\ MEM rep.inst_id cg.cg_inst_ids` by
    (conj_tac >- (drule FIND_MEM >> simp[MEM_REVERSE]) >>
     drule venomInstTheory.FIND_P >> simp[]) >>
  drule_all mm_copy_group_rep_id >> strip_tac >>
  `EVERY (\id. id < s0.irs_next_inst) cg.cg_inst_ids` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all mm_copy_scan_member >> strip_tac >>
     fs[mm_supply_dfg_inv_def, EVERY_MEM, MEM_APPEND] >>
     metis_tac[]) >>
  `FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) orig) =
    MAP (\i. i.inst_id) orig` by
    (simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF] >>
     fs[mm_supply_dfg_inv_def, EVERY_APPEND]) >>
  `rep_of_group orig cg = SOME (rep.inst_id,cg)` by
    metis_tac[mm_copy_group_rep_project] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `EVERY (\i. MEM i (bb.bb_instructions ++ rest)) bb.bb_instructions` by
    simp[EVERY_MEM, MEM_APPEND] >>
  `rep_of_group bb.bb_instructions cg = SOME (rep.inst_id,cg)` by metis_tac[] >>
  `?p. MEM p bb.bb_instructions /\ p.inst_id = rep.inst_id /\
       (p.inst_outputs = [] \/ p.inst_opcode = mode_load_opcode mode)` by
    (drule_all mm_copy_scan_member >> metis_tac[]) >>
  `p.inst_outputs = []` by
    (Cases_on `p.inst_outputs = []` >> simp[] >>
     `p.inst_opcode = mode_load_opcode mode` by metis_tac[] >>
     drule_all mm_local_prefix_load_not_rep >> metis_tac[]) >>
  qpat_x_assum `!i. MEM i xs /\ _ ==> _` drule_all >> strip_tac >>
  `q = p` by metis_tac[all_distinct_map_inv] >>
  qpat_x_assum `q = p` SUBST_ALL_TAC >>
  FULL_SIMP_TAC bool_ss []
QED

Theorem mm_copy_group_current_roles[local]:
  mm_supply_dfg_inv rest (bb.bb_instructions,seed,s0) /\
  EVERY inst_wf bb.bb_instructions /\
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  MEM cg (scan_block seed mode bb).ss_flushed /\
  FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) xs) =
    MAP (\i. i.inst_id) bb.bb_instructions /\
  (!i. MEM i xs /\ MEM i.inst_id cg.cg_inst_ids ==>
    ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) ==>
  !i. MEM i (xs ++ rest) /\ MEM i.inst_id cg.cg_inst_ids ==>
    (i.inst_outputs = [] \/
     (i.inst_opcode = mode_load_opcode mode /\ ?a. i.inst_outputs = [a])) /\
    (inst_uses i = [] \/ (MEM i xs /\ i.inst_opcode = MSTORE /\
        i.inst_outputs = [] /\ ?dst w. i.inst_operands = [Lit dst; Var w]))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `mm_dfg_matches seed (bb.bb_instructions ++ rest)` by
    fs[mm_supply_dfg_inv_def] >>
  drule_all mm_copy_scan_member >> strip_tac >>
  `MEM i.inst_id (MAP (\j. j.inst_id) xs)` by
    (qpat_x_assum `FILTER _ _ = _` (mp_tac o AP_TERM ``MEM (i:instruction).inst_id``) >>
     simp[MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `MEM i xs` by
    (`ALL_DISTINCT (MAP (\j. j.inst_id) (xs ++ rest))` by fs[mm_supply_dfg_inv_def] >>
     qpat_x_assum `MEM _ (MAP _ xs)`
       (qx_choose_then `candidate` strip_assume_tac o SIMP_RULE bool_ss [MEM_MAP]) >>
     `MEM candidate (xs ++ rest)` by simp[MEM_APPEND] >>
     `candidate = i` by metis_tac[all_distinct_map_inv] >>
     metis_tac[]) >>
  qpat_x_assum `!i. MEM i xs /\ _ ==> _` drule_all >> strip_tac >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  rename1 `i.inst_id = origin.inst_id` >>
  `origin = q` by metis_tac[all_distinct_map_inv] >>
  FULL_SIMP_TAC bool_ss [] >>
  simp[mk_nop_from_def, inst_uses_def, operand_vars_def]
QED

Theorem mm_copy_group_live_emitter[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_outputs = [] /\
  (!j. MEM j (xs ++ rest) /\ MEM j.inst_id cg.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))) /\
  apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep = (out,t) /\
  ns = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) /\
  MEM q xs /\ MEM v q.inst_outputs /\
  MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==>
  !r. apply_groups_inst_supply mode (FILTER ($<> rep.inst_id) ns)
    [(rep.inst_id,cg)] r q = ([q],r)
Proof
  strip_tac >>
  `ys = FLAT (MAP (\i. if i.inst_id = rep.inst_id then out
                        else if MEM i.inst_id ns then [mk_nop_from i]
                        else [i]) xs)` by
    (qpat_x_assum `mm_apply_copy_group _ _ _ _ = _` mp_tac >>
     simp[mm_apply_copy_group_def]) >>
  `q.inst_id <> rep.inst_id /\ ~MEM q.inst_id ns` by
    (irule mm_copy_group_live_def >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`cg`, `dfg`, `mm_replace_dfg_insts dfg [rep] out`,
       `mode`, `out`, `rest`, `s`, `t`, `u`, `v`, `xs`, `ys`] >> asm_rewrite_tac[]) >>
  rpt gen_tac >> simp[apply_groups_inst_supply_def, MEM_FILTER]
QED

Theorem mm_copy_group_pending[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  lo <= s.irs_next_inst /\ EVERY (\i. i.inst_id < lo) orig /\
  ALL_DISTINCT (FILTER
    (\id. ?q. MEM q orig /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids (cg::pending))) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  MEM rep orig /\ rep.inst_outputs = [] /\
  (!c i. MEM c pending /\ MEM i xs /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q orig /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) /\
  (!c. MEM c pending ==> EVERY (\id. id < lo) c.cg_inst_ids) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  !c i. MEM c pending /\ MEM i ys /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q orig /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `rep.inst_id < s.irs_next_inst /\ i.inst_id < s.irs_next_inst` by
    (simp[] >> fs[EVERY_MEM] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  `!rid. (?q. MEM q orig /\ q.inst_id = rid /\ q.inst_outputs = []) /\
          MEM rid cg.cg_inst_ids ==> ~MEM rid c.cg_inst_ids` by
    (gen_tac >> strip_tac >>
     fs[mm_local_group_ids_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND, MEM_FILTER] >>
     qpat_x_assum `!x. _ /\ MEM x cg.cg_inst_ids ==> _` (qspec_then `rid` mp_tac) >>
     simp[MEM_FLAT, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `rep.inst_id <> i.inst_id` by
    (drule venomInstTheory.FIND_P >> strip_tac >> metis_tac[]) >>
  drule_all mm_copy_group_member_origin >>
  disch_then (qx_choose_then `old` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!c i. MEM c pending /\ _ ==> _`
    (qspecl_then [`c`, `old`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qexists_tac `q` >> simp[] >>
  Cases_on `q.inst_outputs = []`
  >- (simp[] >> metis_tac[]) >>
  `mk_nop_from (mk_nop_from q) = mk_nop_from q` by simp[mk_nop_from_def] >>
  metis_tac[]
QED

Theorem mm_copy_group_use_transport[local]:
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs) = SOME rep /\
  rep.inst_outputs = [] /\
  (!j. MEM j (xs ++ rest) /\ MEM j.inst_id cg.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))) /\
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  (!j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)) /\
  (!q u v. MEM q xs /\ MEM v q.inst_outputs /\
    MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==> MEM q ys)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by
    fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  Cases_on `apply_groups_inst_supply mode [] [(rep.inst_id,cg)] s rep` >>
  rename1 `apply_groups_inst_supply _ _ _ _ _ = (out,sp)` >>
  `t = sp` by
    (qpat_assum `mm_apply_copy_group _ _ _ _ = _`
       (mp_tac o REWRITE_RULE [mm_apply_copy_group_def]) >> simp[]) >>
  qpat_x_assum `t = sp` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `ns = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg` >>
  qabbrev_tac `emit = apply_groups_inst_supply mode
    (FILTER ($<> rep.inst_id) ns) [(rep.inst_id,cg)]` >>
  `mm_flat_map_supply emit s xs = (ys,t)` by
    (drule_all mm_copy_group_supply_flat_map_rep >> simp[Abbr `emit`, Abbr `ns`]) >>
  `!q u v. MEM q xs /\ MEM v q.inst_outputs /\
    MEM u (ys ++ rest) /\ MEM v (inst_uses u) ==> !r. emit r q = ([q],r)` by
    (rpt gen_tac >> strip_tac >>
     `ns = nop_ids_of_group (mm_replace_dfg_insts dfg [rep] out) mode xs cg` by
       simp[Abbr `ns`] >>
     drule_all mm_copy_group_live_emitter >> simp[Abbr `emit`]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      irule (INST_TYPE [alpha |-> ``:ir_supply``] mm_local_use_order_transport) >> simp[] >>
      qexistsl_tac [`emit`, `s`, `t`] >> simp[] >> conj_tac
      >- (rpt strip_tac >>
          `MEM u (ys ++ rest)` by simp[MEM_APPEND] >>
          qpat_assum `!q u v. MEM q xs /\ _ ==> _` drule_all >>
          disch_then (qspec_then `r` mp_tac) >> simp[]) >>
      simp[Abbr `emit`] >> rpt strip_tac >>
      drule_all mm_local_mode_chunk_use >> simp[]) >>
  rpt strip_tac >>
  `!r. emit r q = ([q],r)` by metis_tac[] >>
  drule mm_local_flat_map_supply_member >>
  disch_then (qspec_then `q` mp_tac) >> simp[]
QED

Theorem mm_copy_use_order_trans[local]:
  (!j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)) /\
  (!j v. j < LENGTH zs /\ MEM v (inst_uses (EL j zs)) ==>
    (?a. a < j /\ MEM v (EL a zs).inst_outputs) \/
    (?b. b < LENGTH ys /\ EL j zs = EL b ys /\
      !a. a < b /\ MEM v (EL a ys).inst_outputs ==>
          ?k. k < j /\ EL k zs = EL a ys)) ==>
  !j v. j < LENGTH zs /\ MEM v (inst_uses (EL j zs)) ==>
    (?a. a < j /\ MEM v (EL a zs).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j zs = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k zs = EL a xs)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!k w. k < LENGTH zs /\ _ ==> _` drule_all >>
  strip_tac >- metis_tac[] >>
  `MEM v (inst_uses (EL b ys))` by metis_tac[] >>
  qpat_x_assum `!k w. k < LENGTH ys /\ _ ==> _` drule_all >>
  strip_tac
  >- (disj1_tac >>
      qpat_x_assum `!a. a < b /\ _ ==> _` drule_all >>
      strip_tac >> metis_tac[]) >>
  rename1 `c < LENGTH xs` >>
  disj2_tac >> qexists_tac `c` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!a. a < c /\ _ ==> _` drule_all >>
  disch_then (qx_choose_then `mid` strip_assume_tac) >>
  `MEM v (EL mid ys).inst_outputs` by metis_tac[] >>
  qpat_x_assum `!a. a < b /\ _ ==> _` drule_all >>
  strip_tac >> metis_tac[]
QED

Theorem mm_copy_group_old_use[local]:
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  (!v. MEM v s.irs_used_vars ==> MEM v t.irs_used_vars) /\
  (!u v. MEM u ys /\ MEM v (inst_uses u) /\ MEM v s.irs_used_vars ==> MEM u xs)
Proof
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)`
  >- simp[mm_apply_copy_group_def] >>
  rename1 `FIND _ _ = SOME rep` >>
  `MEM rep xs` by metis_tac[FIND_MEM, MEM_REVERSE] >>
  simp[mm_apply_copy_group_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `_ = t` (SUBST_ALL_TAC o SYM) >>
  drule mm_local_mode_old_use >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `FLAT _ = ys` (SUBST_ALL_TAC o SYM) >>
  simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  qpat_x_assum `MEM _ (if _ then _ else _)` mp_tac >>
  rpt IF_CASES_TAC >> simp[] >> rpt strip_tac >>
  gvs[mk_nop_from_def, inst_uses_def, operand_vars_def] >>
  metis_tac[inst_uses_def]
QED

Theorem mm_copy_groups_use_transport[local]:
  !groups xs dfg s ys g t.
  mm_supply_dfg_inv rest (bb.bb_instructions,seed,s0) /\
  EVERY inst_wf bb.bb_instructions /\
  mm_supply_dfg_inv rest (xs,dfg,s) /\
  s0.irs_next_inst <= s.irs_next_inst /\
  (!cg. MEM cg groups ==> MEM cg (scan_block seed mode bb).ss_flushed) /\
  ALL_DISTINCT (FILTER
    (\id. ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids groups)) /\
  FILTER (\id. id < s0.irs_next_inst) (MAP (\i. i.inst_id) xs) =
    MAP (\i. i.inst_id) bb.bb_instructions /\
  (!c i. MEM c groups /\ MEM i xs /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
        (i = q \/ (q.inst_outputs <> [] /\ i = mk_nop_from q))) /\
  FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (xs,dfg,s) groups = (ys,g,t) ==>
  (!j v. j < LENGTH ys /\ MEM v (inst_uses (EL j ys)) ==>
    (?a. a < j /\ MEM v (EL a ys).inst_outputs) \/
    (?b. b < LENGTH xs /\ EL j ys = EL b xs /\
      !a. a < b /\ MEM v (EL a xs).inst_outputs ==>
          ?k. k < j /\ EL k ys = EL a xs)) /\
  (!q u v. MEM q xs /\ MEM v q.inst_outputs /\ MEM v (inst_uses u) /\
    MEM u (ys ++ rest) ==> MEM q ys) /\
  (!u v. MEM u ys /\ MEM v (inst_uses u) /\ MEM v s.irs_used_vars ==> MEM u xs)
Proof
  Induct
  >- (simp[mm_local_group_ids_def] >> rpt strip_tac >>
      disj2_tac >> qexists_tac `j` >> simp[] >> metis_tac[]) >>
  pop_assum (markerLib.hide_tac "copyGroupsIH") >>
  pure_rewrite_tac[FOLDL, MEM] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (FILTER
    (\id. ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids groups))` by
    fs[mm_local_group_ids_def, FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND] >>
  `MEM h (scan_block seed mode bb).ss_flushed /\
    (!cg. MEM cg groups ==> MEM cg (scan_block seed mode bb).ss_flushed)` by metis_tac[] >>
  Cases_on `FIND (\i. MEM i.inst_id h.cg_inst_ids) (REVERSE xs)`
  >- (qpat_x_assum `FOLDL _ _ groups = _` mp_tac >>
      simp[mm_apply_copy_group_def] >> strip_tac >>
      markerLib.use_hidden_assum "copyGroupsIH" (qspecl_then [`xs`, `dfg`, `s`, `ys`, `g`, `t`] mp_tac) >>
      impl_tac >- (simp[] >> metis_tac[]) >>
      strip_tac >> rpt strip_tac >> metis_tac[MEM_APPEND]) >>
  rename1 `FIND _ _ = SOME rep` >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `!i. MEM i xs /\ MEM i.inst_id h.cg_inst_ids ==>
        ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
            (i = q \/ q.inst_outputs <> [] /\ i = mk_nop_from q)` by
    (rpt strip_tac >> first_x_assum irule >> metis_tac[]) >>
  `MEM rep bb.bb_instructions /\ rep.inst_outputs = []` by
    (irule mm_copy_group_rep_orig >> simp[] >>
     qexistsl_tac [`bb`, `h`, `mode`, `rest`, `s0`, `seed`, `xs`] >>
     simp[]) >>
  `!j. MEM j (xs ++ rest) /\ MEM j.inst_id h.cg_inst_ids ==>
    (j.inst_outputs = [] \/
     (j.inst_opcode = mode_load_opcode mode /\ ?a. j.inst_outputs = [a])) /\
    (inst_uses j = [] \/ (MEM j xs /\ j.inst_opcode = MSTORE /\
        j.inst_outputs = [] /\ ?dst w. j.inst_operands = [Lit dst; Var w]))` by
    (mp_tac (Q.INST [`cg` |-> `h`] mm_copy_group_current_roles) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs) /\
    EVERY (\i. i.inst_id < s.irs_next_inst) xs /\
    EVERY (\i. i.inst_id < s0.irs_next_inst) bb.bb_instructions /\
    mm_dfg_matches seed (bb.bb_instructions ++ rest)` by
    fs[mm_supply_dfg_inv_def, EVERY_APPEND, MAP_APPEND, ALL_DISTINCT_APPEND] >>
  `!c. MEM c groups ==> EVERY (\id. id < s0.irs_next_inst) c.cg_inst_ids` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM c (scan_block seed mode bb).ss_flushed` by metis_tac[] >>
     drule_all mm_copy_scan_member >> strip_tac >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!c i. MEM c groups /\ MEM i xs /\ MEM i.inst_id c.cg_inst_ids ==>
    ?q. MEM q bb.bb_instructions /\ i.inst_id = q.inst_id /\
        (i = q \/ q.inst_outputs <> [] /\ i = mk_nop_from q)` by metis_tac[] >>
  drule_all mm_copy_group_supply_ids >> strip_tac >>
  drule_all mm_copy_group_supply_dfg >> strip_tac >>
  drule_all mm_copy_group_filter_ids >> strip_tac >>
  mp_tac (Q.INST [`orig` |-> `bb.bb_instructions`, `lo` |-> `s0.irs_next_inst`,
    `pending` |-> `groups`, `cg` |-> `h`, `ys` |-> `mid0`, `g` |-> `mid1`,
    `t` |-> `mid2`] mm_copy_group_pending) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  drule_all mm_copy_group_use_transport >> strip_tac >>
  drule_at (Pat `mm_apply_copy_group _ _ _ _ = _`) mm_copy_group_old_use >> strip_tac >>
  markerLib.use_hidden_assum "copyGroupsIH" (qspecl_then [`mid0`, `mid1`, `mid2`, `ys`, `g`, `t`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  strip_tac >>
  conj_tac
  >- (mp_tac (Q.INST [`ys` |-> `mid0`, `zs` |-> `ys`] mm_copy_use_order_trans) >>
      impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >>
      `MEM v s.irs_used_vars` by
        (fs[mm_supply_dfg_inv_def, list_subset_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
            PULL_EXISTS] >>
         qpat_assum `!x i. _ ==> MEM x s.irs_used_vars` (qspecl_then [`v`, `q`] mp_tac) >>
         simp[MEM_APPEND]) >>
      `MEM u (mid0 ++ rest)` by (fs[MEM_APPEND] >> metis_tac[]) >>
      `MEM q mid0` by metis_tac[] >>
      metis_tac[]) >>
  rpt strip_tac >> metis_tac[]
QED

Theorem mm_copy_phase_use_transport:
  mm_supply_dfg_inv rest (bb.bb_instructions,dfg,s) /\
  EVERY inst_wf bb.bb_instructions /\
  mm_local_phase dfg (SOME mode) (bb,s) = (cc,t) ==>
  (!j v. j < LENGTH cc.bb_instructions /\ MEM v (inst_uses (EL j cc.bb_instructions)) ==>
    (?a. a < j /\ MEM v (EL a cc.bb_instructions).inst_outputs) \/
    (?b. b < LENGTH bb.bb_instructions /\ EL j cc.bb_instructions = EL b bb.bb_instructions /\
      !a. a < b /\ MEM v (EL a bb.bb_instructions).inst_outputs ==>
          ?k. k < j /\ EL k cc.bb_instructions = EL a bb.bb_instructions)) /\
  (!q u v. MEM q bb.bb_instructions /\ MEM v q.inst_outputs /\ MEM v (inst_uses u) /\
    MEM u (cc.bb_instructions ++ rest) ==>
    MEM q cc.bb_instructions)
Proof
  strip_tac >>
  qabbrev_tac `groups = (scan_block dfg mode bb).ss_flushed` >>
  qabbrev_tac `result = FOLDL
    (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (bb.bb_instructions,dfg,s) groups` >>
  PairCases_on `result` >>
  qpat_x_assum `Abbrev (groups = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev _`
    (assume_tac o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
  `cc.bb_instructions = result0 /\ t = result2` by
    (qpat_x_assum `mm_local_phase _ _ _ = _` mp_tac >>
     qpat_assum `groups = _` (fn eq =>
       simp[NoAsms, mm_local_phase_def, transform_block_mode_supply_def, mm_transform_mode_def, SYM eq]) >>
     qpat_assum `FOLDL _ _ groups = _` (fn eq => simp[NoAsms, eq]) >> strip_tac >> gvs[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (bb.bb_instructions ++ rest)) /\
   EVERY (\i. i.inst_id < s.irs_next_inst) bb.bb_instructions /\
   mm_dfg_matches dfg (bb.bb_instructions ++ rest)` by
    fs[mm_supply_dfg_inv_def, EVERY_APPEND] >>
  `ALL_DISTINCT (FILTER
    (\id. ?q. MEM q bb.bb_instructions /\ q.inst_id = id /\ q.inst_outputs = [])
    (mm_local_group_ids (scan_block dfg mode bb).ss_flushed))` by
    (irule mm_local_scan_projected_unique >>
     conj_tac
     >- (simp[NoAsms] >> rpt strip_tac >>
         `MEM li (bb.bb_instructions ++ rest) /\ MEM v li.inst_outputs` by
           metis_tac[mm_dfg_matches_def] >>
         `MEM q (bb.bb_instructions ++ rest)` by simp[MEM_APPEND] >>
         `li = q` by metis_tac[all_distinct_map_inv] >> gvs[]) >>
     fs[MAP_APPEND, ALL_DISTINCT_APPEND]) >>
  mp_tac (Q.SPECL [`groups`, `bb.bb_instructions`, `dfg`, `s`, `result0`, `result1`, `result2`]
    (Q.INST [`seed` |-> `dfg`, `s0` |-> `s`] mm_copy_groups_use_transport)) >>
  impl_tac >-
    (simp[FILTER_EQ_ID, EVERY_MAP, combinTheory.o_DEF] >> rpt strip_tac >>
     qexists_tac `i` >> simp[]) >>
  metis_tac[]
QED

Theorem mm_local_surviving_original_store_pin[local]:
  inst_wf u /\ mm_dfg_matches dfg insts /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM u bb.bb_instructions /\ u.inst_opcode = MSTORE /\
  u.inst_operands = [Lit dst; Var v] /\
  dfg_get_inst_by_id dfg u.inst_id = SOME u /\
  dfg_get_def dfg v = SOME q /\
  MEM cg (scan_block dfg mode bb).ss_flushed /\
  MEM u.inst_id cg.cg_inst_ids /\
  apply_groups_inst_supply mode
    (nop_ids_of_groups dfg mode bb.bb_instructions
      (scan_block dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block dfg mode bb).ss_flushed) s u = (out,t) /\
  MEM u out ==>
  rep_of_group bb.bb_instructions cg = SOME (u.inst_id,cg) /\
  rep_pin_id dfg mode u.inst_id cg = SOME q.inst_id
Proof
  strip_tac >>
  `MEM v (venomInst$inst_uses u)` by
    simp[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
      venomInstTheory.operand_var_def] >>
  drule_all mm_local_surviving_store_supply >> strip_tac >>
  `!x li. dfg_get_def dfg x = SOME li ==> li.inst_id <> u.inst_id`
    by (rpt strip_tac >>
        `MEM li insts /\ MEM x li.inst_outputs` by metis_tac[mm_dfg_matches_def] >>
        `dfg_get_inst_by_id dfg u.inst_id = SOME li` by metis_tac[mm_dfg_matches_def] >>
        `li = u` by metis_tac[optionTheory.SOME_11] >> gvs[inst_wf_def]) >>
  `!rep. rep_pin_id dfg mode rep cg <> SOME u.inst_id` by
    (simp[rep_pin_id_def, AllCaseEqs()] >> metis_tac[]) >>
  `rep_of_group bb.bb_instructions cg = SOME (u.inst_id,cg)` by
    (irule mm_local_retained_store_rep >> simp[] >> metis_tac[]) >>
  `ALOOKUP (rep_map_of_groups bb.bb_instructions
    (scan_block dfg mode bb).ss_flushed) u.inst_id = SOME cg` by
    (irule mm_local_scan_rep_lookup >> simp[] >> qexists_tac `\id. id = u.inst_id` >> simp[] >>
     metis_tac[]) >>
  `cg.cg_length = 32 /\ mode <> DloadMerge` by metis_tac[] >>
  simp[rep_pin_id_def]
QED

Theorem mm_local_prefix_used_load_not_nop[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
  dfg_get_def phase_dfg v = SOME q /\
  MEM u bb.bb_instructions /\ MEM u (dfg_get_uses phase_dfg v) /\
  MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) s u = (out,t) /\
  MEM u out ==>
  ~MEM q.inst_id (nop_ids_of_groups phase_dfg mode bb.bb_instructions
    (scan_block phase_dfg mode bb).ss_flushed)
Proof
  strip_tac >> strip_tac >>
  `MEM bb (LUPDATE bb index fn0.fn_blocks)` by
    metis_tac[MEM_EL, EL_LUPDATE, LENGTH_LUPDATE] >>
  `dfg_get_inst_by_id phase_dfg q.inst_id = SOME q /\
   dfg_get_inst_by_id phase_dfg u.inst_id = SOME u` by
    (fs[mm_dfg_matches_def] >>
     `MEM bb (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks).fn_blocks` by simp[] >>
     metis_tac[venomFnInstsProofsTheory.MEM_fn_insts]) >>
  drule_all mm_local_deleted_load_certificate >> strip_tac >>
  `MEM u.inst_id cg.cg_inst_ids` by gvs[EVERY_MEM] >>
  `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
      bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = u` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      gvs[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
        venomInstTheory.operand_var_def] >>
      `inst_wf st` by
        (drule_all mm_local_prefix_inst_wf >>
         simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
      drule_all mm_local_surviving_original_store_pin >> strip_tac >> gvs[])
  >- (`cp' = u` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      gvs[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
        venomInstTheory.operand_var_def]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = u` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
  gvs[venomInstTheory.inst_uses_def, venomInstTheory.operand_vars_def,
    venomInstTheory.operand_var_def]
QED

Theorem mm_local_prefix_used_load_unchanged[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  q.inst_operands = [Lit addr] /\ q.inst_outputs = [v] /\
  dfg_get_def phase_dfg v = SOME q /\
  MEM u bb.bb_instructions /\ MEM u (dfg_get_uses phase_dfg v) /\
  MEM v (venomInst$inst_uses u) /\
  apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) s u = (out,t) /\
  MEM u out ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  strip_tac >>
  drule_all mm_local_prefix_used_load_not_nop >> strip_tac >>
  `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
      bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
  drule_all mm_local_prefix_load_rep_absent >> strip_tac >>
  simp[apply_groups_inst_supply_def]
QED

Theorem mm_local_prefix_nonselected_group_absent:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode <> MSTORE /\
  q.inst_opcode <> mode_copy_opcode mode /\
  q.inst_opcode <> mode_load_opcode mode ==>
  !cg. MEM cg (scan_block phase_dfg mode bb).ss_flushed ==>
    ~MEM q.inst_id cg.cg_inst_ids
Proof
  rpt strip_tac >> `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
      bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[])
  >- (rename1 `MEM copy_inst bb.bb_instructions` >>
      `copy_inst = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]
QED

Theorem mm_local_groups_absent_maps[local]:
  (!cg. MEM cg groups ==> ~MEM q.inst_id cg.cg_inst_ids) ==>
  ~MEM q.inst_id (nop_ids_of_groups dfg mode insts groups) /\
  ALOOKUP (rep_map_of_groups insts groups) q.inst_id = NONE
Proof
  strip_tac >>
  `~MEM q.inst_id (nop_ids_of_groups dfg mode insts groups)` by
    (strip_tac >> gvs[nop_ids_of_groups_def, MEM_FLAT, MEM_MAP] >>
     rename1 `MEM cg groups` >>
     qpat_x_assum `MEM _ (nop_ids_of_group _ _ _ _)` mp_tac >>
     simp[nop_ids_of_group_def] >>
     Cases_on `REVERSE (sort_ids_by_block insts cg.cg_inst_ids)` >>
     simp[MEM_FILTER] >> disj2_tac >> strip_tac >>
     `MEM q.inst_id (REVERSE (sort_ids_by_block insts cg.cg_inst_ids))`
       by (pure_asm_rewrite_tac[MEM] >> simp[]) >>
     gvs[MEM_REVERSE, sort_ids_by_block_def, MEM_FILTER] >> metis_tac[]) >>
  `ALOOKUP (rep_map_of_groups insts groups) q.inst_id = NONE` by
    (simp[alistTheory.ALOOKUP_NONE, rep_map_of_groups_def, MEM_MAP, MEM_FILTER] >>
     rpt strip_tac >> spose_not_then strip_assume_tac >>
     rename1 `MEM group groups` >>
     Cases_on `rep_of_group insts group` >> gvs[] >>
     rename1 `rep_of_group insts group = SOME result` >>
     PairCases_on `result` >> gvs[] >> drule mm_local_rep_member >> strip_tac >>
     metis_tac[]) >>
  simp[]
QED

Theorem mm_local_groups_absent_unchanged[local]:
  (!cg. MEM cg groups ==> ~MEM q.inst_id cg.cg_inst_ids) ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups dfg mode insts groups)
    (rep_map_of_groups insts groups) r q = ([q],r)
Proof
  strip_tac >> drule mm_local_groups_absent_maps >>
  disch_then (qspecl_then [`mode`,`insts`,`dfg`] strip_assume_tac) >>
  simp[apply_groups_inst_supply_def]
QED

Theorem mm_local_memzero_groups_absent_unchanged[local]:
  (!cg. MEM cg groups ==> ~MEM q.inst_id cg.cg_inst_ids) ==>
  !r. apply_memzero_inst_supply
    (nop_ids_of_groups dfg Mem2Mem insts groups)
    (rep_map_of_groups insts groups) r q = ([q],r)
Proof
  strip_tac >> drule mm_local_groups_absent_maps >>
  disch_then (qspecl_then [`Mem2Mem`,`insts`,`dfg`] strip_assume_tac) >>
  simp[apply_memzero_inst_supply_def]
QED

Theorem mm_local_prefix_nonselected_unchanged:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode <> MSTORE /\
  q.inst_opcode <> mode_copy_opcode mode /\
  q.inst_opcode <> mode_load_opcode mode ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  strip_tac >> irule mm_local_groups_absent_unchanged >>
  metis_tac[mm_local_prefix_nonselected_group_absent]
QED

Theorem mm_local_prefix_group_producer_shape[local]:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ MEM v q.inst_outputs /\
  MEM cg (scan_block phase_dfg mode bb).ss_flushed /\
  MEM q.inst_id cg.cg_inst_ids ==>
  q.inst_opcode = mode_load_opcode mode /\
  (?addr. q.inst_operands = [Lit addr]) /\ q.inst_outputs = [v] /\
  dfg_get_def phase_dfg v = SOME q
Proof
  strip_tac >> `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
      bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac
  >- (`st = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      gvs[inst_wf_def])
  >- (rename1 `MEM copy_inst bb.bb_instructions` >>
      `copy_inst = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
      Cases_on `mode` >> gvs[mode_copy_opcode_def, inst_wf_def]) >>
  `MEM q' bb.bb_instructions` by simp[MEM_APPEND] >>
  `q' = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]
QED

Theorem mm_local_prefix_external_id_absent[local]:
  wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM u (fn_insts fn0) /\
  ~MEM u (EL index fn0.fn_blocks).bb_instructions ==>
  ~MEM u.inst_id (MAP (\i. i.inst_id) bb.bb_instructions)
Proof
  strip_tac >>
  `MEM (EL index fn0.fn_blocks) fn0.fn_blocks` by simp[EL_MEM] >>
  `fn_inst_ids_distinct fn0` by gvs[wf_function_def] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions)` by
    metis_tac[mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions /\
    u.inst_id < supply.irs_next_inst` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP,
      venomInstTheory.fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[MEM_MAP]) >>
  strip_tac >> gvs[MEM_MAP] >>
  drule_all mm_local_prefix_id_origin >> strip_tac
  >- (gvs[MEM_MAP] >>
      `MEM j (fn_insts fn0)` by
        (irule venomFnInstsProofsTheory.MEM_fn_insts >> metis_tac[]) >>
      `j = u` by metis_tac[venomFnInstsProofsTheory.fn_insts_id_unique] >> metis_tac[]) >>
  decide_tac
QED

Theorem mm_local_prefix_external_load_unchanged[local]:
  wf_ssa fn0 /\ wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ q.inst_opcode = mode_load_opcode mode /\
  q.inst_outputs = [v] /\
  dfg_get_inst_by_id phase_dfg q.inst_id = SOME q /\
  MEM u (dfg_get_uses phase_dfg v) /\
  MEM u (fn_insts fn0) /\
  ~MEM u (EL index fn0.fn_blocks).bb_instructions ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  strip_tac >>
  `~MEM u.inst_id (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mm_local_prefix_external_id_absent] >>
  `~MEM q.inst_id (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)` by
    (strip_tac >>
     `q.inst_opcode IN {MLOAD; CALLDATALOAD; DLOAD}` by
       (Cases_on `mode` >> gvs[mode_load_opcode_def]) >>
     drule_all mm_local_deleted_load_certificate >> strip_tac >>
     `MEM u.inst_id cg.cg_inst_ids` by gvs[EVERY_MEM] >>
     `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
      bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
  drule_all mm_local_prefix_group_roles_elim >> strip_tac >>
     gvs[MEM_MAP, MEM_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
      bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
  drule_all mm_local_prefix_load_rep_absent >> simp[apply_groups_inst_supply_def]
QED

Theorem mm_local_prefix_used_producer_unchanged:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ MEM v q.inst_outputs /\
  MEM v (venomInst$inst_uses u) /\
  ((MEM u bb.bb_instructions /\
    apply_groups_inst_supply mode
      (nop_ids_of_groups phase_dfg mode bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed)
      (rep_map_of_groups bb.bb_instructions
        (scan_block phase_dfg mode bb).ss_flushed) s u = (out,t) /\
    MEM u out) \/
   (MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions)) ==>
  !r. apply_groups_inst_supply mode
    (nop_ids_of_groups phase_dfg mode bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block phase_dfg mode bb).ss_flushed) r q = ([q],r)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `?cg. MEM cg (scan_block phase_dfg mode bb).ss_flushed /\
    MEM q.inst_id cg.cg_inst_ids`
  >- (pop_assum strip_assume_tac >>
      drule_all mm_local_prefix_group_producer_shape >> strip_tac >>
      `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
        bb.bb_instructions` by simp[mm_local_prefix_inst_members] >>
      `dfg_get_inst_by_id phase_dfg q.inst_id = SOME q` by
        fs[mm_dfg_matches_def, EVERY_MEM] >>
      qpat_x_assum `_ \/ _` strip_assume_tac
      >- (`MEM u (dfg_get_uses phase_dfg v)` by
            fs[mm_dfg_matches_def, EVERY_MEM, inst_uses_def] >>
          drule_all mm_local_prefix_used_load_unchanged >> simp[]) >>
      `MEM u (dfg_get_uses phase_dfg v)` by
        (fs[mm_dfg_matches_def, inst_uses_def] >>
         drule fn_insts_mem_block >> strip_tac >>
         `MEM bb' (LUPDATE bb index fn0.fn_blocks)` by
           (qpat_assum `MEM bb' fn0.fn_blocks`
             (qx_choose_then `j` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
            simp[MEM_LUPDATE] >> disj2_tac >> qexists_tac `j` >>
            simp[] >> metis_tac[]) >>
         irule MEM_fn_insts >> qexists_tac `bb'` >> simp[]) >>
      drule_all mm_local_prefix_external_load_unchanged >> simp[]) >>
  irule mm_local_groups_absent_unchanged >> metis_tac[]
QED

Theorem mm_local_memzero_producer_unchanged:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\ inst_wf q /\ q.inst_outputs <> [] ==>
  !r. apply_memzero_inst_supply
    (nop_ids_of_groups dfg Mem2Mem bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed) r q = ([q],r)
Proof
  strip_tac >>
  `!cg. MEM cg (scan_block_memzero dfg bb).mz_flushed ==>
    ~MEM q.inst_id cg.cg_inst_ids` by
    (rpt strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
     `i = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
     gvs[is_zero_store_def, is_calldatasize_copy_def, inst_wf_def]) >>
  irule mm_local_memzero_groups_absent_unchanged >> simp[]
QED

Theorem mm_local_memzero_nonselected_unchanged:
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  MEM q bb.bb_instructions /\
  ~is_zero_store q /\ ~is_calldatasize_copy dfg q ==>
  !r. apply_memzero_inst_supply
    (nop_ids_of_groups dfg Mem2Mem bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed)
    (rep_map_of_groups bb.bb_instructions
      (scan_block_memzero dfg bb).mz_flushed) r q = ([q],r)
Proof
  strip_tac >> irule mm_local_memzero_groups_absent_unchanged >>
  rpt strip_tac >> drule_all mm_local_memzero_group_roles >> strip_tac >>
  `i = q` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >> gvs[]
QED

Theorem mm_local_prefix_phase_use_transport[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') ==>
  (!j v. j < LENGTH bb'.bb_instructions /\ MEM v (inst_uses (EL j bb'.bb_instructions)) ==>
    (?a. a < j /\ MEM v (EL a bb'.bb_instructions).inst_outputs) \/
    (?b. b < LENGTH bb.bb_instructions /\ EL j bb'.bb_instructions = EL b bb.bb_instructions /\
      !a. a < b /\ MEM v (EL a bb.bb_instructions).inst_outputs ==>
          ?c. c < j /\ EL c bb'.bb_instructions = EL a bb.bb_instructions)) /\
  (!q u v. MEM q bb.bb_instructions /\ MEM v q.inst_outputs /\ MEM v (inst_uses u) /\
    ((MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
     (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) ==>
    MEM q bb'.bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn0 /\ k <= 4` by (fs[wf_ssa_def] >> decide_tac) >>
  drule_all mm_local_prefix_dfg_frame >> strip_tac >>
  `EVERY inst_wf bb.bb_instructions` by
    (`MEM bb (LUPDATE bb index fn0.fn_blocks)` by
       (simp[MEM_EL] >> qexists_tac `index` >> simp[EL_LUPDATE]) >>
     drule_all mm_local_prefix_inst_wf >>
     simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `!u. MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions ==>
       MEM u rest` by
    (qpat_assum `!cc. PERM _ _` (qspec_then `EL index fn0.fn_blocks` mp_tac) >>
     qpat_assum `index < LENGTH fn0.fn_blocks` (fn lt => simp[NoAsms, LUPDATE_SAME, lt]) >>
     disch_then (mp_tac o MATCH_MP PERM_MEM_EQ) >>
     simp[MEM_APPEND] >> metis_tac[]) >>
  qpat_x_assum `phase_dfg = _` SUBST_ALL_TAC >>
  Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]`
  >- (`ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
        fs[mm_supply_dfg_inv_def, MAP_APPEND, ALL_DISTINCT_APPEND] >>
      drule_all mm_local_zero_uses_transport >> strip_tac >>
      conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >> metis_tac[]) >>
  drule_all mm_copy_phase_use_transport >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >> metis_tac[MEM_APPEND]
QED

Theorem mm_local_prefix_phase_ordinary_available[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  fn_dominates fn' bb'.bb_label bb'.bb_label /\
  j < LENGTH bb'.bb_instructions /\ (EL j bb'.bb_instructions).inst_opcode <> PHI /\
  MEM v (venomInst$inst_uses (EL j bb'.bb_instructions)) ==>
  def_available_at fn' bb' (SOME (EL j bb'.bb_instructions)) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  drule_all mm_local_prefix_phase_use_transport >>
  disch_then (mp_tac o CONJUNCT1) >>
  disch_then drule_all >> strip_tac
  >- (qpat_x_assum `fn' = _` kall_tac >>
      simp[def_available_at_def] >>
      qexistsl_tac [`bb'`, `EL a bb'.bb_instructions`] >> simp[] >>
      conj_tac >- (irule EL_MEM >> decide_tac) >>
      qexistsl_tac [`a`, `j`] >> simp[]) >>
  `MEM (EL b bb.bb_instructions) bb.bb_instructions` by simp[EL_MEM] >>
  `MEM (Var v) (EL b bb.bb_instructions).inst_operands` by
    metis_tac[passSharedDefsTheory.MEM_operand_vars_eq_Var, inst_uses_def] >>
  `def_available_at fn bb (SOME (EL b bb.bb_instructions)) v` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  qpat_x_assum `def_available_at fn bb _ v` mp_tac >>
  pure_rewrite_tac[def_available_at_def] >> strip_tac >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  Cases_on `def_bb = bb`
  >- (qpat_x_assum `def_bb = bb` SUBST_ALL_TAC >>
      qpat_x_assum `bb = bb ==> _` mp_tac >> simp[] >> strip_tac >>
      `j' = b` by metis_tac[mmCorrectnessProofsTheory.all_distinct_inst_id_idx] >>
      `?c. c < j /\ EL c bb'.bb_instructions = def_inst` by metis_tac[] >>
      pure_rewrite_tac[def_available_at_def] >>
      qexistsl_tac [`bb'`, `def_inst`] >> simp[MEM_LUPDATE] >>
      `c < LENGTH bb'.bb_instructions` by decide_tac >>
      `MEM def_inst bb'.bb_instructions` by metis_tac[EL_MEM] >>
      fs[] >> conj_tac >- metis_tac[] >> qexistsl_tac [`c`, `j`] >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    metis_tac[wf_function_def, fn_labels_def] >>
  `def_bb.bb_label <> bb.bb_label` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
  `MEM def_bb fn'.fn_blocks` by
    (qpat_x_assum `MEM def_bb fn.fn_blocks` mp_tac >> simp[MEM_LUPDATE] >> metis_tac[]) >>
  `def_bb <> bb'` by metis_tac[] >>
  qpat_x_assum `fn' = _` kall_tac >>
  simp[def_available_at_def] >> qexistsl [`def_bb`, `def_inst`] >> simp[]
QED

Theorem mm_local_prefix_phase_producer_retained[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  MEM q bb.bb_instructions /\ MEM v q.inst_outputs /\ MEM v (inst_uses u) /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  ((MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
   (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) ==>
  MEM q bb'.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all mm_local_prefix_phase_use_transport >>
  disch_then (mp_tac o CONJUNCT2) >> disch_then drule_all >> simp[]
QED

Theorem mm_local_prefix_phase_external_available[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  MEM target fn0.fn_blocks /\
  target.bb_label <> (EL index fn0.fn_blocks).bb_label /\
  MEM u target.bb_instructions /\ MEM v (venomInst$inst_uses u) /\
  def_available_at fn target (SOME u) v ==>
  def_available_at fn' target (SOME u) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  `MEM bb fn.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  `MEM u (fn_insts fn0) /\ ~MEM u (EL index fn0.fn_blocks).bb_instructions` by
    (conj_tac >- metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
     metis_tac[wf_function_def, scfg_instruction_block_unique, EL_MEM]) >>
  qpat_x_assum `def_available_at _ _ _ _` mp_tac >>
  pure_rewrite_tac[def_available_at_def] >> strip_tac >>
  Cases_on `def_bb = bb`
  >- (qpat_x_assum `def_bb = bb` SUBST_ALL_TAC >>
      `MEM def_inst bb'.bb_instructions` by
        (irule mm_local_prefix_phase_producer_retained >>
         goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
         goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
         simp[] >> metis_tac[fn_inst_wf_def, EVERY_MEM]) >>
      `MEM bb' fn'.fn_blocks` by
        (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
      qpat_x_assum `fn' = _` kall_tac >>
      simp[def_available_at_def] >> qexistsl [`bb'`, `def_inst`] >> simp[] >>
      metis_tac[]) >>
  `MEM def_bb fn'.fn_blocks` by
    (qpat_x_assum `MEM def_bb fn.fn_blocks` mp_tac >> simp[MEM_LUPDATE] >> metis_tac[]) >>
  qpat_x_assum `fn' = _` kall_tac >>
  simp[def_available_at_def] >> qexistsl [`def_bb`, `def_inst`] >> gvs[]
QED

Theorem mm_local_prefix_phase_endpoint_available[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  target'.bb_label = target.bb_label /\
  MEM v (venomInst$inst_uses u) /\
  ((MEM u (fn_insts fn0) /\
     ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
   (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) /\
  def_available_at fn target NONE v ==>
  def_available_at fn' target' NONE v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  `MEM bb fn.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block] >>
  irule venomTransformStructurePropsTheory.available_endpoint_transport >>
  goal_assum (drule_at (Pat `def_available_at _ _ _ _`)) >> simp[] >>
  rpt strip_tac >>
  Cases_on `db = bb`
  >- (qexists_tac `bb'` >> simp[] >>
      conj_tac >- (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
      irule mm_local_prefix_phase_producer_retained >>
      goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
      gvs[] >> metis_tac[]) >>
  qexists_tac `db` >> simp[] >>
  metis_tac[MEM_LUPDATE]
QED

Theorem mm_local_prefix_phase_phi_transport[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks /\
  (!d n. fn_dominates fn d n ==> fn_dominates fn' d n) /\
  fn_cfg_edge fn' = fn_cfg_edge fn /\
  target'.bb_label = target.bb_label /\
  ((MEM u (fn_insts fn0) /\
     ~MEM u (EL index fn0.fn_blocks).bb_instructions) \/
   (MEM u bb'.bb_instructions /\ u.inst_opcode = PHI)) /\
  phi_edge_uses_wf fn target u ==>
  phi_edge_uses_wf fn' target' u
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label, arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  qpat_x_assum `phi_edge_uses_wf _ _ _` mp_tac >>
  pure_rewrite_tac[phi_edge_uses_wf_def] >> strip_tac >>
  pure_rewrite_tac[phi_edge_uses_wf_def] >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac >- metis_tac[] >> rpt gen_tac >> strip_tac >>
  `MEM v (venomInst$inst_uses u)` by
    (simp[venomInstTheory.inst_uses_def] >>
     irule basePtrProofsTheory.phi_pairs_mem_operand_vars >>
     simp[MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  first_x_assum (drule_at (Pat `MEM _ (phi_pairs _)`)) >> strip_tac >>
  Cases_on `pred_bb = bb`
  >- (qexists_tac `bb'` >>
      `MEM bb' fn'.fn_blocks` by
        (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
      simp[] >>
      conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
      irule mm_local_prefix_phase_endpoint_available >>
      goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
      simp[] >> metis_tac[]) >>
  qexists_tac `pred_bb` >>
  `MEM pred_bb fn'.fn_blocks` by
    (qpat_x_assum `MEM pred_bb fn.fn_blocks` mp_tac >>
     simp[MEM_LUPDATE] >> metis_tac[]) >>
  simp[] >> conj_tac >- metis_tac[] >>
  irule mm_local_prefix_phase_endpoint_available >>
  goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
  goal_assum (drule_at (Pat `MEM _ (venomInst$inst_uses _)`)) >>
  simp[] >> metis_tac[]
QED

Theorem mm_local_prefix_phase_dominates_uses[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  wf_ssa fn /\ fn_inst_wf fn /\ wf_function fn /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks ==>
  def_dominates_uses fn'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn0 /\ k <= 4 /\ SUC k <= 4` by
    (gvs[wf_ssa_def] >> decide_tac) >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
      (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `bb.bb_label = (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mm_local_prefix_label] >>
  `bb'.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  `fn_cfg_edge fn = fn_cfg_edge fn0 /\
    (!d n. fn_dominates fn d n <=> fn_dominates fn0 d n)` by
    (drule_all mm_local_prefix_cfg_transport >> simp[]) >>
  `mm_local_prefix fn0 supply index (SUC k) = (bb',sk')` by
    metis_tac[mm_local_prefix_suc] >>
  `fn_cfg_edge fn' = fn_cfg_edge fn0 /\
    (!d n. fn_dominates fn' d n <=> fn_dominates fn0 d n) /\
    all_reachable fn' /\ fn_labels fn' = fn_labels fn0` by
    (qpat_x_assum `mm_local_prefix _ _ _ k = _` kall_tac >>
     qpat_x_assum `fn = _` kall_tac >>
     drule_all mm_local_prefix_cfg_transport >> simp[]) >>
  `!d n. fn_dominates fn d n ==> fn_dominates fn' d n` by metis_tac[] >>
  `MEM bb fn.fn_blocks /\ MEM bb' fn'.fn_blocks` by
    (simp[] >> metis_tac[MEM_LUPDATE, EL_MEM, EL_LUPDATE, LENGTH_LUPDATE]) >>
  `fn_dominates fn' bb'.bb_label bb'.bb_label` by
    (simp[fn_dominates_def] >> conj_tac
     >- (qpat_x_assum `all_reachable fn0` mp_tac >>
         simp[all_reachable_def] >> metis_tac[EL_MEM]) >>
     metis_tac[LAST_MEM]) >>
  qpat_x_assum `mm_local_prefix _ _ _ (SUC _) = _` kall_tac >>
  pure_rewrite_tac[def_dominates_uses_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `bb'' = bb'`
  >- (qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
      Cases_on `inst.inst_opcode = PHI` >> simp[]
      >- (`MEM inst bb.bb_instructions` by
            (qpat_x_assum `mm_local_phase _ _ _ = _` mp_tac >>
             Cases_on `EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]` >>
             simp[mm_local_phase_def] >>
             metis_tac[mmSupplyWfProofsTheory.transform_block_mode_supply_phi_origin,
               mmSupplyWfProofsTheory.transform_block_memzero_supply_phi_origin]) >>
          `phi_edge_uses_wf fn bb inst` by
            metis_tac[wf_ssa_def, def_dominates_uses_def] >>
          irule mm_local_prefix_phase_phi_transport >>
          goal_assum (drule_at (Pat `mm_local_prefix _ _ _ k = _`)) >>
          goal_assum (drule_at (Pat `phi_edge_uses_wf _ _ _`)) >>
          simp[] >> metis_tac[]) >>
      rpt strip_tac >>
      `MEM v (venomInst$inst_uses inst)` by
        simp[venomInstTheory.inst_uses_def, passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
      qpat_x_assum `MEM inst bb'.bb_instructions` mp_tac >>
      simp[MEM_EL] >> strip_tac >>
      metis_tac[mm_local_prefix_phase_ordinary_available]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    metis_tac[wf_function_def, venomInstTheory.fn_labels_def] >>
  `bb''.bb_label <> (EL index fn0.fn_blocks).bb_label` by
    metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
  `MEM bb'' fn0.fn_blocks /\ MEM bb'' fn.fn_blocks` by
    (qpat_x_assum `MEM bb'' fn'.fn_blocks` mp_tac >>
     simp[MEM_LUPDATE] >> metis_tac[MEM_EL]) >>
  Cases_on `inst.inst_opcode = PHI` >> simp[]
  >- (`phi_edge_uses_wf fn bb'' inst` by
        metis_tac[wf_ssa_def, def_dominates_uses_def] >>
      `MEM inst (fn_insts fn0) /\
       ~MEM inst (EL index fn0.fn_blocks).bb_instructions` by
        (conj_tac >- metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM] >>
         metis_tac[wf_function_def, scfg_instruction_block_unique, EL_MEM]) >>
      irule mm_local_prefix_phase_phi_transport >>
      goal_assum (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)) >>
      goal_assum (drule_at (Pat `phi_edge_uses_wf _ _ _`)) >>
      simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `MEM v (venomInst$inst_uses inst)` by
    simp[venomInstTheory.inst_uses_def, passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
  `def_available_at fn bb'' (SOME inst) v` by
    metis_tac[wf_ssa_def, def_dominates_uses_def] >>
  irule mm_local_prefix_phase_external_available >> metis_tac[]
QED

Theorem mm_local_inst_covered_mono[local]:
  ir_supply_extends s t /\ mm_local_inst_covered s i ==>
  mm_local_inst_covered t i
Proof
  simp[ir_supply_extends_def, mm_local_inst_covered_def, list_subset_def, EVERY_MEM] >>
  metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]
QED

Theorem mm_local_mode_resources:
  apply_groups_inst_supply mode ns rm s i = (out,t) ==>
  ir_supply_extends s t /\
  (mm_local_inst_covered s i ==> EVERY (mm_local_inst_covered t) out)
Proof
  simp[apply_groups_inst_supply_def] >>
  Cases_on `MEM i.inst_id ns` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl, mm_local_inst_covered_def,
       mk_nop_from_def, irSupplyTheory.inst_ir_vars_def,
       irSupplyTheory.inst_ir_labels_def, venomInstTheory.inst_uses_def,
       irSupplyTheory.operand_ir_labels_def, venomInstTheory.operand_vars_def,
       list_subset_def]) >>
  Cases_on `ALOOKUP rm i.inst_id` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl]) >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >>
  gvs[irSupplyTheory.fresh_inst_id_def, AllCaseEqs()] >>
  imp_res_tac irSupplyTheory.fresh_ir_var_contract >>
  gvs[ir_supply_extends_def, mm_local_inst_covered_def,
    mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
    irSupplyTheory.inst_ir_vars_def, irSupplyTheory.inst_ir_labels_def,
    venomInstTheory.inst_uses_def, irSupplyTheory.operand_ir_labels_def,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def,
    list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem mm_local_zero_resources[local]:
  apply_memzero_inst_supply ns rm s i = (out,t) ==>
  ir_supply_extends s t /\
  (mm_local_inst_covered s i ==> EVERY (mm_local_inst_covered t) out)
Proof
  simp[apply_memzero_inst_supply_def] >>
  Cases_on `MEM i.inst_id ns` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl, mm_local_inst_covered_def,
       mk_nop_from_def, irSupplyTheory.inst_ir_vars_def,
       irSupplyTheory.inst_ir_labels_def, venomInstTheory.inst_uses_def,
       irSupplyTheory.operand_ir_labels_def, venomInstTheory.operand_vars_def,
       list_subset_def]) >>
  Cases_on `ALOOKUP rm i.inst_id` >> simp[]
  >- (strip_tac >> gvs[irSupplyFreshPropsTheory.ir_supply_extends_refl]) >>
  rpt (IF_CASES_TAC >> simp[]) >> rpt strip_tac >>
  gvs[irSupplyTheory.fresh_inst_id_def, AllCaseEqs()] >>
  imp_res_tac irSupplyTheory.fresh_ir_var_contract >>
  gvs[ir_supply_extends_def, mm_local_inst_covered_def,
    mk_zero_store_inst_def, mk_memzero_calldatacopy_def,
    irSupplyTheory.inst_ir_vars_def, irSupplyTheory.inst_ir_labels_def,
    venomInstTheory.inst_uses_def, irSupplyTheory.operand_ir_labels_def,
    venomInstTheory.operand_vars_def, venomInstTheory.operand_var_def,
    list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem mm_local_list_resources:
  (!s i out t. f s i = (out,t) ==>
    ir_supply_extends s t /\
    (mm_local_inst_covered s i ==> EVERY (mm_local_inst_covered t) out)) ==>
  !xs s ys t. mm_flat_map_supply f s xs = (ys,t) ==>
    ir_supply_extends s t /\
    (EVERY (mm_local_inst_covered s) xs ==> EVERY (mm_local_inst_covered t) ys)
Proof
  strip_tac >> Induct >> simp[mm_flat_map_supply_def, irSupplyFreshPropsTheory.ir_supply_extends_refl] >>
  rpt gen_tac >> strip_tac >> gvs[AllCaseEqs()] >>
  qpat_assum `!s i out t. f s i = _ ==> _` drule >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  conj_tac >- metis_tac[irSupplyFreshPropsTheory.ir_supply_extends_trans] >>
  strip_tac >>
  `EVERY (mm_local_inst_covered s1) xs` by
    (gvs[EVERY_MEM] >> metis_tac[mm_local_inst_covered_mono]) >>
  simp[EVERY_APPEND] >> gvs[EVERY_MEM] >> metis_tac[mm_local_inst_covered_mono]
QED

Theorem mm_local_copy_group_resources[local]:
  mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps)
    mode (xs,dfg,s) cg = (ys,g,t) ==>
  ir_supply_extends s t /\
  (EVERY (mm_local_inst_covered s) xs ==> EVERY (mm_local_inst_covered t) ys)
Proof
  Cases_on `FIND (\i. MEM i.inst_id cg.cg_inst_ids) (REVERSE xs)`
  >- simp[mm_apply_copy_group_def, ir_supply_extends_refl] >>
  rename1 `FIND _ _ = SOME rep` >>
  simp[mm_apply_copy_group_def] >> pairarg_tac >> simp[] >> strip_tac >>
  qpat_x_assum `_ = t` (SUBST_ALL_TAC o SYM) >>
  drule mm_local_mode_resources >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `mm_local_inst_covered s rep` by
    (drule FIND_MEM >> simp[MEM_REVERSE] >> fs[EVERY_MEM]) >>
  gvs[EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  rename1 `MEM i xs` >>
  qpat_x_assum `MEM _ (if _ then _ else _)` mp_tac >>
  rpt IF_CASES_TAC >> simp[] >> strip_tac >>
  `mm_local_inst_covered st' i` by
    (irule mm_local_inst_covered_mono >> qexists_tac `s` >> simp[]) >>
  gvs[mm_local_inst_covered_def, mk_nop_from_def, irSupplyTheory.inst_ir_vars_def,
      irSupplyTheory.inst_ir_labels_def, irSupplyTheory.operand_ir_labels_def, inst_uses_def,
      operand_vars_def, list_subset_def]
QED

Theorem mm_local_copy_groups_resources[local]:
  !groups xs dfg s ys g t.
  FOLDL (mm_apply_copy_group (\m reps. apply_groups_inst_supply m [] reps) mode)
    (xs,dfg,s) groups = (ys,g,t) ==>
  ir_supply_extends s t /\
  (EVERY (mm_local_inst_covered s) xs ==> EVERY (mm_local_inst_covered t) ys)
Proof
  Induct >- simp[ir_supply_extends_refl] >> simp[FOLDL] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `mid = mm_apply_copy_group
    (\m reps. apply_groups_inst_supply m [] reps) mode (xs,dfg,s) h` >>
  PairCases_on `mid` >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule mm_local_copy_group_resources >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  metis_tac[ir_supply_extends_trans]
QED

Theorem mm_local_phase_resources[local]:
  mm_local_phase dfg phase (bb,s) = (cc,t) ==>
  ir_supply_extends s t /\ cc.bb_label = bb.bb_label /\
  (EVERY (mm_local_inst_covered s) bb.bb_instructions ==>
    EVERY (mm_local_inst_covered t) cc.bb_instructions)
Proof
  strip_tac >> `cc.bb_label = bb.bb_label` by metis_tac[mm_local_phase_label] >>
  drule mm_local_phase_expansion >> strip_tac >>
  Cases_on `phase` >> fs[]
  >- (Cases_on `memzero_group_edits (scan_block_memzero dfg bb).mz_flushed` >>
      fs[] >>
      drule_at (Pat `mm_flat_map_supply _ _ _ = _`) mm_local_list_resources >>
      impl_tac >- metis_tac[mm_local_zero_resources] >> simp[]) >>
  drule mm_local_copy_groups_resources >> simp[]
QED

Theorem mm_local_prefix_resources[local]:
  !fn0 supply index k bb sk.
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) ==>
  ir_supply_extends supply sk /\ bb.bb_label = (EL index fn0.fn_blocks).bb_label /\
  (EVERY (mm_local_inst_covered supply) (EL index fn0.fn_blocks).bb_instructions ==>
    EVERY (mm_local_inst_covered sk) bb.bb_instructions)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero, irSupplyFreshPropsTheory.ir_supply_extends_refl] >>
  rpt gen_tac >> strip_tac >>
  `k < 4 /\ k <= 4` by decide_tac >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `ir_supply_extends supply sp /\ prev.bb_label = (EL index fn0.fn_blocks).bb_label /\
    (EVERY (mm_local_inst_covered supply) (EL index fn0.fn_blocks).bb_instructions ==>
      EVERY (mm_local_inst_covered sp) prev.bb_instructions)` by
    (first_x_assum irule >> simp[]) >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  drule mm_local_phase_resources >> strip_tac >>
  metis_tac[irSupplyFreshPropsTheory.ir_supply_extends_trans]
QED

Theorem mm_local_supply_coverage:
  ir_supply_covers_fn s fn <=>
  MEM fn.fn_name s.irs_used_labels /\
  !bb. MEM bb fn.fn_blocks ==>
    MEM bb.bb_label s.irs_used_labels /\
    EVERY (mm_local_inst_covered s) bb.bb_instructions
Proof
  rewrite_tac[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
    irSupplyTheory.fn_ir_vars_def, irSupplyTheory.fn_ir_labels_def,
    list_subset_def] >>
  simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
    irSupplyTheory.block_ir_inst_ids_def, irSupplyTheory.block_ir_vars_def,
    irSupplyTheory.block_ir_labels_def] >>
  simp[EVERY_FLAT, EVERY_MAP, combinTheory.o_DEF,
    mm_local_inst_covered_def, list_subset_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem mm_local_prefix_supply_covers:
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  ir_supply_covers_fn sk (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  strip_tac >> drule_all mm_local_prefix_resources >> strip_tac >>
  `MEM (EL index fn0.fn_blocks) fn0.fn_blocks` by simp[EL_MEM] >>
  `MEM fn0.fn_name supply.irs_used_labels /\
   !b. MEM b fn0.fn_blocks ==>
     MEM b.bb_label supply.irs_used_labels /\
     EVERY (mm_local_inst_covered supply) b.bb_instructions` by
    gvs[mm_local_supply_coverage] >>
  `EVERY (mm_local_inst_covered sk) bb.bb_instructions` by metis_tac[] >>
  simp[mm_local_supply_coverage] >> conj_tac
  >- (gvs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `!b. MEM b fn0.fn_blocks ==>
    MEM b.bb_label sk.irs_used_labels /\
    EVERY (mm_local_inst_covered sk) b.bb_instructions` by
    (rpt strip_tac
     >- (gvs[ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
     gvs[EVERY_MEM] >> metis_tac[mm_local_inst_covered_mono]) >>
  rpt strip_tac >> gvs[MEM_LUPDATE] >> metis_tac[EL_MEM]
QED

Theorem mm_local_prefix_function_wf:
  fn_inst_wf fn0 /\ wf_function fn0 /\ ssa_form fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  wf_function (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  strip_tac >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
    (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (EL index fn0.fn_blocks).bb_instructions)` by
    metis_tac[wf_function_def, mmWfProofsTheory.fn_inst_ids_distinct_block, EL_MEM] >>
  drule_all mm_local_prefix_ids >> strip_tac >>
  drule_all mm_local_prefix_wf_last >> strip_tac >>
  `fn_inst_ids_distinct (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (simp[fn_inst_ids_distinct_def] >> irule (cj 1 mm_projection_lupdate_ids) >>
     gvs[wf_function_def, fn_inst_ids_distinct_def, ir_supply_covers_fn_def,
       irSupplyTheory.fn_ir_inst_ids_def, irSupplyTheory.block_ir_inst_ids_def] >>
     qexistsl [`supply.irs_next_inst`, `sk.irs_next_inst`] >>
     gvs[irSupplyTheory.block_ir_inst_ids_def, EVERY_MAP, combinTheory.o_DEF] >>
     conj_tac
     >- (rpt strip_tac >> gvs[MEM_MAP] >> metis_tac[]) >>
     gvs[EVERY_FLAT, EVERY_MAP, irSupplyTheory.block_ir_inst_ids_def,
       combinTheory.o_DEF]) >>
  irule mmWfProofsTheory.indexed_replacement_wf >> simp[] >>
  `bb.bb_instructions <> [] /\ (EL index fn0.fn_blocks).bb_instructions <> []` by
    metis_tac[wf_function_def, EL_MEM, bb_well_formed_def] >>
  simp[venomInstTheory.bb_succs_def] >>
  Cases_on `bb.bb_instructions` >>
  Cases_on `(EL index fn0.fn_blocks).bb_instructions` >> gvs[]
QED

Theorem mm_local_prefix_ssa_form[local]:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  wf_function fn0 /\
  index < LENGTH fn0.fn_blocks /\ ssa_form fn0 /\
  ir_supply_covers_fn supply fn0 ==>
  ssa_form (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  strip_tac >> drule_all mm_local_prefix_dfg_frame >> strip_tac >>
  qpat_x_assum `!cc. PERM _ _` (qspec_then `bb` mp_tac) >>
  disch_then (mp_tac o MATCH_MP (Q.ISPEC `\i:instruction. i.inst_outputs` PERM_MAP)) >>
  rewrite_tac[ssa_form_def] >>
  disch_then (SUBST1_TAC o MATCH_MP ALL_DISTINCT_PERM o MATCH_MP PERM_FLAT) >>
  fs[mm_supply_dfg_inv_def] >>
  fs[MAP_APPEND, FLAT_APPEND]
QED

Theorem mm_local_prefix_wf_ssa[local]:
  !fn0 supply index k bb sk.
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) ==>
  wf_ssa (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp[mm_local_prefix_zero, LUPDATE_SAME] >>
  rpt gen_tac >> strip_tac >>
  `k < 4 /\ k <= 4 /\ ssa_form fn0` by (gvs[wf_ssa_def] >> decide_tac) >>
  Cases_on `mm_local_prefix fn0 supply index k` >>
  rename1 `mm_local_prefix fn0 supply index k = (prev,sp)` >>
  `wf_ssa (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks)` by
    (first_x_assum irule >> simp[]) >>
  `fn_inst_wf (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks) /\
    wf_function (fn0 with fn_blocks := LUPDATE prev index fn0.fn_blocks)` by
    metis_tac[mm_local_prefix_inst_wf, mm_local_prefix_function_wf] >>
  `mm_local_phase (mm_local_prefix_dfg fn0 supply index k)
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (prev,sp) = (bb,sk)` by metis_tac[mm_local_prefix_suc] >>
  `def_dominates_uses (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)` by
    (irule mm_local_prefix_phase_dominates_uses >>
     goal_assum (drule_at (Pat `mm_local_prefix _ _ _ k = _`)) >> simp[] >>
     metis_tac[mm_local_prefix_dfg_matches]) >>
  simp[wf_ssa_def] >> irule mm_local_prefix_ssa_form >> metis_tac[]
QED

Theorem mm_local_prefix_structure:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks ==>
  fn_inst_wf fn /\ wf_function fn /\ wf_ssa fn /\ all_reachable fn /\
  ir_supply_covers_fn sk fn /\ fn_entry_label fn = fn_entry_label fn0
Proof
  strip_tac >>
  `ssa_form fn0` by gvs[wf_ssa_def] >>
  `EVERY (\i. i.inst_id < supply.irs_next_inst)
    (EL index fn0.fn_blocks).bb_instructions` by
    (gvs[ir_supply_covers_fn_def, irSupplyTheory.fn_ir_inst_ids_def,
      irSupplyTheory.block_ir_inst_ids_def, EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     metis_tac[EL_MEM, MEM_MAP]) >>
  drule_all mm_local_prefix_cfg_transport >> strip_tac >>
  `fn_inst_wf fn` by metis_tac[mm_local_prefix_inst_wf] >>
  `wf_function fn` by metis_tac[mm_local_prefix_function_wf] >>
  `wf_ssa fn` by metis_tac[mm_local_prefix_wf_ssa] >>
  `ir_supply_covers_fn sk fn` by metis_tac[mm_local_prefix_supply_covers] >>
  simp[]
QED

Theorem mm_local_phase_structure:
  fn_inst_wf fn0 /\ wf_function fn0 /\ wf_ssa fn0 /\ all_reachable fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\ k < 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  phase_dfg = mm_local_prefix_dfg fn0 supply index k /\
  mm_local_phase phase_dfg
    (EL k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem])
    (bb,sk) = (bb',sk') /\
  fn' = fn0 with fn_blocks := LUPDATE bb' index fn0.fn_blocks ==>
  fn_inst_wf fn' /\ wf_function fn' /\ wf_ssa fn' /\ all_reachable fn' /\
  ir_supply_covers_fn sk' fn' /\ fn_entry_label fn' = fn_entry_label fn0
Proof
  strip_tac >>
  `SUC k <= 4 /\ mm_local_prefix fn0 supply index (SUC k) = (bb',sk')` by
    (gvs[mm_local_prefix_suc] >> decide_tac) >>
  irule mm_local_prefix_structure >> metis_tac[]
QED
