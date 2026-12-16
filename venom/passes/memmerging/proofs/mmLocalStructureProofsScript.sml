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
Libs
  wordsLib finite_mapLib stepInstBaseLib

Theorem mm_local_phase_label:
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

Theorem mm_local_deleted_unpinned:
  MEM id (nop_ids_of_group dfg mode insts cg) ==>
  ?rep. rep_of_group insts cg = SOME (rep,cg) /\
        rep_pin_id dfg mode rep cg <> SOME id
Proof
  simp[nop_ids_of_group_def, rep_of_group_def] >>
  Cases_on `REVERSE (sort_ids_by_block insts cg.cg_inst_ids)` >>
  simp[MEM_FILTER] >> metis_tac[]
QED

Theorem mm_local_deleted_load_users:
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

Theorem mm_local_deleted_load_certificate:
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

Theorem mm_local_phase_expansion:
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

Theorem mm_local_prefix_ids:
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

Theorem mm_local_prefix_id_origin:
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

Theorem mm_local_prefix_cfg_transport:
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

Theorem mm_local_memzero_chunk_use:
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

Theorem mm_local_mode_chunk_use:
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


Theorem mm_local_flat_map_supply_use_order:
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

Theorem mm_local_prefix_old_use_origin[local]:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  MEM i bb.bb_instructions /\ MEM v (venomInst$inst_uses i) /\
  MEM v supply.irs_used_vars ==> MEM i (EL index fn0.fn_blocks).bb_instructions
Proof
  metis_tac[mm_local_prefix_old_use]
QED

Theorem mm_local_prefix_original_use_origin[local]:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ir_supply_covers_fn supply fn0 /\ MEM v (irSupply$fn_ir_vars fn0) /\
  MEM i bb.bb_instructions /\ MEM v (venomInst$inst_uses i) ==>
  MEM i (EL index fn0.fn_blocks).bb_instructions
Proof
  rpt strip_tac >> irule mm_local_prefix_old_use_origin >>
  gvs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[]
QED

Theorem mm_local_prefix_original_consumer[local]:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ir_supply_covers_fn supply fn0 /\ MEM v (irSupply$fn_ir_vars fn0) /\
  index < LENGTH fn0.fn_blocks /\
  MEM i bb.bb_instructions /\ MEM v (venomInst$inst_uses i) ==>
  MEM i (fn_insts fn0)
Proof
  rpt strip_tac >>
  drule_all mm_local_prefix_original_use_origin >> strip_tac >>
  irule venomFnInstsProofsTheory.MEM_fn_insts >>
  qexists_tac `EL index fn0.fn_blocks` >> simp[EL_MEM]
QED

Theorem mm_local_prefix_original_uses:
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  ir_supply_covers_fn supply fn0 /\ MEM v (irSupply$fn_ir_vars fn0) /\
  index < LENGTH fn0.fn_blocks /\
  MEM i bb.bb_instructions /\ MEM v (venomInst$inst_uses i) ==>
  MEM i (dfg_get_uses (dfg_build_function fn0) v)
Proof
  rpt strip_tac >>
  irule dfgAnalysisPropsTheory.dfg_build_function_uses_complete >>
  conj_tac
  >- (drule_all mm_local_prefix_original_consumer >> simp[]) >>
  gvs[venomInstTheory.inst_uses_def]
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

Theorem mm_local_prefix_load_rep_absent:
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
