(* Local memmerging phase: Mem2Mem prefix execution. *)
Theory mmLocalMem2MemProofs
Ancestors
  mmDfgProofs gasEvents loadElimSites
  venomFnInstsProofs venomInst memoryReadRel
  mmSupplyWfProofs mmTransformSupply mmCopyEquiv dftGasFromListTraceDefs unitMemInv o1PassLift
  venomFnScheduleRunner allocaRemapSSA o1MakeSsaCfg makeSsaCurrentWfSsa
  cfgWf venomWf stateEquiv rich_list mmTransform mmScan mmCopy list sorting
  simplifyCfgPhiSemantics simplifyCfgFixupStatic basePtrProofs mmTraceProofs frameViewMemory dftCommutation
  regularMemorySim rangeAnalysisProofs dftIndexedExec removeUnusedProofs analysisSimProofsBase
  mmLocalStructureProofs
  mmLocalCopyChunkProofs mmSupplySsaProofs
  mmLocalCaptureProofs
  mmLocalPendingProofs
  mmLocalReplayProofs
  venomTransformStructureProps venomWriteReplayProps venomExecutionReplayProps irSupplyFreshProps
Libs
  wordsLib finite_mapLib stepInstBaseLib

Overload static_mem_ok[local] = ``mmTraceProofs$mm_static_mem_ok``

Definition mm_local_nonmemory_frame_def:
  mm_local_nonmemory_frame s =
    stateFrame$state_frame (s with <|vs_memory := []; vs_inst_idx := 0|>)
End

Definition mm_local_cut_def:
  mm_local_cut is gs H n excluded pc t <=>
    t.vs_inst_idx = pc /\
    mm_local_nonmemory_frame (H n) = mm_local_nonmemory_frame t /\
    (!v. v NOTIN excluded ==> lookup_var v (H n) = lookup_var v t) /\
    mm_local_pending (mm_local_write_capture is H n)
      (mm_local_pending_indices is gs n) (H n) t /\
    t.vs_memory =
      (FOLDL (\st q. if MEM q (mm_local_pending_indices is gs n) then st else
        case mm_local_write_capture is H n q of NONE => st
        | SOME (d,bs) => write_memory_with_expansion d bs st)
        (H (mm_local_epoch_start is gs n))
        (MAP (\q. mm_local_epoch_start is gs n + q)
          (COUNT_LIST (n - mm_local_epoch_start is gs n)))).vs_memory
End

Theorem mm_local_nonmemory_frame_updates[simp]:
  mm_local_nonmemory_frame (s with vs_inst_idx := pc) = mm_local_nonmemory_frame s /\
  mm_local_nonmemory_frame (s with vs_memory := mem) = mm_local_nonmemory_frame s /\
  mm_local_nonmemory_frame (update_var v w s) = mm_local_nonmemory_frame s /\
  mm_local_nonmemory_frame (write_memory_with_expansion d bs s) = mm_local_nonmemory_frame s
Proof
  simp[mm_local_nonmemory_frame_def, stateFrameTheory.state_frame_def,
    venomStateTheory.update_var_def, venomStateTheory.write_memory_with_expansion_def]
QED

Theorem mm_local_nop_capture_suc[local]:
  ((EL n is).inst_opcode = NOP \/ (EL n is).inst_opcode = MLOAD) ==>
  mm_local_write_capture is H (SUC n) = mm_local_write_capture is H n
Proof
  strip_tac >> rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `j` >>
  (Cases_on `j = n` >- simp[mm_local_write_capture_def]) >>
  `j < SUC n <=> j < n` by decide_tac >> simp[mm_local_write_capture_def]
QED

Theorem mm_local_nop_pending_suc[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  n < LENGTH is /\ ((EL n is).inst_opcode = NOP \/ (EL n is).inst_opcode = MLOAD) ==>
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n
Proof
  strip_tac >>
  `!g. MEM g gs ==> rep_of_group is g <> SOME ((EL n is).inst_id,g)` by
    (rpt strip_tac >> drule_all mm_local_canonical_rep_write >> simp[]) >>
  simp[NoAsms, mm_local_pending_indices_def, rich_listTheory.COUNT_LIST_SNOC,
    rich_listTheory.SNOC_APPEND, FILTER_APPEND] >>
  `~((EL n is).inst_opcode IN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES})` by simp[] >>
  simp[] >> rewrite_tac[rich_listTheory.FILTER_EQ] >>
  qx_gen_tac `j` >> simp[MEM_COUNT_LIST] >> strip_tac >>
  eq_tac >> strip_tac >> gvs[]
  >- (qexistsl [`g`,`r`] >> simp[] >> decide_tac) >>
  `r <> n` by metis_tac[] >> qexistsl [`g`,`r`] >> simp[] >> decide_tac
QED

Theorem mm_local_cut_nop_stutter[local]:
  mm_local_cut is gs H n excluded pc t /\
  ((EL n is).inst_opcode = NOP \/ (EL n is).inst_opcode = MLOAD) /\
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n /\
  (H (SUC n)).vs_memory = (H n).vs_memory /\
  mm_local_nonmemory_frame (H (SUC n)) = mm_local_nonmemory_frame (H n) /\
  (!v. v NOTIN excluded ==> lookup_var v (H (SUC n)) = lookup_var v (H n)) ==>
  mm_local_cut is gs H (SUC n) excluded (SUC pc)
    (t with vs_inst_idx := SUC pc)
Proof
  strip_tac >> (
  `mm_local_write_capture is H (SUC n) = mm_local_write_capture is H n` by
    metis_tac[mm_local_nop_capture_suc] >>
  `mm_local_epoch_start is gs n <= n` by
    (irule mm_local_epoch_start_bound >> qexistsl [`gs`,`is`] >> simp[]) >>
  gvs[mm_local_cut_def, venomStateTheory.lookup_var_def] >>
  conj_tac
  >- (gvs[mm_local_pending_def] >> qexists `ws` >> simp[] >>
      irule venomWriteReplayPropsTheory.write_log_memory_cong >> simp[]) >>
  Cases_on `mm_local_pending_indices is gs n = []`
  >- gvs[mm_local_epoch_start_suc, mm_local_pending_empty,
       rich_listTheory.COUNT_LIST_def] >>
  `SUC n - mm_local_epoch_start is gs n = SUC (n - mm_local_epoch_start is gs n)` by
    decide_tac >>
  simp[mm_local_epoch_start_suc, rich_listTheory.COUNT_LIST_SNOC,
    rich_listTheory.SNOC_APPEND, MAP_APPEND, FOLDL_APPEND,
    mm_local_write_capture_future])
QED

Theorem mm_local_pending_indices_deferred_suc:
  n < LENGTH is /\
  (EL n is).inst_opcode IN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES} /\
  (?g r. MEM g gs /\ MEM (EL n is).inst_id g.cg_inst_ids /\
    rep_of_group is g = SOME ((EL r is).inst_id,g) /\
    n < r /\ r < LENGTH is) /\
  (!g. MEM g gs ==> rep_of_group is g <> SOME ((EL n is).inst_id,g)) ==>
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n ++ [n]
Proof
  strip_tac >>
  `?g r. MEM g gs /\ MEM (EL n is).inst_id g.cg_inst_ids /\
    r < LENGTH is /\ SUC n <= r /\
    rep_of_group is g = SOME ((EL r is).inst_id,g)` by
    (qexistsl [`g`,`r`] >> simp[]) >>
  simp[NoAsms, mm_local_pending_indices_def, rich_listTheory.COUNT_LIST_SNOC,
    rich_listTheory.SNOC_APPEND, FILTER_APPEND] >>
  reverse IF_CASES_TAC
  >- (gvs[] >>
      qpat_x_assum `!g r. _` (qspecl_then [`g`,`r`] mp_tac) >> simp[]) >>
  simp[NoAsms] >> rewrite_tac[rich_listTheory.FILTER_EQ] >>
  qx_gen_tac `j` >> simp[MEM_COUNT_LIST] >> strip_tac >>
  eq_tac
  >- (strip_tac >> gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,
        arithmeticTheory.LESS_EQ_SUC_REFL]) >>
  strip_tac >> gvs[] >>
  rename1 `rep_of_group is h = SOME ((EL q is).inst_id,h)` >>
  `q <> n` by metis_tac[] >>
  `SUC n <= q` by decide_tac >> qexistsl [`h`,`q`] >> simp[]
QED

Theorem mm_local_erased_write_pending_suc:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  n < LENGTH is /\ (EL n is).inst_opcode IN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES} /\
  (?g. MEM g gs /\ MEM (EL n is).inst_id g.cg_inst_ids) /\
  ALOOKUP (rep_map_of_groups is gs) (EL n is).inst_id = NONE ==>
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n ++ [n]
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) is)` by
    metis_tac[mm_local_prefix_wf_id_distinct] >>
  `!g. MEM g gs ==> rep_of_group is g <> SOME ((EL n is).inst_id,g)` by
    (rpt strip_tac >>
     rename1 `rep_of_group is rgroup = _` >>
     `MEM ((EL n is).inst_id,rgroup) (rep_map_of_groups is gs)` by
       (simp[rep_map_of_groups_def, MEM_MAP, MEM_FILTER] >>
        qexists_tac `SOME ((EL n is).inst_id,rgroup)` >> simp[] >>
        qexists_tac `rgroup` >> gvs[]) >>
     fs[alistTheory.ALOOKUP_NONE, MEM_MAP] >> metis_tac[pairTheory.FST]) >>
  `?r. n <= r /\ r < LENGTH is /\ rep_of_group is g = SOME ((EL r is).inst_id,g)` by
    metis_tac[mm_local_event_rep_position] >>
  `n < r` by (Cases_on `n = r` >> gvs[] >> decide_tac) >>
  irule mm_local_pending_indices_deferred_suc >>
  gvs[] >> metis_tac[]
QED

Theorem mm_local_cut_erased_write_stutter[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n ++ [n] /\
  mm_local_write_capture is H (SUC n) n = SOME (d,bs) /\
  (H (SUC n)).vs_memory = (write_memory_with_expansion d bs (H n)).vs_memory /\
  mm_local_nonmemory_frame (H (SUC n)) = mm_local_nonmemory_frame (H n) /\
  (!v. lookup_var v (H (SUC n)) = lookup_var v (H n)) ==>
  mm_local_cut is gs H (SUC n) excluded (SUC pc)
    (t with vs_inst_idx := SUC pc)
Proof
  strip_tac >>
  `mm_local_epoch_start is gs n <= n` by
    (irule mm_local_epoch_start_bound >> qexistsl [`gs`,`is`] >> simp[]) >>
  `!j. MEM j (mm_local_pending_indices is gs n) ==> j < n` by
    simp[mm_local_pending_indices_mem] >>
  `mm_local_pending (mm_local_write_capture is H (SUC n))
    (mm_local_pending_indices is gs n) (H n) t` by
    (irule mm_local_pending_cap_cong >>
     qexists `mm_local_write_capture is H n` >>
     gvs[mm_local_cut_def] >>
     rpt strip_tac >> sym_tac >> irule mm_local_write_capture_past >> simp[]) >>
  `mm_local_pending (mm_local_write_capture is H (SUC n))
    (mm_local_pending_indices is gs (SUC n)) (H (SUC n)) t` by
    (asm_rewrite_tac[] >> irule mm_local_pending_create >> metis_tac[]) >>
  gvs[mm_local_cut_def, venomStateTheory.lookup_var_def] >>
  conj_tac
  >- (qpat_x_assum `mm_local_pending _ (_ ++ [n]) (H (SUC n)) t`
        (strip_assume_tac o REWRITE_RULE [mm_local_pending_def]) >>
      simp[mm_local_pending_def] >> goal_assum (drule_at Any) >>
      irule venomWriteReplayPropsTheory.write_log_memory_cong >> simp[]) >>
  `SUC n - mm_local_epoch_start is gs n = SUC (n - mm_local_epoch_start is gs n)` by
    decide_tac >>
  simp[mm_local_epoch_start_suc, rich_listTheory.COUNT_LIST_SNOC,
    rich_listTheory.SNOC_APPEND, MAP_APPEND, FOLDL_APPEND] >>
  AP_TERM_TAC >> irule FOLDL_CONG >> simp[] >>
  rpt strip_tac >> gvs[MEM_MAP, MEM_COUNT_LIST] >>
  rename1 `q < n - mm_local_epoch_start is gs n` >>
  `q + mm_local_epoch_start is gs n < n` by decide_tac >>
  `mm_local_write_capture is H n (q + mm_local_epoch_start is gs n) =
   mm_local_write_capture is H (SUC n) (q + mm_local_epoch_start is gs n)` by
    simp[mm_local_write_capture_past] >> simp[]
QED

Theorem mm_local_write_runtime_frame:
  i.inst_opcode IN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES} /\
  step_inst fuel ctx i s = OK t ==>
  mm_local_nonmemory_frame t = mm_local_nonmemory_frame s /\
  (!v. lookup_var v t = lookup_var v s)
Proof
  simp[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >> strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke,
    venomExecSemanticsTheory.step_inst_base_opcode_eqs,
    venomExecSemanticsTheory.exec_write2_def] >>
  gvs[AllCaseEqs()] >> strip_tac >>
  gvs[venomMemPropsTheory.mstore_eq_write_mem,
    venomExecSemanticsTheory.mcopy_def,
    venomStateTheory.write_memory_with_expansion_def,
    venomStateTheory.lookup_var_def]
QED

Theorem mm_local_cut_erased_write_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  phi_prefix_length is <= n /\ n < LENGTH is /\
  MEM (EL n is).inst_id ns /\ (EL n is).inst_opcode IN {MSTORE; MCOPY} /\
  (?g. MEM g gs /\ MEM (EL n is).inst_id g.cg_inst_ids) /\
  ALOOKUP rs (EL n is).inst_id = NONE /\
  mm_local_cut is gs H n excluded pc t /\
  step_inst fuel ctx (EL n is) (H n) = OK s /\
  H (SUC n) = s with vs_inst_idx := SUC (H n).vs_inst_idx ==>
  apply_groups_inst_supply Mem2Mem ns rs es (EL n is) = ([mk_nop_from (EL n is)],es) /\
  step_inst fuel ctx (mk_nop_from (EL n is)) t = OK t /\
  mm_local_cut is gs H (SUC n) excluded (SUC pc)
    (t with vs_inst_idx := SUC pc)
Proof
  strip_tac >>
  conj_tac >- simp[apply_groups_inst_supply_def] >>
  conj_tac
  >- simp[venomInstPropsTheory.step_nop_identity, mk_nop_from_def] >>
  `mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n ++ [n]` by
    (irule mm_local_erased_write_pending_suc >>
     fs[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >> metis_tac[]) >>
  `mm_local_nonmemory_frame s = mm_local_nonmemory_frame (H n) /\
    (!v. lookup_var v s = lookup_var v (H n))` by
    (irule mm_local_write_runtime_frame >> metis_tac[pred_setTheory.IN_INSERT,
      pred_setTheory.NOT_IN_EMPTY]) >>
  `?d bs. mm_local_write_capture is H (SUC n) n = SOME (d,bs) /\
    (H (SUC n)).vs_memory = (write_memory_with_expansion d bs (H n)).vs_memory` by
    (irule mm_local_interval_runtime_capture >>
     `SUC n <= LENGTH is` by decide_tac >>
     simp[] >> metis_tac[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]) >>
  irule mm_local_cut_erased_write_stutter >>
  gvs[venomStateTheory.lookup_var_def] >> metis_tac[]
QED

Theorem mm_local_load_runtime_frame[local]:
  i.inst_opcode = MLOAD /\ step_inst fuel ctx i s = OK t ==>
  t.vs_memory = s.vs_memory /\ mm_local_nonmemory_frame t = mm_local_nonmemory_frame s
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[venomExecSemanticsTheory.step_inst_non_invoke,
    venomExecSemanticsTheory.step_inst_base_def,
    venomExecSemanticsTheory.exec_read1_def] >>
  gvs[AllCaseEqs()] >> strip_tac >>
  gvs[mm_local_nonmemory_frame_def, stateFrameTheory.state_frame_def,
    venomStateTheory.update_var_def]
QED

Theorem mm_local_cut_erased_load_excluded_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  (!v. MEM v (EL n is).inst_outputs ==> v IN excluded) /\
  phi_prefix_length is <= n /\ n < LENGTH is /\
  MEM (EL n is).inst_id ns /\ (EL n is).inst_opcode = MLOAD /\
  mm_local_cut is gs H n excluded pc t /\
  step_inst fuel ctx (EL n is) (H n) = OK s /\
  H (SUC n) = s with vs_inst_idx := SUC (H n).vs_inst_idx ==>
  apply_groups_inst_supply Mem2Mem ns rs es (EL n is) = ([mk_nop_from (EL n is)],es) /\
  step_inst fuel ctx (mk_nop_from (EL n is)) t = OK t /\
  mm_local_cut is gs H (SUC n) excluded (SUC pc)
    (t with vs_inst_idx := SUC pc)
Proof
  strip_tac >>
  conj_tac >- simp[apply_groups_inst_supply_def] >>
  conj_tac
  >- simp[venomInstPropsTheory.step_nop_identity, mk_nop_from_def] >>
  `mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n` by
    (irule mm_local_nop_pending_suc >> metis_tac[]) >>
  `s.vs_memory = (H n).vs_memory /\
    mm_local_nonmemory_frame s = mm_local_nonmemory_frame (H n)` by
    (irule mm_local_load_runtime_frame >> metis_tac[]) >>
  `!v. v NOTIN excluded ==> lookup_var v s = lookup_var v (H n)` by
    (rpt strip_tac >>
     `~MEM v (EL n is).inst_outputs` by metis_tac[] >>
     irule venomInstPropsTheory.step_preserves_non_output_vars >>
     qexistsl [`ctx`,`fuel`,`EL n is`] >> simp[venomInstTheory.is_terminator_def]) >>
  irule mm_local_cut_nop_stutter >>
  gvs[venomStateTheory.lookup_var_def]
QED

Theorem mm_local_pending_literal_load_disjoint[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  n < LENGTH is /\ (EL n is).inst_opcode = MLOAD /\
  (EL n is).inst_operands = [Lit w] /\ (EL n is).inst_outputs = [out] /\
  MEM j (mm_local_pending_indices is gs n) /\
  mm_local_write_capture is H N j = SOME (d,bs) ==>
  bs = [] \/ w2n w + 32 <= d \/ d + LENGTH bs <= w2n w
Proof
  strip_tac >>
  `mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n` by
    (irule mm_local_nop_pending_suc >> metis_tac[]) >>
  `MEM j (mm_local_pending_indices is gs (SUC n))` by metis_tac[] >>
  qabbrev_tac `ss = FOLDL (scan_inst phase_dfg Mem2Mem)
    empty_scan_state (TAKE (SUC n) is)` >>
  `?h. MEM h ss.ss_copies /\ MEM (EL j is).inst_id h.cg_inst_ids /\
    h.cg_dst <= d /\ d + LENGTH bs <= h.cg_dst + h.cg_length` by
    (irule mm_local_canonical_pending_capture_owner >>
     simp[Abbr `ss`] >> metis_tac[arithmeticTheory.LESS_EQ]) >>
  `ss = scan_load Mem2Mem
    (FOLDL (scan_inst phase_dfg Mem2Mem) empty_scan_state (TAKE n is))
    (EL n is)` by
    (simp[Abbr `ss`, rich_listTheory.TAKE_SUC_BY_TAKE, rich_listTheory.SNOC_APPEND,
      FOLDL_APPEND] >> gvs[scan_inst_def, mode_load_opcode_def]) >>
  Cases_on `bs = []` >- simp[] >>
  `0 < h.cg_length` by (Cases_on `bs` >> gvs[] >> decide_tac) >>
  `w2n w + 32 <= h.cg_dst \/ h.cg_dst + h.cg_length <= w2n w` by
    (irule mm_local_load_pending_disjoint >> metis_tac[]) >>
  simp[]
QED

(* Successful nonterminating list execution with the exec_block index update. *)
Theorem mm_local_hard_barrier_pending_empty:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  ss = FOLDL (scan_inst phase_dfg mode)
    empty_scan_state (TAKE n is) /\
  n < LENGTH is /\
  scan_inst phase_dfg mode ss (EL n is) = hard_barrier ss ==>
  mm_local_pending_indices is gs n = []
Proof
  strip_tac >>
  Cases_on `mm_local_pending_indices is gs n` >- simp[] >>
  rename1 `mm_local_pending_indices is gs n = j::js` >>
  `MEM j (mm_local_pending_indices is gs n)` by simp[] >>
  `?A. MEM A ss.ss_copies /\ MEM (EL j is).inst_id A.cg_inst_ids` by
    (drule_at (Pat `mm_local_prefix _ _ _ _ = _`) mm_local_canonical_pending_copy_owner >>
     disch_then irule >> simp[] >> qexistsl [`mode`,`n`,`phase_dfg`] >> gvs[]) >>
  qpat_x_assum `MEM j (mm_local_pending_indices _ _ _)`
    (strip_assume_tac o REWRITE_RULE [mm_local_pending_indices_mem]) >>
  `scan_inst phase_dfg mode ss (EL n is) <> hard_barrier ss` by
    (irule mm_local_indexed_future_nonbarrier >> metis_tac[]) >>
  metis_tac[]
QED

Theorem mm_local_hard_barrier_pending_next_empty:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  ss = FOLDL (scan_inst phase_dfg mode)
    empty_scan_state (TAKE n is) /\
  n < LENGTH is /\
  scan_inst phase_dfg mode ss (EL n is) = hard_barrier ss ==>
  mm_local_pending_indices is gs (SUC n) = []
Proof
  strip_tac >>
  Cases_on `mm_local_pending_indices is gs (SUC n)` >- simp[] >>
  rename1 `mm_local_pending_indices is gs (SUC n) = j::js` >>
  `MEM j (mm_local_pending_indices is gs (SUC n))` by simp[] >>
  `?A. MEM A (FOLDL (scan_inst phase_dfg mode)
    empty_scan_state (TAKE (SUC n) is)).ss_copies /\
    MEM (EL j is).inst_id A.cg_inst_ids` by
    (drule_at (Pat `mm_local_prefix _ _ _ _ = _`) mm_local_canonical_pending_copy_owner >>
     disch_then irule >> simp[] >> qexistsl [`mode`,`SUC n`,`phase_dfg`] >> gvs[]) >>
  gvs[rich_listTheory.TAKE_SUC_BY_TAKE, rich_listTheory.SNOC_APPEND,
    FOLDL_APPEND, hard_barrier_def]
QED

Theorem mm_local_cut_literal_load_read[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  n < LENGTH is /\ (EL n is).inst_opcode = MLOAD /\
  (EL n is).inst_operands = [Lit w] /\ (EL n is).inst_outputs = [out] /\
  mm_local_cut is gs H n excluded pc t ==>
  read_memory (w2n w) 32 (H n) = read_memory (w2n w) 32 t
Proof
  strip_tac >>
  `mm_local_pending (mm_local_write_capture is H n)
    (mm_local_pending_indices is gs n) (H n) t` by fs[mm_local_cut_def] >>
  qpat_x_assum `mm_local_pending _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [mm_local_pending_def]) >>
  irule venomWriteReplayPropsTheory.read_write_log_memory >> qexists `ws` >> simp[] >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >> rpt strip_tac >>
  drule_all LIST_REL_MEM_IMP_R >> strip_tac >>
  irule mm_local_pending_literal_load_disjoint >> metis_tac[]
QED

Theorem mm_local_cut_memory_state_equiv[local]:
  mm_local_cut is gs H n excluded pc t ==>
  state_equiv excluded ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t
Proof
  strip_tac >>
  gvs[mm_local_cut_def, state_equiv_frame, mm_local_nonmemory_frame_def,
    stateFrameTheory.state_frame_def, venomStateTheory.lookup_var_def,
    venomStateTheory.venom_state_component_equality]
QED

Theorem mm_local_cut_memory_independent_step[local]:
  mm_local_cut is gs H n excluded pc t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode /\
  ~is_ext_call_op i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  Eff_MEMORY NOTIN read_effects i.inst_opcode /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  step_inst fuel ctx i (H n) = OK u ==>
  ?v. step_inst fuel ctx i t = OK v /\
    state_equiv excluded
      (u with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) v
Proof
  strip_tac >>
  `state_equiv excluded
    ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t` by
    metis_tac[mm_local_cut_memory_state_equiv] >>
  `step_inst fuel ctx i ((H n) with vs_memory := t.vs_memory) =
    OK (u with vs_memory := t.vs_memory)` by
    metis_tac[passSharedFieldTheory.step_inst_mem_frame] >>
  `step_inst fuel ctx i
    ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) =
    OK (u with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>)` by
    (irule passSharedFieldTheory.step_inst_mem_frame >>
     simp[analysisSimProofsBaseTheory.step_inst_idx_indep,
       instIdxIndepTheory.exec_result_map_def]) >>
  drule_all removeUnusedProofsTheory.step_inst_result_equiv_full >>
  disch_then (qspecl_then [`fuel`,`ctx`] mp_tac) >>
  Cases_on `step_inst fuel ctx i t` >> simp[result_equiv_def]
QED

Theorem mm_local_cut_empty_state_equiv[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs n = [] ==>
  state_equiv excluded ((H n) with vs_inst_idx := pc) t
Proof
  strip_tac >>
  gvs[mm_local_cut_def, mm_local_pending_empty] >>
  gvs[state_equiv_frame, mm_local_nonmemory_frame_def,
    stateFrameTheory.state_frame_def, venomStateTheory.lookup_var_def,
    venomStateTheory.venom_state_component_equality]
QED

Theorem mm_local_cut_empty_step[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs n = [] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\
  step_inst fuel ctx i (H n) = OK u ==>
  ?v. step_inst fuel ctx i t = OK v /\
    state_equiv excluded (u with vs_inst_idx := pc) v
Proof
  strip_tac >>
  `state_equiv excluded ((H n) with vs_inst_idx := pc) t` by
    metis_tac[mm_local_cut_empty_state_equiv] >>
  `step_inst fuel ctx i ((H n) with vs_inst_idx := pc) =
    OK (u with vs_inst_idx := pc)` by
    (Cases_on `i.inst_opcode = INVOKE`
     >- simp[analysisSimProofsBaseTheory.invoke_step_inst_idx_OK_only] >>
     simp[analysisSimProofsBaseTheory.step_inst_idx_indep,
       instIdxIndepTheory.exec_result_map_def]) >>
  drule_all removeUnusedProofsTheory.step_inst_result_equiv_full >>
  disch_then (qspecl_then [`fuel`,`ctx`] mp_tac) >>
  Cases_on `step_inst fuel ctx i t` >> simp[result_equiv_def]
QED

Theorem mm_local_cut_empty_transition[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs n = [] /\
  mm_local_pending_indices is gs (SUC n) = [] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\
  step_inst fuel ctx i (H n) = OK u /\
  H (SUC n) = u with vs_inst_idx := SUC n ==>
  ?v. step_inst fuel ctx i t = OK v /\
    mm_local_cut is gs H (SUC n) excluded (SUC pc)
      (v with vs_inst_idx := SUC pc)
Proof
  strip_tac >>
  drule_all mm_local_cut_empty_step >> strip_tac >>
  qexists `v` >> simp[] >>
  `mm_local_epoch_start is gs (SUC n) = SUC n` by
    simp[mm_local_epoch_start_suc] >>
  gvs[mm_local_cut_def, mm_local_pending_empty, state_equiv_frame,
    rich_listTheory.COUNT_LIST_def,
    mm_local_nonmemory_frame_def, stateFrameTheory.state_frame_def,
    venomStateTheory.lookup_var_def, venomStateTheory.venom_state_component_equality]
QED

Theorem mm_local_cut_barrier_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\ n < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  ss = FOLDL (scan_inst phase_dfg Mem2Mem)
    empty_scan_state (TAKE n is) /\
  scan_inst phase_dfg Mem2Mem ss (EL n is) = hard_barrier ss /\
  (!v. MEM (Var v) (EL n is).inst_operands ==> v NOTIN excluded) /\
  mm_local_cut is gs H n excluded pc t /\
  ~is_terminator (EL n is).inst_opcode /\
  step_inst fuel ctx (EL n is) (H n) = OK u /\
  H (SUC n) = u with vs_inst_idx := SUC n ==>
  ?t'. mm_local_exec_prefix fuel ctx [EL n is] t t' /\
    mm_local_cut is gs H (SUC n) excluded (SUC pc) t'
Proof
  strip_tac >>
  `mm_local_pending_indices is gs n = []` by
    metis_tac[mm_local_hard_barrier_pending_empty] >>
  `mm_local_pending_indices is gs (SUC n) = []` by
    metis_tac[mm_local_hard_barrier_pending_next_empty] >>
  drule_all mm_local_cut_empty_transition >> strip_tac >>
  qexists `v with vs_inst_idx := SUC pc` >> simp[] >>
  gvs[mm_local_exec_prefix_single] >> fs[mm_local_cut_def]
QED

Theorem mm_local_mem2mem_scan_classification[local]:
  scan_inst dfg mode ss i <> hard_barrier ss ==>
  ((?w out. i.inst_opcode = (mode_load_opcode mode) /\ i.inst_operands = [Lit w] /\
       i.inst_outputs = [out]) \/
   (?dst v src. i.inst_opcode = MSTORE /\
       i.inst_operands = [Lit dst; Var v] /\
       FLOOKUP ss.ss_loads v = SOME src) \/
   (?dst src len. i.inst_opcode = (mode_copy_opcode mode) /\
       i.inst_operands = [Lit dst; Lit src; Lit len]) \/
   (i.inst_opcode NOTIN {(mode_load_opcode mode); MSTORE; (mode_copy_opcode mode)} /\ ~is_volatile_memory i))
Proof
  simp[scan_inst_def] >>
  Cases_on `i.inst_opcode = (mode_load_opcode mode)` >> simp[]
  >- (simp[scan_load_def] >> rpt BasicProvers.TOP_CASE_TAC >>
      gvs[operand_lit_val_def] >>
      rename1 `i.inst_operands = [a]` >> Cases_on `a` >>
      gvs[operand_lit_val_def]) >>
  Cases_on `i.inst_opcode = MSTORE` >> simp[]
  >- (simp[scan_store_def] >> rpt BasicProvers.TOP_CASE_TAC >>
      gvs[operand_lit_val_def, operand_var_def] >>
      rename1 `i.inst_operands = [a;b]` >>
      Cases_on `a` >> Cases_on `b` >>
      gvs[operand_lit_val_def, operand_var_def]) >>
  Cases_on `i.inst_opcode = (mode_copy_opcode mode)` >> simp[]
  >- (simp[scan_bulk_copy_def] >> rpt BasicProvers.TOP_CASE_TAC >>
      gvs[operand_lit_val_def] >>
      rename1 `i.inst_operands = [a;b;c]` >>
      map_every Cases_on [`a`,`b`,`c`] >> gvs[operand_lit_val_def]) >>
  Cases_on `is_volatile_memory i` >> simp[]
QED

Theorem mm_local_mem2mem_nonbarrier_write_owner[local]:
  bb.bb_instructions = pre ++ i::post /\
  ss = FOLDL (scan_inst dfg mode) empty_scan_state pre /\
  i.inst_opcode IN {MSTORE; (mode_copy_opcode mode)} /\
  scan_inst dfg mode ss i <> hard_barrier ss ==>
  ?g. MEM g (scan_block dfg mode bb).ss_flushed /\
      MEM i.inst_id g.cg_inst_ids
Proof
  strip_tac >>
  `(mode_load_opcode mode) <> MSTORE /\
   (mode_copy_opcode mode) <> MSTORE /\
   (mode_load_opcode mode) <> (mode_copy_opcode mode)` by
    (Cases_on `mode` >> simp[mode_load_opcode_def, mode_copy_opcode_def]) >>
  `SORTED (\a b. a.cg_dst <= b.cg_dst) ss.ss_copies` by
    (gvs[] >> irule mm_local_fold_order >> simp[empty_scan_state_def]) >>
  drule mm_local_mem2mem_scan_classification >> strip_tac >> fs[]
  >- (`?h. MEM h (scan_store dfg mode ss i).ss_copies /\
        mm_local_copy_ancestor
          <|cg_dst := w2n dst; cg_src := src; cg_length := 32;
            cg_inst_ids := [i.inst_id] ++
              (case dfg_get_def dfg v of NONE => [] | SOME li => [li.inst_id])|> h` by
        (irule mm_local_store_new_fragment >> gvs[operand_var_def, operand_lit_val_def]) >>
      `?g. MEM g (scan_block dfg mode bb).ss_flushed /\
        mm_local_copy_ancestor h g` by
        (irule mm_local_prefix_final_fragment >>
         qexistsl [`post`,`pre ++ [i]`] >>
         gvs[FOLDL_APPEND, scan_inst_def, MEM_APPEND]) >>
      gvs[mm_local_copy_ancestor_def] >> metis_tac[MEM_APPEND, MEM]) >>
  `?h. MEM h (scan_bulk_copy mode ss i).ss_copies /\
    mm_local_copy_ancestor
      <|cg_dst := w2n dst; cg_src := w2n src; cg_length := w2n len;
        cg_inst_ids := [i.inst_id]|> h` by
    (irule mm_local_bulk_new_fragment >> simp[operand_lit_val_def]) >>
  `?g. MEM g (scan_block dfg mode bb).ss_flushed /\
    mm_local_copy_ancestor h g` by
    (irule mm_local_prefix_final_fragment >>
     qexistsl [`post`,`pre ++ [i]`] >>
     gvs[FOLDL_APPEND, scan_inst_def, MEM_APPEND]) >>
  gvs[mm_local_copy_ancestor_def] >> metis_tac[]
QED

Theorem mm_local_mem2mem_ordinary_classification:
  bb.bb_instructions = pre ++ i::post /\
  ss = FOLDL (scan_inst dfg mode) empty_scan_state pre /\
  (i.inst_opcode IN {MSTORE; (mode_copy_opcode mode)} ==>
    ~(?g. MEM g (scan_block dfg mode bb).ss_flushed /\
          MEM i.inst_id g.cg_inst_ids)) ==>
  scan_inst dfg mode ss i = hard_barrier ss \/
  (?w out. i.inst_opcode = (mode_load_opcode mode) /\ i.inst_operands = [Lit w] /\
     i.inst_outputs = [out]) \/
  (i.inst_opcode NOTIN {(mode_load_opcode mode); MSTORE; (mode_copy_opcode mode)} /\ ~is_volatile_memory i)
Proof
  strip_tac >>
  Cases_on `scan_inst dfg mode ss i = hard_barrier ss` >- simp[] >>
  `i.inst_opcode NOTIN {MSTORE; (mode_copy_opcode mode)}` by
    metis_tac[mm_local_mem2mem_nonbarrier_write_owner] >>
  drule mm_local_mem2mem_scan_classification >> fs[]
QED

Theorem mm_local_nonvolatile_effects:
  ~is_volatile_memory i ==>
  i.inst_opcode <> INVOKE /\ ~is_ext_call_op i.inst_opcode /\
  i.inst_opcode NOTIN {CALLDATACOPY; DLOADBYTES} /\
  Eff_MEMORY NOTIN read_effects i.inst_opcode /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode
Proof
  Cases_on `i.inst_opcode` >>
  simp[is_volatile_memory_def, venomEffectsTheory.read_effects_def,
    venomEffectsTheory.write_effects_def, venomInstTheory.is_ext_call_op_def,
    venomEffectsTheory.all_effects_def]
QED

Theorem mm_local_nonwrite_successor:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  n < LENGTH is /\
  (EL n is).inst_opcode NOTIN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES} ==>
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n /\
  mm_local_write_capture is H (SUC n) = mm_local_write_capture is H n
Proof
  strip_tac >>
  `(EL n is).inst_opcode <> MSTORE /\ (EL n is).inst_opcode <> MCOPY /\
   (EL n is).inst_opcode <> CALLDATACOPY /\ (EL n is).inst_opcode <> DLOADBYTES` by fs[] >>
  conj_tac
  >- (`!g. MEM g gs ==> rep_of_group is g <> SOME ((EL n is).inst_id,g)` by
        (rpt strip_tac >> drule_all mm_local_canonical_rep_write >> fs[]) >>
      simp[NoAsms, mm_local_pending_indices_def, rich_listTheory.COUNT_LIST_SNOC,
        rich_listTheory.SNOC_APPEND, FILTER_APPEND] >>
      simp[] >> rewrite_tac[rich_listTheory.FILTER_EQ] >>
      qx_gen_tac `j` >> simp[MEM_COUNT_LIST] >> strip_tac >>
      eq_tac >> strip_tac >> gvs[]
      >- (qexistsl [`g`,`r`] >> simp[] >> decide_tac) >>
      `r <> n` by metis_tac[] >> qexistsl [`g`,`r`] >> simp[] >> decide_tac) >>
  rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `j` >>
  (Cases_on `j = n` >- gvs[mm_local_write_capture_def]) >>
  `j < SUC n <=> j < n` by decide_tac >> simp[mm_local_write_capture_def]
QED

Theorem mm_local_cut_memory_preserving_renew[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n /\
  mm_local_write_capture is H (SUC n) = mm_local_write_capture is H n /\
  (H (SUC n)).vs_memory = (H n).vs_memory /\
  v.vs_memory = t.vs_memory /\
  state_equiv excluded
    ((H (SUC n)) with <|vs_memory := v.vs_memory; vs_inst_idx := SUC pc|>) v ==>
  mm_local_cut is gs H (SUC n) excluded (SUC pc) v
Proof
  strip_tac >>
  `v.vs_inst_idx = SUC pc /\
   mm_local_nonmemory_frame (H (SUC n)) = mm_local_nonmemory_frame v /\
   (!x. x NOTIN excluded ==> lookup_var x (H (SUC n)) = lookup_var x v)` by
    gvs[state_equiv_frame, mm_local_nonmemory_frame_def,
      stateFrameTheory.state_frame_def, venomStateTheory.lookup_var_def,
      venomStateTheory.venom_state_component_equality] >>
  `mm_local_epoch_start is gs n <= n` by
    (irule mm_local_epoch_start_bound >> qexistsl [`gs`,`is`] >> simp[]) >>
  gvs[mm_local_cut_def] >> conj_tac
  >- (gvs[mm_local_pending_def] >> qexists `ws` >> simp[] >>
      irule venomWriteReplayPropsTheory.write_log_memory_cong >> simp[]) >>
  Cases_on `mm_local_pending_indices is gs n = []`
  >- gvs[mm_local_epoch_start_suc, mm_local_pending_empty,
       rich_listTheory.COUNT_LIST_def] >>
  `SUC n - mm_local_epoch_start is gs n = SUC (n - mm_local_epoch_start is gs n)` by
    decide_tac >>
  simp[mm_local_epoch_start_suc, rich_listTheory.COUNT_LIST_SNOC,
    rich_listTheory.SNOC_APPEND, MAP_APPEND, FOLDL_APPEND,
    mm_local_write_capture_future]
QED

Theorem mm_local_cut_nonmemory_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\ n < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  (EL n is).inst_opcode NOTIN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES} /\
  (!v. MEM (Var v) (EL n is).inst_operands ==> v NOTIN excluded) /\
  ~is_terminator (EL n is).inst_opcode /\
  ~is_ext_call_op (EL n is).inst_opcode /\ (EL n is).inst_opcode <> INVOKE /\
  Eff_MEMORY NOTIN read_effects (EL n is).inst_opcode /\
  Eff_MEMORY NOTIN write_effects (EL n is).inst_opcode /\
  mm_local_cut is gs H n excluded pc t /\
  step_inst fuel ctx (EL n is) (H n) = OK u /\
  H (SUC n) = u with vs_inst_idx := SUC n ==>
  ?t'. mm_local_exec_prefix fuel ctx [EL n is] t t' /\
    mm_local_cut is gs H (SUC n) excluded (SUC pc) t'
Proof
  strip_tac >>
  `mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n /\
   mm_local_write_capture is H (SUC n) = mm_local_write_capture is H n` by
    metis_tac[mm_local_nonwrite_successor] >>
  `?v. step_inst fuel ctx (EL n is) t = OK v /\
    state_equiv excluded
      (u with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) v` by
    (Cases_on `(EL n is).inst_opcode = ALLOCA`
     >- (`state_equiv excluded
           ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t` by
           metis_tac[mm_local_cut_memory_state_equiv] >>
         `step_inst fuel ctx (EL n is)
           ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) =
           OK (u with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>)` by
           (irule venomExecutionReplayPropsTheory.alloca_memory_frame >>
            simp[analysisSimProofsBaseTheory.step_inst_idx_indep,
              instIdxIndepTheory.exec_result_map_def]) >>
         drule_all removeUnusedProofsTheory.step_inst_result_equiv_full >>
         disch_then (qspecl_then [`fuel`,`ctx`] mp_tac) >>
         Cases_on `step_inst fuel ctx (EL n is) t` >> simp[result_equiv_def]) >>
     `~is_alloca_op (EL n is).inst_opcode` by
       (Cases_on `(EL n is).inst_opcode` >> fs[venomInstTheory.is_alloca_op_def]) >>
     metis_tac[mm_local_cut_memory_independent_step]) >>
  `u.vs_memory = (H n).vs_memory /\ v.vs_memory = t.vs_memory` by
    (Cases_on `(EL n is).inst_opcode = ALLOCA`
     >- metis_tac[venomMemPropsTheory.step_inst_alloca_preserves_memory,
          venomInstTheory.is_alloca_op_def] >>
     `~is_alloca_op (EL n is).inst_opcode` by
       (Cases_on `(EL n is).inst_opcode` >> fs[venomInstTheory.is_alloca_op_def]) >>
     metis_tac[passSharedFieldTheory.step_inst_preserves_all]) >>
  `mm_local_cut is gs H (SUC n) excluded (SUC pc)
    (v with vs_inst_idx := SUC pc)` by
    (irule mm_local_cut_memory_preserving_renew >>
     simp[] >> reverse conj_tac
     >- (qexists `t` >> gvs[]) >>
     drule execEquivProofsTheory.state_equiv_inst_idx >>
     disch_then (qspec_then `SUC pc` mp_tac) >> simp[]) >>
  qexists `v with vs_inst_idx := SUC pc` >> simp[] >>
  gvs[mm_local_exec_prefix_single] >> fs[mm_local_cut_def]
QED

Theorem mm_local_cut_literal_load_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\ n < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  (EL n is).inst_opcode = MLOAD /\ (EL n is).inst_operands = [Lit w] /\
  (EL n is).inst_outputs = [out] /\
  mm_local_cut is gs H n excluded pc t /\
  step_inst fuel ctx (EL n is) (H n) = OK u /\
  H (SUC n) = u with vs_inst_idx := SUC n ==>
  ?t'. mm_local_exec_prefix fuel ctx [EL n is] t t' /\
    mm_local_cut is gs H (SUC n) excluded (SUC pc) t'
Proof
  strip_tac >>
  `read_memory (w2n w) 32 (H n) = read_memory (w2n w) 32 t` by
    metis_tac[mm_local_cut_literal_load_read] >>
  `mload (w2n w) (H n) = mload (w2n w) t` by
    gvs[venomStateTheory.mload_def, venomStateTheory.read_memory_def] >>
  `u = update_var out (mload (w2n w) t) (H n) /\
   step_inst fuel ctx (EL n is) t = OK (update_var out (mload (w2n w) t) t)` by
    gvs[venomExecSemanticsTheory.step_inst_non_invoke,
      venomExecSemanticsTheory.step_inst_base_opcode_eqs, venomExecSemanticsTheory.exec_read1_def,
      venomStateTheory.eval_operand_def] >>
  `mm_local_pending_indices is gs (SUC n) = mm_local_pending_indices is gs n /\
   mm_local_write_capture is H (SUC n) = mm_local_write_capture is H n` by
    (irule mm_local_nonwrite_successor >> simp[] >> metis_tac[]) >>
  `state_equiv excluded
    ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t` by
    metis_tac[mm_local_cut_memory_state_equiv] >>
  drule stateEquivProofsTheory.foldl_update_var_state_equiv >>
  disch_then (qspec_then `[(out,mload (w2n w) t)]` assume_tac) >>
  qexists `update_var out (mload (w2n w) t) t with vs_inst_idx := SUC pc` >>
  conj_tac
  >- (gvs[mm_local_exec_prefix_single, venomInstTheory.is_terminator_def] >>
      fs[mm_local_cut_def]) >>
  irule mm_local_cut_memory_preserving_renew >> simp[] >>
  reverse conj_tac >- (qexists `t` >> gvs[]) >>
  gvs[state_equiv_frame, venomStateTheory.update_var_def,
    venomStateTheory.lookup_var_def, stateFrameTheory.state_frame_def,
    venomStateTheory.venom_state_component_equality]
QED

Theorem mm_local_cut_ordinary_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\ n < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  ((EL n is).inst_opcode IN {MSTORE; MCOPY} ==>
    ~(?g. MEM g gs /\ MEM (EL n is).inst_id g.cg_inst_ids)) /\
  (!v. MEM (Var v) (EL n is).inst_operands ==> v NOTIN excluded) /\
  mm_local_cut is gs H n excluded pc t /\
  ~is_terminator (EL n is).inst_opcode /\
  step_inst fuel ctx (EL n is) (H n) = OK u /\
  H (SUC n) = u with vs_inst_idx := SUC n ==>
  ?t'. mm_local_exec_prefix fuel ctx [EL n is] t t' /\
    mm_local_cut is gs H (SUC n) excluded (SUC pc) t'
Proof
  strip_tac >>
  `bb.bb_instructions = TAKE n is ++ EL n is::DROP (SUC n) is` by
    (qspec_then `n` (qspec_then `is` mp_tac) rich_listTheory.TAKE_DROP_SUC >> simp[]) >>
  `scan_inst phase_dfg Mem2Mem
      (FOLDL (scan_inst phase_dfg Mem2Mem) empty_scan_state (TAKE n is))
      (EL n is) = hard_barrier
      (FOLDL (scan_inst phase_dfg Mem2Mem) empty_scan_state (TAKE n is)) \/
   (?w out. (EL n is).inst_opcode = MLOAD /\ (EL n is).inst_operands = [Lit w] /\
       (EL n is).inst_outputs = [out]) \/
   ((EL n is).inst_opcode NOTIN {MLOAD; MSTORE; MCOPY} /\
      ~is_volatile_memory (EL n is))` by
    (mp_tac (Q.INST [`mode` |-> `Mem2Mem`,
       `dfg` |-> `phase_dfg`, `pre` |-> `TAKE n is`,
       `post` |-> `DROP (SUC n) is`, `i` |-> `EL n is`,
       `ss` |-> `FOLDL (scan_inst phase_dfg Mem2Mem)
         empty_scan_state (TAKE n is)`]
       (SPEC_ALL mm_local_mem2mem_ordinary_classification)) >>
     pure_rewrite_tac[mode_load_opcode_def, mode_copy_opcode_def] >>
     impl_tac >- metis_tac[] >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `bb.bb_instructions = _ ++ _` kall_tac >>
  pop_assum strip_assume_tac
  >- (irule mm_local_cut_barrier_transition >> metis_tac[])
  >- (irule mm_local_cut_literal_load_transition >> metis_tac[]) >>
  drule mm_local_nonvolatile_effects >> strip_tac >>
  irule mm_local_cut_nonmemory_transition >> fs[] >> metis_tac[]
QED

Theorem mm_local_cut_init:
  h = phi_prefix_length is /\
  state_equiv excluded (H h with vs_inst_idx := pc) t ==>
  mm_local_cut is gs H h excluded pc t
Proof
  strip_tac >>
  `mm_local_pending_indices is gs h = []` by
    (Cases_on `mm_local_pending_indices is gs h` >> simp[] >>
     rename1 `mm_local_pending_indices is gs h = j::js` >>
     `MEM j (mm_local_pending_indices is gs h)` by simp[] >>
     drule mm_local_pending_indices_after_phis >>
     gvs[mm_local_pending_indices_mem]) >>
  `h <= mm_local_epoch_start is gs h` by
    (gvs[] >> irule mm_local_epoch_start_after_phis >> simp[]) >>
  `mm_local_epoch_start is gs h <= h` by
    (irule mm_local_epoch_start_bound >> qexistsl [`gs`,`is`] >> simp[]) >>
  `mm_local_epoch_start is gs h = h` by decide_tac >>
  gvs[state_equiv_frame, stateFrameTheory.state_frame_def,
    venomStateTheory.venom_state_component_equality,
    mm_local_cut_def, mm_local_nonmemory_frame_def,
    stateFrameTheory.state_frame_def, mm_local_pending_empty,
    rich_listTheory.COUNT_LIST_def, venomStateTheory.lookup_var_def]
QED

Theorem mm_local_runtime_representative_operand_frame[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\ h = phi_prefix_length is /\ h <= r /\ r < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\ MEM g gs /\
  rep_of_group is g = SOME ((EL r is).inst_id,g) /\
  (!q. h <= q /\ q <= r ==> ~is_terminator (EL q is).inst_opcode /\
    ?z. step_inst fuel ctx (EL q is) (H q) = OK z /\
      H (SUC q) = z with vs_inst_idx := SUC (H q).vs_inst_idx) /\
  cap = mm_local_write_capture is H (SUC r) /\
  js = mm_local_pending_indices is gs r /\ a = mm_local_epoch_start is gs r /\
  u = FOLDL (\st q. if MEM q js then st else
    case cap q of NONE => st | SOME (d,bs) => write_memory_with_expansion d bs st)
    (H a) (MAP (\q. a+q) (COUNT_LIST (r-a))) /\
  t.vs_memory = u.vs_memory /\ mm_local_pending cap js (H r) t /\
  ALOOKUP rs (EL r is).inst_id = SOME g /\ ~MEM (EL r is).inst_id ns /\
  ((EL r is).inst_opcode = MSTORE /\ g.cg_length = 32 ==>
    !w. MEM (Var w) (EL r is).inst_operands ==>
      lookup_var w (H r) = lookup_var w t) /\
  fresh_inst_id es = (lid,es1) /\ fresh_ir_var es1 = (v,es2) /\
  (!x. x IN P ==> x <> v) /\
  g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\ g.cg_length < dimword (:256) /\
  a' = mm_local_epoch_start is gs (SUC r) ==>
  ?out es' fin.
    apply_groups_inst_supply Mem2Mem ns rs es (EL r is) = (out,es') /\
    ((?i. out = [i] /\ step_inst fuel ctx i t = OK fin) \/
     (?i j mid. out = [i;j] /\ step_inst fuel ctx i t = OK mid /\
       step_inst fuel ctx j (mid with vs_inst_idx := SUC t.vs_inst_idx) = OK fin)) /\
    (!x. x IN P ==> lookup_var x fin = lookup_var x t) /\
    mm_local_nonmemory_frame fin = mm_local_nonmemory_frame t /\
    mm_local_pending cap (mm_local_pending_indices is gs (SUC r))
      (H (SUC r)) (fin with vs_inst_idx := t.vs_inst_idx + LENGTH out) /\
    (fin with vs_inst_idx := t.vs_inst_idx + LENGTH out).vs_memory =
      (FOLDL (\st q. if MEM q (mm_local_pending_indices is gs (SUC r)) then st else
        case cap q of NONE => st | SOME (d,bs) => write_memory_with_expansion d bs st)
        (H a') (MAP (\q. a'+q) (COUNT_LIST (SUC r-a')))).vs_memory
Proof
  strip_tac >>
  `!q. h <= q /\ q < r ==> ~is_terminator (EL q is).inst_opcode /\
    ?z. step_inst fuel ctx (EL q is) (H q) = OK z /\
      H (SUC q) = z with vs_inst_idx := SUC (H q).vs_inst_idx` by
    metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `?out es' fin.
    apply_groups_inst_supply Mem2Mem ns rs es (EL r is) = (out,es') /\
    ((?i. out = [i] /\ step_inst fuel ctx i t = OK fin) \/
     (?i j mid. out = [i;j] /\ step_inst fuel ctx i t = OK mid /\
       step_inst fuel ctx j (mid with vs_inst_idx := SUC t.vs_inst_idx) = OK fin)) /\
    (!x. x IN P ==> lookup_var x fin = lookup_var x t) /\
    mm_local_nonmemory_frame fin = mm_local_nonmemory_frame t /\
    fin.vs_memory = (write_memory_with_expansion g.cg_dst
      (read_memory g.cg_src g.cg_length t) t).vs_memory` by
    (Cases_on `g.cg_length = 32`
     >- (Cases_on `(EL r is).inst_opcode = MSTORE`
         >- suspend "retained"
         >> suspend "word") >> suspend "bulk") >>
  suspend "renew"
QED

Resume mm_local_runtime_representative_operand_frame[bulk]:
  drule_all mm_local_mem2mem_bulk_runtime >>
  disch_then (qspecl_then [`t`,`es`,`fuel`,`ctx`] strip_assume_tac) >>
  qexistsl [`[out]`,`es`,`fin`] >> simp[]
QED
Resume mm_local_runtime_representative_operand_frame[word]:
  drule_all mm_local_mem2mem_word_runtime >>
  disch_then (qspecl_then [`t`,`fuel`,`ctx`] strip_assume_tac) >>
  `mm_local_nonmemory_frame fin = mm_local_nonmemory_frame t` by
    (qpat_x_assum `(_ with vs_inst_idx := SUC (SUC _)) = _`
       (mp_tac o AP_TERM ``mm_local_nonmemory_frame``) >> simp[]) >>
  qexistsl [`[load;store]`,`es2`,`fin`] >> simp[] >> metis_tac[]
QED
Resume mm_local_runtime_representative_operand_frame[retained]:
  `MEM (EL r is).inst_id g.cg_inst_ids` by metis_tac[mm_local_rep_member] >>
  `?dst w src. (EL r is).inst_operands = [Lit dst; Var w] /\
    FLOOKUP (FOLDL (scan_inst phase_dfg Mem2Mem)
      empty_scan_state (TAKE r is)).ss_loads w = SOME src` by
    (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)
       (REWRITE_RULE [mode_copy_opcode_def]
         (Q.INST [`mode` |-> `Mem2Mem`] mm_local_final_write_birth)) >>
     disch_then (qspecl_then [`phase_dfg`,`r`,`is`,`g`] mp_tac) >>
     simp[] >> impl_tac >- gvs[] >> metis_tac[]) >>
  `g.cg_dst = w2n dst /\ lookup_var w (H r) = SOME (mload g.cg_src t)` by
    (irule mm_local_runtime_representative_store_payload >> metis_tac[]) >>
  `apply_groups_inst_supply Mem2Mem ns rs es (EL r is) = ([EL r is],es)` by
    simp[apply_groups_inst_supply_def] >>
  `lookup_var w (H r) = lookup_var w t` by
    (qpat_x_assum `_ /\ _ ==> !w. _` mp_tac >> simp[]) >>
  qpat_assum `!q. h <= q /\ q <= r ==> _` (qspec_then `r` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  drule_all mm_local_mem2mem_retained_payload >>
  disch_then (qspec_then `es` strip_assume_tac) >>
  qexistsl [`[EL r is]`,`es`,`fin`] >> simp[] >> gvs[]
QED
Resume mm_local_runtime_representative_operand_frame[renew]:
  markerLib.RESUME_TAC >>
  `fin.vs_memory = (FOLDL (\st q.
    if MEM q (mm_local_pending_indices is gs (SUC r)) then st else
    case cap q of NONE => st | SOME (d,bs) => write_memory_with_expansion d bs st)
    (H a') (MAP (\q. a'+q) (COUNT_LIST (SUC r-a')))).vs_memory` by
    (irule mm_local_runtime_retained_renew >> metis_tac[]) >>
  `FILTER (\j. mm_local_rep_index is gs j <> r) js =
    mm_local_pending_indices is gs (SUC r)` by
    (`~MEM r (mm_local_pending_indices is gs (SUC r))` by
       (strip_tac >>
        qpat_x_assum `MEM r (mm_local_pending_indices _ _ _)`
          (strip_assume_tac o REWRITE_RULE [mm_local_pending_indices_mem]) >>
        rename1 `SUC r <= rr` >>
        `MEM (EL r is).inst_id g.cg_inst_ids` by metis_tac[mm_local_rep_member] >>
        `rr = r` by (irule mm_local_write_rep_unique >> metis_tac[]) >> decide_tac) >>
     `FILTER (\j. j < r) (mm_local_pending_indices is gs (SUC r)) =
       mm_local_pending_indices is gs (SUC r)` by
       (rewrite_tac[FILTER_EQ_ID, EVERY_MEM] >> qx_gen_tac `birth` >> strip_tac >>
        drule (iffLR mm_local_pending_indices_mem) >> strip_tac >>
        `birth <> r` by metis_tac[] >> simp[] >> decide_tac) >>
     `r <= LENGTH is` by decide_tac >>
     qpat_x_assum `js = _` SUBST_ALL_TAC >>
     `FILTER (\j. mm_local_rep_index is gs j <> r) (mm_local_pending_indices is gs r) =
       FILTER (\j. SUC r <= mm_local_rep_index is gs j) (mm_local_pending_indices is gs r)` suffices_by
       metis_tac[mm_local_canonical_pending_keep] >>
     rewrite_tac[rich_listTheory.FILTER_EQ] >> qx_gen_tac `x` >> strip_tac >>
     `r <= mm_local_rep_index is gs x` by
       (drule (iffLR mm_local_pending_indices_mem) >> strip_tac >>
        `x < LENGTH is` by decide_tac >>
        metis_tac[mm_local_rep_index_eq, pred_setTheory.IN_INSERT]) >> BETA_TAC >> decide_tac) >>
  `(EL r is).inst_opcode IN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES}` by
    metis_tac[mm_local_canonical_rep_write] >>
  `MEM (EL r is).inst_id g.cg_inst_ids` by metis_tac[mm_local_rep_member] >>
  `(EL r is).inst_opcode = MSTORE \/ (EL r is).inst_opcode = MCOPY` by
    (drule_at (Pat `mm_local_prefix _ _ _ _ = _`)
       (REWRITE_RULE [mode_copy_opcode_def]
         (Q.INST [`mode` |-> `Mem2Mem`] mm_local_final_write_birth)) >>
     disch_then (qspecl_then [`phase_dfg`,`r`] mp_tac) >> gvs[] >> metis_tac[]) >>
  `?d bs. cap r = SOME (d,bs) /\
    (H (SUC r)).vs_memory = (write_memory_with_expansion d bs (H r)).vs_memory` by
    (qpat_assum `!q. h <= q /\ q <= r ==> _` (qspec_then `r` mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >>
     qpat_x_assum `cap = _` SUBST_ALL_TAC >>
     irule mm_local_interval_runtime_capture >>
     `SUC r <= LENGTH is /\ r < SUC r` by decide_tac >> metis_tac[]) >>
  `mm_local_pending cap (FILTER (\j. mm_local_rep_index is gs j <> r) js)
    (H (SUC r)) fin` by
    (irule mm_local_runtime_pending_discharge >> metis_tac[]) >>
  qexistsl [`out`,`es'`,`fin`] >> simp[] >>
  gvs[mm_local_pending_def] >>
  qexists `ws'` >> simp[] >> irule venomWriteReplayPropsTheory.write_log_memory_cong >> simp[]
QED
Finalise mm_local_runtime_representative_operand_frame[local]

Theorem mm_local_cut_representative_transition[local]:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\ h = phi_prefix_length is /\ h <= r /\ r < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\ MEM g gs /\
  rep_of_group is g = SOME ((EL r is).inst_id,g) /\
  (!q. h <= q /\ q <= r ==> ~is_terminator (EL q is).inst_opcode /\
    ?z. step_inst fuel ctx (EL q is) (H q) = OK z /\
      H (SUC q) = z with vs_inst_idx := SUC (H q).vs_inst_idx) /\
  ALOOKUP rs (EL r is).inst_id = SOME g /\ ~MEM (EL r is).inst_id ns /\
  mm_local_cut is gs H r excluded pc t /\
  ((EL r is).inst_opcode = MSTORE /\ g.cg_length = 32 ==>
    !w. MEM (Var w) (EL r is).inst_operands ==>
      lookup_var w (H r) = lookup_var w t) /\
  fresh_inst_id es = (lid,es1) /\ fresh_ir_var es1 = (v,es2) /\ v IN excluded /\
  g.cg_dst < dimword (:256) /\ g.cg_src < dimword (:256) /\ g.cg_length < dimword (:256) ==>
  ?out es' fin.
    apply_groups_inst_supply Mem2Mem ns rs es (EL r is) = (out,es') /\
    ((?i. out = [i] /\ step_inst fuel ctx i t = OK fin) \/
     (?i j mid. out = [i;j] /\ step_inst fuel ctx i t = OK mid /\
       step_inst fuel ctx j (mid with vs_inst_idx := SUC t.vs_inst_idx) = OK fin)) /\
    mm_local_cut is gs H (SUC r) excluded (pc + LENGTH out)
      (fin with vs_inst_idx := pc + LENGTH out)
Proof
  strip_tac >>
  `mm_local_epoch_start is gs r <= r` by
    (irule mm_local_epoch_start_bound >> qexistsl [`gs`,`is`] >> simp[]) >>
  `mm_local_pending (mm_local_write_capture is H (SUC r))
    (mm_local_pending_indices is gs r) (H r) t` by
    (irule mm_local_pending_cap_cong >>
     qexists `mm_local_write_capture is H r` >>
     gvs[mm_local_cut_def] >> rpt strip_tac >>
     sym_tac >> irule mm_local_write_capture_past >>
     gvs[mm_local_pending_indices_mem]) >>
  `t.vs_memory =
    (FOLDL (\st q. if MEM q (mm_local_pending_indices is gs r) then st else
      case mm_local_write_capture is H (SUC r) q of NONE => st
      | SOME (d,bs) => write_memory_with_expansion d bs st)
      (H (mm_local_epoch_start is gs r))
      (MAP (\q. mm_local_epoch_start is gs r + q)
        (COUNT_LIST (r - mm_local_epoch_start is gs r)))).vs_memory` by
    (qpat_assum `mm_local_cut _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [mm_local_cut_def]) >>
     qpat_x_assum `t.vs_memory = _` (fn th => rewrite_tac[th]) >>
     AP_TERM_TAC >> irule FOLDL_CONG >> simp[] >>
     rpt strip_tac >> gvs[MEM_MAP, MEM_COUNT_LIST] >>
     rename1 `q < r - mm_local_epoch_start is gs r` >>
     `q + mm_local_epoch_start is gs r < r` by decide_tac >>
     `mm_local_write_capture is H r (q + mm_local_epoch_start is gs r) =
      mm_local_write_capture is H (SUC r) (q + mm_local_epoch_start is gs r)` by
       (irule mm_local_write_capture_past >> simp[]) >> simp[]) >>
  `(EL r is).inst_opcode = MSTORE \/ (EL r is).inst_opcode = MCOPY` by
    (`(EL r is).inst_opcode IN {MSTORE; MCOPY; CALLDATACOPY; DLOADBYTES}` by
       (irule mm_local_canonical_rep_write >> metis_tac[]) >>
     `MEM (EL r is).inst_id g.cg_inst_ids` by metis_tac[mm_local_rep_member] >>
     metis_tac[REWRITE_RULE [mode_copy_opcode_def] (Q.INST [`mode` |-> `Mem2Mem`] mm_local_final_write_birth)]) >>
  `?z. step_inst fuel ctx (EL r is) (H r) = OK z /\
    H (SUC r) = z with vs_inst_idx := SUC (H r).vs_inst_idx` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  `mm_local_nonmemory_frame (H (SUC r)) = mm_local_nonmemory_frame (H r) /\
    (!w. lookup_var w (H (SUC r)) = lookup_var w (H r))` by
    (`mm_local_nonmemory_frame z = mm_local_nonmemory_frame (H r) /\
      (!w. lookup_var w z = lookup_var w (H r))` by
       (irule mm_local_write_runtime_frame >>
        metis_tac[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]) >>
     gvs[venomStateTheory.lookup_var_def]) >>
  qabbrev_tac `cap = mm_local_write_capture is H (SUC r)` >>
  qabbrev_tac `js = mm_local_pending_indices is gs r` >>
  qabbrev_tac `a = mm_local_epoch_start is gs r` >>
  qabbrev_tac `a' = mm_local_epoch_start is gs (SUC r)` >>
  qmatch_asmsub_abbrev_tac `t.vs_memory = u.vs_memory` >>
  `!x. x IN {x | x NOTIN excluded} ==> x <> v` by simp[] >>
  rule_assum_tac (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all (Q.INST [`P` |-> `{x | x NOTIN excluded}`]
    mm_local_runtime_representative_operand_frame) >>
  strip_tac >> qexistsl [`out`,`es'`,`fin`] >>
  simp[] >>
  gvs[mm_local_cut_def, venomStateTheory.lookup_var_def] >>
  metis_tac[]
QED

Theorem mm_local_copy_rep_lookup:
  ALOOKUP (rep_map_of_groups is gs) id = SOME cg ==>
  MEM cg gs /\ rep_of_group is cg = SOME (id,cg)
Proof
  strip_tac >> drule alistTheory.ALOOKUP_MEM >>
  simp[rep_map_of_groups_def, MEM_MAP, MEM_FILTER] >>
  strip_tac >> rename1 `IS_SOME opt` >> Cases_on `opt` >> fs[] >>
  metis_tac[mm_local_rep_member]
QED

Theorem mm_local_copy_nonmember_chunk:
  rs = rep_map_of_groups is gs /\
  (!id. MEM id ns ==> ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!g. MEM g gs ==> ~MEM i.inst_id g.cg_inst_ids) /\
  apply_groups_inst_supply mode ns rs es i = (frag,es') ==>
  frag = [i]
Proof
  strip_tac >>
  `~MEM i.inst_id ns` by metis_tac[] >>
  `ALOOKUP rs i.inst_id = NONE` by
    (Cases_on `ALOOKUP rs i.inst_id` >> simp[] >>
     qpat_x_assum `rs = _` SUBST_ALL_TAC >> drule mm_local_copy_rep_lookup >> metis_tac[mm_local_rep_member]) >>
  fs[apply_groups_inst_supply_def]
QED

Theorem mm_local_copy_chunk_unchanged:
  wf_ssa fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups bb.bb_instructions gs /\
  (!id. MEM id ns ==> ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  MEM i bb.bb_instructions /\
  i.inst_opcode <> MSTORE /\ i.inst_opcode <> mode_copy_opcode mode /\
  i.inst_opcode <> mode_load_opcode mode /\
  apply_groups_inst_supply mode ns rs es i = (frag,es') ==>
  frag = [i]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!g. MEM g gs ==> ~MEM i.inst_id g.cg_inst_ids` by
    metis_tac[mm_local_prefix_nonselected_group_absent] >>
  irule mm_local_copy_nonmember_chunk >> metis_tac[]
QED

Theorem mm_local_copy_execution_chunks:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  transform_block_mode_supply phase_dfg mode sk bb = (cc,sk') /\
  deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
                 ~(?q. MEM q cc.bb_instructions /\ MEM v q.inst_outputs)} /\
  excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted} ==>
  ?ns chunk.
    cc.bb_instructions = FLAT (MAP chunk is) /\
    (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
      apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
    (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
      ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
    (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
      (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
    (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded) /\
    (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
    (!v. ~MEM v sk.irs_used_vars ==> v IN excluded)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ssa_form fn0` by fs[wf_ssa_def] >>
  drule_all mm_local_prefix_dfg_frame >> strip_tac >>
  `mm_supply_dfg_inv rest (bb.bb_instructions,phase_dfg,sk)` by
    (qpat_assum `!cc. PERM _ _` (qspec_then `bb` mp_tac) >>
     disch_then (mp_tac o MATCH_MP (Q.INST [`dfg` |-> `phase_dfg`] mm_dfg_matches_perm)) >>
     fs[mm_supply_dfg_inv_def]) >>
  `EVERY inst_wf bb.bb_instructions` by
    (`MEM bb (LUPDATE bb index fn0.fn_blocks)` by simp[MEM_LUPDATE] >>
     drule_all mm_local_prefix_inst_wf >>
     simp[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  `gs = (scan_block phase_dfg mode bb).ss_flushed /\
    rs = rep_map_of_groups bb.bb_instructions gs` by metis_tac[] >>
  drule_all mm_copy_phase_chunks >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply mode ns rs es i = (chunk i,es')` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_x_assum `rs = rep_map_of_groups bb.bb_instructions gs` kall_tac >>
     qpat_x_assum `rs = rep_map_of_groups is gs` kall_tac >>
     `MEM i bb.bb_instructions` by metis_tac[] >>
     qpat_assum `!i. MEM i bb.bb_instructions ==> _` (qspec_then `i` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     Cases_on `ALOOKUP rs i.inst_id` >> simp[]
     >- (strip_tac >> qexistsl [`sk`,`sk`] >>
         Cases_on `MEM i.inst_id ns` >>
         simp[apply_groups_inst_supply_def, ir_supply_extends_refl]) >>
     rename1 `ALOOKUP rs i.inst_id = SOME cg` >>
     Cases_on `cg.cg_length <> 32`
     >- (simp[] >> strip_tac >> qexistsl [`sk`,`sk`] >>
         simp[apply_groups_inst_supply_def, ir_supply_extends_refl]) >>
     Cases_on `mode = DloadMerge`
     >- (simp[] >> strip_tac >> qexistsl [`sk`,`sk`] >>
         simp[apply_groups_inst_supply_def, ir_supply_extends_refl]) >>
     Cases_on `i.inst_opcode = MSTORE`
     >- (simp[] >> strip_tac >> qexistsl [`sk`,`sk`] >>
         simp[apply_groups_inst_supply_def, ir_supply_extends_refl]) >>
     simp[] >> strip_tac >> qexistsl [`alloc`,`alloc2`] >>
     simp[apply_groups_inst_supply_def]) >>
  `!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids` by
    (qx_gen_tac `id` >> strip_tac >>
     qpat_assum `!id. MEM id ns ==> _` (qspec_then `id` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_assum `!i. MEM i bb.bb_instructions ==> _` (qspec_then `i` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     Cases_on `ALOOKUP rs id` >> gvs[] >> metis_tac[]) >>
  `!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_assum `!i. MEM i bb.bb_instructions ==> _` (qspec_then `i` mp_tac) >>
     impl_tac >- metis_tac[] >> asm_rewrite_tac[] >> simp[] >> metis_tac[]) >>
  qexistsl [`ns`,`chunk`] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt conj_tac
  >- (qx_gen_tac `i` >> qx_gen_tac `v` >> strip_tac >>
      qpat_assum `excluded = _` (fn th => simp_tac std_ss [th, pred_setTheory.IN_GSPEC_IFF]) >>
      disj2_tac >>
      qpat_assum `deleted = _` (fn th => simp_tac std_ss [th, pred_setTheory.IN_GSPEC_IFF]) >>
      conj_tac >- metis_tac[] >>
      spose_not_then (qx_choose_then `q` strip_assume_tac) >>
      `?j. MEM j is /\ MEM q (chunk j)` by
        (qpat_x_assum `MEM q cc.bb_instructions` mp_tac >>
         simp[MEM_FLAT, MEM_MAP, PULL_EXISTS]) >>
      qpat_assum `!i. MEM i bb.bb_instructions ==> _` (qspec_then `j` mp_tac) >>
      impl_tac >- metis_tac[] >>
      Cases_on `ALOOKUP rs j.inst_id`
      >- (qpat_assum `ALOOKUP rs j.inst_id = NONE`
            (fn th => PURE_REWRITE_TAC [th, optionTheory.option_case_def]) >>
          disch_then (assume_tac o CONJUNCT1) >>
          Cases_on `MEM j.inst_id ns` >> gvs[mk_nop_from_def] >>
          fs[mm_supply_dfg_inv_def, mm_dfg_matches_def, MEM_APPEND] >> metis_tac[]) >>
      rename1 `ALOOKUP rs j.inst_id = SOME cg` >>
      qpat_assum `ALOOKUP rs j.inst_id = SOME cg`
        (fn th => PURE_REWRITE_TAC [th, optionTheory.option_case_def]) >>
      Cases_on `cg.cg_length <> 32`
      >- (pure_asm_rewrite_tac[OR_CLAUSES, COND_CLAUSES] >> strip_tac >>
          gvs[mk_bulk_copy_inst_def]) >>
      Cases_on `mode = DloadMerge`
      >- (pure_asm_rewrite_tac[OR_CLAUSES, COND_CLAUSES] >> strip_tac >>
          gvs[mk_bulk_copy_inst_def]) >>
      pure_asm_rewrite_tac[OR_CLAUSES, COND_CLAUSES] >>
      Cases_on `j.inst_opcode = MSTORE`
      >- (pop_assum (fn th => PURE_REWRITE_TAC [th]) >> strip_tac >> gvs[] >>
          fs[mm_supply_dfg_inv_def, mm_dfg_matches_def, MEM_APPEND] >> metis_tac[]) >>
      qpat_assum `j.inst_opcode <> MSTORE`
        (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >> strip_tac >>
      gvs[mk_load_inst_def, mk_mstore_from_load_def] >>
      fs[mm_supply_dfg_inv_def, list_subset_def, EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_APPEND] >>
      metis_tac[]) >>
  rpt strip_tac
  >- (`MEM i bb.bb_instructions` by metis_tac[] >>
      `MEM i cc.bb_instructions` by
        (simp[MEM_FLAT, MEM_MAP] >> qexists_tac `[i]` >> simp[] >>
         qexists_tac `i` >> asm_rewrite_tac[]) >>
      `deleted = {v | (?q. MEM q bb.bb_instructions /\ MEM v q.inst_outputs) /\
                     ~(?q. MEM q cc.bb_instructions /\ MEM v q.inst_outputs)}` by
        metis_tac[] >>
      drule_all mm_local_copy_retained_operand >> simp[]) >>
  fs[]
QED

Theorem mm_local_copy_chunk_phi_prefix:
  wf_ssa fn0 /\ wf_function fn0 /\ ir_supply_covers_fn supply fn0 /\
  index < LENGTH fn0.fn_blocks /\ k <= 4 /\
  mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  gs = (scan_block phase_dfg mode bb).ss_flushed /\
  rs = rep_map_of_groups bb.bb_instructions gs /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\ ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply mode ns rs es i = (chunk i,es')) /\
  h = phi_prefix_length bb.bb_instructions ==>
  FLAT (MAP chunk (TAKE h bb.bb_instructions)) = TAKE h bb.bb_instructions
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mm_local_prefix_wf_id_distinct] >>
  `EVERY (\i. i.inst_opcode = PHI) (TAKE h bb.bb_instructions)` by
    simp[analysisSimProofsBaseTheory.phi_prefix_all_phi] >>
  irule mm_local_chunks_identity >> qx_gen_tac `i` >> strip_tac >>
  `MEM i bb.bb_instructions /\ i.inst_opcode = PHI` by
    (fs[EVERY_MEM] >> metis_tac[MEM_TAKE]) >>
  qpat_assum `!i. MEM i bb.bb_instructions ==> _`
    (qspec_then `i` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  irule mm_local_copy_chunk_unchanged >>
  conj_tac >- simp[] >>
  qexistsl [`bb`,`es`,`es'`,`fn0`,`gs`,`index`,`k`,`mode`,`ns`,`phase_dfg`,`rs`,`sk`,`supply`] >>
  Cases_on `mode` >> simp[mode_copy_opcode_def, mode_load_opcode_def] >> metis_tac[]
QED

Theorem mm_local_mem2mem_prefix_execution:
  !n fn0 supply index k bb sk is gs ns rs chunk excluded h H fuel ctx eom L t0.
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
    ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded) /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!v. ~MEM v sk.irs_used_vars ==> v IN excluded) /\
  h = phi_prefix_length is /\ h <= n /\ n <= LENGTH is /\
  (!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q. h <= q /\ q < n ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)) /\
  state_equiv excluded (H h with vs_inst_idx := h) t0 ==>
  ?t. mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0 t /\
    mm_local_cut is gs H n excluded (h + LENGTH (FLAT (MAP chunk
      (TAKE (n-h) (DROP h is))))) t
Proof
  completeInduct_on `n` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `n = h`
  >- (qpat_x_assum `n = h` SUBST_ALL_TAC >>
      qexists_tac `t0` >> simp[mm_local_exec_prefix_def] >>
      drule_all mm_local_cut_init >> simp[]) >>
  Cases_on `n` >- fs[] >> rename1 `SUC r <= LENGTH is` >>
  `h <= r /\ r < LENGTH is /\ r <= LENGTH is` by decide_tac >>
  `!q. h <= q /\ q < r ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q` by
    (qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> (H q).vs_inst_idx = q /\ _`
      (qspec_then `q` mp_tac) >> simp[]) >>
  `!q. h <= q /\ q < r ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)` by
    (qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> mm_mem_ok _ _ _ _ _ _`
      (qspec_then `q` mp_tac) >> simp[]) >>
  qpat_x_assum `!m. m < SUC r ==> _` (qspec_then `r` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then drule_all >> strip_tac >>
  qabbrev_tac `front = FLAT (MAP chunk (TAKE (r-h) (DROP h is)))` >>
  qabbrev_tac `frag = chunk (EL r is)` >>
  `TAKE (SUC r-h) (DROP h is) = TAKE (r-h) (DROP h is) ++ [EL r is]` by
    (`SUC r-h = SUC (r-h) /\ r-h < LENGTH (DROP h is) /\ r-h+h = r` by
       (pure_rewrite_tac[LENGTH_DROP] >> decide_tac) >>
     qpat_x_assum `h = phi_prefix_length is` kall_tac >>
     qpat_x_assum `is = bb.bb_instructions` kall_tac >>
     simp[rich_listTheory.TAKE_SUC_BY_TAKE, rich_listTheory.SNOC_APPEND,
       rich_listTheory.EL_DROP]) >>
  `t.vs_inst_idx = h + LENGTH front` by (drule mm_local_exec_prefix_cursor >> fs[state_equiv_def]) >>
  `MEM (EL r is) is /\ MEM (EL r is) bb.bb_instructions` by metis_tac[EL_MEM] >>
  `(H r).vs_inst_idx = r /\ ~is_terminator (EL r is).inst_opcode /\
    ?u. step_inst fuel ctx (EL r is) (H r) = OK u /\
      H (SUC r) = u with vs_inst_idx := SUC r` by
    (qpat_assum `!q. h <= q /\ q < SUC r ==> (H q).vs_inst_idx = q /\ _`
      (qspec_then `r` mp_tac) >> simp[]) >>
  qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `EL r is` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `Abbrev (frag = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  `?t'. mm_local_exec_prefix fuel ctx frag t t' /\
    mm_local_cut is gs H (SUC r) excluded (h + LENGTH front + LENGTH frag) t'` suffices_by
    (strip_tac >> qexists_tac `t'` >>
     qpat_assum `TAKE (SUC r-h) (DROP h is) = _` (fn th => rewrite_tac[th]) >>
     pure_rewrite_tac[MAP_APPEND, FLAT_APPEND, MAP, FLAT, APPEND_NIL] >>
     qpat_assum `Abbrev (front = _)`
       (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `Abbrev (frag = _)`
       (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     pure_rewrite_tac[LENGTH_APPEND, arithmeticTheory.ADD_ASSOC] >>
     conj_tac >- (pure_rewrite_tac[mm_local_exec_prefix_append] >> qexists_tac `t` >>
       conj_tac >> first_assum ACCEPT_TAC) >>
     first_assum ACCEPT_TAC) >>
  Cases_on `MEM (EL r is).inst_id ns`
  >- (`?cg. MEM cg gs /\ MEM (EL r is).inst_id cg.cg_inst_ids` by metis_tac[] >>
      `frag = [mk_nop_from (EL r is)]` by fs[apply_groups_inst_supply_def] >>
      `phi_prefix_length is <= r /\ H (SUC r) = u with vs_inst_idx := SUC (H r).vs_inst_idx` by
        (qpat_assum `h = phi_prefix_length is` (fn th => pure_rewrite_tac[GSYM th]) >>
         asm_rewrite_tac[]) >>
      `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
        metis_tac[mm_local_prefix_wf_id_distinct] >>
      `(EL r is).inst_opcode IN {MSTORE; MCOPY; MLOAD}` by
        (spose_not_then assume_tac >>
         `!g. MEM g gs ==> ~MEM (EL r is).inst_id g.cg_inst_ids` by
           (gvs[] >> metis_tac[mm_local_prefix_nonselected_group_absent,
             mode_copy_opcode_def, mode_load_opcode_def]) >>
         metis_tac[]) >>
      Cases_on `(EL r is).inst_opcode = MLOAD`
      >- (`!v. MEM v (EL r is).inst_outputs ==> v IN excluded` by metis_tac[] >>
          drule_all mm_local_cut_erased_load_excluded_transition >> strip_tac >>
          qexists_tac `t with vs_inst_idx := SUC (h + LENGTH front)` >>
          gvs[mm_local_exec_prefix_def, mk_nop_from_def, venomInstTheory.is_terminator_def,
              arithmeticTheory.ADD1]) >>
      `(EL r is).inst_opcode IN {MSTORE; MCOPY}` by fs[] >>
      `ALOOKUP rs (EL r is).inst_id = NONE` by metis_tac[] >>
      mp_tac (Q.INST [`n` |-> `r`, `s` |-> `u`, `pc` |-> `h + LENGTH (front:instruction list)`,
        `es` |-> `es`, `ns` |-> `ns`, `rs` |-> `rs`]
        mm_local_cut_erased_write_transition) >>
      impl_tac >- (asm_rewrite_tac[] >> qexists_tac `cg` >> gvs[]) >>
      strip_tac >>
      qexists_tac `t with vs_inst_idx := SUC (h + LENGTH front)` >>
      gvs[mm_local_exec_prefix_def, mk_nop_from_def, venomInstTheory.is_terminator_def,
          arithmeticTheory.ADD1]) >>
  Cases_on `ALOOKUP rs (EL r is).inst_id`
  >- (`frag = [EL r is]` by fs[apply_groups_inst_supply_def] >>
      `((EL r is).inst_opcode IN {MSTORE; MCOPY} ==>
        ~(?g. MEM g gs /\ MEM (EL r is).inst_id g.cg_inst_ids))` by
        (strip_tac >> strip_tac >>
         `inst_wf (EL r is)` by
           (drule_all mm_local_prefix_inst_wf >> simp[fn_inst_wf_def, EVERY_MEM] >>
            `MEM bb (LUPDATE bb index fn0.fn_blocks)` by simp[MEM_LUPDATE] >>
            metis_tac[]) >>
         `(EL r is).inst_outputs = []` by
           (qpat_x_assum `inst_wf (EL r is)` mp_tac >>
            qpat_x_assum `is = bb.bb_instructions` kall_tac >>
            qpat_x_assum `(EL r is).inst_opcode IN {MSTORE; MCOPY}` mp_tac >>
            simp[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
            strip_tac >> asm_rewrite_tac[inst_wf_def] >> simp[]) >>
         metis_tac[]) >>
      `!v. MEM (Var v) (EL r is).inst_operands ==> v NOTIN excluded` by
        (qpat_x_assum `Abbrev (frag = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         metis_tac[]) >>
      drule_all mm_local_cut_ordinary_transition >> strip_tac >>
      qexists_tac `t'` >> gvs[arithmeticTheory.ADD1]) >>
  rename1 `ALOOKUP rs (EL r is).inst_id = SOME cg` >>
  `MEM cg gs /\ rep_of_group is cg = SOME ((EL r is).inst_id,cg)` by
    (qpat_assum `rs = _` (fn th => fs[th]) >>
     drule mm_local_copy_rep_lookup >> simp[]) >>
  `!q. h <= q /\ q <= r ==> ~is_terminator (EL q is).inst_opcode /\
    ?z. step_inst fuel ctx (EL q is) (H q) = OK z /\
      H (SUC q) = z with vs_inst_idx := SUC (H q).vs_inst_idx` by
    (qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. h <= q /\ q < SUC r ==> (H q).vs_inst_idx = q /\ _`
      (qspec_then `q` mp_tac) >>
     impl_tac >- decide_tac >>
     strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
     rename1 `step_inst fuel ctx (EL q is) (H q) = OK sq` >>
     qexists_tac `sq` >> asm_rewrite_tac[]) >>
  `((EL r is).inst_opcode = MSTORE /\ cg.cg_length = 32 ==>
    !w. MEM (Var w) (EL r is).inst_operands ==>
      lookup_var w (H r) = lookup_var w t)` by
    (rpt strip_tac >> `frag = [EL r is]` by fs[apply_groups_inst_supply_def] >>
     `w NOTIN excluded` by
       (qpat_x_assum `Abbrev (frag = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        metis_tac[]) >>
     fs[mm_local_cut_def]) >>
  Cases_on `fresh_inst_id es` >> rename1 `fresh_inst_id es = (lid,es1)` >>
  Cases_on `fresh_ir_var es1` >> rename1 `fresh_ir_var es1 = (v,es2)` >>
  `v IN excluded` by
    (qpat_assum `!v. ~MEM v sk.irs_used_vars ==> v IN excluded` irule >>
     `ir_supply_extends sk es1` by
       (drule fresh_inst_id_ir_supply_extends >>
        metis_tac[ir_supply_extends_trans]) >>
     drule (CONJUNCT1 (UNDISCH irSupplyTheory.fresh_ir_var_contract) |> DISCH_ALL) >>
     qpat_x_assum `ir_supply_extends sk es1` mp_tac >>
     simp[ir_supply_extends_def, list_subset_def, EVERY_MEM] >>
     metis_tac[]) >>
  `cg.cg_dst < dimword (:256) /\ cg.cg_src < dimword (:256) /\
    cg.cg_length < dimword (:256)` by
    (irule mm_local_representative_finite_bounds >> metis_tac[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) frag` by
    (qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = (frag,es')` mp_tac >>
     pure_asm_rewrite_tac[apply_groups_inst_supply_def] >>
     Cases_on `cg.cg_length = 32` >>
     Cases_on `(EL r is).inst_opcode = MSTORE` >>
     pure_asm_rewrite_tac[] >>
     simp[mk_bulk_copy_inst_def, mk_load_inst_def, mk_mstore_from_load_def,
       mode_copy_opcode_def, mode_load_opcode_def] >>
     strip_tac >> gvs[venomInstTheory.is_terminator_def]) >>
  drule_all mm_local_cut_representative_transition >> strip_tac >>
  gvs[] >>
  qmatch_asmsub_abbrev_tac `mm_local_cut _ _ _ (SUC r) _ _ done` >>
  qexists_tac `done` >> simp[] >>
  simp[mm_local_exec_prefix_def, Abbr `done`, arithmeticTheory.ADD1] >>
  qexists_tac `fin` >> gvs[arithmeticTheory.ADD1]
QED

Theorem mm_local_mem2mem_terminal_cut[local]:
  n < LENGTH is /\ SUC n = LENGTH is /\
  (!g. MEM g gs ==> ~MEM (EL n is).inst_id g.cg_inst_ids) ==>
  mm_local_pending_indices is gs n = []
Proof
  strip_tac >>
  `!j. ~MEM j (mm_local_pending_indices is gs n)` suffices_by
    (Cases_on `mm_local_pending_indices is gs n` >> simp[] >> metis_tac[]) >>
  qx_gen_tac `j` >> rewrite_tac[mm_local_pending_indices_mem] >> strip_tac >>
  `r = n` by decide_tac >> metis_tac[mm_local_rep_member]
QED

Theorem mm_local_cut_empty_non_ok[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs n = [] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\
  ~(?u. step_inst fuel ctx i (H n) = OK u) ==>
  lift_result (\_ _. F) (execution_equiv excluded) revert_equiv
    (step_inst fuel ctx i (H n)) (step_inst fuel ctx i t)
Proof
  strip_tac >> irule venomExecutionReplayPropsTheory.state_non_ok >>
  metis_tac[mm_local_cut_empty_state_equiv]
QED

Theorem mm_local_cut_noninvoke_abort[local]:
  mm_local_cut is gs H n excluded pc t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
  step_inst fuel ctx i (H n) = Abort a u ==>
  ?v. step_inst fuel ctx i t = Abort a v /\ revert_equiv u v
Proof
  strip_tac >>
  `state_equiv excluded
    ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t` by
    metis_tac[mm_local_cut_memory_state_equiv] >>
  drule_all venomExecutionReplayPropsTheory.state_noninvoke_abort >> simp[]
QED

Triviality mm_local_cut_retained_events:
  mm_local_cut is gs H n excluded pc t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (i.inst_opcode = INVOKE ==> mm_local_pending_indices is gs n = []) ==>
  gas_events_step fuel ctx owner i (H n) =
  gas_events_step fuel ctx owner i t
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[gasEventsTheory.gas_events_step_def] >>
  `state_equiv excluded ((H n) with vs_inst_idx := pc) t` by
    metis_tac[mm_local_cut_empty_state_equiv] >>
  Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >>
  `eval_operands x1 ((H n) with vs_inst_idx := pc) = eval_operands x1 t` by
    (irule stateEquivProofsTheory.eval_operands_state_equiv >>
     qexists_tac `excluded` >> gvs[venomExecSemanticsTheory.decode_invoke_def, AllCaseEqs()]) >>
  `!f args. setup_callee f args ((H n) with vs_inst_idx := pc) =
            setup_callee f args t` by
    metis_tac[stateEquivProofsTheory.setup_callee_state_equiv] >>
  fs[instIdxIndepTheory.eval_ops_inst_idx, venomExecSemanticsTheory.setup_callee_def] >>
  simp[venomExecSemanticsTheory.setup_callee_def, AllCaseEqs()]
QED

Theorem mm_local_cut_nonterminator_stop[local]:
  mm_local_cut is gs H n excluded pc t /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  ~is_terminator i.inst_opcode /\
  (i.inst_opcode = INVOKE ==> mm_local_pending_indices is gs n = []) /\
  ~(?u. step_inst fuel ctx i (H n) = OK u) ==>
  lift_result (\_ _. F) (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (step_inst fuel ctx i (H n)) (step_inst fuel ctx i t) /\
  gas_events_step fuel ctx owner i (H n) = gas_events_step fuel ctx owner i t
Proof
  strip_tac >> reverse conj_tac
  >- metis_tac[mm_local_cut_retained_events] >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (`state_equiv excluded ((H n) with vs_inst_idx := pc) t` by
        metis_tac[mm_local_cut_empty_state_equiv] >>
      `result_equiv excluded (step_inst fuel ctx i ((H n) with vs_inst_idx := pc))
                             (step_inst fuel ctx i t)` by
        (irule removeUnusedProofsTheory.step_inst_result_equiv_full >> simp[]) >>
      Cases_on `step_inst fuel ctx i (H n)` >>
      Cases_on `step_inst fuel ctx i t` >>
      gvs[analysisSimProofsBaseTheory.invoke_step_inst_idx_OK_only,
          result_equiv_def, lift_result_def, execution_equiv_def,
          stateFrameTheory.execution_frame_def]) >>
  Cases_on `step_inst fuel ctx i (H n)` >> gvs[lift_result_def]
  >- (drule opcodeClassTheory.step_inst_halt_opcodes >> strip_tac >>
      gvs[venomInstTheory.is_terminator_def])
  >- (drule_all mm_local_cut_noninvoke_abort >> strip_tac >>
      `state_equiv excluded
        ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t` by
        metis_tac[mm_local_cut_memory_state_equiv] >>
      gvs[venomExecSemanticsTheory.step_inst_non_invoke, lift_result_def,
          revert_equiv_def] >>
      drule_all passSharedFrameTheory.step_inst_base_abort_requests >>
      fs[state_equiv_def, execution_equiv_def, stateFrameTheory.execution_frame_def] >>
      metis_tac[passSharedFrameTheory.step_inst_base_abort_requests])
  >- (gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
      drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >>
      gvs[venomInstTheory.is_terminator_def]) >>
  `state_equiv excluded ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) t` by
    metis_tac[mm_local_cut_memory_state_equiv] >>
  `?err. step_inst fuel ctx i ((H n) with vs_memory := t.vs_memory) = Error err` by
    (Cases_on `~is_alloca_op i.inst_opcode /\ ~is_ext_call_op i.inst_opcode /\
                Eff_MEMORY NOTIN read_effects i.inst_opcode /\
                Eff_MEMORY NOTIN write_effects i.inst_opcode`
     >- metis_tac[passSharedFieldTheory.step_inst_mem_error_frame] >>
     gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
     rename1 `step_inst_base i (H n) = Error err` >> qexists_tac `err` >>
     `!ops. eval_operands ops (H n with vs_memory := t.vs_memory) =
            eval_operands ops (H n)` by
       (Induct >> simp[venomStateTheory.eval_operands_def,
         venomMemPropsTheory.eval_operand_with_memory]) >>
     Cases_on `i.inst_opcode` >>
     gvs[venomInstTheory.is_terminator_def, venomInstTheory.is_alloca_op_def,
         venomInstTheory.is_ext_call_op_def, venomEffectsTheory.read_effects_def,
         venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def,
         venomEffectsTheory.empty_effects_def] >>
     stepInstBaseLib.with_opcode_clause gvs >>
     gvs[venomExecSemanticsTheory.exec_pure1_def, venomExecSemanticsTheory.exec_pure2_def,
         venomExecSemanticsTheory.exec_pure3_def, venomExecSemanticsTheory.exec_read0_def,
         venomExecSemanticsTheory.exec_gas_def, venomExecSemanticsTheory.exec_read1_def,
         venomExecSemanticsTheory.exec_write2_def, venomExecSemanticsTheory.exec_alloca_def,
         venomExecSemanticsTheory.exec_ext_call_def, venomExecSemanticsTheory.exec_delegatecall_def,
         venomExecSemanticsTheory.exec_create_def, venomMemPropsTheory.eval_operand_with_memory] >>
     qpat_x_assum `_ = Error _` mp_tac
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]
     >- simp[AllCaseEqs()]) >>
  `result_equiv excluded
    (step_inst fuel ctx i ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>))
    (step_inst fuel ctx i t)` by
    (irule removeUnusedProofsTheory.step_inst_result_equiv_full >> simp[]) >>
  `step_inst fuel ctx i ((H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|>) =
    Error err` by
    (`(H n) with <|vs_memory := t.vs_memory; vs_inst_idx := pc|> =
      ((H n) with vs_memory := t.vs_memory) with vs_inst_idx := pc` by
       simp[venomStateTheory.venom_state_component_equality] >>
     pop_assum (fn th => pure_rewrite_tac[th]) >>
     simp[analysisSimProofsBaseTheory.step_inst_idx_indep,
      instIdxIndepTheory.exec_result_map_def]) >>
  Cases_on `step_inst fuel ctx i t` >> gvs[result_equiv_def, lift_result_def]
QED

Triviality mm_local_mem2mem_prefix_event_steps:
  !n fn0 supply index k bb sk is gs ns rs chunk excluded h H fuel ctx eom L t0 owner.
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
    ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded) /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!v. ~MEM v sk.irs_used_vars ==> v IN excluded) /\
  h = phi_prefix_length is /\ h <= n /\ n <= LENGTH is /\
  (!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) /\
  (!q. h <= q /\ q < n ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)) /\
  state_equiv excluded (H h with vs_inst_idx := h) t0 ==>
  !q. h <= q /\ q < n ==>
    ?w. mm_local_exec_prefix fuel ctx
          (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 w /\
      (((EL q is).inst_opcode <> GAS /\ (EL q is).inst_opcode <> INVOKE /\
        EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE)
          (chunk (EL q is))) \/
       (chunk (EL q is) = [EL q is] /\
        gas_events_step fuel ctx owner (EL q is) (H q) =
        gas_events_step fuel ctx owner (EL q is) w))
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mm_local_prefix_wf_id_distinct] >>
  `!i. MEM i is ==>
    if i.inst_opcode = GAS \/ i.inst_opcode = INVOKE then chunk i = [i]
    else EVERY (\j. j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE) (chunk i)` by
    (rpt strip_tac >>
     qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `i` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     Cases_on `i.inst_opcode = GAS \/ i.inst_opcode = INVOKE` >> simp[]
     >- (`!g. MEM g gs ==> ~MEM i.inst_id g.cg_inst_ids` by
           (`i.inst_opcode <> MSTORE /\ i.inst_opcode <> mode_copy_opcode Mem2Mem /\
             i.inst_opcode <> mode_load_opcode Mem2Mem` by gvs[mode_copy_opcode_def, mode_load_opcode_def] >>
            metis_tac[mm_local_prefix_nonselected_group_absent]) >>
         irule mm_local_copy_nonmember_chunk >> metis_tac[]) >>
     qpat_x_assum `apply_groups_inst_supply _ _ _ _ _ = _` mp_tac >>
     simp[apply_groups_inst_supply_def, AllCaseEqs()] >>
     rpt strip_tac >> qpat_x_assum `_ = chunk i` (fn th => rewrite_tac[GSYM th]) >>
     gvs[mk_nop_from_def, mk_bulk_copy_inst_def, mk_load_inst_def,
       mk_mstore_from_load_def, mode_copy_opcode_def, mode_load_opcode_def]) >>
  gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`q`,`fn0`,`supply`,`index`,`k`,`bb`,`sk`,`is`,`gs`,
    `ns`,`rs`,`chunk`,`excluded`,`h`,`H`,`fuel`,`ctx`,`eom`,`L`,`t0`]
      mm_local_mem2mem_prefix_execution) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac
    >- (qpat_assum `is = bb.bb_instructions` (fn th => rewrite_tac[GSYM th]) >> decide_tac)
    >- (qx_gen_tac `r` >> strip_tac >>
        qpat_assum `!q. h <= q /\ q < n ==> (H q).vs_inst_idx = q /\ _`
          (qspec_then `r` mp_tac) >> impl_tac >- (asm_rewrite_tac[] >> decide_tac) >> asm_rewrite_tac[])
    >- (qx_gen_tac `r` >> strip_tac >>
        qpat_assum `!q. h <= q /\ q < n ==> mm_mem_ok _ _ _ _ _ _`
          (qspec_then `r` mp_tac) >> impl_tac >- (asm_rewrite_tac[] >> decide_tac) >> asm_rewrite_tac[])) >>
  strip_tac >> qexists_tac `t` >> simp[] >>
  `MEM (EL q is) is` by metis_tac[EL_MEM, arithmeticTheory.LESS_LESS_EQ_TRANS] >>
  qpat_assum `!i. MEM i is ==> if _ then _ else _`
    (qspec_then `EL q is` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then assume_tac >>
  qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac[GSYM th]) >>
  Cases_on `(EL q is).inst_opcode = GAS \/ (EL q is).inst_opcode = INVOKE` >> fs[] >>
  `(EL q is).inst_opcode = INVOKE ==> mm_local_pending_indices is gs q = []` by
    (strip_tac >> irule mm_local_hard_barrier_pending_empty >>
     conj_tac >- metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS] >>
     qexistsl [`bb`,`fn0`,`index`,`k`,`Mem2Mem`,`phase_dfg`,`sk`,
       `FOLDL (scan_inst phase_dfg Mem2Mem) empty_scan_state (TAKE q is)`,`supply`] >>
     simp[scan_inst_def, mode_copy_opcode_def, mode_load_opcode_def,
       is_volatile_memory_def, venomEffectsTheory.read_effects_def,
       venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def] >>
     metis_tac[]) >>
  metis_tac[mm_local_cut_retained_events]
QED

Triviality mm_local_mem2mem_stopping_prefix_events:
  h <= n /\ n <= LENGTH is /\
  H h = s /\ s.vs_inst_idx = h /\ t0.vs_inst_idx = h /\
  (H n).vs_inst_idx = n /\
  t.vs_inst_idx = h + LENGTH (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) /\
  (!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q) /\
  mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0 t /\
  (!q. h <= q /\ q < n ==>
    ?w. mm_local_exec_prefix fuel ctx (FLAT (MAP chunk (TAKE (q-h) (DROP h is)))) t0 w /\
      (((EL q is).inst_opcode <> GAS /\ (EL q is).inst_opcode <> INVOKE /\
        EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) (chunk (EL q is))) \/
       (chunk (EL q is) = [EL q is] /\
        gas_events_step fuel ctx owner (EL q is) (H q) =
        gas_events_step fuel ctx owner (EL q is) w))) ==>
  gas_events_block fuel ctx owner (bb with bb_instructions := TAKE n is) s =
  gas_events_block fuel ctx owner (bb with bb_instructions := TAKE h is ++ FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`TAKE (n-h) (DROP h is)`,`\j. H (h+j)`,`bb with bb_instructions := TAKE n is`,
    `bb with bb_instructions := TAKE h is ++ FLAT (MAP chunk (TAKE (n-h) (DROP h is)))`,`t0`,`t`]
    (Q.INST [`rest` |-> `[]:instruction list`,`rest'` |-> `[]:instruction list`,`owner` |-> `owner`]
      venomExecutionReplayPropsTheory.mm_local_chunk_prefix_events)) >>
  simp[NoAsms, DROP_TAKE, DROP_APPEND1, LENGTH_TAKE, LENGTH_DROP] >>
  `h <= LENGTH is /\ n-h <= LENGTH is-h` by decide_tac >>
  `LENGTH (TAKE h is) = h /\ LENGTH (TAKE (n-h) (DROP h is)) = n-h` by
    simp[LENGTH_TAKE, LENGTH_DROP] >>
  qpat_assum `H h = s` (fn th => pure_rewrite_tac[th]) >>
  simp[DROP_APPEND, DROP_TAKE, LENGTH_TAKE, LENGTH_DROP] >> impl_tac >>
  rpt conj_tac
  >- (gen_tac >> strip_tac >> qpat_assum `!q. h <= q /\ q < n ==> (H q).vs_inst_idx = q /\ _`
        (qspec_then `h+j` mp_tac) >> impl_tac >- decide_tac >> strip_tac >>
      simp[EL_TAKE, EL_DROP, LENGTH_DROP, arithmeticTheory.ADD_SUC] >> metis_tac[arithmeticTheory.ADD_SUC])
  >- (gen_tac >> strip_tac >> qpat_assum `!q. h <= q /\ q < n ==> ?w. _`
        (qspec_then `h+j` mp_tac) >> impl_tac >- decide_tac >> strip_tac >>
      `MIN j (n-h) = j` by simp[arithmeticTheory.MIN_DEF] >>
      qexists_tac `w` >> gvs[EL_TAKE, EL_DROP, TAKE_TAKE_MIN, LENGTH_DROP])
  >- (simp[Once gasEventsTheory.gas_events_block_def, venomInstTheory.get_instruction_def] >>
      simp[Once gasEventsTheory.gas_events_block_def, venomInstTheory.get_instruction_def]) >>
  simp[]
QED

Theorem mm_source_history_occ_prefix:
  wf_function fn /\
  is = bb.bb_instructions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  h <= n /\ n < LENGTH is /\ H h = s /\
  (!q. h <= q /\ q <= n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label) /\
  (!q. h <= q /\ q < n ==>
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
  le_occ_prefix ctx fn root es (EL h is) s ==>
  ?es'. le_occ_prefix ctx fn root es' (EL n is) (H n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s.vs_current_bb = bb.bb_label` by
    metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  `!q. h <= q /\ q <= n ==>
    ?es. le_occ_prefix ctx fn root es (EL q is) (H q)` by
    (Induct >- (strip_tac >> `h = 0` by decide_tac >> metis_tac[]) >>
     strip_tac >> Cases_on `SUC q = h` >- metis_tac[] >>
     `h <= q /\ q <= n /\ q < n` by decide_tac >>
     `?es. le_occ_prefix ctx fn root es (EL q is) (H q)` by metis_tac[] >>
     pop_assum strip_assume_tac >>
     `?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
          H (SUC q) = u with vs_inst_idx := SUC q /\
          ~is_terminator (EL q is).inst_opcode` by metis_tac[] >>
     pop_assum strip_assume_tac >>
     rename1 `le_occ_prefix ctx fn root pre (EL q is) (H q)` >>
     qexists_tac `pre ++ [StepOcc bb q fuel (H q) u]` >>
     `(H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
      (H (SUC q)).vs_current_bb = bb.bb_label` by metis_tac[arithmeticTheory.LESS_EQ_SUC_REFL, arithmeticTheory.LESS_EQ_TRANS] >>
     `MEM bb fn.fn_blocks /\ lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
       metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
     `q < LENGTH is /\ SUC q < LENGTH is` by decide_tac >>
     `u.vs_current_bb = bb.bb_label` by
       (qpat_assum `H (SUC q) = _` (fn th =>
          qpat_x_assum `(H (SUC q)).vs_current_bb = _` (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
     `active_inst fn (EL (SUC q) is) (u with vs_inst_idx := SUC q)` by
       (pure_rewrite_tac[contextCodegenRelTheory.active_inst_def] >>
        qexists_tac `bb` >> gvs[]) >>
     mp_tac (Q.SPECL [`ctx`,`fn`,`root`,`pre`,`EL q is`,`(H:num -> venom_state) q`,`bb`,`fuel`,`u`,`EL (SUC q) is`]
       (cj 2 loadElimOccurrenceTheory.le_occ_prefix_rules)) >>
     qpat_assum `H (SUC q) = _` (fn th => rewrite_tac [GSYM th]) >>
     gvs[]) >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Theorem mm_local_mem2mem_stopping_cut:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
    ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded) /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!v. ~MEM v sk.irs_used_vars ==> v IN excluded) /\
  h = phi_prefix_length is /\ s.vs_inst_idx = h /\
  s.vs_current_bb = bb.bb_label /\ state_equiv excluded s t0 /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_block [] d fuel ctx fn bb s) /\
  (~(?err. exec_block fuel ctx bb s = Error err) \/
   (wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    lookup_block (s).vs_current_bb fn.fn_blocks = SOME bb /\
    (?entry es. fn_entry_state fn entry /\
      le_occ_prefix ctx fn entry es (EL h is) s))) ==>
  ?n H out t. h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==>
      (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
      mm_mem_ok L eom ctx fn (EL q is) (H q)) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (is_terminator (EL n is).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [EL n is] (H n) /\
    out = FLAT (MAP chunk (TAKE (n-h) (DROP h is))) /\
    mm_local_exec_prefix fuel ctx out t0 t /\
    mm_local_cut is gs H n excluded (h + LENGTH out) t /\
    t.vs_inst_idx = h + LENGTH out /\
    chunk (EL n is) = [EL n is] /\
    ((?err. exec_block fuel ctx bb s = Error err) ==>
      (?entry es. fn_entry_state fn entry /\
      le_occ_prefix ctx fn entry es (EL n is) (H n))) /\
    gas_events_block fuel ctx fn.fn_name (bb with bb_instructions := TAKE n is) s =
    gas_events_block fuel ctx fn.fn_name (bb with bb_instructions := TAKE h is ++ out) t0
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `bb_well_formed bb` by
    metis_tac[mm_local_prefix_wf_last, venomWfTheory.wf_ssa_def] >>
  `h <= PRE (LENGTH is) /\ PRE (LENGTH is) < LENGTH is /\
    is_terminator (EL (PRE (LENGTH is)) is).inst_opcode` by
    (drule venomExecProofsTheory.phi_prefix_length_lt_wf >>
     gvs[venomWfTheory.bb_well_formed_def] >>
     Cases_on `bb.bb_instructions` >> gvs[LAST_EL]) >>
  Q.SUBGOAL_THEN `?n H. h <= n /\ n < LENGTH is /\ H h = s /\
    (!q. h <= q /\ q <= n ==> (H q).vs_inst_idx = q) /\
    (!q. h <= q /\ q < n ==>
      ~is_terminator (EL q is).inst_opcode /\
      ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
        H (SUC q) = u with vs_inst_idx := SUC q) /\
    (!q. h <= q /\ q <= n ==> mm_mem_ok L eom ctx fn (EL q is) (H q)) /\
    (is_terminator (EL n is).inst_opcode \/
      ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) /\
    exec_block fuel ctx bb s = dft_exec_suffix fuel ctx [EL n is] (H n)`
    (qx_choose_then `n` (qx_choose_then `H` (map_every assume_tac o CONJUNCTS)))
  >- (qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac[th]) >>
     irule venomExecutionReplayPropsTheory.source_stopping_history >>
     metis_tac[venomExecProofsTheory.phi_prefix_length_le]) >>
  `!q. h <= q /\ q <= n ==> (H q).vs_current_bb = bb.bb_label` by
    metis_tac[venomExecutionReplayPropsTheory.source_history_label] >>
  `(?err. exec_block fuel ctx bb s = Error err) ==>
      (?entry es. fn_entry_state fn entry /\
        le_occ_prefix ctx fn entry es (EL n is) (H n))` by
    (strip_tac >>
     qpat_x_assum `~(?err. exec_block _ _ _ _ = Error err) \/ _` strip_assume_tac
     >- metis_tac[] >>
     metis_tac[mm_source_history_occ_prefix]) >>
  `(?err. exec_block fuel ctx bb s = Error err) ==>
      !v. (EL n is).inst_opcode <> PHI /\
        MEM (Var v) (EL n is).inst_operands ==> ?w. lookup_var v (H n) = SOME w` by
    (strip_tac >> qpat_x_assum `~(?err. exec_block _ _ _ _ = Error err) \/ _` strip_assume_tac
     >- metis_tac[] >>
     qpat_x_assum `(?err. exec_block _ _ _ _ = Error err) ==> _` mp_tac >>
     impl_tac >- metis_tac[] >> strip_tac >> rpt strip_tac >>
     `(H n).vs_current_bb = bb.bb_label` by
       (qpat_assum `!q. h <= q /\ q <= n ==> (H q).vs_current_bb = _`
          (qspec_then `n` mp_tac) >> simp[]) >>
     `lookup_block (H n).vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
     `def_available_at fn bb (SOME (EL n is)) v` by
       (imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
        fs[venomWfTheory.wf_ssa_def, venomWfTheory.def_dominates_uses_def] >>
        metis_tac[EL_MEM]) >>
     irule loadElimSitesTheory.le_occ_available_value >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) /\
    MEM (EL n is) bb.bb_instructions /\ MEM (EL n is) is` by
    metis_tac[mm_local_prefix_wf_id_distinct, EL_MEM] >>
  `!g. MEM g gs ==> ~MEM (EL n is).inst_id g.cg_inst_ids` by
    (rpt strip_tac >>
     `EVERY (\i. MEM i (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)))
        bb.bb_instructions` by simp[mmLocalPrefixTheory.mm_local_prefix_inst_members] >>
     `MEM g (scan_block phase_dfg Mem2Mem bb).ss_flushed` by metis_tac[] >>
     drule_all mm_local_prefix_group_roles_elim >> strip_tac
     >- (`st = EL n is` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
         `(EL n is).inst_opcode = MSTORE /\ (EL n is).inst_operands = [Lit dst; Var v]` by metis_tac[] >>
         `?w. lookup_var v (H n) = SOME w` by
           (Cases_on `lookup_var v (H n)` >> simp[] >>
            `step_inst fuel ctx (EL n is) (H n) = Error "undefined operand"` by
              (gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
               stepInstBaseLib.with_opcode_clause gvs >>
               gvs[venomExecSemanticsTheory.exec_write2_def, venomStateTheory.eval_operand_def]) >>
            `?err. exec_block fuel ctx bb s = Error err` by
              (qexists_tac `"undefined operand"` >> gvs[dft_exec_suffix_def]) >>
            qpat_x_assum `(?err. exec_block _ _ _ _ = Error err) ==> !v. _` mp_tac >>
            gvs[dft_exec_suffix_def, venomInstTheory.is_terminator_def]) >>
         gvs[venomInstTheory.is_terminator_def, venomExecSemanticsTheory.step_inst_non_invoke] >>
         stepInstBaseLib.with_opcode_clause gvs >>
         gvs[venomExecSemanticsTheory.exec_write2_def, venomStateTheory.eval_operand_def])
     >- (rename1 `ci.inst_opcode = mode_copy_opcode Mem2Mem` >>
         `ci = EL n is` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
         gvs[mode_copy_opcode_def, venomInstTheory.is_terminator_def,
             venomExecSemanticsTheory.step_inst_non_invoke] >>
         stepInstBaseLib.with_opcode_clause gvs >> gvs[venomStateTheory.eval_operand_def]) >>
     `MEM q bb.bb_instructions` by simp[MEM_APPEND] >>
     `q = EL n is` by metis_tac[mmWfProofsTheory.all_distinct_map_inv] >>
     gvs[mode_load_opcode_def, venomInstTheory.is_terminator_def,
         venomExecSemanticsTheory.step_inst_non_invoke] >>
     stepInstBaseLib.with_opcode_clause gvs >>
     gvs[venomExecSemanticsTheory.exec_read1_def, venomStateTheory.eval_operand_def]) >>
  `chunk (EL n is) = [EL n is]` by
    (qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `EL n is` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> irule mm_local_copy_nonmember_chunk >> metis_tac[]) >>
  `n <= LENGTH is` by decide_tac >>
  `!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q` by
    (rpt gen_tac >> strip_tac >>
     metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  `!q. h <= q /\ q < n ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)` by
    metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `H h with vs_inst_idx := h = s` by
    simp[venomStateTheory.venom_state_component_equality] >>
  `state_equiv excluded (H h with vs_inst_idx := h) t0` by metis_tac[] >>
  drule_all mm_local_mem2mem_prefix_execution >> strip_tac >>
  mp_tac (Q.SPECL [`n`,`fn0`,`supply`,`index`,`k`,`bb`,`sk`,`is`,`gs`,`ns`,`rs`,
    `chunk`,`excluded`,`h`,`H`,`fuel`,`ctx`,`eom`,`L`,`t0`,`fn.fn_name`]
      mm_local_mem2mem_prefix_event_steps) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `t0.vs_inst_idx = h /\ t.vs_inst_idx = h + LENGTH (FLAT (MAP chunk (TAKE (n-h) (DROP h is))))` by
    fs[mm_local_cut_def, state_equiv_def] >>
  `gas_events_block fuel ctx fn.fn_name (bb with bb_instructions := TAKE n is) s =
   gas_events_block fuel ctx fn.fn_name (bb with bb_instructions := TAKE h is ++ FLAT (MAP chunk (TAKE (n-h) (DROP h is)))) t0` by
    (mp_tac (Q.INST [`H` |-> `H:num -> venom_state`, `t` |-> `t:venom_state`, `owner` |-> `fn.fn_name`]
       mm_local_mem2mem_stopping_prefix_events) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >> simp[]) >>
  qexistsl [`n`,`H`,`FLAT (MAP chunk (TAKE (n-h) (DROP h is)))`,`t`] >>
  simp[] >>
  fs[mm_local_cut_def] >> metis_tac[]
QED

Theorem mm_local_cut_terminator_result[local]:
  mm_local_cut is gs H n excluded pc t /\
  mm_local_pending_indices is gs n = [] /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  is_terminator i.inst_opcode ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) revert_equiv
    (dft_exec_suffix fuel ctx [i] (H n)) (dft_exec_suffix fuel ctx [i] t)
Proof
  strip_tac >> irule venomExecutionReplayPropsTheory.state_terminator_result >>
  metis_tac[mm_local_cut_empty_state_equiv]
QED

Theorem mm_local_mem2mem_stopping_result:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  is = bb.bb_instructions /\ n < LENGTH is /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
    ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  mm_local_cut is gs H n excluded pc t /\
  (~(?err. dft_exec_suffix fuel ctx [EL n is] (H n) = Error err) \/
   (chunk (EL n is) = [EL n is])) /\
  (is_terminator (EL n is).inst_opcode \/
    ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)) ==>
  chunk (EL n is) = [EL n is] /\
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (dft_exec_suffix fuel ctx [EL n is] (H n))
    (dft_exec_suffix fuel ctx [EL n is] t) /\
  gas_events_step fuel ctx owner (EL n is) (H n) =
    gas_events_step fuel ctx owner (EL n is) t /\
  (is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `chunk (EL n is) = [EL n is]` by
    (Cases_on `chunk (EL n is) = [EL n is]` >- simp[] >>
     `~(?err. dft_exec_suffix fuel ctx [EL n is] (H n) = Error err)` by metis_tac[] >>
     `~(?err. step_inst fuel ctx (EL n is) (H n) = Error err)` by
       (Cases_on `step_inst fuel ctx (EL n is) (H n)` >>
        gvs[dft_exec_suffix_def, AllCaseEqs()]) >>
     `(EL n is).inst_opcode <> MSTORE /\
       (EL n is).inst_opcode <> mode_copy_opcode Mem2Mem /\
       (EL n is).inst_opcode <> mode_load_opcode Mem2Mem` by
       (simp[mode_copy_opcode_def, mode_load_opcode_def] >>
        Cases_on `is_terminator (EL n is).inst_opcode`
        >- metis_tac[venomInstTheory.is_terminator_def] >>
        Cases_on `(EL n is).inst_opcode = INVOKE` >- gvs[] >>
        Cases_on `step_inst fuel ctx (EL n is) (H n)` >> gvs[]
        >- (drule opcodeClassTheory.step_inst_halt_opcodes >> strip_tac >> gvs[])
        >- (drule opcodeClassTheory.step_inst_abort_opcodes >> strip_tac >> gvs[])
        >- (gvs[venomExecSemanticsTheory.step_inst_non_invoke] >>
            drule opcodeClassTheory.step_inst_base_intret_opcodes >> strip_tac >> gvs[])) >>
     `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
       metis_tac[mm_local_prefix_wf_id_distinct] >>
     `MEM (EL n is) is /\ MEM (EL n is) bb.bb_instructions` by metis_tac[EL_MEM] >>
     `!g. MEM g gs ==> ~MEM (EL n is).inst_id g.cg_inst_ids` by
       metis_tac[mm_local_prefix_nonselected_group_absent] >>
       (qpat_assum `!i. MEM i is ==> ?es es'. _` (qspec_then `EL n is` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac >> irule mm_local_copy_nonmember_chunk >> metis_tac[])) >>
  `!v. MEM (Var v) (EL n is).inst_operands ==> v NOTIN excluded` by metis_tac[EL_MEM] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `(EL n is).inst_opcode = INVOKE ==> mm_local_pending_indices is gs n = []` by
    (strip_tac >> irule mm_local_hard_barrier_pending_empty >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`bb`,`fn0`,`index`,`k`,`Mem2Mem`,`phase_dfg`,`sk`,
       `FOLDL (scan_inst phase_dfg Mem2Mem) empty_scan_state (TAKE n is)`,`supply`] >>
     simp[scan_inst_def, mode_copy_opcode_def, mode_load_opcode_def,
       is_volatile_memory_def, venomEffectsTheory.read_effects_def,
       venomEffectsTheory.write_effects_def, venomEffectsTheory.all_effects_def] >>
     metis_tac[]) >>
  `gas_events_step fuel ctx owner (EL n is) (H n) =
    gas_events_step fuel ctx owner (EL n is) t` by
    metis_tac[mm_local_cut_retained_events] >>
  asm_rewrite_tac[] >>
  Cases_on `is_terminator (EL n is).inst_opcode`
  >- (`bb_well_formed bb` by
        (irule (cj 1 mm_local_prefix_wf_last) >>
         qexistsl [`fn0`,`index`,`k`,`sk`,`supply`] >>
         gvs[venomWfTheory.wf_ssa_def, ir_supply_covers_fn_def,
           irSupplyTheory.fn_ir_inst_ids_def, irSupplyTheory.block_ir_inst_ids_def,
           EVERY_MEM, MEM_FLAT, MEM_MAP] >> metis_tac[EL_MEM, MEM_MAP]) >>
      `SUC n = LENGTH is` by
        (qpat_x_assum `bb_well_formed bb` mp_tac >>
         simp[venomWfTheory.bb_well_formed_def] >>
         strip_tac >> `n = PRE (LENGTH is)` by metis_tac[] >>
         qpat_x_assum `is = _` (fn th => SUBST_ALL_TAC (SYM th)) >> decide_tac) >>
      `!g. MEM g gs ==> ~MEM (EL n is).inst_id g.cg_inst_ids` by
        ( `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
            metis_tac[mm_local_prefix_wf_id_distinct] >>
          `(EL n is).inst_opcode <> MSTORE /\
           (EL n is).inst_opcode <> mode_copy_opcode Mem2Mem /\
           (EL n is).inst_opcode <> mode_load_opcode Mem2Mem` by
            (fs[mode_copy_opcode_def, mode_load_opcode_def] >>
             metis_tac[venomInstTheory.is_terminator_def]) >>
          metis_tac[mm_local_prefix_nonselected_group_absent, EL_MEM]) >>
      drule_all mm_local_mem2mem_terminal_cut >> strip_tac >>
      `state_equiv excluded ((H n) with vs_inst_idx := pc) t` by
        metis_tac[mm_local_cut_empty_state_equiv] >>
      `(EL n is).inst_opcode <> INVOKE` by metis_tac[venomInstTheory.is_terminator_def] >>
      mp_tac (Q.INST [`i` |-> `EL n is`, `fuel` |-> `fuel:num`, `ctx` |-> `ctx:venom_context`]
        mm_local_cut_terminator_result) >>
      impl_tac >- asm_rewrite_tac[] >>
      Cases_on `step_inst fuel ctx (EL n is) (H n)` >>
      Cases_on `step_inst fuel ctx (EL n is) t` >>
      gvs[lift_result_def,dft_exec_suffix_def,revert_equiv_def] >>
      rpt (IF_CASES_TAC >> gvs[lift_result_def]) >>
      gvs[venomExecSemanticsTheory.step_inst_non_invoke, state_equiv_def,
          execution_equiv_def, stateFrameTheory.execution_frame_def] >>
      metis_tac[passSharedFrameTheory.step_inst_base_abort_requests]) >>
  `lift_result (\_ _. F) (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (step_inst fuel ctx (EL n is) (H n)) (step_inst fuel ctx (EL n is) t)` by
    (mp_tac (Q.INST [`i` |-> `EL n is`, `pc` |-> `pc:num`]
       mm_local_cut_nonterminator_stop) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     metis_tac[]) >>
  Cases_on `step_inst fuel ctx (EL n is) (H n)` >>
  Cases_on `step_inst fuel ctx (EL n is) t` >>
  gvs[lift_result_def, dft_exec_suffix_def]
QED

Theorem mm_local_copy_chunk_suffix:
  h <= n /\ n < LENGTH is /\
  out = FLAT (MAP chunk (TAKE (n-h) (DROP h is))) /\
  chunk (EL n is) = [EL n is] /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  cc.bb_instructions = FLAT (MAP chunk is) ==>
  DROP h cc.bb_instructions =
    out ++ EL n is :: FLAT (MAP chunk (DROP (SUC n) is))
Proof
  strip_tac >>
  `DROP (n-h) (DROP h is) = EL n is :: DROP (SUC n) is` by
    (simp[DROP_DROP, rich_listTheory.DROP_EL_CONS] >>
     `h + (n-h) = n` by decide_tac >> simp[arithmeticTheory.ADD1]) >>
  `DROP h is = TAKE (n-h) (DROP h is) ++ EL n is :: DROP (SUC n) is` by
    metis_tac[TAKE_DROP] >>
  `FLAT (MAP chunk (DROP h is)) =
    out ++ EL n is :: FLAT (MAP chunk (DROP (SUC n) is))` by
    (qpat_x_assum `DROP h is = _` (fn th => CONV_TAC
       (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
     simp[MAP_APPEND, FLAT_APPEND]) >>
  `FLAT (MAP chunk is) = TAKE h is ++ FLAT (MAP chunk (DROP h is))` by
    (mp_tac (AP_TERM ``\xs. FLAT (MAP (chunk:instruction -> instruction list) xs)``
       (Q.ISPECL [`h:num`,`is:instruction list`] TAKE_DROP)) >>
     simp[MAP_APPEND, FLAT_APPEND]) >>
  `h <= LENGTH is` by decide_tac >>
  `DROP h cc.bb_instructions = FLAT (MAP chunk (DROP h is))` by
    (qpat_x_assum `FLAT (MAP chunk (DROP h is)) = _` kall_tac >>
     simp[DROP_APPEND, DROP_TAKE, LENGTH_TAKE]) >>
  metis_tac[]
QED

Theorem mm_local_mem2mem_chunk_post_phi_result:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed /\
  rs = rep_map_of_groups is gs /\
  (!i. MEM i is ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')) /\
  (!id. MEM id ns ==> ALOOKUP rs id = NONE /\
    ?g. MEM g gs /\ MEM id g.cg_inst_ids) /\
  (!i. MEM i is /\ i.inst_outputs = [] /\ ALOOKUP rs i.inst_id = NONE /\
    (?g. MEM g gs /\ MEM i.inst_id g.cg_inst_ids) ==> MEM i.inst_id ns) /\
  (!i v. MEM i is /\ MEM i.inst_id ns /\ MEM v i.inst_outputs ==> v IN excluded) /\
  (!i v. MEM i is /\ chunk i = [i] /\ MEM (Var v) i.inst_operands ==> v NOTIN excluded) /\
  (!v. ~MEM v sk.irs_used_vars ==> v IN excluded) /\
  h = phi_prefix_length is /\ s.vs_inst_idx = h /\
  s.vs_current_bb = bb.bb_label /\ state_equiv excluded s t0 /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_block [] d fuel ctx fn bb s) /\
  (~(?err. exec_block fuel ctx bb s = Error err) \/
   (wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    lookup_block (s).vs_current_bb fn.fn_blocks = SOME bb /\
    (?entry es. fn_entry_state fn entry /\
      le_occ_prefix ctx fn entry es (EL s.vs_inst_idx is) s))) /\
  FLAT (MAP chunk (TAKE h is)) = TAKE h is /\
  bb'.bb_instructions = FLAT (MAP chunk is) ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t0) /\
  gas_events_block fuel ctx fn.fn_name bb' t0 =
    gas_events_block fuel ctx fn.fn_name bb s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Q.SUBGOAL_THEN `~(?err. exec_block fuel ctx bb s = Error err) \/
   (wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     (?entry es. fn_entry_state fn entry /\ le_occ_prefix ctx fn entry es (EL h is) s))` ASSUME_TAC >- metis_tac[] >>
  drule_all mm_local_mem2mem_stopping_cut >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  Q.SUBGOAL_THEN `~(?err. dft_exec_suffix fuel ctx [EL n is] (H n) = Error err) \/
   chunk (EL n is) = [EL n is]` ASSUME_TAC >- metis_tac[] >>
  drule_all mm_local_mem2mem_stopping_result >>
  disch_then (qspec_then `fn.fn_name` (map_every assume_tac o CONJUNCTS)) >>
  drule_all mm_local_copy_chunk_suffix >> strip_tac >>
  `t0.vs_inst_idx = h` by metis_tac[state_equiv_def] >>
  `exec_block fuel ctx bb' t0 = dft_exec_suffix fuel ctx
    (out ++ EL n is :: FLAT (MAP chunk (DROP (SUC n) is))) t0` by
    (irule dftIndexedExecTheory.dft_exec_suffix_boundary >>
     qpat_assum `t0.vs_inst_idx = h` (fn th => pure_rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  drule mm_local_exec_prefix_suffix >>
  disch_then (qspec_then `EL n is :: FLAT (MAP chunk (DROP (SUC n) is))` assume_tac) >>
  conj_tac
  >- (qpat_x_assum `is = bb.bb_instructions` (SUBST_ALL_TAC o SYM) >>
      asm_rewrite_tac[] >>
      qpat_assum `lift_result _ _ _ (dft_exec_suffix _ _ [_] (H n)) _` mp_tac >>
      qpat_assum `is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)` mp_tac >>
      qpat_assum `is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      Cases_on `is_terminator (EL n is).inst_opcode` >>
      Cases_on `step_inst fuel ctx (EL n is) (H n)` >>
      Cases_on `step_inst fuel ctx (EL n is) t` >>
      simp[dft_exec_suffix_def, lift_result_def] >>
      rpt (IF_CASES_TAC >> simp[lift_result_def])) >>
  `!q. h <= q /\ q < n ==>
    (H q).vs_inst_idx = q /\ (H q).vs_current_bb = bb.bb_label /\
    ~is_terminator (EL q is).inst_opcode /\
    ?u. step_inst fuel ctx (EL q is) (H q) = OK u /\
      H (SUC q) = u with vs_inst_idx := SUC q` by
    metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `!q. h <= q /\ q < n ==>
    mm_mem_ok L eom ctx (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)
      (EL q is) (H q)` by metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ] >>
  `H h with vs_inst_idx := h = s` by simp[venomStateTheory.venom_state_component_equality] >>
  `state_equiv excluded (H h with vs_inst_idx := h) t0` by metis_tac[] >>
  mp_tac (Q.SPECL [`n`,`fn0`,`supply`,`index`,`k`,`bb`,`sk`,`is`,`gs`,`ns`,`rs`,
    `chunk`,`excluded`,`h`,`H`,`fuel`,`ctx`,`eom`,`L`,`t0`,`fn.fn_name`]
      mm_local_mem2mem_prefix_event_steps) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >> strip_tac >>
  `(H n).vs_inst_idx = n` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >>
  `DROP t.vs_inst_idx bb'.bb_instructions = EL n is :: FLAT (MAP chunk (DROP (SUC n) is))` by
    (qpat_assum `t.vs_inst_idx = _` (fn th => pure_rewrite_tac[th]) >>
     ONCE_REWRITE_TAC[arithmeticTheory.ADD_COMM] >>
     ONCE_REWRITE_TAC[GSYM DROP_DROP_T] >>
     qpat_assum `DROP h bb'.bb_instructions = _` (fn th => simp[NoAsms,th,DROP_LENGTH_APPEND])) >>
  `get_instruction bb (H n).vs_inst_idx = SOME (EL n is) /\
   get_instruction bb' t.vs_inst_idx = SOME (EL n is)` by
    (conj_tac
     >- (qpat_assum `(H n).vs_inst_idx = n` (fn th => pure_rewrite_tac[th]) >>
         qpat_assum `is = _` (fn th => pure_rewrite_tac[GSYM th,venomInstTheory.get_instruction_def]) >>
         asm_rewrite_tac[]) >>
     `t.vs_inst_idx < LENGTH bb'.bb_instructions` by
       (qpat_assum `DROP t.vs_inst_idx bb'.bb_instructions = _` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
        simp[LENGTH_DROP]) >>
     simp[NoAsms,venomInstTheory.get_instruction_def, ASSUME ``t.vs_inst_idx < LENGTH bb'.bb_instructions``] >>
     mp_tac (Q.ISPECL [`t.vs_inst_idx`,`bb'.bb_instructions`] rich_listTheory.DROP_CONS_EL) >>
     qpat_assum `DROP t.vs_inst_idx bb'.bb_instructions = _` (fn th => simp[NoAsms,th,ASSUME ``t.vs_inst_idx < LENGTH bb'.bb_instructions``])) >>
  `gas_events_block fuel ctx fn.fn_name bb (H n) =
   gas_events_block fuel ctx fn.fn_name bb' t` by
    (qpat_assum `get_instruction bb (H n).vs_inst_idx = _` (fn th =>
       pure_rewrite_tac[MATCH_MP (Q.SPECL [`fuel`,`ctx`,`fn.fn_name`,`bb`,`H n`,`EL n is`] gasEventsTheory.gas_events_block_at) th]) >>
     qpat_assum `get_instruction bb' t.vs_inst_idx = _` (fn th =>
       pure_rewrite_tac[MATCH_MP (Q.SPECL [`fuel`,`ctx`,`fn.fn_name`,`bb'`,`t`,`EL n is`] gasEventsTheory.gas_events_block_at) th]) >>
     qpat_assum `gas_events_step _ _ _ _ (H n) = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) (H n) = OK u)` mp_tac >>
     qpat_assum `is_terminator (EL n is).inst_opcode \/ ~(?u. step_inst fuel ctx (EL n is) t = OK u)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `is_terminator (EL n is).inst_opcode` >>
     Cases_on `step_inst fuel ctx (EL n is) (H n)` >>
     Cases_on `step_inst fuel ctx (EL n is) t` >> simp[]) >>
  mp_tac (Q.SPECL [`TAKE (n-h) (DROP h is)`,`\j. H (h+j)`,`bb`,`bb'`,`t0`,`t`]
    (Q.INST [`rest` |-> `DROP n is`,
             `rest'` |-> `EL n is :: FLAT (MAP chunk (DROP (SUC n) is))`,
             `owner` |-> `fn.fn_name`]
      venomExecutionReplayPropsTheory.mm_local_chunk_prefix_events)) >>
  `h <= LENGTH is /\ n-h <= LENGTH is-h /\ h + (n-h) = n` by decide_tac >>
  `LENGTH (TAKE (n-h) (DROP h is)) = n-h` by
    simp[NoAsms,LENGTH_TAKE,LENGTH_DROP,ASSUME ``n-h <= LENGTH (is:instruction list)-h``] >>
  `DROP h is = TAKE (n-h) (DROP h is) ++ DROP n is` by
    (`n-h+h = n` by decide_tac >> metis_tac[TAKE_DROP,DROP_DROP_T]) >>
  simp[NoAsms] >> impl_tac
  >- (rpt conj_tac
      >- (qpat_assum `is = _` (fn th => pure_rewrite_tac[GSYM th]) >>
          `(H h).vs_inst_idx = h` by metis_tac[arithmeticTheory.LESS_EQ_REFL] >> metis_tac[])
      >- (qpat_assum `t0.vs_inst_idx = h` (fn th => pure_rewrite_tac[th]) >>
          qpat_assum `out = _` (fn th => pure_rewrite_tac[GSYM th]) >>
          qpat_assum `DROP h bb'.bb_instructions = _` (fn th => pure_rewrite_tac[th]) >>
          POP_ASSUM_LIST (K ALL_TAC) >> simp[])
      >- (gen_tac >> strip_tac >>
          `h <= h+j /\ h+j < n /\ j < n-h /\ j+h < LENGTH is` by decide_tac >>
          qpat_assum `!q. h <= q /\ q < n ==> (H q).vs_inst_idx = q /\ _`
            (qspec_then `h+j` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
          `EL j (TAKE (n-h) (DROP h is)) = EL (h+j) is` by metis_tac[EL_TAKE,EL_DROP,arithmeticTheory.ADD_COMM] >>
          metis_tac[arithmeticTheory.ADD_SUC,arithmeticTheory.ADD_CLAUSES])
      >- metis_tac[]
      >- (gen_tac >> strip_tac >>
          `h <= h+j /\ h+j < n /\ j < n-h /\ j+h < LENGTH is` by decide_tac >>
          qpat_assum `!q. h <= q /\ q < n ==> ?w. _` (qspec_then `h+j` mp_tac) >>
          impl_tac >- asm_rewrite_tac[] >> disch_then (qx_choose_then `w` (map_every assume_tac o CONJUNCTS)) >>
          `EL j (TAKE (n-h) (DROP h is)) = EL (h+j) is` by metis_tac[EL_TAKE,EL_DROP,arithmeticTheory.ADD_COMM] >>
          `MIN j (n-h) = j /\ h+j-h = j` by simp[arithmeticTheory.MIN_DEF] >>
          qexists_tac `w` >>
          simp[NoAsms,TAKE_TAKE_MIN,ASSUME ``MIN j (n-h) = j``,ASSUME ``EL j (TAKE (n-h) (DROP h (is:instruction list))) = EL (h+j) is``] >>
          metis_tac[]) >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem mm_local_mem2mem_post_phi_result:
  wf_ssa fn0 /\ fn_inst_wf fn0 /\ wf_function fn0 /\
  ir_supply_covers_fn supply fn0 /\ index < LENGTH fn0.fn_blocks /\
  k <= 4 /\ mm_local_prefix fn0 supply index k = (bb,sk) /\
  mm_dfg_matches phase_dfg (fn_insts (fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks)) /\
  MEM (SOME Mem2Mem) (DROP k [NONE; SOME CalldataMerge; SOME DloadMerge; SOME Mem2Mem]) /\
  is = bb.bb_instructions /\
  transform_block_mode_supply phase_dfg Mem2Mem sk bb = (bb',sk') /\
  deleted = {v | (?q. MEM q is /\ MEM v q.inst_outputs) /\
                 ~(?q. MEM q bb'.bb_instructions /\ MEM v q.inst_outputs)} /\
  excluded = {v | ~MEM v sk.irs_used_vars \/ v IN deleted} /\
  s.vs_inst_idx = phi_prefix_length is /\ s.vs_current_bb = bb.bb_label /\
  state_equiv excluded s t0 /\
  fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
  EVERY (\((p,d',id),f,i,t). p = [] ==> mm_mem_ok L eom ctx f i t)
    (trace_block [] d fuel ctx fn bb s) /\
  (~(?err. exec_block fuel ctx bb s = Error err) \/
   (fn = fn0 with fn_blocks := LUPDATE bb index fn0.fn_blocks /\
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
    lookup_block (s).vs_current_bb fn.fn_blocks = SOME bb /\
    (?entry es. fn_entry_state fn entry /\
      le_occ_prefix ctx fn entry es (EL s.vs_inst_idx is) s))) ==>
  lift_result
    (\u v. state_equiv excluded (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (execution_equiv excluded) (\u v. u.vs_returndata = v.vs_returndata /\ u.vs_requests = v.vs_requests)
    (exec_block fuel ctx bb s) (exec_block fuel ctx bb' t0) /\
  gas_events_block fuel ctx fn.fn_name bb' t0 =
    gas_events_block fuel ctx fn.fn_name bb s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed` >>
  qabbrev_tac `rs = rep_map_of_groups is gs` >>
  `gs = (scan_block phase_dfg Mem2Mem bb).ss_flushed` by simp[Abbr `gs`] >>
  `rs = rep_map_of_groups is gs` by simp[Abbr `rs`] >>
  drule_all mm_local_copy_execution_chunks >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `rs = rep_map_of_groups bb.bb_instructions gs` by metis_tac[] >>
  `!i. MEM i bb.bb_instructions ==> ?es es'. ir_supply_extends sk es /\
    apply_groups_inst_supply Mem2Mem ns rs es i = (chunk i,es')` by metis_tac[] >>
  `s.vs_inst_idx = phi_prefix_length bb.bb_instructions` by metis_tac[] >>
  `FLAT (MAP chunk (TAKE s.vs_inst_idx is)) = TAKE s.vs_inst_idx is` by
    (qpat_assum `is = bb.bb_instructions` (fn th => pure_rewrite_tac[th]) >>
     drule_all mm_local_copy_chunk_phi_prefix >> simp[]) >>
  Q.SUBGOAL_THEN `~(?err. exec_block fuel ctx bb s = Error err) \/
    (wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     (?entry es. fn_entry_state fn entry /\ le_occ_prefix ctx fn entry es (EL s.vs_inst_idx is) s))` ASSUME_TAC >- metis_tac[] >>
  mp_tac (Q.INST [`h` |-> `s.vs_inst_idx`] mm_local_mem2mem_chunk_post_phi_result) >>
  impl_tac >- asm_rewrite_tac[] >> simp[NoAsms]
QED

Theorem mm_local_pending_indices_endpoints:
  mm_local_pending_indices is gs 0 = [] /\
  mm_local_pending_indices is gs (LENGTH is) = []
Proof
  simp[mm_local_pending_indices_def, listTheory.FILTER_EQ_NIL, EVERY_MEM,
    MEM_COUNT_LIST]
QED
