Theory bpJoinSSAOrbit
Ancestors
  loadElimBPWriteHistory[qualified,ignore_grammar]
  basePtrConvergence basePtrConvergenceOrbit basePtrConvergenceTransfer basePtrConvergenceOrder
  basePtrProofs basePtrDefs venomWf venomInst venomFnInstsProofs
  rich_list list finite_map pred_set arithmetic

Definition bp_map_prefix_le_def:
  bp_map_prefix_le r s <=>
  bp_map_le r s /\
  !v. ?suffix. MAP ptr_base (bp_get_ptrs s v) =
               MAP ptr_base (bp_get_ptrs r v) ++ suffix
End

Definition bp_join_writer_history_def:
  bp_join_writer_history insts r <=>
  !i out. MEM i insts /\ i.inst_opcode <> PHI /\ bp_inst_output i = SOME out ==>
    bp_get_ptrs r out = [] \/
    ?s. bp_map_prefix_le s r /\ bp_write i s (bp_get_ptrs r out)
End

Theorem bp_map_prefix_le_trans[local]:
  bp_map_prefix_le r s /\ bp_map_prefix_le s t ==> bp_map_prefix_le r t
Proof
  simp[bp_map_prefix_le_def] >> metis_tac[bp_map_le_trans, APPEND_ASSOC]
QED

Theorem bp_join_grows_by_prefix[local]:
  MEM i insts /\ bp_map_wf (bp_vars insts) (bp_allocs insts) r ==>
  bp_map_prefix_le r (SND (bp_handle_inst r i))
Proof
  strip_tac >>
  simp[bp_map_prefix_le_def] >> conj_tac
  >- metis_tac[bp_inv_handle] >>
  gen_tac >>
  Cases_on `bp_inst_output i = SOME v`
  >- (gvs[bp_handle_inst_def, bp_add_possible_ptrs_def] >>
      rpt IF_CASES_TAC >> simp[bp_get_ptrs_update] >>
      irule bp_normalize_base_prefix >> fs[bp_map_wf_def]) >>
  Cases_on `bp_handle_inst r i` >>
  metis_tac[bp_handle_inst_other_var_proof, pairTheory.SND, APPEND_NIL]
QED

Theorem bp_join_write_compare[local]:
  !i r ps. bp_write i r ps ==>
  !s qs. bp_write i s qs /\ bp_map_le r s ==> bp_list_le ps qs
Proof
  ho_match_mp_tac bp_write_ind >> rpt strip_tac >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> strip_tac >> gvs[] >>
  fs[bp_map_le_def] >>
  metis_tac[bp_list_le_offset, bp_list_le_sub_offset, bp_list_le_nil_right]
QED

Theorem bp_join_write_prefix[local]:
  !i r ps. bp_write i r ps ==>
  !s qs. bp_write i s qs /\ bp_map_prefix_le r s ==>
    ?tail. MAP ptr_base qs = MAP ptr_base ps ++ tail
Proof
  ho_match_mp_tac bp_write_ind >> rpt strip_tac >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> strip_tac >> gvs[] >>
  fs[bp_map_prefix_le_def, MAP_MAP_o, combinTheory.o_DEF,
     bp_offset_base, bp_sub_offset_base, SF ETA_ss] >>
  metis_tac[bp_map_le_nonempty, APPEND_NIL]
QED

Theorem bp_normalize_exact_when_unanimous[local]:
  MEM (Ptr a (SOME n)) ps /\
  (!p. MEM p ps /\ ptr_base p = a ==> ptr_off p = SOME n) ==>
  MEM (Ptr a (SOME n)) (bp_normalize ps)
Proof
  strip_tac >>
  qabbrev_tac `offs = nub (MAP ptr_off (FILTER (\p. ptr_base p = a) ps))` >>
  `MEM (SOME n) offs` by
    (simp[Abbr `offs`, MEM_MAP, MEM_FILTER] >>
     qexists_tac `Ptr a (SOME n)` >> simp[ptr_base_def, ptr_off_def]) >>
  `!off. MEM off offs ==> off = SOME n` by
    (simp[Abbr `offs`, MEM_MAP, MEM_FILTER] >> metis_tac[]) >>
  `ALL_DISTINCT offs` by simp[Abbr `offs`] >>
  `offs = [SOME n]` by (Cases_on `offs` >> gvs[] >> Cases_on `t` >> gvs[] >> metis_tac[]) >>
  `nub (MAP ptr_off (FILTER (\p. ptr_base p = a) ps)) = [SOME n]` by
    fs[Abbr `offs`] >>
  simp[bp_normalize_def, MEM_MAP] >> qexists_tac `a` >>
  simp[MEM_MAP] >> qexists_tac `Ptr a (SOME n)` >> simp[ptr_base_def]
QED

Theorem bp_same_base_member[local]:
  !xs p q. ALL_DISTINCT (MAP ptr_base xs) /\ MEM p xs /\ MEM q xs /\
           ptr_base p = ptr_base q ==> p = q
Proof
  Induct >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem bp_normalize_covered_append[local]:
  ALL_DISTINCT (MAP ptr_base ys) /\
  (!p. MEM p xs ==> ?q. MEM q ys /\ bp_ptr_le p q) ==>
  set (bp_normalize (xs ++ ys)) = set ys
Proof
  strip_tac >>
  `!q. MEM q ys ==> MEM q (bp_normalize (xs ++ ys))` by (
    Cases >> rename1 `Ptr a off` >> Cases_on `off` >> strip_tac
    >- (`MEM (Ptr a NONE) (xs ++ ys)` by simp[] >>
        drule bp_normalize_covers >> simp[ptr_base_def] >> metis_tac[]) >>
    irule bp_normalize_exact_when_unanimous >> simp[] >> rpt strip_tac
    >- (res_tac >>
        `q = Ptr a (SOME x)` by
          (mp_tac (Q.SPECL [`ys`, `q`, `Ptr a (SOME x)`] bp_same_base_member) >>
           gvs[bp_ptr_le_def, ptr_base_def]) >>
        gvs[bp_ptr_le_def, ptr_off_def])
    >> `p = Ptr a (SOME x)` by
         (mp_tac (Q.SPECL [`ys`, `p`, `Ptr a (SOME x)`] bp_same_base_member) >>
          simp[ptr_base_def]) >>
       simp[ptr_off_def]) >>
  simp[EXTENSION] >> rpt strip_tac >> eq_tac >> strip_tac >> simp[] >>
  `ptr_base x IN set (MAP ptr_base (xs ++ ys))` by
    (once_rewrite_tac[GSYM bp_normalize_base_set] >> simp[MEM_MAP] >>
     qexists_tac `x` >> simp[]) >>
  fs[MEM_MAP] >>
  `?q. MEM q ys /\ ptr_base x = ptr_base q` by
    (fs[MEM_APPEND] >> metis_tac[bp_ptr_le_def]) >>
  `x = q` by
    (mp_tac (Q.SPECL [`bp_normalize (xs ++ ys)`, `x`, `q`] bp_same_base_member) >>
     simp[bp_normalize_distinct_bases]) >>
  simp[]
QED

Theorem bp_normalize_distinct_id[local]:
  ALL_DISTINCT (MAP ptr_base ps) ==> bp_normalize ps = ps
Proof
  strip_tac >>
  fs[bp_normalize_def, all_distinct_nub_id, MAP_MAP_o, combinTheory.o_DEF] >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT1 MAP_ID)))) >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  drule_all loadElimBPWriteHistoryTheory.bp_filter_base >> strip_tac >> simp[] >>
  Cases_on `x` >> simp[ptr_base_def, ptr_off_def, nub_def]
QED

Theorem bp_bases_and_members_determine_list[local]:
  MAP ptr_base xs = MAP ptr_base ys /\ set xs = set ys /\
  ALL_DISTINCT (MAP ptr_base ys) ==> xs = ys
Proof
  strip_tac >>
  `LENGTH xs = LENGTH ys` by metis_tac[LENGTH_MAP] >>
  rw[LIST_EQ_REWRITE] >>
  `ptr_base (EL x xs) = ptr_base (EL x ys)` by
    (qpat_x_assum `MAP ptr_base xs = MAP ptr_base ys`
       (mp_tac o Q.AP_TERM `EL x`) >>
     simp[EL_MAP]) >>
  `MEM (EL x xs) ys /\ MEM (EL x ys) ys` by metis_tac[EL_MEM] >>
  metis_tac[bp_same_base_member]
QED

Theorem nub_repeated_suffix[local]:
  nub ((xs ++ ys) ++ ys) = nub (xs ++ ys)
Proof
  `FILTER (λa. ¬MEM a ys) (xs ++ ys) = FILTER (λa. ¬MEM a ys) xs` by
    simp[FILTER_APPEND_DISTRIB, FILTER_EQ_NIL, EVERY_MEM] >>
  mp_tac (Q.SPECL [`xs ++ ys`, `ys`] nub_append) >>
  asm_rewrite_tac[] >>
  disch_then SUBST1_TAC >> simp[nub_append]
QED

Theorem bp_normalize_covered_prefix[local]:
  ALL_DISTINCT (MAP ptr_base ys) /\
  MAP ptr_base ys = MAP ptr_base xs ++ suffix /\
  (!p. MEM p xs ==> ?q. MEM q ys /\ bp_ptr_le p q) ==>
  bp_normalize (xs ++ ys) = ys
Proof
  strip_tac >>
  irule bp_bases_and_members_determine_list >> simp[] >>
  conj_tac >- metis_tac[bp_normalize_covered_append] >>
  `REVERSE (MAP ptr_base ys) = REVERSE suffix ++ REVERSE (MAP ptr_base xs)` by
    metis_tac[REVERSE_APPEND] >>
  `nub (REVERSE (MAP ptr_base ys) ++ REVERSE (MAP ptr_base xs)) =
   nub (REVERSE (MAP ptr_base ys))` by
    (qpat_x_assum `REVERSE (MAP ptr_base ys) = _` (fn th => REWRITE_TAC[th]) >>
     REWRITE_TAC[nub_repeated_suffix]) >>
  `nub (REVERSE (MAP ptr_base ys)) = REVERSE (MAP ptr_base ys)` by
    metis_tac[ALL_DISTINCT_REVERSE, all_distinct_nub_id] >>
  REWRITE_TAC[bp_normalize_bases, MAP_APPEND, REVERSE_APPEND] >>
  qpat_x_assum `nub (_ ++ _) = nub _` (fn th => REWRITE_TAC[th]) >>
  qpat_x_assum `nub _ = REVERSE _` (fn th => REWRITE_TAC[th, REVERSE_REVERSE]) >>
  ASM_REWRITE_TAC[]
QED

Theorem bp_join_write_normalizes[local]:
  bp_join_writer_history insts r /\ ALL_DISTINCT (MAP ptr_base ps) /\
  MEM inst insts /\ bp_write inst r ps /\ bp_inst_output inst = SOME out ==>
  bp_normalize (bp_get_ptrs r out ++ ps) = ps
Proof
  strip_tac >>
  `inst.inst_opcode <> PHI` by
    (qpat_x_assum `bp_write _ _ _` mp_tac >> simp[Once bp_write_cases] >> strip_tac >> gvs[]) >>
  `bp_get_ptrs r out = [] \/
   ?s. bp_map_prefix_le s r /\ bp_write inst s (bp_get_ptrs r out)` by
    metis_tac[bp_join_writer_history_def] >>
  gvs[bp_normalize_distinct_id] >>
  `?suffix. MAP ptr_base ps = MAP ptr_base (bp_get_ptrs r out) ++ suffix` by
    metis_tac[bp_join_write_prefix] >>
  irule bp_normalize_covered_prefix >> simp[] >>
  `bp_list_le (bp_get_ptrs r out) ps` by
    metis_tac[bp_map_prefix_le_def, bp_join_write_compare] >>
  metis_tac[loadElimBPWriteHistoryTheory.bp_list_le_member]
QED

Theorem bp_join_write_old_lookup[local]:
  bp_join_writer_history insts r /\ ALL_DISTINCT (MAP ptr_base ps) /\
  MEM inst insts /\ bp_write inst r ps /\ bp_inst_output inst = SOME out ==>
  bp_get_ptrs (SND (bp_handle_inst r inst)) out = ps
Proof
  strip_tac >>
  drule_all bp_join_write_normalizes >> strip_tac >>
  `bp_handle_inst r inst = bp_add_possible_ptrs r out ps` by
    metis_tac[loadElimBPWriteHistoryTheory.le_bp_write_step] >>
  Cases_on `ps = []` >> gvs[bp_add_possible_ptrs_def, bp_normalize_eq_nil] >>
  IF_CASES_TAC >> simp[bp_get_ptrs_update]
QED

Theorem bp_join_transfer_nonphi:
  inst.inst_opcode <> PHI /\ bp_inst_output inst = SOME out ==>
  bp_handle_inst r inst = (F,r) \/
  ?ps. bp_write inst r ps /\ bp_handle_inst r inst = bp_add_possible_ptrs r out ps
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode` >> gvs[bp_handle_inst_def] >>
  simp[Once bp_write_cases] >>
  (Cases_on `inst.inst_operands` >> simp[bp_add_possible_ptrs_def] >>
   rename1 `inst.inst_operands = a::args` >>
   Cases_on `a` >> Cases_on `args` >> simp[bp_add_possible_ptrs_def] >>
   BasicProvers.EVERY_CASE_TAC >> gvs[bp_add_possible_ptrs_def] >> metis_tac[])
QED

Theorem bp_join_writer_history_step[local]:
  MEM i insts /\ bp_unique_writers insts /\
  bp_join_writer_history insts r /\
  bp_map_wf (bp_vars insts) (bp_allocs insts) r ==>
  bp_join_writer_history insts (SND (bp_handle_inst r i))
Proof
  strip_tac >>
  qabbrev_tac `r1 = SND (bp_handle_inst r i)` >>
  `bp_map_prefix_le r r1` by (simp[Abbr `r1`] >> metis_tac[bp_join_grows_by_prefix]) >>
  simp[bp_join_writer_history_def] >>
  qx_genl_tac [`writer`, `out`] >> strip_tac >>
  Cases_on `i = writer`
  >- (gvs[] >> drule_all bp_join_transfer_nonphi >>
      disch_then (qspec_then `r` strip_assume_tac)
      >- (gvs[] >> metis_tac[bp_join_writer_history_def]) >>
      `ALL_DISTINCT (MAP ptr_base ps)` by metis_tac[loadElimBPWriteHistoryTheory.bp_write_distinct_bases] >>
      `bp_get_ptrs r1 out = ps` by
        (simp[Abbr `r1`] >> metis_tac[bp_join_write_old_lookup]) >>
      disj2_tac >> qexists_tac `r` >> simp[]) >>
  `bp_inst_output i <> SOME out` by metis_tac[bp_unique_writers_def] >>
  `bp_get_ptrs r1 out = bp_get_ptrs r out` by
    (simp[Abbr `r1`] >> (Cases_on `bp_handle_inst r i` >>
     metis_tac[bp_handle_inst_other_var_proof, pairTheory.SND])) >>
  asm_rewrite_tac[] >>
  fs[bp_join_writer_history_def] >> metis_tac[bp_map_prefix_le_trans]
QED

Theorem bp_join_writer_history_block[local]:
  !ls r.
    bp_unique_writers insts /\ bp_join_writer_history insts r /\
    bp_map_wf (bp_vars insts) (bp_allocs insts) r /\
    EVERY (\i. MEM i insts) ls ==>
    bp_join_writer_history insts (SND (bp_process_block r ls))
Proof
  Induct >> simp[bp_process_block_def] >> rpt gen_tac >> strip_tac >>
  drule_all bp_join_writer_history_step >> strip_tac >>
  drule_all bp_inv_handle >> strip_tac >>
  Cases_on `bp_handle_inst r h` >>
  rename1 `bp_handle_inst r h = (c,r1)` >>
  Cases_on `bp_process_block r1 ls` >>
  gvs[] >> first_x_assum (qspec_then `r1` mp_tac) >> simp[]
QED

Theorem bp_join_writer_history_pass[local]:
  !order r.
    bp_unique_writers (fn_insts fn) /\
    bp_join_writer_history (fn_insts fn) r /\
    bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r ==>
    bp_join_writer_history (fn_insts fn) (SND (bp_one_pass_aux fn r order))
Proof
  Induct >> simp[bp_one_pass_aux_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `FIND (λbb. bb.bb_label = h) fn.fn_blocks` >>
  simp[bp_one_pass_aux_def] >>
  rename1 `FIND _ _ = SOME bb` >>
  `MEM bb fn.fn_blocks` by metis_tac[FIND_MEM] >>
  `EVERY (λi. MEM i (fn_insts fn)) bb.bb_instructions` by
    (simp[EVERY_MEM] >> metis_tac[MEM_fn_insts]) >>
  drule_all bp_join_writer_history_block >> strip_tac >>
  drule_all bp_inv_block >> strip_tac >>
  Cases_on `bp_process_block r bb.bb_instructions` >>
  rename1 `bp_process_block r bb.bb_instructions = (c,r1)` >>
  Cases_on `bp_one_pass_aux fn r1 order` >>
  gvs[] >> first_x_assum (qspec_then `r1` mp_tac) >> simp[]
QED

Theorem bp_join_writer_history_orbit[local]:
  ssa_form fn ==>
  !n. bp_join_writer_history (fn_insts fn)
        (FUNPOW (λbp. SND (bp_one_pass fn order bp)) n FEMPTY) /\
      bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn))
        (FUNPOW (λbp. SND (bp_one_pass fn order bp)) n FEMPTY)
Proof
  strip_tac >>
  `bp_unique_writers (fn_insts fn)` by metis_tac[ssa_unique_writers] >>
  Induct >- simp[bp_join_writer_history_def, bp_get_ptrs_def] >>
  fs[FUNPOW_SUC, bp_one_pass_def] >>
  metis_tac[bp_join_writer_history_pass, bp_inv_pass_aux]
QED

Theorem bp_join_single_writer_orbit_lookups:
  ssa_form fn /\ MEM inst (fn_insts fn) /\
  r = FUNPOW (\bp. SND (bp_one_pass fn order bp)) n FEMPTY /\
  bp_write inst r ps /\ bp_inst_output inst = SOME out ==>
  set (bp_get_ptrs (SND (bp_handle_inst r inst)) out) =
  set (bp_get_ptrs (r |+ (out,ps)) out)
Proof
  strip_tac >>
  drule bp_join_writer_history_orbit >> disch_then (qspecl_then [`order`,`n`] strip_assume_tac) >>
  gvs[bp_get_ptrs_update] >>
  `bp_get_ptrs (SND (bp_handle_inst (FUNPOW (λbp. SND (bp_one_pass fn order bp)) n FEMPTY) inst)) out = ps` suffices_by simp[] >>
  irule bp_join_write_old_lookup >> simp[] >> conj_tac
  >- metis_tac[loadElimBPWriteHistoryTheory.bp_write_distinct_bases] >>
  qexists_tac `fn_insts fn` >> simp[]
QED

Theorem bp_transfer_nonphi_cases_ssa_orbit:
  ssa_form fn /\ MEM i (fn_insts fn) /\
  r = FUNPOW (λbp. SND (bp_one_pass fn order bp)) n FEMPTY /\
  i.inst_opcode <> PHI /\ bp_inst_output i = SOME out ==>
  SND (bp_handle_inst r i) = r \/
  ?ps. bp_write i r ps /\ SND (bp_handle_inst r i) = r |+ (out,ps)
Proof
  strip_tac >>
  drule bp_join_writer_history_orbit >>
  disch_then (qspecl_then [`order`,`n`] strip_assume_tac) >>
  drule_all bp_join_transfer_nonphi >>
  disch_then (qspec_then `r` strip_assume_tac)
  >- simp[] >>
  `ALL_DISTINCT (MAP ptr_base ps)` by metis_tac[loadElimBPWriteHistoryTheory.bp_write_distinct_bases] >>
  `bp_normalize (bp_get_ptrs r out ++ ps) = ps` by
    metis_tac[bp_join_write_normalizes] >>
  Cases_on `ps = []` >>
  asm_simp_tac bool_ss [bp_add_possible_ptrs_def, LET_THM, pairTheory.SND] >>
  IF_CASES_TAC >> simp[] >> metis_tac[]
QED


Theorem bp_inv_ssa_orbit[local]:
  ssa_form fn ==>
  bp_inv (fn_insts fn) (FUNPOW (λbp. SND (bp_one_pass fn order bp)) n FEMPTY)
Proof
  strip_tac >>
  drule bp_join_writer_history_orbit >>
  disch_then (qspecl_then [`order`,`n`] strip_assume_tac) >>
  fs[bp_inv_def, bp_history_def, bp_join_writer_history_def] >>
  metis_tac[bp_map_prefix_le_def]
QED

Theorem bp_inv_analyze_ssa:
  ssa_form fn ==> bp_inv (fn_insts fn) (bp_analyze cfg fn)
Proof
  strip_tac >> drule bp_analyze_terminates >>
  disch_then (qspec_then `cfg` strip_assume_tac) >> metis_tac[bp_inv_ssa_orbit]
QED

Theorem bp_write_analyze_lookup_ssa:
  ssa_form fn /\ MEM i (fn_insts fn) /\ bp_write i (bp_analyze cfg fn) ps /\
  bp_inst_output i = SOME out ==>
  bp_get_ptrs (SND (bp_handle_inst (bp_analyze cfg fn) i)) out = ps
Proof
  strip_tac >> drule bp_analyze_terminates >>
  disch_then (qspec_then `cfg` strip_assume_tac) >>
  drule bp_join_writer_history_orbit >>
  disch_then (qspecl_then [`cfg.cfg_dfs_pre`,`n`] strip_assume_tac) >>
  irule bp_join_write_old_lookup >> simp[] >> conj_tac
  >- metis_tac[loadElimBPWriteHistoryTheory.bp_write_distinct_bases] >>
  qexists_tac `fn_insts fn` >> metis_tac[]
QED

Theorem bp_inv_empty_block_ssa:
  bp_unique_writers insts /\ EVERY (λi. MEM i insts) is ==>
  bp_inv insts (SND (bp_process_block FEMPTY is))
Proof
  strip_tac >>
  `bp_join_writer_history insts FEMPTY` by simp[bp_join_writer_history_def,bp_get_ptrs_def] >>
  `bp_map_wf (bp_vars insts) (bp_allocs insts) FEMPTY` by simp[] >>
  drule_all bp_join_writer_history_block >> strip_tac >>
  drule_all bp_inv_block >> strip_tac >>
  fs[bp_inv_def,bp_history_def,bp_join_writer_history_def] >>
  metis_tac[bp_map_prefix_le_def]
QED

Theorem bp_write_nonempty_lookup:
  bp_write i r ps /\ bp_inst_output i = SOME out /\ ps <> [] ==>
  bp_get_ptrs (SND (bp_handle_inst r i)) out <> []
Proof
  strip_tac >> drule_all loadElimBPWriteHistoryTheory.le_bp_write_step >> disch_then SUBST1_TAC >>
  simp[bp_add_possible_ptrs_def] >> IF_CASES_TAC >>
  gvs[bp_normalize_eq_nil,bp_get_ptrs_update] >>
  CCONTR_TAC >> fs[bp_normalize_eq_nil]
QED

Theorem bp_join_unchanged_map[local]:
  SND (bp_add_possible_ptrs r out ps) = r ==>
  bp_add_possible_ptrs r out ps = (F,r)
Proof
  simp[bp_add_possible_ptrs_def] >> rpt IF_CASES_TAC >> simp[] >>
  disch_then (mp_tac o Q.AP_TERM `λm. bp_get_ptrs m out`) >>
  simp[bp_get_ptrs_update]
QED

Theorem bp_process_block_fixpoint_transfer:
  !is r.
    bp_map_wf (bp_vars insts) (bp_allocs insts) r /\
    EVERY (λi. MEM i insts) is /\ SND (bp_process_block r is) = r ==>
    !i. MEM i is ==> bp_handle_inst r i = (F,r)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  drule_all bp_inv_handle >> strip_tac >>
  `SND (bp_process_block (SND (bp_handle_inst r h)) is) = r` by
    (Cases_on `bp_handle_inst r h` >>
     Cases_on `bp_process_block (SND (bp_handle_inst r h)) is` >>
     gvs[bp_process_block_def]) >>
  `bp_map_le (SND (bp_handle_inst r h)) r` by (drule_all bp_inv_block >> simp[]) >>
  `SND (bp_handle_inst r h) = r` by
    metis_tac[bp_map_rank_eq,bp_map_rank_mono,
              arithmeticTheory.LESS_EQUAL_ANTISYM] >>
  `bp_handle_inst r h = (F,r)` by
    (Cases_on `bp_inst_output h` >>
     gvs[bp_handle_inst_def] >> metis_tac[bp_join_unchanged_map]) >>
  gvs[bp_process_block_def] >> metis_tac[]
QED
