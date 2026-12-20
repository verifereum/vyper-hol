Theory loadElimBPWriteHistory
Ancestors
  basePtrDefs basePtrProofs basePtrConvergenceOrder basePtrConvergenceTransfer
  basePtrConvergenceOrbit basePtrConvergence concretizeAnalysisScan
  venomInst venomWf list rich_list finite_map pred_set words arithmetic

Triviality bp_list_le_member:
  !xs ys. bp_list_le xs ys ==>
    !p. MEM p xs ==> ?q. MEM q ys /\ bp_ptr_le p q
Proof
  ho_match_mp_tac bp_list_le_ind >> simp[] >> metis_tac[]
QED

Overload bases_extend[local] = ``
  \old new. !v. IS_PREFIX (MAP ptr_base (bp_get_ptrs new v))
                          (MAP ptr_base (bp_get_ptrs old v))
``

Triviality bp_join_bases_extend:
  ALL_DISTINCT (MAP ptr_base (bp_get_ptrs r out)) ==>
  bases_extend r (SND (bp_add_possible_ptrs r out ps))
Proof
  strip_tac >> simp[bp_add_possible_ptrs_def] >> rpt IF_CASES_TAC >>
  simp[bp_get_ptrs_update] >> gen_tac >> IF_CASES_TAC >>
  gvs[IS_PREFIX_APPEND, bp_normalize_base_prefix]
QED

Triviality bp_handle_bases_extend:
  bp_map_wf V A r ==> bases_extend r (SND (bp_handle_inst r i))
Proof
  strip_tac >> Cases_on `bp_inst_output i` >> simp[bp_handle_inst_def] >>
  irule bp_join_bases_extend >> fs[bp_map_wf_def]
QED

Theorem le_bp_write_step:
  !i r ps. bp_write i r ps ==>
  !out. bp_inst_output i = SOME out ==>
    bp_handle_inst r i = bp_add_possible_ptrs r out ps
Proof
  ho_match_mp_tac bp_write_ind >> rpt strip_tac >> gvs[bp_handle_inst_def]
QED

Triviality bp_nonphi_write_cases:
  i.inst_opcode <> PHI /\ bp_inst_output i = SOME out ==>
  bp_handle_inst r i = (F,r) \/ ?ps. bp_write i r ps
Proof
  strip_tac >> Cases_on `i.inst_opcode` >>
  gvs[bp_handle_inst_def, bp_add_possible_ptrs_def] >>
  simp[Once bp_write_cases] >>
  (Cases_on `i.inst_operands` >- simp[] >>
   rename1 `i.inst_operands = a::args` >> Cases_on `args`
   >- (Cases_on `a` >> gvs[]) >>
   rename1 `i.inst_operands = a::b::rest` >> Cases_on `rest`
   >- (Cases_on `a` >> Cases_on `b` >> gvs[] >>
       rpt IF_CASES_TAC >> gvs[]) >>
   Cases_on `a` >> simp[])
QED

Triviality bp_write_order:
  !i r ps. bp_write i r ps ==>
  !s qs. bp_write i s qs /\ bp_map_le r s /\ bases_extend r s ==>
    bp_list_le ps qs /\ IS_PREFIX (MAP ptr_base qs) (MAP ptr_base ps)
Proof
  ho_match_mp_tac bp_write_ind >> rpt strip_tac >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> strip_tac >> gvs[] >>
  fs[bp_map_le_def, MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss] >>
  metis_tac[bp_list_le_offset, bp_list_le_sub_offset, bp_list_le_nil_right]
QED

Triviality bp_write_distinct_bases:
  !i r ps. bp_write i r ps ==> !V A. bp_map_wf V A r ==>
    ALL_DISTINCT (MAP ptr_base ps)
Proof
  ho_match_mp_tac bp_write_ind >>
  simp[bp_map_wf_def, MAP_MAP_o, combinTheory.o_DEF, SF ETA_ss]
QED

Triviality bp_filter_base:
  !ps p. ALL_DISTINCT (MAP ptr_base ps) /\ MEM p ps ==>
    FILTER (\q. ptr_base q = ptr_base p) ps = [p]
Proof
  Induct >> simp[MEM_MAP] >> rpt strip_tac >> gvs[] >>
  Cases_on `ptr_base h = ptr_base p` >>
  gvs[MEM_MAP, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]
QED

Triviality bp_normalize_absorbs:
  ALL_DISTINCT (MAP ptr_base xs) /\ ALL_DISTINCT (MAP ptr_base ys) /\
  IS_PREFIX (MAP ptr_base ys) (MAP ptr_base xs) /\ bp_list_le xs ys ==>
  bp_normalize (xs ++ ys) = ys
Proof
  strip_tac >>
  `REVERSE (nub (REVERSE (MAP ptr_base (xs ++ ys)))) = MAP ptr_base ys` by
    (fs[IS_PREFIX_APPEND, MAP_APPEND, REVERSE_APPEND, nub_append,
        all_distinct_nub_id] >>
     simp[GSYM APPEND_ASSOC] >>
     fs[FILTER_APPEND_DISTRIB, ALL_DISTINCT_APPEND] >>
     `FILTER (\a. ~MEM a (MAP ptr_base xs)) l = l` by
       (simp[FILTER_EQ_ID, EVERY_MEM] >> metis_tac[]) >>
     `FILTER (\a. ~MEM a (MAP ptr_base xs)) (MAP ptr_base xs) = []` by
       simp[FILTER_EQ_NIL, EVERY_MEM] >>
     simp[FILTER_REVERSE, all_distinct_nub_id]) >>
  simp[bp_normalize_def, MAP_MAP_o, combinTheory.o_DEF] >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM MAP_ID])) >>
  simp_tac bool_ss [MAP_EQ_f] >> rpt strip_tac >>
  `FILTER (\q. ptr_base q = ptr_base x) ys = [x]` by
    simp[bp_filter_base] >>
  Cases_on `?p. MEM p xs /\ ptr_base p = ptr_base x`
  >- (fs[] >>
      `FILTER (\q. ptr_base q = ptr_base x) xs = [p]` by
        metis_tac[bp_filter_base] >>
      `bp_ptr_le p x` by
        (drule_then (qspec_then `p` mp_tac) bp_list_le_member >> simp[] >> strip_tac >>
         `ptr_base q = ptr_base x` by fs[bp_ptr_le_def] >>
         `q = x` by
           (qpat_x_assum `FILTER _ ys = [x]` (mp_tac o AP_TERM ``MEM (q:ptr)``) >>
            simp[MEM_FILTER]) >>
         gvs[]) >>
      Cases_on `p` >> Cases_on `x` >>
      gvs[FILTER_APPEND_DISTRIB, bp_ptr_le_def, ptr_base_def, ptr_off_def, nub_def] >>
      IF_CASES_TAC >> gvs[]) >>
  `FILTER (\q. ptr_base q = ptr_base x) xs = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `x` >> simp[FILTER_APPEND_DISTRIB, ptr_base_def, ptr_off_def, nub_def]
QED

Triviality bp_join_absorbed:
  ALL_DISTINCT (MAP ptr_base (bp_get_ptrs r out)) /\
  ALL_DISTINCT (MAP ptr_base ps) /\
  bp_list_le (bp_get_ptrs r out) ps /\
  IS_PREFIX (MAP ptr_base ps) (MAP ptr_base (bp_get_ptrs r out)) ==>
  bp_get_ptrs (SND (bp_add_possible_ptrs r out ps)) out = ps
Proof
  strip_tac >> Cases_on `ps = []`
  >- fs[bp_list_le_nil_right, bp_add_possible_ptrs_def] >>
  drule_all bp_normalize_absorbs >>
  simp[bp_add_possible_ptrs_def, bp_get_ptrs_update] >>
  IF_CASES_TAC >> simp[bp_get_ptrs_update]
QED

Overload write_history[local] = ``
  \insts r. !i out. MEM i insts /\ i.inst_opcode <> PHI /\
    bp_inst_output i = SOME out ==>
    bp_get_ptrs r out = [] \/
    ?old. bp_map_le old r /\ bases_extend old r /\
          bp_write i old (bp_get_ptrs r out)
``

Triviality bp_write_absorbs:
  bp_map_wf V A r /\ write_history insts r /\
  MEM i insts /\ i.inst_opcode <> PHI /\ bp_inst_output i = SOME out /\
  bp_write i r ps ==>
  bp_get_ptrs (SND (bp_handle_inst r i)) out = ps
Proof
  strip_tac >> drule_all le_bp_write_step >> disch_then SUBST1_TAC >>
  irule bp_join_absorbed >>
  `ALL_DISTINCT (MAP ptr_base ps)` by metis_tac[bp_write_distinct_bases] >>
  `ALL_DISTINCT (MAP ptr_base (bp_get_ptrs r out))` by fs[bp_map_wf_def] >>
  simp[] >>
  qpat_x_assum `!j v. _ ==> _ \/ _` (qspecl_then [`i`, `out`] mp_tac) >>
  simp[] >> strip_tac >- simp[bp_list_le_rules] >>
  drule_all bp_write_order >> simp[]
QED

Triviality bp_write_history_step:
  bp_unique_writers insts /\ MEM i insts /\ write_history insts r /\
  bp_map_wf (bp_vars insts) (bp_allocs insts) r ==>
  write_history insts (SND (bp_handle_inst r i))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `bp_inst_output j = SOME out` >>
  qabbrev_tac `next = SND (bp_handle_inst r i)` >>
  `bp_map_le r next` by
    (simp[Abbr `next`] >> metis_tac[bp_inv_handle]) >>
  `bases_extend r next` by metis_tac[bp_handle_bases_extend, markerTheory.Abbrev_def] >>
  Cases_on `i = j`
  >- (gvs[] >> drule_all bp_nonphi_write_cases >>
      disch_then (qspec_then `r` strip_assume_tac)
      >- fs[Abbr `next`] >>
      `bp_get_ptrs next out = ps` by
        (simp[Abbr `next`] >> metis_tac[bp_write_absorbs]) >>
      simp[] >> disj2_tac >> qexists_tac `r` >> simp[]) >>
  `bp_inst_output i <> SOME out` by metis_tac[bp_unique_writers_def] >>
  `bp_get_ptrs next out = bp_get_ptrs r out` by
    (Cases_on `bp_handle_inst r i` >> fs[Abbr `next`] >>
     metis_tac[bp_handle_inst_other_var_proof]) >>
  simp[] >>
  qpat_x_assum `!j v. _ ==> _ \/ _` (qspecl_then [`j`, `out`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  disj2_tac >> qexists_tac `old` >>
  metis_tac[bp_map_le_trans, IS_PREFIX_TRANS]
QED

Triviality bp_write_history_scan:
  !scan r. EVERY (\i. MEM i insts) scan /\ bp_unique_writers insts /\
    bp_map_wf (bp_vars insts) (bp_allocs insts) r /\ write_history insts r ==>
    write_history insts (SND (bp_process_block r scan))
Proof
  Induct >- simp[bp_process_block_def] >> rpt gen_tac >> simp[] >> strip_tac >>
  Cases_on `bp_handle_inst r h` >> rename1 `bp_handle_inst r h = (changed,next)` >>
  `write_history insts next` by metis_tac[bp_write_history_step, pairTheory.SND] >>
  `bp_map_wf (bp_vars insts) (bp_allocs insts) next` by
    metis_tac[bp_inv_handle, pairTheory.SND] >>
  Cases_on `bp_process_block next scan` >> fs[bp_process_block_def] >>
  first_x_assum (qspec_then `next` mp_tac) >> simp[]
QED

Triviality bp_analyze_write_history:
  ssa_form fn ==> write_history (fn_insts fn) (bp_analyze cfg fn)
Proof
  strip_tac >>
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) (bp_analyze cfg fn) /\
   write_history (fn_insts fn) (bp_analyze cfg fn)` suffices_by simp[] >>
  qspecl_then [`cfg`, `fn`,
    `\r. bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r /\
         write_history (fn_insts fn) r`] mp_tac bp_analyze_invariant >>
  impl_tac
  >- (simp[] >> conj_tac >- simp[bp_get_ptrs_def] >>
      gen_tac >> strip_tac >> conj_tac >- metis_tac[bp_one_pass_inv] >>
      PURE_ONCE_REWRITE_TAC [bp_one_pass_scan] >>
      mp_tac (Q.SPECL [`bp_scan_insts fn cfg.cfg_dfs_pre`, `r`]
        (Q.INST [`insts` |-> `fn_insts fn`] bp_write_history_scan)) >>
      simp[EVERY_MEM, ssa_unique_writers] >>
      metis_tac[bp_scan_insts_member]) >>
  simp[]
QED

Theorem le_bp_analyze_history:
  ssa_form fn ==>
  bp_history (fn_insts fn) (bp_analyze cfg fn)
Proof
  strip_tac >> simp[bp_history_def] >>
  mp_tac (Q.INST [`cfg` |-> `cfg`, `fn` |-> `fn`] bp_analyze_write_history) >>
  metis_tac[]
QED

Theorem le_bp_analyze_write_absorbs:
  bp = bp_analyze cfg fn /\ ssa_form fn /\ MEM i (fn_insts fn) /\
  i.inst_opcode <> PHI /\ bp_inst_output i = SOME out /\ bp_write i bp ps ==>
  bp_get_ptrs (SND (bp_handle_inst bp i)) out = ps
Proof
  strip_tac >> gvs[] >> irule bp_write_absorbs >> simp[] >>
  conj_tac
  >- (qexists_tac `fn_insts fn` >> simp[bp_analyze_write_history]) >>
  qexistsl_tac [`bp_allocs (fn_insts fn)`, `bp_vars (fn_insts fn)`] >>
  irule bp_analyze_invariant >> simp[bp_one_pass_inv]
QED

Overload offsets_in_word[local] = ``
  \ps. !a d. MEM (Ptr a (SOME d)) ps ==> d < dimword (:256)
``

Triviality bp_normalize_offsets_in_word:
  offsets_in_word ps ==> offsets_in_word (bp_normalize ps)
Proof
  strip_tac >> simp[bp_normalize_def, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >>
  Cases_on `nub (MAP ptr_off (FILTER (\p. ptr_base p = ptr_base y) ps))` >> simp[] >>
  rename1 `nub (MAP ptr_off (FILTER (\p. ptr_base p = ptr_base y) ps)) = hd::tl` >>
  Cases_on `tl` >> simp[] >> strip_tac >> gvs[] >>
  `MEM (SOME d) (nub (MAP ptr_off (FILTER (\p. ptr_base p = ptr_base y) ps)))` by
    (ONCE_ASM_REWRITE_TAC [] >> simp[]) >>
  fs[MEM_MAP, MEM_FILTER] >> rename1 `SOME d = ptr_off p` >>
  Cases_on `p` >> gvs[ptr_base_def, ptr_off_def] >> metis_tac[]
QED

Triviality bp_offset_in_word:
  offsets_in_word ps ==> offsets_in_word (MAP (\p. offset_by p delta) ps)
Proof
  simp[MEM_MAP, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rename1 `offset_by p delta` >>
  Cases_on `p` >> rename1 `offset_by (Ptr alloc off) delta` >>
  Cases_on `off` >> Cases_on `delta` >> gvs[offset_by_dimword] >>
  qpat_x_assum `Ptr _ (SOME _) = _` mp_tac >> IF_CASES_TAC >> simp[]
QED

Triviality bp_sub_offset_in_word:
  offsets_in_word ps ==> offsets_in_word (MAP (\p. sub_offset_by p delta) ps)
Proof
  simp[MEM_MAP, PULL_EXISTS] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rename1 `sub_offset_by p delta` >>
  Cases_on `p` >> rename1 `sub_offset_by (Ptr alloc off) delta` >>
  Cases_on `off` >> Cases_on `delta` >> gvs[sub_offset_by_def] >>
  qpat_x_assum `Ptr _ (SOME _) = _` mp_tac >> IF_CASES_TAC >> simp[] >>
  strip_tac >> gvs[] >> res_tac >> decide_tac
QED

Triviality bp_join_offsets_in_word:
  (!v. offsets_in_word (bp_get_ptrs r v)) /\ offsets_in_word ps ==>
  !v. offsets_in_word (bp_get_ptrs (SND (bp_add_possible_ptrs r out ps)) v)
Proof
  strip_tac >>
  `offsets_in_word (bp_normalize (bp_get_ptrs r out ++ ps))` by
    (mp_tac (Q.INST [`ps` |-> `bp_get_ptrs r out ++ ps`] bp_normalize_offsets_in_word) >>
     simp[MEM_APPEND] >> metis_tac[]) >>
  rw[bp_add_possible_ptrs_def, bp_get_ptrs_update] >> metis_tac[]
QED

Triviality bp_step_offsets_in_word:
  (!v. offsets_in_word (bp_get_ptrs r v)) ==>
  !v. offsets_in_word (bp_get_ptrs (SND (bp_handle_inst r i)) v)
Proof
  strip_tac >> Cases_on `bp_inst_output i`
  >- (simp[bp_handle_inst_def] >> first_assum ACCEPT_TAC) >>
  rename1 `bp_inst_output i = SOME out` >>
  Cases_on `i.inst_opcode = PHI`
  >- (simp[bp_handle_inst_def] >>
      mp_tac (Q.INST [`ps` |-> `FLAT (MAP (bp_get_ptrs r) (MAP SND (phi_pairs i.inst_operands)))`]
        bp_join_offsets_in_word) >>
      simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  drule_all bp_nonphi_write_cases >> disch_then (qspec_then `r` strip_assume_tac)
  >- (simp[] >> first_assum ACCEPT_TAC) >>
  drule_all le_bp_write_step >> disch_then SUBST1_TAC >>
  mp_tac (Q.INST [`r` |-> `r`, `out` |-> `out`, `ps` |-> `ps`] bp_join_offsets_in_word) >>
  impl_tac >- (conj_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `bp_write _ _ _` mp_tac >> simp[Once bp_write_cases] >>
  strip_tac >> gvs[ptr_from_alloca_def, bp_offset_in_word, bp_sub_offset_in_word] >>
  metis_tac[bp_offset_in_word, bp_sub_offset_in_word]) >> simp[]
QED

Triviality bp_scan_offsets_in_word:
  !scan r. (!v. offsets_in_word (bp_get_ptrs r v)) ==>
  !v. offsets_in_word (bp_get_ptrs (SND (bp_process_block r scan)) v)
Proof
  Induct >- simp[bp_process_block_def] >> gen_tac >> gen_tac >> strip_tac >>
  Cases_on `bp_handle_inst r h` >> rename1 `bp_handle_inst r h = (changed,next)` >>
  `!v. offsets_in_word (bp_get_ptrs next v)` by
    (mp_tac (Q.INST [`i` |-> `h`] bp_step_offsets_in_word) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `!r. _` (qspec_then `next` mp_tac) >>
  Cases_on `bp_process_block next scan` >> simp[bp_process_block_def] >> metis_tac[]
QED

Theorem le_bp_fixed_offset_in_word:
  ssa_form fn /\ MEM (Ptr a (SOME d)) (bp_get_ptrs (bp_analyze cfg fn) v) ==>
  d < dimword (:256)
Proof
  strip_tac >>
  `!v. offsets_in_word (bp_get_ptrs (bp_analyze cfg fn) v)` suffices_by metis_tac[] >>
  qspecl_then [`cfg`, `fn`, `\r. !v. offsets_in_word (bp_get_ptrs r v)`]
    mp_tac bp_analyze_invariant >>
  `!v. offsets_in_word (bp_get_ptrs FEMPTY v)` by simp[bp_get_ptrs_def] >>
  simp[bp_one_pass_scan] >> metis_tac[bp_scan_offsets_in_word]
QED
