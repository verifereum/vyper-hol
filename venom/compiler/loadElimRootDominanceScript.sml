Theory loadElimRootDominance
Ancestors
  basePtrConvergence basePtrConvergenceOrbit basePtrConvergenceOrder
  basePtrConvergenceTransfer basePtrDefs basePtrProofs loadElimBPWriteHistory
  concretizeAnalysisScan dfgDefs dfgAnalysisProps allocaRemapSSA
  loadElimReachableSSA loadElimReachableNormalize
  loadElimOccurrence loadElimOccurrenceCoverage
  venomWf venomInst venomState cfgDefs memLocDefs list finite_map pred_set
  o1PassContract dominatorProofs dominatorDefs cfgHelpers cfgAnalysisProps
  codegenReadyCompute venomExecProps
  arithmetic combin venomFnInstsProofs rich_list venomWfProps venomInstIdsProps loadElimNormalizeAvailability
  simplifyCfgWfssa venomExecProofs mem2varBlockSimHelpers
  o2RootOccurrence

Theorem le_bp_add_write_singleton:
  i.inst_opcode = ADD /\ i.inst_operands = [Var x; Var y] /\
  bp_write i r [Ptr (Allocation aid) off] ==>
  ((?src_off. bp_get_ptrs r x = [Ptr (Allocation aid) src_off]) /\
   bp_get_ptrs r y = []) \/
  (bp_get_ptrs r x = [] /\
   (?src_off. bp_get_ptrs r y = [Ptr (Allocation aid) src_off]))
Proof
  simp[Once bp_write_cases] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >>
  rename1 `Ptr (Allocation aid) off = offset_by p NONE` >>
  Cases_on `p` >> metis_tac[bp_offset_base, ptr_base_def]
QED

Triviality le_bp_scan_domain[local]:
  FDOM r SUBSET bp_vars scan /\
  (!i. MEM i insts ==> MEM i scan) ==>
  FDOM (SND (bp_process_block r insts)) SUBSET bp_vars scan
Proof
  Cases_on `bp_process_block r insts` >> simp[] >> strip_tac >>
  drule bp_process_block_fdom >>
  fs[SUBSET_DEF, bp_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS,
     inst_defs_def] >>
  metis_tac[]
QED

Theorem le_bp_analyze_scanned_output:
  ssa_form fn /\ bp_get_ptrs (bp_analyze cfg fn) v <> [] ==>
  ?i. MEM i (bp_scan_insts fn cfg.cfg_dfs_pre) /\ MEM v i.inst_outputs
Proof
  strip_tac >>
  `FDOM (bp_analyze cfg fn) SUBSET bp_vars (bp_scan_insts fn cfg.cfg_dfs_pre)` by
    (qspecl_then [`cfg`, `fn`,
       `\r. FDOM r SUBSET bp_vars (bp_scan_insts fn cfg.cfg_dfs_pre)`]
       mp_tac bp_analyze_invariant >>
     simp[bp_one_pass_scan, le_bp_scan_domain]) >>
  `v IN FDOM (bp_analyze cfg fn)` by
    (CCONTR_TAC >> fs[bp_get_ptrs_def, FLOOKUP_DEF]) >>
  fs[SUBSET_DEF, bp_vars_def, MEM_FLAT, MEM_MAP] >> metis_tac[]
QED

Triviality le_bp_handle_flag[local]:
  SND (bp_handle_inst r i) = r ==> FST (bp_handle_inst r i) = F
Proof
  Cases_on `bp_inst_output i` >> simp[bp_handle_inst_def] >>
  qmatch_goalsub_abbrev_tac `bp_add_possible_ptrs r out ps` >>
  simp[bp_add_possible_ptrs_def] >> rpt IF_CASES_TAC >> simp[] >>
  disch_then (mp_tac o AP_TERM ``\m. bp_get_ptrs m (out:string)``) >>
  simp[bp_get_ptrs_update]
QED

Triviality le_bp_block_stable[local]:
  !scan r.
    bp_map_wf (bp_vars all) (bp_allocs all) r /\ bp_unique_writers all /\ EVERY (\i. MEM i all) scan /\
    SND (bp_process_block r scan) = r ==>
    !i. MEM i scan ==> FST (bp_handle_inst r i) = F
Proof
  Induct >- simp[] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  qabbrev_tac `r1 = SND (bp_handle_inst r h)` >>
  `bp_map_wf (bp_vars all) (bp_allocs all) r1 /\ bp_map_le r r1` by
    (simp[Abbr`r1`] >> irule bp_inv_handle >> simp[]) >>
  `SND (bp_process_block r1 scan) = r` by
    (qpat_x_assum `SND (bp_process_block r (h::scan)) = r` mp_tac >>
     Cases_on `bp_handle_inst r h` >>
     rename1 `bp_handle_inst r h = (changed,next)` >>
     Cases_on `bp_process_block next scan` >>
     fs[Abbr`r1`, bp_process_block_def]) >>
  `bp_map_le r1 r` by metis_tac[bp_inv_block] >>
  `r1 = r` by metis_tac[bp_map_rank_mono, bp_map_rank_eq,
                        arithmeticTheory.LESS_EQUAL_ANTISYM] >>
  `FST (bp_handle_inst r h) = F` by
    (irule le_bp_handle_flag >> metis_tac[markerTheory.Abbrev_def]) >>
  rpt strip_tac >> gvs[]
QED

Theorem le_bp_analyze_handle_stable:
  ssa_form fn /\ MEM i (bp_scan_insts fn cfg.cfg_dfs_pre) ==>
  FST (bp_handle_inst (bp_analyze cfg fn) i) = F
Proof
  strip_tac >>
  irule le_bp_block_stable >>
  qexistsl [`fn_insts fn`, `bp_scan_insts fn cfg.cfg_dfs_pre`] >>
  simp[ssa_unique_writers, EVERY_MEM, bp_scan_insts_member,
       GSYM bp_one_pass_scan, bp_analyze_fixpoint] >>
  conj_tac >- metis_tac[bp_scan_insts_member] >>
  irule bp_analyze_invariant >> simp[bp_one_pass_inv]
QED

Theorem le_bp_analyze_nonphi_write:
  bp = bp_analyze cfg fn /\ ssa_form fn /\
  MEM i (fn_insts fn) /\ i.inst_opcode <> PHI /\
  bp_inst_output i = SOME v /\ bp_get_ptrs bp v <> [] ==>
  ?r. bp_map_le r bp /\ bp_write i r (bp_get_ptrs bp v)
Proof
  rpt strip_tac >> drule le_bp_analyze_history >>
  simp[bp_history_def] >> metis_tac[]
QED

Triviality le_bp_base_subset[local]:
  !ps qs. bp_list_le ps qs ==>
    set (MAP ptr_base ps) SUBSET set (MAP ptr_base qs)
Proof
  ho_match_mp_tac bp_list_le_ind >>
  simp[bp_ptr_le_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem le_bp_analyze_nonphi_origin:
  bp = bp_analyze cfg fn /\ ssa_form fn /\
  MEM i (fn_insts fn) /\ i.inst_opcode <> PHI /\
  bp_inst_output i = SOME v /\ MEM p (bp_get_ptrs bp v) ==>
  (MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\
   ptr_base p = Allocation i.inst_id) \/
  ?src. MEM (Var src) i.inst_operands /\
        ptr_base p IN set (MAP ptr_base (bp_get_ptrs bp src))
Proof
  rpt strip_tac >>
  `bp_get_ptrs bp v <> []` by (strip_tac >> fs[]) >>
  drule_all le_bp_analyze_nonphi_write >> strip_tac >>
  `!src. set (MAP ptr_base (bp_get_ptrs r src)) SUBSET
         set (MAP ptr_base (bp_get_ptrs bp src))` by
    (fs[bp_map_le_def] >> metis_tac[le_bp_base_subset]) >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> strip_tac >>
  gvs[ptr_from_alloca_def, ptr_base_def, MEM_MAP, MAP_MAP_o, combinTheory.o_DEF] >>
  fs[SUBSET_DEF, MEM_MAP] >> metis_tac[bp_offset_base, bp_sub_offset_base]
QED

Triviality le_bp_entry[local]:
  wf_function fn ==> ?ebb. entry_block fn = SOME ebb /\ MEM ebb fn.fn_blocks
Proof
  Cases_on `fn.fn_blocks` >>
  simp[wf_function_def, fn_has_entry_def, entry_block_def]
QED

Triviality le_bp_dom_pre_order[local]:
  wf_function fn /\ fn_dominates fn d b /\ d <> b ==>
  ?id ib. INDEX_OF d (cfg_analyze fn).cfg_dfs_pre = SOME id /\
          INDEX_OF b (cfg_analyze fn).cfg_dfs_pre = SOME ib /\ id < ib
Proof
  strip_tac >>
  drule le_bp_entry >> strip_tac >>
  gvs[fn_dominates_cfg_analyze, dominates_def] >>
  metis_tac[dom_pre_order]
QED

Triviality le_bp_phi_predecessor[local]:
  wf_function fn /\ first_block_no_phi fn /\
  MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_opcode = PHI /\ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ==>
  ?p ip ib. fn_cfg_edge fn p bb.bb_label /\
            INDEX_OF p (cfg_analyze fn).cfg_dfs_pre = SOME ip /\
            INDEX_OF bb.bb_label (cfg_analyze fn).cfg_dfs_pre = SOME ib /\
            ip < ib
Proof
  strip_tac >>
  drule le_bp_entry >> strip_tac >>
  `bb <> ebb` by
    (strip_tac >> Cases_on `fn.fn_blocks` >>
     gvs[entry_block_def, first_block_no_phi_def, EVERY_MEM] >> metis_tac[]) >>
  `bb.bb_label <> ebb.bb_label` by
    metis_tac[wf_function_blocks_same_label] >>
  `(cfg_analyze fn).cfg_dfs_pre =
    SND (dfs_pre_walk (build_succs fn.fn_blocks) [] ebb.bb_label)` by
    simp[cfg_analyze_dfs_pre] >>
  mp_tac (Q.SPECL [`build_succs fn.fn_blocks`, `[]`, `ebb.bb_label`,
                   `bb.bb_label`] (CONJUNCT1 dfs_pre_walk_has_pred)) >>
  qpat_x_assum `_ = SND (dfs_pre_walk _ _ _)`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  impl_tac >- simp[cfg_analyze_dfs_pre_distinct] >>
  strip_tac >> qexistsl [`p`, `ip`, `it`] >>
  fs[fn_cfg_edge_cfg_analyze, cfg_analyze_succs]
QED

Triviality le_bp_process_other_var[local]:
  !xs r. EVERY (\i. bp_inst_output i <> SOME v) xs ==>
    bp_get_ptrs (SND (bp_process_block r xs)) v = bp_get_ptrs r v
Proof
  Induct >> simp[bp_process_block_def] >> rpt gen_tac >>
  Cases_on `bp_handle_inst r h` >> simp[] >>
  rename1 `bp_handle_inst r h = (c,r1)` >>
  Cases_on `bp_process_block r1 xs` >> simp[] >> strip_tac >>
  first_x_assum (qspec_then `r1` mp_tac) >> simp[] >>
  metis_tac[bp_handle_inst_other_var_proof]
QED

Triviality le_bp_process_ambiguous[local]:
  !xs r.
    ssa_form fn /\ EVERY (\j. MEM j (fn_insts fn)) xs /\
    MEM i (fn_insts fn) /\ bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r /\
    bp_inst_output i = SOME v /\
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
    i.inst_operands = [Var x; Var y] /\
    bp_get_ptrs r x <> [] /\ bp_get_ptrs r y <> [] ==>
    bp_get_ptrs (SND (bp_process_block r xs)) v = bp_get_ptrs r v
Proof
  Induct >- simp[bp_process_block_def] >>
  rpt gen_tac >> simp[] >> strip_tac >>
  qabbrev_tac `r1 = SND (bp_handle_inst r h)` >>
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r1 /\ bp_map_le r r1` by
    (simp[Abbr`r1`] >> irule bp_inv_handle >> simp[ssa_unique_writers]) >>
  `bp_get_ptrs r1 v = bp_get_ptrs r v` by
    (Cases_on `h = i` >- gvs[Abbr`r1`, bp_handle_inst_def, bp_add_possible_ptrs_def] >>
     `bp_inst_output h <> SOME v` by
       metis_tac[ssa_unique_writers, bp_unique_writers_def] >>
     Cases_on `bp_handle_inst r h` >> gvs[Abbr`r1`] >>
     metis_tac[bp_handle_inst_other_var_proof]) >>
  `bp_get_ptrs r1 x <> [] /\ bp_get_ptrs r1 y <> []` by
    metis_tac[bp_map_le_nonempty] >>
  first_x_assum (qspec_then `r1` mp_tac) >> simp[] >>
  Cases_on `bp_handle_inst r h` >> gvs[Abbr`r1`] >>
  rename1 `bp_handle_inst r h = (c,r1)` >>
  Cases_on `bp_process_block r1 xs` >> simp[bp_process_block_def]
QED

Triviality le_bp_funpow_preserves_empty[local]:
  !n r.
    ssa_form fn /\ bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r /\
    MEM i (fn_insts fn) /\ bp_inst_output i = SOME v /\
    (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\
    i.inst_operands = [Var x; Var y] /\
    bp_get_ptrs r x <> [] /\ bp_get_ptrs r y <> [] /\ bp_get_ptrs r v = [] ==>
    bp_get_ptrs (FUNPOW (\s. SND (bp_one_pass fn order s)) n r) v = []
Proof
  Induct >- simp[] >>
  rpt gen_tac >> strip_tac >> simp[FUNPOW] >>
  first_x_assum irule >>
  qabbrev_tac `r1 = SND (bp_one_pass fn order r)` >>
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r1 /\ bp_map_le r r1` by
    simp[Abbr`r1`, bp_one_pass_inv, bp_one_pass_growth] >>
  `bp_get_ptrs r1 v = bp_get_ptrs r v` by
    (simp_tac bool_ss [Abbr`r1`, bp_one_pass_scan] >>
     irule le_bp_process_ambiguous >>
     qexistsl [`fn`, `i`, `x`, `y`] >>
     simp[EVERY_MEM] >> metis_tac[bp_scan_insts_member]) >>
  metis_tac[bp_map_le_nonempty]
QED

Triviality le_bp_process_scan_prefix[local]:
  ssa_form fn /\ xs ++ ys = bp_scan_insts fn order ==>
  bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) (SND (bp_process_block FEMPTY xs)) /\
  bp_map_le (SND (bp_process_block FEMPTY xs))
            (SND (bp_one_pass fn order FEMPTY))
Proof
  strip_tac >>
  `EVERY (\i. MEM i (fn_insts fn)) xs /\ EVERY (\i. MEM i (fn_insts fn)) ys` by
    (simp[EVERY_MEM] >> metis_tac[bp_scan_insts_member, MEM_APPEND]) >>
  `bp_unique_writers (fn_insts fn)` by simp[ssa_unique_writers] >>
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) (SND (bp_process_block FEMPTY xs))` by
    metis_tac[bp_inv_block, bp_map_wf_empty] >>
  PURE_REWRITE_TAC [bp_one_pass_scan] >>
  qpat_x_assum `xs ++ ys = _` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp[bp_process_block_append] >>
  metis_tac[bp_inv_block]
QED

Triviality le_bp_ambiguous_first_pass[local]:
  ssa_form fn /\
  scan = bp_scan_insts fn cfg.cfg_dfs_pre /\ INDEX_OF i scan = SOME k /\
  bp_inst_output i = SOME v /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [Var x; Var y] /\
  bp_get_ptrs (SND (bp_process_block FEMPTY (TAKE k scan))) x <> [] /\
  bp_get_ptrs (SND (bp_process_block FEMPTY (TAKE k scan))) y <> [] ==>
  bp_get_ptrs (bp_analyze cfg fn) v = []
Proof
  strip_tac >>
  `MEM i (fn_insts fn)` by metis_tac[INDEX_OF_SOME_MEM, bp_scan_insts_member] >>
  `~MEM i (TAKE k scan)` by
    (strip_tac >> pop_assum mp_tac >>
     PURE_REWRITE_TAC [MEM_EL] >> strip_tac >>
     fs[INDEX_OF_eq_SOME, LENGTH_TAKE] >>
     `LENGTH (TAKE k scan) = k` by metis_tac[LESS_IMP_LESS_OR_EQ, listTheory.LENGTH_TAKE] >>
     `n < k` by metis_tac[] >>
     metis_tac[EL_TAKE]) >>
  `EVERY (\j. bp_inst_output j <> SOME v) (TAKE k scan)` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     `MEM j (fn_insts fn)` by metis_tac[rich_listTheory.MEM_TAKE,
                                        bp_scan_insts_member] >>
     metis_tac[ssa_unique_writers, bp_unique_writers_def]) >>
  qabbrev_tac `r0 = SND (bp_process_block FEMPTY (TAKE k scan))` >>
  `bp_get_ptrs r0 v = []` by
    (simp[Abbr`r0`, le_bp_process_other_var, bp_get_ptrs_def]) >>
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) r0 /\
   bp_map_le r0 (SND (bp_one_pass fn cfg.cfg_dfs_pre FEMPTY))` by
    (simp[Abbr`r0`] >> irule le_bp_process_scan_prefix >> simp[] >>
     qexists_tac `DROP k scan` >> simp[]) >>
  qabbrev_tac `r1 = SND (bp_one_pass fn cfg.cfg_dfs_pre FEMPTY)` >>
  `bp_get_ptrs r1 v = []` by
    (`r1 = SND (bp_process_block r0 (DROP k scan))` by
       (simp_tac bool_ss [Abbr`r1`, bp_one_pass_scan] >>
        CONV_TAC (LAND_CONV (RAND_CONV (ONCE_REWRITE_CONV [GSYM (Q.SPECL
          [`k`, `scan`] TAKE_DROP)]))) >>
        PURE_ONCE_REWRITE_TAC[bp_process_block_append] >>
        simp_tac bool_ss [pairTheory.SND, Abbr`r0`] >> simp[]) >>
     `EVERY (\j. MEM j (fn_insts fn)) (DROP k scan)` by
       (simp[EVERY_MEM] >> metis_tac[rich_listTheory.MEM_DROP_IMP, bp_scan_insts_member]) >>
     metis_tac[le_bp_process_ambiguous]) >>
  drule bp_analyze_terminates >> disch_then (qspec_then `cfg` strip_assume_tac) >>
  (mp_tac (Q.SPEC `n` num_CASES) >>
   disch_then (DISJ_CASES_THEN2 SUBST_ALL_TAC
      (qx_choose_then `remaining` SUBST_ALL_TAC)) >- gvs[bp_get_ptrs_def] >>
   qpat_x_assum `bp_analyze cfg fn = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC[FUNPOW] >> BETA_TAC >>
  qpat_assum `Abbrev (r1 = _)`
    (fn th => PURE_ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  mp_tac (Q.SPECL [`remaining`, `r1`] (Q.INST [`order` |-> `cfg.cfg_dfs_pre`, `fn` |-> `fn`,
                `i` |-> `i`, `x` |-> `x`, `y` |-> `y`, `v` |-> `v`]
          le_bp_funpow_preserves_empty)) >>
  impl_tac >- (
     simp[Abbr`r1`, bp_one_pass_inv] >> metis_tac[bp_map_le_nonempty]) >>
   simp[])
QED

Triviality le_bp_scan_block_member[local]:
  !order i. MEM i (bp_scan_insts fn order) ==>
    ?bb. MEM bb fn.fn_blocks /\ MEM bb.bb_label order /\ MEM i bb.bb_instructions
Proof
  Induct >> simp[bp_scan_insts_def] >> rpt gen_tac >>
  Cases_on `FIND (\bb. bb.bb_label = h) fn.fn_blocks` >>
  simp[] >> rpt strip_tac
  >- (first_x_assum drule >> strip_tac >> qexists_tac `bb` >> simp[])
  >- (rename1 `FIND _ _ = SOME bb` >> qexists_tac `bb` >>
      drule bp_find_some_mem >> simp[]) >>
  first_x_assum drule >> strip_tac >> qexists_tac `bb` >> simp[]
QED

Triviality le_bp_scan_distinct[local]:
  !order. wf_function fn /\ ALL_DISTINCT order ==>
    ALL_DISTINCT (bp_scan_insts fn order)
Proof
  Induct >> simp[bp_scan_insts_def] >> rpt strip_tac >>
  Cases_on `FIND (\bb. bb.bb_label = h) fn.fn_blocks` >> simp[] >>
  rename1 `FIND _ _ = SOME bb` >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = h` by (drule bp_find_some_mem >> simp[]) >>
  `ALL_DISTINCT bb.bb_instructions` by
    (irule (INST_TYPE [beta |-> ``:num``] ALL_DISTINCT_MAP) >> qexists_tac `\i. i.inst_id` >>
     irule fn_inst_ids_block_distinct >> qexists_tac `fn` >>
     fs[wf_function_def]) >>
  simp[ALL_DISTINCT_APPEND] >> rpt strip_tac >>
  drule le_bp_scan_block_member >> strip_tac >>
  `bb = bb'` by metis_tac[wf_function_instruction_block] >> gvs[]
QED

Triviality le_bp_scan_append[local]:
  !xs ys. bp_scan_insts fn (xs ++ ys) =
    bp_scan_insts fn xs ++ bp_scan_insts fn ys
Proof
  Induct >> simp[bp_scan_insts_def, APPEND_ASSOC]
QED

Triviality le_bp_scan_at_block[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  INDEX_OF bb.bb_label order = SOME k ==>
  bp_scan_insts fn order =
    bp_scan_insts fn (TAKE k order) ++ bb.bb_instructions ++
    bp_scan_insts fn (DROP (SUC k) order)
Proof
  strip_tac >>
  `k < LENGTH order /\ EL k order = bb.bb_label` by fs[INDEX_OF_eq_SOME] >>
  `FIND (\b. b.bb_label = bb.bb_label) fn.fn_blocks = SOME bb` by
    (simp[GSYM lookup_block_def] >>
     irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `order = TAKE k order ++ ([bb.bb_label] ++ DROP (SUC k) order)` by
    metis_tac[TAKE_DROP_SUC, APPEND_ASSOC] >>
  qpat_x_assum `order = TAKE k order ++ _` (fn th =>
    CONV_TAC (LAND_CONV (RAND_CONV (K th)))) >>
  simp[le_bp_scan_append, bp_scan_insts_def]
QED

Triviality le_bp_scan_inst_index[local]:
  wf_function fn /\ ALL_DISTINCT order /\ MEM bb fn.fn_blocks /\
  INDEX_OF bb.bb_label order = SOME k /\ j < LENGTH bb.bb_instructions ==>
  INDEX_OF (EL j bb.bb_instructions) (bp_scan_insts fn order) =
    SOME (LENGTH (bp_scan_insts fn (TAKE k order)) + j)
Proof
  strip_tac >>
  `ALL_DISTINCT (bp_scan_insts fn order)` by simp[le_bp_scan_distinct] >>
  `(LENGTH (bp_scan_insts fn (TAKE k order)) + j) <
      LENGTH (bp_scan_insts fn order) /\
   EL (LENGTH (bp_scan_insts fn (TAKE k order)) + j) (bp_scan_insts fn order) =
      EL j bb.bb_instructions` by
    (drule_all le_bp_scan_at_block >>
     disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[EL_APPEND_EQN]) >>
  metis_tac[ALL_DISTINCT_INDEX_OF_EL]
QED

Triviality le_bp_scan_index_lt[local]:
  wf_function fn /\ ALL_DISTINCT order /\
  MEM a fn.fn_blocks /\ MEM b fn.fn_blocks /\
  INDEX_OF a.bb_label order = SOME ka /\ INDEX_OF b.bb_label order = SOME kb /\
  m < LENGTH a.bb_instructions /\ n < LENGTH b.bb_instructions /\
  (ka < kb \/ (a = b /\ m < n)) ==>
  ?im jn. INDEX_OF (EL m a.bb_instructions) (bp_scan_insts fn order) = SOME im /\
          INDEX_OF (EL n b.bb_instructions) (bp_scan_insts fn order) = SOME jn /\
          im < jn
Proof
  strip_tac
  >- (qexistsl [`LENGTH (bp_scan_insts fn (TAKE ka order)) + m`,
                `LENGTH (bp_scan_insts fn (TAKE kb order)) + n`] >>
      simp[le_bp_scan_inst_index] >>
      `TAKE kb order = TAKE ka order ++
         ([a.bb_label] ++ TAKE (kb - SUC ka) (DROP (SUC ka) order))` by
        (`kb = SUC ka + (kb - SUC ka)` by simp[] >>
         qpat_x_assum `kb = _` (fn th => CONV_TAC (LAND_CONV
           (RATOR_CONV (RAND_CONV (K th))))) >>
         PURE_ONCE_REWRITE_TAC[TAKE_SUM] >>
         `ka < LENGTH order /\ EL ka order = a.bb_label` by fs[INDEX_OF_eq_SOME] >>
         simp[ADD1, TAKE_EL_SNOC, SNOC_APPEND, APPEND_ASSOC]) >>
      `FIND (\b. b.bb_label = a.bb_label) fn.fn_blocks = SOME a` by
        (simp[GSYM lookup_block_def] >> irule MEM_lookup_block >>
         fs[wf_function_def, fn_labels_def]) >>
      qpat_x_assum `TAKE kb order = _` (fn th => PURE_REWRITE_TAC [th]) >>
      simp[le_bp_scan_append, bp_scan_insts_def]) >>
  gvs[] >>
  `m < LENGTH a.bb_instructions` by decide_tac >>
  qexistsl [`LENGTH (bp_scan_insts fn (TAKE ka order)) + m`,
            `LENGTH (bp_scan_insts fn (TAKE ka order)) + n`] >>
  simp[le_bp_scan_inst_index]
QED

Triviality le_bp_write_replay[local]:
  bp_write i old ps /\ ps <> [] /\ bp_map_le old bp /\
  (!u. MEM (Var u) i.inst_operands /\ bp_get_ptrs bp u <> [] ==>
       bp_get_ptrs r u <> []) /\
  (!x y. i.inst_operands = [Var x; Var y] ==>
         bp_get_ptrs r x = [] \/ bp_get_ptrs r y = []) ==>
  ?qs. qs <> [] /\ bp_write i r qs
Proof
  simp[Once bp_write_cases] >> strip_tac >>
  gvs[] >>
  simp[Once bp_write_cases] >>
  metis_tac[bp_map_le_nonempty, MAP_EQ_NIL]
QED

Triviality le_bp_reachable_preorder[local]:
  wf_function fn ==>
  (MEM b (cfg_analyze fn).cfg_dfs_pre <=> fn_reachable fn b)
Proof
  strip_tac >> drule cfg_analyze_reachable_sets >>
  simp[GSYM fn_reachable_cfg_analyze, EXTENSION] >>
  strip_tac >> res_tac >> metis_tac[]
QED

Triviality le_bp_available_scan_before[local]:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
  def_available_at fn bb (SOME i) v ==>
  ?di m n. dfg_get_def (dfg_build_function fn) v = SOME di /\
    INDEX_OF di (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) = SOME m /\
    INDEX_OF i (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) = SOME n /\ m < n
Proof
  simp[def_available_at_def] >> strip_tac >>
  rename1 `MEM di db.bb_instructions` >>
  `dfg_get_def (dfg_build_function fn) v = SOME di` by
    (irule le_ssa_output_def >> metis_tac[mem_fn_insts_intro]) >>
  qexists_tac `di` >> simp[] >>
  `ALL_DISTINCT (cfg_analyze fn).cfg_dfs_pre` by simp[cfg_analyze_dfs_pre_distinct] >>
  Cases_on `db = bb`
  >- (gvs[] >>
      `?kb. INDEX_OF bb.bb_label (cfg_analyze fn).cfg_dfs_pre = SOME kb` by
        metis_tac[INDEX_OF_eq_NONE, optionTheory.option_nchotomy] >>
      irule le_bp_scan_index_lt >>
      simp[] >> metis_tac[LESS_TRANS]) >>
  `db.bb_label <> bb.bb_label` by metis_tac[wf_function_blocks_same_label] >>
  drule_all le_bp_dom_pre_order >> strip_tac >>
  qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  qpat_x_assum `MEM di db.bb_instructions` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  gvs[] >> irule le_bp_scan_index_lt >> simp[] >> metis_tac[]
QED

Triviality le_bp_available_assign_ptrs:
  wf_function fn /\ ssa_form fn /\ MEM bb fn.fn_blocks /\
  MEM inst bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  def_available_at fn bb (SOME inst) v /\
  dfg_get_def (dfg_build_function fn) v = SOME di /\
  di.inst_opcode = ASSIGN /\ di.inst_operands = [Var src] /\
  di.inst_outputs = [v] /\ bp = bp_analyze (cfg_analyze fn) fn ==>
  bp_get_ptrs bp v = bp_get_ptrs bp src
Proof
  strip_tac >>
  `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by metis_tac[le_bp_reachable_preorder] >>
  drule_all le_bp_available_scan_before >>
  disch_then (qx_choose_then `writer` strip_assume_tac) >>
  `writer = di` by metis_tac[optionTheory.SOME_11] >>
  `MEM di (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre)` by
    metis_tac[INDEX_OF_SOME_MEM] >>
  `bp_inst_output di = SOME v` by simp[bp_inst_output_def, inst_output_def, oHD_def] >>
  `bp_write di bp (bp_get_ptrs bp src)` by metis_tac[bp_write_rules] >>
  `FST (bp_handle_inst bp di) = F` by metis_tac[le_bp_analyze_handle_stable] >>
  `MEM di (fn_insts fn)` by metis_tac[bp_scan_insts_member] >>
  `di.inst_opcode <> PHI` by simp[] >>
  metis_tac[le_bp_analyze_write_absorbs, bp_handle_inst_stable_ptrs]
QED

Theorem le_available_normalize_ptrs:
  !dfg visited op v.
  dfg = dfg_build_function fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\ fn_reachable fn bb.bb_label /\
  (!u. op = Var u ==> def_available_at fn bb (SOME inst) u) /\
  normalize_operand dfg visited op = Var v ==>
  ?u. op = Var u /\ bp_get_ptrs bp u = bp_get_ptrs bp v
Proof
  recInduct normalize_operand_ind >> rpt conj_tac
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `MEM v visited` >- gvs[Once normalize_operand_def] >>
      Cases_on `FLOOKUP dfg.dfg_defs v` >- gvs[Once normalize_operand_def] >>
      rename1 `FLOOKUP dfg.dfg_defs v = SOME di` >>
      reverse (Cases_on `di.inst_opcode = ASSIGN`)
      >- gvs[Once normalize_operand_def] >>
      Cases_on `di.inst_operands` >- gvs[Once normalize_operand_def] >>
      Cases_on `t` >> gvs[Once normalize_operand_def] >>
      Cases_on `h` >> gvs[Once normalize_operand_def] >>
      rename1 `di.inst_operands = [Var src]` >>
      `dfg_get_def (dfg_build_function fn) v = SOME di` by simp[dfg_get_def_def] >>
      drule dfg_build_function_correct >> strip_tac >>
      `?db. MEM db fn.fn_blocks /\ MEM di db.bb_instructions` by
        metis_tac[fn_insts_mem_block] >>
      `inst_wf di` by metis_tac[fn_inst_wf_def] >>
      `di.inst_outputs = [v]` by
        (fs[inst_wf_def] >> Cases_on `di.inst_outputs` >> gvs[] >>
         Cases_on `t` >> gvs[]) >>
      `ssa_form fn` by metis_tac[le_reachable_ssa_unique] >>
      `fn_reachable fn db.bb_label` by
        metis_tac[le_available_definition_reachable, MEM] >>
      `def_available_at fn db (SOME di) src` by
        (irule le_reachable_ssa_ordinary_available >> simp[]) >>
      `def_available_at fn bb (SOME inst) src` by
        (irule le_available_via_definition >> simp[] >>
         qexistsl [`db`, `di`, `v`] >> simp[]) >>
      `bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v =
       bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) src` by
        metis_tac[le_bp_available_assign_ptrs] >>
      metis_tac[])
  >- simp[normalize_operand_def]
  >- simp[normalize_operand_def]
QED

Triviality le_bp_phi_scan_before[local]:
  wf_function fn /\ wf_ssa fn /\ first_block_no_phi fn /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
  i.inst_opcode = PHI ==>
  ?pred v di m n. MEM (pred,v) (phi_pairs i.inst_operands) /\
    dfg_get_def (dfg_build_function fn) v = SOME di /\
    INDEX_OF di (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) = SOME m /\
    INDEX_OF i (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) = SOME n /\ m < n
Proof
  strip_tac >> drule_all le_bp_phi_predecessor >> strip_tac >>
  `le_reachable_ssa fn` by metis_tac[le_wf_ssa_reachable] >>
  `?v. MEM (p,v) (phi_pairs i.inst_operands)` by
    (drule_all le_reachable_ssa_phi_edges >>
     simp[] >> metis_tac[pairTheory.PAIR]) >>
  `fn_reachable fn p` by metis_tac[le_bp_reachable_preorder, INDEX_OF_SOME_MEM] >>
  drule_all le_reachable_ssa_phi_available >>
  simp[def_available_at_def] >> strip_tac >>
  rename1 `MEM di db.bb_instructions` >>
  `dfg_get_def (dfg_build_function fn) v = SOME di` by
    (irule le_ssa_output_def >>
     metis_tac[mem_fn_insts_intro, le_reachable_ssa_unique]) >>
  qexistsl [`p`, `v`, `di`] >> simp[] >>
  `?kd. INDEX_OF db.bb_label (cfg_analyze fn).cfg_dfs_pre = SOME kd /\ kd < ib` by
    (Cases_on `db.bb_label = p` >- metis_tac[] >>
     `fn_dominates fn db.bb_label p` by metis_tac[] >>
     drule_all le_bp_dom_pre_order >> strip_tac >>
     metis_tac[LESS_TRANS, optionTheory.SOME_11]) >>
  `ALL_DISTINCT (cfg_analyze fn).cfg_dfs_pre` by simp[cfg_analyze_dfs_pre_distinct] >>
  qpat_x_assum `MEM i bb.bb_instructions` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  qpat_x_assum `MEM di db.bb_instructions` (strip_assume_tac o REWRITE_RULE[MEM_EL]) >>
  gvs[] >> irule le_bp_scan_index_lt >> simp[] >> metis_tac[]
QED

Triviality le_bp_prefix_grow[local]:
  ssa_form fn /\ scan = bp_scan_insts fn order /\ m <= n ==>
  bp_map_le (SND (bp_process_block FEMPTY (TAKE m scan)))
            (SND (bp_process_block FEMPTY (TAKE n scan)))
Proof
  strip_tac >>
  `n = m + (n - m)` by simp[] >>
  `TAKE n scan = TAKE m scan ++ TAKE (n - m) (DROP m scan)` by
    (qpat_x_assum `n = _`
      (fn th => CONV_TAC (LAND_CONV (RATOR_CONV (RAND_CONV (K th))))) >>
     REWRITE_TAC[TAKE_SUM]) >>
  `EVERY (\i. MEM i (fn_insts fn)) (TAKE (n - m) (DROP m scan))` by
    (simp[EVERY_MEM] >> metis_tac[rich_listTheory.MEM_TAKE,
                                rich_listTheory.MEM_DROP_IMP, bp_scan_insts_member]) >>
  `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) (SND (bp_process_block FEMPTY (TAKE m scan)))` by
    (mp_tac (Q.INST [`xs` |-> `TAKE m scan`, `ys` |-> `DROP m scan`]
       le_bp_process_scan_prefix) >> simp[]) >>
  qpat_x_assum `TAKE n scan = _` (fn th => PURE_REWRITE_TAC [th]) >>
  simp[bp_process_block_append] >>
  metis_tac[bp_inv_block, ssa_unique_writers]
QED

Triviality le_bp_analyze_scan_writer[local]:
  ssa_form fn /\ bp_get_ptrs (bp_analyze cfg fn) w <> [] ==>
  ?i. MEM i (bp_scan_insts fn cfg.cfg_dfs_pre) /\ bp_inst_output i = SOME w
Proof
  strip_tac >> CCONTR_TAC >>
  `EVERY (\i. bp_inst_output i <> SOME w) (bp_scan_insts fn cfg.cfg_dfs_pre)` by
    (simp[EVERY_MEM] >> metis_tac[]) >>
  `bp_get_ptrs (bp_analyze cfg fn) w = []` suffices_by simp[] >>
  mp_tac (Q.SPECL [`cfg`, `fn`, `\r. bp_get_ptrs r w = []`] bp_analyze_invariant) >>
  simp[bp_one_pass_scan, le_bp_process_other_var, bp_get_ptrs_def] >>
  simp[GSYM bp_get_ptrs_def, bp_one_pass_scan, le_bp_process_other_var]
QED

Triviality le_bp_guard_nonempty[local]:
  ~bp_may_include_untracked_root dfg bp visited w ==>
  bp_get_ptrs bp w <> []
Proof
  simp[Once bp_may_include_untracked_root_def] >> metis_tac[]
QED

Theorem le_bp_guard_operand:
  ~bp_may_include_untracked_root dfg bp visited w /\ dfg_get_def dfg w = SOME i /\
  bp_get_ptrs bp u <> [] /\ MEM (Var u) i.inst_operands /\
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB) ==>
  ~bp_may_include_untracked_root dfg bp (w::visited) u
Proof
  strip_tac >>
  qpat_x_assum `~bp_may_include_untracked_root _ _ _ _` mp_tac >>
  simp[Once bp_may_include_untracked_root_def, EXISTS_MEM]
  >- (Cases_on `i.inst_operands` >> fs[] >> Cases_on `h` >> fs[] >>
      Cases_on `t` >> fs[]) >>
  metis_tac[operand_var_in_inst_uses]
QED

Triviality le_bp_guard_phi[local]:
  ~bp_may_include_untracked_root dfg bp visited w /\ dfg_get_def dfg w = SOME i /\
  i.inst_opcode = PHI /\ MEM (pred,u) (phi_pairs i.inst_operands) ==>
  ~bp_may_include_untracked_root dfg bp (w::visited) u
Proof
  simp[Once bp_may_include_untracked_root_def] >>
  rpt strip_tac >> gvs[AllCaseEqs(), EXISTS_MEM, MEM_MAP] >> metis_tac[pairTheory.SND]
QED

Triviality le_bp_join_nonempty[local]:
  ps <> [] ==> bp_get_ptrs (SND (bp_add_possible_ptrs r out ps)) out <> []
Proof
  strip_tac >> simp[bp_add_possible_ptrs_def] >>
  IF_CASES_TAC >> gvs[bp_get_ptrs_update, bp_normalize_eq_nil] >>
  strip_tac >> fs[bp_normalize_eq_nil]
QED

Triviality le_bp_phi_write_nonempty[local]:
  bp_inst_output i = SOME w /\ i.inst_opcode = PHI /\
  MEM (pred,u) (phi_pairs i.inst_operands) /\ bp_get_ptrs r u <> [] ==>
  bp_get_ptrs (SND (bp_handle_inst r i)) w <> []
Proof
  strip_tac >>
  `FLAT (MAP (bp_get_ptrs r) (MAP SND (phi_pairs i.inst_operands))) <> []` by
    (Cases_on `bp_get_ptrs r u` >> fs[] >>
     `MEM h (FLAT (MAP (bp_get_ptrs r) (MAP SND (phi_pairs i.inst_operands))))` by
       (simp[MEM_FLAT, MEM_MAP] >> metis_tac[pairTheory.SND, MEM]) >>
     metis_tac[MEM]) >>
  gvs[bp_handle_inst_def] >> irule le_bp_join_nonempty >> simp[]
QED

Theorem le_bp_tracked_first_pass:
  !k w i visited.
    wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
    scan = bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre /\
    bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
    ~bp_may_include_untracked_root dfg bp visited w /\
    dfg_get_def dfg w = SOME i /\ INDEX_OF i scan = SOME k ==>
    bp_get_ptrs (SND (bp_process_block FEMPTY (TAKE (SUC k) scan))) w <> []
Proof
  ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> disch_tac >>
  rpt gen_tac >> strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `bp_get_ptrs bp w <> []` by metis_tac[le_bp_guard_nonempty] >>
  `MEM i scan` by metis_tac[INDEX_OF_SOME_MEM] >>
  `MEM i (fn_insts fn)` by metis_tac[bp_scan_insts_member] >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
        MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
    metis_tac[le_bp_scan_block_member] >>
  `bp_inst_output i = SOME w` by
    (`?j. MEM j scan /\ bp_inst_output j = SOME w` by
       metis_tac[le_bp_analyze_scan_writer] >>
     `MEM w i.inst_outputs /\ MEM w j.inst_outputs /\ MEM j (fn_insts fn)` by
       metis_tac[dfg_build_function_correct, bp_inst_output_member, bp_scan_insts_member] >>
     metis_tac[ssa_unique_output]) >>
  qabbrev_tac `r = SND (bp_process_block FEMPTY (TAKE k scan))` >>
  `TAKE (SUC k) scan = TAKE k scan ++ [i]` by
    (fs[INDEX_OF_eq_SOME] >>
     simp_tac bool_ss [ADD1] >> metis_tac[TAKE_EL_SNOC, SNOC_APPEND]) >>
  qpat_x_assum `TAKE (SUC k) scan = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp_tac bool_ss [Once bp_process_block_append, pairTheory.SND] >>
  `bp_get_ptrs (SND (bp_handle_inst r i)) w <> []` suffices_by
    (Cases_on `bp_handle_inst r i` >> gvs[bp_process_block_def, Abbr`r`]) >>
  Cases_on `MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- (gvs[bp_handle_inst_def] >> irule le_bp_join_nonempty >> simp[]) >>
  `!m u j. m < k /\ dfg_get_def dfg u = SOME j /\ INDEX_OF j scan = SOME m /\
           ~bp_may_include_untracked_root dfg bp (w::visited) u ==>
           bp_get_ptrs r u <> []` by
    (rpt strip_tac >>
     `bp_get_ptrs (SND (bp_process_block FEMPTY (TAKE (SUC m) scan))) u <> []` by
       (first_x_assum (qspec_then `m` mp_tac) >>
        simp[] >> disch_then (qspecl_then [`u`, `j`, `w::visited`] mp_tac) >>
        gvs[]) >>
     `bp_map_le (SND (bp_process_block FEMPTY (TAKE (SUC m) scan))) r` by
       (simp[Abbr`r`] >> irule le_bp_prefix_grow >>
        simp[] >> metis_tac[LESS_EQ]) >>
     metis_tac[bp_map_le_nonempty]) >>
  Cases_on `i.inst_opcode = PHI`
  >- (drule_all le_bp_phi_scan_before >> strip_tac >>
      `n = k /\ ~bp_may_include_untracked_root dfg bp (w::visited) v` by
        metis_tac[optionTheory.SOME_11, le_bp_guard_phi] >>
      `bp_get_ptrs r v <> []` by metis_tac[] >>
      metis_tac[le_bp_phi_write_nonempty]) >>
  `?old. bp_map_le old bp /\ bp_write i old (bp_get_ptrs bp w)` by
    metis_tac[le_bp_analyze_nonphi_write] >>
  `i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB` by
    (qpat_x_assum `bp_write _ _ _` mp_tac >> simp[Once bp_write_cases] >>
     strip_tac >> simp[]) >>
  `!u. MEM (Var u) i.inst_operands /\ bp_get_ptrs bp u <> [] ==> bp_get_ptrs r u <> []` by
    (rpt strip_tac >>
     `def_available_at fn bb (SOME i) u` by
       (irule le_reachable_ssa_ordinary_available >>
        metis_tac[le_wf_ssa_reachable, le_bp_reachable_preorder]) >>
     drule_all le_bp_available_scan_before >> strip_tac >>
     `n = k /\ ~bp_may_include_untracked_root dfg bp (w::visited) u` by
       metis_tac[optionTheory.SOME_11, le_bp_guard_operand] >>
     metis_tac[]) >>
  `!x y. i.inst_operands = [Var x; Var y] ==>
         bp_get_ptrs r x = [] \/ bp_get_ptrs r y = []` by
    (rpt strip_tac >>
     `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by
       (qpat_x_assum `bp_write _ _ _` mp_tac >> simp[Once bp_write_cases] >>
     strip_tac >> simp[]) >>
     CCONTR_TAC >> fs[] >>
     `bp_get_ptrs bp w = []` by
       (qpat_assum `bp = bp_analyze _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        mp_tac (Q.INST [`fn` |-> `fn`, `cfg` |-> `cfg_analyze fn`,
                        `scan` |-> `scan`, `k` |-> `k`, `i` |-> `i`,
                        `x` |-> `x`, `y` |-> `y`, `v` |-> `w`]
                 le_bp_ambiguous_first_pass) >>
        gvs[Abbr`r`]) >>
     fs[]) >>
  drule_all le_bp_write_replay >> strip_tac >>
  drule_all le_bp_write_step >> disch_then SUBST1_TAC >>
  irule le_bp_join_nonempty >> simp[]
QED

Triviality le_bp_unambiguous_operands[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  dfg_get_def dfg w = SOME i /\ bp_inst_output i = SOME w /\
  ~bp_may_include_untracked_root dfg bp visited w /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [Var x; Var y] ==>
  bp_get_ptrs bp x = [] \/ bp_get_ptrs bp y = []
Proof
  strip_tac >> CCONTR_TAC >> fs[] >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `bp_get_ptrs bp w <> []` by metis_tac[le_bp_guard_nonempty] >>
  qabbrev_tac `cfg = cfg_analyze fn` >>
  qabbrev_tac `scan = bp_scan_insts fn cfg.cfg_dfs_pre` >>
  `bp_inst_output i = SOME w` by simp[] >>
  `MEM i scan` by
    (`?j. MEM j scan /\ bp_inst_output j = SOME w` by
       metis_tac[le_bp_analyze_scan_writer, markerTheory.Abbrev_def] >>
     `MEM j (fn_insts fn) /\ MEM i (fn_insts fn)` by
       metis_tac[bp_scan_insts_member, dfg_build_function_correct,
                 markerTheory.Abbrev_def] >>
     metis_tac[ssa_unique_writers, bp_unique_writers_def]) >>
  `?bb. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\
        MEM bb.bb_label cfg.cfg_dfs_pre` by
    metis_tac[le_bp_scan_block_member, markerTheory.Abbrev_def] >>
  `?k. INDEX_OF i scan = SOME k` by
    metis_tac[INDEX_OF_eq_NONE, optionTheory.option_nchotomy] >>
  `!u. MEM (Var u) i.inst_operands /\ bp_get_ptrs bp u <> [] ==>
       bp_get_ptrs (SND (bp_process_block FEMPTY (TAKE k scan))) u <> []` by
    (rpt gen_tac >> strip_tac >>
     `fn_reachable fn bb.bb_label` by simp[GSYM le_bp_reachable_preorder, Abbr`cfg`] >>
     `def_available_at fn bb (SOME i) u` by
       (irule le_reachable_ssa_ordinary_available >> simp[] >>
        metis_tac[le_wf_ssa_reachable]) >>
     `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by metis_tac[markerTheory.Abbrev_def] >>
     drule_all le_bp_available_scan_before >> strip_tac >>
     `m < k /\ dfg_get_def dfg u = SOME di /\ INDEX_OF di scan = SOME m` by
       (gvs[Abbr`scan`, Abbr`cfg`] >> metis_tac[]) >>
     `~bp_may_include_untracked_root dfg bp (w::visited) u` by
       metis_tac[le_bp_guard_operand] >>
     `bp_get_ptrs (SND (bp_process_block FEMPTY (TAKE (SUC m) scan))) u <> []` by
       (irule le_bp_tracked_first_pass >> simp[Abbr`cfg`, Abbr`scan`] >>
        metis_tac[]) >>
     `bp_map_le (SND (bp_process_block FEMPTY (TAKE (SUC m) scan)))
                (SND (bp_process_block FEMPTY (TAKE k scan)))` by
       (irule le_bp_prefix_grow >> metis_tac[markerTheory.Abbrev_def, LESS_EQ]) >>
     metis_tac[bp_map_le_nonempty]) >>
  `bp_get_ptrs (bp_analyze cfg fn) w = []` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `cfg` |-> `cfg`, `scan` |-> `scan`,
                    `k` |-> `k`, `i` |-> `i`, `v` |-> `w`, `x` |-> `x`, `y` |-> `y`]
             le_bp_ambiguous_first_pass) >>
     simp[Abbr`scan`] >> gvs[]) >>
  gvs[Abbr`cfg`]
QED

Theorem le_bp_nonphi_final_write:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  dfg_get_def dfg w = SOME i /\ bp_inst_output i = SOME w /\ i.inst_opcode <> PHI /\
  ~bp_may_include_untracked_root dfg bp visited w ==>
  bp_write i bp (bp_get_ptrs bp w)
Proof
  strip_tac >>
  `ssa_form fn /\ bp_get_ptrs bp w <> []` by
    metis_tac[wf_ssa_def, le_bp_guard_nonempty] >>
  `?j. MEM j (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) /\
       bp_inst_output j = SOME w` by metis_tac[le_bp_analyze_scan_writer] >>
  `MEM i (fn_insts fn)` by metis_tac[dfg_build_function_correct] >>
  `i = j` by metis_tac[bp_scan_insts_member, ssa_unique_writers, bp_unique_writers_def] >>
  `FST (bp_handle_inst bp i) = F` by metis_tac[le_bp_analyze_handle_stable] >>
  `?old. bp_map_le old bp /\ bp_write i old (bp_get_ptrs bp w)` by
    metis_tac[le_bp_analyze_nonphi_write] >>
  Cases_on `MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- (`bp_write i bp [ptr_from_alloca i]` by metis_tac[bp_write_rules] >>
      `bp_get_ptrs bp w = [ptr_from_alloca i]` by
        metis_tac[le_bp_analyze_write_absorbs, bp_handle_inst_stable_ptrs] >>
      gvs[]) >>
  `!x y. i.inst_operands = [Var x; Var y] ==>
        bp_get_ptrs bp x = [] \/ bp_get_ptrs bp y = []` by
    (rpt strip_tac >>
     `i.inst_opcode = ADD \/ i.inst_opcode = SUB` by
       (qpat_x_assum `bp_write _ _ _` mp_tac >> simp[Once bp_write_cases] >>
        strip_tac >> simp[]) >>
     metis_tac[le_bp_unambiguous_operands]) >>
  mp_tac (Q.INST [`r` |-> `bp`, `bp` |-> `bp`, `old` |-> `old`,
                 `i` |-> `i`, `ps` |-> `bp_get_ptrs bp w`] le_bp_write_replay) >>
  simp[] >> strip_tac >>
  `bp_get_ptrs bp w = qs` by
    metis_tac[le_bp_analyze_write_absorbs, bp_handle_inst_stable_ptrs] >>
  gvs[]
QED

Theorem le_bp_tracked_arithmetic_image:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  dfg_get_def dfg w = SOME i /\ bp_inst_output i = SOME w /\
  ~bp_may_include_untracked_root dfg bp visited w /\
  (i.inst_opcode = ADD \/ i.inst_opcode = SUB) /\ i.inst_operands = [Var x; Var y] ==>
  (bp_get_ptrs bp x <> [] /\ bp_get_ptrs bp y = [] /\
   bp_get_ptrs bp w = MAP (\p. offset_by p NONE) (bp_get_ptrs bp x)) \/
  (i.inst_opcode = ADD /\ bp_get_ptrs bp x = [] /\ bp_get_ptrs bp y <> [] /\
   bp_get_ptrs bp w = MAP (\p. offset_by p NONE) (bp_get_ptrs bp y))
Proof
  strip_tac >>
  `bp_write i bp (bp_get_ptrs bp w)` by
    (irule le_bp_nonphi_final_write >> simp[] >> metis_tac[]) >>
  qpat_x_assum `bp_write _ _ _` mp_tac >>
  simp[Once bp_write_cases] >> metis_tac[]
QED


Triviality le_bp_nonphi_singleton[local]:
  bp_write i bp [Ptr (Allocation aid) off] ==>
  (MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ i.inst_id = aid) \/
  ?src o'. MEM (Var src) i.inst_operands /\ bp_get_ptrs bp src = [Ptr (Allocation aid) o']
Proof
  simp[Once bp_write_cases, ptr_from_alloca_def] >> strip_tac >>
  gvs[]
  >- metis_tac[] >>
  Cases_on `p` >> metis_tac[bp_offset_base, bp_sub_offset_base, ptr_base_def]
QED

Triviality le_bp_phi_singleton[local]:
  bp_map_wf V A bp /\ FST (bp_handle_inst bp i) = F /\
  i.inst_opcode = PHI /\ bp_inst_output i = SOME w /\
  bp_get_ptrs bp w = [Ptr (Allocation aid) off] /\
  MEM (pred,u) (phi_pairs i.inst_operands) /\ bp_get_ptrs bp u <> [] ==>
  ?o'. bp_get_ptrs bp u = [Ptr (Allocation aid) o']
Proof
  strip_tac >>
  `MEM u (MAP SND (phi_pairs i.inst_operands))` by
    (simp[MEM_MAP] >> metis_tac[pairTheory.SND]) >>
  `!p. MEM p (bp_get_ptrs bp u) ==> ptr_base p = Allocation aid` by
    (rpt strip_tac >>
     `inst_output i = SOME w` by gvs[] >>
     drule_all bp_handle_inst_phi_stable >>
     Cases_on `p` >> simp[ptr_base_def] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP ptr_base (bp_get_ptrs bp u))` by fs[bp_map_wf_def] >>
  Cases_on `bp_get_ptrs bp u` >> fs[] >>
  rename1 `bp_get_ptrs bp u = h::t` >>
  `ptr_base h = Allocation aid /\ EVERY (\p. ptr_base p = Allocation aid) t` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `t` >> gvs[MEM_MAP] >>
  Cases_on `h` >> gvs[ptr_base_def] >> metis_tac[]
QED

Theorem le_bp_tracked_singleton_origin:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  ~bp_may_include_untracked_root dfg bp visited w /\
  bp_get_ptrs bp w = [Ptr (Allocation aid) off] ==>
  ?i. dfg_get_def dfg w = SOME i /\ bp_inst_output i = SOME w /\
   ((MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP] /\ i.inst_id = aid) \/
    (i.inst_opcode <> PHI /\
     ?src o'. MEM (Var src) i.inst_operands /\
              ~bp_may_include_untracked_root dfg bp (w::visited) src /\
              bp_get_ptrs bp src = [Ptr (Allocation aid) o']) \/
    (i.inst_opcode = PHI /\
     !pred src. MEM (pred,src) (phi_pairs i.inst_operands) ==>
       ?o'. ~bp_may_include_untracked_root dfg bp (w::visited) src /\
            bp_get_ptrs bp src = [Ptr (Allocation aid) o']))
Proof
  strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `?i. MEM i (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) /\
       bp_inst_output i = SOME w` by
    (irule le_bp_analyze_scan_writer >> gvs[]) >>
  `MEM i (fn_insts fn)` by metis_tac[bp_scan_insts_member] >>
  `dfg_get_def dfg w = SOME i` by
    metis_tac[le_ssa_output_def, bp_inst_output_member] >>
  qexists_tac `i` >> simp[] >>
  Cases_on `i.inst_opcode = PHI`
  >- (simp[] >> rpt gen_tac >> strip_tac >>
      `~bp_may_include_untracked_root dfg bp (w::visited) src` by
        metis_tac[le_bp_guard_phi] >>
      simp[] >>
      `FST (bp_handle_inst bp i) = F` by metis_tac[le_bp_analyze_handle_stable] >>
      `bp_map_wf (bp_vars (fn_insts fn)) (bp_allocs (fn_insts fn)) bp` by
        (simp[] >> irule bp_analyze_invariant >> simp[bp_one_pass_inv]) >>
      `bp_inst_output i = SOME w /\ bp_get_ptrs bp src <> []` by
        (simp[] >> metis_tac[le_bp_guard_nonempty]) >>
      mp_tac (Q.INST [`V` |-> `bp_vars (fn_insts fn)`,
                      `A` |-> `bp_allocs (fn_insts fn)`, `bp` |-> `bp`,
                      `i` |-> `i`, `w` |-> `w`, `aid` |-> `aid`, `off` |-> `off`,
                      `pred` |-> `pred`, `u` |-> `src`] le_bp_phi_singleton) >>
      gvs[]) >>
  `bp_write i bp (bp_get_ptrs bp w)` by
    (irule le_bp_nonphi_final_write >> simp[] >> metis_tac[]) >>
  `bp_write i bp [Ptr (Allocation aid) off]` by metis_tac[] >>
  Cases_on `MEM i.inst_opcode [ALLOCA; DALLOCA; BUMP]`
  >- (qpat_x_assum `bp_write _ _ [Ptr _ _]` mp_tac >>
      simp[Once bp_write_cases, ptr_from_alloca_def] >> strip_tac >> gvs[]) >>
  drule le_bp_nonphi_singleton >> simp[] >> strip_tac >>
  simp[] >> disj2_tac >> qexistsl [`src`, `o'`] >> simp[] >>
  `i.inst_opcode = ASSIGN \/ i.inst_opcode = ADD \/ i.inst_opcode = SUB` by
    (qpat_x_assum `bp_write _ _ _` mp_tac >>
     simp[Once bp_write_cases] >> strip_tac >> gvs[]) >>
  metis_tac[le_bp_guard_operand, NOT_CONS_NIL]
QED

Triviality le_bp_guard_rank[local]:
  ~bp_may_include_untracked_root dfg bp visited w /\ dfg_get_def dfg w = SOME i ==>
  CARD (FDOM dfg.dfg_defs DIFF set (w::visited)) <
  CARD (FDOM dfg.dfg_defs DIFF set visited)
Proof
  `~bp_may_include_untracked_root dfg bp visited w ==> ~MEM w visited` by
    (simp[Once bp_may_include_untracked_root_def] >> metis_tac[]) >>
  strip_tac >>
  irule CARD_PSUBSET >> simp[FINITE_DIFF, FDOM_FINITE] >>
  simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
  qexists_tac `w` >> fs[dfg_get_def_def, FLOOKUP_DEF]
QED

Triviality le_bp_order_compose[local]:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  (?m n. m < n /\ n < LENGTH bb.bb_instructions /\
         EL m bb.bb_instructions = a /\ EL n bb.bb_instructions = b) /\
  (?p q. p < q /\ q < LENGTH bb.bb_instructions /\
         EL p bb.bb_instructions = b /\ EL q bb.bb_instructions = c) ==>
  ?m n. m < n /\ n < LENGTH bb.bb_instructions /\
        EL m bb.bb_instructions = a /\ EL n bb.bb_instructions = c
Proof
  strip_tac >>
  `p < LENGTH bb.bb_instructions` by decide_tac >>
  `n = p` by metis_tac[wf_bb_EL_inj] >>
  qexistsl [`m`, `q`] >> simp[] >> decide_tac
QED

Triviality le_bp_dom_extend[local]:
  wf_function fn /\ MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\
  MEM sb fn.fn_blocks /\ MEM src sb.bb_instructions /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  (src = a \/
   (fn_dominates fn ab.bb_label sb.bb_label /\
    (ab = sb ==> ?m n. m < n /\ n < LENGTH sb.bb_instructions /\
             EL m sb.bb_instructions = a /\ EL n sb.bb_instructions = src))) /\
  fn_dominates fn sb.bb_label db.bb_label /\
  (sb = db ==> ?m n. m < n /\ n < LENGTH db.bb_instructions /\
                    EL m db.bb_instructions = src /\ EL n db.bb_instructions = di) ==>
  fn_dominates fn ab.bb_label db.bb_label /\
  (ab = db ==> ?m n. m < n /\ n < LENGTH db.bb_instructions /\
                    EL m db.bb_instructions = a /\ EL n db.bb_instructions = di)
Proof
  strip_tac
  >- (`ab = sb` by metis_tac[wf_function_instruction_block] >> gvs[]) >>
  conj_tac >- metis_tac[le_fn_dominates_trans] >>
  strip_tac >>
  `sb = db` by metis_tac[le_fn_dominates_antisym, wf_function_blocks_same_label] >>
  gvs[] >> irule le_bp_order_compose >> metis_tac[]
QED

Triviality le_bp_dom_first_arrival[local]:
  fn_reachable fn b /\ fn_entry_label fn <> SOME b /\
  (!p. fn_reachable fn p /\ fn_cfg_edge fn p b ==> fn_dominates fn a p) ==>
  fn_dominates fn a b /\ a <> b
Proof
  strip_tac >>
  `!pre. pre <> [] /\ is_fn_path fn (pre ++ [b]) /\
          fn_entry_label fn = SOME (HD pre) ==> MEM a pre` by
    (rpt gen_tac >> strip_tac >>
     `fn_cfg_edge fn (LAST pre) b` by metis_tac[is_fn_path_last_edge, SNOC_APPEND] >>
     `is_fn_path fn pre` by metis_tac[is_fn_path_init, SNOC_APPEND] >>
     `fn_reachable fn (LAST pre)` by
       (irule is_fn_path_all_reachable >> qexists_tac `pre` >> simp[LAST_MEM] >>
        metis_tac[fn_reachable_def, relationTheory.RTC_REFL]) >>
     `fn_dominates fn a (LAST pre)` by metis_tac[] >>
     fs[fn_dominates_def]) >>
  conj_tac
  >- (simp[fn_dominates_def] >> rpt strip_tac >>
      `path = FRONT path ++ [b]` by metis_tac[APPEND_FRONT_LAST] >>
      `FRONT path <> [] /\ HD (FRONT path) = HD path` by
        (Cases_on `FRONT path` >> gvs[]) >>
      metis_tac[MEM_APPEND]) >>
  fs[fn_reachable_def] >> drule rtc_to_fn_path >> strip_tac >>
  drule_all is_fn_path_first_arrival >> strip_tac >>
  `pre <> [] /\ HD pre = entry` by (Cases_on `pre` >> gvs[]) >>
  metis_tac[]
QED

Triviality le_bp_available_definition[local]:
  wf_function fn /\ ssa_form fn /\ dfg_get_def (dfg_build_function fn) v = SOME di /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  def_available_at fn bb use v ==>
  fn_dominates fn db.bb_label bb.bb_label /\
  (db = bb ==>
   case use of NONE => T | SOME ui =>
     ?m n. m < n /\ n < LENGTH bb.bb_instructions /\
           EL m bb.bb_instructions = di /\ EL n bb.bb_instructions = ui)
Proof
  simp[def_available_at_def] >> strip_tac >>
  `def_inst = di` by metis_tac[le_ssa_output_def, mem_fn_insts_intro, optionTheory.SOME_11] >>
  `def_bb = db` by metis_tac[wf_function_instruction_block] >>
  gvs[]
QED

Triviality le_bp_phi_nonentry[local]:
  wf_function fn /\ first_block_no_phi fn /\ MEM bb fn.fn_blocks /\
  MEM i bb.bb_instructions /\ i.inst_opcode = PHI ==>
  fn_entry_label fn <> SOME bb.bb_label
Proof
  strip_tac >> drule le_bp_entry >> strip_tac >>
  simp[fn_entry_label_def] >> strip_tac >>
  `bb = ebb` by metis_tac[wf_function_blocks_same_label] >>
  Cases_on `fn.fn_blocks` >>
  gvs[entry_block_def, first_block_no_phi_def, EVERY_MEM] >> metis_tac[]
QED

Triviality le_bp_root_site_unique[local]:
  wf_function fn /\ MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\
  MEM ab' fn.fn_blocks /\ MEM a' ab'.bb_instructions /\ a.inst_id = a'.inst_id ==>
  ab = ab' /\ a = a'
Proof
  strip_tac >>
  `fn_inst_ids_distinct fn` by fs[wf_function_def] >>
  `a = a'` by metis_tac[fn_inst_ids_distinct_inj, mem_fn_insts_intro] >>
  metis_tac[wf_function_instruction_block]
QED

Triviality le_bp_root_dominates_by_rank[local]:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn ==>
  !k visited w off.
    k = CARD (FDOM dfg.dfg_defs DIFF set visited) /\
    ~bp_may_include_untracked_root dfg bp visited w /\
    bp_get_ptrs bp w = [Ptr (Allocation aid) off] ==>
    ?ab a db di.
      dfg_get_def dfg w = SOME di /\
      MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
      MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
      (di = a \/
       (fn_dominates fn ab.bb_label db.bb_label /\
        (ab = db ==>
         ?m n. m < n /\ n < LENGTH db.bb_instructions /\
               EL m db.bb_instructions = a /\ EL n db.bb_instructions = di)))
Proof
  strip_tac >>
  ho_match_mp_tac COMPLETE_INDUCTION >> gen_tac >> disch_tac >>
  rpt gen_tac >> strip_tac >>
  `ssa_form fn /\ le_reachable_ssa fn` by metis_tac[wf_ssa_def, le_wf_ssa_reachable] >>
  `?di. dfg_get_def dfg w = SOME di /\ bp_inst_output di = SOME w` by
    metis_tac[le_bp_tracked_singleton_origin] >>
  `MEM di (fn_insts fn)` by metis_tac[dfg_build_function_correct] >>
  `?db. MEM db fn.fn_blocks /\ MEM di db.bb_instructions` by
    metis_tac[fn_insts_mem_block] >>
  `fn_reachable fn db.bb_label` by
    (`?j. MEM j (bp_scan_insts fn (cfg_analyze fn).cfg_dfs_pre) /\
         bp_inst_output j = SOME w` by (irule le_bp_analyze_scan_writer >> gvs[]) >>
     `di = j` by metis_tac[bp_scan_insts_member, ssa_unique_writers, bp_unique_writers_def] >>
     `?bb. MEM bb fn.fn_blocks /\ MEM di bb.bb_instructions /\
           MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by metis_tac[le_bp_scan_block_member] >>
     metis_tac[wf_function_instruction_block, le_bp_reachable_preorder]) >>
  `!src src_off.
     ~bp_may_include_untracked_root dfg bp (w::visited) src /\
     bp_get_ptrs bp src = [Ptr (Allocation aid) src_off] ==>
     ?ab a sb si.
       dfg_get_def dfg src = SOME si /\
       MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
       MEM sb fn.fn_blocks /\ MEM si sb.bb_instructions /\
       (si = a \/
        (fn_dominates fn ab.bb_label sb.bb_label /\
         (ab = sb ==> ?m n. m < n /\ n < LENGTH sb.bb_instructions /\
                           EL m sb.bb_instructions = a /\ EL n sb.bb_instructions = si)))` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `CARD (FDOM dfg.dfg_defs DIFF set (w::visited))` mp_tac) >>
     impl_tac >- metis_tac[le_bp_guard_rank] >>
     disch_then (qspecl_then [`w::visited`, `src`, `src_off`] mp_tac) >>
     gvs[]) >>
  drule_all le_bp_tracked_singleton_origin >> strip_tac >>
  `i = di` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `i = di` SUBST_ALL_TAC
  >- (qexistsl [`db`, `di`, `db`, `di`] >> simp[])
  >- (`def_available_at fn db (SOME di) src` by
        metis_tac[le_reachable_ssa_ordinary_available] >>
      first_x_assum (qspecl_then [`src`, `o'`] mp_tac) >> simp[] >> strip_tac >>
      `fn_dominates fn sb.bb_label db.bb_label /\
       (sb = db ==>
        ?m n. m < n /\ n < LENGTH db.bb_instructions /\
              EL m db.bb_instructions = si /\ EL n db.bb_instructions = di)` by
        (drule_all le_bp_available_definition >> simp[]) >>
      qexistsl [`ab`, `a`, `db`] >> simp[] >>
      disj2_tac >> irule le_bp_dom_extend >> metis_tac[]) >>
  `!p. fn_reachable fn p /\ fn_cfg_edge fn p db.bb_label ==>
       ?ab a. MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
              fn_dominates fn ab.bb_label p` by
    (rpt gen_tac >> strip_tac >>
     `?src. MEM (p,src) (phi_pairs di.inst_operands)` by
       (drule_all le_reachable_ssa_phi_edges >> simp[] >> metis_tac[pairTheory.PAIR]) >>
     first_x_assum (qspecl_then [`p`, `src`] mp_tac) >> simp[] >> strip_tac >>
     `?pb. MEM pb fn.fn_blocks /\ pb.bb_label = p /\
           fn_cfg_edge fn p db.bb_label /\ def_available_at fn pb NONE src` by
       metis_tac[le_reachable_ssa_phi_available] >>
     first_x_assum (qspecl_then [`src`, `o'`] mp_tac) >> simp[] >> strip_tac >>
     `fn_dominates fn sb.bb_label p` by
       metis_tac[le_bp_available_definition] >>
     qexistsl [`ab`, `a`] >> simp[] >>
     metis_tac[wf_function_instruction_block, le_fn_dominates_trans]) >>
  `MEM db.bb_label (cfg_analyze fn).cfg_dfs_pre` by metis_tac[le_bp_reachable_preorder] >>
  drule_all le_bp_phi_predecessor >> strip_tac >>
  `fn_reachable fn p` by metis_tac[le_bp_reachable_preorder, INDEX_OF_SOME_MEM] >>
  qpat_assum `!p. fn_reachable fn p /\ fn_cfg_edge fn p _ ==> _`
    (qspec_then `p` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  `!pred. fn_reachable fn pred /\ fn_cfg_edge fn pred db.bb_label ==>
           fn_dominates fn ab.bb_label pred` by
    (rpt strip_tac >>
     qpat_x_assum `!p. fn_reachable fn p /\ fn_cfg_edge fn p _ ==> _`
       (qspec_then `pred` mp_tac) >> impl_tac >- simp[] >>
     strip_tac >> metis_tac[le_bp_root_site_unique]) >>
  `fn_entry_label fn <> SOME db.bb_label` by metis_tac[le_bp_phi_nonentry] >>
  `fn_dominates fn ab.bb_label db.bb_label /\ ab.bb_label <> db.bb_label` by
    metis_tac[le_bp_dom_first_arrival] >>
  qexistsl [`ab`, `a`, `db`] >> simp[] >> metis_tac[]
QED

Theorem le_root_dominates:
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  allocation_is_dynamic dfg (Allocation aid) ==>
  ?ab a db di.
    dfg_get_def dfg v = SOME di /\ MEM v di.inst_outputs /\
    MEM ab fn.fn_blocks /\ MEM a ab.bb_instructions /\ a.inst_id = aid /\
    MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
    (di = a \/
     (fn_dominates fn ab.bb_label db.bb_label /\
      (ab = db ==>
       ?m n. m < n /\ n < LENGTH db.bb_instructions /\
             EL m db.bb_instructions = a /\ EL n db.bb_instructions = di)))
Proof
  strip_tac >>
  `bp_get_ptrs bp v = [Ptr (Allocation aid) off]` by
    (qpat_x_assum `bp_ptr_from_op _ _ = SOME _` mp_tac >>
     simp[bp_ptr_from_op_def, AllCaseEqs()]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `bp` |-> `bp`, `dfg` |-> `dfg`, `aid` |-> `aid`]
          le_bp_root_dominates_by_rank) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`CARD (FDOM dfg.dfg_defs)`, `[]`, `v`, `off`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qexistsl [`ab`, `a`, `db`, `di`] >> simp[] >>
  metis_tac[dfg_build_function_correct]
QED

Theorem le_occ_root_crossing:
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (pre ++ StepOcc ab m fuel u t::suffix) i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\
  def_available_at fn cb (SOME i) v /\
  MEM ab fn.fn_blocks /\ m < LENGTH ab.bb_instructions /\
  MEM db fn.fn_blocks /\ MEM di db.bb_instructions /\
  MEM v di.inst_outputs /\
  fn_dominates fn ab.bb_label db.bb_label /\
  (ab = db ==>
   ?n. m < n /\ n < LENGTH db.bb_instructions /\
       EL n db.bb_instructions = di) ==>
  le_occ_wrote suffix v
Proof
  rpt strip_tac >>
  `ssa_form fn` by fs[wf_ssa_def] >>
  `dfg_get_def (dfg_build_function fn) v = SOME di` by
    (irule le_ssa_output_def >> metis_tac[mem_fn_insts_intro]) >>
  drule_all le_bp_available_definition >> simp[] >> strip_tac >>
  qabbrev_tac `e = StepOcc ab m fuel u t` >>
  `le_occ_valid C fn e` by
    (drule le_occ_prefix_valid >> simp[EVERY_MEM] >> metis_tac[]) >>
  `lookup_block (le_occ_pre e).vs_current_bb fn.fn_blocks = SOME ab` by
    fs[Abbr`e`, le_occ_valid_def, le_occ_pre_def] >>
  `active_inst fn i s` by metis_tac[le_occ_prefix_active] >>
  `s.vs_inst_idx < LENGTH cb.bb_instructions /\
   EL s.vs_inst_idx cb.bb_instructions = i` by
    (drule_all le_active_inst_lookup >> strip_tac >> gvs[]) >>
  `!j. j < LENGTH db.bb_instructions /\ EL j db.bb_instructions = di /\
       db = cb ==> j < s.vs_inst_idx` by
    (rpt strip_tac >> gvs[] >>
     rename1 `EL at_use cb.bb_instructions = EL s.vs_inst_idx cb.bb_instructions` >>
     rename1 `EL at_def cb.bb_instructions = EL j cb.bb_instructions` >>
     `at_use = s.vs_inst_idx` by metis_tac[wf_bb_EL_inj, lookup_block_MEM] >>
     `at_def = j` by metis_tac[wf_bb_EL_inj, lookup_block_MEM, LESS_TRANS] >>
     gvs[]) >>
  drule le_occ_interval_route >> simp[] >>
  disch_then (qspecl_then [`pre`, `e`, `suffix`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `ab = db`
  >- (gvs[] >>
      drule le_occ_interval_initial_coverage >> simp[] >> disch_then irule >>
      qexistsl_tac [`ab`, `e`, `n`, `pre`] >> simp[Abbr`e`] >>
      strip_tac >> gvs[] >>
      `ab = cb` by metis_tac[] >> metis_tac[]) >>
  `ab.bb_label <> db.bb_label` by metis_tac[wf_function_blocks_same_label] >>
  `(le_occ_pre e).vs_current_bb = ab.bb_label /\ s.vs_current_bb = cb.bb_label` by
    metis_tac[lookup_block_label] >>
  `MEM db.bb_label (le_occ_route suffix)` by
    (fs[] >> drule_all le_dominating_separator >> simp[]) >>
  drule le_route_phi_split >> strip_tac >> gvs[] >>
  rename1 `le_occ_prefix C fn s0 (pre ++ e::(before ++ [PhiOcc bb x y] ++ after)) i s` >>
  `le_occ_valid C fn (PhiOcc bb x y)` by
    (drule le_occ_prefix_valid >> simp[EVERY_MEM] >> metis_tac[]) >>
  `MEM bb fn.fn_blocks` by (fs[le_occ_valid_def] >> metis_tac[lookup_block_MEM]) >>
  `bb = db` by metis_tac[wf_function_blocks_same_label] >>
  qpat_x_assum `bb = db` SUBST_ALL_TAC >>
  `?j. j < LENGTH db.bb_instructions /\ EL j db.bb_instructions = di` by
    metis_tac[MEM_EL] >>
  `le_occ_wrote (before ++ PhiOcc db x y::after) v` suffices_by
    (simp[le_occ_wrote_def] >> metis_tac[]) >>
  rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  `le_occ_route after = [] ==> j < s.vs_inst_idx` by
    (strip_tac >>
     `le_occ_prefix C fn s0 ((pre ++ e::before) ++ PhiOcc db x y::after) i s` by
       (pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]) >>
     drule le_occ_interval_route >> simp[] >>
     disch_then (qspecl_then [`pre ++ e::before`, `PhiOcc db x y`, `after`] mp_tac) >>
     simp[le_occ_pre_def] >> strip_tac >>
     `db = cb` by (gvs[le_occ_valid_def] >> metis_tac[]) >>
     metis_tac[]) >>
  `MEM v (EL j db.bb_instructions).inst_outputs` by simp[] >>
  drule_all le_occ_interval_later_phi_coverage >> simp[]
QED

(* The strict branch crosses a later write. The equal-instruction branch
   writes the variable at the selected allocation occurrence. *)
Theorem le_occ_root_site_write:
  bp = bp_analyze (cfg_analyze fn) fn /\ dfg = dfg_build_function fn /\
  wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn /\ first_block_no_phi fn /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
  ~bp_may_include_untracked_root dfg bp [] v /\
  allocation_is_dynamic dfg (Allocation aid) /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 (pre ++ StepOcc ab m fuel u t::suffix) i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME cb /\
  def_available_at fn cb (SOME i) v /\
  MEM ab fn.fn_blocks /\ m < LENGTH ab.bb_instructions /\
  (EL m ab.bb_instructions).inst_id = aid ==>
  v IN le_occ_writes (StepOcc ab m fuel u t) \/ le_occ_wrote suffix v
Proof
  strip_tac >>
  drule_all le_root_dominates >> strip_tac >>
  rename1 `MEM a root.bb_instructions` >>
  `root = ab /\ a = EL m ab.bb_instructions` by
    metis_tac[le_bp_root_site_unique, EL_MEM] >>
  gvs[]
  >- simp[le_occ_writes_def] >>
  disj2_tac >> irule le_occ_root_crossing >>
  qexistsl [`C`, `ab`, `cb`, `db`, `di`, `fn`, `fuel`, `i`, `m`, `pre`,
            `s`, `s0`, `t`, `u`] >> simp[] >>
  strip_tac >> gvs[] >>
  metis_tac[wf_bb_EL_inj, LESS_TRANS]
QED
