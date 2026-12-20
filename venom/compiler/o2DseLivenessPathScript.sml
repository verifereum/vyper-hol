Theory o2DseLivenessPath
Ancestors
  deadStoreElimRefDefs o2DseAccessSupplier o2DseLivenessWalk
  o2DseLivenessScan o2DseLivenessShortcut o2DseLivenessIndex
  cfgDefs cfgHelpers cfgCorrectnessProof venomInst venomWf venomExecProps
  deadStoreElimDefs dfgDefs memLocDefs memAliasDefs memSSADefs dominatorDefs
  list rich_list relation pair option While arithmetic pred_set finite_map

val covered = ``
  \scan (admitted:string -> num -> bool -> bool) cfg bb i (reran:bool).
    scan reran (DROP i bb.bb_instructions) <> DseRefRead /\
    !succ flag. scan reran (DROP i bb.bb_instructions) = DseRefEnd flag /\
      MEM succ (cfg_succs_of cfg bb.bb_label) ==> admitted succ 0 flag``;

val snapshot_block = ``
  \fn bp space aliases loc bb ms.
    wf_function fn /\ wf_alias_sets aliases /\ loc.ml_size <> SOME 0 /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
    (?dom. ms = mem_ssa_build (cfg_analyze fn) dom bp fn space)``;

Triviality snapshot_refl[simp]:
  ?other. mem_ssa_build cfg dom bp fn space = mem_ssa_build cfg other bp fn space
Proof
  qexists_tac `dom` >> simp[]
QED

Triviality covered_prefix:
  !fn bp space aliases loc bb ms dyn admitted cfg i j reran.
    ^snapshot_block fn bp space aliases loc bb ms /\
    ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb i reran /\
    i <= j /\ j <= LENGTH bb.bb_instructions /\
    (reran \/ !k. i <= k /\ k < j ==>
      ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL k bb.bb_instructions)) ==>
    ?flag. (reran ==> flag) /\
      ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb j flag
Proof
  rpt gen_tac >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `bb`, `ms`, `dyn`]
    dse_ref_scan_canonical_block) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `!i j reran. _` (qspecl_then [`i`, `j`, `reran`] mp_tac) >>
  impl_tac >- fs[] >>
  disch_then (qx_choose_then `flag` strip_assume_tac) >>
  qexists_tac `flag` >> metis_tac[]
QED

Triviality covered_read:
  !fn bp space aliases loc bb ms dyn admitted cfg j reran.
    ^snapshot_block fn bp space aliases loc bb ms /\
    ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb j reran /\
    j < LENGTH bb.bb_instructions ==>
    ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc (EL j bb.bb_instructions) /\
    (dyn = SOME (EL j bb.bb_instructions).inst_id ==>
      ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb j T)
Proof
  rpt gen_tac >> simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `bb`, `ms`, `dyn`]
    dse_ref_scan_canonical_block) >>
  impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `!j reran. j < LENGTH _ /\ _ ==> _` (qspecl_then [`j`, `reran`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality covered_successor:
  !fn bp space aliases loc bb ms dyn admitted cfg i reran succ.
    ^snapshot_block fn bp space aliases loc bb ms /\
    ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb i reran /\
    i <= LENGTH bb.bb_instructions /\
    (reran \/ !k. i <= k /\ k < LENGTH bb.bb_instructions ==>
      ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL k bb.bb_instructions)) /\
    MEM succ (cfg_succs_of cfg bb.bb_label) ==>
    ?flag. (reran ==> flag) /\ admitted succ 0 flag
Proof
  rpt gen_tac >> simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `bb`, `ms`, `dyn`,
    `admitted`, `cfg`, `i`, `LENGTH bb.bb_instructions`, `reran`] covered_prefix) >>
  simp[dse_ref_scan_def] >> metis_tac[]
QED

val admitted_blocks = ``
  \fn bp space aliases loc ms dyn cfg admitted.
    (!lbl i reran. admitted lbl i reran ==>
      ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = lbl) /\
    (!bb i reran. MEM bb fn.fn_blocks /\ admitted bb.bb_label i reran ==>
      ^snapshot_block fn bp space aliases loc bb ms /\
      ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb i reran)``;

Triviality admitted_rtc:
  !fn bp space aliases loc ms dyn cfg admitted has_rerun.
    ^admitted_blocks fn bp space aliases loc ms dyn cfg admitted ==>
    !a b. RTC (\lbl succ. MEM succ (cfg_succs_of cfg lbl) /\
                (has_rerun \/ block_no_full_clobber bp space loc fn lbl)) a b ==>
      (?flag. (has_rerun ==> flag) /\ admitted a 0 flag) ==>
      ?flag. (has_rerun ==> flag) /\ admitted b 0 flag
Proof
  rpt gen_tac >> simp[] >> strip_tac >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> simp[] >>
  rpt strip_tac >>
  rename1 `MEM succ (cfg_succs_of cfg mid)` >>
  `?flag. (has_rerun ==> flag) /\ admitted mid 0 flag` by metis_tac[] >>
  rename1 `admitted mid 0 incoming` >>
  `?bb. MEM bb fn.fn_blocks /\ bb.bb_label = mid` by metis_tac[] >>
  qpat_x_assum `!bb i reran. MEM bb _ /\ _ ==> _`
    (qspecl_then [`bb`, `0`, `incoming`] mp_tac) >>
  (impl_tac >- (Cases_on `incoming` >> fs[])) >> strip_tac >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `bb`, `ms`, `dyn`,
    `admitted`, `cfg`, `0`, `incoming`, `succ`] covered_successor) >>
  (impl_tac >- (
    Cases_on `incoming` >> fs[block_no_full_clobber_def, EVERY_EL] >> metis_tac[])) >>
  disch_then (qx_choose_then `next_flag` strip_assume_tac) >>
  qexists_tac `next_flag` >>
  Cases_on `incoming` >> Cases_on `next_flag` >> fs[]
QED

val path_leg = ``
  \cfg bp space loc fn bb (i:num) (reran:bool) target (j:num).
    ((target = bb /\ i <= j /\
      (reran \/ !k. i <= k /\ k < j ==>
        ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL k bb.bb_instructions))) \/
     (?succ. MEM succ (cfg_succs_of cfg bb.bb_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a) /\
           (reran \/ block_no_full_clobber bp space loc fn a)) succ target.bb_label /\
       (reran \/ !k. i <= k /\ k < LENGTH bb.bb_instructions ==>
         ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL k bb.bb_instructions)) /\
       (reran \/ !k. k < j ==>
         ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL k target.bb_instructions))))``;

Triviality covered_endpoint:
  !fn bp space aliases loc ms dyn cfg admitted bb i reran target j.
    ^admitted_blocks fn bp space aliases loc ms dyn cfg admitted /\
    ^snapshot_block fn bp space aliases loc bb ms /\
    ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb i reran /\
    i <= LENGTH bb.bb_instructions /\ MEM target fn.fn_blocks /\
    j <= LENGTH target.bb_instructions /\
    ^path_leg cfg bp space loc fn bb i reran target j ==>
    ^snapshot_block fn bp space aliases loc target ms /\
    ?flag. (reran ==> flag) /\
      ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg target j flag
Proof
  rpt gen_tac >>
  disch_then (fn th =>
    let val pieces = CONJUNCTS th in
      map_every assume_tac (List.take (pieces, length pieces - 1)) >>
      DISJ_CASES_TAC (BETA_RULE (List.last pieces))
    end)
  >- (
    qpat_x_assum `target = bb /\ _` (map_every assume_tac o CONJUNCTS) >>
    mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `bb`, `ms`, `dyn`,
      `admitted`, `cfg`, `i`, `j`, `reran`] covered_prefix) >>
    gvs[])
  >>
  qpat_x_assum `?succ. _` (qx_choose_then `succ` (map_every assume_tac o CONJUNCTS)) >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `bb`, `ms`, `dyn`,
    `admitted`, `cfg`, `i`, `reran`, `succ`] covered_successor) >>
  (impl_tac >- gvs[]) >> strip_tac >>
  qpat_assum `^admitted_blocks fn bp space aliases loc ms dyn cfg admitted`
    (fn th => mp_tac (Q.SPECL [`succ`, `target.bb_label`] (MATCH_MP
      (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `ms`, `dyn`, `cfg`,
        `admitted`, `reran`] admitted_rtc) th))) >>
  (impl_tac >- gvs[]) >>
  (impl_tac >- metis_tac[]) >>
  disch_then (qx_choose_then `target_flag` strip_assume_tac) >>
  qpat_x_assum `^admitted_blocks _ _ _ _ _ _ _ _ _`
    (qspecl_then [`target`, `0`, `target_flag`] mp_tac o cj 2 o SIMP_RULE (srw_ss()) []) >>
  impl_tac >- gvs[] >> strip_tac >>
  conj_tac >- gvs[] >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `target`, `ms`, `dyn`,
    `admitted`, `cfg`, `0`, `j`, `target_flag`] covered_prefix) >>
  impl_tac >- (
    Cases_on `target_flag` >> fs[] >> metis_tac[]) >>
  disch_then (qx_choose_then `out_flag` strip_assume_tac) >>
  qexists_tac `out_flag` >>
  Cases_on `target_flag` >> Cases_on `out_flag` >> gvs[]
QED

Triviality dse_dynamic_root_agrees:
  o2DseAccessSupplier$dse_dynamic_root fn loc =
  deadStoreElimRefDefs$dse_dynamic_root fn loc
Proof
  simp[o2DseAccessSupplierTheory.dse_dynamic_root_def,
       deadStoreElimRefDefsTheory.dse_dynamic_root_def]
QED

Triviality member_read_legs:
  !fn bp space loc cfg bb idx.
    MEM bb fn.fn_blocks /\
    dse_mem_def_live_with_rerun cfg FEMPTY bp loc space fn bb idx ==>
    ?target j. MEM target fn.fn_blocks /\ j < LENGTH target.bb_instructions /\
      (EL j target.bb_instructions).inst_id <> (EL idx bb.bb_instructions).inst_id /\
      dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc
        (EL j target.bb_instructions) /\
      (^path_leg cfg bp space loc fn bb (SUC idx) F target j \/
       ?rbb k. MEM rbb fn.fn_blocks /\ k < LENGTH rbb.bb_instructions /\
         deadStoreElimRefDefs$dse_dynamic_root fn loc = SOME (EL k rbb.bb_instructions).inst_id /\
         ^path_leg cfg bp space loc fn bb (SUC idx) F rbb k /\
         ^path_leg cfg bp space loc fn rbb k T target j)
Proof
  rpt gen_tac >>
  simp[dse_mem_def_live_with_rerun_def, dse_dynamic_root_agrees,
       dse_block_has_unclobbered_read_except_def,
       dse_reaches_clobber_free_def, dse_read_reachable_def,
       GSYM arithmeticTheory.LESS_EQ, arithmeticTheory.GREATER_DEF] >>
  metis_tac[]
QED

val cfg_leg = ``
  \cfg from_label (i:num) to_label (j:num).
    (to_label = from_label /\ i <= j) \/
    ?succ. MEM succ (cfg_succs_of cfg from_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a)) succ to_label``;

Triviality leg_to_cfg_leg:
  !fn bp space loc cfg bb i ran target j.
    ^path_leg cfg bp space loc fn bb i ran target j ==>
    ^cfg_leg cfg bb.bb_label i target.bb_label j
Proof
  simp[] >> rpt strip_tac >> gvs[] >>
  disj2_tac >> qexists_tac `succ` >> simp[] >>
  irule RTC_MONOTONE >>
  qexists_tac `\a b. MEM b (cfg_succs_of cfg a) /\
                      (ran \/ block_no_full_clobber bp space loc fn a)` >>
  simp[]
QED

Triviality cfg_leg_trans:
  !cfg a i b k c j.
    ^cfg_leg cfg a i b k /\ ^cfg_leg cfg b k c j ==>
    ^cfg_leg cfg a i c j
Proof
  simp[] >> rpt strip_tac >> gvs[] >>
  disj2_tac >> qexists_tac `succ` >> simp[] >>
  irule RTC_TRANS >>
  qexists_tac `b` >> simp[] >>
  irule (cj 2 RTC_RULES) >> qexists_tac `succ'` >> simp[]
QED

Triviality cfg_leg_reachable:
  !cfg a idx b j.
    ^cfg_leg cfg a (SUC idx) b j ==> dse_ref_reachable_after cfg a idx b j
Proof
  simp[arithmeticTheory.LESS_EQ] >> rpt strip_tac >>
  simp[dse_ref_reachable_after_def] >>
  metis_tac[dse_ref_reachable_after_rtc, dse_ref_reachable_after_def]
QED

Triviality member_reachable_read:
  !fn bp space loc cfg bb idx.
    MEM bb fn.fn_blocks /\
    dse_mem_def_live_with_rerun cfg FEMPTY bp loc space fn bb idx ==>
    ?target j. MEM target fn.fn_blocks /\ j < LENGTH target.bb_instructions /\
      (EL j target.bb_instructions).inst_id <> (EL idx bb.bb_instructions).inst_id /\
      dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc
        (EL j target.bb_instructions) /\
      dse_ref_reachable_after cfg bb.bb_label idx target.bb_label j
Proof
  rpt gen_tac >> strip_tac >> drule_all member_read_legs >>
  disch_then (qx_choose_then `target` (qx_choose_then `j` mp_tac)) >>
  disch_then (fn th =>
    let val pieces = CONJUNCTS th in
      map_every assume_tac (List.take (pieces, length pieces - 1)) >>
      DISJ_CASES_TAC (List.last pieces)
    end) >>
  qexistsl_tac [`target`, `j`] >>
  simp[] >> irule cfg_leg_reachable
  >- qpat_x_assum `^path_leg cfg bp space loc fn bb (SUC idx) F target j`
       (ACCEPT_TAC o MATCH_MP leg_to_cfg_leg) >>
  qpat_x_assum `?rbb k. _`
    (qx_choose_then `rbb` (qx_choose_then `k` (map_every assume_tac o CONJUNCTS))) >>
  irule cfg_leg_trans >> qexistsl_tac [`rbb.bb_label`, `k`] >> conj_tac
  >- qpat_x_assum `^path_leg cfg bp space loc fn bb (SUC idx) F rbb k`
       (ACCEPT_TAC o MATCH_MP leg_to_cfg_leg) >>
  qpat_x_assum `^path_leg cfg bp space loc fn rbb k T target j`
    (ACCEPT_TAC o MATCH_MP leg_to_cfg_leg)
QED

Triviality covered_leg_read:
  !fn bp space aliases loc ms dyn cfg admitted bb i reran target j.
    ^admitted_blocks fn bp space aliases loc ms dyn cfg admitted /\
    ^snapshot_block fn bp space aliases loc bb ms /\
    ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg bb i reran /\
    i <= LENGTH bb.bb_instructions /\ MEM target fn.fn_blocks /\
    j < LENGTH target.bb_instructions /\
    ^path_leg cfg bp space loc fn bb i reran target j ==>
    ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc
      (EL j target.bb_instructions) /\
    (dyn = SOME (EL j target.bb_instructions).inst_id ==>
      ^snapshot_block fn bp space aliases loc target ms /\
      ^covered (dse_ref_scan aliases ms loc dyn) admitted cfg target j T)
Proof
  rpt gen_tac >> strip_tac >>
  `j <= LENGTH target.bb_instructions` by decide_tac >>
  drule_all covered_endpoint >>
  disch_then (strip_assume_tac o BETA_RULE) >>
  rename1 `dse_ref_scan aliases ms loc dyn flag (DROP j target.bb_instructions) <> _` >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `target`, `ms`, `dyn`,
    `admitted`, `cfg`, `j`, `flag`] covered_read) >>
  simp[] >> gvs[]
QED

fun covered_leg_from_admitted args =
  qpat_assum `^admitted_blocks fn bp space aliases loc ms dyn cfg admitted`
    (fn hyp => mp_tac (REWRITE_RULE [AND_IMP_INTRO] (MATCH_MP
      (ONCE_REWRITE_RULE [GSYM AND_IMP_INTRO] (Q.SPECL args covered_leg_read)) hyp)));

Triviality member_dead_of_covered_walk:
  !fn bp space aliases loc ms cfg admitted bb idx.
    ^admitted_blocks fn bp space aliases loc ms (deadStoreElimRefDefs$dse_dynamic_root fn loc) cfg admitted /\
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    admitted bb.bb_label (SUC idx) F ==>
    ~dse_mem_def_live_with_rerun cfg FEMPTY bp loc space fn bb idx
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `dyn = deadStoreElimRefDefs$dse_dynamic_root fn loc` >>
  `SUC idx <= LENGTH bb.bb_instructions` by decide_tac >>
  qpat_assum `^admitted_blocks fn bp space aliases loc ms dyn cfg admitted`
    (qspecl_then [`bb`, `SUC idx`, `F`] mp_tac o CONJUNCT2 o BETA_RULE) >>
  simp[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  strip_tac >> drule_all member_read_legs >>
  disch_then (qx_choose_then `target` (qx_choose_then `j` mp_tac)) >>
  disch_then (fn th =>
    let val pieces = CONJUNCTS th in
      map_every assume_tac (List.take (pieces, length pieces - 1)) >>
      DISJ_CASES_TAC (List.last pieces)
    end)
  >- (
    covered_leg_from_admitted [`fn`, `bp`, `space`, `aliases`, `loc`, `ms`, `dyn`, `cfg`,
      `admitted`, `bb`, `SUC idx`, `F`, `target`, `j`] >>
    gvs[] >> metis_tac[]) >>
  qpat_x_assum `?rbb k. _`
    (qx_choose_then `rbb` (qx_choose_then `k` (map_every assume_tac o CONJUNCTS))) >>
  covered_leg_from_admitted [`fn`, `bp`, `space`, `aliases`, `loc`, `ms`, `dyn`, `cfg`,
     `admitted`, `bb`, `SUC idx`, `F`, `rbb`, `k`] >>
  impl_tac >- (gvs[] >> metis_tac[]) >> strip_tac >>
  covered_leg_from_admitted [`fn`, `bp`, `space`, `aliases`, `loc`, `ms`, `dyn`, `cfg`,
    `admitted`, `rbb`, `k`, `T`, `target`, `j`] >>
  gvs[] >> metis_tac[]
QED

Triviality dfs_pre_has_block:
  !fn lbl. wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre ==>
    ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = lbl
Proof
  rpt strip_tac >>
  `cfg_reachable_of (cfg_analyze fn) lbl` by
    metis_tac[cfg_analyze_reachable_sets_proof, EXTENSION, IN_GSPEC_IFF, MEM, SPECIFICATION] >>
  drule cfg_analyze_reachable_in_labels >> simp[fn_labels_def, MEM_MAP] >> metis_tac[]
QED

Triviality member_dead_of_ref_false_walk:
  !fn bp space aliases loc ms bb idx pending seen.
    ^snapshot_block fn bp space aliases loc bb ms /\
    MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    OWHILE (\(work, _, live). work <> [] /\ ~live)
      (dse_ref_walk_step aliases ms loc (deadStoreElimRefDefs$dse_dynamic_root fn loc) (cfg_analyze fn) fn)
      ([(bb.bb_label, SUC idx, F)], [], F) = SOME (pending, seen, F) ==>
    ~dse_mem_def_live_with_rerun (cfg_analyze fn) FEMPTY bp loc space fn bb idx
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `cfg = cfg_analyze fn` >>
  qabbrev_tac `dyn = deadStoreElimRefDefs$dse_dynamic_root fn loc` >>
  qabbrev_tac `start = (bb.bb_label, SUC idx, F)` >>
  qabbrev_tac `admitted = \lbl i reran.
    MEM lbl cfg.cfg_dfs_pre /\
      ((lbl, i, reran) = start \/ MEM (lbl, i, reran) seen)` >>
  `wf_function fn /\ wf_alias_sets aliases /\ loc.ml_size <> SOME 0 /\
   MEM bb.bb_label cfg.cfg_dfs_pre /\ (?dom. ms = mem_ssa_build cfg dom bp fn space)`
    by fs[Abbr `cfg`] >>
  irule member_dead_of_covered_walk >>
  simp[] >> qexistsl_tac [`admitted`, `aliases`, `ms`] >>
  simp[] >> conj_tac >- fs[Abbr `admitted`, Abbr `start`] >>
  conj_tac >- (simp[Abbr `admitted`, Abbr `cfg`] >> metis_tac[dfs_pre_has_block]) >>
  rpt gen_tac >> strip_tac >>
  `lookup_block bb'.bb_label fn.fn_blocks = SOME bb'` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  rename1 `admitted bb'.bb_label pos reran` >>
  `MEM bb'.bb_label cfg.cfg_dfs_pre` by fs[Abbr `admitted`] >>
  conj_tac >- gvs[Abbr `cfg`] >>
  qpat_x_assum `OWHILE _ _ _ = _` (mp_tac o BETA_RULE o
    Q.SPEC `(bb'.bb_label, pos, reran)` o MATCH_MP dse_ref_dead_walk_closed) >>
  impl_tac >- fs[Abbr `admitted`] >>
  simp[] >> strip_tac >>
  simp[Abbr `admitted`, Abbr `dyn`, Abbr `cfg`] >>
  rpt strip_tac >>
  gvs[] >>
  drule cfg_dfs_pre_succs_closed >> simp[EVERY_MEM] >> metis_tac[]
QED

Triviality ref_dead_falls_through_to_walk:
  !current_dfg removed cfg bp space fn ms aliases index bb idx loc.
    loc.ml_size <> SOME 0 /\ loc IN FDOM aliases /\
    LENGTH (nub (FLAT (MAP (fmap_lookup_list index)
      (nub (loc :: fmap_lookup_list aliases loc))))) <> 1 /\
    dse_ref_reads_only current_dfg bp cfg space removed
      (nub (loc :: fmap_lookup_list aliases loc)) bb.bb_label idx
      (EL idx bb.bb_instructions).inst_id F
      (nub (FLAT (MAP (fmap_lookup_list index)
        (nub (loc :: fmap_lookup_list aliases loc))))) <> SOME F /\
    ~dse_ref_mem_def_live current_dfg cfg bp space fn ms aliases index removed bb idx loc ==>
    ?pending seen. OWHILE (\(work, _, live). work <> [] /\ ~live)
      (dse_ref_walk_step aliases ms loc (deadStoreElimRefDefs$dse_dynamic_root fn loc) cfg fn)
      ([(bb.bb_label, SUC idx, F)], [], F) = SOME (pending, seen, F)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `locations = nub (loc :: fmap_lookup_list aliases loc)` >>
  qabbrev_tac `occurrences = nub (FLAT (MAP (fmap_lookup_list index) locations))` >>
  qabbrev_tac `reads_only_result = dse_ref_reads_only current_dfg bp cfg space removed locations
    bb.bb_label idx (EL idx bb.bb_instructions).inst_id F occurrences` >>
  qabbrev_tac `walk_result = OWHILE (\(work, _, live). work <> [] /\ ~live)
    (dse_ref_walk_step aliases ms loc (deadStoreElimRefDefs$dse_dynamic_root fn loc) cfg fn)
    ([(bb.bb_label, SUC idx, F)], [], F)` >>
  `~(case reads_only_result of SOME some_reachable => some_reachable
           | NONE => case walk_result of SOME (_, _, live) => live | NONE => T)` by
    gvs[dse_ref_mem_def_live_def, markerTheory.Abbrev_def] >>
  Cases_on `reads_only_result` >> fs[] >>
  Cases_on `walk_result` >> fs[] >>
  PairCases_on `x` >> gvs[]
QED

Theorem dse_round_patched_dead_implies_member_dead:
  !space fn bb idx cfg dfg bp ms aliases index loc current_dfg removed.
    wf_function fn /\ MEM bb fn.fn_blocks /\ idx < LENGTH bb.bb_instructions /\
    MEM bb.bb_label cfg.cfg_dfs_pre /\
    cfg = cfg_analyze fn /\ dfg = dfg_build_function fn /\ bp = bp_analyze cfg fn /\
    (?dom. ms = mem_ssa_build cfg dom bp fn space) /\
    (aliases, index) = dse_ref_access_index dfg bp space fn /\
    loc = bp_get_write_location dfg bp (EL idx bb.bb_instructions) space /\
    ~dse_ref_mem_def_live current_dfg cfg bp space fn ms aliases index removed bb idx loc ==>
    ~dse_mem_def_live_with_rerun cfg FEMPTY bp loc space fn bb idx
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  `?target j. MEM target fn.fn_blocks /\ j < LENGTH target.bb_instructions /\
      (EL j target.bb_instructions).inst_id <> (EL idx bb.bb_instructions).inst_id /\
      dse_inst_reads_alias dfg FEMPTY bp space loc (EL j target.bb_instructions) /\
      dse_ref_reachable_after cfg bb.bb_label idx target.bb_label j`
    by (gvs[] >> metis_tac[member_reachable_read]) >>
  mp_tac (Q.SPECL [`current_dfg`, `removed`, `dfg`, `bp`, `cfg`, `space`,
    `fn`, `bb`, `idx`, `target`, `j`, `loc`, `aliases`, `index`]
    dse_ref_shortcuts_preserve_reads) >>
  impl_tac >- simp[] >> strip_tac >>
  drule_all ref_dead_falls_through_to_walk >> strip_tac >>
  `wf_alias_sets aliases` by (
    mp_tac (Q.SPECL [`dfg`, `bp`, `space`, `fn`] dse_ref_access_index_wf) >>
    qpat_assum `(aliases, index) = _` (fn th => SIMP_TAC (srw_ss()) [GSYM th])) >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    metis_tac[MEM_lookup_block, wf_function_def, fn_labels_def] >>
  mp_tac (Q.SPECL [`fn`, `bp`, `space`, `aliases`, `loc`, `ms`, `bb`, `idx`,
    `pending`, `seen`] member_dead_of_ref_false_walk) >>
  gvs[]
QED
