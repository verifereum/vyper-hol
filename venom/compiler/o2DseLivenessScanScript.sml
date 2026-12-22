Theory o2DseLivenessScan
Ancestors
  deadStoreElimRefDefs o2DseLivenessIndex memSSAProofs memSSADefs memLocDefs memLocProps
  memAliasDefs memAliasProofs deadStoreElimDefs basePtrDefs dfgDefs
  cfgDefs dominatorDefs venomInst venomWf list rich_list option finite_map

val scan_access = ``
  \aliases ms loc reads clobbers inst.
    (reads inst ==>
      (case dse_ref_access_location mem_ssa_get_memory_use ms inst.inst_id of
        SOME read_loc => ma_may_alias aliases read_loc loc | NONE => F)) /\
    ((case dse_ref_access_location mem_ssa_get_memory_def ms inst.inst_id of
        SOME write_loc => completely_contains write_loc loc | NONE => F) ==>
      clobbers inst)``;

Theorem dse_ref_scan_access[local]:
  !fn bp space aliases loc bb dom.
    wf_function fn /\ wf_alias_sets aliases /\ loc.ml_size <> SOME 0 /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ==>
    EVERY (^scan_access aliases
      (mem_ssa_build (cfg_analyze fn) dom bp fn space)
      loc (dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc)
      (dse_inst_clobbers (dfg_build_function fn) bp space loc)) bb.bb_instructions
Proof
  rpt gen_tac >> strip_tac >> simp[EVERY_MEM] >>
  gen_tac >> strip_tac >> rename1 `MEM inst bb.bb_instructions` >>
  drule_all mem_ssa_build_access_locations >>
  disch_then (qspecl_then [`bp`, `space`, `dom`]
    (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >>
  simp[dse_ref_access_location_def, dse_inst_reads_alias_def,
       dse_inst_clobbers_def, dse_ref_alias_query] >>
  Cases_on `bp_get_read_location (dfg_build_function fn) bp inst space = ml_empty` >>
  Cases_on `bp_get_write_location (dfg_build_function fn) bp inst space = ml_empty` >>
  gvs[ma_may_alias_def, FLOOKUP_DEF, empty_no_overlap_l,
      completely_contains_def, ml_is_fixed_def]
QED

Theorem dse_ref_scan_append[local]:
  !xs ys aliases ms loc dyn reran.
    dse_ref_scan aliases ms loc dyn reran (xs ++ ys) =
    case dse_ref_scan aliases ms loc dyn reran xs of
      DseRefRead => DseRefRead
    | DseRefClobbered => DseRefClobbered
    | DseRefEnd did_rerun => dse_ref_scan aliases ms loc dyn did_rerun ys
Proof
  Induct >> simp[dse_ref_scan_def] >>
  rpt gen_tac >> rpt COND_CASES_TAC >> simp[]
QED

Theorem dse_ref_scan_nonread[local]:
  !xs aliases ms loc dyn reran reads clobbers.
    EVERY (^scan_access aliases ms loc reads clobbers) xs /\
    (reran \/ EVERY (\inst. ~clobbers inst) xs) /\
    dse_ref_scan aliases ms loc dyn reran xs <> DseRefRead ==>
    dse_ref_scan aliases ms loc dyn reran xs =
      DseRefEnd (reran \/ EXISTS (\inst. dyn = SOME inst.inst_id) xs) /\
    EVERY (\inst. ~reads inst) xs
Proof
  Induct >> simp[dse_ref_scan_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac `if does_read then DseRefRead else _` >>
  Cases_on `does_read` >> gvs[] >>
  qmatch_goalsub_abbrev_tac `dse_ref_scan _ _ _ _ current xs` >>
  qpat_x_assum `!_ _ _ _ _ _ _. _`
    (qspecl_then [`aliases`, `ms`, `loc`, `dyn`, `current`, `reads`, `clobbers`] mp_tac) >>
  gvs[Abbr `current`, DISJ_ASSOC]
QED

Theorem dse_ref_scan_prefix[local]:
  !xs aliases ms loc dyn reran reads clobbers i j.
    EVERY (^scan_access aliases ms loc reads clobbers) xs /\
    i <= j /\ j <= LENGTH xs /\
    (reran \/ !k. i <= k /\ k < j ==> ~clobbers (EL k xs)) /\
    dse_ref_scan aliases ms loc dyn reran (DROP i xs) <> DseRefRead ==>
    ?flag. (reran ==> flag) /\
      dse_ref_scan aliases ms loc dyn reran (DROP i xs) =
        dse_ref_scan aliases ms loc dyn flag (DROP j xs)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `prefix = TAKE (j - i) (DROP i xs)` >>
  `prefix ++ DROP j xs = DROP i xs` by
    (`DROP (j - i) (DROP i xs) = DROP j xs` by simp[DROP_DROP_T] >>
     Q.UNABBREV_TAC `prefix` >>
     qpat_x_assum `DROP (j - i) (DROP i xs) = DROP j xs`
       (fn th => REWRITE_TAC[GSYM th, TAKE_DROP])) >>
  `EVERY (^scan_access aliases ms loc reads clobbers) prefix` by
    (unabbrev_all_tac >> metis_tac[EVERY_TAKE, EVERY_DROP]) >>
  `~reran ==> EVERY (\inst. ~clobbers inst) prefix` by (
    Cases_on `reran` >> gvs[Abbr `prefix`, EVERY_EL] >>
    rpt strip_tac >>
    rename1 `n < _` >>
    `n < j - i /\ n + i < j /\ i <= n + i /\ n + i < LENGTH xs` by decide_tac >>
    gvs[EL_TAKE, EL_DROP] >> metis_tac[]) >>
  `dse_ref_scan aliases ms loc dyn reran prefix <> DseRefRead` by (
    strip_tac >>
    qpat_x_assum `dse_ref_scan _ _ _ _ _ (DROP i xs) <> _` mp_tac >>
    qpat_assum `prefix ++ DROP j xs = _` (fn th => REWRITE_TAC[GSYM th]) >>
    simp[dse_ref_scan_append]) >>
  mp_tac (Q.SPECL [`prefix`, `aliases`, `ms`, `loc`, `dyn`, `reran`,
    `reads`, `clobbers`] dse_ref_scan_nonread) >>
  impl_tac >- (fs[] >> metis_tac[]) >>
  strip_tac >>
  qexists_tac `reran \/ EXISTS (\inst. dyn = SOME inst.inst_id) prefix` >>
  qpat_x_assum `prefix ++ DROP j xs = _` (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  simp[dse_ref_scan_append]
QED

Theorem dse_ref_scan_at_instruction[local]:
  !xs aliases ms loc dyn reran reads clobbers j.
    EVERY (^scan_access aliases ms loc reads clobbers) xs /\
    j < LENGTH xs /\
    dse_ref_scan aliases ms loc dyn reran (DROP j xs) <> DseRefRead ==>
    ~reads (EL j xs) /\
    (dyn = SOME (EL j xs).inst_id ==>
      dse_ref_scan aliases ms loc dyn T (DROP j xs) =
      dse_ref_scan aliases ms loc dyn reran (DROP j xs))
Proof
  rpt gen_tac >> strip_tac >>
  drule DROP_EL_CONS >> disch_then (fn th => fs[th, dse_ref_scan_def]) >>
  fs[EVERY_EL] >> first_x_assum (qspec_then `j` mp_tac) >> gvs[] >>
  rpt COND_CASES_TAC >> fs[] >> metis_tac[]
QED

Theorem dse_ref_scan_canonical_block:
  !fn bp space aliases loc bb ms dyn.
    wf_function fn /\ wf_alias_sets aliases /\ loc.ml_size <> SOME 0 /\
    lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
    MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
    (?dom. ms = mem_ssa_build (cfg_analyze fn) dom bp fn space) ==>
    (!i j reran.
      i <= j /\ j <= LENGTH bb.bb_instructions /\
      (reran \/ !k. i <= k /\ k < j ==>
        ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL k bb.bb_instructions)) /\
      dse_ref_scan aliases ms loc dyn reran (DROP i bb.bb_instructions) <> DseRefRead ==>
      ?flag. (reran ==> flag) /\
        dse_ref_scan aliases ms loc dyn reran (DROP i bb.bb_instructions) =
        dse_ref_scan aliases ms loc dyn flag (DROP j bb.bb_instructions)) /\
    (!j reran.
      j < LENGTH bb.bb_instructions /\
      dse_ref_scan aliases ms loc dyn reran (DROP j bb.bb_instructions) <> DseRefRead ==>
      ~dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc (EL j bb.bb_instructions) /\
      (dyn = SOME (EL j bb.bb_instructions).inst_id ==>
        dse_ref_scan aliases ms loc dyn T (DROP j bb.bb_instructions) =
        dse_ref_scan aliases ms loc dyn reran (DROP j bb.bb_instructions)))
Proof
  rpt gen_tac >> strip_tac >>
  drule_all dse_ref_scan_access >>
  disch_then (qspecl_then [`bp`, `space`, `dom`] mp_tac) >>
  qpat_x_assum `ms = _` (SUBST1_TAC o GSYM) >>
  qabbrev_tac `readq = dse_inst_reads_alias (dfg_build_function fn) FEMPTY bp space loc` >>
  qabbrev_tac `clobbers = dse_inst_clobbers (dfg_build_function fn) bp space loc` >>
  strip_tac >> conj_tac
  >- (ntac 3 gen_tac >>
      mp_tac (Q.SPECL [`bb.bb_instructions`, `aliases`, `ms`, `loc`, `dyn`, `reran`,
        `readq`, `clobbers`, `i`, `j`] dse_ref_scan_prefix) >>
      fs[Abbr `clobbers`, Abbr `readq`])
  >>
  ntac 2 gen_tac >>
  mp_tac (Q.SPECL [`bb.bb_instructions`, `aliases`, `ms`, `loc`, `dyn`, `reran`,
    `readq`, `clobbers`, `j`] dse_ref_scan_at_instruction) >>
  fs[Abbr `clobbers`, Abbr `readq`]
QED
