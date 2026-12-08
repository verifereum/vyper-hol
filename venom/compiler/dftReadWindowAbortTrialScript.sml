Theory dftReadWindowAbortTrial
Ancestors dftNonSsa dftDefs dftStructural venomEffects venomInst
  finite_map list rich_list

Triviality abort_lookup_untouched:
  !xs acc runs id.
    ~MEM id (MAP (\i. i.inst_id) xs) ==>
    FLOOKUP (FST (FOLDL abort_run_dep_step (acc, runs) xs)) id = FLOOKUP acc id
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `dft_abort_kind h.inst_opcode = NoFail` >>
  simp[abort_run_dep_step_def, LET_THM, FLOOKUP_UPDATE]
QED

Triviality abort_lookup_untouched_state:
  ~MEM id (MAP (\i. i.inst_id) xs) ==>
  FLOOKUP (FST (FOLDL abort_run_dep_step st xs)) id = FLOOKUP (FST st) id
Proof
  PairCases_on `st` >> simp[abort_lookup_untouched]
QED

Triviality abort_revert_run_keeps_previous:
  !xs acc prv cur.
    EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
               dft_abort_kind i.inst_opcode = CanRevert) xs /\
    cur <> [] /\ dft_abort_kind (HD cur).inst_opcode = CanRevert ==>
    FST (SND (FOLDL abort_run_dep_step (acc, (prv, cur)) xs)) = prv /\
    SND (SND (FOLDL abort_run_dep_step (acc, (prv, cur)) xs)) <> [] /\
    dft_abort_kind (HD (SND (SND (FOLDL abort_run_dep_step
      (acc, (prv, cur)) xs)))).inst_opcode = CanRevert
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `dft_abort_kind h.inst_opcode = NoFail` >>
  gvs[abort_run_dep_step_def, abort_run_step_def, LET_THM] >>
  first_x_assum irule >> Cases_on `cur` >> gvs[]
QED

Triviality abort_revert_run_starts_with_empty_previous:
  !xs acc cur.
    EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
               dft_abort_kind i.inst_opcode = CanRevert) xs /\
    (cur = [] \/ dft_abort_kind (HD cur).inst_opcode = CanRevert) ==>
    FST (SND (FOLDL abort_run_dep_step (acc, ([], cur)) xs)) = [] /\
    (SND (SND (FOLDL abort_run_dep_step (acc, ([], cur)) xs)) = [] \/
     dft_abort_kind (HD (SND (SND (FOLDL abort_run_dep_step
       (acc, ([], cur)) xs)))).inst_opcode = CanRevert)
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `dft_abort_kind h.inst_opcode = NoFail` >>
  Cases_on `cur` >> gvs[abort_run_dep_step_def, abort_run_step_def, LET_THM] >>
  first_x_assum irule >> simp[]
QED

Triviality assert_step_lookup:
  inst.inst_opcode = ASSERT /\
  (FLOOKUP acc inst.inst_id = NONE \/ FLOOKUP acc inst.inst_id = SOME []) ==>
  FLOOKUP (FST (abort_run_dep_step (acc,runs) inst)) inst.inst_id =
    SOME (nub_first (FST (abort_run_step runs inst)))
Proof
  strip_tac >> gvs[abort_run_dep_step_def, dft_abort_kind_def, LET_THM,
                   FLOOKUP_UPDATE]
QED

Triviality assert_step_current:
  inst.inst_opcode = ASSERT ==>
  SND (abort_run_step runs inst) <> [] /\
  dft_abort_kind (HD (SND (abort_run_step runs inst))).inst_opcode = CanRevert
Proof
  PairCases_on `runs` >> Cases_on `runs1` >>
  rw[abort_run_step_def, dft_abort_kind_def] >>
  gvs[dft_abort_kind_def]
QED

Triviality assert_step_previous:
  inst.inst_opcode = ASSERT /\ SND runs <> [] /\
  dft_abort_kind (HD (SND runs)).inst_opcode = CanRevert ==>
  FST (abort_run_step runs inst) = FST runs
Proof
  PairCases_on `runs` >> simp[abort_run_step_def, dft_abort_kind_def]
QED

Triviality assert_step_state:
  inst.inst_opcode = ASSERT ==>
  SND (abort_run_dep_step st inst) = abort_run_step (SND st) inst
Proof
  PairCases_on `st` >> simp[abort_run_dep_step_def, dft_abort_kind_def, LET_THM]
QED

Triviality assert_step_lookup_state:
  inst.inst_opcode = ASSERT /\
  (FLOOKUP (FST st) inst.inst_id = NONE \/ FLOOKUP (FST st) inst.inst_id = SOME []) ==>
  FLOOKUP (FST (abort_run_dep_step st inst)) inst.inst_id =
    SOME (nub_first (FST (SND (abort_run_dep_step st inst))))
Proof
  PairCases_on `st` >> metis_tac[assert_step_lookup, assert_step_state, pairTheory.FST, pairTheory.SND]
QED

Triviality abort_lookup_same_revert_run:
  ALL_DISTINCT (MAP (\i. i.inst_id) (pre ++ [x] ++ mid ++ [y] ++ post)) /\
  x.inst_opcode = ASSERT /\ y.inst_opcode = ASSERT /\
  EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
             dft_abort_kind i.inst_opcode = CanRevert) mid /\
  (FLOOKUP eda x.inst_id = NONE \/ FLOOKUP eda x.inst_id = SOME []) /\
  (FLOOKUP eda y.inst_id = NONE \/ FLOOKUP eda y.inst_id = SOME []) ==>
  FLOOKUP (FST (FOLDL abort_run_dep_step (eda, ([], []))
      (pre ++ [x] ++ mid ++ [y] ++ post))) y.inst_id =
  FLOOKUP (FST (FOLDL abort_run_dep_step (eda, ([], []))
      (pre ++ [x] ++ mid ++ [y] ++ post))) x.inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~MEM x.inst_id (MAP (\i. i.inst_id) pre) /\
   ~MEM x.inst_id (MAP (\i. i.inst_id) (mid ++ [y] ++ post)) /\
   ~MEM y.inst_id (MAP (\i. i.inst_id) (pre ++ [x] ++ mid)) /\
   ~MEM y.inst_id (MAP (\i. i.inst_id) post)` by
    gvs[MAP_APPEND, ALL_DISTINCT_APPEND] >>
  qabbrev_tac `st0 = FOLDL abort_run_dep_step (eda,([],[])) pre` >>
  qabbrev_tac `st1 = abort_run_dep_step st0 x` >>
  qabbrev_tac `st2 = FOLDL abort_run_dep_step st1 mid` >>
  `FLOOKUP (FST st0) x.inst_id = FLOOKUP eda x.inst_id /\
   FLOOKUP (FST st2) y.inst_id = FLOOKUP eda y.inst_id` by
    (conj_tac
     >- simp[Abbr `st0`, abort_lookup_untouched] >>
     qspecl_then [`pre ++ [x] ++ mid`, `eda`, `([],[])`, `y.inst_id`]
       mp_tac abort_lookup_untouched >>
     simp[Abbr `st0`, Abbr `st1`, Abbr `st2`, FOLDL_APPEND]) >>
  `SND st1 = abort_run_step (SND st0) x` by
    (simp[Abbr `st1`] >> metis_tac[assert_step_state]) >>
  `SND (SND st1) <> [] /\
   dft_abort_kind (HD (SND (SND st1))).inst_opcode = CanRevert` by
    metis_tac[assert_step_current] >>
  `FST (SND st2) = FST (SND st1) /\ SND (SND st2) <> [] /\
   dft_abort_kind (HD (SND (SND st2))).inst_opcode = CanRevert` by
    (qspecl_then [`mid`, `FST st1`, `FST (SND st1)`, `SND (SND st1)`]
       mp_tac abort_revert_run_keeps_previous >>
     qpat_assum `Abbrev (st2 = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th, pairTheory.PAIR]) >>
     metis_tac[]) >>
  `FST (SND (abort_run_dep_step st2 y)) = FST (SND st1)` by
    metis_tac[assert_step_previous, assert_step_state] >>
  `FLOOKUP (FST st1) x.inst_id = SOME (nub_first (FST (SND st1)))` by
    (qpat_assum `Abbrev (st1 = _)`
       (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     irule assert_step_lookup_state >> metis_tac[]) >>
  `FLOOKUP (FST (abort_run_dep_step st2 y)) y.inst_id =
      SOME (nub_first (FST (SND st1)))` by metis_tac[assert_step_lookup_state] >>
  `FLOOKUP (FST (FOLDL abort_run_dep_step st1 (mid ++ [y] ++ post)))
     x.inst_id = FLOOKUP (FST st1) x.inst_id` by metis_tac[abort_lookup_untouched_state] >>
  `FLOOKUP (FST (FOLDL abort_run_dep_step (abort_run_dep_step st2 y) post))
     y.inst_id = FLOOKUP (FST (abort_run_dep_step st2 y)) y.inst_id` by
    metis_tac[abort_lookup_untouched_state] >>
  pop_assum mp_tac >>
  qpat_x_assum `FLOOKUP (FST (FOLDL _ st1 _)) _ = _` mp_tac >>
  simp[Abbr `st0`, Abbr `st1`, Abbr `st2`, FOLDL_APPEND] >>
  metis_tac[]
QED


Triviality assert_build_eda_lookup:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\ MEM inst bi /\
  inst.inst_opcode = ASSERT ==>
  FLOOKUP (build_eda bi) inst.inst_id = NONE \/
  FLOOKUP (build_eda bi) inst.inst_id = SOME []
Proof
  strip_tac >> irule build_eda_pure_lookup >>
  simp[read_effects_def, write_effects_def, empty_effects_def]
QED

Theorem dft_eda_same_assert_run:
  bi = pre ++ [x] ++ mid ++ [y] ++ post /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  x.inst_opcode = ASSERT /\ y.inst_opcode = ASSERT /\
  EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
             dft_abort_kind i.inst_opcode = CanRevert) mid ==>
  FLOOKUP (dft_eda bi) y.inst_id = FLOOKUP (dft_eda bi) x.inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM x bi /\ MEM y bi` by simp[] >>
  `FLOOKUP (build_eda bi) x.inst_id = NONE \/
   FLOOKUP (build_eda bi) x.inst_id = SOME []` by metis_tac[assert_build_eda_lookup] >>
  `FLOOKUP (build_eda bi) y.inst_id = NONE \/
   FLOOKUP (build_eda bi) y.inst_id = SOME []` by metis_tac[assert_build_eda_lookup] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) (FILTER (\i. ~is_pseudo i.inst_opcode) bi))` by
    metis_tac[dftPipelineInvarTheory.all_distinct_map_filter] >>
  gvs[dft_eda_def, add_abort_run_deps_def, LET_THM, FILTER_APPEND, is_pseudo_def] >>
  irule abort_lookup_same_revert_run >>
  fs[EVERY_FILTER, EVERY_MEM]
QED

Theorem dft_eda_first_assert_run:
  bi = pre ++ [inst] ++ post /\
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  inst.inst_opcode = ASSERT /\
  EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
             dft_abort_kind i.inst_opcode = CanRevert) pre ==>
  FLOOKUP (dft_eda bi) inst.inst_id = SOME []
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM inst bi` by simp[] >>
  qabbrev_tac `prf = FILTER (\i. ~is_pseudo i.inst_opcode) pre` >>
  qabbrev_tac `suf = FILTER (\i. ~is_pseudo i.inst_opcode) post` >>
  `~MEM inst.inst_id (MAP (\i. i.inst_id) prf) /\
   ~MEM inst.inst_id (MAP (\i. i.inst_id) suf)` by
    (qpat_x_assum `ALL_DISTINCT _` mp_tac >>
     simp[ALL_DISTINCT_APPEND, MAP_APPEND, Abbr `prf`, Abbr `suf`, MEM_MAP, MEM_FILTER] >>
     metis_tac[]) >>
  `EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
             dft_abort_kind i.inst_opcode = CanRevert) prf` by
    fs[Abbr `prf`, EVERY_FILTER, EVERY_MEM] >>
  qabbrev_tac `st = FOLDL abort_run_dep_step (build_eda bi, ([], [])) prf` >>
  `FST (SND st) = [] /\
   (SND (SND st) = [] \/ dft_abort_kind (HD (SND (SND st))).inst_opcode = CanRevert)` by
    (qspecl_then [`prf`, `build_eda bi`, `[]`] mp_tac
       abort_revert_run_starts_with_empty_previous >> simp[Abbr `st`]) >>
  `FST (abort_run_step (SND st) inst) = []` by
    (Cases_on `SND (SND st) = []`
     >- (Cases_on `SND st` >> gvs[abort_run_step_def, dft_abort_kind_def]) >>
     metis_tac[assert_step_previous]) >>
  `FLOOKUP (FST st) inst.inst_id = FLOOKUP (build_eda bi) inst.inst_id` by
    simp[Abbr `st`, abort_lookup_untouched] >>
  `FLOOKUP (FST (abort_run_dep_step st inst)) inst.inst_id =
    SOME (nub_first (FST (SND (abort_run_dep_step st inst))))` by
    metis_tac[assert_step_lookup_state, assert_build_eda_lookup] >>
  `FLOOKUP (FST (abort_run_dep_step st inst)) inst.inst_id = SOME []` by
    fs[assert_step_state, passSharedDefsTheory.nub_first_def] >>
  `FLOOKUP (FST (FOLDL abort_run_dep_step (abort_run_dep_step st inst) suf))
    inst.inst_id = SOME []` by metis_tac[abort_lookup_untouched_state] >>
  qpat_x_assum `FLOOKUP (FST (FOLDL _ _ suf)) _ = _` mp_tac >>
  simp[dft_eda_def, add_abort_run_deps_def, LET_THM, FILTER_APPEND, is_pseudo_def,
       Abbr `st`, Abbr `prf`, Abbr `suf`, FOLDL_APPEND]
QED
