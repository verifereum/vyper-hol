Theory dftReadWindowAbortTrial
Ancestors dftNonSsa dftDefs dftStructural venomEffects venomInst
  finite_map list rich_list arithmetic decodeAbortDefs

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

Triviality abort_slice_when_compatible:
  (!i. lo <= i /\ i < hi ==>
      dft_abort_kind (EL i bi).inst_opcode = NoFail \/
      dft_abort_kind (EL i bi).inst_opcode = CanRevert) /\
  lo <= hi /\ hi <= LENGTH bi ==>
  EVERY (\i. dft_abort_kind i.inst_opcode = NoFail \/
             dft_abort_kind i.inst_opcode = CanRevert)
    (TAKE (hi - lo) (DROP lo bi))
Proof
  strip_tac >>
  `hi - lo <= LENGTH (DROP lo bi)` by simp[] >>
  simp[EVERY_EL, LENGTH_TAKE_EQ] >> rpt strip_tac >>
  `n + lo < hi /\ lo <= n + lo /\ n + lo < LENGTH bi` by
    (qpat_x_assum `n < hi - lo` mp_tac >>
     qpat_x_assum `lo <= hi` mp_tac >>
     qpat_x_assum `hi <= LENGTH bi` mp_tac >>
     numLib.DECIDE_TAC) >>
  simp[EL_TAKE, EL_DROP]
QED

Triviality abort_slice_split:
  j < p /\ p < LENGTH bi ==>
  bi = TAKE j bi ++ [EL j bi] ++
    TAKE (p - SUC j) (DROP (SUC j) bi) ++ [EL p bi] ++ DROP (SUC p) bi
Proof
  strip_tac >>
  `SUC j <= p /\ j < LENGTH bi` by metis_tac[LESS_TRANS, LESS_EQ] >>
  `p - SUC j + SUC j = p` by simp[SUB_ADD] >>
  `p - SUC j < LENGTH (DROP (SUC j) bi)` by
    (qpat_x_assum `SUC j <= p` mp_tac >>
     qpat_x_assum `p < LENGTH bi` mp_tac >>
     simp[LENGTH_DROP] >> numLib.DECIDE_TAC) >>
  qspecl_then [`p - SUC j`, `DROP (SUC j) bi`] mp_tac TAKE_DROP_SUC >>
  simp[DROP_DROP_T, EL_DROP, ADD1, ADD_ASSOC] >> strip_tac >>
  qspecl_then [`j`, `bi`] mp_tac TAKE_DROP_SUC >>
  pop_assum mp_tac >>
  asm_simp_tac bool_ss [ADD1, GSYM APPEND_ASSOC] >>
  disch_then SUBST1_TAC >> simp[]
QED

Triviality dft_eda_assert_run_at:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  p < LENGTH bi /\ (EL p bi).inst_opcode = ASSERT /\
  (!i. i < p ==> dft_abort_kind (EL i bi).inst_opcode = NoFail \/
                  dft_abort_kind (EL i bi).inst_opcode = CanRevert) ==>
  FLOOKUP (dft_eda bi) (EL p bi).inst_id = SOME []
Proof
  strip_tac >> irule dft_eda_first_assert_run >> simp[] >>
  qexistsl_tac [`DROP (SUC p) bi`, `TAKE p bi`] >>
  simp[TAKE_DROP_SUC, EVERY_EL, LENGTH_TAKE_EQ, EL_TAKE]
QED

Triviality dft_eda_same_assert_run_at:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  j < p /\ p < LENGTH bi /\
  (EL j bi).inst_opcode = ASSERT /\ (EL p bi).inst_opcode = ASSERT /\
  (!i. j < i /\ i < p ==> dft_abort_kind (EL i bi).inst_opcode = NoFail \/
                           dft_abort_kind (EL i bi).inst_opcode = CanRevert) ==>
  FLOOKUP (dft_eda bi) (EL p bi).inst_id = FLOOKUP (dft_eda bi) (EL j bi).inst_id
Proof
  strip_tac >> irule dft_eda_same_assert_run >> simp[] >>
  qexistsl_tac [`TAKE (p - SUC j) (DROP (SUC j) bi)`,
                `DROP (SUC p) bi`, `TAKE j bi`] >>
  simp[abort_slice_split] >> irule abort_slice_when_compatible >>
  metis_tac[LESS_EQ, LESS_EQ_LESS_TRANS, LESS_IMP_LESS_OR_EQ]
QED

Triviality read_window_abort_compatible:
  read_window_anchored bi k m /\ k <= i /\ i <= m ==>
  dft_abort_kind (EL i bi).inst_opcode = NoFail \/
  dft_abort_kind (EL i bi).inst_opcode = CanRevert
Proof
  simp[read_window_anchored_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i = k`
  >- gvs[dft_abort_kind_def] >>
  `k < i` by metis_tac[LESS_OR_EQ] >>
  qpat_x_assum `!p. k < p /\ _ ==> _` (qspec_then `i` mp_tac) >>
  simp[pure_decode_opcode_def, operand_only_opcode_def] >>
  strip_tac >> gvs[dft_abort_kind_def]
QED

Theorem read_window_assert_abort_deps:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
  read_window_anchored bi k m /\ k < p /\ p <= m /\
  (EL p bi).inst_opcode = ASSERT /\
  ((!i. i < k ==> dft_abort_kind (EL i bi).inst_opcode = NoFail \/
                  dft_abort_kind (EL i bi).inst_opcode = CanRevert) \/
   (?j. j < k /\ (EL j bi).inst_opcode = ASSERT /\
        !i. j < i /\ i < k ==> dft_abort_kind (EL i bi).inst_opcode = NoFail \/
                               dft_abort_kind (EL i bi).inst_opcode = CanRevert)) ==>
  FLOOKUP (dft_eda bi) (EL p bi).inst_id = SOME [] \/
  ?j. j < k /\ (EL j bi).inst_opcode = ASSERT /\
      FLOOKUP (dft_eda bi) (EL p bi).inst_id = FLOOKUP (dft_eda bi) (EL j bi).inst_id
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `p < LENGTH bi` by metis_tac[read_window_anchored_def, LESS_EQ_LESS_TRANS] >>
  qpat_x_assum `(!i. i < k ==> _) \/ _` strip_assume_tac
  >- (disj1_tac >> irule dft_eda_assert_run_at >> simp[] >>
      gen_tac >> strip_tac >> Cases_on `i < k` >> simp[] >>
      irule read_window_abort_compatible >>
      qexistsl_tac [`k`,`m`] >> metis_tac[NOT_LESS, LESS_IMP_LESS_OR_EQ, LESS_EQ_TRANS]) >>
  disj2_tac >> qexists_tac `j` >> simp[] >>
  irule dft_eda_same_assert_run_at >> simp[] >>
  rpt strip_tac >> Cases_on `i < k` >> simp[] >>
  irule read_window_abort_compatible >>
  qexistsl_tac [`k`,`m`] >> metis_tac[NOT_LESS, LESS_IMP_LESS_OR_EQ, LESS_EQ_TRANS]
QED

Definition read_after_assert_def:
  read_after_assert insts k <=>
    ?j. j < k /\ (EL j insts).inst_opcode = ASSERT /\
        !i. j < i /\ i < k ==>
            ~MEM (EL i insts).inst_opcode [ASSERT_UNREACHABLE; RETURNDATACOPY; INVOKE]
End

Theorem read_after_assert_abort_run:
  read_after_assert insts k <=>
  ?j. j < k /\ (EL j insts).inst_opcode = ASSERT /\
      !i. j < i /\ i < k ==>
          dft_abort_kind (EL i insts).inst_opcode = NoFail \/
          dft_abort_kind (EL i insts).inst_opcode = CanRevert
Proof
  `!op. ~MEM op [ASSERT_UNREACHABLE; RETURNDATACOPY; INVOKE] <=>
        dft_abort_kind op = NoFail \/ dft_abort_kind op = CanRevert` by
    (Cases >> simp[dft_abort_kind_def]) >>
  simp[read_after_assert_def]
QED

Triviality abort_run_step_kinds:
  EVERY (\i. dft_abort_kind i.inst_opcode <> NoFail) (prev ++ cur) /\
  (!x. MEM x cur ==> dft_abort_kind x.inst_opcode = dft_abort_kind (HD cur).inst_opcode) /\
  (!x y. MEM x cur /\ MEM y prev ==>
         dft_abort_kind y.inst_opcode <> dft_abort_kind x.inst_opcode \/
         dft_abort_kind x.inst_opcode = AnyFail) /\
  dft_abort_kind inst.inst_opcode <> NoFail /\
  abort_run_step (prev,cur) inst = (prv,next_run) ==>
  EVERY (\i. dft_abort_kind i.inst_opcode <> NoFail) (prv ++ next_run) /\
  (!x. MEM x next_run ==> dft_abort_kind x.inst_opcode = dft_abort_kind (HD next_run).inst_opcode) /\
  (!x y. MEM x next_run /\ MEM y prv ==>
         dft_abort_kind y.inst_opcode <> dft_abort_kind x.inst_opcode \/
         dft_abort_kind x.inst_opcode = AnyFail)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `cur` >> fs[abort_run_step_def] >>
  Cases_on `dft_abort_kind inst.inst_opcode = AnyFail` >> gvs[EVERY_MEM] >>
  Cases_on `dft_abort_kind inst.inst_opcode = dft_abort_kind h.inst_opcode` >>
  gvs[EVERY_MEM, MEM_APPEND] >> metis_tac[]
QED

Triviality abort_run_fold_kinds:
  !xs st.
    EVERY (\i. dft_abort_kind i.inst_opcode <> NoFail) (FST (SND st) ++ SND (SND st)) /\
    (!x. MEM x (SND (SND st)) ==>
         dft_abort_kind x.inst_opcode = dft_abort_kind (HD (SND (SND st))).inst_opcode) /\
    (!x y. MEM x (SND (SND st)) /\ MEM y (FST (SND st)) ==>
           dft_abort_kind y.inst_opcode <> dft_abort_kind x.inst_opcode \/
           dft_abort_kind x.inst_opcode = AnyFail) ==>
    EVERY (\i. dft_abort_kind i.inst_opcode <> NoFail)
      (FST (SND (FOLDL abort_run_dep_step st xs)) ++ SND (SND (FOLDL abort_run_dep_step st xs))) /\
    (!x. MEM x (SND (SND (FOLDL abort_run_dep_step st xs))) ==>
         dft_abort_kind x.inst_opcode =
           dft_abort_kind (HD (SND (SND (FOLDL abort_run_dep_step st xs)))).inst_opcode) /\
    (!x y. MEM x (SND (SND (FOLDL abort_run_dep_step st xs))) /\
           MEM y (FST (SND (FOLDL abort_run_dep_step st xs))) ==>
           dft_abort_kind y.inst_opcode <> dft_abort_kind x.inst_opcode \/
           dft_abort_kind x.inst_opcode = AnyFail)
Proof
  Induct
  >- (simp_tac pure_ss [FOLDL] >> gen_tac >> DISCH_TAC >> first_assum ACCEPT_TAC) >>
  simp_tac pure_ss [FOLDL] >> rpt gen_tac >> PairCases_on `st` >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  first_x_assum irule >>
  Cases_on `dft_abort_kind h.inst_opcode = NoFail`
  >- (fs[abort_run_dep_step_def] >> metis_tac[]) >>
  Cases_on `abort_run_step (st1,st2) h` >>
  simp[abort_run_dep_step_def, LET_THM] >>
  drule_all abort_run_step_kinds >> simp[] >> metis_tac[]
QED
Triviality aborting_step_current_mem:
  dft_abort_kind inst.inst_opcode <> NoFail ==>
  MEM inst (SND (abort_run_step runs inst))
Proof
  PairCases_on `runs` >> Cases_on `runs1` >>
  rw[abort_run_step_def]
QED

Theorem dft_eda_assert_dep_incompatible:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\ MEM inst bi /\
  inst.inst_opcode = ASSERT /\
  FLOOKUP (dft_eda bi) inst.inst_id = SOME ds /\ MEM dep ds ==>
  MEM dep.inst_opcode [ASSERT_UNREACHABLE; RETURNDATACOPY; INVOKE]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `MEM inst bi` (fn th => assume_tac th >> mp_tac (MATCH_MP (iffLR MEM_SPLIT) th)) >>
  disch_then (qx_choose_then `pre` (qx_choose_then `post` assume_tac)) >>
  qabbrev_tac `prf = FILTER (\i. ~is_pseudo i.inst_opcode) pre` >>
  qabbrev_tac `suf = FILTER (\i. ~is_pseudo i.inst_opcode) post` >>
  `~MEM inst.inst_id (MAP (\i. i.inst_id) prf) /\
   ~MEM inst.inst_id (MAP (\i. i.inst_id) suf)` by
    (qpat_x_assum `ALL_DISTINCT _` mp_tac >>
     simp[ALL_DISTINCT_APPEND, MAP_APPEND, Abbr `prf`, Abbr `suf`, MEM_MAP, MEM_FILTER] >>
     metis_tac[]) >>
  qabbrev_tac `st0 = FOLDL abort_run_dep_step (build_eda bi, ([], [])) prf` >>
  qabbrev_tac `st1 = abort_run_dep_step st0 inst` >>
  `FLOOKUP (FST st0) inst.inst_id = FLOOKUP (build_eda bi) inst.inst_id` by
    simp[Abbr `st0`, abort_lookup_untouched] >>
  `FLOOKUP (FST st1) inst.inst_id = SOME (nub_first (FST (SND st1)))` by
    (simp[Abbr `st1`] >> metis_tac[assert_step_lookup_state, assert_build_eda_lookup]) >>
  `FLOOKUP (FST (FOLDL abort_run_dep_step st1 suf)) inst.inst_id =
    FLOOKUP (FST st1) inst.inst_id` by metis_tac[abort_lookup_untouched_state] >>
  `FILTER (\i. ~is_pseudo i.inst_opcode) bi = prf ++ [inst] ++ suf` by
    simp[Abbr `prf`, Abbr `suf`, FILTER_APPEND, is_pseudo_def] >>
  `FLOOKUP (dft_eda bi) inst.inst_id =
    FLOOKUP (FST (FOLDL abort_run_dep_step st1 suf)) inst.inst_id` by
    (qpat_x_assum `FILTER _ bi = _` (fn th =>
       simp_tac (srw_ss ()) [dft_eda_def, add_abort_run_deps_def, LET_THM, th,
            Abbr `st0`, Abbr `st1`, FOLDL_APPEND])) >>
  `MEM dep (FST (SND st1))` by metis_tac[passSharedDefsTheory.MEM_nub_first, optionTheory.SOME_11] >>
  `MEM inst (SND (SND st1))` by
    simp[Abbr `st1`, assert_step_state, aborting_step_current_mem, dft_abort_kind_def] >>
  `dft_abort_kind (HD (SND (SND st1))).inst_opcode = CanRevert` by
    (simp[Abbr `st1`, assert_step_state] >> metis_tac[assert_step_current]) >>
  `st1 = FOLDL abort_run_dep_step (build_eda bi,([],[])) (prf ++ [inst])` by
    simp[Abbr `st0`, Abbr `st1`, FOLDL_APPEND] >>
  qspecl_then [`prf ++ [inst]`, `(build_eda bi,([],[]))`] mp_tac abort_run_fold_kinds >>
  qpat_x_assum `st1 = FOLDL _ _ _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  simp[EVERY_MEM] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `dft_abort_kind dep.inst_opcode <> NoFail /\ dft_abort_kind dep.inst_opcode <> CanRevert` by
    (conj_tac >- metis_tac[] >>
     qpat_x_assum `!x y. MEM x _ /\ MEM y _ ==> _`
       (qspecl_then [`inst`, `dep`] mp_tac) >> simp[dft_abort_kind_def]) >>
  Cases_on `dep.inst_opcode` >> gvs[dft_abort_kind_def]
QED
