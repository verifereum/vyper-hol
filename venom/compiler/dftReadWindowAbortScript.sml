Theory dftReadWindowAbort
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


Triviality assert_build_eda_lookup:
  ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\ MEM inst bi /\
  inst.inst_opcode = ASSERT ==>
  FLOOKUP (build_eda bi) inst.inst_id = NONE \/
  FLOOKUP (build_eda bi) inst.inst_id = SOME []
Proof
  strip_tac >> irule build_eda_pure_lookup >>
  simp[read_effects_def, write_effects_def, empty_effects_def]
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
