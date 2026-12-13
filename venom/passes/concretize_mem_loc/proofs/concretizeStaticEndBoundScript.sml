Theory concretizeStaticEndBound
Ancestors concretizeMemLocDefs staticLayoutAllocatorProofs
  staticLayoutFoldProofs staticLayoutDefs concretizeLayoutInterference
  venomInst memLocDefs list pair arithmetic sorting finite_map

Triviality checked_first_fit_scan_le:
  !occupied size start pos cap.
    EVERY (\(p,s). p + s <= cap) occupied /\ start <= cap /\
    checked_first_fit_scan occupied size start = SOME pos ==>
    pos <= cap
Proof
  Induct >- simp[checked_first_fit_scan_def] >>
  Cases >> rpt gen_tac >>
  rw[checked_first_fit_scan_def] >> gvs[] >> metis_tac[]
QED

Theorem checked_first_fit_end_bound:
  EVERY (\(p,s). p + s <= cap) occupied /\
  checked_first_fit occupied bytes = SOME pos ==>
  pos + bytes <= cap + bytes
Proof
  strip_tac >> gvs[checked_first_fit_def] >>
  `pos <= cap` by
    (irule checked_first_fit_scan_le >>
     qexistsl_tac [`sort_reserved_by_pos occupied`, `bytes`, `0`] >>
     simp[EVERY_sort_reserved_by_pos]) >>
  simp[]
QED

Triviality sum_filter_alloc_le:
  !items a (keep : 'a -> bool).
    SUM (MAP SND (FILTER (\(b,_). b <> a /\ keep b) items)) <=
    SUM (MAP SND (FILTER (\(b,_). keep b) items))
Proof
  Induct >- simp[] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  first_x_assum (qspecl_then [`a`, `keep`] assume_tac) >>
  rw[] >> gvs[] >> decide_tac
QED

Triviality sum_remove_alloc:
  !items a sz (keep : 'a -> bool).
    MEM (a,sz) items /\ keep a ==>
    sz + SUM (MAP SND (FILTER (\(b,_). b <> a /\ keep b) items)) <=
    SUM (MAP SND (FILTER (\(b,_). keep b) items))
Proof
  Induct >- simp[] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  qspecl_then [`items`, `a`, `keep`] assume_tac sum_filter_alloc_le >>
  rw[] >> gvs[] >> res_tac >> decide_tac
QED

Triviality complete_alloc_step_bound:
  ALL_DISTINCT (MAP FST items) /\ MEM (a,sz) items /\
  FLOOKUP positions a = NONE /\
  EVERY (\(p,s). p + s <= cap) occupied /\
  (!b bytes p. MEM (b,bytes) items /\ FLOOKUP positions b = SOME p ==>
    p + bytes <= cap) /\
  checked_first_fit occupied sz = SOME pos ==>
  EVERY (\(p,s). p + s <= cap + sz)
    (if sz = 0 then occupied else (pos,sz)::occupied) /\
  (!b bytes p. MEM (b,bytes) items /\
    FLOOKUP (positions |+ (a,pos)) b = SOME p ==> p + bytes <= cap + sz) /\
  sz + SUM (MAP SND (FILTER (\(b,_). FLOOKUP (positions |+ (a,pos)) b = NONE)
              items)) <=
  SUM (MAP SND (FILTER (\(b,_). FLOOKUP positions b = NONE) items))
Proof
  strip_tac >> drule_all checked_first_fit_end_bound >> strip_tac >>
  rpt conj_tac
  >- (Cases_on `sz = 0` >> fs[EVERY_MEM, FORALL_PROD] >>
      rpt strip_tac >> res_tac >> decide_tac)
  >- (rpt gen_tac >> strip_tac >> Cases_on `b = a`
      >- (`bytes = sz` by metis_tac[ALL_DISTINCT_MAP_FST_size_unique] >>
          gvs[FLOOKUP_UPDATE])
      >> fs[FLOOKUP_UPDATE] >> res_tac >> decide_tac)
  >> `(\(b,s:num). FLOOKUP (positions |+ (a,pos)) b = NONE) =
      (\(b,s). b <> a /\ FLOOKUP positions b = NONE)` by
        (simp[FUN_EQ_THM, FORALL_PROD, FLOOKUP_UPDATE] >>
         gen_tac >> Cases_on `b = a` >> gvs[]) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`items`, `a`, `sz`, `\b. FLOOKUP positions b = NONE`] mp_tac
    sum_remove_alloc >> simp[]
QED

Theorem complete_alloc_positions_aux_end_bound:
  !insts items positions occupied completed cap.
    ALL_DISTINCT (MAP FST items) /\
    (!inst a sz. MEM inst insts /\ exact_static_alloca inst = SOME (a,sz) ==>
      MEM (a,sz) items) /\
    EVERY (\(p,s). p + s <= cap) occupied /\
    (!a sz p. MEM (a,sz) items /\ FLOOKUP positions a = SOME p ==>
      p + sz <= cap) /\
    complete_alloc_positions_aux insts positions occupied = SOME completed ==>
    !a sz p. MEM (a,sz) items /\ FLOOKUP completed a = SOME p ==>
    p + sz <= cap +
      SUM (MAP SND (FILTER (\(b,_). FLOOKUP positions b = NONE) items))
Proof
  Induct_on `insts`
  >- (simp[complete_alloc_positions_aux_def] >> rpt strip_tac >>
      res_tac >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  `!inst a sz. MEM inst insts /\ exact_static_alloca inst = SOME (a,sz) ==>
    MEM (a,sz) items` by metis_tac[MEM] >>
  `!a sz. exact_static_alloca h = SOME (a,sz) ==> MEM (a,sz) items` by
    metis_tac[MEM] >>
  Cases_on `h.inst_opcode = ALLOCA`
  >- (Cases_on `exact_static_alloca_size h` >>
      fs[complete_alloc_positions_aux_def] >>
      rename1 `exact_static_alloca_size h = SOME sz` >>
      Cases_on `FLOOKUP positions (Allocation h.inst_id)`
      >- (Cases_on `checked_first_fit occupied sz` >> fs[] >>
          rename1 `checked_first_fit occupied sz = SOME pos` >>
          `MEM (Allocation h.inst_id,sz) items` by
            (qpat_x_assum `!a sz. exact_static_alloca h = _ ==> _` irule >>
             simp[exact_static_alloca_def]) >>
          drule_all complete_alloc_step_bound >> strip_tac >>
          qpat_x_assum `!xs ps rs done n. _ ==> _` (qspecl_then
            [`items`, `positions |+ (Allocation h.inst_id,pos)`,
             `if sz = 0 then occupied else (pos,sz)::occupied`,
             `completed`, `cap + sz`] mp_tac) >>
          impl_tac >- (gvs[] >> metis_tac[ADD_COMM]) >>
          rpt strip_tac >> res_tac >> decide_tac)
      >> fs[] >>
      qpat_x_assum `!xs ps rs done n. _ ==> _`
        (qspecl_then [`items`, `positions`, `occupied`, `completed`, `cap`] mp_tac) >>
      simp[] >> (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> simp[]) >>
  fs[complete_alloc_positions_aux_def] >>
  qpat_x_assum `!xs ps rs done n. _ ==> _`
    (qspecl_then [`items`, `positions`, `occupied`, `completed`, `cap`] mp_tac) >>
  simp[] >> (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> simp[]
QED

Theorem first_fit_pos_le:
  !occupied size start cap.
    EVERY (\(p,s). p + s <= cap) occupied /\ start <= cap ==>
    first_fit_pos occupied size start <= cap
Proof
  Induct >- simp[Once first_fit_pos_def] >>
  Cases >> rpt gen_tac >>
  once_rewrite_tac[first_fit_pos_def] >> rw[] >> metis_tac[]
QED

Triviality allocate_one_pos_le:
  EVERY (\(p,s). p + s <= cap) occupied ==>
  FST (allocate_one occupied bytes) <= cap
Proof
  strip_tac >>
  simp[allocate_one_def] >>
  irule first_fit_pos_le >>
  fs[EVERY_MEM, QSORT_MEM]
QED

Theorem allocate_with_livesets_end_bound:
  !pending occupied prior positions items cap.
    EVERY (\(p,s). p + s <= cap) occupied /\
    EVERY (\(_,_,p,s). p + s <= cap) prior /\
    (!a sz p. MEM (a,sz) items /\ FLOOKUP positions a = SOME p ==>
       p + sz <= cap) /\
    (!a live sz other.
      MEM (a,live,sz) pending /\ MEM (a,other) items ==> other = sz) ==>
    !a sz p. MEM (a,sz) items /\
      FLOOKUP (allocate_with_livesets occupied prior pending positions) a =
        SOME p ==> p + sz <= cap + SUM (MAP (\(_,_,s). s) pending)
Proof
  Induct_on `pending`
  >- (simp[allocate_with_livesets_def] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `reserved = occupied ++
    MAP (\(_,_,p,s). (p,s))
      (FILTER (\(_,other,_,_). sinter inst_addr_to other h1 <> []) prior)` >>
  qabbrev_tac `pos = FST (allocate_one reserved h2)` >>
  `pos <= cap` by
    (simp[Abbr `pos`] >> irule allocate_one_pos_le >>
     fs[Abbr `reserved`, EVERY_MAP, EVERY_MEM, MEM_FILTER, FORALL_PROD] >>
     metis_tac[]) >>
  qpat_x_assum `!occ pre ps xs n. _ ==> _` (qspecl_then
    [`occupied`, `prior ++ [(h0,h1,pos,h2)]`,
     `positions |+ (h0,pos)`, `items`, `cap + h2`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac
      >- (fs[EVERY_MEM, FORALL_PROD] >> rpt strip_tac >>
          res_tac >> decide_tac)
      >- (fs[EVERY_MEM, FORALL_PROD] >> rpt strip_tac >>
          gvs[] >> res_tac >> decide_tac)
      >- (rpt gen_tac >> strip_tac >> Cases_on `a = h0`
          >- (gvs[FLOOKUP_UPDATE] >> `sz = h2` by metis_tac[MEM] >> simp[])
          >> fs[FLOOKUP_UPDATE] >>
          `p + sz <= cap` by metis_tac[] >> decide_tac)
      >> rpt strip_tac >> metis_tac[MEM]) >>
  Cases_on `allocate_one reserved h2` >>
  gvs[Abbr `pos`, allocate_with_livesets_def, GSYM arithmeticTheory.ADD_ASSOC]
QED

Theorem mk_concretize_layout_end_bound:
  static_alloca_items func = SOME items /\
  EVERY (\(p,s). p + s <= cap) reserved /\
  (!a sz p. MEM (a,sz) items /\ FLOOKUP positions a = SOME p ==>
    p + sz <= cap) /\
  mk_concretize_layout reserved positions func = SOME layout ==>
  layout.cl_eom <= cap
Proof
  rw[mk_concretize_layout_def, AllCaseEqs()] >> gvs[] >>
  drule allocation_eom_fold_success >> strip_tac >>
  qpat_x_assum `!b. _ ==> _ <= b` irule >>
  conj_tac
  >- (rpt strip_tac >>
      drule_all static_alloca_items_ALLOCA_exact >> strip_tac >>
      drule static_alloca_items_MEM >> strip_tac >>
      fs[allocation_end_def, AllCaseEqs()] >> metis_tac[]) >>
  drule global_reserved_end_success >> fs[EVERY_MEM, FORALL_PROD] >>
  metis_tac[]
QED

Triviality checked_preserved_intervals_empty_map:
  !items reserved occupied.
    checked_preserved_intervals_aux items FEMPTY reserved occupied =
    SOME occupied
Proof
  Induct >> simp[checked_preserved_intervals_aux_def, FORALL_PROD]
QED

Theorem compute_function_layout_eval_end_bound:
  static_alloca_items func = SOME items /\
  func.fn_forced_alloc_positions = FEMPTY /\
  EVERY (\(p,s). p + s <= cap) reserved /\
  compute_function_layout_eval reserved func = SOME layout ==>
  layout.cl_eom <= cap + SUM (MAP SND items)
Proof
  rw[compute_function_layout_eval_def, complete_alloc_positions_def,
     complete_alloc_positions_with_items_def, forced_alloc_keys_valid_def,
     candidate_alloc_keys_valid_def, merge_forced_positions_empty,
     checked_preserved_intervals_def, checked_preserved_intervals_empty_map,
     AllCaseEqs()] >>
  gvs[merge_forced_positions_empty, checked_preserved_intervals_empty_map] >>
  rename1 `complete_alloc_positions_aux _ FEMPTY reserved = SOME completed` >>
  irule mk_concretize_layout_end_bound >>
  qexistsl_tac [`func`, `items`, `completed`, `reserved`] >>
  simp[] >>
  reverse conj_tac
  >- (fs[EVERY_MEM, FORALL_PROD] >> rpt strip_tac >> res_tac >> decide_tac) >>
  qspecl_then [`fn_insts func`, `items`, `FEMPTY`, `reserved`, `completed`, `cap`]
    mp_tac complete_alloc_positions_aux_end_bound >>
  simp[] >>
  impl_tac
  >- (rpt conj_tac
      >- metis_tac[static_alloca_items_ALL_DISTINCT]
      >> rpt strip_tac >> drule static_alloca_items_MEM >>
      simp[] >> strip_tac >>
      qexists_tac `inst` >> simp[] >>
      fs[exact_static_alloca_def, exact_static_alloca_size_def, AllCaseEqs()]) >>
  simp[FILTER_pair_constant]
QED
