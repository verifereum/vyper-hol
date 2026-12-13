Theory concretizeStaticEndBound
Ancestors concretizeMemLocDefs staticLayoutAllocatorProofs
  list pair arithmetic sorting finite_map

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
