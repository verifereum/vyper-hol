Theory concretizeStaticEndBound
Ancestors concretizeMemLocDefs staticLayoutAllocatorProofs list pair arithmetic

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
