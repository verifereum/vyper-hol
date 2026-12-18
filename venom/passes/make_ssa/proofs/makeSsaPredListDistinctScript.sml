Theory makeSsaPredListDistinct
Ancestors
  cfgDefs venomInst list finite_map

Theorem ordered_insert_distinct[local]:
  !x xs. ALL_DISTINCT xs ==> ALL_DISTINCT (ordered_set_insert x xs)
Proof
  simp[ordered_set_insert_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[ALL_DISTINCT_APPEND]
QED

Theorem pred_map_update_distinct[local]:
  (!k. ALL_DISTINCT (fmap_lookup_list m k)) /\ ALL_DISTINCT xs ==>
  !k. ALL_DISTINCT (fmap_lookup_list (m |+ (l,xs)) k)
Proof
  simp[fmap_lookup_list_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> IF_CASES_TAC >> simp[]
QED

Theorem pred_init_fold_distinct:
  !bbs m. (!k. ALL_DISTINCT (fmap_lookup_list m k)) ==>
  !k. ALL_DISTINCT (fmap_lookup_list
    (FOLDL (\m bb. m |+ (bb.bb_label, [])) m bbs) k)
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
  irule pred_map_update_distinct >> simp[]
QED

Theorem pred_inner_fold_distinct[local]:
  !ls m l. (!k. ALL_DISTINCT (fmap_lookup_list m k)) ==>
  !k. ALL_DISTINCT (fmap_lookup_list
    (FOLDR (\succ m2. m2 |+ (succ, ordered_set_insert l (fmap_lookup_list m2 succ))) m ls) k)
Proof
  Induct >> simp[] >> rpt strip_tac >>
  irule pred_map_update_distinct >>
  simp[ordered_insert_distinct]
QED

Theorem pred_outer_fold_distinct:
  !bbs m succs. (!k. ALL_DISTINCT (fmap_lookup_list m k)) ==>
  !k. ALL_DISTINCT (fmap_lookup_list
    (FOLDL (\m bb. FOLDR (\succ m2.
       m2 |+ (succ, ordered_set_insert bb.bb_label (fmap_lookup_list m2 succ)))
       m (fmap_lookup_list succs bb.bb_label)) m bbs) k)
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
  irule pred_inner_fold_distinct >> simp[]
QED
