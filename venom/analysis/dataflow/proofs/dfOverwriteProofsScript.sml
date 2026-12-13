Theory dfOverwriteProofs
Ancestors
  dfAnalyzeDefs finite_map list
Libs
  pairLib

Theorem df_fold_forward_final:
  !insts acc idx inst_map.
    FST (df_fold_forward transfer lbl insts idx acc inst_map) =
    FOLDL (\v inst. transfer inst v) acc insts
Proof
  Induct >> simp[df_fold_forward_def]
QED

Theorem df_process_overwrite_boundary:
  iteration.di_overwrite ==>
  df_boundary bottom
    (df_process_block_with iteration dir bottom join transfer edge_transfer
      ctx entry cfg bbs lbl st) other =
  if other = lbl then
    FST (df_fold_block dir (transfer ctx) lbl
      (case lookup_block lbl bbs of NONE => [] | SOME bb => bb.bb_instructions)
      (df_joined_val_with iteration dir bottom join edge_transfer ctx
        entry cfg st lbl))
  else df_boundary bottom st other
Proof
  strip_tac >> simp[df_process_block_with_def] >>
  pairarg_tac >> simp[] >>
  Cases_on `other = lbl` >> gvs[] >>
  Cases_on `df_boundary bottom st lbl = final_val` >>
  fs[df_boundary_def, FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem df_process_block_with_inst:
  (df_process_block_with iteration dir bottom join transfer edge_transfer
    ctx entry cfg bbs lbl st).ds_inst = st.ds_inst
Proof
  simp[df_process_block_with_def] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[]
QED

Theorem df_init_boundary:
  df_boundary bottom (init_df_state bottom lbls) lbl = bottom
Proof
  `!ls m.
     (FLOOKUP m lbl = NONE \/ FLOOKUP m lbl = SOME bottom) ==>
     FLOOKUP (FOLDL (\m l. m |+ (l,bottom)) m ls) lbl = NONE \/
     FLOOKUP (FOLDL (\m l. m |+ (l,bottom)) m ls) lbl = SOME bottom` by
    (Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
     simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> gvs[]) >>
  simp[init_df_state_def, df_boundary_def] >>
  first_x_assum (qspecl_then [`lbls`, `FEMPTY`] mp_tac) >> simp[] >>
  Cases_on `FLOOKUP (FOLDL (\m l. m |+ (l,bottom)) FEMPTY lbls) lbl` >> simp[]
QED

Theorem df_process_block_with_other:
  other <> lbl ==>
  FLOOKUP (df_process_block_with iteration dir bottom join transfer
    edge_transfer ctx entry cfg bbs lbl st).ds_boundary other =
  FLOOKUP st.ds_boundary other
Proof
  strip_tac >> simp[df_process_block_with_def] >>
  pairarg_tac >> simp[FLOOKUP_UPDATE] >> IF_CASES_TAC >> simp[FLOOKUP_UPDATE]
QED
