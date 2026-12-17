Theory dfOverwriteProofs
Ancestors
  dfAnalyzeDefs worklistDefs cfgDefs finite_map list pred_set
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

Theorem df_process_block_with_changed:
  (df_boundary bottom
    (df_process_block_with iteration dir bottom join transfer edge_transfer
      ctx entry cfg bbs lbl st) lbl <> df_boundary bottom st lbl) <=>
  df_process_block_with iteration dir bottom join transfer edge_transfer
    ctx entry cfg bbs lbl st <> st
Proof
  simp[df_process_block_with_def] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >> simp[] >>
  qabbrev_tac `new = if iteration.di_overwrite then final_val
                     else join (df_boundary bottom st lbl) final_val` >>
  `df_boundary bottom (st with ds_boundary := st.ds_boundary |+ (lbl,new)) lbl =
    new` by simp[df_boundary_def, FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem df_process_block_with_domain:
  lbl IN FDOM st.ds_boundary ==>
  FDOM (df_process_block_with iteration dir bottom join transfer edge_transfer
    ctx entry cfg bbs lbl st).ds_boundary = FDOM st.ds_boundary
Proof
  strip_tac >> simp[df_process_block_with_def] >>
  pairarg_tac >> simp[] >> IF_CASES_TAC >> gvs[EXTENSION] >> metis_tac[]
QED

Theorem df_init_boundary_domain:
  FDOM (init_df_state bottom lbls).ds_boundary = set lbls
Proof
  `!ls:string list. !m. FDOM (FOLDL (\m lbl. m |+ (lbl, bottom:'a)) m ls) =
    FDOM m UNION set ls` by
    (Induct >> simp[pred_setTheory.EXTENSION] >> metis_tac[]) >>
  simp[init_df_state_def]
QED

Theorem df_populate_inst_with_boundary:
  (df_populate_inst_with iteration dir bottom join transfer edge_transfer
    ctx entry cfg bbs lbls st).ds_boundary = st.ds_boundary
Proof
  simp[df_populate_inst_with_def, pairTheory.ELIM_UNCURRY] >>
  qmatch_goalsub_abbrev_tac `FOLDL populate st lbls` >>
  `!labels acc. (FOLDL populate acc labels).ds_boundary = acc.ds_boundary` by
    (Induct >> simp[] >> rpt gen_tac >>
     simp[Abbr`populate`]) >>
  simp[]
QED

Theorem df_joined_val_with_dep_cong:
  (!pred. MEM pred (cfg_preds_of cfg lbl) ==>
          df_boundary bottom st pred = df_boundary bottom other pred) ==>
  df_joined_val_with iteration Forward bottom join edge_transfer
    ctx entry cfg st lbl =
  df_joined_val_with iteration Forward bottom join edge_transfer
    ctx entry cfg other lbl
Proof
  strip_tac >>
  `MAP (\pred.
          let value = df_boundary bottom st pred in
          case iteration.di_missing_neighbor of
            NONE => edge_transfer ctx pred lbl value
          | SOME missing => if value = bottom then missing
                            else edge_transfer ctx pred lbl value)
        (cfg_preds_of cfg lbl) =
    MAP (\pred.
          let value = df_boundary bottom other pred in
          case iteration.di_missing_neighbor of
            NONE => edge_transfer ctx pred lbl value
          | SOME missing => if value = bottom then missing
                            else edge_transfer ctx pred lbl value)
        (cfg_preds_of cfg lbl)` by (irule MAP_CONG >> simp[]) >>
  simp[df_joined_val_with_def] >>
  Cases_on `entry` >> simp[] >>
  rename1 `SOME seed` >> PairCases_on `seed` >> simp[]
QED

Theorem df_overwrite_fixpoint_populate:
  iteration.di_overwrite /\
  is_fixpoint (df_process_block_with iteration Forward bottom join transfer
     edge_transfer ctx entry cfg bbs) reached st ==>
  is_fixpoint (df_process_block_with iteration Forward bottom join transfer
    edge_transfer ctx entry cfg bbs) reached
    (df_populate_inst_with iteration Forward bottom join transfer edge_transfer
      ctx entry cfg bbs lbls st)
Proof
  simp[is_fixpoint_def] >> strip_tac >> rpt strip_tac >>
  qabbrev_tac `populated = df_populate_inst_with iteration Forward bottom join
                       transfer edge_transfer ctx entry cfg bbs lbls st` >>
  `populated.ds_boundary = st.ds_boundary` by
    simp[Abbr`populated`, df_populate_inst_with_boundary] >>
  `df_joined_val_with iteration Forward bottom join edge_transfer
         ctx entry cfg populated lbl =
     df_joined_val_with iteration Forward bottom join edge_transfer
         ctx entry cfg st lbl` by
    (irule df_joined_val_with_dep_cong >> simp[df_boundary_def]) >>
  `df_boundary bottom populated lbl = df_boundary bottom st lbl`
    by simp[df_boundary_def] >>
  `df_boundary bottom
     (df_process_block_with iteration Forward bottom join transfer edge_transfer
       ctx entry cfg bbs lbl populated) lbl =
   df_boundary bottom
     (df_process_block_with iteration Forward bottom join transfer edge_transfer
       ctx entry cfg bbs lbl st) lbl` by
    (asm_simp_tac bool_ss [df_process_overwrite_boundary]) >>
  metis_tac[df_process_block_with_changed]
QED

Theorem df_process_overwrite_deps_complete:
  iteration.di_overwrite /\
  (!src dst. MEM dst (cfg_succs_of cfg src) <=> MEM src (cfg_preds_of cfg dst)) ==>
  wl_deps_complete
    (\lbl old new. df_boundary bottom new lbl <> df_boundary bottom old lbl)
    (df_process_block_with iteration Forward bottom join transfer edge_transfer
      ctx entry cfg bbs) (cfg_succs_of cfg)
Proof
  strip_tac >> simp[wl_deps_complete_def] >>
  qx_gen_tac `lbl` >> qx_gen_tac `st` >> strip_tac >>
  qx_gen_tac `b` >> disch_tac >> CCONTR_TAC >>
  qabbrev_tac `process = df_process_block_with iteration Forward bottom join
                          transfer edge_transfer ctx entry cfg bbs` >>
  `df_joined_val_with iteration Forward bottom join edge_transfer
      ctx entry cfg (process lbl st) b =
    df_joined_val_with iteration Forward bottom join edge_transfer
      ctx entry cfg st b` by
    (irule df_joined_val_with_dep_cong >> rpt strip_tac >>
     `pred <> lbl` by metis_tac[] >>
     simp[Abbr`process`, df_process_overwrite_boundary]) >>
  Cases_on `b = lbl` >>
  gvs[Abbr`process`, df_process_overwrite_boundary]
QED
