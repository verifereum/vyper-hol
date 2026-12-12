Theory fmpStageFmpStepsRestoreCut
Ancestors
  fmpStageFmpStepsLedgerPartition fmpStageFmpStepsLedgerRestrict
  fmpStageDallocaFrontier fmpLowerSequenceExec fmpLedgerProps
  fmpStageRel finite_map pred_set list arithmetic

Theorem fmp_restore_cut_sites:
  fmp_ledger_ok insts env t lo (ps ++ ks) /\ ps <> [] /\
  EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\
  fmp_ledger_link sm eb lo (ps ++ ks) /\
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==>
     c + z <= elo) /\
  sm' = DRESTRICT sm {key | key IN FDOM sm /\
                          FST (sm ' key) < (LAST ps).fr_lo} ==>
  fmp_sites_ok sm' fmp0 raw0 (LAST ps).fr_lo raw
Proof
  strip_tac >> irule fmp_sites_ok_restrict >>
  qexistsl [`lo`, `sm`] >> simp[] >> rpt strip_tac >>
  irule fmp_stage_cut_site_end >> metis_tac[]
QED

Theorem fmp_restore_cut_covers:
  fmp_frame_covers sm env eb lo G /\ cut <= lo /\
  sm' = DRESTRICT sm {key | key IN FDOM sm /\ FST (sm ' key) < cut} ==>
  fmp_frame_covers sm' env eb cut G
Proof
  rw[fmp_frame_covers_def] >>
  gvs[FLOOKUP_DRESTRICT] >> metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem fmp_restore_cut_link:
  fmp_ledger_ok insts env t lo (ps ++ ks) /\ ps <> [] /\
  fmp_ledger_link sm eb lo (ps ++ ks) /\
  sm' = DRESTRICT sm {key | key IN FDOM sm /\
                          FST (sm ' key) < (LAST ps).fr_lo} ==>
  fmp_ledger_link sm' eb (LAST ps).fr_lo ks
Proof
  strip_tac >> irule fmp_stage_cut_ledger_link >> simp[] >>
  qexistsl [`env`, `insts`, `lo`, `sm`, `t`] >> simp[] >>
  simp[FLOOKUP_DRESTRICT] >> rpt strip_tac >> gvs[]
QED

Triviality restore_ledger_ok_erase:
  !rs top. fmp_ledger_ok (fn_insts (strip_dalloca_restores fn)) env t top rs <=>
           fmp_ledger_ok (fn_insts fn) env t top rs
Proof
  Induct >> simp[fmp_ledger_ok_def, fmp_dalloca_query_strip]
QED

Triviality restore_cut_env_at:
  fmp_ledger_ok (fn_insts analyzed) env t lo (ps ++ ks) /\ ps <> [] /\
  EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\
  fmp_ledger_link sm eb lo (ps ++ ks) /\
  fmp_frame_covers sm env eb lo
    (DRESTRICT G (set (live_vars_at live (FST p) (SND p)))) /\
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  MAP (\r. r.fr_mark) ps = popped /\
  fmp_pop_at infos analyzed live env p inst st = (popped,kept) /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==>
     c + z <= elo) /\
  fmp_env_rel sm fn (live_vars_at live (FST p) (SND p)) G tv s t /\
  sm' = DRESTRICT sm {key | key IN FDOM sm /\
                          FST (sm ' key) < (LAST ps).fr_lo} ==>
  fmp_env_rel sm' fn (live_vars_at live (FST p) (SND p)) G tv s t
Proof
  strip_tac >> irule fmp_env_rel_transport >> qexists `sm` >> simp[] >>
  rpt strip_tac >> Cases_on `FLOOKUP sm (b,z)`
  >- gvs[FLOOKUP_DRESTRICT, FLOOKUP_DEF] >>
  rename1 `FLOOKUP sm (b,z) = SOME value` >> PairCases_on `value` >>
  `FLOOKUP (DRESTRICT G (set (live_vars_at live (FST p) (SND p)))) v =
    SOME (b,z)` by simp[FLOOKUP_DRESTRICT] >>
  `value0 < (LAST ps).fr_lo` by
    (`b < eb ==> value0 + z <= elo` by metis_tac[] >>
     drule_all fmp_stage_cut_live_site >> simp[]) >>
  gvs[FLOOKUP_DRESTRICT, FLOOKUP_DEF]
QED

Theorem fmp_restore_cut_env:
  fmp_ledger_ok (fn_insts fn) env t lo (ps ++ ks) /\ ps <> [] /\
  EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\
  fmp_ledger_link sm eb lo (ps ++ ks) /\
  fmp_frame_covers sm env eb lo G /\
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  MAP (\r. r.fr_mark) ps = popped /\
  fmp_pop_at infos fn live env p inst st = (popped,kept) /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==>
     c + z <= elo) /\
  fmp_env_rel sm fn (live_vars_at live (FST p) (SND p)) G tv s t /\
  sm' = DRESTRICT sm {key | key IN FDOM sm /\
                          FST (sm ' key) < (LAST ps).fr_lo} ==>
  fmp_env_rel sm' fn (live_vars_at live (FST p) (SND p)) G tv s t
Proof
  strip_tac >>
  `fmp_frame_covers sm env eb lo
    (DRESTRICT G (set (live_vars_at live (FST p) (SND p))))` by
    (qpat_x_assum `fmp_frame_covers sm env eb lo G` mp_tac >>
     simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT]) >>
  drule_all restore_cut_env_at >> simp[]
QED

Theorem fmp_restore_cut_env_erased:
  fmp_ledger_ok (fn_insts fn) env t lo (ps ++ ks) /\ ps <> [] /\
  EVERY (\r. elo <= r.fr_lo) (ps ++ ks) /\
  fmp_ledger_link sm eb lo (ps ++ ks) /\
  fmp_frame_covers sm env eb lo
    (DRESTRICT G (set (live_vars_at live (FST p) (SND p)))) /\
  fmp_sites_ok sm fmp0 raw0 lo raw /\
  MAP (\r. r.fr_mark) ps = popped /\
  fmp_pop_at infos (strip_dalloca_restores fn) live env p inst st = (popped,kept) /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) /\ b < eb ==>
     c + z <= elo) /\
  fmp_env_rel sm fn (live_vars_at live (FST p) (SND p)) G tv s t /\
  sm' = DRESTRICT sm {key | key IN FDOM sm /\
                          FST (sm ' key) < (LAST ps).fr_lo} ==>
  fmp_env_rel sm' fn (live_vars_at live (FST p) (SND p)) G tv s t
Proof
  strip_tac >>
  `fmp_ledger_ok (fn_insts (strip_dalloca_restores fn)) env t lo (ps ++ ks)` by
    simp[restore_ledger_ok_erase] >>
  drule_all restore_cut_env_at >> simp[]
QED

Theorem fmp_restore_frontier_cut:
  fmp_ledger_ok (fn_insts fn) env t lo (ps ++ ks) /\ ps <> [] /\
  EVERY (\r. floor <= r.fr_lo) (ps ++ ks) /\
  fmp_stage_frontier infos fn erased env live sm floor raw_base lo
    (ps ++ ks) raw_fmp ==>
  fmp_frontier_rel floor raw_base (LAST ps).fr_lo raw_fmp
Proof
  strip_tac >> drule_all fmp_stage_cut_bounds >> strip_tac >>
  qpat_x_assum `fmp_stage_frontier _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[Once fmp_stage_frontier_def] >> strip_tac
  >- (qpat_assum `fmp_frontier_rel floor raw_base lo raw_fmp`
        (mp_then Any irule fmp_restore_frontier) >> simp[]) >>
  `MEM r ps` by (Cases_on `ps` >> fs[]) >>
  drule_all fmp_stage_cut_region_bounds >> simp[EVERY_MEM] >> strip_tac >>
  qpat_assum `fmp_frontier_rel floor raw_base r.fr_lo raw_fmp`
    (mp_then Any irule fmp_restore_frontier) >> simp[]
QED

