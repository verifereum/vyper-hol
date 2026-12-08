Theory concretizeBlockEnd
Ancestors
  concretizeMemLocDefs staticLayoutDefs finite_map arithmetic list pair

Triviality foldl_live_end:
  !entries seed.
    seed <= FOLDL (\e x. MAX e (live_extent x)) seed entries /\
    (!x. MEM x entries ==> live_extent x <= FOLDL (\e x. MAX e (live_extent x)) seed entries)
Proof
  Induct >> simp[] >>
  rpt gen_tac >> first_x_assum (qspec_then `MAX seed (live_extent h)` strip_assume_tac) >>
  fs[MAX_LE] >> metis_tac[]
QED

Triviality block_end_fold_lookup:
  !blocks acc.
    (MEM lbl (MAP (\bb. bb.bb_label) blocks) \/ FLOOKUP acc lbl = SOME (bound lbl)) ==>
    FLOOKUP (FOLDL (\m bb. m |+ (bb.bb_label,bound bb.bb_label)) acc blocks)
      lbl = SOME (bound lbl)
Proof
  Induct >> simp[] >> rpt strip_tac >> first_x_assum irule >>
  simp[FLOOKUP_UPDATE] >> metis_tac[]
QED

Theorem concretize_entry_block_ends_lookup:
  MEM bb fn.fn_blocks ==>
  ?bound. FLOOKUP (concretize_entry_block_ends fuel ctx reserved layout fn)
                   bb.bb_label = SOME bound /\
    THE (global_reserved_end reserved 0) <= bound /\
    !a p sz uses.
      (MEM (a,sz) (case static_alloca_items fn of NONE => [] | SOME xs => xs) /\
       p = THE (FLOOKUP layout.cl_positions a) \/
       MEM (a,p,sz) (imported_mems_used ctx fn)) /\
      FLOOKUP (context_mem_livesets fuel ctx fn
                (bp_analyze_fuel fuel (cfg_analyze fn) fn) (cfg_analyze fn))
        a = SOME uses /\ EXISTS (\(l,k). l = bb.bb_label) uses ==>
      p + sz <= bound
Proof
  strip_tac >>
  qabbrev_tac `entry_livesets = context_mem_livesets fuel ctx fn
    (bp_analyze_fuel fuel (cfg_analyze fn) fn) (cfg_analyze fn)` >>
  qabbrev_tac `reserved_extent = THE (global_reserved_end reserved 0)` >>
  qabbrev_tac `placed_items =
    MAP (\(a,sz). (a,THE (FLOOKUP layout.cl_positions a),sz))
      (case static_alloca_items fn of NONE => [] | SOME xs => xs) ++
    imported_mems_used ctx fn` >>
  qabbrev_tac `live_extent = \lbl (a,p:num,sz).
    case FLOOKUP entry_livesets a of
      NONE => 0
    | SOME uses => if EXISTS (\(l,k). l = lbl) uses then p + sz else 0` >>
  qabbrev_tac `bb_extents = \lbl. FOLDL (\e x. MAX e (live_extent lbl x)) reserved_extent placed_items` >>
  `concretize_entry_block_ends fuel ctx reserved layout fn =
   FOLDL (\m b. m |+ (b.bb_label,bb_extents b.bb_label)) FEMPTY fn.fn_blocks` by
    (simp[concretize_entry_block_ends_def,
          Abbr `bb_extents`, Abbr `live_extent`, Abbr `placed_items`, Abbr `reserved_extent`, Abbr `entry_livesets`] >>
     AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
     simp[FUN_EQ_THM, FORALL_PROD] >> rpt gen_tac >>
     AP_TERM_TAC >> AP_TERM_TAC >>
     AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
     simp[FUN_EQ_THM, FORALL_PROD] >> rpt gen_tac >>
     qmatch_goalsub_rename_tac `FLOOKUP _ aid` >>
     Cases_on `FLOOKUP (context_mem_livesets fuel ctx fn
       (bp_analyze_fuel fuel (cfg_analyze fn) fn) (cfg_analyze fn)) aid` >>
     simp[MAX_0] >> rw[MAX_0]) >>
  `FLOOKUP (FOLDL (\m b. m |+ (b.bb_label,bb_extents b.bb_label)) FEMPTY
            fn.fn_blocks) bb.bb_label = SOME (bb_extents bb.bb_label)` by
    (irule block_end_fold_lookup >> simp[MEM_MAP] >> metis_tac[]) >>
  qexists_tac `bb_extents bb.bb_label` >> asm_rewrite_tac[] >>
  simp[Abbr `bb_extents`] >> conj_tac >- simp[foldl_live_end] >>
  rpt gen_tac >> disch_tac >>
  `MEM (a,p,sz) placed_items` by
    (simp[Abbr `placed_items`, MEM_APPEND, MEM_MAP, EXISTS_PROD] >> metis_tac[]) >>
  `live_extent bb.bb_label (a,p,sz) = p + sz` by simp[Abbr `live_extent`] >>
  metis_tac[foldl_live_end]
QED
