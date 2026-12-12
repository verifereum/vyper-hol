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

Triviality block_end_fold_upper:
  !blocks acc.
    (!l n. FLOOKUP acc l = SOME n ==> n <= (cap:num)) /\
    (!bb. MEM bb blocks ==> bound bb <= cap) /\
    FLOOKUP (FOLDL (\m bb. m |+ (bb.bb_label,bound bb)) acc blocks)
      lbl = SOME n ==> n <= cap
Proof
  Induct >- (simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  first_x_assum (qspec_then `acc |+ (h.bb_label,bound h)` mp_tac) >>
  fs[FLOOKUP_UPDATE, AllCaseEqs()] >> metis_tac[]
QED

Triviality live_end_fold_upper:
  !entries seed. seed <= (cap:num) /\
    (!e x. e <= cap /\ MEM x entries ==> combine e x <= cap) ==>
    FOLDL combine seed entries <= cap
Proof
  Induct >> simp[] >> metis_tac[]
QED

Theorem concretize_entry_block_ends_upper:
  THE (global_reserved_end reserved 0) <= cap /\
  (!a sz. MEM (a,sz) (case static_alloca_items fn of NONE => [] | SOME xs => xs) ==>
          THE (FLOOKUP layout.cl_positions a) + sz <= cap) /\
  (!a p sz. MEM (a,p,sz) (imported_mems_used ctx fn) ==> p + sz <= cap) /\
  FLOOKUP (concretize_entry_block_ends fuel ctx reserved layout fn) lbl = SOME bound ==>
  bound <= cap
Proof
  strip_tac >>
  qpat_x_assum `FLOOKUP (concretize_entry_block_ends _ _ _ _ _) _ = _`
    (mp_tac o REWRITE_RULE[concretize_entry_block_ends_def]) >>
  simp[] >> strip_tac >> irule block_end_fold_upper >>
  qexistsl_tac [`FEMPTY`, `fn.fn_blocks`,
    `\bb. FOLDL (\e (a,p,sz).
      case FLOOKUP (context_mem_livesets fuel ctx fn
        (bp_analyze_fuel fuel (cfg_analyze fn) fn) (cfg_analyze fn)) a of
        NONE => e
      | SOME uses =>
          if EXISTS (\(l,k). l = bb.bb_label) uses then MAX e (p+sz) else e)
      (THE (global_reserved_end reserved 0))
      (MAP (\(a,sz). (a,THE (FLOOKUP layout.cl_positions a),sz))
         (case static_alloca_items fn of NONE => [] | SOME xs => xs) ++
       imported_mems_used ctx fn)`, `lbl`] >>
  simp[] >>
  rpt strip_tac >>
  irule live_end_fold_upper >>
  simp[MEM_APPEND, MEM_MAP, EXISTS_PROD, FORALL_PROD] >>
  rpt strip_tac >> gvs[] >> CASE_TAC >> simp[] >>
  IF_CASES_TAC >> simp[MAX_LE] >> metis_tac[]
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
