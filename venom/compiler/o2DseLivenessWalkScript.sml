Theory o2DseLivenessWalk
Ancestors
  deadStoreElimRefDefs cfgDefs venomInst While list pair option

val _ = type_abbrev ("dse_walk_state",
  ``:(string # num # bool) list # (string # num # bool) list # bool``);

val scan_point = ``
  \aliases ms loc dyn fn (label, idx, reran).
    case lookup_block label fn.fn_blocks of
      NONE => DseRefClobbered
    | SOME bb =>
        dse_ref_scan aliases ms loc dyn reran (DROP idx bb.bb_instructions)``;

val enqueue = ``
  \(reran:bool) (pending, seen) (succ:string).
    if MEM (succ, 0:num, reran) seen then (pending, seen)
    else ((succ, 0:num, reran)::pending, (succ, 0:num, reran)::seen)``;

Triviality enqueue_mem:
  !succs reran pending seen point.
    (MEM point (FST (FOLDL (^enqueue reran) (pending, seen) succs)) <=>
     MEM point pending \/
     (~MEM point seen /\ ?lbl. MEM lbl succs /\ point = (lbl, 0:num, reran))) /\
    (MEM point (SND (FOLDL (^enqueue reran) (pending, seen) succs)) <=>
     MEM point seen \/ ?lbl. MEM lbl succs /\ point = (lbl, 0:num, reran))
Proof
  Induct >> simp[] >> rpt gen_tac >> COND_CASES_TAC >> gvs[] >> metis_tac[]
QED

Triviality walk_step_point:
  !aliases ms loc dyn cfg fn lbl idx reran rest seen.
    dse_ref_walk_step aliases ms loc dyn cfg fn ((lbl, idx, reran)::rest, seen, F) =
    case ^scan_point aliases ms loc dyn fn (lbl, idx, reran) of
      DseRefRead => (rest, seen, T)
    | DseRefClobbered => (rest, seen, F)
    | DseRefEnd flag =>
        (\(pending, visited). (pending, visited, F))
          (FOLDL (^enqueue flag) (rest, seen) (cfg_succs_of cfg lbl))
Proof
  simp[dse_ref_walk_step_def, LET_THM] >> rpt gen_tac >>
  Cases_on `lookup_block lbl fn.fn_blocks` >> simp[]
QED

val closed_scan = ``
  \scan cfg seen (lbl, idx:num, reran:bool).
    scan (lbl, idx, reran) <> DseRefRead /\
    !flag succ. scan (lbl, idx, reran) = DseRefEnd flag /\
      MEM succ (cfg_succs_of cfg lbl) ==> MEM (succ, 0:num, flag) seen``;

val settled = ``
  \scan cfg start (work, seen, live).
    ~live ==> !point.
      (point = start \/ MEM point seen) /\ ~MEM point work ==>
      ^closed_scan scan cfg seen point``;

Triviality walk_step_settled:
  !aliases ms loc dyn cfg fn start work seen.
    ^settled (^scan_point aliases ms loc dyn fn) cfg start (work, seen, F) /\
    work <> [] ==>
    ^settled (^scan_point aliases ms loc dyn fn) cfg start
      (dse_ref_walk_step aliases ms loc dyn cfg fn (work, seen, F))
Proof
  rpt gen_tac >> Cases_on `work` >> simp[] >>
  PairCases_on `h` >> simp[walk_step_point] >>
  qabbrev_tac `scan_head = case lookup_block h0 fn.fn_blocks of
    NONE => DseRefClobbered
  | SOME bb => dse_ref_scan aliases ms loc dyn h2 (DROP h1 bb.bb_instructions)` >>
  Cases_on `scan_head` >> simp[]
  >- (
    strip_tac >> gen_tac >> PairCases_on `point` >>
    Cases_on `(point0, point1, point2) = (h0, h1, h2)` >>
    gvs[markerTheory.Abbrev_def] >>
    first_x_assum (qspec_then `(point0, point1, point2)` mp_tac) >> simp[])
  >>
  rename1 `Abbrev (DseRefEnd flag = _)` >>
  qabbrev_tac `queued = FOLDL (^enqueue flag) (t, seen) (cfg_succs_of cfg h0)` >>
  Cases_on `queued` >> simp[] >>
  rename1 `Abbrev ((pending, visited) = FOLDL _ _ _)` >>
  fs[markerTheory.Abbrev_def] >>
  `!p. (MEM p pending <=> MEM p t \/
      (~MEM p seen /\ ?succ. MEM succ (cfg_succs_of cfg h0) /\
         p = (succ, 0:num, flag))) /\
      (MEM p visited <=> MEM p seen \/
        ?succ. MEM succ (cfg_succs_of cfg h0) /\ p = (succ, 0:num, flag))`
    by (gen_tac >>
        mp_tac (Q.SPECL [`cfg_succs_of cfg h0`, `flag`, `t`, `seen`, `p`]
          enqueue_mem) >>
        qpat_x_assum `(pending, visited) = _` (fn th => simp[GSYM th])) >>
  qpat_x_assum `(pending, visited) = _` (fn th => simp[GSYM th]) >>
  strip_tac >> gen_tac >> PairCases_on `point` >> simp[] >>
  Cases_on `(point0, point1, point2) = (h0, h1, h2)` >> gvs[]
  >- qpat_x_assum `DseRefEnd flag = _` (fn th => simp[GSYM th]) >>
  strip_tac >> qpat_x_assum `!point. _ ==> _` (qspec_then `(point0, point1, point2)` mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem dse_ref_dead_walk_closed:
  !aliases ms loc dyn cfg fn start pending seen.
    OWHILE (\(work, _, live). work <> [] /\ ~live)
      (dse_ref_walk_step aliases ms loc dyn cfg fn) ([start], [], F)
      = SOME (pending, seen, F) ==>
    !point. point = start \/ MEM point seen ==>
      ^closed_scan (^scan_point aliases ms loc dyn fn) cfg seen point
Proof
  rpt gen_tac >> strip_tac >>
  drule OWHILE_ENDCOND >> simp[] >> strip_tac >> gvs[] >>
  qmatch_asmsub_abbrev_tac `OWHILE walk_guard walk_body _` >>
  qabbrev_tac `invariant = ^settled (^scan_point aliases ms loc dyn fn) cfg start` >>
  `invariant ([], seen, F)` by (
    mp_tac (Q.INST [`P` |-> `invariant`]
      (Q.ISPECL [`walk_guard:dse_walk_state -> bool`,
        `walk_body:dse_walk_state -> dse_walk_state`,
        `([start], [], F):dse_walk_state`] OWHILE_INV_IND)) >>
    impl_tac
    >- (
      conj_tac >- simp[Abbr `invariant`] >>
      qx_gen_tac `state` >> PairCases_on `state` >>
      Cases_on `state2` >> simp[Abbr `walk_guard`, Abbr `walk_body`] >>
      mp_tac (SIMP_RULE (srw_ss()) [] (Q.SPECL
        [`aliases`, `ms`, `loc`, `dyn`, `cfg`, `fn`, `start`, `state0`, `state1`]
        walk_step_settled)) >>
      simp[Abbr `invariant`])
    >>
    disch_then irule >> fs[Abbr `walk_guard`, Abbr `walk_body`]) >>
  fs[Abbr `invariant`]
QED
