Theory o2ScfgDjumpStablePath
Ancestors
  o2ScfgDjumpInvariantDefs list rich_list relation arithmetic

Triviality lrc_front_head:
  p <> [] /\ LRC rel (FRONT p) x (LAST p) ==> x = HD p
Proof
  Cases_on `p` >> simp[] >> Cases_on `t` >> simp[LRC_def]
QED

Triviality adjacent_lrc:
  !rel p. p <> [] ==>
    (LRC rel (FRONT p) (HD p) (LAST p) <=>
    !i. SUC i < LENGTH p ==> rel (EL i p) (EL (SUC i) p))
Proof
  gen_tac >> Induct >> simp[] >>
  Cases_on `p` >> fs[LRC_def] >>
  gen_tac >> eq_tac >> rpt strip_tac
  >- (`z = h` by metis_tac[lrc_front_head, HD, NOT_CONS_NIL] >>
      Cases_on `i` >> gvs[]) >>
  qexists_tac `h` >> conj_tac
  >- (qpat_x_assum `!i. i < SUC _ ==> _` (qspec_then `0` mp_tac) >> simp[]) >>
  first_x_assum (match_mp_tac o snd o EQ_IMP_RULE) >>
  rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >> simp[]
QED

Triviality lrc_with_assertions:
  !ls x y. LRC (\k j. rel k j /\ P k) ls x y <=> LRC rel ls x y /\ EVERY P ls
Proof
  Induct >> simp[LRC_def] >> metis_tac[]
QED

Theorem clean_path_rtc:
  clean_path local f lbl inst <=>
  ?entry bb pre post. fn_entry_label f = SOME entry /\
    RTC (\x y. stable_edge local f x y /\
      !xb. lookup_block x f.fn_blocks = SOME xb ==> asserts_cds local f xb.bb_instructions)
      entry lbl /\
    lookup_block lbl f.fn_blocks = SOME bb /\
    bb.bb_instructions = pre ++ [inst] ++ post /\ asserts_cds local f pre
Proof
  `(\x y. stable_edge local f x y) = stable_edge local f` by simp[FUN_EQ_THM] >>
  simp[clean_path_def] >> eq_tac >> rpt strip_tac
  >- (qexistsl [`HD path`, `bb`, `pre`, `post`] >> simp[] >>
      `LRC (stable_edge local f) (FRONT path) (HD path) lbl` by
        (qspecl_then [`stable_edge local f`, `path`] mp_tac adjacent_lrc >> simp[]) >>
      simp[RTC_eq_NRC, NRC_LRC, lrc_with_assertions, EVERY_MEM, ETA_AX] >>
      qexists_tac `FRONT path` >> simp[] >> metis_tac[]) >>
  qpat_x_assum `RTC _ entry lbl` (strip_assume_tac o REWRITE_RULE [RTC_eq_NRC, NRC_LRC]) >>
  rename1 `LRC _ xs entry lbl` >>
  `entry = HD (xs ++ [lbl])` by (Cases_on `xs` >> fs[LRC_def]) >>
  qexistsl [`xs ++ [lbl]`, `bb`, `pre`, `post`] >>
  fs[lrc_with_assertions, EVERY_MEM, ETA_AX] >>
  qspecl_then [`stable_edge local f`, `xs ++ [lbl]`] mp_tac adjacent_lrc >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >>
  fs[FRONT_APPEND, ETA_AX] >> metis_tac[]
QED
