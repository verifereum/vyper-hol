Theory windowAnchorTransport
Ancestors
  arithmetic decodeAbortDefs list relation venomInst

Triviality map_pure_dda_step:
  (!i j. ready i /\ ready j /\ i < j ==> pos i < pos j) /\
  (!i. ready i ==> pos i < LENGTH ys /\ EL (pos i) ys = EL i xs) /\
  (!i. i < LENGTH xs /\ pure_decode_opcode (EL i xs).inst_opcode ==> ready i) /\
  (!i v. ready i /\ MEM (Var v) (EL i xs).inst_operands ==> MEM v protected) /\
  (!d p v. ready d /\ ready p /\ d < p /\ MEM v protected /\
           ~writes_between xs v (SUC d) p ==>
           ~writes_between ys v (SUC (pos d)) (pos p)) /\
  pure_dda_step xs p d /\ ready p ==>
  pure_dda_step ys (pos p) (pos d) /\ ready d
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `pure_dda_step xs p d` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  `d < LENGTH xs` by decide_tac >> `ready d` by metis_tac[] >>
  conj_tac >- (PURE_REWRITE_TAC [pure_dda_step_def] >> metis_tac[]) >>
  first_assum ACCEPT_TAC
QED

Triviality map_pure_dda_path:
  (!p d. pure_dda_step xs p d /\ ready p ==>
         pure_dda_step ys (pos p) (pos d) /\ ready d) ==>
  !p d. RTC (pure_dda_step xs) p d ==> ready p ==>
    RTC (pure_dda_step ys) (pos p) (pos d) /\ ready d
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[] >>
  metis_tac[RTC_TRANS, RTC_SINGLE]
QED

Theorem map_window_anchors:
  !xs k p v. anchored_before xs k p v ==>
    (!i j. ready i /\ ready j /\ i < j ==> pos i < pos j) /\
    (!i. ready i ==> i < LENGTH xs /\ pos i < LENGTH ys /\ EL (pos i) ys = EL i xs) /\
    (!i. i < LENGTH xs /\
          (pure_decode_opcode (EL i xs).inst_opcode \/ (EL i xs).inst_opcode = ASSERT) ==>
          ready i) /\
    (!i v. ready i /\ MEM (Var v) (EL i xs).inst_operands ==> MEM v protected) /\
    (!d p v. ready d /\ ready p /\ d < p /\ MEM v protected /\
             ~writes_between xs v (SUC d) p ==>
             ~writes_between ys v (SUC (pos d)) (pos p)) /\
    (!u p v. ready u /\ ready p /\ MEM v protected /\
             ~writes_between xs v (MIN u p) (MAX u p) ==>
             ~writes_between ys v (MIN (pos u) (pos p)) (MAX (pos u) (pos p))) /\
    ready k /\ ready p /\ MEM v protected ==>
    anchored_before ys (pos k) (pos p) v
Proof
  ho_match_mp_tac anchored_before_ind >> rpt conj_tac
  >- (rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      `k < LENGTH xs /\ j < LENGTH xs` by metis_tac[LESS_EQ_LESS_TRANS] >>
      `ready j` by metis_tac[] >>
      `!p d. pure_dda_step xs p d /\ ready p ==>
             pure_dda_step ys (pos p) (pos d) /\ ready d` by
        (rpt gen_tac >> strip_tac >> irule map_pure_dda_step >>
         asm_rewrite_tac[] >> qexistsl_tac [`protected`, `xs`] >> metis_tac[]) >>
      drule_all map_pure_dda_path >> strip_tac >>
      irule (CONJUNCT1 anchored_before_rules) >>
      qexistsl_tac [`pos j`, `pos u`] >>
      metis_tac[LESS_OR_EQ]) >>
  rpt strip_tac >> rename1 `d < MIN k p` >>
  `d < k /\ d < p` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
  `d < LENGTH xs` by metis_tac[LESS_TRANS] >>
  `ready d` by metis_tac[] >>
  `pos d < MIN (pos k) (pos p)` by (fs[MIN_DEF, AllCaseEqs()] >> metis_tac[]) >>
  irule (CONJUNCT2 anchored_before_rules) >> qexists_tac `pos d` >>
  metis_tac[]
QED
