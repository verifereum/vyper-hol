Theory dftReadWindowProducerTrial
Ancestors decodeAbortDefs venomInst list relation arithmetic

Triviality pure_dda_reaches_producer:
  !j u. RTC (pure_dda_step bi) j u ==>
  !prior. transitive prior /\
         (!i d. pure_dda_step bi i d ==> prior d i) ==>
         u = j \/ prior u j
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rpt strip_tac >>
  first_x_assum (qspec_then `prior` mp_tac) >> simp[] >>
  fs[transitive_def] >> metis_tac[]
QED

fun anchor_use_producer_tac (asms, goal) =
  (drule pure_dda_reaches_producer >>
   disch_then (qspec_then `prior` mp_tac) >> simp[] >> strip_tac >>
   `u <= k` by metis_tac[LESS_EQ_TRANS] >>
   `prior src u` by metis_tac[] >>
   `j = k \/ prior j k` by metis_tac[LESS_OR_EQ] >>
   fs[transitive_def] >> metis_tac[]) (asms, goal);

Theorem anchored_before_producer_cut:
  anchored_before bi k p v /\
  (!q. q < k /\ (EL q bi).inst_opcode = ASSERT ==> prior q k) /\
  transitive prior /\
  (!i d. pure_dda_step bi i d ==> prior d i) /\
  (!i. i <= k /\ MEM (Var v) (EL i bi).inst_operands ==> prior src i) /\
  (!d. d < LENGTH bi /\ MEM v (EL d bi).inst_outputs ==> d = src) /\
  k < LENGTH bi ==>
  prior src k \/
  (src < k /\ pure_decode_opcode (EL src bi).inst_opcode /\
   !w. MEM (Var w) (EL src bi).inst_operands ==> anchored_before bi k src w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `anchored_before _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [anchored_before_cases])
  >- anchor_use_producer_tac
  >- anchor_use_producer_tac >>
  `d < k` by
    (qpat_x_assum `d < MIN k p` mp_tac >> simp[MIN_DEF] >> rw[] >> metis_tac[LESS_EQ_LESS_TRANS, NOT_LESS]) >>
  `d < LENGTH bi` by metis_tac[LESS_TRANS] >>
  `d = src` by metis_tac[] >>
  metis_tac[]
QED

Theorem read_window_producer_source_cut:
  read_window_anchored bi k m /\
  ((k < p /\ p <= m) \/
   (p < k /\ pure_decode_opcode (EL p bi).inst_opcode /\
    !w. MEM (Var w) (EL p bi).inst_operands ==> anchored_before bi k p w)) /\
  d < LENGTH bi /\ MEM v (EL d bi).inst_outputs /\
  MEM (Var v) (EL p bi).inst_operands /\
  (!i. i < LENGTH bi /\ MEM v (EL i bi).inst_outputs ==> i = d) /\
  (!q. q < k /\ (EL q bi).inst_opcode = ASSERT ==> prior q k) /\
  transitive prior /\
  (!i j. pure_dda_step bi i j ==> prior j i) /\
  (!i. i <= k /\ MEM (Var v) (EL i bi).inst_operands ==> prior d i) ==>
  prior d k \/ (k <= d /\ d < m) \/
  (d < k /\ pure_decode_opcode (EL d bi).inst_opcode /\
   !w. MEM (Var w) (EL d bi).inst_operands ==> anchored_before bi k d w)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH bi /\ m < LENGTH bi` by
    metis_tac[read_window_anchored_def, LESS_TRANS] >>
  `(?i. k <= i /\ i < p /\ MEM v (EL i bi).inst_outputs /\ p <= m) \/
   anchored_before bi k p v` by
    (qpat_x_assum `(k < p /\ _) \/ _` strip_assume_tac
     >- (qpat_x_assum `read_window_anchored _ _ _`
           (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
         metis_tac[]) >>
     metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (`i < LENGTH bi` by metis_tac[LESS_TRANS, LESS_EQ_LESS_TRANS] >>
      `i = d` by metis_tac[] >>
      metis_tac[LESS_LESS_EQ_TRANS]) >>
  MP_TAC (Q.INST [`src` |-> `d`, `bi` |-> `bi`, `k` |-> `k`,
                  `p` |-> `p`, `v` |-> `v`, `prior` |-> `prior`]
           anchored_before_producer_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED
