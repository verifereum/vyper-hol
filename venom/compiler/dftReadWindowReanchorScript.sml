Theory dftReadWindowReanchor
Ancestors decodeAbortDefs venomInst list rich_list relation arithmetic

Triviality operand_writes_before_both:
  (!i. i < LENGTH dst /\ MEM v (EL i dst).inst_outputs ==> i < u /\ i < p) ==>
  ~writes_between dst v (MIN u p) (MAX u p)
Proof
  simp[writes_between_def, MIN_DEF] >> rpt strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >> decide_tac
QED

Triviality no_second_write:
  (!i. i < LENGTH dst /\ MEM v (EL i dst).inst_outputs ==> i = d) ==>
  ~writes_between dst v (SUC d) p
Proof
  simp[writes_between_def] >> metis_tac[LESS_EQ_REFL]
QED

Triviality mapped_pure_dda:
  (!i. i < LENGTH src ==>
     f i < LENGTH dst /\ (EL (f i) dst).inst_outputs = (EL i src).inst_outputs /\
     (!v. MEM (Var v) (EL (f i) dst).inst_operands <=> MEM (Var v) (EL i src).inst_operands) /\
     (pure_decode_opcode (EL i src).inst_opcode ==>
      pure_decode_opcode (EL (f i) dst).inst_opcode)) /\
  (!d i v. d < LENGTH src /\ i < LENGTH src /\ ~is_pseudo (EL i src).inst_opcode /\
           MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL i src).inst_operands ==> f d < f i) /\
  (!v i j. i < LENGTH dst /\ j < LENGTH dst /\
           MEM v (EL i dst).inst_outputs /\ MEM v (EL j dst).inst_outputs ==> i = j) /\
  pure_dda_step src i d /\ ~is_pseudo (EL i src).inst_opcode ==>
  pure_dda_step dst (f i) (f d)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `pure_dda_step src i d`
    (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  `d < LENGTH src` by decide_tac >>
  qpat_assum `!n. n < LENGTH src ==> _` (fn th =>
    mp_tac (Q.SPEC `d` th) >> mp_tac (Q.SPEC `i` th)) >>
  simp[] >> rpt strip_tac >>
  simp[pure_dda_step_def] >>
  conj_tac >- metis_tac[] >>
  qexists_tac `v` >> simp[] >>
  irule no_second_write >> metis_tac[]
QED

Triviality pure_dda_dst_order:
  !i j. RTC (pure_dda_step bi) i j ==> j <= i
Proof
  ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rw[pure_dda_step_def] >> decide_tac
QED

Triviality pure_decode_non_pseudo:
  pure_decode_opcode op ==> ~is_pseudo op
Proof
  Cases_on `op` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_pseudo_def]
QED

Triviality mapped_pure_dda_rtc:
  (!i d. pure_dda_step src i d /\ ~is_pseudo (EL i src).inst_opcode ==>
         pure_dda_step dst (f i) (f d)) ==>
  !i d. RTC (pure_dda_step src) i d ==>
    ~is_pseudo (EL i src).inst_opcode ==>
    RTC (pure_dda_step dst) (f i) (f d) /\
    ~is_pseudo (EL d src).inst_opcode
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> strip_tac >>
  `pure_dda_step dst (f i) (f i')` by metis_tac[] >>
  `~is_pseudo (EL i' src).inst_opcode` by
    metis_tac[pure_dda_step_def, pure_decode_non_pseudo] >>
  metis_tac[RTC_RULES]
QED

Theorem read_window_anchor_use_transport:
  (!i. i < LENGTH src ==>
     f i < LENGTH dst /\ (EL (f i) dst).inst_outputs = (EL i src).inst_outputs /\
     (!v. MEM (Var v) (EL (f i) dst).inst_operands <=> MEM (Var v) (EL i src).inst_operands) /\
     (pure_decode_opcode (EL i src).inst_opcode ==>
      pure_decode_opcode (EL (f i) dst).inst_opcode) /\
     ((EL i src).inst_opcode = ASSERT ==> (EL (f i) dst).inst_opcode = ASSERT)) /\
  (!i. i < LENGTH dst ==> ?j. j < LENGTH src /\ f j = i) /\
  (!d i v. d < LENGTH src /\ i < LENGTH src /\ ~is_pseudo (EL i src).inst_opcode /\
           MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL i src).inst_operands ==> f d < f i) /\
  (!v i j. i < LENGTH dst /\ j < LENGTH dst /\
           MEM v (EL i dst).inst_outputs /\ MEM v (EL j dst).inst_outputs ==> i = j) /\
  (!i. i < k /\ (EL i src).inst_opcode = ASSERT ==> f i < f k) /\
  ~is_pseudo (EL k src).inst_opcode /\ ~is_pseudo (EL p src).inst_opcode /\
  k < LENGTH src /\ p < LENGTH src /\
  MEM (Var v) (EL p src).inst_operands /\
  u <= j /\ j <= k /\ (j = k \/ (EL j src).inst_opcode = ASSERT) /\
  RTC (pure_dda_step src) j u /\ MEM (Var v) (EL u src).inst_operands ==>
  anchored_before dst (f k) (f p) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `j < LENGTH src /\ u < LENGTH src` by decide_tac >>
  `f j <= f k /\ (f j = f k \/ (EL (f j) dst).inst_opcode = ASSERT) /\
   ~is_pseudo (EL j src).inst_opcode` by
    (Cases_on `j = k` >> fs[is_pseudo_def] >>
     `j < k` by decide_tac >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  `RTC (pure_dda_step dst) (f j) (f u) /\ ~is_pseudo (EL u src).inst_opcode` by
    (irule (Q.INST [`src` |-> `src`, `dst` |-> `dst`, `f` |-> `f`]
              mapped_pure_dda_rtc) >>
     simp[] >> rpt gen_tac >> strip_tac >>
     irule (Q.INST [`src` |-> `src`] mapped_pure_dda) >> simp[] >> metis_tac[]) >>
  `!i. i < LENGTH dst /\ MEM v (EL i dst).inst_outputs ==> i < f u /\ i < f p` by
    (gen_tac >> strip_tac >>
     qpat_assum `!i. i < LENGTH dst ==> _`
       (qx_choose_then `d` strip_assume_tac o
        C MATCH_MP (Q.ASSUME `i < LENGTH (dst:instruction list)`) o Q.SPEC `i`) >>
     `MEM v (EL d src).inst_outputs` by metis_tac[] >>
     metis_tac[]) >>
  irule anchored_before_use >> qexistsl_tac [`f j`, `f u`] >>
  simp[] >>
  metis_tac[pure_dda_dst_order, operand_writes_before_both]
QED

Theorem read_window_operand_transport:
  (!i. i < LENGTH src ==>
     f i < LENGTH dst /\ (EL (f i) dst).inst_outputs = (EL i src).inst_outputs /\
     (!v. MEM (Var v) (EL (f i) dst).inst_operands <=> MEM (Var v) (EL i src).inst_operands) /\
     (pure_decode_opcode (EL i src).inst_opcode ==>
      pure_decode_opcode (EL (f i) dst).inst_opcode) /\
     ((EL i src).inst_opcode = ASSERT ==> (EL (f i) dst).inst_opcode = ASSERT)) /\
  (!i. i < LENGTH dst ==> ?j. j < LENGTH src /\ f j = i) /\
  (!d i v. d < LENGTH src /\ i < LENGTH src /\ ~is_pseudo (EL i src).inst_opcode /\
           MEM v (EL d src).inst_outputs /\ MEM (Var v) (EL i src).inst_operands ==> f d < f i) /\
  (!v i j. i < LENGTH dst /\ j < LENGTH dst /\
           MEM v (EL i dst).inst_outputs /\ MEM v (EL j dst).inst_outputs ==> i = j) /\
  (!i. i < k /\ (EL i src).inst_opcode = ASSERT ==> f i < f k) /\
  (!i. i < LENGTH src /\ (EL i src).inst_opcode = ASSERT ==> (EL i src).inst_outputs = []) /\
  read_window_anchored src k m ==>
  !n p v. f p = n /\ p < LENGTH src /\ ~is_pseudo (EL p src).inst_opcode /\
    MEM (Var v) (EL p src).inst_operands /\
    ((k < p /\ p <= m) \/ anchored_before src k p v) ==>
    (?i. f k <= i /\ i < f p /\ MEM v (EL i dst).inst_outputs) \/
    anchored_before dst (f k) (f p) v
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH src /\ m < LENGTH src /\ ~is_pseudo (EL k src).inst_opcode` by
    (fs[read_window_anchored_def, is_pseudo_def] >> decide_tac) >>
  completeInduct_on `n` >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `anchored_before dst (f k) (f p) v \/
    ?d. d < LENGTH src /\ MEM v (EL d src).inst_outputs /\
        (d = k \/ pure_decode_opcode (EL d src).inst_opcode /\
          !w. MEM (Var w) (EL d src).inst_operands ==>
            (k < d /\ d <= m) \/ anchored_before src k d w)` by
    (`(?d. k <= d /\ d < p /\ p <= m /\ MEM v (EL d src).inst_outputs) \/
        anchored_before src k p v` by
         (qpat_x_assum `(k < p /\ p <= m) \/ _` strip_assume_tac >>
          fs[read_window_anchored_def] >> metis_tac[])
     >- (disj2_tac >> qexists_tac `d` >> simp[] >>
         Cases_on `d = k` >> simp[] >>
         `k < d /\ d <= m /\ d < LENGTH src` by decide_tac >>
         simp[] >>
         `pure_decode_opcode (EL d src).inst_opcode` by
           (qpat_assum `read_window_anchored src k m`
              (qspec_then `d` mp_tac o last o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
            asm_rewrite_tac[] >> strip_tac >> fs[] >>
            `(EL d src).inst_outputs = []` by
              (qpat_assum `!i. i < LENGTH src /\ (EL i src).inst_opcode = ASSERT ==> _`
                 (irule o Q.SPEC `d`) >> asm_rewrite_tac[]) >> fs[]) >>
         simp[]) >>
     qpat_x_assum `anchored_before src k p v`
       (strip_assume_tac o ONCE_REWRITE_RULE [anchored_before_cases])
     >- (disj1_tac >> mp_tac (Q.INST [`src` |-> `src:instruction list`, `j` |-> `j:num`, `u` |-> `u:num`]
                                 read_window_anchor_use_transport) >>
         simp[] >> metis_tac[])
     >- (disj1_tac >> mp_tac (Q.INST [`src` |-> `src:instruction list`, `j` |-> `j:num`, `u` |-> `u:num`]
                                 read_window_anchor_use_transport) >>
         simp[] >> metis_tac[]) >>
     disj2_tac >> qexists_tac `d` >>
     `d < k` by gs[MIN_DEF] >> simp[])
  >- simp[] >>
  `f d < f p /\ f d < LENGTH dst /\ MEM v (EL (f d) dst).inst_outputs` by
    metis_tac[]
  >- (disj1_tac >> qexists_tac `f d` >> gvs[]) >>
  Cases_on `f k <= f d`
  >- (disj1_tac >> qexists_tac `f d` >> simp[]) >>
  disj2_tac >> gvs[] >>
  `f d < MIN (f k) (f p)` by (simp[MIN_DEF] >> decide_tac) >>
  `pure_decode_opcode (EL (f d) dst).inst_opcode` by metis_tac[] >>
  `~writes_between dst v (SUC (f d)) (f p)` by
    (irule no_second_write >> metis_tac[]) >>
  irule anchored_before_pure >> qexists_tac `f d` >> simp[] >>
  gen_tac >> strip_tac >>
  `MEM (Var w) (EL d src).inst_operands /\ ~is_pseudo (EL d src).inst_opcode` by
    metis_tac[pure_decode_non_pseudo] >>
  qpat_x_assum `!n'. n' < n ==> _` (qspec_then `f d` mp_tac) >>
  simp[] >> disch_then (qspecl_then [`d`,`w`] mp_tac) >> simp[] >>
  disch_then strip_assume_tac >> simp[] >> decide_tac
QED
