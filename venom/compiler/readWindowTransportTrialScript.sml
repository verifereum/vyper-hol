Theory readWindowTransportTrial
Ancestors decodeAbortDefs venomInst list arithmetic relation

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

Triviality ready_min_max:
  !ready a b. ready a /\ ready b ==> ready (MIN a b) /\ ready (MAX a b)
Proof
  rpt strip_tac >> Cases_on `a < b` >> simp[MIN_DEF, MAX_DEF]
QED

Triviality read_window_kept_intervals:
  read_window_anchored xs k m /\
  (!i. ready i <=> i < LENGTH xs /\
      (pure_decode_opcode (EL i xs).inst_opcode \/
       MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])) /\
  (!i j. ready i /\ ready j /\ i < j ==> pos i < pos j) /\
  (!i. ready i ==> pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\ pos (SUC i) = SUC (pos i)) /\
  (!i v. ready i /\ MEM (Var v) (EL i xs).inst_operands ==> MEM v protected) /\
  (!lo hi v. (?d. ready d /\ d <= lo) /\ ready hi /\ lo <= hi /\
              MEM v protected /\ ~writes_between xs v lo hi ==>
             ~writes_between ys v (pos lo) (pos hi)) ==>
  read_window_anchored ys (pos k) (pos m)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `read_window_anchored _ _ _`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `!i. k <= i /\ i <= m ==> ready i` by
    (rpt gen_tac >> strip_tac >>
     simp[] >>
     Cases_on `i = k` >> fs[] >>
     `k < i /\ i < LENGTH xs` by decide_tac >> metis_tac[]) >>
  `!i. k <= i /\ i <= m ==> pos i = pos k + (i - k)` by
    (Induct >- simp[] >> rpt strip_tac >>
     Cases_on `SUC i = k` >- gvs[] >>
     `k <= i /\ i <= m` by decide_tac >>
     `ready i` by metis_tac[] >>
     `pos (SUC i) = SUC (pos i) /\ pos i = pos k + (i - k)` by metis_tac[] >>
     decide_tac) >>
  `k <= m` by decide_tac >>
  `ready k /\ ready m` by metis_tac[LESS_EQ_REFL] >>
  rewrite_tac[read_window_anchored_def] >>
  rpt conj_tac
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[]
  >- metis_tac[] >>
  gen_tac >> strip_tac >>
  qabbrev_tac `q = k + (p - pos k)` >>
  `pos m = pos k + (m - k)` by metis_tac[LESS_EQ_REFL] >>
  `k < q /\ q <= m` by
    (qpat_assum `Abbrev (q = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     decide_tac) >>
  `pos q = p` by
    (`k <= q` by decide_tac >> `pos q = pos k + (q - k)` by metis_tac[] >>
     qpat_assum `Abbrev (q = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     decide_tac) >>
  `ready q /\ EL p ys = EL q xs` by metis_tac[LESS_IMP_LESS_OR_EQ] >>
  qpat_x_assum `!i. k < i /\ i <= m ==> _` (qspec_then `q` mp_tac) >>
  asm_rewrite_tac[] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!v. MEM (Var v) (EL q _).inst_operands ==> _` (qspec_then `v` mp_tac) >>
  impl_tac >- metis_tac[] >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (disj1_tac >> qexists_tac `pos i` >>
      `i <= m` by decide_tac >> metis_tac[LESS_OR_EQ]) >>
  disj2_tac >>
  `MEM v protected` by metis_tac[] >>
  mp_tac (Q.INST [`protected` |-> `protected`, `ready` |-> `ready`, `pos` |-> `pos`,
                   `ys` |-> `ys`] (Q.SPECL [`xs`, `k`, `q`, `v`] map_window_anchors)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (rpt gen_tac >> strip_tac >> metis_tac[])
      >- (simp[] >> metis_tac[])
      >- first_assum ACCEPT_TAC
      >- (rpt gen_tac >> strip_tac >>
          rename1 `d < r` >>
          rename1 `~writes_between xs w (SUC d) r` >>
          `SUC d <= r /\ d <= SUC d` by decide_tac >>
          `pos (SUC d) = SUC (pos d)` by metis_tac[] >>
          qpat_x_assum `!l h w. _ ==> ~writes_between ys _ _ _`
            (qspecl_then [`SUC d`, `r`, `w`] mp_tac) >>
          asm_rewrite_tac[] >> metis_tac[])
      >- (rpt gen_tac >> strip_tac >>
          rename1 `~writes_between xs w (MIN a b) (MAX a b)` >>
          `MIN a b <= MAX a b` by simp[MIN_DEF, MAX_DEF] >>
          `ready (MIN a b) /\ ready (MAX a b)` by
            (irule ready_min_max >> simp[]) >>
          `pos (MIN a b) = MIN (pos a) (pos b) /\
           pos (MAX a b) = MAX (pos a) (pos b)` by
            (simp[MIN_DEF, MAX_DEF] >>
             Cases_on `a < b` >> Cases_on `b < a` >>
             asm_rewrite_tac[] >> metis_tac[LESS_OR_EQ, NOT_LESS, NOT_LESS_EQUAL]) >>
          qpat_x_assum `!l h v. _ ==> ~writes_between ys _ _ _`
            (qspecl_then [`MIN a b`, `MAX a b`, `w`] mp_tac) >>
          asm_rewrite_tac[] >> metis_tac[LESS_EQ_REFL])
      >> first_assum ACCEPT_TAC) >>
  qpat_assum `pos q = p` (fn th => PURE_REWRITE_TAC [th]) >>
  disch_then ACCEPT_TAC
QED

Theorem read_window_kept_positions:
  read_window_anchored xs k m /\
  (!i. ready i <=> i < LENGTH xs /\
      (pure_decode_opcode (EL i xs).inst_opcode \/
       MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])) /\
  (!i j. ready i /\ ready j /\ i < j ==> pos i < pos j) /\
  (!i. ready i ==> pos i < LENGTH ys /\ EL (pos i) ys = EL i xs /\ pos (SUC i) = SUC (pos i)) /\
  (!i v. ready i /\ MEM (Var v) (EL i xs).inst_operands ==> MEM v protected) /\
  (!lo hi v. lo <= hi /\ hi < LENGTH xs /\ MEM v protected /\ ~writes_between xs v lo hi ==>
             ~writes_between ys v (pos lo) (pos hi)) ==>
  read_window_anchored ys (pos k) (pos m)
Proof
  strip_tac >>
  irule read_window_kept_intervals >>
  qexistsl_tac [`protected`, `ready`, `xs`] >>
  asm_rewrite_tac[] >> rpt strip_tac >> metis_tac[]
QED

Theorem read_window_anchored_map:
  read_window_anchored xs k m /\
  (!i. MEM i xs /\
       (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
       f i = i) /\
  (!i. MEM i xs ==> (f i).inst_outputs = i.inst_outputs) ==>
  read_window_anchored (MAP f xs) k m
Proof
  strip_tac >>
  mp_tac (Q.INST [`pos` |-> `\i:num. i`, `ys` |-> `MAP f xs`,
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`,
      `protected` |-> `FLAT (MAP inst_uses xs)`] read_window_kept_positions) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- simp[]
      >- simp[]
      >- (rpt strip_tac >> simp[EL_MAP] >> metis_tac[EL_MEM])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i xs` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> rpt strip_tac >>
      qpat_x_assum `~writes_between xs _ _ _` mp_tac >>
      fs[writes_between_def] >> qexists_tac `i` >>
      qpat_x_assum `MEM v (EL i (MAP f xs)).inst_outputs` mp_tac >>
      simp[EL_MAP, EL_MEM]) >>
  simp[]
QED

Theorem read_window_anchored_interval:
  read_window_anchored xs k m /\
  (!i. i < LENGTH xs /\
       (pure_decode_opcode (EL i xs).inst_opcode \/
        MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
       lo <= i /\ i < hi) /\
  (!i. lo <= i /\ i < hi ==> offset + i < LENGTH ys /\ EL (offset + i) ys = EL i xs) ==>
  read_window_anchored ys (offset + k) (offset + m)
Proof
  strip_tac >>
  mp_tac (Q.INST [`pos` |-> `\i. offset + i`,
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`,
      `protected` |-> `FLAT (MAP inst_uses xs)`] read_window_kept_intervals) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- simp[]
      >- simp[]
      >- (rpt strip_tac >> simp[] >> metis_tac[])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i xs` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> qx_genl_tac [`l`, `h`, `w`] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      spose_not_then (mp_tac o SIMP_RULE std_ss [NOT_CLAUSES]) >>
      rewrite_tac[writes_between_def] >>
      disch_then (qx_choose_then `j` strip_assume_tac) >>
      `j = offset + (j - offset)` by decide_tac >>
      `lo <= l /\ h < hi /\ h < LENGTH xs` by metis_tac[LESS_EQ_TRANS] >>
      `lo <= j - offset /\ j - offset < h /\ l <= j - offset` by decide_tac >>
      `j - offset < hi /\ j - offset < LENGTH xs` by decide_tac >>
      qpat_x_assum `~writes_between xs _ _ _` mp_tac >>
      rewrite_tac[writes_between_def] >>
      simp[] >> qexists_tac `j - offset` >> simp[] >>
      metis_tac[]) >>
  simp[]
QED
