Theory dftEarlierReadWindowTrial
Ancestors
  decodeAbortDefs simplifyCfgDefs list rich_list arithmetic relation

Triviality appended_el:
  !pre is n. EL (LENGTH pre + n) (pre ++ is) = EL n is
Proof
  simp[EL_APPEND2]
QED

Triviality appended_writes_between:
  !pre is v lo hi.
    writes_between (pre ++ is) v (LENGTH pre + lo) (LENGTH pre + hi) <=>
    writes_between is v lo hi
Proof
  rw[writes_between_def, EQ_IMP_THM]
  >- (qexists_tac `i - LENGTH pre` >>
      `i = LENGTH pre + (i - LENGTH pre)` by decide_tac >>
      asm_simp_tac std_ss [GSYM appended_el] >>
      rpt conj_tac >> TRY decide_tac >>
      metis_tac[appended_el]) >>
  qexists_tac `LENGTH pre + i` >>
  simp[appended_el]
QED

Triviality appended_pure_dda_step:
  !pre is i j.
    pure_dda_step is i j ==>
    pure_dda_step (pre ++ is) (LENGTH pre + i) (LENGTH pre + j)
Proof
  rw[pure_dda_step_def, appended_el, ADD_CLAUSES, appended_writes_between] >>
  qexists_tac `v` >>
  `SUC (j + LENGTH pre) = LENGTH pre + SUC j` by decide_tac >>
  metis_tac[appended_writes_between, ADD_COMM]
QED

Triviality appended_pure_dda_steps:
  !pre is i j.
    RTC (pure_dda_step is) i j ==>
    RTC (pure_dda_step (pre ++ is)) (LENGTH pre + i) (LENGTH pre + j)
Proof
  gen_tac >> gen_tac >> ho_match_mp_tac RTC_INDUCT >>
  metis_tac[RTC_REFL, RTC_RULES, appended_pure_dda_step]
QED

Triviality appended_min_max:
  !n p q:num.
    MIN (n + p) (n + q) = n + MIN p q /\
    MAX (n + p) (n + q) = n + MAX p q
Proof
  simp[MIN_DEF, MAX_DEF]
QED

Triviality appended_anchored_before:
  !pre is k p v. anchored_before is k p v ==>
    anchored_before (pre ++ is) (LENGTH pre + k) (LENGTH pre + p) v
Proof
  gen_tac >> ho_match_mp_tac anchored_before_ind >> rpt conj_tac
  >- (rpt strip_tac >>
      irule (CONJUNCT1 anchored_before_rules) >>
      qexistsl_tac [`LENGTH pre + j`, `LENGTH pre + u`] >>
      simp[appended_el, appended_min_max, appended_writes_between] >>
      metis_tac[appended_pure_dda_steps, ADD_COMM]) >>
  rpt strip_tac >>
  irule (CONJUNCT2 anchored_before_rules) >>
  rename1 `d < MIN k p` >>
  qexists_tac `LENGTH pre + d` >>
  simp[appended_el, appended_min_max, appended_writes_between] >>
  fs[MIN_DEF, AllCaseEqs()] >>
  mp_tac (Q.SPECL [`pre`, `is`, `v`, `SUC d`, `p`]
    appended_writes_between) >>
  `LENGTH pre + SUC d = SUC (d + LENGTH pre)` by decide_tac >>
  asm_simp_tac std_ss [GSYM ADD_COMM]
QED

Triviality appended_window_operand:
  !pre is k p v. LENGTH pre <= p /\
    ((?i. k <= i /\ i < p - LENGTH pre /\ MEM v (EL i is).inst_outputs) \/
     anchored_before is k (p - LENGTH pre) v) ==>
    (?i. k + LENGTH pre <= i /\ i < p /\ MEM v (EL i (pre ++ is)).inst_outputs) \/
    anchored_before (pre ++ is) (k + LENGTH pre) p v
Proof
  rpt strip_tac
  >- (disj1_tac >> qexists_tac `LENGTH pre + i` >> simp[appended_el] >> decide_tac) >>
  disj2_tac >>
  mp_tac (Q.SPECL [`pre`, `is`, `k`, `p - LENGTH (pre:instruction list)`, `v`]
    appended_anchored_before) >>
  simp[]
QED

Triviality prepend_read_window_anchored:
  !pre is k m. read_window_anchored is k m ==>
    read_window_anchored (pre ++ is) (LENGTH pre + k) (LENGTH pre + m)
Proof
  simp[read_window_anchored_def, appended_el] >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  simp[] >> rpt gen_tac >> strip_tac >>
  `LENGTH pre <= p` by decide_tac >>
  `EL p (pre ++ is) = EL (p - LENGTH pre) is` by simp[EL_APPEND2] >>
  `k < p - LENGTH pre /\ p - LENGTH pre <= m` by decide_tac >>
  first_x_assum (qspec_then `p - LENGTH pre` mp_tac) >>
  simp[] >>
  disch_then (fn th => assume_tac (CONJUNCT2 th) >> simp[CONJUNCT1 th]) >>
  rpt strip_tac >>
  irule appended_window_operand >>
  metis_tac[]
QED

Theorem merge_blocks_read_window_anchored:
  !a b k m.
    read_window_anchored b.bb_instructions k m ==>
    read_window_anchored (merge_blocks a b).bb_instructions
      (LENGTH (FRONT a.bb_instructions) + k)
      (LENGTH (FRONT a.bb_instructions) + m)
Proof
  simp[merge_blocks_def] >> rpt strip_tac >>
  metis_tac[prepend_read_window_anchored, ADD_COMM]
QED
