Theory readWindowTransport
Ancestors
  decodeAbortDefs venomInst venomState venomExecSemantics jumpIndep instIdxIndep
  execEquivProofs stateEquiv stateEquivProofs stateFrame list rich_list arithmetic
  relation pred_set venomWf[qualified]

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

Theorem map_pure_dda_path:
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

Theorem read_window_kept_intervals:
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
  rpt gen_tac >>
  mp_tac (Q.INST [`xs` |-> `is`, `ys` |-> `pre ++ is`,
    `pos` |-> `\i. LENGTH (pre:instruction list) + i`,
    `ready` |-> `\i. T`] map_pure_dda_path) >>
  impl_tac >- (simp[] >> metis_tac[appended_pure_dda_step, ADD_COMM]) >>
  simp[]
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

Theorem prepend_read_window_anchored:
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

Theorem decode_step_operand_values:
  inst_wf i /\
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  i'.inst_opcode = i.inst_opcode /\ i'.inst_outputs = MAP rename i.inst_outputs /\
  LIST_REL (\op op'. !x. eval_operand op u = SOME x ==> eval_operand op' t = SOME x)
    i.inst_operands i'.inst_operands /\ u.vs_memory = t.vs_memory /\
  step_inst_base i u = OK u1 ==>
  (i.inst_outputs = [] /\ u1 = u /\ step_inst_base i' t = OK t) \/
  ?out result. i.inst_outputs = [out] /\ u1 = update_var out result u /\
    step_inst_base i' t = OK (update_var (rename out) result t)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode` >> fs[pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute] >>
  gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def,
    exec_pure3_def, exec_read1_def, AllCaseEqs(), LET_THM, LIST_REL_CONS1,
    LIST_REL_CONS2, mload_def, read_memory_def] >>
  metis_tac[]
QED

Theorem read_window_opcode:
  pure_decode_opcode op \/ MEM op [MLOAD; ILOAD; SHA3; ASSERT] ==>
  ~is_terminator op /\ ~is_pseudo op /\ op <> PHI /\ op <> INVOKE
Proof
  Cases_on `op` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def,
       is_terminator_def, is_pseudo_def]
QED

Theorem read_window_opcodes:
  read_window_anchored xs k m /\ k <= i /\ i <= m ==>
  i < LENGTH xs /\
  (pure_decode_opcode (EL i xs).inst_opcode \/
   MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])
Proof
  rpt strip_tac >> fs[read_window_anchored_def] >>
  Cases_on `i = k` >> fs[] >>
  metis_tac[LESS_OR_EQ, LESS_EQ_LESS_TRANS]
QED

Theorem read_window_step_execution_equiv:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  execution_equiv mask s t /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) /\
  step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst t = OK t' /\ execution_equiv mask s' t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule read_window_opcode >> strip_tac >>
  qabbrev_tac `move = \u:venom_state. u with <|
    vs_prev_bb := t.vs_prev_bb; vs_current_bb := t.vs_current_bb;
    vs_inst_idx := t.vs_inst_idx|>` >>
  `state_equiv mask (move s) t` by
    gvs[Abbr `move`, state_equiv_def, execution_equiv_def, lookup_var_def] >>
  `step_inst_base inst (move s) = OK (move s')` by
    simp[Abbr `move`, step_inst_base_jump_indep, exec_result_map_def] >>
  `result_equiv mask (step_inst_base inst (move s)) (step_inst_base inst t)` by
    (irule execEquivProofsTheory.step_inst_result_equiv >> simp[]) >>
  Cases_on `step_inst_base inst t` >>
  gvs[Abbr `move`, result_equiv_def, state_equiv_def,
      execution_equiv_def, lookup_var_def]
QED

Theorem pure_decode_run_execution_equiv:
  !code s t mask.
    pure_decode_run code s /\ execution_equiv mask s t /\
    EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) code ==>
    pure_decode_run code t
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `pure_decode_run (inst::code) s` >> fs[] >>
  qpat_x_assum `pure_decode_run (_::_) _`
    (DISJ_CASES_TAC o ONCE_REWRITE_RULE [pure_decode_run_def])
  >- (fs[decode_fault_at_def] >>
      `eval_operand c s = eval_operand c t` by
        (Cases_on `c` >> gvs[eval_operand_def, execution_equiv_def] >>
         metis_tac[]) >>
      once_rewrite_tac[pure_decode_run_def] >> disj1_tac >>
      gvs[decode_fault_at_def]) >>
  qpat_x_assum `_ /\ ?u. step_inst_base _ _ = OK u /\ _` strip_assume_tac >>
  `?w. step_inst_base inst t = OK w /\ execution_equiv mask s' w` by
    (irule read_window_step_execution_equiv >> simp[] >> qexists_tac `s` >> simp[]) >>
  once_rewrite_tac[pure_decode_run_def] >> disj2_tac >> simp[] >>
  first_x_assum irule >> qexistsl_tac [`mask`, `s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
  gvs[execution_equiv_def, lookup_var_def]
QED

Theorem pure_decode_run_execution_equiv_empty:
  execution_equiv {} u v ==>
  (pure_decode_run xs u <=> pure_decode_run xs v)
Proof
  strip_tac >> eq_tac >> strip_tac >>
  irule pure_decode_run_execution_equiv
  >- (qexistsl_tac [`{}`, `u`] >> simp[EVERY_MEM]) >>
  qexistsl_tac [`{}`, `v`] >>
  simp[EVERY_MEM] >> metis_tac[stateEquivProofsTheory.execution_equiv_sym]
QED

Triviality read_window_slice:
  k <= m /\ m < LENGTH xs /\ k' + (m - k) < LENGTH ys /\
  (!j. j <= m - k ==> EL (k' + j) ys = EL (k + j) xs) ==>
  TAKE (m - k) (DROP (SUC k') ys) = TAKE (m - k) (DROP (SUC k) xs)
Proof
  strip_tac >>
  `m - k <= LENGTH xs - SUC k /\ m - k <= LENGTH ys - SUC k'` by decide_tac >>
  irule LIST_EQ >>
  simp[LENGTH_TAKE_EQ, LENGTH_DROP] >> rpt strip_tac >>
  rename1 `j < m - k` >>
  `SUC j <= m - k /\ SUC k + j < LENGTH xs /\ SUC k' + j < LENGTH ys`
    by decide_tac >>
  simp[EL_TAKE, EL_DROP] >>
  first_x_assum (qspec_then `SUC j` mp_tac) >> simp[ADD_CLAUSES, ADD_COMM]
QED

Theorem decode_read_at_transport_same_window:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  execution_equiv mask s t /\ decode_read_at fn inst s /\
  (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN mask) /\
  (!m. read_window_anchored bb.bb_instructions s.vs_inst_idx m ==>
    read_window_anchored bb'.bb_instructions t.vs_inst_idx
      (t.vs_inst_idx + (m - s.vs_inst_idx)) /\
    !j. j <= m - s.vs_inst_idx ==>
      EL (t.vs_inst_idx + j) bb'.bb_instructions =
      EL (s.vs_inst_idx + j) bb.bb_instructions) ==>
  decode_read_at fn' inst t
Proof
  simp[decode_read_at_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?b. lookup_block _ _ = SOME b /\ _` strip_assume_tac >> gvs[] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = inst` by fs[get_instruction_def] >>
  qpat_x_assum `decode_abort_prefix_at bb s` mp_tac >>
  simp[decode_abort_prefix_at_def] >> strip_tac >>
  qpat_x_assum `!m. read_window_anchored _ _ m ==> _`
    (qspec_then `m` mp_tac) >> simp[] >> strip_tac >>
  `s.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions /\
   t.vs_inst_idx + (m - s.vs_inst_idx) < LENGTH bb'.bb_instructions /\
   t.vs_inst_idx < LENGTH bb'.bb_instructions` by fs[read_window_anchored_def] >>
  `EL t.vs_inst_idx bb'.bb_instructions = inst` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  simp[get_instruction_def, decode_abort_prefix_at_def] >>
  `!v. MEM (Var v) inst.inst_operands ==> v NOTIN mask` by metis_tac[EL_MEM] >>
  `?t'. step_inst_base inst t = OK t' /\ execution_equiv mask s' t'` by
    (irule read_window_step_execution_equiv >> simp[] >> qexists_tac `s` >> simp[]) >>
  qexistsl_tac [`t.vs_inst_idx + (m - s.vs_inst_idx)`, `t'`] >>
  simp[] >>
  `TAKE (m - s.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb'.bb_instructions) =
   TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (irule read_window_slice >> simp[]) >>
  gvs[] >> gen_tac >> irule pure_decode_run_execution_equiv >>
  qexistsl_tac [`mask`, `update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
  (simp[] >> conj_tac
   >- (rw[EVERY_MEM] >> metis_tac[MEM_TAKE, MEM_DROP_IMP]) >>
   `execution_equiv mask (update_var out v s') (update_var out v t')` by
     metis_tac[update_var_execution_preserves] >>
   fs[execution_equiv_def, lookup_var_def])
QED

Theorem read_window_paired_step_ok:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  inst'.inst_opcode = inst.inst_opcode /\
  LENGTH inst'.inst_outputs = LENGTH inst.inst_outputs /\
  LIST_REL (\op op'. eval_operand op s = eval_operand op' t)
    inst.inst_operands inst'.inst_operands /\
  step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst' t = OK t'
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode` >> fs[pure_decode_opcode_def, operand_only_opcode_def] >>
  (gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def,
       exec_pure3_def, exec_read1_def, AllCaseEqs(), LIST_REL_CONS1,
       LIST_REL_CONS2, LENGTH_EQ_NUM_compute] >> metis_tac[])
QED

Theorem read_window_paired_fault:
  inst'.inst_opcode = inst.inst_opcode /\
  LIST_REL (\op op'. eval_operand op s = eval_operand op' t)
    inst.inst_operands inst'.inst_operands /\
  decode_fault_at inst s ==> decode_fault_at inst' t
Proof
  rw[decode_fault_at_def] >> gvs[LIST_REL_CONS1] >> metis_tac[]
QED
