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

Theorem map_renamed_window_anchors:
  (!k p v u j. ready k p v /\ u <= j /\ j <= k /\
    (j = k \/ (EL j xs).inst_opcode = ASSERT) /\
    RTC (pure_dda_step xs) j u /\
    MEM (Var v) (EL u xs).inst_operands /\
    ~writes_between xs v (MIN u p) (MAX u p) ==>
    ?j' u'. u' <= j' /\ j' <= pos k /\
      (j' = pos k \/ (EL j' ys).inst_opcode = ASSERT) /\
      RTC (pure_dda_step ys) j' u' /\
      MEM (Var (names p v)) (EL u' ys).inst_operands /\
      ~writes_between ys (names p v) (MIN u' (pos p)) (MAX u' (pos p))) /\
  (!k p v d. ready k p v /\ d < MIN k p /\
    pure_decode_opcode (EL d xs).inst_opcode /\
    MEM v (EL d xs).inst_outputs /\ ~writes_between xs v (SUC d) p ==>
    pos d < MIN (pos k) (pos p) /\ pure_decode_opcode (EL (pos d) ys).inst_opcode /\
    MEM (names p v) (EL (pos d) ys).inst_outputs /\
    ~writes_between ys (names p v) (SUC (pos d)) (pos p) /\
    !w'. MEM (Var w') (EL (pos d) ys).inst_operands ==>
         ?w. MEM (Var w) (EL d xs).inst_operands /\ ready k d w /\ w' = names d w) ==>
  !k p v. anchored_before xs k p v /\ ready k p v ==>
    anchored_before ys (pos k) (pos p) (names p v)
Proof
  strip_tac >>
  qsuff_tac `!src k p v. anchored_before src k p v ==> src = xs /\ ready k p v ==>
    anchored_before ys (pos k) (pos p) (names p v)`
  >- metis_tac[] >>
  ho_match_mp_tac anchored_before_ind >> conj_tac >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src = xs` SUBST_ALL_TAC
  >- (irule (CONJUNCT1 anchored_before_rules) >> metis_tac[]) >>
  rename1 `d < MIN k p` >>
  qpat_assum `!k p v d. _` (qspecl_then [`k`,`p`,`v`,`d`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule (CONJUNCT2 anchored_before_rules) >> qexists_tac `pos d` >>
  asm_rewrite_tac[] >> metis_tac[]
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
  rpt gen_tac >> strip_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (INST [``names:num -> string -> string`` |-> ``\p:num v:string. v``,
    ``ready:num -> num -> string -> bool`` |->
      ``\k:num p:num v:string. ready k /\ ready p /\ MEM v protected``] map_renamed_window_anchors)) >>
  impl_tac
  >- (conj_tac
      >- (map_every qx_gen_tac [`a`, `b`, `w`, `u`, `j`] >>
          disch_then (map_every assume_tac o CONJUNCTS) >>
          `a < LENGTH xs /\ j < LENGTH xs` by metis_tac[LESS_EQ_LESS_TRANS] >>
          `ready j` by metis_tac[] >>
          `!a b. pure_dda_step xs a b /\ ready a ==>
             pure_dda_step ys (pos a) (pos b) /\ ready b` by
            (rpt gen_tac >> strip_tac >> irule map_pure_dda_step >>
             asm_rewrite_tac[] >> qexistsl_tac [`protected`, `xs`] >> metis_tac[]) >>
          drule_all map_pure_dda_path >> strip_tac >>
          qexistsl_tac [`pos j`, `pos u`] >> metis_tac[LESS_OR_EQ]) >>
      map_every qx_gen_tac [`a`, `b`, `w`, `d`] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      `d < a /\ d < b` by (fs[MIN_DEF, AllCaseEqs()] >> decide_tac) >>
      `d < LENGTH xs` by metis_tac[LESS_TRANS] >>
      `ready d` by metis_tac[] >>
      `pos d < MIN (pos a) (pos b)` by
        (fs[MIN_DEF, AllCaseEqs()] >> metis_tac[]) >>
      `EL (pos d) ys = EL d xs` by metis_tac[] >>
      asm_rewrite_tac[] >> metis_tac[]) >>
  disch_then (qspecl_then [`k`, `p`, `v`] mp_tac) >> simp[]
QED

Triviality ready_min_max:
  !ready a b. ready a /\ ready b ==> ready (MIN a b) /\ ready (MAX a b)
Proof
  rpt strip_tac >> Cases_on `a < b` >> simp[MIN_DEF, MAX_DEF]
QED

Theorem read_window_kept_offsets:
  (!i. k <= i /\ i < m ==> pos (SUC i) = SUC (pos i)) ==>
  !i. k <= i /\ i <= m ==> pos i = pos k + (i - k)
Proof
  strip_tac >> Induct >- simp[] >> rpt strip_tac >>
  Cases_on `SUC i = k` >- gvs[] >>
  `k <= i /\ i < m` by decide_tac >>
  `pos (SUC i) = SUC (pos i) /\ pos i = pos k + (i - k)` by
    metis_tac[LESS_IMP_LESS_OR_EQ] >>
  decide_tac
QED

Theorem read_window_kept_intervals:
  read_window_anchored xs k m /\
  ready k /\
  (!i. ready i ==> i < LENGTH xs) /\
  (!i. i < LENGTH xs /\
      (pure_decode_opcode (EL i xs).inst_opcode \/
       MEM (EL i xs).inst_opcode [ASSERT; NOP]) ==> ready i) /\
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
    (mp_tac read_window_kept_offsets >> impl_tac
     >- (rpt strip_tac >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
     disch_then ACCEPT_TAC) >>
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
      >- (simp[] >> metis_tac[MEM])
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
       MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])) /\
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
  asm_rewrite_tac[] >> rpt strip_tac >>
  fs[read_window_anchored_def] >> metis_tac[]
QED

Theorem read_window_anchored_same_length:
  read_window_anchored xs k m /\ LENGTH ys = LENGTH xs /\
  (!i. i < LENGTH xs /\
       (pure_decode_opcode (EL i xs).inst_opcode \/
        MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
       EL i ys = EL i xs) /\
  (!i. i < LENGTH xs ==> (EL i ys).inst_outputs = (EL i xs).inst_outputs) ==>
  read_window_anchored ys k m
Proof
  strip_tac >>
  mp_tac (Q.INST [`pos` |-> `\i:num. i`,
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`,
      `protected` |-> `FLAT (MAP inst_uses xs)`] read_window_kept_positions) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- simp[]
      >- simp[]
      >- (rpt strip_tac >> metis_tac[])
      >- (rpt strip_tac >> simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
          qexists_tac `EL i xs` >> simp[EL_MEM, operand_var_in_inst_uses])
      >> rpt strip_tac >> fs[writes_between_def] >> metis_tac[]) >>
  simp[]
QED

Theorem read_window_anchored_map:
  read_window_anchored xs k m /\
  (!i. MEM i xs /\
       (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
       f i = i) /\
  (!i. MEM i xs ==> (f i).inst_outputs = i.inst_outputs) ==>
  read_window_anchored (MAP f xs) k m
Proof
  strip_tac >> irule read_window_anchored_same_length >>
  qexists_tac `xs` >> simp[EL_MAP] >> rpt strip_tac >> metis_tac[EL_MEM, MEM]
QED

Theorem read_window_anchored_interval:
  read_window_anchored xs k m /\
  (!i. i < LENGTH xs /\
       (pure_decode_opcode (EL i xs).inst_opcode \/
        MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
       lo <= i /\ i < hi) /\
  (!i. lo <= i /\ i < hi ==> offset + i < LENGTH ys /\ EL (offset + i) ys = EL i xs) ==>
  read_window_anchored ys (offset + k) (offset + m)
Proof
  strip_tac >>
  mp_tac (Q.INST [`pos` |-> `\i. offset + i`,
      `ready` |-> `\i. i < LENGTH xs /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])`,
      `protected` |-> `FLAT (MAP inst_uses xs)`] read_window_kept_intervals) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  impl_tac
  >- (rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- fs[read_window_anchored_def]
      >- fs[read_window_anchored_def]
      >- simp[]
      >- (simp[] >> metis_tac[])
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

Theorem prepend_read_window_anchored:
  !pre is k m. read_window_anchored is k m ==>
    read_window_anchored (pre ++ is) (LENGTH pre + k) (LENGTH pre + m)
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`lo` |-> `0`, `hi` |-> `LENGTH (is:instruction list)`,
    `xs` |-> `is`, `ys` |-> `pre ++ is`, `offset` |-> `LENGTH (pre:instruction list)`]
    read_window_anchored_interval) >> simp[EL_APPEND2]
QED

Theorem decode_window_step_operand_values:
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
  i'.inst_opcode = i.inst_opcode /\ LENGTH i'.inst_outputs = LENGTH i.inst_outputs /\
  LIST_REL (\op op'. !x. eval_operand op u = SOME x ==> eval_operand op' t = SOME x)
    i.inst_operands i'.inst_operands /\
  step_inst_base i u = OK u1 ==>
  (i.inst_opcode = ASSERT /\ u1 = u /\ step_inst_base i' t = OK t) \/
  ?out out' r r'. i.inst_outputs = [out] /\ i'.inst_outputs = [out'] /\
    u1 = update_var out r u /\ step_inst_base i' t = OK (update_var out' r' t) /\
    ((u.vs_memory = t.vs_memory \/ ~MEM i.inst_opcode [MLOAD; ILOAD; SHA3]) ==> r' = r)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode` >> fs[pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[step_inst_base_opcode_eqs, LENGTH_EQ_NUM_compute] >>
  gvs[exec_pure1_def, exec_pure2_def, exec_pure3_def, exec_read1_def,
      AllCaseEqs(), LET_THM, LIST_REL_CONS1, LIST_REL_CONS2, LENGTH_EQ_NUM_compute] >>
  gvs[mload_def, read_memory_def] >> metis_tac[]
QED

Theorem decode_step_operand_values:
  inst_wf i /\
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  i'.inst_opcode = i.inst_opcode /\ i'.inst_outputs = MAP rename i.inst_outputs /\
  LIST_REL (\op op'. !x. eval_operand op u = SOME x ==> eval_operand op' t = SOME x)
    i.inst_operands i'.inst_operands /\ u.vs_memory = t.vs_memory /\
  step_inst_base i u = OK u1 ==>
  (i.inst_outputs = [] /\ u1 = u /\ step_inst_base i' t = OK t) \/
  ?out result. i.inst_outputs = [out] /\ u1 = update_var out result u /\
    step_inst_base i' t = OK (update_var (rename out) result t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = NOP`
  >- gvs[step_inst_base_opcode_eqs, venomWfTheory.inst_wf_def] >>
  `LENGTH i'.inst_outputs = LENGTH i.inst_outputs` by simp[] >>
  mp_tac decode_window_step_operand_values >>
  impl_tac >- metis_tac[MEM] >>
  strip_tac
  >- (disj1_tac >> fs[venomWfTheory.inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  disj2_tac >> gvs[] >> metis_tac[]
QED

Theorem read_window_opcode:
  pure_decode_opcode op \/ MEM op [MLOAD; ILOAD; SHA3; ASSERT; NOP] ==>
  ~is_terminator op /\ ~is_pseudo op /\ op <> PHI /\ op <> INVOKE
Proof
  metis_tac[read_window_opcode_facts]
QED

Theorem read_window_opcodes:
  read_window_anchored xs k m /\ k <= i /\ i <= m ==>
  i < LENGTH xs /\
  (pure_decode_opcode (EL i xs).inst_opcode \/
   MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])
Proof
  rpt strip_tac >> fs[read_window_anchored_def] >>
  Cases_on `i = k` >> fs[] >>
  metis_tac[LESS_OR_EQ, LESS_EQ_LESS_TRANS]
QED

Theorem read_window_step_execution_equiv:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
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

Theorem pure_decode_slice_rel_transport:
  (!n k l s t. R (SUC n) k l s t /\ k < LENGTH xs /\
     decode_fault_at (EL k xs) s ==>
     l < LENGTH ys /\ decode_fault_at (EL l ys) t) /\
  (!n k l s t u. R (SUC n) k l s t /\ k < LENGTH xs /\
     (pure_decode_opcode (EL k xs).inst_opcode \/ (EL k xs).inst_opcode = ASSERT \/
      ((EL k xs).inst_opcode = NOP /\
       (EL k xs).inst_operands = [] /\ (EL k xs).inst_outputs = [])) /\
     step_inst_base (EL k xs) s = OK u ==>
     l < LENGTH ys /\
     (pure_decode_opcode (EL l ys).inst_opcode \/ (EL l ys).inst_opcode = ASSERT \/
      ((EL l ys).inst_opcode = NOP /\
       (EL l ys).inst_operands = [] /\ (EL l ys).inst_outputs = [])) /\
     ?v. step_inst_base (EL l ys) t = OK v /\
         R n (SUC k) (SUC l) (u with vs_inst_idx := SUC s.vs_inst_idx)
           (v with vs_inst_idx := SUC t.vs_inst_idx)) ==>
  !n k l s t. R n k l s t /\ pure_decode_run (TAKE n (DROP k xs)) s ==>
    pure_decode_run (TAKE n (DROP l ys)) t
Proof
  strip_tac >>
  mp_tac (Q.SPEC `\is js s t. ?n k l. R n k l s t /\
      is = TAKE n (DROP k xs) /\ js = TAKE n (DROP l ys)`
    (Q.GEN `R` pure_decode_run_rel_transport)) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >> rpt gen_tac >> strip_tac >>
      Cases_on `n` >> fs[] >> rename1 `R (SUC remaining) k l s t` >>
      `k < LENGTH xs` by
        (CCONTR_TAC >> fs[NOT_LESS, DROP_LENGTH_TOO_LONG]) >>
      `TAKE (SUC remaining) (DROP k xs) = EL k xs :: TAKE remaining (DROP (SUC k) xs)` by
        simp[Once rich_listTheory.DROP_CONS_EL] >>
      qpat_x_assum `_::_ = TAKE _ (DROP k xs)` mp_tac >>
      qpat_assum `TAKE (SUC remaining) (DROP k xs) = _::_`
        (pure_once_rewrite_tac o single) >>
      simp_tac (srw_ss()) [] >> strip_tac >>
      FIRST
        [qpat_assum `decode_fault_at i s` (K all_tac) >>
         qpat_assum `!n k l s t. _ ==> _`
           (qspecl_then [`remaining`, `k`, `l`, `s`, `t`] mp_tac),
         qpat_assum `!n k l s t u. _ ==> _`
           (qspecl_then [`remaining`, `k`, `l`, `s`, `t`, `u`] mp_tac)] >>
      (impl_tac >- metis_tac[]) >>
      strip_tac >>
      `TAKE (SUC remaining) (DROP l ys) = EL l ys :: TAKE remaining (DROP (SUC l) ys)` by
        simp[Once rich_listTheory.DROP_CONS_EL] >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem pure_decode_run_execution_equiv:
  !code s t mask.
    pure_decode_run code s /\ execution_equiv mask s t /\
    EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) code ==>
    pure_decode_run code t
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC
    `\xs ys s t. ys = xs /\ execution_equiv mask s t /\
        EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) xs`
    (Q.GEN `R` pure_decode_run_rel_transport)) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >>
          rename1 `execution_equiv mask source target` >>
          fs[decode_fault_at_def] >>
          rename1 `eval_operand c source = SOME 0w` >>
          `eval_operand c source = eval_operand c target` by
            (Cases_on `c` >> gvs[eval_operand_def, execution_equiv_def] >> metis_tac[]) >>
          gvs[]) >>
      rpt gen_tac >> strip_tac >>
      rename1 `execution_equiv mask source target` >>
      `?w. step_inst_base i target = OK w /\ execution_equiv mask u w` by
        (irule read_window_step_execution_equiv >> simp[] >> qexists_tac `source` >> simp[]) >>
      qexists_tac `w` >> gvs[execution_equiv_def, lookup_var_def]) >>
  disch_then (qspecl_then [`code`, `s`, `t`] mp_tac) >> simp[]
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

Theorem decode_abort_prefix_at_coordinates:
  decode_abort_prefix_at bb
    (u with <|vs_prev_bb := p; vs_current_bb := l; vs_inst_idx := k|>) <=>
  if k < LENGTH bb.bb_instructions /\
     MEM (EL k bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
  then
    ?m v out.
      read_window_anchored bb.bb_instructions k m /\
      step_inst_base (EL k bb.bb_instructions) u = OK v /\
      (EL k bb.bb_instructions).inst_outputs = [out] /\
      !x. pure_decode_run (TAKE (m - k) (DROP (SUC k) bb.bb_instructions))
        (update_var out x v with vs_inst_idx := SUC u.vs_inst_idx)
  else pure_decode_run (DROP k bb.bb_instructions) u
Proof
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >> IF_CASES_TAC
  >- (qabbrev_tac `i = EL k bb.bb_instructions` >>
      `~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode` by
        fs[is_terminator_def, is_pseudo_def] >>
      simp[jumpIndepTheory.step_inst_base_jump_indep] >>
      Cases_on `step_inst_base i u` >> simp[instIdxIndepTheory.exec_result_map_def] >>
      `!out x. execution_equiv {}
         (update_var out x (v with <|vs_prev_bb := p; vs_current_bb := l;
                                    vs_inst_idx := k|>) with vs_inst_idx := SUC k)
         (update_var out x v with vs_inst_idx := SUC u.vs_inst_idx)` by
        simp[stateEquivTheory.execution_equiv_def, update_var_def, lookup_var_def] >>
      `!code out x.
        pure_decode_run code
          (update_var out x (v with <|vs_prev_bb := p; vs_current_bb := l;
                                     vs_inst_idx := k|>) with vs_inst_idx := SUC k) =
        pure_decode_run code (update_var out x v with vs_inst_idx := SUC u.vs_inst_idx)` by
        (rpt gen_tac >> irule pure_decode_run_execution_equiv_empty >> simp[]) >>
      asm_rewrite_tac []) >>
  simp[] >> irule pure_decode_run_execution_equiv_empty >>
  simp[stateEquivTheory.execution_equiv_def, lookup_var_def]
QED

Theorem read_window_slice:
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

Theorem decode_read_prefix_at_transport_same_window:
  execution_equiv mask s t /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  step_inst_base inst s = OK s' /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) /\
  (!i v. MEM i code /\ MEM (Var v) i.inst_operands ==> v NOTIN mask) /\
  (!v. pure_decode_run code (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  ?t'. step_inst_base inst t = OK t' /\
    !v. pure_decode_run code (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?t'. step_inst_base inst t = OK t' /\ execution_equiv mask s' t'` by
    (mp_tac (Q.INST [`s` |-> `s`, `s'` |-> `s'`, `t` |-> `t`,
        `inst` |-> `inst`, `mask` |-> `mask`] read_window_step_execution_equiv) >>
     impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[MEM]) >>
     disch_then ACCEPT_TAC) >>
  qexists_tac `t'` >> simp[] >> gen_tac >>
  irule pure_decode_run_execution_equiv >>
  qexistsl_tac [`mask`, `update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx`] >>
  simp[EVERY_MEM] >> conj_tac >- metis_tac[] >>
  `execution_equiv mask (update_var out v s') (update_var out v t')` by
    metis_tac[update_var_execution_preserves] >>
  fs[execution_equiv_def, lookup_var_def]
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
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    metis_tac[decode_read_at_def, optionTheory.SOME_11] >>
  drule_all decode_read_at_window >>
  disch_then (fn th => qpat_assum `decode_read_at fn inst s`
    (CONJUNCTS_THEN2 assume_tac (qx_choosel_then [`m`, `s'`, `out`] strip_assume_tac) o
     REWRITE_RULE [th])) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = inst` by fs[get_instruction_def] >>
  qpat_x_assum `!m. read_window_anchored _ _ m ==> _`
    (qspec_then `m` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `s.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions /\
   t.vs_inst_idx + (m - s.vs_inst_idx) < LENGTH bb'.bb_instructions /\
   t.vs_inst_idx < LENGTH bb'.bb_instructions` by fs[read_window_anchored_def] >>
  `EL t.vs_inst_idx bb'.bb_instructions = inst` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `get_instruction bb' t.vs_inst_idx = SOME inst` by simp[get_instruction_def] >>
  drule_all (Q.INST [`s` |-> `t`, `bb` |-> `bb'`, `fn` |-> `fn'`]
    decode_read_at_window) >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  `!v. MEM (Var v) inst.inst_operands ==> v NOTIN mask` by metis_tac[EL_MEM] >>
  `TAKE (m - s.vs_inst_idx) (DROP (SUC t.vs_inst_idx) bb'.bb_instructions) =
   TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)` by
    (irule read_window_slice >> simp[]) >>
  mp_tac (Q.INST [`code` |-> `TAKE (m - s.vs_inst_idx)
      (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`]
     decode_read_prefix_at_transport_same_window) >>
  impl_tac >- (asm_rewrite_tac[] >> metis_tac[MEM_TAKE, MEM_DROP_IMP]) >>
  disch_then (qx_choose_then `t'` strip_assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`t.vs_inst_idx + (m - s.vs_inst_idx)`, `t'`, `out`] >>
  simp[]
QED

Theorem read_window_paired_step_ok:
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  inst'.inst_opcode = inst.inst_opcode /\
  LENGTH inst'.inst_outputs = LENGTH inst.inst_outputs /\
  LIST_REL (\op op'. eval_operand op s = eval_operand op' t)
    inst.inst_operands inst'.inst_operands /\
  step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst' t = OK t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `inst.inst_opcode = NOP`
  >- gvs[step_inst_base_opcode_eqs] >>
  `LIST_REL (\op op'. !x. eval_operand op s = SOME x ==> eval_operand op' t = SOME x)
    inst.inst_operands inst'.inst_operands` by
    (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  mp_tac (Q.INST [`i` |-> `inst`, `i'` |-> `inst'`, `u` |-> `s`, `u1` |-> `s'`]
    decode_window_step_operand_values) >>
  impl_tac >- metis_tac[MEM] >>
  metis_tac[]
QED

Theorem read_window_paired_fault:
  inst'.inst_opcode = inst.inst_opcode /\
  LIST_REL (\op op'. eval_operand op s = eval_operand op' t)
    inst.inst_operands inst'.inst_operands /\
  decode_fault_at inst s ==> decode_fault_at inst' t
Proof
  rw[decode_fault_at_def] >> gvs[LIST_REL_CONS1] >> metis_tac[]
QED

Triviality projected_window_operands:
  execution_equiv mask (s with vs_memory := []) (t with vs_memory := []) /\
  (!v. MEM (Var v) ops ==> v NOTIN mask) ==>
  LIST_REL (\a b. eval_operand a s = eval_operand b t) ops ops
Proof
  strip_tac >> irule LIST_REL_refl >> rpt strip_tac >>
  Cases_on `x` >> fs[execution_equiv_def,eval_operand_def,lookup_var_def] >> metis_tac[]
QED

Theorem pure_decode_run_execution_equiv_projected[local]:
  !code s t mask.
    pure_decode_run code s /\ execution_equiv mask (s with vs_memory := []) (t with vs_memory := []) /\
    EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) code ==>
    pure_decode_run code t
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC
    `\xs ys s t. ys = xs /\ execution_equiv mask (s with vs_memory := []) (t with vs_memory := []) /\
        EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) xs`
    (Q.GEN `R` pure_decode_run_rel_transport)) >>
  simp[] >> impl_tac
  >- (conj_tac
      >- (rpt gen_tac >> strip_tac >> rename1 `decode_fault_at i target` >>
          rename1 `execution_equiv mask (source with vs_memory := []) (target with vs_memory := [])` >>
          irule read_window_paired_fault >> qexistsl_tac [`i`,`source`] >> simp[] >>
          metis_tac[projected_window_operands]) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      rename1 `step_inst_base i source = OK u` >>
      rename1 `execution_equiv mask (source with vs_memory := []) (target with vs_memory := [])` >>
      Cases_on `i.inst_opcode = NOP`
      >- gvs[step_inst_base_opcode_eqs,execution_equiv_def,lookup_var_def] >>
      `LIST_REL (\op op'. !x. eval_operand op source = SOME x ==> eval_operand op' target = SOME x)
        i.inst_operands i.inst_operands` by
        (drule_all projected_window_operands >> simp[LIST_REL_EL_EQN] >> metis_tac[]) >>
      mp_tac (Q.INST [`i'` |-> `i`,`u` |-> `source`,`u1` |-> `u`,`t` |-> `target`] decode_window_step_operand_values) >>
      impl_tac >- metis_tac[MEM] >> strip_tac >> gvs[] >>
      `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by fs[pure_decode_opcode_def,operand_only_opcode_def] >>
      gvs[execution_equiv_def,execution_frame_def,lookup_var_def,update_var_def,finite_mapTheory.FLOOKUP_UPDATE]) >>
  disch_then (qspecl_then [`code`, `s`, `t`] mp_tac) >> simp[]
QED

Theorem decode_read_prefix_at_transport_same_window_projected:
  execution_equiv mask (s with vs_memory := []) (t with vs_memory := []) /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [out] /\
  step_inst_base inst s = OK s' /\
  (!v. MEM (Var v) inst.inst_operands ==> v NOTIN mask) /\
  (!i v. MEM i code /\ MEM (Var v) i.inst_operands ==> v NOTIN mask) /\
  (!v. pure_decode_run code (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  ?t'. step_inst_base inst t = OK t' /\
    !v. pure_decode_run code (update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LIST_REL (\op op'. !x. eval_operand op s = SOME x ==> eval_operand op' t = SOME x)
      inst.inst_operands inst.inst_operands` by
    (drule_all projected_window_operands >> simp[LIST_REL_EL_EQN] >> metis_tac[]) >>
  mp_tac (Q.INST [`i` |-> `inst`,`i'` |-> `inst`,`u` |-> `s`,`u1` |-> `s'`]
    decode_window_step_operand_values) >> impl_tac >- metis_tac[MEM] >>
  strip_tac >> gvs[] >> gen_tac >>
  rename1 `step_inst_base inst s = OK (update_var out read_result s)` >>
  irule pure_decode_run_execution_equiv_projected >>
  qexistsl_tac [`mask`,`update_var out v (update_var out read_result s) with vs_inst_idx := SUC s.vs_inst_idx`] >>
  simp[EVERY_MEM] >> conj_tac >- metis_tac[] >>
  fs[execution_equiv_def,execution_frame_def,lookup_var_def,update_var_def,finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED
