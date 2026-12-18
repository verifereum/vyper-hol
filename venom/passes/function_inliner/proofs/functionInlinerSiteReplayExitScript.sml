Theory functionInlinerSiteReplayExit
Ancestors
  functionInlinerSeedMargin
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerSiteGuard
  functionInlinerContract o2FunctionInlinerContract o2UnitShapeDefs
  functionInlinerSiteShape[qualified,ignore_grammar] reachableNonhalted lowerDloadConfiguredOrigins
  frameDecoratedEndpoints frameFiniteJointDecoration frameFiniteExecution
  frameRawProjection contextRawReachable contextCodegenRel o1LowerDloadOccurrence
  opcodeClass decodeStopReach decodeAbortBlock decodeAbortDefs frameJointTransition
  venomInstructionLookup venomInstProps venomExecSemantics venomExecProofs venomInst venomWf
  o1PassContract ptrDiscipline unitShapeDefs unitTransformDefs list
  lowerDloadPtrRawReachable o1LowerDloadJointScalar dftGasInvOracleFrame
  functionInlinerSiteRel frameRelocationCleanOperands frameRelocationGuardedValues o1LowerDloadShared
  memLocDefs pointerConfinedDefs venomState words pred_set
  readWindowTransport finite_map relation arithmetic
  o1LowerDloadJointRelation o1LowerDloadRelocationKernel o1LowerDloadJointCompare
  functionInlinerSiteFitAllocGeometry functionInlinerSiteFitVarSupport
  unitMemInv functionInlinerDecodeHeadroom
Libs stepInstBaseLib

Triviality inl_decode_map_eval:
  s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) ==>
  !op x. eval_operand op s = SOME x ==>
         eval_operand (inl_map_operand ren op) t = SOME x
Proof
  strip_tac >> Cases >> simp[eval_operand_def, inl_map_operand_def] >> metis_tac[]
QED

Triviality inl_decode_operand_values:
  inl_operands_mapped ren i j /\ s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) ==>
  LIST_REL (\op op'. !x. eval_operand op s = SOME x ==> eval_operand op' t = SOME x)
    i.inst_operands j.inst_operands
Proof
  strip_tac >> fs[inl_operands_mapped_def, LIST_REL_EL_EQN, EL_MAP] >>
  metis_tac[inl_decode_map_eval]
QED

Triviality inl_decode_renamed_step:
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) /\
  j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped ren i j /\ j.inst_outputs = MAP ren i.inst_outputs /\
  INJ ren UNIV UNIV /\ s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) /\
  step_inst_base i s = OK s' ==>
  ?t'. step_inst_base j t = OK t' /\ s'.vs_labels = t'.vs_labels /\
       !v x. lookup_var v s' = SOME x ==> lookup_var (ren v) t' = SOME x
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule_all inl_decode_operand_values >> strip_tac >>
  `LENGTH j.inst_outputs = LENGTH i.inst_outputs` by simp[] >>
  `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  mp_tac (Q.INST [`i'` |-> `j`, `u` |-> `s`, `u1` |-> `s'`]
    readWindowTransportTheory.decode_window_step_operand_values) >>
  impl_tac
  >- (conj_tac >- metis_tac[listTheory.MEM] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (qexists_tac `t` >> fs[]) >>
  `r' = r` by metis_tac[] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, INJ_DEF] >>
  metis_tac[]
QED

Triviality inl_decode_renamed_run:
  !xs ys s t.
    pure_decode_run xs s /\
    LIST_REL (\i j. j.inst_opcode = i.inst_opcode /\ inl_operands_mapped ren i j /\
                     j.inst_outputs = MAP ren i.inst_outputs) xs ys /\
    INJ ren UNIV UNIV /\ s.vs_labels = t.vs_labels /\
    (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) ==>
    pure_decode_run ys t
Proof

  rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPEC `\is js s t.
    LIST_REL (\i j. j.inst_opcode = i.inst_opcode /\ inl_operands_mapped ren i j /\
                    j.inst_outputs = MAP ren i.inst_outputs) is js /\
    s.vs_labels = t.vs_labels /\
    (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x)`
    (Q.GEN `R` pure_decode_run_rel_transport)) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >> rpt gen_tac >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> fs[LIST_REL_CONS1]
      >- (fs[decode_fault_at_def, inl_operands_mapped_def] >>
          mp_tac (Q.INST [`s` |-> `s'`, `t` |-> `t'`] inl_decode_map_eval) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          disch_then (qspecl_then [`c`, `0w:256 word`] mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >>
          disch_then ACCEPT_TAC) >>
      `?next. step_inst_base j t' = OK next /\ u.vs_labels = next.vs_labels /\
         !v x. lookup_var v u = SOME x ==> lookup_var (ren v) next = SOME x` by
        (irule inl_decode_renamed_step >> rpt conj_tac >> metis_tac[]) >>
      qexists_tac `next` >> fs[lookup_var_def] >> metis_tac[]) >>
  disch_then (qspecl_then [`xs`, `ys`, `s`, `t`] mp_tac) >> simp[]
QED

Triviality inl_decode_operand_member:
  MEM (Var w) (MAP (inl_map_operand ren) ops) <=>
    ?v. MEM (Var v) ops /\ w = ren v
Proof
  simp[MEM_MAP] >> eq_tac >> strip_tac
  >- (Cases_on `y` >> fs[inl_map_operand_def] >> metis_tac[]) >>
  qexists_tac `Var v` >> simp[inl_map_operand_def]
QED

Triviality inl_decode_writes_between:
  INJ ren UNIV UNIV /\ lo <= hi /\
  (!i. lo <= i /\ i < hi ==>
       i < LENGTH xs /\ off + i < LENGTH ys /\
       (EL (off + i) ys).inst_outputs = MAP ren (EL i xs).inst_outputs) ==>
  (writes_between ys (ren v) (off + lo) (off + hi) <=>
   writes_between xs v lo hi)
Proof
  strip_tac >> simp[writes_between_def] >> eq_tac
  >- (strip_tac >>
      qabbrev_tac `q = i - off` >>
      `i = off + q /\ lo <= q /\ q < hi` by (fs[Abbr `q`] >> decide_tac) >>
      qpat_x_assum `i = off + q` SUBST_ALL_TAC >>
      qpat_x_assum `!i. lo <= i /\ i < hi ==> _`
        (drule_all_then strip_assume_tac) >>
      qexists_tac `q` >> simp[] >>
      fs[MEM_MAP, INJ_DEF] >> metis_tac[]) >>
  strip_tac >> qexists_tac `off + i` >>
  qpat_x_assum `!i. lo <= i /\ i < hi ==> _` (drule_all_then strip_assume_tac) >>
  simp[MEM_MAP] >> qexists_tac `v` >> simp[]
QED

Triviality inl_decode_mapped_dda_path:
  (!i j. pure_dda_step xs i j /\ i <= m /\
         (pure_decode_opcode (EL i xs).inst_opcode \/
          MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
         pure_dda_step ys (off + i) (off + j)) ==>
  !i j. RTC (pure_dda_step xs) i j ==> i <= m /\
        (pure_decode_opcode (EL i xs).inst_opcode \/
         MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
    j <= m /\
    (pure_decode_opcode (EL j xs).inst_opcode \/
     MEM (EL j xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) /\
    RTC (pure_dda_step ys) (off + i) (off + j)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> disch_then assume_tac >>
  mp_tac (BETA_RULE (Q.INST [`pos` |-> `\i. off + i`, `ready` |->
    `\i. i <= m /\ (pure_decode_opcode (EL i xs).inst_opcode \/
      MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])`] map_pure_dda_path)) >>
  impl_tac >-
    (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac >- metis_tac[ADD_COMM] >>
     qpat_assum `pure_dda_step xs p d`
       (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
     simp[] >> decide_tac) >>
  disch_then (qspecl_then [`i`, `j`] mp_tac) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Triviality inl_decode_mapped_anchors:
  INJ ren UNIV UNIV /\ m < LENGTH xs /\ off + m < LENGTH ys /\
  (!i. i <= m ==>
    (EL (off + i) ys).inst_outputs = MAP ren (EL i xs).inst_outputs /\
    ((pure_decode_opcode (EL i xs).inst_opcode \/
      MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
     (EL (off + i) ys).inst_opcode = (EL i xs).inst_opcode /\
     inl_operands_mapped ren (EL i xs) (EL (off + i) ys))) ==>
  !k p v. anchored_before xs k p v ==> k <= m /\ p <= m /\
          MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] ==>
          anchored_before ys (off + k) (off + p) (ren v)
Proof
  strip_tac >>
  `!l h v. l <= h /\ h <= m ==>
     (writes_between ys (ren v) (off + l) (off + h) <=>
      writes_between xs v l h)` by
    (rpt strip_tac >> irule inl_decode_writes_between >> simp[] >>
     rpt strip_tac >>
     `i <= m /\ i < LENGTH xs /\ off + i < LENGTH ys` by decide_tac >>
     simp[]) >>
  `!i j. pure_dda_step xs i j /\ i <= m /\
    (pure_decode_opcode (EL i xs).inst_opcode \/
     MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
    pure_dda_step ys (off + i) (off + j)` by
    (simp[pure_dda_step_def] >> rpt gen_tac >>
     disch_then (MAP_EVERY strip_assume_tac o CONJUNCTS) >>
     `j <= m /\ SUC j <= i /\ off + i < LENGTH ys` by decide_tac >>
     `(EL (off + j) ys).inst_opcode = (EL j xs).inst_opcode /\
       (EL (off + j) ys).inst_outputs = MAP ren (EL j xs).inst_outputs` by metis_tac[] >>
     `!v. ~writes_between xs v (SUC j) i ==>
       ~writes_between ys (ren v) (SUC (off + j)) (off + i)` by
       (`SUC (off + j) = off + SUC j` by decide_tac >> metis_tac[]) >>
     `inl_operands_mapped ren (EL i xs) (EL (off + i) ys)` by
       (qpat_x_assum `!i. i <= m ==> _` (qspec_then `i` mp_tac) >>
        fs[MEM] >> metis_tac[]) >>
     simp[] >> qexists_tac `ren v` >>
     fs[inl_operands_mapped_def, MEM_MAP, inl_decode_operand_member] >>
     metis_tac[]) >>
  mp_tac (Q.INST [`xs` |-> `xs`, `ys` |-> `ys`,
    `ready` |-> `\k p v. k <= m /\ p <= m /\ MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3]`,
    `pos` |-> `\i. off + i`, `names` |-> `\p. ren`] map_renamed_window_anchors) >>
  BETA_TAC >> impl_tac
  >- (conj_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS)
      >- (rename1 `u <= j` >>
      `j <= m` by decide_tac >>
      `pure_decode_opcode (EL j xs).inst_opcode \/
       MEM (EL j xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]` by
         (fs[MEM] >> metis_tac[]) >>
      drule inl_decode_mapped_dda_path >>
      disch_then (qspecl_then [`j`, `u`] mp_tac) >>
      asm_rewrite_tac[] >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      `(EL (off + j) ys).inst_opcode = (EL j xs).inst_opcode` by metis_tac[] >>
      `MEM (Var (ren v)) (EL (off + u) ys).inst_operands` by
        (`inl_operands_mapped ren (EL u xs) (EL (off + u) ys)` by metis_tac[] >>
         fs[inl_operands_mapped_def, inl_decode_operand_member] >>
         qexists_tac `v` >> simp[]) >>
      `MIN (off + u) (off + p) = off + MIN u p /\
       MAX (off + u) (off + p) = off + MAX u p` by simp[MIN_DEF, MAX_DEF] >>
      `MIN u p <= MAX u p /\ MAX u p <= m` by fs[MIN_DEF, MAX_DEF] >>
      `~writes_between ys (ren v) (off + MIN u p) (off + MAX u p)` by metis_tac[] >>
        qexistsl_tac [`off + j`, `off + u`] >> asm_rewrite_tac[] >> simp[]) >>
      rename1 `d < MIN k p` >>
  `d < k /\ d < p /\ d <= m /\ SUC d <= p` by (fs[MIN_DEF] >> decide_tac) >>
  `(EL (off + d) ys).inst_opcode = (EL d xs).inst_opcode /\
    inl_operands_mapped ren (EL d xs) (EL (off + d) ys) /\
    (EL (off + d) ys).inst_outputs = MAP ren (EL d xs).inst_outputs` by metis_tac[] >>
  `MEM (ren v) (EL (off + d) ys).inst_outputs` by (simp[MEM_MAP] >> metis_tac[]) >>
  `~writes_between ys (ren v) (SUC (off + d)) (off + p)` by
    (`SUC (off + d) = off + SUC d` by decide_tac >> metis_tac[]) >>
      simp[MIN_DEF] >> rpt strip_tac >>
      `(EL (d + off) ys).inst_operands = MAP (inl_map_operand ren) (EL d xs).inst_operands` by
        fs[inl_operands_mapped_def] >>
      qpat_x_assum `MEM (Var w') (EL (d + off) ys).inst_operands` mp_tac >>
      asm_simp_tac (srw_ss()) [inl_decode_operand_member] >> metis_tac[]) >>
  metis_tac[]
QED

Triviality inl_decode_renamed_window:
  read_window_anchored xs k m /\ INJ ren UNIV UNIV /\ off + m < LENGTH ys /\
  (!i. i <= m ==>
    (EL (off + i) ys).inst_outputs = MAP ren (EL i xs).inst_outputs /\
    ((pure_decode_opcode (EL i xs).inst_opcode \/
      MEM (EL i xs).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
     (EL (off + i) ys).inst_opcode = (EL i xs).inst_opcode /\
     inl_operands_mapped ren (EL i xs) (EL (off + i) ys))) ==>
  read_window_anchored ys (off + k) (off + m)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `read_window_anchored _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
  `k <= m` by decide_tac >>
  `(EL (off + k) ys).inst_opcode = (EL k xs).inst_opcode /\
    (EL (off + m) ys).inst_opcode = ASSERT` by
    (qpat_assum `!i. i <= m ==> _` (fn th =>
       mp_tac (Q.SPEC `k` th) >> mp_tac (Q.SPEC `m` th)) >> fs[MEM] >> metis_tac[]) >>
  simp[read_window_anchored_def] >> conj_tac >- fs[MEM] >>
  gen_tac >> strip_tac >>
  qabbrev_tac `q = p - off` >>
  `p = off + q /\ k < q /\ q <= m` by (fs[Abbr `q`] >> decide_tac) >>
  qpat_x_assum `p = off + q` SUBST_ALL_TAC >>
  qpat_assum `!p. k < p /\ p <= m ==> _` (drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `(EL (off + q) ys).inst_opcode = (EL q xs).inst_opcode /\
    (EL (off + q) ys).inst_operands = MAP (inl_map_operand ren) (EL q xs).inst_operands` by
    (qpat_assum `!i. i <= m ==> _` (qspec_then `q` mp_tac) >>
     simp[inl_operands_mapped_def, MEM] >> metis_tac[]) >>
  asm_rewrite_tac[] >> simp[inl_decode_operand_member, PULL_EXISTS] >>
  rpt strip_tac >>
  rename1 `MEM (Var v) (EL q xs).inst_operands` >>
  qpat_assum `!v. MEM (Var v) (EL q xs).inst_operands ==> _`
    (drule_then (DISJ_CASES_THEN strip_assume_tac))
  >- (disj1_tac >> qexists_tac `off + i` >>
      `i <= m` by decide_tac >>
      `(EL (off + i) ys).inst_outputs = MAP ren (EL i xs).inst_outputs` by
        (qpat_assum `!i. i <= m ==> _` (qspec_then `i` mp_tac) >> simp[]) >>
      simp[MEM_MAP] >> metis_tac[]) >>
  disj2_tac >>
  `anchored_before ys (off + k) (off + q) (ren v)` by
    (mp_tac (Q.INST [`xs` |-> `xs`, `ys` |-> `ys`, `m` |-> `m`,
       `off` |-> `off`, `ren` |-> `ren`] inl_decode_mapped_anchors) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`k`, `q`, `v`] mp_tac) >> fs[MEM]) >>
  fs[]
QED

Triviality inl_decode_renamed_slice:
  k + n <= LENGTH xs /\ off + k + n <= LENGTH ys /\
  (!i. k <= i /\ i < k + n ==>
    (EL (off + i) ys).inst_opcode = (EL i xs).inst_opcode /\
    inl_operands_mapped ren (EL i xs) (EL (off + i) ys) /\
    (EL (off + i) ys).inst_outputs = MAP ren (EL i xs).inst_outputs) /\
  INJ ren UNIV UNIV /\ s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) /\
  pure_decode_run (TAKE n (DROP k xs)) s ==>
  pure_decode_run (TAKE n (DROP (off + k) ys)) t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  irule inl_decode_renamed_run >> simp[] >>
  qexistsl_tac [`ren`, `s`, `TAKE n (DROP k xs)`] >>
  simp[LIST_REL_EL_EQN, LENGTH_TAKE_EQ, MIN_DEF] >>
  qx_gen_tac `x` >> strip_tac >>
  `k <= k + x /\ k + x < k + n` by decide_tac >>
  qpat_assum `!i. k <= i /\ i < k + n ==> _` (drule_all_then strip_assume_tac) >>
  `x + (k + off) < LENGTH ys /\ x + k < LENGTH xs /\
    x + (k + off) = off + (k + x) /\ x + k = k + x` by decide_tac >>
  asm_simp_tac bool_ss [EL_TAKE, EL_DROP]
QED

Triviality inl_decode_mapped_read_step:
  MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
  j.inst_opcode = i.inst_opcode /\ j.inst_outputs = MAP ren i.inst_outputs /\
  inl_operands_mapped ren i j /\
  s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) /\
  step_inst_base i s = OK s' ==>
  ?t'. step_inst_base j t = OK t'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule_all inl_decode_operand_values >> strip_tac >>
  `LENGTH j.inst_outputs = LENGTH i.inst_outputs` by simp[] >>
  mp_tac (Q.INST [`i'` |-> `j`, `u` |-> `s`, `u1` |-> `s'`]
    readWindowTransportTheory.decode_window_step_operand_values) >>
  impl_tac
  >- (conj_tac >- metis_tac[listTheory.MEM] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem inl_decode_renamed_read:
  read_window_anchored bb.bb_instructions k m /\
  t.vs_inst_idx = off + k /\ off + m < LENGTH tb.bb_instructions /\
  (!i. i <= m ==>
    (EL (off + i) tb.bb_instructions).inst_outputs =
      MAP ren (EL i bb.bb_instructions).inst_outputs /\
    ((pure_decode_opcode (EL i bb.bb_instructions).inst_opcode \/
      MEM (EL i bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==>
     (EL (off + i) tb.bb_instructions).inst_opcode = (EL i bb.bb_instructions).inst_opcode /\
     inl_operands_mapped ren (EL i bb.bb_instructions) (EL (off + i) tb.bb_instructions))) /\
  INJ ren UNIV UNIV /\ s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) /\
  step_inst_base (EL k bb.bb_instructions) s = OK s' /\
  (EL k bb.bb_instructions).inst_outputs = [out] /\
  (!v. pure_decode_run (TAKE (m - k) (DROP (SUC k) bb.bb_instructions))
          (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  decode_abort_prefix_at tb t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_decode_renamed_window >> strip_tac >>
  qpat_assum `read_window_anchored bb.bb_instructions k m`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
  qpat_assum `read_window_anchored tb.bb_instructions (off + k) (off + m)`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
  `off + k < LENGTH tb.bb_instructions /\ k <= m` by
    metis_tac[LESS_TRANS, LESS_IMP_LESS_OR_EQ] >>
  qabbrev_tac `i = EL k bb.bb_instructions` >>
  qabbrev_tac `j = EL (off + k) tb.bb_instructions` >>
  `j.inst_opcode = i.inst_opcode /\ inl_operands_mapped ren i j /\
    j.inst_outputs = [ren out]` by
    (qpat_assum `!i. i <= m ==> _` (qspec_then `k` mp_tac) >>
     fs[Abbr `i`, Abbr `j`, MEM] >> metis_tac[]) >>
  `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by simp[Abbr `i`] >>
  `?t'. step_inst_base j t = OK t'` by
    (irule inl_decode_mapped_read_step >> qexistsl_tac [`i`, `ren`, `s`, `s'`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `?x. s' = update_var out x s` by
    (irule decodeAbortDefsTheory.decode_read_step_result >> qexists_tac `i` >> fs[Abbr `i`]) >>
  `?y. t' = update_var (ren out) y t` by
    (irule decodeAbortDefsTheory.decode_read_step_result >> qexists_tac `j` >> fs[Abbr `j`]) >>
  qpat_x_assum `s' = _` SUBST_ALL_TAC >>
  qpat_x_assum `t' = _` SUBST_ALL_TAC >>
  `MEM (EL (off + k) tb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    metis_tac[markerTheory.Abbrev_def] >>
  asm_rewrite_tac[decode_abort_prefix_at_def] >>
  qexistsl_tac [`off + m`, `update_var (ren out) y t`, `ren out`] >>
  qpat_x_assum `Abbrev (j = _)` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_rewrite_tac[] >>
  gen_tac >>
  `SUC (off + k) = off + SUC k /\ off + m - (off + k) = m - k` by (pure_rewrite_tac[SUB_PLUS, ADD_SUB2, ADD_CLAUSES] >> simp[]) >>
  asm_rewrite_tac[] >>
  `(m - k) + k = m` by metis_tac[SUB_ADD] >>
  `k + (m - k) = m` by metis_tac[ADD_COMM] >>
  `SUC k + (m - k) = SUC m /\ off + SUC k + (m - k) = SUC (off + m)` by
    (pure_rewrite_tac[GSYM ADD_ASSOC, ADD_CLAUSES] >> asm_rewrite_tac[]) >>
  irule inl_decode_renamed_slice >>
  conj_tac >- (asm_rewrite_tac[] >> simp[LESS_EQ]) >>
  qexistsl_tac [`ren`, `update_var out v (update_var out x s) with vs_inst_idx := SUC s.vs_inst_idx`,
               `bb.bb_instructions`] >>
  asm_rewrite_tac[] >>
  simp[update_var_def, lookup_var_def, FLOOKUP_UPDATE, INJ_DEF, LESS_EQ] >>
  conj_tac
  >- (fs[lookup_var_def, INJ_DEF] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `SUC k <= q` >>
  `k < q /\ q <= m` by simp[LESS_EQ] >>
  qpat_assum `!i. k < i /\ i <= m ==> _` (qspec_then `q` mp_tac) >>
  qpat_assum `!i. i <= m ==> _` (qspec_then `q` mp_tac) >>
  simp[inl_operands_mapped_def] >> metis_tac[]
QED

(* An INVOKE endpoint is represented at the instruction that actually halts
   or aborts, since finite_step_invoke_exit propagates the result unchanged. *)
Overload decode_window_opcode[local] =
  ``\op. pure_decode_opcode op \/ MEM op [MLOAD; ILOAD; SHA3; ASSERT]``

Triviality inl_decode_pure_prefix:
  !xs s. pure_decode_run xs s ==>
  ?m. m < LENGTH xs /\
      (!i. i <= m ==> pure_decode_opcode (EL i xs).inst_opcode \/
                      (EL i xs).inst_opcode = ASSERT) /\
      pure_decode_run (TAKE (SUC m) xs) s
Proof
  rpt strip_tac >> drule pure_decode_run_first_fault_prefix >> strip_tac >>
  qexists_tac `i` >> simp[] >> gen_tac >> strip_tac >>
  rename1 `j <= i` >> Cases_on `j = i`
  >- gvs[decode_fault_at_def] >>
  `j < i` by decide_tac >> metis_tac[]
QED

Triviality inl_decode_prefix_witness:
  decode_abort_prefix_at bb s ==>
  ?m. s.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (!i. s.vs_inst_idx <= i /\ i <= m ==>
           decode_window_opcode (EL i bb.bb_instructions).inst_opcode) /\
      (if MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
       then
         ?s' out. read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
           step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK s' /\
           (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
           !v. pure_decode_run
                 (TAKE (m - s.vs_inst_idx)
                    (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
                 (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
       else
         pure_decode_run (TAKE (SUC m - s.vs_inst_idx)
                            (DROP s.vs_inst_idx bb.bb_instructions)) s)
Proof
  Cases_on `s.vs_inst_idx < LENGTH bb.bb_instructions /\
            MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` >>
  asm_rewrite_tac[decode_abort_prefix_at_def] >> disch_then strip_assume_tac
  >- (qexists_tac `m` >>
      qpat_assum `read_window_anchored _ _ _`
        (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [read_window_anchored_def]) >>
      `s.vs_inst_idx <= m` by decide_tac >> asm_rewrite_tac[] >>
      conj_tac
      >- (rpt strip_tac >> Cases_on `i = s.vs_inst_idx` >> gvs[MEM] >>
          `s.vs_inst_idx < i` by decide_tac >> metis_tac[]) >>
      metis_tac[]) >>
  drule inl_decode_pure_prefix >> strip_tac >>
  qabbrev_tac `m' = s.vs_inst_idx + m` >>
  `s.vs_inst_idx <= m' /\ m' < LENGTH bb.bb_instructions /\
    SUC m' - s.vs_inst_idx = SUC m` by
    (fs[Abbr `m'`] >> decide_tac) >>
  `~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    metis_tac[LESS_EQ_LESS_TRANS] >>
  qexists_tac `m'` >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qabbrev_tac `j = i - s.vs_inst_idx` >>
  `j <= m /\ i = j + s.vs_inst_idx` by (fs[Abbr `j`, Abbr `m'`] >> decide_tac) >>
  `EL j (DROP s.vs_inst_idx bb.bb_instructions) = EL i bb.bb_instructions` by
    (pure_asm_rewrite_tac[] >> irule EL_DROP >> decide_tac) >>
  qpat_assum `!i. i <= m ==> _` (drule_then assume_tac) >>
  qpat_x_assum `EL j (DROP _ _) = _` (fn th => RULE_ASSUM_TAC (ONCE_REWRITE_RULE [th])) >>
  simp[MEM] >> metis_tac[]
QED

Triviality inl_decode_renamed_prefix:
  s.vs_inst_idx = t.vs_inst_idx /\ s.vs_inst_idx <= m /\
  m < LENGTH bb.bb_instructions /\ m < LENGTH tb.bb_instructions /\
  (!i. i <= m ==>
    (EL i tb.bb_instructions).inst_outputs = MAP ren (EL i bb.bb_instructions).inst_outputs /\
    (decode_window_opcode (EL i bb.bb_instructions).inst_opcode ==>
     (EL i tb.bb_instructions).inst_opcode = (EL i bb.bb_instructions).inst_opcode /\
     inl_operands_mapped ren (EL i bb.bb_instructions) (EL i tb.bb_instructions))) /\
  (!i. s.vs_inst_idx <= i /\ i <= m ==>
       decode_window_opcode (EL i bb.bb_instructions).inst_opcode) /\
  INJ ren UNIV UNIV /\ s.vs_labels = t.vs_labels /\
  (!v x. lookup_var v s = SOME x ==> lookup_var (ren v) t = SOME x) /\
  (if MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]
   then
      ?s' out. read_window_anchored bb.bb_instructions s.vs_inst_idx m /\
        step_inst_base (EL s.vs_inst_idx bb.bb_instructions) s = OK s' /\
        (EL s.vs_inst_idx bb.bb_instructions).inst_outputs = [out] /\
        !v. pure_decode_run (TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))
                (update_var out v s' with vs_inst_idx := SUC s.vs_inst_idx)
   else pure_decode_run (TAKE (SUC m - s.vs_inst_idx)
                           (DROP s.vs_inst_idx bb.bb_instructions)) s) ==>
  decode_abort_prefix_at tb t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
      irule inl_decode_renamed_read >>
      qexistsl_tac [`bb`, `s.vs_inst_idx`, `m`, `0`, `out`, `ren`, `s`, `s'`] >>
      asm_simp_tac bool_ss [ADD_CLAUSES] >> rpt strip_tac >> metis_tac[]) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
  `(EL t.vs_inst_idx tb.bb_instructions).inst_opcode =
    (EL s.vs_inst_idx bb.bb_instructions).inst_opcode` by metis_tac[LESS_EQ_REFL] >>
  `~MEM (EL t.vs_inst_idx tb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by
    metis_tac[] >>
  asm_rewrite_tac[decode_abort_prefix_at_def] >>
  qabbrev_tac `n = SUC m - s.vs_inst_idx` >>
  `s.vs_inst_idx + n = SUC m /\ t.vs_inst_idx + n <= LENGTH tb.bb_instructions` by
    (fs[Abbr `n`] >> decide_tac) >>
  `pure_decode_run (TAKE n (DROP t.vs_inst_idx tb.bb_instructions)) t` by
    (mp_tac (Q.INST [`off` |-> `0`, `k` |-> `s.vs_inst_idx`, `n` |-> `n`,
       `xs` |-> `bb.bb_instructions`, `ys` |-> `tb.bb_instructions`,
       `s` |-> `s`, `t` |-> `t`, `ren` |-> `ren`] inl_decode_renamed_slice) >>
     simp_tac bool_ss [ADD_CLAUSES] >>
     impl_tac >- (rpt conj_tac
       >- decide_tac
       >- decide_tac
       >- (rpt strip_tac >> `i <= m` by decide_tac >> metis_tac[])
       >- first_assum ACCEPT_TAC
       >- first_assum ACCEPT_TAC
       >- first_assum ACCEPT_TAC >>
       fs[Abbr `n`]) >>
     asm_rewrite_tac[]) >>
  metis_tac[decodeAbortDefsTheory.pure_decode_take_prefix]
QED

Theorem inl_site_decode_renamed_cut_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  b <= f.if_state.vs_inst_idx /\ d <= a.ia_state.vs_inst_idx /\
  u.vs_inst_idx = f.if_state.vs_inst_idx - b /\
  t.vs_inst_idx = a.ia_state.vs_inst_idx - d /\ u.vs_inst_idx = t.vs_inst_idx /\
  u.vs_labels = t.vs_labels /\
  (!v x. lookup_var v u = SOME x ==> lookup_var (f.if_var v) t = SOME x) /\
  decode_abort_prefix_at (bb with bb_instructions := DROP b bb.bb_instructions) u ==>
  ?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
       decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions) t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `sb = bb with bb_instructions := DROP b bb.bb_instructions` >>
  drule inl_decode_prefix_witness >>
  disch_then (qx_choose_then `m` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `f.if_state.vs_inst_idx <= b + m /\ b + m < LENGTH bb.bb_instructions` by
    (fs[Abbr `sb`] >> decide_tac) >>
  `!k. f.if_state.vs_inst_idx <= k /\ k <= b + m ==>
      decode_window_opcode (EL k bb.bb_instructions).inst_opcode` by
    (rpt strip_tac >>
     qabbrev_tac `i = k - b` >>
     `i + b = k /\ u.vs_inst_idx <= i /\ i <= m` by (fs[Abbr `i`] >> decide_tac) >>
     `EL i sb.bb_instructions = EL k bb.bb_instructions` by
       (fs[Abbr `sb`, EL_DROP]) >>
     metis_tac[]) >>
  mp_tac (Q.INST [`m` |-> `b + m`] (SPEC_ALL inl_site_decode_window_layout_at)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`tb`, `cut`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `d + cut = b` by decide_tac >>
  qexists_tac `tb` >> asm_rewrite_tac[] >>
  qabbrev_tac `tt = tb with bb_instructions := DROP d tb.bb_instructions` >>
  `!i. i <= m ==> i < LENGTH tt.bb_instructions /\
     EL i sb.bb_instructions = EL (i + b) bb.bb_instructions /\
     EL i tt.bb_instructions = EL ((i + b) - cut) tb.bb_instructions` by
    (gen_tac >> disch_tac >>
     `cut <= i + b /\ i + b <= b + m` by decide_tac >>
     qpat_assum `!k. cut <= k /\ k <= b + m ==> _`
       (qspec_then `i + b` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     `i + d = i + b - cut /\ i + b < LENGTH bb.bb_instructions` by decide_tac >>
     simp[Abbr `sb`, Abbr `tt`, EL_DROP] >> decide_tac) >>
  `m < LENGTH tt.bb_instructions` by metis_tac[LESS_EQ_REFL] >>
  irule inl_decode_renamed_prefix >> asm_rewrite_tac[] >>
  qexistsl_tac [`sb`, `m`, `f.if_var`, `u`] >> asm_rewrite_tac[] >>
  rpt strip_tac >>
  qpat_assum `!i. i <= m ==> i < LENGTH tt.bb_instructions /\ _`
    (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `cut <= i + b /\ i + b <= b + m` by decide_tac >>
  qpat_assum `!k. cut <= k /\ k <= b + m ==> _`
    (qspec_then `i + b` mp_tac) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Theorem inl_site_decode_renamed_cut:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
  b <= f.if_state.vs_inst_idx /\ d <= a.ia_state.vs_inst_idx /\
  u.vs_inst_idx = f.if_state.vs_inst_idx - b /\
  t.vs_inst_idx = a.ia_state.vs_inst_idx - d /\ u.vs_inst_idx = t.vs_inst_idx /\
  u.vs_labels = t.vs_labels /\
  (!v x. lookup_var v u = SOME x ==> lookup_var (f.if_var v) t = SOME x) /\
  decode_abort_prefix_at (bb with bb_instructions := DROP b bb.bb_instructions) u ==>
  ?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
       decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions) t
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_decode_renamed_cut_at))
QED

Theorem inl_decode_reloc_apply:
  decode_prefix_reloc_ok G tn fn s /\ u.vs_inst_idx = s.vs_inst_idx /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!v b sz. FLOOKUP G v = SOME (b, sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b, sz) /\ FLOOKUP G v = SOME (b, sz) /\
              0 < sz ==> reloc u = reloc v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v u = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v u)) /\
  u.vs_labels = s.vs_labels /\ u.vs_call_ctx = s.vs_call_ctx /\
  u.vs_returndata = s.vs_returndata /\ u.vs_code = s.vs_code /\
  u.vs_data_section = s.vs_data_section ==>
  decode_abort_prefix_at bb u
Proof
  simp_tac bool_ss [decode_prefix_reloc_ok_def, decode_abort_prefix_at_def,
                    optionTheory.SOME_11] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?bb'. _` (qx_choose_then `bb'` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `bb' = bb` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  qpat_x_assum `!reloc t. _` (qspecl_then [`reloc`, `u`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[]
QED

Triviality inl_decode_reloc_cut:
  cut_safe_decode_stop G tn fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ c <= s.vs_inst_idx /\
  (c = 0 \/ (EL (PRE c) bb.bb_instructions).inst_opcode = INVOKE) /\
  (!v b sz. FLOOKUP G v = SOME (b, sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP G u = SOME (b, sz) /\ FLOOKUP G v = SOME (b, sz) /\
              0 < sz ==> reloc u = reloc v) /\
  (!v. ~retpc_var fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v u = OPTION_MAP (reloc_var_val G reloc v) (lookup_var v s)) /\
  (!v. ~retpc_var fn v /\ IS_SOME (lookup_var v s) ==> IS_SOME (lookup_var v u)) /\
  u.vs_labels = s.vs_labels /\ u.vs_call_ctx = s.vs_call_ctx /\
  u.vs_returndata = s.vs_returndata /\ u.vs_code = s.vs_code /\
  u.vs_data_section = s.vs_data_section ==>
  decode_abort_prefix_at (bb with bb_instructions := DROP c bb.bb_instructions)
    (u with vs_inst_idx := s.vs_inst_idx - c)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `c = 0`
  >- (gvs[cut_safe_decode_stop_def, decode_stop_def] >>
      irule inl_decode_reloc_apply >>
      qexistsl_tac [`G`, `fn`, `reloc`, `s`, `tn`] >>
      fs[lookup_var_def]) >>
  `PRE c < s.vs_inst_idx /\ PRE c + 1 = c` by decide_tac >>
  qabbrev_tac `sb = bb with bb_instructions := DROP c bb.bb_instructions` >>
  qabbrev_tac `src = s with vs_inst_idx := s.vs_inst_idx - c` >>
  qabbrev_tac `srcfn = fn with fn_blocks := sb :: fn.fn_blocks` >>
  `decode_prefix_reloc_ok G tn srcfn src` by
    (qpat_assum `cut_safe_decode_stop _ _ _ _`
      (mp_tac o CONJUNCT2 o REWRITE_RULE [cut_safe_decode_stop_def]) >>
     disch_then (qspecl_then [`bb`, `PRE c`] mp_tac) >>
     fs[Abbr `srcfn`, Abbr `sb`, Abbr `src`]) >>
  `lookup_block src.vs_current_bb srcfn.fn_blocks = SOME sb` by
    (drule lookup_block_label >>
     simp[Abbr `srcfn`, Abbr `src`, Abbr `sb`, lookup_block_def, FIND_thm]) >>
  `!v. retpc_var fn v ==> retpc_var srcfn v` by
    (simp[retpc_var_def] >> rpt strip_tac >>
     drule copy_phi_var_mono >> disch_then irule >>
     simp[Abbr `srcfn`, fn_insts_def, fn_insts_blocks_def]) >>
  irule inl_decode_reloc_apply >>
  qexistsl_tac [`G`, `srcfn`, `reloc`, `src`, `tn`] >>
  fs[Abbr `src`, lookup_var_def] >> metis_tac[]
QED

Triviality inl_site_decode_cut_source_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  in_decode_abort_prefix f.if_fn f.if_state /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  d <= a.ia_state.vs_inst_idx /\
  (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) ==>
  ?bb b. lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
    INJ f.if_var UNIV UNIV /\
    b <= f.if_state.vs_inst_idx /\
    f.if_state.vs_inst_idx - b = a.ia_state.vs_inst_idx - d /\
    (b = 0 \/ (EL (PRE b) bb.bb_instructions).inst_opcode = INVOKE)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `in_decode_abort_prefix _ _`
    (strip_assume_tac o REWRITE_RULE [in_decode_abort_prefix_def]) >>
  drule inl_decode_prefix_witness >>
  disch_then (qx_choose_then `m` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all inl_site_decode_window_layout_at >>
  disch_then (qx_choosel_then [`tb'`, `cut`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `tb' = tb` by metis_tac[optionTheory.SOME_11] >>
  pop_assum SUBST_ALL_TAC >>
  qexistsl_tac [`bb`, `cut + d`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- decide_tac
  >- decide_tac >>
  Cases_on `d = 0` >- fs[] >>
  `cut <= PRE (cut + d) /\ PRE (cut + d) <= m /\ PRE (cut + d) - cut = PRE d` by
    decide_tac >>
  metis_tac[]
QED

Theorem inl_site_decode_stop_replay_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  d <= a.ia_state.vs_inst_idx /\
  (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) /\
  t.vs_inst_idx = a.ia_state.vs_inst_idx - d /\
  u.vs_labels = t.vs_labels /\
  (!v x. lookup_var v u = SOME x ==> lookup_var (f.if_var v) t = SOME x) /\
  (!v b sz. FLOOKUP f.if_prov v = SOME (b, sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP f.if_prov u = SOME (b, sz) /\
              FLOOKUP f.if_prov v = SOME (b, sz) /\ 0 < sz ==> reloc u = reloc v) /\
  (!v. ~retpc_var f.if_fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v u = OPTION_MAP (reloc_var_val f.if_prov reloc v)
                                   (lookup_var v f.if_state)) /\
  (!v. ~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state) ==>
       IS_SOME (lookup_var v u)) /\
  u.vs_labels = f.if_state.vs_labels /\ u.vs_call_ctx = f.if_state.vs_call_ctx /\
  u.vs_returndata = f.if_state.vs_returndata /\ u.vs_code = f.if_state.vs_code /\
  u.vs_data_section = f.if_state.vs_data_section ==>
  decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions) t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `in_decode_abort_prefix f.if_fn f.if_state` by
    fs[cut_safe_decode_stop_def, decode_stop_def] >>
  drule_all inl_site_decode_cut_source_at >>
  disch_then (qx_choosel_then [`bb`, `b`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  mp_tac (Q.INST [`c` |-> `b`, `G` |-> `f.if_prov`, `fn` |-> `f.if_fn`,
                  `s` |-> `f.if_state`] inl_decode_reloc_cut) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_tac >>
  mp_tac (Q.INST [`u` |-> `u with vs_inst_idx := f.if_state.vs_inst_idx - b`]
    (SPEC_ALL inl_site_decode_renamed_cut_at)) >>
  impl_tac >- (fs[lookup_var_def] >> metis_tac[]) >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem inl_site_decode_stop_replay:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  d <= a.ia_state.vs_inst_idx /\
  (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) /\
  t.vs_inst_idx = a.ia_state.vs_inst_idx - d /\
  u.vs_labels = t.vs_labels /\
  (!v x. lookup_var v u = SOME x ==> lookup_var (f.if_var v) t = SOME x) /\
  (!v b sz. FLOOKUP f.if_prov v = SOME (b, sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP f.if_prov u = SOME (b, sz) /\
              FLOOKUP f.if_prov v = SOME (b, sz) /\ 0 < sz ==> reloc u = reloc v) /\
  (!v. ~retpc_var f.if_fn v /\ op_taint tn (Var v) = {} ==>
       lookup_var v u = OPTION_MAP (reloc_var_val f.if_prov reloc v)
                                   (lookup_var v f.if_state)) /\
  (!v. ~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state) ==>
       IS_SOME (lookup_var v u)) /\
  u.vs_labels = f.if_state.vs_labels /\ u.vs_call_ctx = f.if_state.vs_call_ctx /\
  u.vs_returndata = f.if_state.vs_returndata /\ u.vs_code = f.if_state.vs_code /\
  u.vs_data_section = f.if_state.vs_data_section ==>
  decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions) t
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_decode_stop_replay_at))
QED

Theorem inl_site_decode_stop_from_values_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  d <= a.ia_state.vs_inst_idx /\
  (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) /\
  t.vs_inst_idx = a.ia_state.vs_inst_idx - d /\
  t.vs_labels = f.if_state.vs_labels /\
  (!v b sz. FLOOKUP f.if_prov v = SOME (b, sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP f.if_prov u = SOME (b, sz) /\
              FLOOKUP f.if_prov v = SOME (b, sz) /\ 0 < sz ==> reloc u = reloc v) /\
  (!v x. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x ==>
     IS_SOME (lookup_var (f.if_var v) t) /\
     (op_taint tn (Var v) = {} ==>
      lookup_var (f.if_var v) t = SOME (reloc_var_val f.if_prov reloc v x))) ==>
  decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions) t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `dom = {v | v IN FDOM f.if_state.vs_vars /\ ~retpc_var f.if_fn v}` >>
  `FINITE dom` by
    (irule SUBSET_FINITE >> qexists_tac `FDOM f.if_state.vs_vars` >>
     simp[Abbr `dom`, SUBSET_DEF]) >>
  qabbrev_tac `u = f.if_state with vs_vars :=
    FUN_FMAP (\v. THE (lookup_var (f.if_var v) t)) dom` >>
  `!v. v IN dom <=> IS_SOME (lookup_var v f.if_state) /\ ~retpc_var f.if_fn v` by
    simp[Abbr `dom`, lookup_var_def, TO_FLOOKUP, optionTheory.IS_SOME_EQ_NOT_NONE] >>
  `!v. lookup_var v u =
        if v IN dom then lookup_var (f.if_var v) t else NONE` by
    (gen_tac >> Cases_on `v IN dom` >>
     simp[Abbr `u`, lookup_var_def, FLOOKUP_FUN_FMAP] >>
     `IS_SOME (lookup_var (f.if_var v) t)` by
       (qpat_assum `!v. v IN dom <=> _` (qspec_then `v` mp_tac) >>
        pure_asm_rewrite_tac[] >> rewrite_tac[optionTheory.IS_SOME_EXISTS] >>
        disch_then (CONJUNCTS_THEN2 (qx_choose_then `x` assume_tac) assume_tac) >>
        qpat_assum `!v x. ~retpc_var _ v /\ _ ==> _`
          (qspecl_then [`v`, `x`] mp_tac) >>
        impl_tac >- asm_rewrite_tac[] >>
        disch_then (ACCEPT_TAC o REWRITE_RULE [optionTheory.IS_SOME_EXISTS] o CONJUNCT1)) >>
     Cases_on `lookup_var (f.if_var v) t` >> fs[lookup_var_def]) >>
  `u.vs_labels = t.vs_labels /\ u.vs_labels = f.if_state.vs_labels /\
   u.vs_call_ctx = f.if_state.vs_call_ctx /\
   u.vs_returndata = f.if_state.vs_returndata /\ u.vs_code = f.if_state.vs_code /\
   u.vs_data_section = f.if_state.vs_data_section` by simp[Abbr `u`] >>
  mp_tac (Q.INST [`u` |-> `u`] (SPEC_ALL inl_site_decode_stop_replay_at)) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac
    >- (rpt gen_tac >> Cases_on `v IN dom` >> simp[])
    >- (gen_tac >> strip_tac >>
        Cases_on `lookup_var v f.if_state` >> simp[] >> metis_tac[]) >>
    gen_tac >> strip_tac >>
    `v IN dom` by simp[] >>
    Cases_on `lookup_var v f.if_state` >> fs[] >> metis_tac[]) >>
  simp[]
QED

Theorem inl_site_decode_stop_from_values:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
  d <= a.ia_state.vs_inst_idx /\
  (d = 0 \/ (EL (PRE d) tb.bb_instructions).inst_opcode = INVOKE) /\
  t.vs_inst_idx = a.ia_state.vs_inst_idx - d /\
  t.vs_labels = f.if_state.vs_labels /\
  (!v b sz. FLOOKUP f.if_prov v = SOME (b, sz) ==>
     (reloc v = b \/ reloc v + sz < dimword (:256)) /\
     (b + sz < 2 ** 254 ==> reloc v + sz < 2 ** 254)) /\
  (!u v b sz. FLOOKUP f.if_prov u = SOME (b, sz) /\
              FLOOKUP f.if_prov v = SOME (b, sz) /\ 0 < sz ==> reloc u = reloc v) /\
  (!v x. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x ==>
     IS_SOME (lookup_var (f.if_var v) t) /\
     (op_taint tn (Var v) = {} ==>
      lookup_var (f.if_var v) t = SOME (reloc_var_val f.if_prov reloc v x))) ==>
  decode_abort_prefix_at (tb with bb_instructions := DROP d tb.bb_instructions) t
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_decode_stop_from_values_at))
QED

Overload decode_site_base[local] =
  ``\sites dyn h b z. case h of
       SOME id => FST (SND (THE (FLOOKUP sites id)))
     | NONE => case FLOOKUP dyn (b,z) of SOME c => c | NONE => b``

Definition inl_decode_forward_room_def:
  inl_decode_forward_room sites dyn f t <=>
    (!v x id b c z. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
      FLOOKUP f.if_prov v = SOME (b,z) /\ FLOOKUP f.if_occ v = SOME id /\
      FLOOKUP sites id = SOME (b,c,z) ==> inl_decode_span_room b c z) /\
    (!v x b c z. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
      FLOOKUP f.if_prov v = SOME (b,z) /\ FLOOKUP f.if_occ v = NONE /\
      FLOOKUP dyn (b,z) = SOME c ==> inl_decode_span_room b c z) /\
    !v x b. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
      FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = SOME (b,0) ==>
      ?c. lookup_var (f.if_var v) t = SOME (x + n2w c - n2w b) /\
        inl_decode_span_room b c 0
End

Triviality inl_decode_forward_room_from_headroom:
  inl_vars_agree sites dyn f t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254) /\
  (ctx_has_dalloca C ==> w2n t.vs_fmp < 2 ** 254) ==>
  inl_decode_forward_room sites dyn f t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp_tac bool_ss [inl_decode_forward_room_def] >>
  conj_tac >- metis_tac[inl_decode_span_room_small] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `dyn_floor C vs <= b /\ b+z <= w2n f.if_state.vs_fmp /\
       c+z <= w2n t.vs_fmp` by (fs[inl_dynamic_geometry_def] >> metis_tac[]) >>
      `ctx_has_dalloca C` by
        (qspec_then `f.if_state.vs_fmp` assume_tac w2n_lt >>
         Cases_on `ctx_has_dalloca C` >> fs[dyn_floor_def] >> decide_tac) >>
      `w2n t.vs_fmp < 2 ** 254` by simp[] >>
      irule inl_decode_span_room_small >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  `dyn_floor C vs <= b /\ b < dimword (:256)` by
    (qpat_assum `occurrence_env_ok _ _ _ _ _`
       (qspecl_then [`v`, `b`, `0`] mp_tac o CONJUNCT1 o REWRITE_RULE [occurrence_env_ok_def]) >>
     simp[]) >>
  `ctx_has_dalloca C` by (Cases_on `ctx_has_dalloca C` >> fs[dyn_floor_def] >> decide_tac) >>
  `?y c. lookup_var (f.if_var v) t = SOME y /\ c <= w2n t.vs_fmp /\
    y = x + n2w c - n2w b` by
    (fs[inl_vars_agree_def, inl_value_agree_bounded_def] >> metis_tac[]) >>
  `w2n t.vs_fmp < 2 ** 254` by simp[] >>
  qexists_tac `c` >> simp[] >>
  irule inl_decode_span_room_small >> fs[] >> decide_tac
QED

Theorem inl_decode_forward_room_from_seed_margin:
  inl_vars_agree sites dyn f t /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  inl_dynamic_geometry (dyn_floor C vs) dyn f.if_state t /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254) /\
  seed + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
  ncompleted <= 2 ** 64 /\ completed_growth <= ncompleted * 2 ** 64 /\ pending_extend <= 2 ** 128 /\
  w2n t.vs_fmp <= seed + completed_growth + pending_extend ==>
  inl_decode_forward_room sites dyn f t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `w2n t.vs_fmp < 2 ** 254` by
    (mp_tac (Q.INST [`fmp_end` |-> `w2n t.vs_fmp`]
       inl_decoder_room_from_seed_margin) >> asm_rewrite_tac[]) >>
  mp_tac inl_decode_forward_room_from_headroom >> asm_rewrite_tac[]
QED

Theorem inl_decode_forward_room_from_opening:
  inl_scratch_live_values {} saved dyn f t opening_fmp /\
  (!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254) /\
  (!b z c. FLOOKUP saved (b,z) = SOME c ==> c+z <= w2n opening_fmp) /\
  (!b c. FLOOKUP dyn (b,0) <> SOME c) /\
  w2n opening_fmp < 2 ** 254 ==>
  inl_decode_forward_room sites dyn f t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp_tac bool_ss [inl_decode_forward_room_def] >>
  conj_tac >- metis_tac[inl_decode_span_room_small] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `z <> 0` by (strip_tac >> gvs[] >> metis_tac[]) >>
      `FLOOKUP saved (b,z) = SOME c` by
        (qpat_assum `inl_scratch_live_values {} _ _ _ _ _`
          (mp_tac o Q.SPECL [`v`, `x`, `b`, `z`] o
            REWRITE_RULE [inl_scratch_live_values_def]) >> simp[]) >>
      first_x_assum drule >> strip_tac >>
      irule inl_decode_span_room_small >> decide_tac) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `inl_scratch_live_values {} _ _ _ _ _`
    (mp_tac o Q.SPECL [`v`, `x`, `b`, `0`] o REWRITE_RULE [inl_scratch_live_values_def]) >>
  simp[] >> strip_tac >>
  qexists_tac `d` >> simp[] >>
  irule inl_decode_span_room_small >> decide_tac
QED

Triviality inl_decode_forward_value:
  inl_vars_agree sites dyn f t /\ f.if_tvar = tn.t_var /\
  occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
  ld_joint_erasure sites B /\ inl_decode_forward_room sites dyn f t ==>
  !v. ?c. (!b z. ~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state) /\
                 FLOOKUP f.if_prov v = SOME (b,z) ==>
                 (c = b \/ c+z < dimword (:256)) /\
                 (b+z < 2 ** 254 ==> c+z < 2 ** 254) /\
                 (0 < z ==> c = decode_site_base sites dyn (FLOOKUP f.if_occ v) b z)) /\
         (!x. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x ==>
             IS_SOME (lookup_var (f.if_var v) t) /\
             (op_taint tn (Var v) = {} ==>
              lookup_var (f.if_var v) t =
                SOME (reloc_var_val f.if_prov (\_. c) v x)))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> gen_tac >>
  `!x. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x ==>
    ?y. lookup_var (f.if_var v) t = SOME y /\
        inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
          (FLOOKUP f.if_occ v) (FLOOKUP f.if_prov v) (op_taint tn (Var v)) x y` by
    (qpat_assum `inl_vars_agree _ _ _ _` (mp_tac o REWRITE_RULE [inl_vars_agree_def]) >>
     disch_then (qspec_then `v` mp_tac) >> simp[op_taint_def]) >>
  Cases_on `~(~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state))`
  >- (qexists_tac `0` >> fs[optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  `?bound. lookup_var v f.if_state = SOME bound` by fs[optionTheory.IS_SOME_EXISTS] >>
  Cases_on `FLOOKUP f.if_occ v`
  >- (Cases_on `FLOOKUP f.if_prov v`
      >- (qexists_tac `0` >>
          fs[reloc_var_val_def, inl_value_agree_bounded_def, inl_value_agree_def,
             word_agree_except_empty] >> metis_tac[optionTheory.IS_SOME_DEF, word_agree_except_empty]) >>
      rename1 `FLOOKUP f.if_prov v = SOME span` >> PairCases_on `span` >>
      rename1 `FLOOKUP f.if_prov v = SOME (b,z)` >>
      Cases_on `z = 0`
      >- (qpat_assum `inl_decode_forward_room _ _ _ _`
            (qspecl_then [`v`, `bound`, `b`] mp_tac o el 3 o CONJUNCTS o
             REWRITE_RULE [inl_decode_forward_room_def]) >>
          impl_tac >- fs[] >> strip_tac >>
          qexists_tac `c` >>
          fs[inl_decode_span_room_def, reloc_var_val_def]) >>
      Cases_on `FLOOKUP dyn (b,z)`
      >- (qexists_tac `b` >>
          fs[inl_value_agree_bounded_def, inl_value_agree_def] >> metis_tac[]) >>
      rename1 `FLOOKUP dyn (b,z) = SOME c` >>
      `inl_decode_span_room b c z` by (fs[inl_decode_forward_room_def] >> metis_tac[]) >>
      qexists_tac `c` >>
      fs[reloc_var_val_def, inl_value_agree_bounded_def, inl_value_agree_def,
         inl_decode_span_room_def] >>
      metis_tac[optionTheory.IS_SOME_DEF]) >>
  rename1 `FLOOKUP f.if_occ v = SOME id` >>
  `?b z. FLOOKUP B id = SOME (b,z) /\ FLOOKUP f.if_prov v = SOME (b,z)` by
    (fs[occurrence_env_ok_def] >> first_x_assum (drule_then strip_assume_tac) >>
     PairCases_on `site` >> metis_tac[]) >>
  `?c. FLOOKUP sites id = SOME (b,c,z)` by metis_tac[ld_joint_erasure_lookup] >>
  `inl_decode_span_room b c z` by (fs[inl_decode_forward_room_def] >> metis_tac[]) >>
  qexists_tac `c` >>
  fs[reloc_var_val_def, inl_value_agree_bounded_def, inl_value_agree_def,
     ld_value_agree_pointer, inl_decode_span_room_def] >>
  metis_tac[optionTheory.IS_SOME_DEF]
QED

Triviality inl_decode_positive_base:
  occurrence_env_ok (dyn_floor C vs) B owners (H : string |-> num # num) G /\
  ld_joint_erasure sites B /\ ld_joint_geometry sites (X : (num # num) |-> num # num) lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites X) /\
  FLOOKUP G u = SOME (b,z) /\ FLOOKUP G v = SOME (b,z) /\ 0 < z ==>
  decode_site_base sites dyn (FLOOKUP H u) b z =
  decode_site_base sites dyn (FLOOKUP H v) b z
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!w id. FLOOKUP G w = SOME (b,z) /\ FLOOKUP H w = SOME id ==>
       ?c. FLOOKUP sites id = SOME (b,c,z)` by
    (fs[occurrence_env_ok_def] >>
     metis_tac[ld_joint_erasure_lookup, optionTheory.SOME_11]) >>
  `dyn_floor C vs < dimword (:256) ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites X` by
    (Cases_on `ctx_has_dalloca C` >> fs[dyn_floor_def]) >>
  qpat_assum `occurrence_env_ok (dyn_floor C vs) B owners H G`
    (fn env => qpat_assum `ld_joint_geometry sites X lo owners`
      (fn geometry =>
        mp_tac (o1LowerDloadJointCompareTheory.ld_decode_positive_occurrence
          |> (fn th => PART_MATCH (fst o dest_conj o fst o dest_imp) th (concl env))
          |> (fn th => PART_MATCH (fst o dest_conj o snd o dest_conj o fst o dest_imp)
                        th (concl geometry))))) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN strip_assume_tac) >> simp[]
QED

Theorem inl_frame_projected_decode_stop:
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  inl_frame_projection discard f s G H tn.t_var /\ f.if_fn = fn /\
  fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  (!v. v IN discard ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads discard (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  occurrence_env_ok fl B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov /\
  cut_safe_decode_stop f.if_prov
    (tn with t_var := inl_decode_mask_tvar discard s tn.t_var) f.if_fn f.if_state /\
  f.if_tvar = inl_decode_mask_tvar discard s tn.t_var
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_frame_projection _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_frame_projection_def]) >>
  simp[] >> conj_tac
  >- (fs[occurrence_annotation_ok_def, occurrence_env_ok_def, FLOOKUP_DRESTRICT,
         AllCaseEqs()] >> metis_tac[]) >>
  irule inl_cut_safe_decode_stop_project >> simp[] >>
  rpt strip_tac >>
  fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[lookup_block_MEM]
QED

Theorem inl_projected_decode_room_from_headroom:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  vs.vs_allocas = FEMPTY /\ a.ia_state.vs_alloca_next < 2 ** 254 /\
  (ctx_has_dalloca C ==> w2n a.ia_state.vs_fmp < 2 ** 254) ==>
  inl_decode_forward_room sites dyn f a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!id b c z. FLOOKUP sites id = SOME (b,c,z) ==> c+z < 2 ** 254` by
    (PairCases >> rpt gen_tac >> strip_tac >>
     drule_all inl_fit_live_site_frontier_projected >> decide_tac) >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov` by
    (fs[inl_frame_projection_def, occurrence_annotation_ok_def,
        occurrence_env_ok_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `inl_vars_agree sites dyn f a.ia_state` by metis_tac[inl_R_vars_labels] >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
    (SPEC_ALL inl_decode_forward_room_from_headroom)) >>
  impl_tac >- asm_rewrite_tac[] >> simp[]
QED

Triviality inl_site_forward_decode_prefix_room:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  cut_safe_decode_stop f.if_prov tn f.if_fn f.if_state /\
  f.if_tvar = tn.t_var /\
  inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels /\
  occurrence_env_ok (dyn_floor C vs) births owners f.if_occ f.if_prov /\
  ld_joint_erasure sites births /\ ld_joint_geometry sites (FEMPTY : (num # num) |-> num # num) lo owners /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites (FEMPTY : (num # num) |-> num # num)) /\
  raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state /\
  inl_decode_forward_room sites dyn f a.ia_state ==>
  in_decode_abort_prefix a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`t` |-> `a.ia_state`, `B` |-> `births`]
    (SPEC_ALL inl_decode_forward_value)) >>
  impl_tac >- simp[] >>
  simp_tac bool_ss [SKOLEM_THM] >>
  disch_then (qx_choose_then `reloc` assume_tac) >>
  qabbrev_tac `live = \v. ~retpc_var f.if_fn v /\ IS_SOME (lookup_var v f.if_state)` >>
  `!w b z. live w /\ FLOOKUP f.if_prov w = SOME (b,z) /\ 0 < z ==>
       reloc w = decode_site_base sites dyn (FLOOKUP f.if_occ w) b z` by
    (fs[Abbr `live`] >> metis_tac[]) >>
  `!u v b z. live u /\ live v /\ FLOOKUP f.if_prov u = SOME (b,z) /\
       FLOOKUP f.if_prov v = SOME (b,z) /\ 0 < z ==> reloc u = reloc v` by
    (rpt strip_tac >>
     `reloc u = decode_site_base sites dyn (FLOOKUP f.if_occ u) b z /\
      reloc v = decode_site_base sites dyn (FLOOKUP f.if_occ v) b z` by metis_tac[] >>
     asm_rewrite_tac[] >>
     mp_tac (Q.INST [`X` |-> `FEMPTY : (num # num) |-> num # num`,
         `B` |-> `births`, `G` |-> `f.if_prov`,
         `H` |-> `f.if_occ`] (SPEC_ALL inl_decode_positive_base)) >>
     impl_tac >- asm_rewrite_tac[] >>
     simp[]) >>
  mp_tac (Q.INST [`G` |-> `f.if_prov`]
    (Q.INST [`f` |-> `reloc`] decode_reloc_extend_live)) >>
  impl_tac >- (simp[] >> fs[Abbr `live`] >> metis_tac[]) >>
  disch_then (qx_choose_then `src` strip_assume_tac) >>
  `!v x. ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x ==>
     IS_SOME (lookup_var (f.if_var v) a.ia_state) /\
     (op_taint tn (Var v) = {} ==>
      lookup_var (f.if_var v) a.ia_state = SOME (reloc_var_val f.if_prov src v x))` by
    (rpt gen_tac >> strip_tac >>
     `live v` by simp[Abbr `live`] >>
     `reloc_var_val f.if_prov src v x =
       reloc_var_val f.if_prov (\_. reloc v) v x` by
       (Cases_on `FLOOKUP f.if_prov v` >> simp[reloc_var_val_def] >>
        rename1 `FLOOKUP f.if_prov v = SOME span` >> PairCases_on `span` >>
        `src v = reloc v` by metis_tac[] >> simp[reloc_var_val_def]) >>
     qpat_assum `!v. (!b z. _ ==> _) /\ (!x. _ ==> _)`
       (qspec_then `x` mp_tac o CONJUNCT2 o Q.SPEC `v`) >> simp[]) >>
  `?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb` by
    (drule raw_reachable_active >> simp[active_inst_def] >> strip_tac >>
     simp[GSYM optionTheory.IS_SOME_EXISTS, optionTheory.IS_SOME_EQ_NOT_NONE,
          cfgTransformPropsTheory.lookup_block_NONE, MEM_MAP] >>
     qexists_tac `bb` >> simp[]) >>
  simp[in_decode_abort_prefix_def] >>
  mp_tac (Q.INST [`d` |-> `0`, `t` |-> `a.ia_state`, `reloc` |-> `src`]
    (SPEC_ALL inl_site_decode_stop_from_values_at)) >>
  simp[]
QED

Theorem inl_site_forward_projected_decode_prefix_at:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  inl_decode_forward_room sites dyn f a.ia_state /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  in_decode_abort_prefix a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_assum `inl_site_boundary_projected`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qabbrev_tac `owners = owner::MAP (\u. u.of_owner) U` >>
  qabbrev_tac `projected_taint =
    tn with t_var := inl_decode_mask_tvar (discarded owner) s tn.t_var` >>
  `occurrence_env_ok (dyn_floor C vs) B owners f.if_occ f.if_prov /\
   cut_safe_decode_stop f.if_prov projected_taint f.if_fn f.if_state /\
   f.if_tvar = projected_taint.t_var` by
    (mp_tac (Q.INST [`fl` |-> `dyn_floor C vs`, `discard` |-> `discarded owner`]
        inl_frame_projected_decode_stop) >>
     impl_tac >- simp[] >> simp[Abbr `projected_taint`, Abbr `owners`]) >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  `inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    metis_tac[inl_R_vars_labels] >>
  mp_tac (Q.INST [`tn` |-> `projected_taint`, `births` |-> `B`]
    inl_site_forward_decode_prefix_room) >>
  impl_tac >- simp[Abbr `owners`] >> simp[]
QED

Theorem inl_site_forward_projected_decode_prefix:
  inl_site_boundary_projected discarded vs C C' lo D site
    (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  wf_function fn /\ fn_inst_wf fn /\ cut_safe_decode_stop G tn fn s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  inl_decode_forward_room sites dyn f a.ia_state /\
  (!v. v IN discarded owner ==> ~retpc_var fn v) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    inl_decode_no_stale_reads (discarded owner) (DROP s.vs_inst_idx bb.bb_instructions)) ==>
  in_decode_abort_prefix a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  drule occ_frame_reachable_annotation >>
  disch_then (qspec_then `lo` assume_tac) >>
  mp_tac (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] (SPEC_ALL inl_site_forward_projected_decode_prefix_at))) >>
  simp[]
QED

Theorem inl_site_forward_decode_prefix:
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  wf_function fn /\ cut_safe_decode_stop G tn fn s /\
  vs.vs_allocas = FEMPTY /\ ptr_discipline lo C vs /\
  inliner_headroom_ok vs C' /\ (ctx_has_dalloca C ==> ctx_has_dalloca C') ==>
  in_decode_abort_prefix a.ia_fn a.ia_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [inl_site_boundary_def]) >>
  `occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s` by
    (drule occ_frame_reachable_annotation >>
     disch_then (qspec_then `lo` mp_tac) >> simp[]) >>
  `!k b c z. FLOOKUP sites k = SOME (b,c,z) ==> c+z < 2 ** 254` by
    (PairCases >> rpt gen_tac >> strip_tac >>
     irule inl_fit_live_site_headroom >> goal_assum (drule_at Any) >>
     metis_tac[]) >>
  `raw_reachable vs C' a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >>
     drule inl_pending_context_reachable >> metis_tac[]) >>
  `ctx_has_dalloca C ==> w2n a.ia_state.vs_fmp < 2 ** 254` by
    (fs[inliner_headroom_ok_def, mem_inv_raw_reachable, inliner_headroom_at_def] >>
     metis_tac[]) >>
  `inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    metis_tac[inl_R_vars_labels] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) f.if_occ f.if_prov` by
    fs[occurrence_annotation_ok_def] >>
  `inl_decode_forward_room sites dyn f a.ia_state` by
    (mp_tac (Q.INST [`t` |-> `a.ia_state`, `owners` |-> `owner::MAP (\u. u.of_owner) U`]
       inl_decode_forward_room_from_headroom) >> fs[] >>
     disch_then irule >> metis_tac[]) >>
  mp_tac (Q.INST [`owners` |-> `owner::MAP (\u. u.of_owner) U`,
                  `births` |-> `B`, `shape` |-> `ShapeO1`] inl_site_forward_decode_prefix_room) >>
  impl_tac >- simp[] >> simp[]
QED

Triviality inl_decode_segment_result:
  !w q. joint_segment C q w qe /\ decoration_finish C r qe /\
    ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
    (case q of JointConfig stk PG G tn fn i s oms om hs h =>
       active_inst fn i s /\ ALL_DISTINCT (fn_labels fn) /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       decode_abort_prefix_at bb s /\ ~s.vs_halted) ==>
    case q of JointConfig stk PG G tn fn i s oms om hs h => exec_block 0 C bb s = r
Proof
  mp_tac (BETA_RULE (Q.INST [`P` |-> `decode_abort_prefix_at bb`]
    inl_straight_segment_result)) >>
  impl_tac
  >- (rpt strip_tac >>
      drule_all decode_abort_prefix_step >> strip_tac >>
      metis_tac[step_inst_non_invoke, step_inst_base_no_intret]) >>
  simp[]
QED

Theorem inl_site_replay_decode_exit:
  joint_segment C (JointConfig stk PG G tn fn i s oms om hs h) w qe /\
  decoration_finish C r qe /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  active_inst fn i s /\ ALL_DISTINCT (fn_labels fn) /\ ~s.vs_halted /\
  cut_safe_decode_stop G tn fn s /\
  inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  in_decode_abort_prefix a.ia_fn a.ia_state ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  fs[cut_safe_decode_stop_def, decode_stop_def, in_decode_abort_prefix_def] >>
  `exec_block 0 C bb s = r` by
    (mp_tac (Q.SPECL [`w`, `JointConfig stk PG G tn fn i s oms om hs h`]
       inl_decode_segment_result) >> simp[]) >>
  `?sp. exec_block 0 C bb s = Abort Revert_abort sp /\ sp.vs_returndata = []` by
    metis_tac[Q.INST [`fuel` |-> `0`] decode_abort_prefix_exec_block_empty] >>
  `?tp. exec_block 0 C' bb' a.ia_state = Abort Revert_abort tp /\
         tp.vs_returndata = []` by metis_tac[Q.INST [`fuel` |-> `0`] decode_abort_prefix_exec_block_empty] >>
  `inl_active_result C' a.ia_fn a.ia_state (Abort Revert_abort tp)` by
    (irule inl_active_result_exit >> simp[finite_block_iff] >> metis_tac[]) >>
  `?fuel. run_context fuel C' vs = Abort Revert_abort tp` by
    (irule inl_pending_context_finish >> simp[] >>
     qexistsl_tac [`a.ia_entry`, `a.ia_fn`, `a.ia_inst`, `a.ia_state`] >>
     fs[inl_at_activation_def]) >>
  gvs[inl_target_result_def] >> qexists_tac `fuel` >>
  simp[dead_result_rel_def] >> metis_tac[]
QED

Theorem inl_replay_base_finish:
  inl_at_activation vs C a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst a.ia_fn j a.ia_state /\ j.inst_opcode <> INVOKE /\
  step_inst_base j a.ia_state = r' /\
  ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
  dead_result_rel D r r' /\
  (!s. r = Abort Revert_abort s ==>
       ?t. r' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata) ==>
  inl_target_result D C vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `(!u. r' <> OK u) /\ (!e. r' <> Error e)` by
    (qpat_assum `(?post. r' = Halt post) \/ _` strip_assume_tac >> simp[]) >>
  `finite_step C j a.ia_state r'` by (irule finite_step_base >> simp[]) >>
  `inl_active_result C a.ia_fn a.ia_state r'` by
    (irule inl_active_result_exit >> simp[] >>
     irule finite_step_block_exit >> simp[] >> metis_tac[]) >>
  qpat_x_assum `inl_at_activation vs C a`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_at_activation_def]) >>
  drule_all inl_pending_context_finish >> strip_tac >>
  simp[inl_target_result_def] >> qexists_tac `fuel` >> simp[]
QED

Theorem inl_replay_forward_source:
  joint_segment C (JointConfig stk PG G tn fn inst s oms om hs h) w qe /\
  decoration_finish C r qe /\
  active_inst fn inst s /\ ALL_DISTINCT (fn_labels fn) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\
  ~s.vs_halted /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  exec_block 0 C bb s = r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule revert_forward_pair_split >> strip_tac >>
  irule inl_revert_forward_source >> simp[] >>
  conj_tac
  >- (qexistsl_tac [`a::mid`, `b`, `post`] >>
      conj_tac >- simp[DROP_APPEND, DECIDE ``(a:num) - (b + (a + c)) = 0``,
                        DECIDE ``(a:num) - (a + b) = 0``] >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  qexistsl_tac [`G`, `PG`, `fn`, `h`, `hs`, `inst`, `om`, `oms`, `qe`, `stk`, `tn`, `w`] >>
  asm_rewrite_tac[]
QED

Triviality inl_replay_local_source_facts_at:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  o1_run_state_ok vs /\ inliner_shape_ok_at shape C ==>
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
  wf_function fn /\ opaque_use_ok fn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_then strip_assume_tac functionInlinerSiteShapeTheory.inliner_shape_context_functions_at >>
  `raw_reachable vs C fn inst s` by
    (irule frameRawProjectionTheory.frame_reachable_raw >> metis_tac[]) >>
  drule raw_reachable_active >> strip_tac >>
  `~s.vs_call_ctx.cc_static` by
    (drule dftGasInvOracleFrameTheory.raw_reachable_call_ctx >> fs[o1_run_state_ok_def]) >>
  `~s.vs_halted /\ vs.vs_allocas = FEMPTY` by
    (fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
     metis_tac[frame_reachable_not_halted]) >>
  drule_all_then strip_assume_tac functionInlinerSiteShapeTheory.inliner_raw_prefix_shape_at >>
  asm_rewrite_tac[]
QED

Triviality inl_replay_local_source_facts:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  o1_run_state_ok vs /\ inliner_shape_ok C ==>
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
  wf_function fn /\ opaque_use_ok fn
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_replay_local_source_facts_at))
QED

Triviality inl_replay_source_facts:
  occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H /\
  o1_run_state_ok vs /\ inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\
  ptr_discipline lo C vs ==>
  frame_reachable vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ ~s.vs_halted /\ ~s.vs_call_ctx.cc_static /\
  wf_function fn /\ opaque_use_ok fn /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_replay_local_source_facts >>
  asm_rewrite_tac[] >> conj_tac
  >- metis_tac[o1LowerDloadPtrDisciplineTheory.ptr_discipline_fn_ptr_ok] >>
  fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  metis_tac[inl_occurrence_env_of_reachable]
QED

Theorem inl_site_replay_projected_forward_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) inst.inst_operands) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\ rfp_cut_safe_at fn s /\
  joint_segment C (JointConfig stk PG G tn fn inst s oms om hs h) w qe /\
  decoration_finish C r qe /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs` by fs[inliner_site_inv_def] >>
  `occ_frame_reachable vs C stk PG G tn fn inst s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  drule_all inl_replay_source_facts >> strip_tac >>
  `inst.inst_opcode = RETURNDATACOPY` by
    (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     fs[revert_forward_pair_def] >> metis_tac[optionTheory.SOME_11]) >>
  `taint_ok fn tn inst s` by
    (`~(pure_decode_opcode inst.inst_opcode \/
         MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
       simp[pure_decode_opcode_def, operand_only_opcode_def] >>
     drule_all frame_reachable_nonwindow_ptr_state_ok >> simp[]) >>
  `exec_block 0 C bb s = r` by
    (irule inl_replay_forward_source >> fs[wf_function_def] >> metis_tac[]) >>
  drule_at (Pat `inl_site_boundary_projected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
    inl_site_projected_forward_result >>
  disch_then irule >> simp[] >>
  conj_tac >- (qexists_tac `P` >> simp[]) >>
  conj_tac >- (qexistsl_tac [`0`, `sz`] >> simp[] >>
               pure_once_rewrite_tac[ADD_COMM] >> first_assum ACCEPT_TAC) >>
  qexistsl_tac [`id`, `ist`, `ist'`] >> simp[]
QED

Theorem inl_site_replay_forward_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn inst s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx + sz) /\ rfp_cut_safe_at fn s /\
  joint_segment C (JointConfig stk PG G tn fn inst s oms om hs h) w qe /\
  decoration_finish C r qe /\ ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_target_result D C' vs r
Proof
  mp_tac (Q.INST [`discarded` |-> `\serial. {}`]
    (SPEC_ALL inl_site_replay_projected_forward_exit)) >>
  simp[inl_fit_empty_boundary]
QED

Definition inl_exit_opcode_def:
  inl_exit_opcode op <=>
    MEM op [STOP; SINK; RETURN; SELFDESTRUCT; INVALID; REVERT;
            ASSERT; ASSERT_UNREACHABLE; RETURNDATACOPY;
            CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]
End

Triviality inl_replay_exit_opcode:
  ~s.vs_call_ctx.cc_static /\ step_inst_base i s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  inl_exit_opcode i.inst_opcode
Proof
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  gvs[] >>
  FIRST [drule step_inst_base_halt_opcodes, drule step_inst_base_abort_opcodes] >>
  simp[inl_exit_opcode_def] >> metis_tac[]
QED

Triviality inl_replay_exit_not_retpc:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok fn /\
  active_inst fn i s /\ MEM (Var v) i.inst_operands ==>
  ~retpc_var fn v
Proof
  strip_tac >> irule ld_active_operand_non_retpc >> simp[] >>
  qexistsl_tac [`i`, `s`] >> simp[] >>
  fs[inl_exit_opcode_def, MEM, retpc_use_ok_def]
QED

Triviality inl_replay_exit_operand:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok f.if_fn /\
  active_inst f.if_fn i f.if_state /\ MEM op i.inst_operands /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
        (op_taint tn op) x y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!v. op = Var v ==> ~retpc_var f.if_fn v` by
    metis_tac[inl_replay_exit_not_retpc] >>
  drule_all inl_eval_mapped_operand >> simp[]
QED

Definition inl_exit_scalar_use_def:
  inl_exit_scalar_use i op <=>
    (FILTER ($= op) i.inst_operands = [op] ==>
     !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==> io.iao_ofst <> op)
End

Definition inl_exit_args_def:
  inl_exit_args sites dyn f i t <=>
    !op x. MEM op i.inst_operands /\ eval_operand op f.if_state = SOME x ==>
      ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
          inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y /\
          (inl_exit_scalar_use i op ==> y = x)
End

Theorem inl_replay_exit_args:
  inl_exit_opcode i.inst_opcode /\ opaque_use_ok fn /\
  active_inst fn i s /\ taint_ok fn tn i s /\
  occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H /\
  (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  f.if_fn = fn /\ f.if_state = s /\ inl_frame_projection omitted f s G H tn.t_var /\
  (!v. v IN omitted ==> ~MEM (Var v) i.inst_operands) /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_exit_args sites dyn f i t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp[inl_exit_args_def] >> rpt strip_tac >>
  `~MEM i.inst_opcode [ASSIGN;MUL;SHL;SHR;SAR;MSTORE;SSTORE;TSTORE;ISTORE]` by
    (fs[inl_exit_opcode_def, MEM] >> metis_tac[]) >>
  `op_taint tn op = {}` by
    (drule_all taint_ok_operand_exclusion >> simp[]) >>
  `op_prov f.if_prov op = op_prov G op /\ op_prov f.if_occ op = op_prov H op /\
   op_taint (tn with t_var := f.if_tvar) op = {}` by
    (mp_tac (Q.INST [`tv` |-> `tn.t_var`, `discarded` |-> `omitted`]
       (SPEC_ALL inl_first_cut_projected_operands)) >> simp[] >>
     disch_then (drule_then strip_assume_tac) >> Cases_on `op` >> fs[op_taint_def]) >>
  mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`] (SPEC_ALL inl_replay_exit_operand)) >>
  impl_tac >- simp[inl_R_var_taint] >> strip_tac >>
  `inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y` by metis_tac[] >>
  qexists_tac `y` >> simp[] >>
  simp[inl_exit_scalar_use_def] >> rpt strip_tac >>
  `~MEM i.inst_opcode [INVOKE;LT;GT;EQ;SETFMP] /\ ~is_pointer_preserving_op i.inst_opcode` by
    fs[inl_exit_opcode_def, MEM, is_pointer_preserving_op_def] >>
  drule_all inl_scalar_operand_provenance >> strip_tac >>
  fs[inl_value_agree_def, word_agree_except_empty]
QED

Triviality inl_replay_terminal_memory_range:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\
  i.inst_operands = [p_op;z_op] /\ eval_operand p_op s = SOME p /\
  eval_operand z_op s = SOME z ==>
  source_memory_read_ranges i s = [(w2n p,w2n z)] /\
  mem_read_ops i = SOME <|iao_ofst := p_op; iao_size := SOME z_op;
                         iao_max_size := SOME z_op|> /\ mem_write_ops i = NONE /\
  inl_exit_scalar_use i z_op
Proof
  strip_tac >> gvs[source_memory_read_ranges_def, memory_range_of_operands_def,
    mem_read_ops_def, mem_write_ops_def, inl_exit_scalar_use_def] >>
  Cases_on `z_op = p_op` >> simp[]
QED

Theorem inl_replay_terminal_mem:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\
  i.inst_operands = [p_op;z_op] /\ eval_operand p_op f.if_state = SOME p /\
  eval_operand z_op f.if_state = SOME z /\ inl_exit_args sites dyn f i t /\
  access_ok lo f.if_prov access_fn i f.if_state /\ ~in_revert_forward access_fn f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  ?q. eval_operand (inl_map_operand f.if_var p_op) t = SOME q /\
      eval_operand (inl_map_operand f.if_var z_op) t = SOME z /\
      !k mask. k < w2n z /\ w2n p + k NOTIN mask ==>
        inl_memory_demand sites dyn lo mask (w2n p + k) (w2n q + k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_terminal_memory_range >> strip_tac >>
  qpat_x_assum `inl_exit_args _ _ _ _ _` (assume_tac o REWRITE_RULE[inl_exit_args_def]) >>
  `?q. eval_operand (inl_map_operand f.if_var p_op) t = SOME q /\
       inl_value_agree sites dyn (op_prov f.if_occ p_op) (op_prov f.if_prov p_op) {} p q` by
    (qpat_assum `!op x. MEM op _ /\ eval_operand op _ = SOME x ==> _`
       (qspecl_then [`p_op`, `p`] mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >> qexists_tac `y` >> simp[]) >>
  pop_assum strip_assume_tac >> qexists_tac `q` >> simp[] >>
  conj_tac
  >- (qpat_assum `!op x. MEM op _ /\ eval_operand op _ = SOME x ==> _`
        (qspecl_then [`z_op`, `z`] mp_tac) >>
      (impl_tac >- simp[]) >> strip_tac >> gvs[]) >>
  rpt gen_tac >> strip_tac >> ONCE_REWRITE_TAC[ADD_COMM] >>
  irule inl_ordinary_range_demands >>
  (conj_tac >- (ONCE_REWRITE_TAC[ADD_COMM] >> first_assum ACCEPT_TAC)) >>
  qexistsl_tac [`B`, `f.if_prov`, `f.if_occ`, `fl`, `access_fn`, `i`,
                `<|iao_ofst := p_op; iao_size := SOME z_op; iao_max_size := SOME z_op|>`,
                `w2n z`, `p_op`, `owners`, `f.if_state`, `t`] >>
  fs[o1LowerDloadJointRelationTheory.ld_joint_geometry_def] >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Definition inl_exit_pair_def:
  inl_exit_pair D r r' <=>
    ((?post. r' = Halt post) \/ (?tag post. r' = Abort tag post)) /\
    dead_result_rel D r r' /\
    (!s. r = Abort Revert_abort s ==>
         ?t. r' = Abort Revert_abort t /\ t.vs_returndata = s.vs_returndata)
End

Triviality inl_replay_memory_operands:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\ step_inst_base i s = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ?p_op z_op p z. i.inst_operands = [p_op;z_op] /\
    eval_operand p_op s = SOME p /\ eval_operand z_op s = SOME z
Proof
  disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]
QED

Triviality inl_replay_memory_exit:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) /\
  step_inst_base i f.if_state = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ inl_halt_taint_at D tn i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ inl_exit_args sites dyn f i t /\
  access_ok lo f.if_prov access_fn i f.if_state /\ ~in_revert_forward access_fn f.if_state /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\ inl_dynamic_geometry fl dyn f.if_state t ==>
  inl_exit_pair D r (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_memory_operands >> strip_tac >>
  drule_all inl_replay_terminal_mem >> strip_tac >>
  `j.inst_operands = [inl_map_operand f.if_var p_op; inl_map_operand f.if_var z_op]` by
    fs[inl_operands_mapped_def] >>
  `!k. k < w2n z /\ w2n p + k NOTIN tn.t_mem ==>
          inl_memory_demand sites dyn lo tn.t_mem (w2n p + k) (w2n q + k)` by
    metis_tac[] >>
  qpat_x_assum `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT` strip_assume_tac
  >- (`j.inst_opcode = RETURN` by simp[] >>
      drule_all inl_return_memory_step >> strip_tac >>
      gvs[inl_exit_pair_def]) >>
  `j.inst_opcode = REVERT` by simp[] >>
  `!k. k < w2n z ==> w2n p + k NOTIN tn.t_mem` by
    (`source_memory_read_ranges i f.if_state = [(w2n p,w2n z)]` by
       simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
     rpt strip_tac >>
     qpat_assum `taint_ok _ _ _ _`
       (qspecl_then [`w2n p`, `w2n z`, `w2n p+k`] mp_tac o
        CONJUNCT2 o PURE_REWRITE_RULE[taint_ok_def]) >>
     (impl_tac >- (simp[] >> decide_tac)) >> simp[]) >>
  `!k. k < w2n z ==> inl_memory_demand sites dyn lo tn.t_mem (w2n p + k) (w2n q + k)` by
    metis_tac[] >>
  `inl_site_memory_agree sites dyn lo tn.t_mem f.if_state.vs_memory t.vs_memory` by
    fs[inl_R_def, LET_THM] >>
  drule_all inl_revert_step >> disch_then (qspec_then `D` strip_assume_tac) >>
  gvs[inl_exit_pair_def]
QED

Triviality inl_replay_mapped_eval_defined:
  inl_exit_args sites dyn f i t /\ inl_operands_mapped f.if_var i j /\
  IS_SOME (eval_operands i.inst_operands f.if_state) ==>
  IS_SOME (eval_operands j.inst_operands t)
Proof
  simp[inl_operands_mapped_def, inl_exit_args_def,
       eval_operands_IS_SOME_EVERY, EVERY_MEM, MEM_MAP, optionTheory.IS_SOME_EXISTS] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality inl_replay_stop_sink_invalid:
  MEM i.inst_opcode [STOP;SINK;INVALID] /\
  j.inst_opcode = i.inst_opcode /\ step_inst_base i f.if_state = r /\
  inl_halt_taint_at D tn i f.if_state /\ inl_R lo D tn sites dyn clone_ids (f::rest) t ==>
  inl_exit_pair D r (step_inst_base j t)
Proof
  simp[MEM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `i.inst_opcode = INVALID`
  >- gvs[inl_exit_pair_def, step_inst_base_opcode_eqs, dead_result_rel_def] >>
  mp_tac (SPEC_ALL inl_stop_sink_step) >>
  (impl_tac >- fs[]) >> strip_tac >> gvs[inl_exit_pair_def]
QED

Triviality inl_replay_assert_exit:
  (i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  inl_exit_args sites dyn f i t /\ step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op. i.inst_operands = [op] /\ eval_operand op f.if_state = SOME 0w` by
    (qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_scalar_use i op` by
    fs[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
  `eval_operand (inl_map_operand f.if_var op) t = SOME 0w` by
    (qpat_assum `inl_exit_args _ _ _ _ _`
       (qspecl_then [`op`, `0w`] mp_tac o REWRITE_RULE[inl_exit_args_def]) >>
     (impl_tac >- simp[]) >> strip_tac >> gvs[]) >>
  `j.inst_operands = [inl_map_operand f.if_var op]` by fs[inl_operands_mapped_def] >>
  `i.inst_opcode = j.inst_opcode` by simp[] >>
  drule_all inl_assert_abort >> disch_then (qspec_then `D` strip_assume_tac) >>
  qpat_x_assum `i.inst_opcode = j.inst_opcode` kall_tac >>
  gvs[inl_exit_pair_def] >> metis_tac[]
QED

Triviality inl_replay_selfdestruct_exit:
  i.inst_opcode = SELFDESTRUCT /\ j.inst_opcode = SELFDESTRUCT /\
  inl_operands_mapped f.if_var i j /\ inl_exit_args sites dyn f i t /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  inl_halt_taint_at D tn i f.if_state /\ step_inst_base i f.if_state = Halt post ==>
  inl_exit_pair D (Halt post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?op addr. i.inst_operands = [op] /\ eval_operand op f.if_state = SOME addr` by
    (qpat_x_assum `step_inst_base _ _ = Halt _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs(), LET_THM] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_scalar_use i op` by simp[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
  `eval_operand (inl_map_operand f.if_var op) t = SOME addr` by
    (qpat_assum `inl_exit_args _ _ _ _ _`
       (qspecl_then [`op`, `addr`] mp_tac o REWRITE_RULE[inl_exit_args_def]) >>
     (impl_tac >- simp[]) >> strip_tac >> gvs[]) >>
  `eval_operands i.inst_operands f.if_state = SOME [addr] /\
   eval_operands j.inst_operands t = SOME [addr]` by
    fs[inl_operands_mapped_def, eval_operands_def] >>
  `dead_result_rel D (Halt post) (step_inst_base j t)` by
    (irule inl_terminal_effect_step >> metis_tac[]) >>
  Cases_on `step_inst_base j t` >> fs[inl_exit_pair_def, dead_result_rel_def]
QED

Triviality inl_replay_exit_eval:
  inl_exit_args sites dyn f i t /\ MEM op i.inst_operands /\
  eval_operand op f.if_state = SOME x ==>
  ?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
      (inl_exit_scalar_use i op ==> x = y)
Proof
  simp[inl_exit_args_def] >> metis_tac[]
QED

Triviality inl_exit_exception:
  inl_exit_pair D (Abort ExHalt_abort s) (Abort ExHalt_abort t)
Proof
  simp[inl_exit_pair_def, dead_result_rel_def]
QED

Triviality inl_replay_copy_exit:
  i.inst_opcode = RETURNDATACOPY /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inl_exit_args sites dyn f i t /\
  f.if_state.vs_returndata = t.vs_returndata /\ step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?dst src sz a b c. i.inst_operands = [dst;src;sz] /\
    eval_operand dst f.if_state = SOME a /\ eval_operand src f.if_state = SOME b /\
    eval_operand sz f.if_state = SOME c /\
    w2n b + w2n c > LENGTH f.if_state.vs_returndata /\ tag = ExHalt_abort` by
    (qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_scalar_use i src /\ inl_exit_scalar_use i sz` by
    (simp[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
     rpt conj_tac >> rpt (COND_CASES_TAC >> simp[])) >>
  `MEM dst i.inst_operands /\ MEM src i.inst_operands /\ MEM sz i.inst_operands` by simp[] >>
  `?d. eval_operand (inl_map_operand f.if_var dst) t = SOME d` by
    metis_tac[inl_replay_exit_eval] >>
  `eval_operand (inl_map_operand f.if_var src) t = SOME b /\
   eval_operand (inl_map_operand f.if_var sz) t = SOME c` by
    metis_tac[inl_replay_exit_eval] >>
  gvs[inl_operands_mapped_def] >>
  simp[step_inst_base_opcode_eqs, inl_exit_exception]
QED

Triviality inl_replay_external_abort_iff:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ ~s.vs_call_ctx.cc_static ==>
  (step_inst_base i s = Abort tag post <=>
    LENGTH i.inst_operands = (if i.inst_opcode = CALL then 7 else 6) /\
    IS_SOME (eval_operands i.inst_operands s) /\
    (?out. i.inst_outputs = [out]) /\ s.vs_outcomes = [] /\
    tag = ExHalt_abort /\ post = halt_state (set_returndata [] s))
Proof
  simp[MEM] >> strip_tac >>
  simp[step_inst_base_opcode_eqs, LENGTH_EQ_NUM_compute, AllCaseEqs(),
       exec_ext_call_abort_iff, exec_delegatecall_abort_iff] >>
  eq_tac >> strip_tac >>
  gvs[eval_operands_IS_SOME_EVERY, EVERY_DEF, optionTheory.IS_SOME_EXISTS]
QED

Triviality inl_replay_external_exit:
  MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL] /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_exit_args sites dyn f i t /\ f.if_state.vs_outcomes = t.vs_outcomes /\
  ~f.if_state.vs_call_ctx.cc_static /\ ~t.vs_call_ctx.cc_static /\
  step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL]` by fs[] >>
  qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
  simp[inl_replay_external_abort_iff] >> strip_tac >>
  drule_all inl_replay_mapped_eval_defined >> strip_tac >>
  `step_inst_base j t = Abort ExHalt_abort (halt_state (set_returndata [] t))` by
    gvs[inl_replay_external_abort_iff, inl_operands_mapped_def] >>
  simp[inl_exit_exception]
QED

Triviality inl_replay_create_exit:
  (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2) /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_exit_args sites dyn f i t /\ f.if_state.vs_outcomes = t.vs_outcomes /\
  ~f.if_state.vs_call_ctx.cc_static /\ ~t.vs_call_ctx.cc_static /\
  step_inst_base i f.if_state = Abort tag post ==>
  inl_exit_pair D (Abort tag post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?value off sz tail a b c.
    i.inst_operands = value::off::sz::tail /\
    eval_operand value f.if_state = SOME a /\ eval_operand off f.if_state = SOME b /\
    eval_operand sz f.if_state = SOME c /\
    (if i.inst_opcode = CREATE then tail = [] else
       ?salt d. tail = [salt] /\ eval_operand salt f.if_state = SOME d) /\
    (?out. i.inst_outputs = [out]) /\
    (w2n c > 2 * max_code_size \/ f.if_state.vs_outcomes = []) /\ tag = ExHalt_abort` by
    (qpat_x_assum `step_inst_base _ _ = Abort _ _` mp_tac >>
     qpat_assum `i.inst_opcode = CREATE \/ _` strip_assume_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_abort_iff] >>
     rpt strip_tac >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `MEM value i.inst_operands /\ MEM off i.inst_operands /\ MEM sz i.inst_operands` by simp[] >>
  `inl_exit_scalar_use i sz` by
    (qpat_assum `i.inst_opcode = CREATE \/ _` strip_assume_tac >>
     gvs[inl_exit_scalar_use_def, mem_read_ops_def, mem_write_ops_def] >>
     rpt (COND_CASES_TAC >> simp[])) >>
  `(?va. eval_operand (inl_map_operand f.if_var value) t = SOME va) /\
   (?ob. eval_operand (inl_map_operand f.if_var off) t = SOME ob) /\
   eval_operand (inl_map_operand f.if_var sz) t = SOME c` by metis_tac[inl_replay_exit_eval] >>
  pop_assum strip_assume_tac >>
  `i.inst_opcode = CREATE2 ==>
   ?salt d'. i.inst_operands = [value;off;sz;salt] /\
             eval_operand (inl_map_operand f.if_var salt) t = SOME d'` by
    (strip_tac >> gvs[] >>
     `MEM salt i.inst_operands` by simp[] >> metis_tac[inl_replay_exit_eval]) >>
  qpat_x_assum `i.inst_opcode = CREATE \/ _` strip_assume_tac >>
  TRY (qpat_x_assum `i.inst_opcode = CREATE2 ==> _` (drule_then strip_assume_tac)) >>
  gvs[] >>
  simp[inl_operands_mapped_def] >> fs[inl_operands_mapped_def] >>
  simp[step_inst_base_opcode_eqs, exec_create_def, LET_THM, inl_exit_exception]
QED

Triviality inl_replay_value_exit:
  step_inst_base i f.if_state = r /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  j.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i j /\
  j.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ inl_halt_taint_at D tn i f.if_state /\
  taint_ok f.if_fn tn i f.if_state /\ inl_exit_args sites dyn f i t /\
  ((i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo f.if_prov access_fn i f.if_state /\ ~in_revert_forward access_fn f.if_state) /\
  occurrence_env_ok fl B owners f.if_occ f.if_prov /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo owners /\ inl_dynamic_geometry fl dyn f.if_state t /\
  ~f.if_state.vs_call_ctx.cc_static ==>
  inl_exit_pair D r (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~t.vs_call_ctx.cc_static` by (fs[inl_R_def, LET_THM] >> metis_tac[]) >>
  `f.if_state.vs_returndata = t.vs_returndata /\ f.if_state.vs_outcomes = t.vs_outcomes` by
    fs[inl_R_def, LET_THM, ld_shared_agree_def] >>
  Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT`
  >- (res_tac >> irule inl_replay_memory_exit >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [STOP;SINK;INVALID]`
  >- (irule inl_replay_stop_sink_invalid >> metis_tac[]) >>
  qpat_x_assum `(?post. r = Halt post) \/ _` strip_assume_tac
  >- (gvs[] >> drule step_inst_base_halt_opcodes >> strip_tac >> fs[] >>
      irule inl_replay_selfdestruct_exit >> metis_tac[]) >>
  gvs[] >>
  Cases_on `i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE`
  >- (irule inl_replay_assert_exit >> metis_tac[]) >>
  Cases_on `i.inst_opcode = RETURNDATACOPY`
  >- (irule inl_replay_copy_exit >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [CALL;STATICCALL;DELEGATECALL]`
  >- (irule inl_replay_external_exit >> fs[MEM] >> metis_tac[]) >>
  `i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2` by
    (drule step_inst_base_abort_opcodes >> fs[] >> metis_tac[]) >>
  irule inl_replay_create_exit >> metis_tac[]
QED

Triviality inl_replay_access_exit:
  frame_reachable vs C stk PG G tn fn i s /\
  MEM i.inst_opcode [RETURN; REVERT] /\
  inliner_uncut_rfp_checked lo C vs /\ access_ok lo G fn i s /\
  (~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  ?access_fn. access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  reverse (Cases_on `in_revert_forward fn s`) >- metis_tac[] >>
  `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~decodeAbortDefs$pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT` by
    fs[decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def] >>
  drule_all inliner_nonwindow_checked_reach >> strip_tac >>
  qexists_tac `fn with fn_blocks := []` >>
  conj_tac >- (fs[inliner_uncut_rfp_checked_def] >> metis_tac[]) >>
  simp[in_revert_forward_def, lookup_block_def, FIND_def, INDEX_FIND_def]
QED

Theorem inl_replay_return_not_forward:
  wf_function fn /\ active_inst fn i s /\ i.inst_opcode = RETURN ==>
  ~in_revert_forward fn s
Proof
  strip_tac >> `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  simp[in_revert_forward_def, revert_forward_at_def] >>
  rpt strip_tac >> gvs[revert_forward_pair_def]
QED

Theorem inl_site_replay_projected_exit_pair_at_shape:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok_at shape C /\
  o1_run_state_ok vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  step_inst_base i s = r /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ inl_halt_taint_at D tn i s /\
  (?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
      inl_exit_pair D r (step_inst_base j a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  drule_all inl_replay_local_source_facts_at >> strip_tac >>
  drule_all inl_replay_exit_opcode >> strip_tac >>
  `~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    fs[inl_exit_opcode_def, is_param_opcode_def] >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE[inl_site_boundary_projected_def]) >>
  `f.if_state = s` by fs[inl_frame_projection_def] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U)
      f.if_occ f.if_prov` by
    (fs[inl_frame_projection_def, occurrence_env_ok_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >>
     metis_tac[]) >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state` by simp[] >>
  `?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
       inl_operands_mapped f.if_var i j /\ j.inst_outputs = MAP f.if_var i.inst_outputs` by
    (drule_all inl_site_layout_value_inst_at >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_args sites dyn f i a.ia_state` by
    (irule inl_replay_exit_args >> simp[] >> metis_tac[]) >>
  `?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo f.if_prov access_fn i s /\ ~in_revert_forward access_fn s` by
    (Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT` >> simp[] >>
     qpat_assum `?access_fn. _ ==> access_ok lo G access_fn i s /\ _`
       (qx_choose_then `access_fn` mp_tac) >>
     asm_rewrite_tac[] >> disch_then strip_assume_tac >>
     qexists_tac `access_fn` >> simp[] >>
     drule_all inl_boundary_projected_access >> simp[]) >>
  pop_assum strip_assume_tac >>
  `inl_exit_pair D r (step_inst_base j a.ia_state)` by
    (irule inl_replay_value_exit >> simp[] >>
     qexistsl_tac [`B`, `access_fn`, `inl_site_clone_ids site`, `dyn`, `f`,
       `dyn_floor C vs`, `i`, `lo`, `owner::MAP (\u. u.of_owner) U`, `fs`, `sites`, `tn`] >>
     simp[] >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    metis_tac[inl_site_position_wf, wf_function_def] >>
  simp[] >> metis_tac[]
QED

Theorem inl_site_replay_projected_exit_pair_at:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  o1_run_state_ok vs /\ (?P. EVERY (fn_ptr_ok P) C.ctx_functions) /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  step_inst_base i s = r /\
  occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) U) H G /\
  taint_ok fn tn i s /\ inl_halt_taint_at D tn i s /\
  (?access_fn. (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT) ==>
    access_ok lo G access_fn i s /\ ~in_revert_forward access_fn s) /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
      inl_exit_pair D r (step_inst_base j a.ia_state)
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_site_replay_projected_exit_pair_at_shape))
QED

Theorem inl_site_replay_projected_exit_pair:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  step_inst_base i s = r /\
  frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  (i.inst_opcode = REVERT ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = i.inst_opcode /\
      inl_exit_pair D r (step_inst_base j a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\ taint_within D C vs` by
    fs[inliner_site_inv_def] >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  drule_all inl_replay_source_facts >> strip_tac >>
  `taint_ok fn tn i s` by
    (fs[inliner_site_inv_def, ptr_state_ok_def] >> metis_tac[]) >>
  drule_all inl_replay_exit_opcode >> strip_tac >>
  `i.inst_opcode <> INVOKE` by fs[inl_exit_opcode_def, MEM] >>
  drule_all inl_halt_taint >> strip_tac >>
  mp_tac (SPEC_ALL inl_site_replay_projected_exit_pair_at) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
    >- (qexists_tac `P` >> first_assum ACCEPT_TAC) >>
    Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT` >> simp[] >>
    `~(pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
      fs[pure_decode_opcode_def, operand_only_opcode_def] >>
    drule_all frame_reachable_nonwindow_ptr_state_ok >> strip_tac >>
    irule inl_replay_access_exit >> simp[] >> metis_tac[inl_replay_return_not_forward]) >>
  disch_then ACCEPT_TAC
QED

Theorem inl_site_replay_projected_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inl_site_boundary_projected discarded vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  (!v. v IN discarded owner ==> ~MEM (Var v) i.inst_operands) /\
  decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  (i.inst_opcode = REVERT ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs` by fs[inliner_site_inv_def] >>
  `occ_frame_reachable vs C stk PG G tn fn i s n owner U B HP H` by
    fs[inl_site_boundary_projected_def] >>
  drule_all_then strip_assume_tac inl_replay_source_facts >>
  drule_all_then strip_assume_tac inl_decoration_base_exit >>
  drule_all_then strip_assume_tac inl_site_replay_projected_exit_pair >>
  qhdtm_x_assum `inl_site_boundary_projected`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_projected_def]) >>
  qpat_x_assum `inl_exit_pair _ _ _` (strip_assume_tac o PURE_REWRITE_RULE[inl_exit_pair_def]) >>
  irule inl_replay_base_finish >> simp[] >> metis_tac[]
QED

Theorem inl_site_replay_exit:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  decoration_finish C r (JointConfig stk PG G tn fn i s oms om hs h) /\
  frame_reachable_while (\G tn fn inst s. ~cut_safe_decode_stop G tn fn s)
    vs C stk PG G tn fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  ((?post. r = Halt post) \/ (?tag post. r = Abort tag post)) /\
  (i.inst_opcode = REVERT ==> ~in_revert_forward fn s \/ ~rfp_cut_safe_at fn s) ==>
  inl_target_result D C' vs r
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inl_site_boundary_projected (\serial. {}) vs C C' lo D site
     (JointConfig stk PG G tn fn i s oms om hs h)
     n owner U B HP H f fs a suspended sites dyn` by simp[inl_fit_empty_boundary] >>
  mp_tac (Q.INST [`discarded` |-> `\serial. {}`] (SPEC_ALL inl_site_replay_projected_exit)) >>
  simp[]
QED
