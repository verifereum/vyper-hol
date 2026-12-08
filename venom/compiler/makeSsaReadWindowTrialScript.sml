Theory makeSsaReadWindowTrial
Ancestors decodeAbortDefs dftEarlierReadWindowTrial makeSsaRfPipeline
  makeSsaRfTransport makeSsaRfWitness makeSsaRfAssign makeSsaCurrentProps
  makeSsaCurrentCleanupShape makeSsaDefs venomWf venomInst venomExecProofs
  venomExecSemantics venomExecProps irSupply cfgWf list rich_list arithmetic relation pred_set

Triviality rf_back_trace_indexed:
  !xs ys f g. rf_back_trace V f g (REVERSE xs) (REVERSE ys) ==>
    ?names. names 0 = f /\ !i. i < LENGTH xs ==>
       rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys) /\
       EVERY (rf_operand_in V) (EL i xs).inst_operands
Proof
  Induct >- (rpt strip_tac >> qexists_tac `\i. f` >> simp[]) >>
  Cases_on `ys` >> rpt gen_tac >> strip_tac
  >- (drule rf_back_trace_length >> simp[]) >>
  drule rf_back_trace_forward_cons >> strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  qexists_tac `\i. if i = 0 then f else names (PRE i)` >> simp[] >>
  Cases >> simp[]
QED

Triviality rf_window_unwritten:
  !hi lo. a <= lo /\ lo <= hi /\ hi <= LENGTH xs /\ MEM v V /\
    (!i. a <= i /\ i < LENGTH xs ==>
       rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys)) /\
    ~writes_between xs v lo hi ==>
    names hi v = names lo v /\ ~writes_between ys (names lo v) lo hi
Proof
  Induct >- simp[writes_between_def] >> gen_tac >> strip_tac >>
  Cases_on `lo = SUC hi` >-
    (simp[writes_between_def] >> metis_tac[DECIDE ``!i h. i < SUC h ==> i <= h``]) >>
  `lo <= hi /\ hi < LENGTH xs /\ a <= hi` by decide_tac >>
  `rf_local_step V (names hi) (names (SUC hi)) (EL hi xs) (EL hi ys)` by metis_tac[] >>
  `~MEM v (EL hi xs).inst_outputs` by
    metis_tac[writes_between_def, DECIDE ``hi < SUC hi``] >>
  `names (SUC hi) v = names hi v /\ ~MEM (names hi v) (EL hi ys).inst_outputs` by
    metis_tac[rf_local_step_def] >>
  `~writes_between xs v lo hi` by
    metis_tac[writes_between_def, DECIDE ``!i j. i < j ==> i < SUC j``] >>
  `names hi v = names lo v /\ ~writes_between ys (names lo v) lo hi` by
    (qpat_assum `!lo. _ ==> names hi v = names lo v /\ _`
       (qspec_then `lo` mp_tac) >> simp[] >> decide_tac) >>
  conj_tac >- metis_tac[] >>
  PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
  Cases_on `i = hi` >- metis_tac[] >>
  `i < hi` by decide_tac >> metis_tac[writes_between_def]
QED

Triviality decode_window_outputs_distinct:
  inst_wf i /\ (pure_decode_opcode i.inst_opcode \/
    MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT]) ==> ALL_DISTINCT i.inst_outputs
Proof
  simp[pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute]
QED

Triviality writes_between_last:
  writes_between xs v lo hi ==>
  ?i. lo <= i /\ i < hi /\ i < LENGTH xs /\ MEM v (EL i xs).inst_outputs /\
      ~writes_between xs v (SUC i) hi
Proof
  strip_tac >> qabbrev_tac `ws = {i | lo <= i /\ i < hi /\ i < LENGTH xs /\ MEM v (EL i xs).inst_outputs}` >>
  `FINITE ws` by
    (irule SUBSET_FINITE >> qexists_tac `count hi` >> simp[Abbr `ws`, SUBSET_DEF]) >>
  `ws <> {}` by (fs[Abbr `ws`, EXTENSION, writes_between_def] >> metis_tac[]) >>
  `MAX_SET ws IN ws` by simp[MAX_SET_IN_SET] >>
  `lo <= MAX_SET ws /\ MAX_SET ws < hi /\ MAX_SET ws < LENGTH xs /\
   MEM v (EL (MAX_SET ws) xs).inst_outputs` by
    fs[Abbr `ws`] >>
  qexists_tac `MAX_SET ws` >> simp[] >> strip_tac >>
  qpat_x_assum `writes_between xs v (SUC (MAX_SET ws)) hi`
    (strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  `lo <= i` by decide_tac >>
  `i IN ws` by simp[Abbr `ws`] >>
  `i <= MAX_SET ws` by simp[MAX_SET_PROPERTY] >> decide_tac
QED

Triviality rf_rename_reaching_def:
  (!i. a <= i /\ i < LENGTH xs ==>
       rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys)) /\
  a <= d /\ d < p /\ p <= LENGTH xs /\ MEM v V /\
  ALL_DISTINCT (EL d xs).inst_outputs /\ MEM v (EL d xs).inst_outputs /\
  ~writes_between xs v (SUC d) p ==>
  MEM (names p v) (EL d ys).inst_outputs /\
  ~writes_between ys (names p v) (SUC d) p
Proof
  strip_tac >>
  `a <= SUC d /\ SUC d <= p /\ d < LENGTH xs` by decide_tac >>
  drule_all rf_window_unwritten >> strip_tac >>
  `rf_local_step V (names d) (names (SUC d)) (EL d xs) (EL d ys)` by metis_tac[] >>
  fs[rf_local_step_def, MEM_MAP] >> metis_tac[]
QED

Triviality rf_rename_operand:
  rf_local_step V f g inst inst' /\ inst.inst_opcode <> PHI ==>
  (MEM (Var w) inst'.inst_operands <=> ?v. MEM (Var v) inst.inst_operands /\ f v = w)
Proof
  simp[rf_local_step_def, MEM_MAP] >> strip_tac >> eq_tac >> strip_tac
  >- (Cases_on `y` >> gvs[rf_map_operand_def] >> metis_tac[]) >>
  qexists_tac `Var v` >> simp[rf_map_operand_def]
QED

Triviality pure_decode_nonphi:
  pure_decode_opcode op ==> op <> PHI
Proof
  Cases_on `op` >> simp[pure_decode_opcode_def, operand_only_opcode_def]
QED

Triviality rf_rename_dda_step:
  LENGTH ys = LENGTH xs /\ (!i. i < a ==> (EL i xs).inst_opcode = PHI) /\
  (!i. a <= i /\ i < LENGTH xs ==>
     rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys) /\
     EVERY (rf_operand_in V) (EL i xs).inst_operands /\ inst_wf (EL i xs)) /\
  pure_dda_step xs p d /\ (EL p xs).inst_opcode <> PHI ==>
  pure_dda_step ys p d
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `pure_dda_step xs p d` (strip_assume_tac o REWRITE_RULE [pure_dda_step_def]) >>
  `a <= d /\ a <= p /\ d < LENGTH xs /\ p <= LENGTH xs` by
    metis_tac[pure_decode_nonphi, NOT_LESS, LESS_TRANS, LESS_IMP_LESS_OR_EQ] >>
  `!i. a <= i /\ i < LENGTH xs ==>
       rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys)` by metis_tac[] >>
  qpat_assum `!i. a <= i /\ i < LENGTH xs ==> _ /\ _ /\ _`
    (fn th => mp_tac (Q.SPEC `d` th) >> mp_tac (Q.SPEC `p` th)) >>
  simp[] >> rpt strip_tac >>
  `MEM v V` by (fs[EVERY_MEM] >> metis_tac[rf_operand_in_def]) >>
  `ALL_DISTINCT (EL d xs).inst_outputs` by metis_tac[decode_window_outputs_distinct] >>
  drule_all rf_rename_reaching_def >> strip_tac >>
  `MEM (Var (names p v)) (EL p ys).inst_operands` by metis_tac[rf_rename_operand] >>
  simp[pure_dda_step_def] >>
  `pure_decode_opcode (EL d ys).inst_opcode` by metis_tac[rf_local_step_def] >>
  simp[] >> qexists_tac `names p v` >> simp[]
QED

Triviality rf_rename_dda_path:
  (!i d. pure_dda_step xs i d /\ (EL i xs).inst_opcode <> PHI ==> pure_dda_step ys i d) ==>
  !i d. RTC (pure_dda_step xs) i d ==> (EL i xs).inst_opcode <> PHI ==>
    RTC (pure_dda_step ys) i d /\ (EL d xs).inst_opcode <> PHI
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> simp[] >>
  rpt strip_tac
  >- metis_tac[pure_dda_step_def, pure_decode_nonphi, RTC_RULES]
  >> metis_tac[pure_dda_step_def, pure_decode_nonphi]
QED

Triviality rf_read_window_rename_anchors:
  !xs k p v. anchored_before xs k p v ==>
    LENGTH ys = LENGTH xs /\ (!i. i < a ==> (EL i xs).inst_opcode = PHI) /\
    (!i. a <= i /\ i < LENGTH xs ==>
       rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys) /\
       EVERY (rf_operand_in V) (EL i xs).inst_operands /\ inst_wf (EL i xs)) /\
    k < LENGTH xs /\ (EL k xs).inst_opcode <> PHI /\
    a <= p /\ p < LENGTH xs /\ MEM v V ==>
    anchored_before ys k p (names p v)
Proof
  ho_match_mp_tac anchored_before_ind >> rpt conj_tac
  >- (rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      `(EL j xs).inst_opcode <> PHI` by (fs[] >> metis_tac[]) >>
      `!i d. pure_dda_step xs i d /\ (EL i xs).inst_opcode <> PHI ==>
             pure_dda_step ys i d` by metis_tac[rf_rename_dda_step] >>
      drule_all rf_rename_dda_path >> strip_tac >>
      `a <= u /\ a <= j /\ u < LENGTH xs /\ j < LENGTH xs` by
        metis_tac[NOT_LESS, LESS_EQ_LESS_TRANS] >>
      `names u v = names p v /\
       ~writes_between ys (names p v) (MIN u p) (MAX u p)` by
        (`p <= LENGTH xs /\ u <= LENGTH xs` by decide_tac >>
         `!i. a <= i /\ i < LENGTH xs ==>
            rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys)`
            by metis_tac[] >>
         Cases_on `u < p` >> simp[MIN_DEF, MAX_DEF] >>
         qpat_x_assum `~writes_between xs v _ _` mp_tac >>
         simp[MIN_DEF, MAX_DEF]
         >- (`u <= p` by decide_tac >>
             mp_tac (Q.SPECL [`p`, `u`] rf_window_unwritten) >> simp[] >> metis_tac[]) >>
         `p <= u` by decide_tac >>
         mp_tac (Q.SPECL [`u`, `p`] rf_window_unwritten) >> simp[] >> metis_tac[]) >>
      irule (CONJUNCT1 anchored_before_rules) >>
      qexistsl_tac [`j`, `u`] >> simp[] >>
      metis_tac[rf_local_step_def, rf_rename_operand]) >>
  rpt strip_tac >> rename1 `d < MIN k p` >>
  `a <= d /\ d < p /\ d < k /\ d < LENGTH xs /\ p <= LENGTH xs` by
    (fs[MIN_DEF, AllCaseEqs()] >> metis_tac[pure_decode_nonphi, NOT_LESS,
        LESS_TRANS, LESS_IMP_LESS_OR_EQ, LESS_EQ_LESS_TRANS]) >>
  `rf_local_step V (names d) (names (SUC d)) (EL d xs) (EL d ys) /\
   EVERY (rf_operand_in V) (EL d xs).inst_operands /\ inst_wf (EL d xs)` by metis_tac[] >>
  `ALL_DISTINCT (EL d xs).inst_outputs` by metis_tac[decode_window_outputs_distinct] >>
  `!i. a <= i /\ i < LENGTH xs ==>
       rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys)` by metis_tac[] >>
  drule_all rf_rename_reaching_def >> strip_tac >>
  irule (CONJUNCT2 anchored_before_rules) >> qexists_tac `d` >> simp[] >>
  `pure_decode_opcode (EL d ys).inst_opcode` by metis_tac[rf_local_step_def] >>
  simp[] >> gen_tac >> strip_tac >>
  `(EL d xs).inst_opcode <> PHI` by metis_tac[pure_decode_nonphi] >>
  drule_all rf_rename_operand >> strip_tac >>
  fs[EVERY_MEM] >> metis_tac[rf_operand_in_def]
QED

Triviality rf_read_window_anchored:
  LENGTH ys = LENGTH xs /\ (!i. i < a ==> (EL i xs).inst_opcode = PHI) /\
  (!i. a <= i /\ i < LENGTH xs ==>
     rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys) /\
     EVERY (rf_operand_in V) (EL i xs).inst_operands /\ inst_wf (EL i xs)) /\
  read_window_anchored xs k m ==>
  read_window_anchored ys k m
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `read_window_anchored xs k m`
    (strip_assume_tac o REWRITE_RULE [read_window_anchored_def]) >>
  `(EL k xs).inst_opcode <> PHI` by fs[] >>
  `a <= k /\ a <= m /\ k < LENGTH xs` by
    metis_tac[NOT_LESS, LESS_TRANS, LESS_IMP_LESS_OR_EQ, LESS_EQ_TRANS] >>
  `!i. a <= i /\ i < LENGTH xs ==>
     rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i ys)` by metis_tac[] >>
  `!i. a <= i /\ i < LENGTH xs ==> (EL i ys).inst_opcode = (EL i xs).inst_opcode`
    by metis_tac[rf_local_step_def] >>
  simp[read_window_anchored_def] >> conj_tac >- fs[] >>
  rpt gen_tac >> strip_tac >>
  `a <= p /\ p < LENGTH xs` by decide_tac >>
  `pure_decode_opcode (EL p xs).inst_opcode \/ (EL p xs).inst_opcode = ASSERT`
    by metis_tac[] >>
  gen_tac >> strip_tac >>
  `(EL p xs).inst_opcode <> PHI` by (fs[] >> metis_tac[pure_decode_nonphi]) >>
  `rf_local_step V (names p) (names (SUC p)) (EL p xs) (EL p ys)` by metis_tac[] >>
  drule_all rf_rename_operand >>
  disch_then (mp_tac o Q.SPEC `v`) >> simp[] >>
  disch_then (qx_choose_then `source_var` strip_assume_tac) >>
  `EVERY (rf_operand_in V) (EL p xs).inst_operands` by metis_tac[] >>
  `MEM source_var V` by
    (qpat_assum `EVERY _ _` (mp_tac o Q.SPEC `Var source_var` o REWRITE_RULE [EVERY_MEM]) >>
     simp[rf_operand_in_def]) >>
  (Cases_on `writes_between xs source_var k p`
  >- (disj1_tac >> drule writes_between_last >> strip_tac >>
      `a <= i /\ p <= LENGTH xs` by decide_tac >>
      `inst_wf (EL i xs)` by metis_tac[] >>
      `ALL_DISTINCT (EL i xs).inst_outputs` by
        (irule decode_window_outputs_distinct >> simp[] >>
         Cases_on `i = k` >- fs[] >>
         `k < i /\ i <= m` by decide_tac >>
         metis_tac[]) >>
      drule_all rf_rename_reaching_def >> strip_tac >>
      qexists_tac `i` >> simp[] >> metis_tac[]) >>
  disj2_tac >>
  `~(?i. k <= i /\ i < p /\ MEM source_var (EL i xs).inst_outputs)` by
    (strip_tac >>
     qpat_x_assum `~writes_between xs source_var k p` mp_tac >>
     simp[writes_between_def] >> qexists_tac `i` >> simp[] >> decide_tac) >>
  `anchored_before xs k p source_var` by
    (qpat_assum `!q. k < q /\ q <= m ==> _` (mp_tac o Q.SPEC `p`) >>
     simp[] >> metis_tac[]) >>
  metis_tac[rf_read_window_rename_anchors])
QED

Triviality rf_local_step_copy_shape:
  rf_local_step V f g src mid /\ rf_copy_shape mid dst ==>
  rf_local_step V f g src dst
Proof
  simp[rf_local_step_def, rf_copy_shape_def] >> metis_tac[]
QED

Triviality rf_cleanup_ordinary_shape:
  bb.bb_instructions = pre ++ tail /\
  EVERY (\inst. inst.inst_opcode = PHI) pre /\
  (tail = [] \/ (HD tail).inst_opcode <> PHI) /\
  LENGTH pre <= i /\ i < LENGTH bb.bb_instructions ==>
  rf_copy_shape (EL i bb.bb_instructions)
    (EL i (simplify_current_phi_block bb).bb_instructions)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `i < LENGTH pre + LENGTH tail` by metis_tac[LENGTH_APPEND] >>
  `i - LENGTH pre < LENGTH tail /\ LENGTH pre + (i - LENGTH pre) = i`
    by decide_tac >>
  `current_inst_no_id (EL (LENGTH pre + (i - LENGTH pre))
     (simplify_current_phi_block bb).bb_instructions) =
     current_inst_no_id (EL (i - LENGTH pre) tail)`
     by metis_tac[current_cleanup_block_ordinary_index] >>
  irule rf_no_id_copy_shape >>
  simp[EL_APPEND_EQN] >> metis_tac[]
QED

Triviality rf_phase_certificate_read_window:
  rf_phase_certificate V bb bb' d /\ read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored bb'.bb_instructions (d + k) (d + m)
Proof
  strip_tac >> drule rf_phase_certificate_length >> strip_tac >>
  qpat_x_assum `rf_phase_certificate _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rf_phase_certificate_def]) >>
  qabbrev_tac `xs = pre ++ bb.bb_instructions` >>
  `LENGTH xs = d + LENGTH bb.bb_instructions` by simp[Abbr `xs`] >>
  `read_window_anchored xs (d + k) (d + m)` by
    (mp_tac (Q.SPECL [`pre`, `bb.bb_instructions`, `k`, `m`] prepend_read_window_anchored) >>
     simp[Abbr `xs`]) >>
  drule rf_back_trace_indexed >> strip_tac >>
  `LENGTH renamed.bb_instructions = LENGTH xs` by
    (drule rf_back_trace_length >> simp[LENGTH_REVERSE]) >>
  fs[LIST_REL_EL_EQN] >>
  qspec_then `edged.bb_instructions`
    (qx_choose_then `phi_prefix` (qx_choose_then `tail` (map_every assume_tac o CONJUNCTS)))
    rf_phi_partition_exists >>
  `LENGTH phi_prefix <= LENGTH xs` by
    metis_tac[LENGTH_APPEND, LESS_EQ_ADD] >>
  `!i. i < LENGTH phi_prefix ==> (EL i xs).inst_opcode = PHI` by
    (rpt strip_tac >>
     `i < LENGTH xs` by decide_tac >>
     `(EL i edged.bb_instructions).inst_opcode = PHI` by
       (qpat_assum `edged.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
        simp[EL_APPEND_EQN] >> fs[EVERY_EL]) >>
     metis_tac[rf_copy_shape_def, rf_local_step_def]) >>
  `!i. LENGTH phi_prefix <= i /\ i < LENGTH xs ==>
     rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i bb'.bb_instructions) /\
     EVERY (rf_operand_in V) (EL i xs).inst_operands /\ inst_wf (EL i xs)` by
    (rpt gen_tac >> strip_tac >>
     `rf_local_step V (names i) (names (SUC i)) (EL i xs) (EL i edged.bb_instructions)`
        by metis_tac[rf_local_step_copy_shape] >>
     conj_tac
     >- (Cases_on `enabled`
         >- (`rf_copy_shape (EL i edged.bb_instructions)
               (EL i (simplify_current_phi_block edged).bb_instructions)` by
              (irule rf_cleanup_ordinary_shape >> metis_tac[]) >>
             fs[] >> metis_tac[rf_local_step_copy_shape]) >>
         fs[] >> metis_tac[]) >>
     fs[EVERY_EL]) >>
  `LENGTH bb'.bb_instructions = LENGTH xs` by metis_tac[] >>
  irule rf_read_window_anchored >>
  qexistsl_tac [`V`, `LENGTH phi_prefix`, `names`, `xs`] >> asm_rewrite_tac[] >>
  metis_tac[]
QED

Theorem make_ssa_current_fn_read_window_anchored:
  wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\
  lookup_block q fn.fn_blocks = SOME bb /\ read_window_anchored bb.bb_instructions k m ==>
  ?bb' d. lookup_block q fn'.fn_blocks = SOME bb' /\
    LENGTH bb'.bb_instructions = d + LENGTH bb.bb_instructions /\
    read_window_anchored bb'.bb_instructions (d + k) (d + m)
Proof
  strip_tac >> drule make_ssa_current_fn_labels >>
  disch_then (mp_tac o Q.SPEC `q` o MATCH_MP lookup_block_labels_agree) >>
  simp[] >> Cases_on `lookup_block q fn'.fn_blocks` >> simp[] >>
  drule_all rf_make_ssa_current_fn_certificate >> strip_tac >>
  qexists_tac `d` >> metis_tac[rf_phase_certificate_read_window, rf_phase_certificate_length]
QED
