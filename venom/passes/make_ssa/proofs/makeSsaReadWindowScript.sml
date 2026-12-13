Theory makeSsaReadWindow
Ancestors decodeAbortDefs readWindowTransport makeSsaRfPipeline
  makeSsaRfTransport makeSsaRfWitness makeSsaRfAssign makeSsaCurrentProps
  makeSsaCurrentCleanupShape makeSsaDefs venomWf venomInst venomExecProofs
  venomExecSemantics venomExecProps irSupply cfgWf list rich_list arithmetic relation pred_set
  makeSsaCurrentLockstep makeSsaCurrentCutInv makeSsaCurrentWfSsa o1FrameLockstep contextCodegenRel
  stateFrame venomState venomInstProps finite_map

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

Theorem rf_window_unwritten:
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
    MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==> ALL_DISTINCT i.inst_outputs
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
  `rf_local_step V (names p) (names (SUC p)) (EL p xs) (EL p ys)` by metis_tac[] >>
  qpat_assum `!q. k < q /\ q <= m ==> _` (qspec_then `p` mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac
  >- (qpat_assum `rf_local_step _ _ _ (EL p xs) (EL p ys)`
        (mp_tac o REWRITE_RULE [rf_local_step_def]) >>
      qpat_assum `pure_decode_opcode (EL p xs).inst_opcode \/ _` mp_tac >>
      rpt strip_tac >> gvs[]) >>
  gen_tac >> strip_tac >>
  `(EL p xs).inst_opcode <> PHI` by
    (strip_tac >> fs[pure_decode_opcode_def, operand_only_opcode_def]) >>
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

Theorem rf_phase_certificate_indexed:
  rf_phase_certificate V bb bb' d ==>
  ?pre a names.
    LENGTH pre = d /\ LENGTH bb'.bb_instructions = d + LENGTH bb.bb_instructions /\
    a <= LENGTH (pre ++ bb.bb_instructions) /\
    (!i. i < a ==> (EL i (pre ++ bb.bb_instructions)).inst_opcode = PHI) /\
    (!i. a <= i /\ i < LENGTH (pre ++ bb.bb_instructions) ==>
       rf_local_step V (names i) (names (SUC i))
         (EL i (pre ++ bb.bb_instructions)) (EL i bb'.bb_instructions) /\
       EVERY (rf_operand_in V) (EL i (pre ++ bb.bb_instructions)).inst_operands /\
       inst_wf (EL i (pre ++ bb.bb_instructions)))
Proof
  strip_tac >> drule rf_phase_certificate_length >> strip_tac >>
  qpat_x_assum `rf_phase_certificate _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [rf_phase_certificate_def]) >>
  qabbrev_tac `xs = pre ++ bb.bb_instructions` >>
  `LENGTH xs = d + LENGTH bb.bb_instructions` by simp[Abbr `xs`] >>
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
  qexistsl_tac [`pre`, `LENGTH phi_prefix`, `names`] >>
  gvs[Abbr `xs`] >> metis_tac[]
QED

Triviality rf_phase_certificate_read_window:
  rf_phase_certificate V bb bb' d /\ read_window_anchored bb.bb_instructions k m ==>
  read_window_anchored bb'.bb_instructions (d + k) (d + m)
Proof
  strip_tac >> drule rf_phase_certificate_indexed >> strip_tac >>
  `read_window_anchored (pre ++ bb.bb_instructions) (d + k) (d + m)` by
    (mp_tac (Q.SPECL [`pre`, `bb.bb_instructions`, `k`, `m`] prepend_read_window_anchored) >>
     simp[]) >>
  irule rf_read_window_anchored >>
  qexistsl_tac [`V`, `a`, `names`, `pre ++ bb.bb_instructions`] >>
  simp[]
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

Triviality rf_decode_step_effect:
  inst_wf i /\
  (pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  i'.inst_opcode = i.inst_opcode /\ i'.inst_outputs = MAP rename i.inst_outputs /\
  LIST_REL (\op op'. eval_operand op u = eval_operand op' t)
    i.inst_operands i'.inst_operands /\ u.vs_memory = t.vs_memory /\
  step_inst_base i u = OK u1 ==>
  (i.inst_outputs = [] /\ u1 = u /\ step_inst_base i' t = OK t) \/
  ?out result. i.inst_outputs = [out] /\ u1 = update_var out result u /\
    step_inst_base i' t = OK (update_var (rename out) result t)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode` >> fs[pure_decode_opcode_def, operand_only_opcode_def] >>
  gvs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
  gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def,
    exec_pure3_def, exec_read1_def, AllCaseEqs(), LET_THM, LIST_REL_CONS1,
    LIST_REL_CONS2, mload_def, read_memory_def] >>
  metis_tac[]
QED

Triviality rf_live_operand_values:
  rf_local_step V f g i i' /\ i.inst_opcode <> PHI /\
  u.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) i.inst_operands ==> lookup_var v u = lookup_var (f v) t) ==>
  LIST_REL (\op op'. eval_operand op u = eval_operand op' t)
    i.inst_operands i'.inst_operands
Proof
  simp[rf_local_step_def, LIST_REL_EL_EQN, EL_MAP] >>
  rpt strip_tac >>
  rename1 `j < LENGTH i.inst_operands` >>
  `MEM (EL j i.inst_operands) i.inst_operands` by simp[EL_MEM] >>
  Cases_on `EL j i.inst_operands` >>
  gvs[rf_map_operand_def, eval_operand_def]
QED

Triviality rf_live_transfer_next:
  rf_local_step V (names k) (names (SUC k)) (EL k xs) (EL k ys) /\
  (!j v. k <= j /\ j < hi /\ MEM (Var v) (EL j xs).inst_operands /\
      ~writes_between xs v k j ==> lookup_var v u = lookup_var (names k v) t) /\
  (!j. SUC k <= j /\ j < hi ==> EVERY (rf_operand_in V) (EL j xs).inst_operands) /\
  k < LENGTH xs /\
  ((EL k xs).inst_outputs = [] /\ u1 = u /\ t1 = t \/
   ?out result. (EL k xs).inst_outputs = [out] /\
     u1 = update_var out result u /\ t1 = update_var (names (SUC k) out) result t) ==>
  !j v. SUC k <= j /\ j < hi /\ MEM (Var v) (EL j xs).inst_operands /\
      ~writes_between xs v (SUC k) j ==>
    lookup_var v u1 = lookup_var (names (SUC k) v) t1
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  `MEM v V` by (fs[EVERY_MEM] >> metis_tac[rf_operand_in_def]) >>
  Cases_on `MEM v (EL k xs).inst_outputs`
  >- gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `~writes_between xs v k j` by
    (PURE_REWRITE_TAC [writes_between_def] >> strip_tac >>
     Cases_on `i = k` >- metis_tac[] >>
     `SUC k <= i` by decide_tac >>
     qpat_x_assum `~writes_between xs v (SUC k) j` mp_tac >>
     simp[writes_between_def] >> metis_tac[]) >>
  `lookup_var v u = lookup_var (names k v) t` by
    (`k <= j` by decide_tac >> metis_tac[]) >>
  `names (SUC k) v = names k v /\ ~MEM (names (SUC k) v) (EL k ys).inst_outputs`
    by metis_tac[rf_local_step_def] >>
  qpat_x_assum `_ /\ u1 = u /\ t1 = t \/ _` strip_assume_tac
  >- simp[] >>
  `(EL k ys).inst_outputs = [names (SUC k) out]` by gvs[rf_local_step_def] >>
  `names (SUC k) out <> names k v` by gvs[] >>
  gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Triviality rf_live_pure_decode_run:
  !n k u t.
    a <= k /\ k + n <= LENGTH xs /\ LENGTH xs = LENGTH ys /\
    (!j. a <= j /\ j < LENGTH xs ==>
      rf_local_step V (names j) (names (SUC j)) (EL j xs) (EL j ys) /\
      EVERY (rf_operand_in V) (EL j xs).inst_operands /\ inst_wf (EL j xs)) /\
    u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\
    (!j v. k <= j /\ j < k + n /\ MEM (Var v) (EL j xs).inst_operands /\
      ~writes_between xs v k j ==> lookup_var v u = lookup_var (names k v) t) /\
    pure_decode_run (TAKE n (DROP k xs)) u ==>
    pure_decode_run (TAKE n (DROP k ys)) t
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `k < LENGTH xs /\ k < LENGTH ys /\ k < k + SUC n` by decide_tac >>
  `TAKE (SUC n) (DROP k xs) = EL k xs :: TAKE n (DROP (SUC k) xs) /\
   TAKE (SUC n) (DROP k ys) = EL k ys :: TAKE n (DROP (SUC k) ys)` by
    (conj_tac >> simp[Once rich_listTheory.DROP_CONS_EL]) >>
  qabbrev_tac `i = EL k xs` >> qabbrev_tac `i' = EL k ys` >>
  qpat_x_assum `pure_decode_run _ u` mp_tac >>
  simp[Once pure_decode_run_def] >> disch_then assume_tac >>
  `rf_local_step V (names k) (names (SUC k)) i i' /\ inst_wf i` by metis_tac[] >>
  `i.inst_opcode <> PHI` by
    (qpat_assum `decode_fault_at i u \/ _` strip_assume_tac >>
     fs[decode_fault_at_def] >> metis_tac[pure_decode_nonphi]) >>
  `LIST_REL (\op op'. eval_operand op u = eval_operand op' t)
     i.inst_operands i'.inst_operands` by
    (irule rf_live_operand_values >> simp[] >>
     qexistsl_tac [`V`, `names k`, `names (SUC k)`] >> simp[] >>
     gen_tac >> strip_tac >>
     `~writes_between xs v k k` by (simp[writes_between_def] >> decide_tac) >>
     metis_tac[LESS_EQ_REFL]) >>
  `i'.inst_opcode = i.inst_opcode` by metis_tac[rf_local_step_def] >>
  simp[Once pure_decode_run_def] >>
  Cases_on `decode_fault_at i u`
  >- (disj1_tac >> drule_all read_window_paired_fault >> simp[]) >>
  qpat_x_assum `decode_fault_at i u \/ _` mp_tac >> simp[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?s'. step_inst_base i u = OK s' /\ _` strip_assume_tac >>
  SUBGOAL_THEN ``pure_decode_opcode i.inst_opcode \/
    MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]`` assume_tac
  >- (simp[] >> metis_tac[]) >>
  `ALL_DISTINCT i.inst_outputs` by (irule decode_window_outputs_distinct >> simp[]) >>
  `i'.inst_outputs = MAP (names (SUC k)) i.inst_outputs`
    by (qpat_assum `rf_local_step V (names k) (names (SUC k)) i i'`
      (mp_tac o cj 2 o REWRITE_RULE [rf_local_step_def]) >> fs[]) >>
  rename1 `step_inst_base i u = OK u1` >>
  mp_tac (Q.INST [`rename` |-> `names (SUC k)`, `i` |-> `i`,
     `i'` |-> `i'`, `u` |-> `u`, `t` |-> `t`, `u1` |-> `u1`]
     rf_decode_step_effect) >>
  impl_tac >- (simp[] >> metis_tac[MEM]) >>
  disch_then assume_tac >>
  SUBGOAL_THEN ``?t1. step_inst_base i' t = OK t1 /\
     (i.inst_outputs = [] /\ u1 = u /\ t1 = t \/
      ?out result. i.inst_outputs = [out] /\ u1 = update_var out result u /\
                          t1 = update_var (names (SUC k) out) result t)``
    (Q.X_CHOOSE_THEN `t1` (map_every assume_tac o CONJUNCTS))
  >- metis_tac[] >>
  disj2_tac >> conj_tac
  >- (qpat_assum `pure_decode_opcode i.inst_opcode \/ _`
        (DISJ_CASES_THEN2 assume_tac strip_assume_tac) >>
      fs[LIST_REL_EL_EQN] >> gvs[]) >>
  qexists_tac `t1` >> simp[] >>
  qpat_assum `!k u t. _ ==> pure_decode_run _ t`
    (qspecl_then [`SUC k`, `u1 with vs_inst_idx := SUC u.vs_inst_idx`,
      `t1 with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
  `n + SUC k = k + SUC n /\ a <= SUC k` by decide_tac >>
  simp[lookup_var_def] >>
  `u1.vs_labels = t1.vs_labels /\ u1.vs_memory = t1.vs_memory` by
    (qpat_assum `i.inst_outputs = [] /\ _ \/ _` strip_assume_tac >>
     gvs[update_var_def]) >>
  simp[] >>
  `!j. SUC k <= j /\ j < k + SUC n ==> a <= j /\ j < LENGTH xs` by decide_tac >>
  `!j. SUC k <= j /\ j < k + SUC n ==>
       EVERY (rf_operand_in V) (EL j xs).inst_operands` by metis_tac[] >>
  `!j v. SUC k <= j /\ j < k + SUC n /\ MEM (Var v) (EL j xs).inst_operands /\
      ~writes_between xs v (SUC k) j ==>
      lookup_var v u1 = lookup_var (names (SUC k) v) t1` by
    (mp_tac (Q.INST [`hi` |-> `k + SUC n`] rf_live_transfer_next) >>
     rpt (qpat_x_assum `Abbrev _` (SUBST_ALL_TAC o REWRITE_RULE [markerTheory.Abbrev_def])) >>
     simp[] >> impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  simp[lookup_var_def] >> impl_tac
  >- (qpat_assum `!j v. SUC k <= j /\ _ ==> lookup_var v u1 = _`
       (ACCEPT_TAC o REWRITE_RULE [lookup_var_def])) >>
  simp[]
QED

Triviality rf_live_pure_decode_suffix:
  a <= k /\ k <= LENGTH xs /\ LENGTH xs = LENGTH ys /\
  (!j. a <= j /\ j < LENGTH xs ==>
    rf_local_step V (names j) (names (SUC j)) (EL j xs) (EL j ys) /\
    EVERY (rf_operand_in V) (EL j xs).inst_operands /\ inst_wf (EL j xs)) /\
  u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\
  (!j v. k <= j /\ j < LENGTH xs /\ MEM (Var v) (EL j xs).inst_operands /\
    ~writes_between xs v k j ==> lookup_var v u = lookup_var (names k v) t) /\
  pure_decode_run (DROP k xs) u ==>
  pure_decode_run (DROP k ys) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `k + (LENGTH (xs:instruction list) - k) = LENGTH xs` by decide_tac >>
  mp_tac (Q.SPECL [`LENGTH (xs:instruction list) - k`, `k`, `u`, `t`]
    rf_live_pure_decode_run) >>
  simp[TAKE_LENGTH_TOO_LONG, LENGTH_DROP] >>
  metis_tac[]
QED

Theorem rf_live_decode_window:
  a <= k /\ k < LENGTH xs /\ LENGTH xs = LENGTH ys /\
  (!i. i < a ==> (EL i xs).inst_opcode = PHI) /\
  (!j. a <= j /\ j < LENGTH xs ==>
    rf_local_step V (names j) (names (SUC j)) (EL j xs) (EL j ys) /\
    EVERY (rf_operand_in V) (EL j xs).inst_operands /\ inst_wf (EL j xs)) /\
  u.vs_labels = t.vs_labels /\ u.vs_memory = t.vs_memory /\
  (!j v. k <= j /\ j < LENGTH xs /\ MEM (Var v) (EL j xs).inst_operands /\
    ~writes_between xs v k j ==> lookup_var v u = lookup_var (names k v) t) /\
  (if MEM (EL k xs).inst_opcode [MLOAD; ILOAD; SHA3] then
     ?m u1 out. read_window_anchored xs k m /\
       step_inst_base (EL k xs) u = OK u1 /\ (EL k xs).inst_outputs = [out] /\
       !v. pure_decode_run (TAKE (m - k) (DROP (SUC k) xs))
         (update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx)
   else pure_decode_run (DROP k xs) u) ==>
  if MEM (EL k ys).inst_opcode [MLOAD; ILOAD; SHA3] then
    ?m t1 out. read_window_anchored ys k m /\
      step_inst_base (EL k ys) t = OK t1 /\ (EL k ys).inst_outputs = [out] /\
      !v. pure_decode_run (TAKE (m - k) (DROP (SUC k) ys))
        (update_var out v t1 with vs_inst_idx := SUC t.vs_inst_idx)
  else pure_decode_run (DROP k ys) t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `i = EL k xs` >> qabbrev_tac `i' = EL k ys` >>
  `rf_local_step V (names k) (names (SUC k)) i i' /\ inst_wf i` by metis_tac[] >>
  `i'.inst_opcode = i.inst_opcode` by metis_tac[rf_local_step_def] >>
  Cases_on `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (fs[] >> irule rf_live_pure_decode_suffix >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_simp_tac bool_ss [] >>
  strip_tac >>
  `i.inst_opcode <> PHI` by (fs[] >> metis_tac[]) >>
  `LIST_REL (\op op'. eval_operand op u = eval_operand op' t)
     i.inst_operands i'.inst_operands` by
    (irule rf_live_operand_values >> simp[] >>
     qexistsl_tac [`V`, `names k`, `names (SUC k)`] >> simp[] >>
     gen_tac >> strip_tac >>
     `~writes_between xs v k k` by (simp[writes_between_def] >> decide_tac) >>
     metis_tac[LESS_EQ_REFL]) >>
  `i'.inst_outputs = MAP (names (SUC k)) i.inst_outputs`
    by (qpat_assum `rf_local_step V (names k) (names (SUC k)) i i'`
      (mp_tac o cj 2 o REWRITE_RULE [rf_local_step_def]) >> fs[]) >>
  rename1 `step_inst_base i u = OK u1` >>
  mp_tac (Q.INST [`rename` |-> `names (SUC k)`, `i` |-> `i`,
     `i'` |-> `i'`, `u` |-> `u`, `t` |-> `t`, `u1` |-> `u1`]
     rf_decode_step_effect) >>
  impl_tac >- (fs[] >> metis_tac[]) >>
  strip_tac >> gvs[GSYM DISJ_ASSOC] >>
  rename1 `step_inst_base i' t = OK (update_var (names (SUC k) out) result t)` >>
  `read_window_anchored ys k m` by
    (irule rf_read_window_anchored >> qexistsl_tac [`V`, `a`, `names`, `xs`] >> simp[]) >>
  qexists_tac `m` >>
  simp[update_var_def, FUPDATE_EQ, venom_state_fupdcanon] >>
  qx_gen_tac `value` >>
  `SUC k + (m - k) <= LENGTH (xs:instruction list) /\ a <= SUC k` by
    (fs[read_window_anchored_def] >> decide_tac) >>
  mp_tac (Q.SPECL [`m - k`, `SUC k`,
    `update_var out value u with vs_inst_idx := SUC u.vs_inst_idx`,
    `update_var (names (SUC k) (out:string)) value t with vs_inst_idx := SUC t.vs_inst_idx`]
    rf_live_pure_decode_run) >>
  `!j. SUC k <= j /\ j < LENGTH xs ==> EVERY (rf_operand_in V) (EL j xs).inst_operands`
    by metis_tac[LESS_EQ_TRANS, LESS_EQ_SUC_REFL] >>
  `!j v. SUC k <= j /\ j < LENGTH xs /\ MEM (Var v) (EL j xs).inst_operands /\
      ~writes_between xs v (SUC k) j ==>
      lookup_var v (update_var out value u) =
        lookup_var (names (SUC k) v) (update_var (names (SUC k) out) value t)` by
    (mp_tac (Q.INST [`hi` |-> `LENGTH (xs:instruction list)`, `u1` |-> `update_var out value u`,
        `t1` |-> `update_var (names (SUC k) (out:string)) value t`] rf_live_transfer_next) >>
     gvs[Abbr `i`, Abbr `i'`] >> metis_tac[]) >>
  simp[update_var_def, lookup_var_def, venom_state_fupdcanon] >>
  `!j. j < SUC k + (m - k) ==> j < LENGTH (xs:instruction list)` by decide_tac >>
  disch_then irule >>
  (conj_tac
   >- (qpat_assum `!j v. SUC k <= j /\ _ ==> lookup_var v (update_var _ _ _) = _`
        (assume_tac o SRULE [update_var_def, lookup_var_def]) >> metis_tac[]) >>
   qpat_assum `!v. pure_decode_run _ _`
     (qspec_then `value` (ACCEPT_TAC o
       SRULE [update_var_def, FUPDATE_EQ, venom_state_fupdcanon])))
QED

Triviality rf_decode_operand_values:
  inst_pair sg inst inst' /\ state_rel sg u t ==>
  inst'.inst_opcode = inst.inst_opcode /\
  LENGTH inst'.inst_outputs = LENGTH inst.inst_outputs /\
  LIST_REL (\op op'. eval_operand op u = eval_operand op' t)
    inst.inst_operands inst'.inst_operands
Proof
  strip_tac >>
  `t.vs_labels = u.vs_labels /\ vars_rel sg u t` by fs[state_rel_def, execution_frame_def] >>
  fs[inst_pair_def] >>
  drule_all LIST_REL_op_rename_eval >>
  simp[LIST_REL_EL_EQN] >> metis_tac[]
QED

Triviality rf_decode_step:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  ctx_bisim C C' /\
  current_lockstep_rel fn fn' A renamed H events T (inst,u) sg (inst',t) /\
  (pure_decode_opcode inst.inst_opcode \/
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  step_inst_base inst u = OK u1 ==>
  ?t1. step_inst_base inst' t = OK t1 /\
    u1.vs_current_bb = u.vs_current_bb /\ t1.vs_current_bb = u.vs_current_bb /\
    current_cut_inv fn A renamed H events u.vs_current_bb (SUC u.vs_inst_idx) u1 t1 /\
    out_rename_ok sg inst.inst_outputs inst'.inst_outputs
      (current_cut_sg fn A renamed H events u.vs_current_bb (SUC u.vs_inst_idx))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all current_lockstep_rel_boundary >> disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  drule_all rf_decode_operand_values >> strip_tac >>
  drule read_window_opcode >> strip_tac >>
  drule_all read_window_paired_step_ok >> strip_tac >>
  qexists_tac `t'` >>
  `step_inst 0 C inst u = OK u1 /\ step_inst 0 C' inst' t = OK t'` by
    simp[step_inst_non_invoke] >>
  `u1.vs_current_bb = u.vs_current_bb` by
    (drule_all step_preserves_control_flow >> simp[]) >>
  `t'.vs_current_bb = t.vs_current_bb` by
    (mp_tac (Q.SPECL [`0`, `C'`, `inst'`, `t`, `t'`]
      venomInstPropsTheory.step_preserves_control_flow) >> simp[]) >>
  drule_all current_lockstep_paired_steps >>
  disch_then (mp_tac o Q.SPECL [`0`, `t'`] o cj 1) >>
  gvs[state_rel_def]
QED

Triviality rf_decode_next:
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  current_lockstep_rel fn fn' A renamed H events T (inst,u) sg (inst',t) /\
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
  SUC u.vs_inst_idx < LENGTH bb.bb_instructions /\
  u1.vs_current_bb = u.vs_current_bb /\ t1.vs_current_bb = u.vs_current_bb /\
  current_cut_inv fn A renamed H events u.vs_current_bb (SUC u.vs_inst_idx) u1 t1 ==>
  ?sg1. current_lockstep_rel fn fn' A renamed H events T
    (EL (SUC u.vs_inst_idx) bb.bb_instructions,
     u1 with vs_inst_idx := SUC u.vs_inst_idx) sg1
    (EL (SUC t.vs_inst_idx) bb'.bb_instructions,
     t1 with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `SUC t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    t.vs_current_bb = u.vs_current_bb` by
    (qpat_x_assum `current_lockstep_rel _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[current_lockstep_rel_def] >> rpt strip_tac >> gvs[] >> decide_tac) >>
  `active_inst fn'
    (EL (SUC t.vs_inst_idx) bb'.bb_instructions)
    (t1 with vs_inst_idx := SUC t.vs_inst_idx)` by
    (rw[active_inst_def] >> qexists_tac `bb'` >> gvs[] >>
     metis_tac[lookup_block_MEM, lookup_block_label]) >>
  drule_all current_lockstep_paired_successor >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[current_wf_phi_context_def, wf_function_def, fn_labels_def] >>
  `active_inst fn j (u1 with vs_inst_idx := SUC u.vs_inst_idx)` by
    fs[current_lockstep_rel_def] >>
  `j = EL (SUC u.vs_inst_idx) bb.bb_instructions` by
    (mp_tac (Q.INST [`st` |-> `u1 with vs_inst_idx := SUC u.vs_inst_idx`,
       `inst` |-> `j`, `bb` |-> `bb`, `fn` |-> `fn`] active_inst_at_lookup) >> simp[]) >>
  metis_tac[]
QED

Triviality rf_decode_run:
  !n u t inst inst' sg.
    current_wf_phi_context s fn renamed s' A H events /\
    fn' = fn with fn_blocks :=
      simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
    ctx_bisim C C' /\
    current_lockstep_rel fn fn' A renamed H events T (inst,u) sg (inst',t) /\
    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    u.vs_inst_idx + n <= LENGTH bb.bb_instructions /\
    pure_decode_run (TAKE n (DROP u.vs_inst_idx bb.bb_instructions)) u ==>
    pure_decode_run (TAKE n (DROP t.vs_inst_idx bb'.bb_instructions)) t
Proof
  Induct >- simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all current_lockstep_rel_boundary >> disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  drule_all rf_decode_operand_values >> strip_tac >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    fs[current_wf_phi_context_def, wf_function_def, fn_labels_def] >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule current_phi_context_output_distinct >> simp[]) >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions /\
    t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    inst = EL u.vs_inst_idx bb.bb_instructions /\
    inst' = EL t.vs_inst_idx bb'.bb_instructions` by
    metis_tac[active_inst_at_lookup] >>
  qpat_x_assum `t.vs_inst_idx = make_ssa_pos _ _ _ _` kall_tac >>
  `DROP u.vs_inst_idx bb.bb_instructions =
      inst :: DROP (SUC u.vs_inst_idx) bb.bb_instructions /\
   DROP t.vs_inst_idx bb'.bb_instructions =
      inst' :: DROP (SUC t.vs_inst_idx) bb'.bb_instructions` by
    (asm_rewrite_tac[arithmeticTheory.ADD1] >> simp[DROP_EL_CONS]) >>
  qpat_x_assum `pure_decode_run _ u` mp_tac >>
  simp[TAKE_def, pure_decode_run_def] >>
  disch_then DISJ_CASES_TAC
  >- metis_tac[read_window_paired_fault] >>
  qpat_x_assum `_ /\ ?p. step_inst_base _ _ = OK p /\ _`
    (fn th => assume_tac (CONJUNCT1 th) >> strip_assume_tac (CONJUNCT2 th)) >>
  rename1 `step_inst_base _ u = OK u1` >>
  mp_tac rf_decode_step >> impl_tac
  >- (simp[] >> metis_tac[MEM]) >>
  strip_tac >>
  disj2_tac >> conj_tac
  >- (Cases_on `inst.inst_opcode = NOP` >>
      gvs[pure_decode_opcode_def, operand_only_opcode_def, LIST_REL_EL_EQN] >>
      metis_tac[]) >>
  qexists_tac `t1` >> conj_tac >- metis_tac[] >>
  Cases_on `n = 0` >> fs[pure_decode_run_def] >>
  `SUC u.vs_inst_idx < LENGTH bb.bb_instructions /\
    SUC u.vs_inst_idx + n <= LENGTH bb.bb_instructions` by decide_tac >>
  drule_all rf_decode_next >> strip_tac >>
  `t.vs_current_bb = u.vs_current_bb` by fs[state_rel_def] >>
  qpat_x_assum `!u t i i' sg. _`
    (qspecl_then [`u1 with vs_inst_idx := SUC u.vs_inst_idx`,
      `t1 with vs_inst_idx := SUC t.vs_inst_idx`, `EL (SUC u.vs_inst_idx) bb.bb_instructions`,
      `EL (SUC t.vs_inst_idx) bb'.bb_instructions`, `sg1`] mp_tac) >>
  gvs[]
QED

Triviality rf_decode_update_read:
  current_cut_inv fn A renamed H events q k u t /\
  out_rename_ok sg [out] [out']
    (current_cut_sg fn A renamed H events q k) ==>
  current_cut_inv fn A renamed H events q k (update_var out v u) (update_var out' v t)
Proof
  simp[current_cut_inv_def, state_rel_def, vars_rel_def, out_rename_ok_def,
       execution_frame_updates, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  strip_tac >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!a b. FLOOKUP _ a = SOME b ==> (_ /\ _ \/ _)`
        (qspecl_then [`x'`, `x`] mp_tac) >>
      simp[] >> rw[] >> metis_tac[]) >>
  rpt strip_tac >> rw[] >> metis_tac[]
QED

Theorem make_ssa_current_fn_decode_read:
  wf_function fn /\ all_reachable fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn s fn /\ ir_supply_inst_ok s /\
  make_ssa_current_fn s fn = (fn',s') /\
  current_wf_phi_context s fn renamed s' A H events /\
  fn' = fn with fn_blocks :=
    simplify_current_phis_if (blocks_have_leading_phi fn.fn_blocks) renamed /\
  ctx_bisim C C' /\
  current_lockstep_rel fn fn' A renamed H events T (inst,u) sg (inst',t) /\
  decode_read_at fn inst u ==> decode_read_at fn' inst' t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all current_lockstep_rel_boundary >> disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  drule_all rf_decode_operand_values >> strip_tac >>
  qpat_x_assum `decode_read_at fn inst u`
    (fn th => let val pair = REWRITE_RULE [decode_read_at_def] th
      in assume_tac (CONJUNCT1 pair) >> strip_assume_tac (CONJUNCT2 pair) end) >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL u.vs_inst_idx bb.bb_instructions = inst` by fs[get_instruction_def] >>
  `?m u1 out. read_window_anchored bb.bb_instructions u.vs_inst_idx m /\
    step_inst_base inst u = OK u1 /\ inst.inst_outputs = [out] /\
    !v. pure_decode_run
      (TAKE (m - u.vs_inst_idx) (DROP (SUC u.vs_inst_idx) bb.bb_instructions))
      (update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx)` by
    (qpat_x_assum `decode_abort_prefix_at bb u` mp_tac >>
     fs[decode_abort_prefix_at_def]) >>
  drule_all make_ssa_current_fn_read_window_anchored >> strip_tac >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    t.vs_inst_idx = d + u.vs_inst_idx` by
    (qpat_assum `current_lockstep_rel _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SRULE[current_lockstep_rel_def]) >>
     `old = bb` by
       (qpat_x_assum `lookup_block _ fn.fn_blocks = SOME old` mp_tac >> simp[]) >>
     `bb'' = bb'` by
       (qpat_x_assum `lookup_block _ fn'.fn_blocks = SOME bb''` mp_tac >> simp[]) >>
     `LENGTH bb'.bb_instructions = LENGTH pre + LENGTH bb.bb_instructions` by
       metis_tac[] >>
     `LENGTH pre = d` by decide_tac >>
     conj_tac >- metis_tac[] >> decide_tac) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn'.fn_blocks)` by
    (drule current_phi_context_output_distinct >> simp[]) >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    EL t.vs_inst_idx bb'.bb_instructions = inst'` by
    metis_tac[active_inst_at_lookup] >>
  `?out'. inst'.inst_outputs = [out']` by
    (Cases_on `inst'.inst_outputs` >> gvs[]) >>
  mp_tac rf_decode_step >> impl_tac
  >- (simp[] >> metis_tac[MEM]) >>
  strip_tac >>
  qpat_x_assum `t.vs_inst_idx = make_ssa_pos _ _ _ _` kall_tac >>
  `MEM inst'.inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  `get_instruction bb' t.vs_inst_idx = SOME inst'` by
    asm_simp_tac bool_ss [get_instruction_def] >>
  `decode_abort_prefix_at bb' t` suffices_by metis_tac[decode_read_at_def] >>
  `t.vs_inst_idx < LENGTH bb'.bb_instructions /\
    MEM (EL t.vs_inst_idx bb'.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]` by metis_tac[] >>
  pop_assum (fn th => PURE_REWRITE_TAC [decode_abort_prefix_at_def, th, COND_CLAUSES]) >>
  qpat_assum `EL t.vs_inst_idx bb'.bb_instructions = inst'`
    (fn th => PURE_REWRITE_TAC [th]) >>
  asm_simp_tac bool_ss [] >>
  qexistsl_tac [`d + m`, `t1`, `out'`] >>
  asm_simp_tac bool_ss [] >>
  `u.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions` by
    fs[read_window_anchored_def] >>
  `d + m - (d + u.vs_inst_idx) = m - u.vs_inst_idx /\
    SUC u.vs_inst_idx < LENGTH bb.bb_instructions /\
    SUC u.vs_inst_idx + (m - u.vs_inst_idx) <= LENGTH bb.bb_instructions` by decide_tac >>
  gen_tac >>
  `current_cut_inv fn A renamed H events u.vs_current_bb (SUC u.vs_inst_idx)
    (update_var out v u1) (update_var out' v t1)` by
    (irule rf_decode_update_read >> metis_tac[]) >>
  `(update_var out v u1).vs_current_bb = u.vs_current_bb /\
    (update_var out' v t1).vs_current_bb = u.vs_current_bb` by simp[update_var_def] >>
  drule_all rf_decode_next >> strip_tac >>
  qpat_assum `d + m - (d + u.vs_inst_idx) = m - u.vs_inst_idx`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_assum `t.vs_inst_idx = d + u.vs_inst_idx`
    (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  mp_tac (Q.SPECL [`m - u.vs_inst_idx`,
    `update_var out v u1 with vs_inst_idx := SUC u.vs_inst_idx`,
    `update_var out' v t1 with vs_inst_idx := SUC t.vs_inst_idx`,
    `EL (SUC u.vs_inst_idx) bb.bb_instructions`,
    `EL (SUC t.vs_inst_idx) bb'.bb_instructions`, `sg1`] rf_decode_run) >>
  impl_tac
  >- (rpt conj_tac >>
      gvs[update_var_def]) >>
  simp[update_var_def]
QED
