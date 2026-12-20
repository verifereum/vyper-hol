Theory loadElimFrozenStep
Ancestors
  loadElimFrozenLattice loadElimLatestJoin loadElimCaptureInvariant
  loadElimOriginHelpers loadElimPhiCapture loadElimPaddedCalls
  loadElimPaddedNoncall loadElimMemoryRel loadElimRoundNames loadElimStaticPointClosure
  loadElimLastWriter loadElimOccurrence loadElimKeyRead loadElimKeyShapeInvariant loadElimDefs
  loadElimStructuralAvailability loadElimBoundaryProvenance
  passSharedProps venomExecSemantics venomExecProps venomState venomWf venomWfProps stateFrame
  stateEquiv decodeAbortDefs decodeAbortBlock contextCodegenRel
  loadElimResultComposition o1LowerDloadForwardInversion passSimulationDefs
  venomInstructionLookup venomInst passSharedDefs finite_map list rich_list pred_set arithmetic

Theorem le_configured_decode_suffix_unchanged:
  le_configured_context ctx /\
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) ==>
  load_elim_inst ctx actions ll i = i
Proof
  strip_tac >> irule load_elim_inst_unchanged >>
  gvs[le_configured_context_def, pure_decode_opcode_def, operand_only_opcode_def,
      memory_config_def, storage_config_def, transient_config_def,
      dload_config_def, calldataload_config_def]
QED

Triviality le_revert_forward_opcode:
  revert_forward_pair bb k j /\ k <= n /\ n <= j /\ get_instruction bb n = SOME i ==>
  MEM i.inst_opcode [RETURNDATACOPY; REVERT; ASSIGN]
Proof
  strip_tac >> fs[revert_forward_pair_def] >>
  Cases_on `n = k` >> Cases_on `n = j` >> gvs[] >>
  `k < n /\ n < j` by decide_tac >> metis_tac[]
QED

Theorem le_configured_revert_forward_unchanged:
  le_configured_context ctx /\ revert_forward_pair bb k j /\
  k <= n /\ n <= j /\ get_instruction bb n = SOME i ==>
  load_elim_inst ctx actions ll i = i
Proof
  strip_tac >> drule_all le_revert_forward_opcode >> strip_tac >>
  irule load_elim_inst_unchanged >>
  gvs[le_configured_context_def, memory_config_def, storage_config_def,
      transient_config_def, dload_config_def, calldataload_config_def]
QED

Theorem le_round_decode_suffix_lookup:
  le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  t.vs_inst_idx = LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + s.vs_inst_idx /\
  get_instruction bb (SUC s.vs_inst_idx + n) = SOME i /\
  (pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) ==>
  get_instruction tb (SUC t.vs_inst_idx + n) = SOME i
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `SUC t.vs_inst_idx + n =
    LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + (SUC s.vs_inst_idx + n)` by decide_tac >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`bb` |-> `bb`, `tb` |-> `tb`, `i` |-> `i`,
    `ctx` |-> `ctx`, `fn` |-> `fn`, `g` |-> `g`, `lbl` |-> `lbl`,
    `original` |-> `original`, `result` |-> `result`, `su` |-> `su`,
    `k` |-> `SUC s.vs_inst_idx + n`] le_round_unchanged_fetch) >>
  impl_tac
  >- (simp[] >> rpt gen_tac >> irule le_configured_decode_suffix_unchanged >>
      gvs[le_configured_context_def]) >>
  simp[]
QED

Theorem le_round_revert_forward_lookup:
  le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  revert_forward_pair bb k j /\ k <= n /\ n <= j /\
  get_instruction bb n = SOME i ==>
  get_instruction tb (LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + n) = SOME i
Proof
  strip_tac >>
  mp_tac (Q.INST [`bb` |-> `bb`, `tb` |-> `tb`, `i` |-> `i`,
    `ctx` |-> `ctx`, `fn` |-> `fn`, `g` |-> `g`, `lbl` |-> `lbl`,
    `original` |-> `original`, `result` |-> `result`, `su` |-> `su`,
    `k` |-> `n`] le_round_unchanged_fetch) >>
  impl_tac
  >- (simp[] >> rpt gen_tac >>
      rename1 `load_elim_inst (ctx with lctx_dfg := graph) chosen ll i = i` >>
      mp_tac (Q.INST [`bb` |-> `bb`, `k` |-> `k`, `j` |-> `j`, `n` |-> `n`,
        `ctx` |-> `ctx with lctx_dfg := graph`, `i` |-> `i`,
        `actions` |-> `chosen`, `ll` |-> `ll`] le_configured_revert_forward_unchanged) >>
      gvs[le_configured_context_def]) >>
  simp[]
QED

Triviality le_padded_exec_through_terminator:
  !n s t.
    le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
    EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
    (!k. k <= n ==> ?i.
      get_instruction bb (s.vs_inst_idx + k) = SOME i /\
      get_instruction tb (t.vs_inst_idx + k) = SOME i /\
      i.inst_opcode <> MEMTOP /\
      (!v. MEM (Var v) i.inst_operands ==> v NOTIN G) /\
      (k = n ==> is_terminator i.inst_opcode)) ==>
    lift_result
      (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
      (padded_exec_equiv G) (padded_exec_equiv G)
      (exec_block fuel C bb s) (exec_block fuel C tb t)
Proof
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  qpat_assum `!k. k <= n ==> _` (qspec_then `0` mp_tac) >>
  SIMP_TAC bool_ss [ZERO_LESS_EQ, ADD_CLAUSES] >> strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> lookup_var v s = lookup_var v t` by
    (fs[le_padded_control_normalized, padded_exec_equiv_def] >> metis_tac[]) >>
  drule_all le_padded_same_step_normalized >>
  disch_then (qspec_then `fuel` mp_tac) >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel C i t` >>
  ONCE_REWRITE_TAC [exec_block_def] >> simp[lift_result_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[lift_result_def]
  >- (strip_tac >>
      `v.vs_halted = v'.vs_halted` by
        fs[le_padded_control_normalized, padded_exec_equiv_def, execution_frame_def] >>
      Cases_on `v'.vs_halted` >> fs[lift_result_def, le_padded_control_normalized]) >>
  strip_tac >>
  `n <> 0` by metis_tac[] >>
  qpat_x_assum `!m. m < n ==> _` (qspec_then `PRE n` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then irule >> simp[venom_state_fupdcanon] >>
  rpt strip_tac >>
  qpat_assum `!k. k <= n ==> _` (qspec_then `SUC k` mp_tac) >>
  impl_tac >- decide_tac >>
  `SUC k = n <=> k = PRE n` by decide_tac >>
  SIMP_TAC bool_ss [ADD_CLAUSES, ADD_COMM, ASSUME ``SUC k = n <=> k = PRE n``]
QED

Triviality le_padded_revert_forward_replay:
  revert_forward_pair bb k j /\ k <= s.vs_inst_idx /\ s.vs_inst_idx <= j /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN G) /\
  (!n i. s.vs_inst_idx + n <= j /\ get_instruction bb (s.vs_inst_idx + n) = SOME i ==>
    get_instruction tb (t.vs_inst_idx + n) = SOME i) ==>
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (exec_block fuel C bb s) (exec_block fuel C tb t)
Proof
  strip_tac >>
  irule le_padded_exec_through_terminator >> simp[] >>
  qexists_tac `j - s.vs_inst_idx` >> rpt strip_tac >>
  `s.vs_inst_idx + k' <= j` by decide_tac >>
  `j < LENGTH bb.bb_instructions` by fs[revert_forward_pair_def, get_instruction_def] >>
  qabbrev_tac `i = EL (s.vs_inst_idx + k') bb.bb_instructions` >>
  `get_instruction bb (s.vs_inst_idx + k') = SOME i /\ MEM i bb.bb_instructions` by
    (simp[Abbr `i`, get_instruction_def, EL_MEM] >> decide_tac) >>
  `get_instruction tb (t.vs_inst_idx + k') = SOME i` by metis_tac[] >>
  qexists_tac `i` >> simp[] >>
  `MEM i.inst_opcode [RETURNDATACOPY; REVERT; ASSIGN]` by
    (irule le_revert_forward_opcode >> qexistsl [`bb`, `j`, `k`, `s.vs_inst_idx + k'`] >>
     simp[] >> decide_tac) >>
  `!v. MEM (Var v) i.inst_operands ==> v NOTIN G` by metis_tac[] >>
  `k' = j - s.vs_inst_idx ==> is_terminator i.inst_opcode` by
    (strip_tac >>
     `k' + s.vs_inst_idx = j` by decide_tac >>
     gvs[revert_forward_pair_def, is_terminator_def]) >>
  gvs[]
QED

Theorem le_round_revert_forward_block:
  le_configured_context ctx /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lookup_block lbl (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb /\
  LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = LENGTH tb.bb_instructions + s.vs_inst_idx /\
  revert_forward_pair bb k j /\ k <= s.vs_inst_idx /\ s.vs_inst_idx <= j /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN G) ==>
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (exec_block fuel C bb s) (exec_block fuel C tb t)
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`k` |-> `k`, `j` |-> `j`] le_padded_revert_forward_replay) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  `t.vs_inst_idx + n =
    LENGTH tb.bb_instructions - LENGTH bb.bb_instructions + (s.vs_inst_idx + n)` by decide_tac >>
  `k <= s.vs_inst_idx + n` by decide_tac >>
  drule_all le_round_revert_forward_lookup >> simp[]
QED

Theorem le_padded_revert_forward_abort:
  revert_forward_pair bb k j /\ (s.vs_inst_idx = k \/ s.vs_inst_idx = j) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  (!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==> v NOTIN G) /\
  (!n i. s.vs_inst_idx + n <= j /\ get_instruction bb (s.vs_inst_idx + n) = SOME i ==>
    get_instruction tb (t.vs_inst_idx + n) = SOME i) ==>
  (?e e'. exec_block fuel C bb s = Error e /\ exec_block fuel C tb t = Error e') \/
  ?reason u v. exec_block fuel C bb s = Abort reason u /\
               exec_block fuel C tb t = Abort reason v /\ padded_exec_equiv UNIV u v
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `k < j` by fs[revert_forward_pair_def] >>
  `k <= s.vs_inst_idx /\ s.vs_inst_idx <= j` by decide_tac >>
  `revert_forward_at bb s.vs_inst_idx` by metis_tac[revert_forward_at_def] >>
  `(?e. exec_block fuel C bb s = Error e) \/
    (?reason u. exec_block fuel C bb s = Abort reason u)` by
    (Cases_on `?e. exec_block fuel C bb s = Error e` >> simp[] >>
     `terminates (exec_block fuel C bb s)` by
       (Cases_on `exec_block fuel C bb s` >> fs[terminates_def]) >>
     metis_tac[revert_forward_at_terminates_abort]) >>
  pop_assum strip_assume_tac >>
  drule_all le_padded_revert_forward_replay >>
  disch_then (qspec_then `fuel` mp_tac) >>
  Cases_on `exec_block fuel C tb t` >>
  simp[lift_result_def] >> rpt strip_tac >>
  irule le_padded_exec_widen >> qexists_tac `G` >> simp[]
QED

Theorem le_padded_abort_replay_agree:
  ((?e f. r = Error e /\ r1 = Error f) \/
   (?reason u v. r = Abort reason u /\ r1 = Abort reason v /\ padded_exec_equiv UNIV u v)) /\
  ((?e f. r = Error e /\ r2 = Error f) \/
   (?reason u v. r = Abort reason u /\ r2 = Abort reason v /\ padded_exec_equiv UNIV u v)) ==>
  (?e. r1 = Error e) \/
  ?reason u v. r1 = Abort reason u /\ r2 = Abort reason v /\ padded_exec_equiv UNIV u v
Proof
  rpt strip_tac >> gvs[] >>
  metis_tac[padded_exec_equiv_sym, padded_exec_equiv_trans]
QED

Triviality le_padded_pure_decode_run:
  !suffix s t. pure_decode_run suffix s /\
    le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
    (!i v. MEM i suffix /\ MEM (Var v) i.inst_operands ==> v NOTIN G) ==>
    pure_decode_run suffix t
Proof
  Induct >- simp[pure_decode_run_def] >> rpt gen_tac >> strip_tac >>
  `!v. MEM (Var v) h.inst_operands ==> lookup_var v s = lookup_var v t` by
    (gvs[le_padded_control_normalized, padded_exec_equiv_def] >> metis_tac[MEM]) >>
  qpat_x_assum `pure_decode_run (h::suffix) s`
    (DISJ_CASES_TAC o ONCE_REWRITE_RULE [pure_decode_run_def])
  >- (simp[Once pure_decode_run_def] >> disj1_tac >>
      fs[decode_fault_at_def] >> rename1 `h.inst_operands = [cond]` >>
      `eval_operand cond s = eval_operand cond t` by
        (irule le_padded_operand_agreement >>
         fs[le_padded_control_normalized] >> metis_tac[MEM]) >> metis_tac[]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  rename1 `step_inst_base h s = OK u` >>
  `h.inst_opcode <> MEMTOP /\ h.inst_opcode <> INVOKE` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def] >>
  `?v. step_inst_base h t = OK v /\ le_padded_control G
       (u with vs_inst_idx := 0) (v with vs_inst_idx := 0)` by
    (mp_tac (Q.INST [`V` |-> `G`, `i` |-> `h`, `fuel` |-> `0`,
      `C` |-> `ARB with ctx_functions := []`] le_padded_same_step_normalized) >>
     Cases_on `step_inst_base h t` >> simp[step_inst_non_invoke, lift_result_def]) >>
  simp[Once pure_decode_run_def] >> disj2_tac >> simp[] >>
  first_x_assum irule >> simp[] >>
  conj_tac >- metis_tac[MEM] >>
  qexists `u with vs_inst_idx := SUC s.vs_inst_idx` >> simp[]
QED

Theorem le_padded_decode_suffix_block:
  pure_decode_run suffix s /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!i v. MEM i suffix /\ MEM (Var v) i.inst_operands ==> v NOTIN G) /\
  (!n. n < LENGTH suffix /\
    (pure_decode_opcode (EL n suffix).inst_opcode \/ (EL n suffix).inst_opcode = ASSERT) ==>
    get_instruction tb (t.vs_inst_idx + n) = SOME (EL n suffix)) ==>
  ?v. exec_block fuel C tb t = Abort Revert_abort v /\
      v = revert_state (set_returndata []
        (t with <|vs_vars := v.vs_vars; vs_inst_idx := v.vs_inst_idx|>))
Proof
  strip_tac >>
  drule_all le_padded_pure_decode_run >> strip_tac >>
  mp_tac (Q.INST [`bb` |-> `tb`, `ctx` |-> `C`, `fuel` |-> `fuel`]
    pure_decode_run_exec_block) >>
  disch_then (qspecl_then [`suffix`, `t`] mp_tac) >>
  simp[] >> metis_tac[ADD_COMM]
QED

Triviality le_padded_decode_read_replay:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn i s /\
  get_instruction tb t.vs_inst_idx = SOME target /\
  ~is_terminator target.inst_opcode /\
  i.inst_outputs = [out] /\ step_inst fuel C target t = OK (update_var out w t) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!inst v. MEM inst bb.bb_instructions /\ MEM (Var v) inst.inst_operands ==>
    v NOTIN G) /\
  (!n inst. get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
    (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) ==>
    get_instruction tb (SUC t.vs_inst_idx + n) = SOME inst) ==>
  ?u v. exec_block fuel C bb s = Abort Revert_abort u /\
        exec_block fuel C tb t = Abort Revert_abort v /\
        padded_exec_equiv UNIV u v
Proof
  strip_tac >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `C`]
    (qx_choose_then `readout` (qx_choose_then `readword` strip_assume_tac))) >>
  `readout = out` by metis_tac[CONS_11] >>
  qpat_x_assum `readout = out` SUBST_ALL_TAC >>
  drule_all decode_read_exec_block >>
  disch_then (qspecl_then [`fuel`, `C`] strip_assume_tac) >>
  rename1 `exec_block fuel C bb s = Abort Revert_abort u` >>
  qabbrev_tac `suffix = DROP (SUC s.vs_inst_idx) bb.bb_instructions` >>
  qabbrev_tac `next = update_var out w t with vs_inst_idx := SUC t.vs_inst_idx` >>
  `le_padded_control G (update_var out w (s with vs_inst_idx := 0))
       (update_var out w (t with vs_inst_idx := 0))` by
    metis_tac[le_padded_control_update_var] >>
  mp_tac (Q.INST [`suffix` |-> `suffix`, `G` |-> `G`,
    `s` |-> `update_var out w s with vs_inst_idx := SUC s.vs_inst_idx`, `t` |-> `next`,
    `tb` |-> `tb`, `C` |-> `C`, `fuel` |-> `fuel`]
    le_padded_decode_suffix_block) >>
  impl_tac
  >- (conj_tac >- metis_tac[] >>
      conj_tac >- fs[Abbr `next`, update_var_def] >>
      conj_tac >- (fs[Abbr `suffix`] >> metis_tac[MEM_DROP_IMP]) >>
      qx_gen_tac `n` >> strip_tac >>
      `SUC s.vs_inst_idx + n < LENGTH bb.bb_instructions` by
        fs[Abbr `suffix`, LENGTH_DROP] >>
      `get_instruction bb (SUC s.vs_inst_idx + n) = SOME (EL n suffix)` by
        (simp[Abbr `suffix`, get_instruction_def, EL_DROP] >>
         metis_tac[ADD_COMM]) >>
      fs[Abbr `next`] >> metis_tac[]) >>
  disch_then (qx_choose_then `v` strip_assume_tac) >>
  `exec_block fuel C tb
      (update_var out w t with vs_inst_idx := SUC t.vs_inst_idx) =
    Abort Revert_abort v` by fs[Abbr `next`] >>
  `exec_block fuel C tb t = Abort Revert_abort v` by
    (once_rewrite_tac[exec_block_def] >> simp[]) >>
  qexistsl [`u`, `v`] >> simp[] >>
  qpat_x_assum `u = revert_state _` (mp_tac o
    REWRITE_RULE[venom_state_component_equality]) >>
  qpat_x_assum `v = revert_state _` (mp_tac o
    REWRITE_RULE[venom_state_component_equality]) >>
  fs[le_padded_control_normalized, padded_exec_equiv_def] >>
  simp[Abbr `next`, revert_state_def, set_returndata_def, update_var_def,
      execution_frame_def, read_memory_def, venom_state_fupdcanon] >>
  strip_tac >> strip_tac >> gvs[read_memory_def]
QED

Theorem le_padded_decode_assign_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn i s /\
  get_instruction tb t.vs_inst_idx = SOME (mk_assign_inst i src) /\
  eval_operand src t = SOME w /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!inst v. MEM inst bb.bb_instructions /\ MEM (Var v) inst.inst_operands ==>
    v NOTIN G) /\
  (!n inst. get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
    (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) ==>
    get_instruction tb (SUC t.vs_inst_idx + n) = SOME inst) ==>
  ?u v. exec_block fuel C bb s = Abort Revert_abort u /\
        exec_block fuel C tb t = Abort Revert_abort v /\
        padded_exec_equiv UNIV u v
Proof
  strip_tac >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `C`] strip_assume_tac) >>
  `step_inst fuel C (mk_assign_inst i src) t = OK (update_var out w t)` by
    metis_tac[mk_assign_inst_correct] >>
  `~is_terminator (mk_assign_inst i src).inst_opcode` by
    simp[mk_assign_inst_def, is_terminator_def] >>
  drule_all le_padded_decode_read_replay >> simp[]
QED

Theorem le_padded_decode_unchanged_block:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  decode_read_at fn i s /\
  get_instruction tb t.vs_inst_idx = SOME i /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  (!inst v. MEM inst bb.bb_instructions /\ MEM (Var v) inst.inst_operands ==>
    v NOTIN G) /\
  (!n inst. get_instruction bb (SUC s.vs_inst_idx + n) = SOME inst /\
    (pure_decode_opcode inst.inst_opcode \/ inst.inst_opcode = ASSERT) ==>
    get_instruction tb (SUC t.vs_inst_idx + n) = SOME inst) ==>
  ?u v. exec_block fuel C bb s = Abort Revert_abort u /\
        exec_block fuel C tb t = Abort Revert_abort v /\
        padded_exec_equiv UNIV u v
Proof
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
    MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by
    metis_tac[decode_read_at_def, optionTheory.SOME_11] >>
  `MEM i bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `i.inst_opcode <> MEMTOP /\ i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[is_terminator_def]) >>
  `!v. MEM (Var v) i.inst_operands ==> lookup_var v s = lookup_var v t` by
    (fs[le_padded_control_normalized, padded_exec_equiv_def] >> metis_tac[]) >>
  drule_all decode_read_suffix >>
  disch_then (qspecl_then [`fuel`, `C`] strip_assume_tac) >>
  drule_all le_padded_same_step_normalized >>
  disch_then (qspec_then `fuel` mp_tac) >>
  Cases_on `step_inst fuel C i t` >> simp[lift_result_def] >> strip_tac >>
  rename1 `step_inst fuel C i t = OK q` >>
  `step_inst_base i t = OK q` by
    (qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
       qpat_assum `step_inst fuel C i t = OK q`
         (ACCEPT_TAC o REWRITE_RULE [MATCH_MP
           (Q.SPECL [`fuel`, `C`, `i`, `t`] step_inst_non_invoke) th]))) >>
  mp_tac (Q.INST [`inst` |-> `i`, `s` |-> `t`, `t` |-> `q`] decode_read_step_result) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `word` assume_tac) >>
  `step_inst fuel C i t = OK (update_var out word t)` by metis_tac[] >>
  drule_all le_padded_decode_read_replay >> simp[]
QED

Theorem le_round_body_rewrites_exempt_abort:
  le_round_body_rewrites fn out /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb out.fn_blocks = SOME tb /\
  LENGTH bb.bb_instructions <= LENGTH tb.bb_instructions /\
  t.vs_inst_idx + LENGTH bb.bb_instructions = s.vs_inst_idx + LENGTH tb.bb_instructions /\
  mem_check_exempt fn i s /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  (!j v. MEM j bb.bb_instructions /\ MEM (Var v) j.inst_operands ==> v NOTIN G) /\
  (!op. get_instruction tb t.vs_inst_idx = SOME (mk_assign_inst i op) ==>
    ?w. eval_operand op t = SOME w) ==>
  (?e e'. exec_block fuel C bb s = Error e /\ exec_block fuel C tb t = Error e') \/
  ?reason u v. exec_block fuel C bb s = Abort reason u /\
               exec_block fuel C tb t = Abort reason v /\ padded_exec_equiv UNIV u v
Proof
  strip_tac >>
  `!n j. get_instruction bb (s.vs_inst_idx + n) = SOME j ==>
    ?j'. get_instruction tb (t.vs_inst_idx + n) = SOME j' /\ le_round_inst_rewrite j j'` by
    (rpt strip_tac >> irule le_round_body_rewrite_at >>
     qexistsl [`bb`, `fn`, `s.vs_current_bb`, `s.vs_inst_idx + n`, `out`] >>
     conj_tac >- first_assum ACCEPT_TAC >> simp[] >> decide_tac) >>
  fs[mem_check_exempt_def]
  >- suspend "forward" >> suspend "decode"
QED

Resume le_round_body_rewrites_exempt_abort[forward]:
  `?k last. revert_forward_pair bb k last /\
     (s.vs_inst_idx = k \/ s.vs_inst_idx = last)` by
    (fs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[optionTheory.SOME_11]) >>
  `k <= s.vs_inst_idx` by fs[revert_forward_pair_def] >>
  `!n j. s.vs_inst_idx + n <= last /\ get_instruction bb (s.vs_inst_idx + n) = SOME j ==>
     get_instruction tb (t.vs_inst_idx + n) = SOME j` by
    (rpt strip_tac >>
     `MEM j.inst_opcode [RETURNDATACOPY; REVERT; ASSIGN]` by
       (irule le_revert_forward_opcode >> qexistsl [`bb`, `last`, `k`, `s.vs_inst_idx + n`] >>
        simp[] >> decide_tac) >>
     qpat_assum `!n j. get_instruction bb (n + s.vs_inst_idx) = SOME j ==> _`
       (qspecl_then [`n`, `j`] mp_tac) >>
     impl_tac >- metis_tac[ADD_COMM] >> strip_tac >> gvs[]) >>
  match_mp_tac (Q.INST [`k` |-> `k`, `j` |-> `last`] le_padded_revert_forward_abort) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]
QED

Resume le_round_body_rewrites_exempt_abort[decode]:
  `!n j. get_instruction bb (SUC s.vs_inst_idx + n) = SOME j /\
    (pure_decode_opcode j.inst_opcode \/ j.inst_opcode = ASSERT) ==>
    get_instruction tb (SUC t.vs_inst_idx + n) = SOME j` by suspend "suffix" >>
  `get_instruction bb s.vs_inst_idx = SOME i /\ MEM i.inst_opcode [MLOAD; ILOAD; SHA3]` by
    (fs[decode_read_at_def] >> metis_tac[optionTheory.SOME_11]) >>
  `get_instruction tb t.vs_inst_idx = SOME i \/
   ?op. get_instruction tb t.vs_inst_idx = SOME (mk_assign_inst i op)` by
    (qpat_assum `!n j. get_instruction bb (n + s.vs_inst_idx) = SOME j ==> _`
      (qspecl_then [`0`, `i`] mp_tac) >> impl_tac >- simp[] >> strip_tac >> gvs[] >>
     metis_tac[]) >>
  (disj2_tac >> qexists `Revert_abort`)
  >- (match_mp_tac (Q.INST [`G` |-> `G`, `fn` |-> `fn`, `i` |-> `i`]
        le_padded_decode_unchanged_block) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!op. get_instruction tb t.vs_inst_idx = _ ==> _` drule >> strip_tac >>
  match_mp_tac (Q.INST [`G` |-> `G`, `fn` |-> `fn`, `i` |-> `i`, `src` |-> `op`,
    `w` |-> `w`] le_padded_decode_assign_block) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume le_round_body_rewrites_exempt_abort[suffix]:
  rpt strip_tac >>
  (qpat_assum `!n j. get_instruction bb (n + s.vs_inst_idx) = _ ==> _`
     (qspecl_then [`SUC n`, `j`] mp_tac) >>
   `SUC n + s.vs_inst_idx = SUC s.vs_inst_idx + n /\
    SUC n + t.vs_inst_idx = SUC t.vs_inst_idx + n` by decide_tac >>
   impl_tac >- asm_rewrite_tac[] >>
   qpat_assum `SUC n + t.vs_inst_idx = _` (fn th => PURE_REWRITE_TAC [th]) >>
   strip_tac >> gvs[pure_decode_opcode_def, operand_only_opcode_def])
QED
Finalise le_round_body_rewrites_exempt_abort

Theorem le_frozen_selected_capture:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
  fn_entry_label fn = fn_entry_label original /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\ result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_latest_captures m ctx (cfg_analyze original) result actions sites demanded es t /\
  phi_action_lookup selected i.inst_id = SOME out /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) ==>
  ?before join u p after w.
    es = before ++ PhiOcc join u p :: after /\
    join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
    (!b x y. MEM (PhiOcc b x y) after ==> b.bb_label <> join.bb_label) /\
    eval_operand (Var out) t = SOME w /\
    (demanded before u key ==> le_key_read_at (sites before u) ctx.lctx_addr_space key u = SOME w)
Proof
  strip_tac >> drule phi_action_lookup_member >> strip_tac >>
  `MEM pa actions` by fs[SUBSET_DEF] >>
  `?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  drule compute_phi_action_origin >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  `MEM pa (FST (collect_phi_actions su m visit (cfg_analyze original)
     (load_analyze ctx original) original fn))` by metis_tac[] >>
  drule_all le_reached_collected_action_latest_join >> strip_tac >>
  qpat_assum `es = _`
    (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  rename1 `es = before ++ PhiOcc join u p :: after` >>
  qpat_x_assum `le_latest_captures _ _ _ _ _ _ _ _ _`
    (mp_tac o PURE_REWRITE_RULE [le_latest_captures_def]) >>
  disch_then (qspecl_then [`pa`, `key`, `s.vs_current_bb`, `i`, `recv`, `recv'`,
    `before`, `join`, `u`, `p`, `after`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qexistsl [`before`, `join`, `u`, `p`, `after`, `w`] >>
  simp[eval_operand_def] >> metis_tac[]
QED

Theorem le_frozen_phi_load_read:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
  fn_entry_label fn = fn_entry_label original /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t /\
  FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME vs /\
  1 < LENGTH vs /\ phi_action_lookup selected i.inst_id = SOME out /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\
      eval_operand (Var out) t = SOME w
Proof
  strip_tac >> drule_all le_frozen_selected_capture >> simp[SF ETA_ss] >> strip_tac >>
  qpat_assum `es = _` (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o PURE_REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`es`, `i`, `s`, `bb`, `orig`, `n`, `key`, `vs`,
    `before`, `join`, `u`, `p`, `after`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  simp[SF ETA_ss] >> metis_tac[]
QED

Theorem le_frozen_singleton_operand_available:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  fn_entry_label original = SOME s0.vs_current_bb /\
  le_occ_prefix C original s0 h i s /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx original) s.vs_current_bb s.vs_inst_idx)) key = SOME [op] /\
  padded_exec_equiv G s t /\ DISJOINT G (set (fn_all_vars original)) ==>
  ?w. eval_operand op t = SOME w
Proof
  strip_tac >>
  `?w. eval_operand op s = SOME w` by
    (irule le_occ_prefix_singleton_available_structural >>
     qexistsl [`C`, `ctx`, `h`, `original`, `i`, `key`, `s0`] >>
     simp[le_analyze_accumulating_fixpoint]) >>
  `?bb. lookup_block s.vs_current_bb original.fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions` by
    metis_tac[le_occ_prefix_active, le_active_inst_lookup] >>
  `eval_operand op s = eval_operand op t` by
    (irule le_padded_operand_agreement >> reverse conj_tac
     >- (qexists `G` >> first_assum ACCEPT_TAC) >>
     rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_analyze_point_var_source >> simp[] >>
        qexistsl [`bb`, `ctx`, `key`, `s.vs_current_bb`, `s.vs_inst_idx`, `[op]`] >> simp[]) >>
     fs[IN_DISJOINT, padded_exec_equiv_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem le_frozen_singleton_load_read:
  wf_function original /\ n <= LENGTH orig.bb_instructions /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx original) s.vs_current_bb n)) key = SOME [op] /\
  padded_exec_equiv G s t /\ DISJOINT G (set (fn_all_vars original)) ==>
  ?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w
Proof
  strip_tac >>
  `eval_operand op s = eval_operand op t` by
    (irule le_padded_operand_agreement >> reverse conj_tac
     >- (qexists `G` >> first_assum ACCEPT_TAC) >> rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_analyze_point_var_source >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl [`orig`, `ctx`, `key`, `s.vs_current_bb`, `n`, `[op]`] >>
        fs[]) >>
     fs[DISJOINT_DEF, EXTENSION, padded_exec_equiv_def] >> metis_tac[]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`es`, `i`, `s`, `bb`, `orig`, `n`, `key`, `op`] mp_tac) >>
  simp[SF ETA_ss] >> metis_tac[]
QED

Theorem le_frozen_load_assign:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  n < LENGTH orig.bb_instructions /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  DISJOINT G (set (fn_all_vars original)) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  (FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME [op] \/
   (?vs phi_out. FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n))
        key = SOME vs /\ 1 < LENGTH vs /\
      phi_action_lookup selected i.inst_id = SOME phi_out /\ op = Var phi_out)) /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) ==>
  ?u v. step_inst fuel C i s = OK u /\
        step_inst fuel C (mk_assign_inst i op) t = OK v /\
        le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
        u.vs_inst_idx = s.vs_inst_idx /\ v.vs_inst_idx = t.vs_inst_idx
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `padded_exec_equiv G s t` by
    metis_tac[le_padded_control_normalized] >>
  `?w. le_key_read ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w` by
    (qpat_x_assum `_ \/ (?vs phi_out. _)` strip_assume_tac
     >- (qpat_assum `result = load_analyze ctx original`
           (fn th => rule_assum_tac (PURE_REWRITE_RULE [th])) >>
         `n <= LENGTH orig.bb_instructions` by decide_tac >>
         drule_all le_frozen_singleton_load_read >> simp[]) >>
     qpat_x_assum `op = Var phi_out` SUBST_ALL_TAC >>
     drule_all le_frozen_phi_load_read >> simp[]) >>
  pop_assum strip_assume_tac >>
  `!v. addr = Var v ==> v IN names` by
    (rpt strip_tac >>
     `MEM i bb.bb_instructions /\ MEM bb fn.fn_blocks` by
       metis_tac[EL_MEM, lookup_block_MEM] >>
     fs[SUBSET_DEF] >> metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars, MEM]) >>
  `!v. key = LK_Op (Var v) ==> v IN names` by
    (rpt strip_tac >>
     `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
     `MEM orig original.fn_blocks /\ orig.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     `fn_reachable original orig.bb_label` by
       (`bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
        fs[fn_reachable_def] >> metis_tac[]) >>
     `?values. FLOOKUP (unwrap_load_lattice
         (df_at NONE (load_analyze ctx original) orig.bb_label n))
         (LK_Op (Var v)) = SOME values` by metis_tac[] >>
     `n <= LENGTH orig.bb_instructions` by decide_tac >>
     drule_all le_frozen_point_key_var_source >> fs[SUBSET_DEF]) >>
  drule_all le_frozen_visit_source_load >>
  disch_then (qspec_then `fuel` assume_tac) >>
  `step_inst fuel C (mk_assign_inst i op) t = OK (update_var out w t)` by
    (irule mk_assign_inst_correct >> simp[]) >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  `le_padded_control G (update_var out w (s with vs_inst_idx := 0))
      (update_var out w (t with vs_inst_idx := 0))` by
    metis_tac[le_padded_control_update_var] >>
  fs[update_var_def]
QED

Theorem le_frozen_phi_load_read_at:
  wf_function original /\ wf_function fn /\ fn_inst_wf fn /\
  fn_labels fn = fn_labels original /\ cfg_analyze fn = cfg_analyze original /\
  fn_entry_label fn = fn_entry_label original /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    sites demanded es t /\
  FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME vs /\
  1 < LENGTH vs /\ phi_action_lookup selected i.inst_id = SOME out /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) /\
  demanded es s key /\
  (!before join u p after.
    es = before ++ PhiOcc join u p :: after /\
    join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
    (!b x y. MEM (PhiOcc b x y) after ==> b.bb_label <> join.bb_label) ==>
    demanded before u key) ==>
  ?w. le_key_read_at (sites es s) ctx.lctx_addr_space key s = SOME w /\
      eval_operand (Var out) t = SOME w
Proof
  strip_tac >> drule_all le_frozen_selected_capture >> strip_tac >>
  qpat_assum `es = _` (assume_tac o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o PURE_REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`es`, `i`, `s`, `bb`, `orig`, `n`, `key`, `vs`,
    `before`, `join`, `u`, `p`, `after`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  metis_tac[]
QED

Theorem le_frozen_singleton_load_read_at:
  wf_function original /\ n <= LENGTH orig.bb_instructions /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space (load_analyze ctx original) s0 /\
  FLOOKUP (unwrap_load_lattice
    (df_at NONE (load_analyze ctx original) s.vs_current_bb n)) key = SOME [op] /\
  demanded es s key /\ padded_exec_equiv G s t /\ DISJOINT G (set (fn_all_vars original)) ==>
  ?w. le_key_read_at (sites es s) ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w
Proof
  strip_tac >>
  `eval_operand op s = eval_operand op t` by
    (irule le_padded_operand_agreement >> reverse conj_tac
     >- (qexists `G` >> first_assum ACCEPT_TAC) >> rpt strip_tac >>
     `MEM v (fn_all_vars original)` by
       (irule le_analyze_point_var_source >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl [`orig`, `ctx`, `key`, `s.vs_current_bb`, `n`, `[op]`] >>
        fs[]) >>
     fs[DISJOINT_DEF, EXTENSION, padded_exec_equiv_def] >> metis_tac[]) >>
  qpat_x_assum `le_frozen_lattice_sound _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [le_frozen_lattice_sound_def]) >>
  disch_then (qspecl_then [`es`, `i`, `s`, `bb`, `orig`, `n`, `key`, `op`] mp_tac) >>
  metis_tac[]
QED

Theorem le_frozen_load_assign_at:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_state fn s0 /\
  le_occ_prefix C fn s0 es i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  n < LENGTH orig.bb_instructions /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn sites demanded
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    sites demanded es t /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  DISJOINT G (set (fn_all_vars original)) /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  i.inst_opcode = ctx.lctx_config.lc_load /\ i.inst_operands = [addr] /\
  i.inst_outputs = [out] /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i /\
  (FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME [op] \/
   (?vs phi_out. FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n))
        key = SOME vs /\ 1 < LENGTH vs /\
      phi_action_lookup selected i.inst_id = SOME phi_out /\ op = Var phi_out)) /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result key
      s.vs_current_bb i = SOME (pa,recv')) /\
  demanded es s key /\
  (!vs before join u p after.
    FLOOKUP (unwrap_load_lattice (df_at NONE result s.vs_current_bb n)) key = SOME vs /\
    1 < LENGTH vs /\ es = before ++ PhiOcc join u p :: after /\
    join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
    (!b x y. MEM (PhiOcc b x y) after ==> b.bb_label <> join.bb_label) ==>
    demanded before u key) /\
  (!ml a. key = LK_Loc ml /\ eval_operand addr s = SOME a ==>
    le_location_range (sites es s) ml (w2n a) (addr_space_word_scale ctx.lctx_addr_space)) ==>
  ?u v. step_inst fuel C i s = OK u /\
        step_inst fuel C (mk_assign_inst i op) t = OK v /\
        le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0) /\
        u.vs_inst_idx = s.vs_inst_idx /\ v.vs_inst_idx = t.vs_inst_idx
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >>
  `fn_entry_label fn = SOME s0.vs_current_bb` by fs[o1PassLiftTheory.fn_entry_state_def] >>
  `padded_exec_equiv G s t` by
    metis_tac[le_padded_control_normalized] >>
  `?w. le_key_read_at (sites es s) ctx.lctx_addr_space key s = SOME w /\ eval_operand op t = SOME w` by
    (qpat_x_assum `_ \/ (?vs phi_out. _)` strip_assume_tac
     >- (qpat_assum `result = load_analyze ctx original`
           (fn th => rule_assum_tac (PURE_REWRITE_RULE [th])) >>
         `n <= LENGTH orig.bb_instructions` by decide_tac >>
         drule_all le_frozen_singleton_load_read_at >> simp[]) >>
     qpat_x_assum `op = Var phi_out` SUBST_ALL_TAC >>
     `!before join u p after.
       es = before ++ PhiOcc join u p :: after /\
       join.bb_label = find_join_block (cfg_analyze original) {} s.vs_current_bb /\
       (!b x y. MEM (PhiOcc b x y) after ==> b.bb_label <> join.bb_label) ==>
       demanded before u key` by metis_tac[] >>
     drule_all le_frozen_phi_load_read_at >> simp[]) >>
  pop_assum strip_assume_tac >>
  `!v. addr = Var v ==> v IN names` by
    (rpt strip_tac >>
     `MEM i bb.bb_instructions /\ MEM bb fn.fn_blocks` by
       metis_tac[EL_MEM, lookup_block_MEM] >>
     fs[SUBSET_DEF] >> metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars, MEM]) >>
  `!v. key = LK_Op (Var v) ==> v IN names` by
    (rpt strip_tac >>
     `fn_reachable fn bb.bb_label` by metis_tac[le_occ_prefix_reachable] >>
     `MEM orig original.fn_blocks /\ orig.bb_label = s.vs_current_bb` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     `fn_reachable original orig.bb_label` by
       (`bb.bb_label = s.vs_current_bb` by metis_tac[lookup_block_label] >>
        fs[fn_reachable_def] >> metis_tac[]) >>
     `?values. FLOOKUP (unwrap_load_lattice
         (df_at NONE (load_analyze ctx original) orig.bb_label n))
         (LK_Op (Var v)) = SOME values` by metis_tac[] >>
     `n <= LENGTH orig.bb_instructions` by decide_tac >>
     drule_all le_frozen_point_key_var_source >> fs[SUBSET_DEF]) >>
  drule_all le_frozen_visit_source_load_at >>
  disch_then (qspec_then `fuel` assume_tac) >>
  `step_inst fuel C (mk_assign_inst i op) t = OK (update_var out w t)` by
    (irule mk_assign_inst_correct >> simp[]) >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  `le_padded_control G (update_var out w (s with vs_inst_idx := 0))
      (update_var out w (t with vs_inst_idx := 0))` by
    metis_tac[le_padded_control_update_var] >>
  fs[update_var_def]
QED

Theorem le_visited_inst_changed:
  load_elim_inst (ctx with lctx_dfg := live) selected ll i = j /\ j <> i /\
  key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i ==>
  (?addr out op. i.inst_opcode = ctx.lctx_config.lc_load /\
    i.inst_operands = [addr] /\ i.inst_outputs = [out] /\ j = mk_assign_inst i op /\
    (FLOOKUP (unwrap_load_lattice ll) key = SOME [op] \/
     (?vs phi_out. FLOOKUP (unwrap_load_lattice ll) key = SOME vs /\ 1 < LENGTH vs /\
        phi_action_lookup selected i.inst_id = SOME phi_out /\ op = Var phi_out))) \/
  (ctx.lctx_config.lc_store = SOME i.inst_opcode /\ j = mk_nop_inst i)
Proof
  strip_tac >> drule_all load_elim_inst_changed >>
  simp[] >> disch_then strip_assume_tac
  >- (DISJ1_TAC >> qexistsl [`addr`, `out`, `v`] >> simp[])
  >- (DISJ1_TAC >> qexistsl [`addr`, `out`, `Var phi_out`] >> simp[] >>
      DISJ2_TAC >> qexistsl [`vs`, `phi_out`] >> simp[]) >>
  DISJ2_TAC >> simp[]
QED

Theorem le_frozen_visited_step:
  wf_function original /\ fn_inst_wf original /\ le_reachable_ssa original /\
  wf_function fn /\ fn_inst_wf fn /\ le_reachable_ssa fn /\
  fn_cfg_edge fn = fn_cfg_edge original /\ fn_labels fn = fn_labels original /\
  cfg_analyze fn = cfg_analyze original /\ fn_entry_label fn = fn_entry_label original /\
  fn_entry_label original = SOME os0.vs_current_bb /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  (!ob bb. MEM ob original.fn_blocks /\ MEM bb fn.fn_blocks /\ ob.bb_label = bb.bb_label ==>
    LENGTH ob.bb_instructions <= LENGTH bb.bb_instructions /\
    !k. k < LENGTH ob.bb_instructions ==>
      (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
        bb.bb_instructions).inst_outputs = (EL k ob.bb_instructions).inst_outputs /\
      !u. def_available_at original ob (SOME (EL k ob.bb_instructions)) u ==>
          def_available_at fn bb
            (SOME (EL (LENGTH bb.bb_instructions - LENGTH ob.bb_instructions + k)
              bb.bb_instructions)) u) /\
  le_occ_prefix C original os0 oes oi os /\ le_occ_prefix C fn s0 es i s /\
  LIST_REL (\oe e. le_frozen_occ_coordinates original fn oe e /\
    padded_exec_equiv H (le_occ_post oe) (le_occ_post e)) oes es /\
  padded_exec_equiv H os s /\ DISJOINT H (set (fn_all_vars original)) /\
  os.vs_current_bb = s.vs_current_bb /\ os.vs_inst_idx = n /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s.vs_current_bb original.fn_blocks = SOME orig /\
  s.vs_inst_idx = LENGTH bb.bb_instructions - LENGTH orig.bb_instructions + n /\
  n < LENGTH orig.bb_instructions /\ s.vs_inst_idx < LENGTH bb.bb_instructions /\
  i = EL s.vs_inst_idx bb.bb_instructions /\
  le_configured_context ctx /\ ctx.lctx_dfg = dfg_build_function original /\
  (!v. bp_get_ptrs ctx.lctx_bp v = []) /\ wf_alias_sets ctx.lctx_aliases /\
  result = load_analyze ctx original /\
  actions = FST (collect_phi_actions su m visit (cfg_analyze original) result original fn) /\
  le_frozen_lattice_sound C original fn (\h s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T)
    ctx.lctx_addr_space result s0 /\
  le_latest_captures m ctx (cfg_analyze original) result actions
    (\_ s aid. FLOOKUP s.vs_allocas aid) (\_ _ _. T) es t /\
  le_load_copy_graph ctx fn graph /\ le_copy_graph_sound graph es /\
  le_phi_sink_graph graph live names rename /\ INJ rename names UNIV /\
  set (fn_all_vars original) SUBSET names /\ set (fn_all_vars fn) SUBSET names /\
  DISJOINT G names /\
  le_padded_control G (s with vs_inst_idx := 0) (t with vs_inst_idx := 0) /\
  ~s.vs_call_ctx.cc_static /\ i.inst_opcode <> MEMTOP /\
  EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
  j = load_elim_inst (ctx with lctx_dfg := live) selected
    (df_at NONE result s.vs_current_bb n) i /\
  set selected SUBSET set actions /\
  (!pa. MEM pa selected ==>
    ?recv recv'. compute_phi_action recv m (cfg_analyze original) result
      (load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
        (normalize_operand live []) i) s.vs_current_bb i = SOME (pa,recv')) ==>
  lift_result
    (\u v. le_padded_control G (u with vs_inst_idx := 0) (v with vs_inst_idx := 0))
    (padded_exec_equiv G) (padded_exec_equiv G)
    (step_inst fuel C i s) (step_inst fuel C j t)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    metis_tac[lookup_block_MEM, EL_MEM] >>
  `DISJOINT G (set (fn_all_vars original))` by metis_tac[DISJOINT_SUBSET] >>
  Cases_on `j = i`
  >- (qpat_x_assum `j = i` SUBST_ALL_TAC >>
      irule le_padded_same_step_normalized >> simp[] >> rpt strip_tac >>
      `MEM v (fn_all_vars fn)` by
        metis_tac[cfgTransformProofsTheory.inst_operand_var_in_fn_all_vars] >>
      `v NOTIN G` by (fs[DISJOINT_DEF, EXTENSION, SUBSET_DEF] >> metis_tac[]) >>
      fs[le_padded_control_def, padded_exec_equiv_def, lookup_var_def]) >>
  qabbrev_tac `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
    (normalize_operand live []) i` >>
  `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i` by simp[Abbr `key`] >>
  qpat_assum `j = load_elim_inst _ _ _ _` (assume_tac o SYM) >>
  drule_all le_visited_inst_changed >>
  disch_then (DISJ_CASES_THEN2
    (REPEAT_TCL CHOOSE_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS))
    (CONJUNCTS_THEN ASSUME_TAC))
  >- suspend "load" >> suspend "store"
QED

Resume le_frozen_visited_step[load]:
  qpat_x_assum `j = mk_assign_inst _ _` SUBST_ALL_TAC >>
  `key = load_get_read_key live ctx.lctx_bp ctx.lctx_addr_space
      (normalize_operand live []) i` by simp[Abbr `key`] >>
  drule_all le_frozen_load_assign >>
  disch_then (qspec_then `fuel` strip_assume_tac) >> simp[lift_result_def]
QED

Resume le_frozen_visited_step[store]:
  qpat_x_assum `j = mk_nop_inst _` SUBST_ALL_TAC >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `load_elim_inst (ctx with lctx_dfg := live) selected
      (df_at NONE (load_analyze ctx original) os.vs_current_bb os.vs_inst_idx) i =
      mk_nop_inst i` by metis_tac[] >>
  `fn_entry_label original = fn_entry_label fn /\ fn_cfg_edge original = fn_cfg_edge fn /\
    fn_labels original = fn_labels fn` by metis_tac[] >>
  drule_all le_frozen_aligned_source_store >>
  disch_then (qspecl_then [`fuel`, `G`] strip_assume_tac) >>
  qpat_x_assum `le_padded_control G (s with vs_inst_idx := 0) _`
    (strip_assume_tac o REWRITE_RULE [le_padded_control_normalized]) >>
  `padded_exec_equiv G s' t` by metis_tac[padded_exec_equiv_trans] >>
  simp[mk_nop_inst_correct, lift_result_def, le_padded_control_normalized]
QED
Finalise le_frozen_visited_step
