Theory requestCutNativeWindow
Ancestors
  createHaltDefs createHaltRun createHaltRunPin createHaltRunUnclip
  dftGasToListReachBoundary dftGasInvCreateCrossing dftGasOracleDefs oracleExecProps
  frameJointTrace frameJointTransition opcodeClass venomEffects
  venomExecSemantics venomExecProofs venomInst venomState venomWf
  createHaltGasPath jointRequestCut frameRawProjection contextRawReachable
  venomInstProofs1 venomCallOracleDefs extCallOracle contextCodegenRel decodeAbortDefs
  relation list rich_list arithmetic

Triviality native_window_ordinary:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode /\
  joint_transition ctx (JointConfig stk PG G tn fn inst s oms om hs h) ev q ==>
  ?post inst' G' tn' om' h'.
    step_inst_base inst s = OK post /\
    block_step bb s = (OK (next_inst post),F) /\
    active_inst fn inst' (next_inst post) /\
    q = JointConfig stk PG G' tn' fn inst' (next_inst post) oms om' hs h'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!ret post. step_inst_base inst s <> IntRet ret post` by
    (rpt strip_tac >>
     drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM])
       step_inst_base_intret_opcodes >>
     gvs[is_terminator_def]) >>
  mp_tac (Q.INST [`C` |-> `ctx`] joint_transition_straight) >>
  impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[])) >>
  disch_then (qx_choosel_then [`fuel`, `post`] assume_tac) >>
  qpat_x_assum `joint_transition _ _ _ _` mp_tac >>
  asm_simp_tac bool_ss [joint_transition_ordinary] >> strip_tac >>
  `step_inst_base inst s = OK post` by
    (mp_tac (Q.SPECL [`fuel`, `ctx`, `inst`, `s`] step_inst_non_invoke) >>
     simp[]) >>
  `post.vs_inst_idx = s.vs_inst_idx` by metis_tac[step_inst_base_preserves_inst_idx] >>
  gvs[block_step_def, next_inst_def, ADD1]
QED

Triviality native_window_opcode:
  EVERY inst_wf bb.bb_instructions /\
  get_instruction bb clipped.vs_inst_idx = SOME inst /\
  create_halt_run M fn bb j tv clipped ==>
  inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `clipped.vs_inst_idx = j`
  >- (drule_all_then strip_assume_tac pin_run_terminal >> gvs[MEM, is_terminator_def]) >>
  Cases_on `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- fs[MEM, is_terminator_def, write_effects_def, empty_effects_def] >>
  drule_all_then strip_assume_tac pin_run_plain >>
  drule_all_then strip_assume_tac halt_step_ok >> simp[] >>
  strip_tac >> fs[write_effects_def, all_effects_def]
QED

Triviality native_window_create_records:
  MEM inst.inst_opcode [CREATE; CREATE2] /\ step_inst_base inst s = OK post ==>
  LENGTH post.vs_requests = SUC (LENGTH s.vs_requests)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ev_step orc p d 0 C inst s = OK post` by fs[ev_step_def, step_inst_non_invoke, MEM] >>
  drule_all_then strip_assume_tac inv_ev_create_request_step >> simp[ADD1]
QED

Triviality native_window_clip_step:
  EVERY inst_wf bb.bb_instructions /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  s.vs_inst_idx < j /\ LENGTH s.vs_requests <= k /\
  create_halt_run M (fn:ir_function) bb j tv
    (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) /\
  step_inst_base inst s = OK post /\ ~is_terminator inst.inst_opcode ==>
  LENGTH post.vs_requests <= k /\
  ?ts. create_halt_run M (fn:ir_function) bb j ts
    (next_inst post with vs_outcomes :=
      TAKE (k - LENGTH post.vs_requests) post.vs_outcomes)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `clipped = s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes` >>
  `clipped.vs_inst_idx <> j /\ get_instruction bb clipped.vs_inst_idx = SOME inst` by
    simp[Abbr `clipped`] >>
  Cases_on `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- suspend "assert" >>
  drule_all_then strip_assume_tac pin_run_plain >>
  drule_all_then strip_assume_tac halt_step_ok >>
  rename1 `step_inst_base inst clipped = OK v` >>
  qpat_x_assum `u = next_inst v` SUBST_ALL_TAC >>
  Cases_on `MEM inst.inst_opcode [CREATE; CREATE2]`
  >- suspend "create" >>
  suspend "plain"
QED

Resume native_window_clip_step[assert]:
  `post = s` by
    (qpat_x_assum `step_inst_base inst s = OK post` mp_tac >>
     gvs[MEM, step_inst_base_opcode_eqs, AllCaseEqs()] >>
     Cases_on `inst.inst_operands` >> gvs[] >>
     rename1 `inst.inst_operands = op0::rest` >> Cases_on `rest` >> gvs[] >>
     Cases_on `eval_operand op0 s` >> gvs[] >>
     IF_CASES_TAC >> simp[]) >>
  qpat_x_assum `post = s` SUBST_ALL_TAC >> simp[] >> qexists_tac `tv` >>
  drule_all_then mp_tac pin_run_assert >>
  simp[Abbr `clipped`, next_inst_def, venom_state_fupdcanon]
QED

Resume native_window_clip_step[create]:
  `step_inst_base inst
     (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) = OK v` by
    fs[Abbr `clipped`] >>
  mp_tac (Q.INST [`i` |-> `inst`, `n` |-> `k - LENGTH s.vs_requests`,
    `s` |-> `s`, `v` |-> `v`] clip_create_ok_back) >>
  impl_tac >- fs[MEM] >> strip_tac >>
  `u = post` by metis_tac[exec_result_11] >> qpat_x_assum `u = post` SUBST_ALL_TAC >>
  drule_all_then assume_tac native_window_create_records >>
  `k - LENGTH post.vs_requests = m /\ LENGTH post.vs_requests <= k` by decide_tac >>
  simp[] >> qexists_tac `ts` >> gvs[next_inst_def, venom_state_fupdcanon]
QED

Resume native_window_clip_step[plain]:
  `inst.inst_opcode <> CALL /\ inst.inst_opcode <> STATICCALL /\
    inst.inst_opcode <> DELEGATECALL` by
    (rpt strip_tac >> gvs[write_effects_def, all_effects_def]) >>
  `inst.inst_opcode <> CREATE /\ inst.inst_opcode <> CREATE2` by fs[MEM] >>
  drule_all_then strip_assume_tac step_inst_base_oracle >>
  `v = post with vs_outcomes := TAKE (k - LENGTH s.vs_requests) post.vs_outcomes` by
    (qpat_x_assum `step_inst_base inst clipped = OK v` mp_tac >>
     simp[Abbr `clipped`] >> strip_tac >>
     drule_all_then strip_assume_tac clip_plain_ok_back >> gvs[MEM]) >>
  qpat_x_assum `v = _` SUBST_ALL_TAC >>
  fs[Abbr `clipped`] >> qexists_tac `ts` >> fs[next_inst_def, venom_state_fupdcanon]
QED

Finalise native_window_clip_step[local]


Triviality native_window_clip_terminal:
  s.vs_inst_idx = j /\ get_instruction bb j = SOME inst /\
  create_halt_run M fn bb j tv
    (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) /\
  step_inst_base inst s = OK post /\ LENGTH s.vs_requests <= k ==>
  k < LENGTH post.vs_requests
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `clipped = s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes` >>
  `clipped.vs_inst_idx = j /\ get_instruction bb clipped.vs_inst_idx = SOME inst` by
    simp[Abbr `clipped`] >>
  drule_all_then strip_assume_tac pin_run_terminal >>
  drule_all_then assume_tac native_window_create_records >>
  Cases_on `k - LENGTH s.vs_requests` >- decide_tac >>
  mp_tac (Q.INST [`i` |-> `inst`, `s` |-> `s`, `u` |-> `post`]
    halt_create_clip_ok) >>
  impl_tac >- fs[MEM] >> strip_tac >>
  gvs[Abbr `clipped`, block_step_def, is_terminator_def]
QED

Triviality native_window_chain_requests:
  !es q qs r. joint_chain ctx q es qs r ==>
  (case q of JointConfig _ _ _ _ _ _ s _ _ _ _ => LENGTH s.vs_requests) <=
  (case r of JointConfig _ _ _ _ _ _ t _ _ _ _ => LENGTH t.vs_requests)
Proof
  Induct >- (Cases_on `qs` >> simp[joint_chain_def]) >>
  qx_genl_tac [`ev`, `q`] >> Cases_on `qs` >> simp[joint_chain_def] >>
  rename1 `joint_transition ctx q ev mid` >>
  Cases_on `q` >> Cases_on `mid` >> simp[] >>
  rpt strip_tac >>
  drule_then (assume_tac o MATCH_MP IS_PREFIX_LENGTH) joint_transition_requests_prefix >>
  first_x_assum drule >> simp[] >> decide_tac
QED

Triviality native_window_chain:
  !es stk PG G tn inst s oms om hs h qs tv.
    EVERY inst_wf bb.bb_instructions /\ wf_function fn /\
    active_inst fn inst s /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    joint_chain ctx (JointConfig stk PG G tn fn inst s oms om hs h) es qs
      (JointConfig stk' PG' G' tn' fn' inst' t oms' om' hs' h') /\
    LENGTH s.vs_requests <= k /\
    create_halt_run (\_ _ _. T) fn bb j tv
      (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) /\
    inst'.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel ctx inst' t = OK t' /\ k < LENGTH t'.vs_requests ==>
    RTC (\x y. block_step bb x = (OK y,F)) s t /\
    t.vs_inst_idx = j /\ get_instruction bb j = SOME inst'
Proof
  Induct >-
    (Cases_on `qs` >> simp[joint_chain_def] >> rpt gen_tac >>
     disch_then (map_every assume_tac o CONJUNCTS) >> gvs[] >> suspend "endpoint") >>
  qx_genl_tac [`ev`, `stk`, `PG`, `G`, `tn`, `inst`, `s`, `oms`, `om`, `hs`, `h`] >>
  Cases_on `qs` >> simp[joint_chain_def] >>
  rename1 `joint_transition _ _ ev q` >>
  qx_gen_tac `tv` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (drule_all_then strip_assume_tac active_inst_lookup_distinct >> gvs[]) >>
  qabbrev_tac `clipped = s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes` >>
  `get_instruction bb clipped.vs_inst_idx = SOME inst` by simp[Abbr `clipped`] >>
  drule_all_then strip_assume_tac native_window_opcode >>
  drule_all_then strip_assume_tac native_window_ordinary >>
  rename1 `step_inst_base inst s = OK post` >>
  qpat_x_assum `q = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  `(next_inst post).vs_current_bb = s.vs_current_bb` by
    (drule_all_then strip_assume_tac step_inst_base_preserves_all >> simp[next_inst_def]) >>
  `LENGTH post.vs_requests <= k` by
    (drule_then mp_tac (SPEC_ALL native_window_chain_requests) >> simp[next_inst_def]) >>
  Cases_on `s.vs_inst_idx = j`
  >- (fs[Abbr `clipped`] >> drule_all_then assume_tac native_window_clip_terminal >>
      `F` suffices_by simp[] >> decide_tac) >>
  fs[Abbr `clipped`] >>
  `s.vs_inst_idx < j` by
    (drule_then (mp_tac o SIMP_RULE (srw_ss()) []) createHaltRunTheory.create_halt_run_index_le >> decide_tac) >>
  drule_all_then strip_assume_tac native_window_clip_step >>
  `lookup_block (next_inst post).vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  suspend "advance"
QED

Resume native_window_chain[endpoint]:
  rename1 `wf_function current_fn` >>
  `ALL_DISTINCT (fn_labels current_fn)` by fs[wf_function_def] >>
  `get_instruction bb t.vs_inst_idx = SOME inst'` by
    (drule_all_then strip_assume_tac active_inst_lookup_distinct >> gvs[]) >>
  `t.vs_inst_idx <= j` by
    (drule_then (mp_tac o SIMP_RULE (srw_ss()) []) createHaltRunTheory.create_halt_run_index_le >> simp[]) >>
  Cases_on `t.vs_inst_idx = j` >- gvs[] >>
  `t.vs_inst_idx < j` by decide_tac >>
  `step_inst_base inst' t = OK t'` by
    (mp_tac (Q.SPECL [`fuel`, `ctx`, `inst'`, `t`] step_inst_non_invoke) >> simp[]) >>
  `get_instruction bb (t with vs_outcomes := []).vs_inst_idx = SOME inst'` by simp[] >>
  drule_all_then strip_assume_tac native_window_opcode >>
  mp_tac (Q.INST [`s` |-> `t`, `post` |-> `t'`, `inst` |-> `inst'`,
    `fn` |-> `current_fn`, `M` |-> `\_ _ _. T`, `k` |-> `LENGTH t.vs_requests`] native_window_clip_step) >>
  impl_tac >- simp[] >> fs[NOT_LESS_EQUAL]
QED

Resume native_window_chain[advance]:
  rename1 `joint_chain ctx
    (JointConfig stk PG Gmid tnmid fn imid (next_inst post) oms ommid hs hmid) es mids _` >>
  qpat_x_assum `!stk PG G tn i u oms om hs h qs tv. _` (qspecl_then
    [`stk`, `PG`, `Gmid`, `tnmid`, `imid`, `next_inst post`, `oms`, `ommid`,
     `hs`, `hmid`, `mids`, `ts`] mp_tac) >>
  impl_tac >- fs[next_inst_def] >>
  strip_tac >> simp[] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `next_inst post` >> simp[]
QED

Finalise native_window_chain[local]

Theorem request_cut_native_window_path:
  !vs0 ctx q0 evs qs stk PG G tn fn inst t oms om hs h
   j0 stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 bb j cplan
   k n pad RQ SZ rq RD fuel t'.
    EVERY wf_function ctx.ctx_functions /\
    EVERY inst_wf bb.bb_instructions /\
    joint_trace vs0 ctx q0 evs qs
      (JointConfig stk PG G tn fn inst t oms om hs h) /\
    j0 <= LENGTH evs /\
    EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
    lookup_block s0.vs_current_bb fn0.fn_blocks = SOME bb /\
    n = k - LENGTH s0.vs_requests /\
    LENGTH (FILTER (\i. i.inst_opcode = GAS)
      (TAKE (j - s0.vs_inst_idx) (DROP s0.vs_inst_idx bb.bb_instructions)))
       <= LENGTH s0.vs_gas_readings /\
    create_halt_run
      (\fn i st.
        (decode_read_at fn i st \/ source_memory_reads_disjoint cplan i st) /\
        (st.vs_inst_idx = j ==>
          st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
          st.vs_gas_readings = RD ++ pad /\
          ?value off.
            eval_operand (EL 0 i.inst_operands) st = SOME value /\
            eval_operand (EL 1 i.inst_operands) st = SOME off /\
            venom_create_request st value off SZ
              (if i.inst_opcode = CREATE then NONE
               else eval_operand (EL 3 i.inst_operands) st) = rq))
      fn0 bb j {} (s0 with <|vs_gas_readings := s0.vs_gas_readings ++ pad;
                            vs_outcomes := TAKE n s0.vs_outcomes|>) /\
    inst.inst_opcode <> INVOKE /\ LENGTH t.vs_requests = k /\
    step_inst fuel ctx inst t = OK t' /\ k < LENGTH t'.vs_requests ==>
    RTC (\x y. block_step bb x = (OK y,F)) s0 t /\
    t.vs_inst_idx = j /\ get_instruction bb j = SOME inst
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then mp_tac joint_trace_reachable_at >> simp[] >> strip_tac >>
  drule_all_then assume_tac joint_config_raw >>
  drule_then assume_tac raw_reachable_active >>
  drule_then strip_assume_tac raw_reachable_members >>
  `wf_function fn0` by fs[EVERY_MEM] >>
  qpat_assum `joint_trace _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [joint_trace_def]) >>
  qpat_assum `joint_chain ctx q0 evs qs _` (fn th =>
    mp_tac (MATCH_MP (SPEC_ALL (Q.SPEC `j0` joint_chain_split))
      (CONJ th (ASSUME ``j0 <= LENGTH (evs:origin_event option list)``)))) >>
  simp[] >> strip_tac >>
  rename1 `joint_chain ctx q0 (TAKE j0 evs) (TAKE j0 qs) start` >>
  `start = EL j0 (q0::qs)` by
    (qpat_assum `joint_chain ctx q0 (TAKE j0 evs) (TAKE j0 qs) start`
       (mp_tac o MATCH_MP (SPEC_ALL joint_chain_endpoint)) >>
     Cases_on `j0` >> fs[LENGTH_TAKE_EQ, EL, EL_TAKE]) >>
  `LENGTH s0.vs_requests <= k` by
    (qpat_assum `joint_chain ctx start (DROP j0 evs) (DROP j0 qs) _`
       (mp_tac o MATCH_MP (SPEC_ALL native_window_chain_requests)) >>
     simp[]) >>
  qabbrev_tac `clipped = s0 with vs_outcomes := TAKE n s0.vs_outcomes` >>
  `create_halt_run (\_ _ _. T) fn0 bb j {}
    (clipped with vs_gas_readings := clipped.vs_gas_readings ++ pad)` by
    (irule create_halt_run_mono >> simp[] >> fs[Abbr `clipped`, venom_state_fupdcanon] >>
     metis_tac[]) >>
  `create_halt_run (\_ _ _. T) fn0 bb j {} clipped` by
    (irule create_halt_run_unpad >> conj_tac
     >- simp[Abbr `clipped`] >>
     qexists_tac `pad` >> simp[]) >>
  fs[Abbr `clipped`] >>
  qpat_x_assum `n = _` SUBST_ALL_TAC >>
  qpat_x_assum `joint_chain ctx (EL j0 (q0::qs)) (DROP j0 evs) (DROP j0 qs) _`
    (fn th => qpat_assum `EL j0 (q0::qs) = _`
       (fn start_eq => assume_tac (PURE_REWRITE_RULE [start_eq] th))) >>
  mp_tac (Q.SPECL [`DROP j0 evs`, `stk0`, `PG0`, `G0`, `tn0`, `inst0`, `s0`,
    `oms0`, `om0`, `hs0`, `h0`, `DROP j0 qs`, `{}`]
    (Q.INST [`fn` |-> `fn0`, `fn'` |-> `fn`, `inst'` |-> `inst`,
             `stk'` |-> `stk`, `PG'` |-> `PG`, `G'` |-> `G`, `tn'` |-> `tn`,
             `oms'` |-> `oms`, `om'` |-> `om`, `hs'` |-> `hs`, `h'` |-> `h`]
      native_window_chain)) >>
  fs[]
QED

Triviality native_window_rtc_clip:
  EVERY inst_wf bb.bb_instructions ==>
  !s t. RTC (\x y. block_step bb x = (OK y,F)) s t ==>
    !tv. LENGTH s.vs_requests <= k /\ t.vs_inst_idx = j /\
      create_halt_run M (fn:ir_function) bb j tv
        (s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes) ==>
    ?ts. create_halt_run M fn bb j ts
      (t with vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes)
Proof
  strip_tac >> ho_match_mp_tac RTC_STRONG_INDUCT >> BETA_TAC >> conj_tac >- metis_tac[] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qx_gen_tac `tv` >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `block_step bb s = (OK u,F)` >>
  `?i. get_instruction bb s.vs_inst_idx = SOME i` by
    (drule_then (mp_tac o SIMP_RULE (srw_ss()) []) pin_run_fetch >> simp[]) >>
  drule_all_then strip_assume_tac halt_step_ok >>
  rename1 `step_inst_base i s = OK post` >>
  Cases_on `s.vs_inst_idx = j` >- suspend "terminal" >>
  `s.vs_inst_idx < j` by
    (drule_then (mp_tac o SIMP_RULE (srw_ss()) []) createHaltRunTheory.create_halt_run_index_le >> decide_tac) >>
  drule_all_then strip_assume_tac native_window_clip_step >>
  first_x_assum irule >> fs[next_inst_def] >> qexists_tac `ts` >> simp[next_inst_def]
QED

Resume native_window_rtc_clip[terminal]:
  `!a b. RTC (\x y. block_step bb x = (OK y,F)) a b ==> a.vs_inst_idx <= b.vs_inst_idx` by
    (ho_match_mp_tac RTC_INDUCT >> BETA_TAC >> conj_tac >- simp[] >>
     rpt strip_tac >>
     drule_then assume_tac (REWRITE_RULE [ADD1] venomExecProofsTheory.block_step_increments_idx) >> decide_tac) >>
  `u.vs_inst_idx = s.vs_inst_idx + 1` by
    (drule_then mp_tac (REWRITE_RULE [ADD1] venomExecProofsTheory.block_step_increments_idx) >> simp[]) >>
  first_x_assum drule >> simp[]
QED

Finalise native_window_rtc_clip[local]

Triviality native_create_request_record:
  MEM inst.inst_opcode [CREATE; CREATE2] /\
  eval_operand (EL 0 inst.inst_operands) s = SOME value /\
  eval_operand (EL 1 inst.inst_operands) s = SOME off /\
  eval_operand (EL 2 inst.inst_operands) s = SOME sz /\
  step_inst_base inst s = OK post ==>
  post.vs_requests = s.vs_requests ++
    [venom_create_request s value off sz
       (if inst.inst_opcode = CREATE then NONE
        else eval_operand (EL 3 inst.inst_operands) s)]
Proof
  simp[MEM] >> rpt strip_tac >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs(), eval_operands_def,
      exec_create_def, consume_create_outcome_eq, record_request_def,
      update_var_def, take_outcome_rest]
QED

Theorem request_cut_native_window_recorded:
  EVERY inst_wf bb.bb_instructions /\
  LENGTH s.vs_requests <= k /\
  LENGTH (FILTER (\i. i.inst_opcode = GAS)
    (TAKE (j - s.vs_inst_idx) (DROP s.vs_inst_idx bb.bb_instructions)))
       <= LENGTH s.vs_gas_readings /\
  create_halt_run
    (\fn i st.
      M fn i st /\
      (st.vs_inst_idx = j ==>
        st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
        st.vs_gas_readings = RD ++ pad /\
        ?value off.
          eval_operand (EL 0 i.inst_operands) st = SOME value /\
          eval_operand (EL 1 i.inst_operands) st = SOME off /\
          venom_create_request st value off SZ
            (if i.inst_opcode = CREATE then NONE
             else eval_operand (EL 3 i.inst_operands) st) = rq))
    (fn:ir_function) bb j {} (s with <|vs_gas_readings := s.vs_gas_readings ++ pad;
                                      vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes|>) /\
  RTC (\x y. block_step bb x = (OK y,F)) s t /\
  t.vs_inst_idx = j /\ get_instruction bb j = SOME inst /\
  LENGTH t.vs_requests = k /\ step_inst fuel ctx inst t = OK post ==>
  LENGTH RQ = k /\ post.vs_requests = RQ ++ [rq]
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `P = \(fn:ir_function) i st.
    st.vs_inst_idx = j ==>
    st.vs_requests = RQ /\ eval_operand (EL 2 i.inst_operands) st = SOME SZ /\
    ?value off.
      eval_operand (EL 0 i.inst_operands) st = SOME value /\
      eval_operand (EL 1 i.inst_operands) st = SOME off /\
      venom_create_request st value off SZ
        (if i.inst_opcode = CREATE then NONE
         else eval_operand (EL 3 i.inst_operands) st) = rq` >>
  qabbrev_tac `clipped = s with vs_outcomes := TAKE (k - LENGTH s.vs_requests) s.vs_outcomes` >>
  `create_halt_run P fn bb j {}
    (clipped with vs_gas_readings := clipped.vs_gas_readings ++ pad)` by
    (irule create_halt_run_mono >> simp[] >>
     qpat_assum `create_halt_run _ fn bb j {} _` (fn th =>
       let val M0 = hd (snd (strip_comb (concl th))) in qexistsl_tac [`^M0`, `{}`] end) >>
     fs[Abbr `P`, Abbr `clipped`, venom_state_fupdcanon]) >>
  `create_halt_run P fn bb j {} clipped` by
    (irule create_halt_run_unpad >> conj_tac >- simp[Abbr `clipped`] >>
     qexists_tac `pad` >>
     simp[Abbr `P`, eval_operand_def, lookup_var_def, venom_create_request_def,
       read_memory_def]) >>
  `?ts. create_halt_run P fn bb j ts (t with vs_outcomes := [])` by
    (qpat_assum `RTC _ s t` (fn th =>
       qpat_assum `EVERY inst_wf bb.bb_instructions` (fn wf =>
         mp_tac (MATCH_MP (SPEC_ALL (MATCH_MP
           (Q.INST [`M` |-> `P`] native_window_rtc_clip) wf)) th))) >>
     disch_then (qspec_then `{}:string set` mp_tac) >>
     simp[Abbr `clipped`]) >>
  `(t with vs_outcomes := []).vs_inst_idx = j /\
   get_instruction bb (t with vs_outcomes := []).vs_inst_idx = SOME inst` by simp[] >>
  drule_all_then strip_assume_tac pin_run_terminal >>
  qpat_x_assum `P fn inst _` mp_tac >>
  simp[Abbr `P`, eval_operand_def, lookup_var_def, venom_create_request_def, read_memory_def] >>
  strip_tac >>
  `step_inst_base inst t = OK post` by
    (mp_tac (Q.SPECL [`fuel`, `ctx`, `inst`, `t`] step_inst_non_invoke) >> fs[MEM]) >>
  mp_tac (Q.INST [`s` |-> `t`, `sz` |-> `SZ`] native_create_request_record) >>
  gvs[eval_operand_def, lookup_var_def, venom_create_request_def, read_memory_def]
QED
