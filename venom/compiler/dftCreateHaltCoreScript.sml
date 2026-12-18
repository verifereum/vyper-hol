Theory dftCreateHaltCore
Ancestors
  createHaltRun venomRunBounded dftGasAheadDefs dftGasInvObservationSetup dftGasInvCreateStop
  dftGasInvCreateCrossing dftGasInvForwardActive dftGasToListAbort
  dftGasInvCallerExtract dftGasInvInversion dftGasInvTraceOrder
  dftGasInvPrefixReach dftGasToListReachBoundary instIdxIndep
  dftGasInvPairedHistory dftGasInvCrossingProbe dftGasInvOracleFrame
  dftGasInvFlexibleTrace dftGasInvResidualTrace dftGasSimLocalBoundary dftGasSimSwapStop dftGasOracleDefs
  dftRunRel dftScheduleOrder dftSsaPreserve dftWf dftDefs
  dftDecodePairedRead decodeAbortDefs[qualified]
  o1PassContract o1ContractCfgNorm unitMemInv unitShapeDefs decodeAbortProps[qualified]
  dretDesugarDefs contextCodegenRel passSimulationDefs
  venomExecSemantics venomExecProofs venomInstProofs1 venomEffects venomInst venomState venomWf
  list rich_list sorting
  dftCreateHaltPrefix dftCreatePrefixFields dftCreateHaltSchedule dftCreateHaltedPositions
  pred_set dftStructural dftShape createHaltDefs dftCreateHaltWindow dftCreateHaltWindowSteps
  dftCreateHaltReference dftCorrectness passSharedDefs dftLifting[qualified]

Triviality halt_ftrace_reaches_next:
  inv_ev_ftrace orc p d C a s0 s /\
  ev_reachable orc initial C p d fn first s0 /\ wf_function fn /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = ps ++ (a ++ x::rest) /\ s0.vs_inst_idx = LENGTH ps ==>
  ev_reachable orc initial C p d fn x s
Proof
  strip_tac >>
  `inv_ev_prefix orc p d C bb (LENGTH a) s0 s` by
    (irule (iffLR inv_ev_ftrace_slice) >>
     conj_tac >- (qexistsl_tac [`ps`, `x::rest`] >> simp[APPEND_ASSOC]) >>
     first_assum ACCEPT_TAC) >>
  `s.vs_inst_idx = LENGTH ps + LENGTH a` by metis_tac[inv_ev_ftrace_idx] >>
  `get_instruction bb s.vs_inst_idx = SOME x` by simp[get_instruction_def, EL_APPEND_EQN] >>
  `active_inst fn first s0` by
    (qpat_assum `ev_reachable orc initial C p d fn first s0` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `get_instruction bb s0.vs_inst_idx = SOME first` by
    (drule_at (Pat `active_inst _ _ _`) active_inst_lookup_distinct >>
     fs[wf_function_def] >> strip_tac >> gvs[]) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = s0.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  irule inv_ev_prefix_reachable >>
  qexistsl_tac [`bb`, `first`, `LENGTH a`, `s0`] >> simp[]
QED

Triviality halt_available_source_cut:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block s0.vs_current_bb fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = ps ++ (a ++ obs::rest) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (a ++ obs::rest) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) ps ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (a ++ obs::rest) /\ PERM (consumed ++ obs::later) (a ++ obs::rest) /\
  dft_remaining_inv fn bb (a ++ obs::rest) s0 /\
  s0.vs_inst_idx = LENGTH ps /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d C consumed s0 t /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS u.
    inv_ev_ftrace orc p d C a s0 sS /\
    inv_ev_ftrace orc p d C (FILTER (\i. MEM i consumed) rest) sS u /\
    inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) a) t u) \/
  (?pre x post sX. a = pre ++ x::post /\
    ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2] /\
    inv_ev_ftrace orc p d C pre s0 sX /\
    (?w. step_inst_base x sX = Abort ExHalt_abort w) /\
    ?q. inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) pre) t q)
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT consumed` by fs[ALL_DISTINCT_APPEND] >>
  `~MEM obs consumed` by (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (a ++ obs::rest)) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all inv_lookup_missing_predecessors >> strip_tac >>
  `dft_remaining_inv fn bb
      (FILTER (\i. ~MEM i consumed) a ++
       obs::FILTER (\i. ~MEM i consumed) rest) t` by
    (drule_all inv_ftrace_remaining >> simp[FILTER_APPEND_DISTRIB]) >>
  `~t.vs_call_ctx.cc_static` by metis_tac[inv_ftrace_call_ctx] >>
  mp_tac (Q.SPECL [`FILTER (\i. ~MEM i consumed) a`, `t`]
    (Q.INST [`fn` |-> `fn`, `bb` |-> `bb`, `y` |-> `obs`,
      `post` |-> `FILTER (\i. ~MEM i consumed) rest`,
      `fuel:num` |-> `0`, `orc` |-> `orc`, `ctx` |-> `C`, `p` |-> `p`, `d` |-> `d`]
       inv_remaining_trace_extension)) >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 (qx_choose_then `witness` strip_assume_tac)
    (qx_choosel_then [`done`, `x`, `undone`, `u`]
      (map_every assume_tac o CONJUNCTS)))
  >- suspend "returns" >>
  suspend "aborts"
QED

Resume halt_available_source_cut[returns]:
  `inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) a) t witness` by
    metis_tac[inv_ev_trace_ftrace] >>
  `inv_ev_ftrace orc p d C (consumed ++ FILTER (\i. ~MEM i consumed) a) s0 witness` by
    metis_tac[inv_ev_ftrace_append] >>
  drule_all inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >>
  metis_tac[]
QED

Resume halt_available_source_cut[aborts]:
  `?pre post. a = pre ++ x::post /\
     FILTER (\i. ~MEM i consumed) pre = done /\ ~MEM x consumed` by
    (qpat_x_assum `FILTER _ a = done ++ x::undone` mp_tac >>
     simp[Once FILTER_EQ_APPEND] >>
     disch_then (qx_choosel_then [`prefix`, `tail`] strip_assume_tac) >>
     qpat_x_assum `FILTER _ tail = x::undone` mp_tac >>
     simp[Once FILTER_EQ_CONS] >>
     disch_then (qx_choosel_then [`skipped`, `after`] strip_assume_tac) >>
     qexistsl_tac [`prefix ++ skipped`, `after`] >>
     simp[FILTER_APPEND_DISTRIB, APPEND_ASSOC]) >>
  `inv_ev_ftrace orc p d C (consumed ++ FILTER (\i. ~MEM i consumed) pre) s0 u` by
    metis_tac[inv_ev_trace_ftrace, inv_ev_ftrace_append] >>
  `?w. step_inst_base x u = Abort ExHalt_abort w` by
    (gvs[ev_step_ordinary, step_inst_non_invoke]) >>
  `?sX. inv_ev_ftrace orc p d C pre s0 sX /\
     sX.vs_requests = u.vs_requests /\
     ?w. step_inst_base x sX = Abort ExHalt_abort w` by
    (irule halt_source_prefix_stop >> conj_tac >- metis_tac[] >>
     asm_simp_tac bool_ss [] >>
     qexistsl_tac [`bb`, `bb'`, `consumed`, `fn`, `fn'`, `obs::later`, `s0.vs_current_bb`,
                    `ps`, `post ++ obs::rest`] >>
     `a ++ obs::rest = pre ++ x::(post ++ obs::rest)` by
       (asm_rewrite_tac[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
     pop_assum (fn eq => PURE_REWRITE_TAC [GSYM eq]) >> simp[] >> metis_tac[]) >>
  disj2_tac >> qexistsl_tac [`pre`, `x`, `post`, `sX`] >> simp[] >>
  qexists_tac `u` >> metis_tac[inv_ev_trace_ftrace]
QED

Finalise halt_available_source_cut[local]

Triviality halt_ftrace_not_decode:
  !xs s t. inv_ev_ftrace orc p d C xs s t ==> ~pure_decode_run xs s
Proof
  Induct >> simp[inv_ev_ftrace_def, decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt strip_tac
  >- (fs[decodeAbortDefsTheory.decode_fault_at_def] >>
      fs[ev_step_ordinary, step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  Cases_on `pure_decode_opcode h.inst_opcode \/ h.inst_opcode = ASSERT` >> fs[] >>
  `h.inst_opcode <> GAS /\ h.inst_opcode <> INVOKE` by
    metis_tac[decodeAbortDefsTheory.decode_window_opcode_facts, MEM] >>
  fs[ev_step_ordinary, step_inst_non_invoke] >> metis_tac[]
QED

Triviality halt_source_before_create_ranges:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = front ++ i::(middle ++ c::back) /\
  s.vs_inst_idx = LENGTH front /\
  inv_ev_ftrace orc p d C (i::middle) s t /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  Eff_MEMORY NOTIN write_effects i.inst_opcode /\ ~is_terminator i.inst_opcode /\
  lowered_mem_fact eom C fn i s ==>
  EVERY (\(off,len). len = 0 \/ off + len <= eom \/ w2n s.vs_initial_fmp <= off)
    (inst_mem_ranges i s)
Proof
  strip_tac >>
  `get_instruction bb s.vs_inst_idx = SOME i` by simp[get_instruction_def, EL_APPEND_EQN] >>
  `~in_revert_forward fn s` by
    (strip_tac >>
     `revert_forward_at bb s.vs_inst_idx` by
       metis_tac[in_revert_forward_def, optionTheory.SOME_11] >>
     `i.inst_opcode = RETURNDATACOPY \/ i.inst_opcode = REVERT` by
       metis_tac[memSafeRunTheory.revert_forward_at_opcode] >>
     fs[write_effects_def, is_terminator_def]) >>
  qpat_x_assum `lowered_mem_fact eom C fn i s` mp_tac >>
  simp[lowered_mem_fact_def, lowered_mem_ok_def] >>
  disch_then (DISJ_CASES_THEN2 assume_tac ACCEPT_TAC) >>
  drule_all_then (fn th => rule_assum_tac (PURE_REWRITE_RULE [th]))
    decodeAbortDefsTheory.decode_read_at_window >>
  qpat_x_assum `MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\ _` strip_assume_tac >>
  rename1 `read_window_anchored bb.bb_instructions s.vs_inst_idx endpos` >>
  rename1 `step_inst_base i s = OK read_state` >>
  qabbrev_tac `cpos = SUC s.vs_inst_idx + LENGTH middle` >>
  `cpos = LENGTH front + SUC (LENGTH middle)` by
    (fs[Abbr `cpos`] >> decide_tac) >>
  `EL cpos bb.bb_instructions = c` by
    simp[EL_APPEND_EQN, EL] >>
  `endpos < cpos` by
    (spose_not_then assume_tac >>
     qpat_assum `read_window_anchored _ _ _`
       (mp_tac o REWRITE_RULE [decodeAbortDefsTheory.read_window_anchored_def]) >>
     strip_tac >>
     qpat_assum `!p. s.vs_inst_idx < p /\ p <= endpos ==> _` (mp_tac o Q.SPEC `cpos`) >>
     `s.vs_inst_idx < cpos /\ cpos <= endpos` by (fs[Abbr `cpos`] >> decide_tac) >>
     fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def]) >>
  qpat_assum `inv_ev_ftrace orc p d C (i::middle) s t` (mp_tac o PURE_ONCE_REWRITE_RULE [inv_ev_ftrace_def]) >>
  disch_then (qx_choosel_then [`fuel`, `u`] strip_assume_tac) >>
  `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by fs[MEM] >>
  `u = read_state` by
    (qpat_x_assum `ev_step orc p d fuel C i s = OK u` mp_tac >>
     simp[ev_step_ordinary, step_inst_non_invoke]) >>
  `?w. u = update_var out w read_state` by
    (`?w. read_state = update_var out w s` by
       metis_tac[decodeAbortDefsTheory.decode_read_step_result] >>
     qexists_tac `w` >>
     `update_var out w (update_var out w s) = update_var out w s` by
       simp[update_var_def, finite_mapTheory.FUPDATE_EQ] >>
     metis_tac[]) >>
  `DROP (SUC s.vs_inst_idx) bb.bb_instructions = middle ++ c::back` by
    (`bb.bb_instructions = (front ++ [i]) ++ (middle ++ c::back)` by simp[] >>
     `SUC s.vs_inst_idx = LENGTH (front ++ [i])` by simp[] >>
     qpat_assum `bb.bb_instructions = (front ++ [i]) ++ _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     ASM_REWRITE_TAC[DROP_LENGTH_APPEND]) >>
  `endpos - s.vs_inst_idx <= LENGTH middle` by (fs[Abbr `cpos`] >> decide_tac) >>
  qpat_assum `!v. pure_decode_run _ _` (mp_tac o Q.SPEC `w`) >>
  fs[TAKE_APPEND1] >> metis_tac[decodeAbortDefsTheory.pure_decode_take_prefix, halt_ftrace_not_decode]
QED


Triviality halt_window_kept_read_ranges:
  ev_reachable orc initial C p d fn first s0 /\ wf_function fn /\
  lookup_block s0.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = ps ++ (pre ++ c::after) /\ s0.vs_inst_idx = LENGTH ps /\
  (!i s. ev_reachable orc initial C p d fn i s /\ LENGTH s.vs_requests <= k ==>
         lowered_mem_fact eom C fn i s) /\
  LENGTH sr.vs_requests <= k /\
  ALL_DISTINCT (pre ++ c::after) /\ PERM (consumed ++ (ws ++ c::wpost)) (pre ++ c::after) /\
  (!x z. id_before (pre ++ c::after) x z /\ id_before (consumed ++ (ws ++ c::wpost)) z x ==>
         dft_gas_swap_pair x z /\ inst_wf x /\ inst_wf z) /\
  included = (\i. MEM i consumed \/ MEM i pre) /\
  nk = (\i. (included i \/ i.inst_opcode = NOP) /\ ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]) /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  inv_ev_ftrace orc p d C (FILTER included (pre ++ c::after)) s0 union_state /\
  inv_ev_ftrace orc p d C consumed s0 r /\
  inv_ev_ftrace orc p d C pre s0 sr /\
  LIST_REL (\i a. (a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) /\
                  (nk i <=> kept a)) ws actual ==>
  !a i b ra. actual = a ++ i::b /\ kept i /\
    Eff_MEMORY IN read_effects i.inst_opcode /\
    inv_ev_ftrace orc p d C (FILTER kept a) r ra ==>
    EVERY (\(off,len). len = 0 \/ off + len <= eom \/ w2n ra.vs_initial_fmp <= off)
      (inst_mem_ranges i ra)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `?a' b'. ws = a' ++ i::b' /\
             LIST_REL (\i a. (a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) /\
                             (nk i <=> kept a)) a' a /\
             nk i` by
    (qpat_x_assum `LIST_REL _ ws actual` mp_tac >>
     PURE_ASM_REWRITE_TAC [LIST_REL_SPLIT2, LIST_REL_CONS2] >>
     metis_tac[create_halt_flip_fields, empty_effects_def, pred_setTheory.NOT_IN_EMPTY]) >>
  `MEM i ws` by metis_tac[MEM, MEM_APPEND] >>
  `~MEM i consumed` by
    (`ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` by metis_tac[ALL_DISTINCT_PERM] >>
     fs[MEM_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `MEM i pre` by
    (qpat_x_assum `nk i` mp_tac >>
     `i.inst_opcode <> NOP` by (strip_tac >> fs[read_effects_def, empty_effects_def]) >>
     simp[] >> metis_tac[]) >>
  `?sp middle. pre = sp ++ i::middle` by metis_tac[MEM_SPLIT] >>
  `pre ++ c::after = sp ++ i::(middle ++ c::after)` by simp[] >>
  `consumed ++ (ws ++ c::wpost) = consumed ++ (a' ++ i::(b' ++ c::wpost))` by simp[] >>
  Cases_on `i.inst_opcode = MEMTOP`
  >- fs[inst_mem_ranges_def, source_memory_read_ranges_def,
        codegenRelTheory.source_memory_write_ranges_def] >>
  `inv_memory_observation i.inst_opcode` by
    (MAP_EVERY (fn pat => qpat_x_assum pat mp_tac)
       [`i.inst_opcode <> MEMTOP`, `Eff_MEMORY IN read_effects i.inst_opcode`] >>
     REPEAT (pop_assum kall_tac) >>
     Cases_on `i.inst_opcode` >>
     simp[read_effects_def, all_effects_def, empty_effects_def, inv_memory_observation_def]) >>
  `?si ri. inv_ev_ftrace orc p d C sp s0 si /\
     inv_ev_ftrace orc p d C (FILTER nk a') r ri /\
     (!op. MEM op i.inst_operands ==> eval_operand op si = eval_operand op ri) /\
     si.vs_initial_fmp = ri.vs_initial_fmp /\ si.vs_call_entry_fmp = ri.vs_call_entry_fmp` by
    (mp_tac (Q.INST [`sp` |-> `sp`, `i` |-> `i`, `ss` |-> `middle ++ c::after`,
                    `a` |-> `a'`, `b` |-> `b' ++ c::wpost`, `r` |-> `r`, `u` |-> `union_state`,
                    `included` |-> `included`, `consumed` |-> `consumed`, `s0` |-> `s0`]
      create_halt_reference_prefix_fields) >>
     impl_tac
     >- (`EVERY included sp /\ EVERY included consumed` by simp[EVERY_MEM, MEM_APPEND] >>
         `EVERY (\x. ~is_terminator x.inst_opcode) a'` by fs[EVERY_MEM, MEM_APPEND] >>
         qpat_assum `pre ++ c::after = sp ++ i::_` (fn source =>
           qpat_assum `consumed ++ (ws ++ c::wpost) = _` (fn target =>
             PURE_REWRITE_TAC [GSYM source, GSYM target])) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choosel_then [`si`, `ri`] strip_assume_tac) >>
     qexistsl_tac [`si`, `ri`] >>
     qpat_assum `nk = _` (fn th => PURE_REWRITE_TAC [th]) >>
     ASM_REWRITE_TAC []) >>
  `inv_ev_ftrace orc p d C (FILTER kept a) r ri` by
    (irule create_halt_reference_replay >> qexistsl_tac [`nk`, `a'`] >> fs[]) >>
  `ra = ri` by metis_tac[create_halt_ftrace_unique] >>
  `ev_reachable orc initial C p d fn i si` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`sp`, `bb`, `first`, `ps`, `middle ++ c::after`, `s0`] >> simp[]) >>
  `inv_ev_ftrace orc p d C (i::middle) si sr` by
    (qpat_x_assum `inv_ev_ftrace orc p d C pre s0 sr` mp_tac >>
     PURE_ASM_REWRITE_TAC [inv_ev_ftrace_append] >> strip_tac >>
     metis_tac[create_halt_ftrace_unique]) >>
  `LENGTH si.vs_requests <= LENGTH sr.vs_requests` by
    metis_tac[halted_ftrace_requests_prefix, IS_PREFIX_LENGTH] >>
  `LENGTH si.vs_requests <= k` by decide_tac >>
  `lowered_mem_fact eom C fn i si` by metis_tac[] >>
  `inst_mem_ranges i ra = inst_mem_ranges i si` by
    (irule supply_inst_mem_ranges_cong >> metis_tac[]) >>
  `lookup_block si.vs_current_bb fn.fn_blocks = SOME bb /\ si.vs_inst_idx = LENGTH (ps ++ sp)` by
    metis_tac[inv_ev_ftrace_current_bb, inv_ev_ftrace_idx, LENGTH_APPEND] >>
  `~is_terminator i.inst_opcode /\ Eff_MEMORY NOTIN write_effects i.inst_opcode` by
    fs[EVERY_MEM] >>
  `bb.bb_instructions = (ps ++ sp) ++ i::(middle ++ c::after)` by simp[] >>
  drule_all halt_source_before_create_ranges >> simp[]
QED

Triviality halt_crossing_trace_fields:
  !xs s t.
  inv_memory_observation obs.inst_opcode /\
  EVERY (\i. dft_gas_swap_pair obs i /\ inst_wf i) xs /\
  inv_ev_ftrace orc p d C xs s t ==>
  inst_mem_ranges obs s = inst_mem_ranges obs t /\
  t.vs_current_bb = s.vs_current_bb /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  `h.inst_opcode <> INVOKE` by
    metis_tac[inv_crossed_request_opcode, dft_gas_swap_pair_sym] >>
  `u.vs_call_entry_fmp = s.vs_call_entry_fmp /\
   u.vs_current_bb = s.vs_current_bb /\ u.vs_initial_fmp = s.vs_initial_fmp` by
    (Cases_on `h.inst_opcode = GAS`
     >- gvs[ev_step_def, ev_gas_def, update_var_def, AllCaseEqs()] >>
     gvs[ev_step_ordinary, step_inst_non_invoke] >>
     metis_tac[step_inst_base_preserves_all]) >>
  `inst_mem_ranges obs (u with vs_inst_idx := SUC s.vs_inst_idx) =
   inst_mem_ranges obs s` by
    (irule supply_inst_mem_ranges_cong >> simp[] >>
     metis_tac[inv_ev_swap_operand_frame, eval_op_inst_idx]) >>
  first_x_assum drule_all >> simp[] >> metis_tac[]
QED

Theorem halt_observation_paired_fact:
  o1_ctx_shape C /\ MEM fn C.ctx_functions /\
  dft_fn_rel fn (dft_fn fn) /\
  active_inst fn inst sS /\ active_inst (dft_fn fn) inst t /\
  sS.vs_current_bb = t.vs_current_bb /\
  sS.vs_initial_fmp = t.vs_initial_fmp /\
  inst_mem_ranges inst sS = inst_mem_ranges inst t /\
  (decode_read_at fn inst sS ==> decode_read_at (dft_fn fn) inst t) /\
  lowered_mem_fact eom C fn inst sS ==>
  lowered_mem_fact eom C' (dft_fn fn) inst t
Proof
  strip_tac >> gvs[lowered_mem_fact_def, lowered_mem_ok_def] >>
  metis_tac[inv_forward_active]
QED

Theorem halt_bad_fact_is_observation:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_run_state_ok s /\
  ev_reachable orc s C' p d fn' inst t /\ ~lowered_mem_fact eom C' fn' inst t ==>
  inv_memory_observation inst.inst_opcode
Proof
  strip_tac >>
  `active_inst fn' inst t` by
    (qpat_assum `ev_reachable orc s C' p d fn' inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  drule inv_paired_history >> disch_then (qspec_then `C` mp_tac) >>
  simp[] >> strip_tac >>
  `inst_shape_ok inst` by (irule inv_target_active_shape >> metis_tac[]) >>
  CCONTR_TAC >>
  `inst_mem_ranges inst t = []` by
    metis_tac[inv_memory_observation_covers_ranges] >>
  fs[lowered_mem_fact_def, lowered_mem_ok_def]
QED

Theorem dft_create_halt_source_exhalt:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst t /\ ~lowered_mem_fact eom C' fn' inst t /\
  terminates (ev_context orc fuel C s) ==>
  ?u. ev_context orc fuel C s = Abort ExHalt_abort u
Proof
  strip_tac >>
  `o1_run_state_ok s` by simp[o1_run_state_ok_def] >>
  drule_all halt_bad_fact_is_observation >> strip_tac >>
  drule_all inv_observation_normalized_setup >> strip_tac >>
  `~s0.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
  drule_all halt_available_source_cut >> strip_tac
  >- suspend "reached" >>
  suspend "halted"
QED

Resume dft_create_halt_source_exhalt[reached]:
  `wf_function fn` by metis_tac[dft_fn_rel_def] >>
  `ev_reachable orc s C p d fn inst sS` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`srcpre`, `bb`, `startinst`, `pseudos`, `srcpost`, `s0`] >>
     simp[]) >>
  `lowered_mem_fact eom C fn inst sS` by metis_tac[] >>
  drule_all inv_lookup_call_crossings >> strip_tac >>
  `inst_mem_ranges inst sS = inst_mem_ranges inst t` by
    metis_tac[halt_crossing_trace_fields] >>
  `sS.vs_current_bb = t.vs_current_bb /\
    sS.vs_initial_fmp = t.vs_initial_fmp` by
    metis_tac[halt_crossing_trace_fields] >>
  `active_inst fn inst sS /\ active_inst fn' inst t` by
    (conj_tac
     >- (qpat_assum `ev_reachable orc s C p d fn inst sS` mp_tac >>
         rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
     qpat_assum `ev_reachable orc s C' p d fn' inst t` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS` by
    (irule (iffLR inv_ev_ftrace_slice) >>
     conj_tac >- (qexistsl_tac [`pseudos`, `inst::srcpost`] >> simp[APPEND_ASSOC]) >>
     first_assum ACCEPT_TAC) >>
  `decode_read_at fn inst sS ==> decode_read_at (dft_fn fn) inst t` by
    (strip_tac >> irule inv_static_observation_decode_read >>
     conj_tac >- metis_tac[] >>
     qexistsl_tac [`C`, `bb`, `bb'`, `consumed`, `d`, `later`, `orc`, `p`,
       `pseudos`, `s0`, `sS`, `srcpost`, `srcpre`] >> gvs[]) >>
  metis_tac[halt_observation_paired_fact]
QED

Resume dft_create_halt_source_exhalt[halted]:
  `wf_function fn` by metis_tac[dft_fn_rel_def] >>
  `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))` by
    (asm_rewrite_tac[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `ev_reachable orc s C p d fn x sX` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`pre`, `bb`, `startinst`, `pseudos`, `post ++ inst::srcpost`, `s0`] >>
     simp[]) >>
  `EVERY wf_function C.ctx_functions` by
    gvs[o1_ctx_shape_def, o1_fn_shape_def, EVERY_MEM] >>
  `x.inst_opcode <> GAS /\ x.inst_opcode <> INVOKE` by fs[] >>
  drule_all ev_reachable_primitive_abort >>
  simp[] >> metis_tac[]
QED

Finalise dft_create_halt_source_exhalt

Theorem dft_create_halt_core:
  !t inst fn' d p eom k orc s C' C.
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t ==>
  ?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    create_halt_exempt
      (\fn' i u. lowered_mem_fact eom C' fn' i u /\
        ((?fn7 bb create stop n.
            fn' = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
            lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
            get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
            ev_reachable orc s C p d fn7 create stop /\
            MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop) \/
         inst_create_size_ok i u)) fn'
      (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
    ?j fn7 bb7 c sr q.
      create_halt_run
        (\fn' i u. lowered_mem_fact eom C' fn' i u /\
          ((?fn7 bb create stop n.
              fn' = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
              lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
              get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
              ev_reachable orc s C p d fn7 create stop /\
              MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop) \/
           inst_create_size_ok i u)) fn' bb j {}
        (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                  vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
      get_instruction bb j = SOME c /\
      fn' = dft_fn fn7 /\ sr.vs_current_bb = t.vs_current_bb /\
      lookup_block sr.vs_current_bb fn7.fn_blocks = SOME bb7 /\
      get_instruction bb7 (SUC sr.vs_inst_idx + q) = SOME inst /\
      ev_reachable orc s C p d fn7 c sr /\ MEM c.inst_opcode [CREATE; CREATE2] /\
      LENGTH sr.vs_requests <= k /\
      (ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
       LENGTH sr.vs_requests = k /\
       ?u. ev_step orc p d 0 C c sr = OK u /\ k < LENGTH u.vs_requests)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `oversized = \f. ?fn7 bb create stop n.
    f = dft_fn fn7 /\ stop.vs_current_bb = t.vs_current_bb /\
    lookup_block stop.vs_current_bb fn7.fn_blocks = SOME bb /\
    get_instruction bb (SUC stop.vs_inst_idx + n) = SOME inst /\
    ev_reachable orc s C p d fn7 create stop /\
    MEM create.inst_opcode [CREATE; CREATE2] /\ ~inst_create_size_ok create stop` >>
  qabbrev_tac `M = \f i u. lowered_mem_fact eom C' f i u /\
                            (oversized f \/ inst_create_size_ok i u)` >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  `?bb j fn7 bb7 c sr q.
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
      create_halt_run M fn' bb j {}
        (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>) /\
      get_instruction bb j = SOME c /\
      fn' = dft_fn fn7 /\ sr.vs_current_bb = t.vs_current_bb /\
      lookup_block sr.vs_current_bb fn7.fn_blocks = SOME bb7 /\
      get_instruction bb7 (SUC sr.vs_inst_idx + q) = SOME inst /\
      ev_reachable orc s C p d fn7 c sr /\ MEM c.inst_opcode [CREATE; CREATE2] /\
      LENGTH sr.vs_requests <= k /\
      (ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
       LENGTH sr.vs_requests = k /\
       ?u. ev_step orc p d 0 C c sr = OK u /\ k < LENGTH u.vs_requests)` suffices_by
    (disch_then (qx_choosel_then [`bb`, `j`, `fn7`, `bb7`, `c`, `sr`, `q`]
       (map_every assume_tac o CONJUNCTS)) >>
     `~(t with vs_gas_readings := s.vs_gas_readings).vs_call_ctx.cc_static` by
       metis_tac[inv_ev_reachable_nonstatic] >>
     `~t.vs_call_ctx.cc_static` by fs[] >>
     qexists_tac `bb` >> simp[create_halt_exempt_def, venom_state_fupdcanon] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >>
     conj_tac >- (qexistsl_tac [`bb`, `j`] >> fs[venom_state_fupdcanon]) >>
     qexistsl_tac [`j`, `fn7`, `bb7`, `c`, `sr`, `q`] >> fs[venom_state_fupdcanon]) >>
  qabbrev_tac `tOracle = t with vs_gas_readings := s.vs_gas_readings` >>
  `inst_mem_ranges inst tOracle = inst_mem_ranges inst t` by
    (irule supply_inst_mem_ranges_cong >> simp[Abbr `tOracle`] >>
     Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `in_revert_forward fn' tOracle <=> in_revert_forward fn' t` by
    simp[Abbr `tOracle`, in_revert_forward_def] >>
  `tOracle.vs_initial_fmp = t.vs_initial_fmp` by simp[Abbr `tOracle`] >>
  `~lowered_mem_fact eom C' fn' inst tOracle` by
    fs[lowered_mem_fact_def, lowered_mem_ok_def, Abbr `tOracle`,
       decodeAbortPropsTheory.decode_read_at_gas_readings] >>
  `o1_run_state_ok s` by simp[o1_run_state_ok_def] >>
  drule_all halt_bad_fact_is_observation >> strip_tac >>
  drule_all inv_observation_normalized_setup >> strip_tac >>
  `~s0.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
  drule_all inv_lookup_call_crossings >> strip_tac >>
  `wf_function fn` by metis_tac[dft_fn_rel_def] >>
  qabbrev_tac `n = k - LENGTH t.vs_requests` >>
  qabbrev_tac `creates = \i. ~MEM i consumed /\ MEM i.inst_opcode [CREATE; CREATE2]` >>
  (* Select the source CREATE that aborts or reaches the request cut. *)
  `?picked cpre c after wpre wpost m cut.
     srcpre ++ inst::srcpost = cpre ++ c::after /\ MEM inst after /\
     later = wpre ++ c::wpost /\ MEM c.inst_opcode [CREATE; CREATE2] /\
     m <= n /\ (!i. MEM i cpre ==> MEM i picked) /\ ~MEM inst picked /\
     LENGTH (FILTER (\i. MEM i picked /\ MEM i.inst_opcode [CREATE; CREATE2]) wpre) = m /\
     inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) cpre) tOracle cut /\
     (!sr. inv_ev_ftrace orc p d C cpre s0 sr /\ LENGTH (FILTER creates cpre) = m ==>
           (?u. step_inst_base c sr = Abort ExHalt_abort u) \/
           (m = n /\ ?u. step_inst_base c sr = OK u))` by
    (drule_all halt_available_source_cut >> strip_tac
     >- suspend "select_reached" >>
     suspend "select_halted") >>
  `active_inst fn' inst tOracle` by
    (qpat_assum `ev_reachable orc s C' p d fn' inst tOracle`
       (mp_tac o PURE_ONCE_REWRITE_RULE [ev_reachable_cases]) >>
     metis_tac[]) >>
  `?front aobs middle ac back.
     bb'.bb_instructions = front ++ aobs::(middle ++ ac::back) /\
     LENGTH front = LENGTH (pseudos ++ consumed) /\ aobs.inst_id = inst.inst_id /\
     MAP (\i. i.inst_id) middle = MAP (\i. i.inst_id) wpre /\ ac.inst_id = c.inst_id` by
    (irule (Q.INST [`pre` |-> `pseudos ++ consumed`, `post` |-> `wpost`,
                     `obs` |-> `inst`, `c` |-> `c`] create_halt_reference_target_split) >>
     qpat_assum `MAP _ bb'.bb_instructions = _` mp_tac >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, MAP_APPEND, MAP] >> simp[] >>
     qexists_tac `wpost` >> simp[]) >>
  `aobs = inst` by
    (`ALL_DISTINCT (fn_labels fn')` by
      fs[fn_labels_def, dft_fn_labels_map, wf_function_def] >>
     drule_all (Q.SPECL [`fn'`, `inst`, `tOracle`] active_inst_lookup_distinct) >>
     strip_tac >>
     `get_instruction bb' tOracle.vs_inst_idx = SOME aobs` by
       (simp[get_instruction_def, EL_APPEND_EQN] >> decide_tac) >>
     `lookup_block tOracle.vs_current_bb fn'.fn_blocks = SOME bb'` by
       metis_tac[] >>
     metis_tac[optionTheory.SOME_11]) >>
  `EVERY (\i. ~is_pseudo i.inst_opcode) (aobs::(middle ++ [ac]))` by
    (irule create_halt_window_output_nonpseudo >>
     conj_tac >- fs[EVERY_MEM] >>
     qexistsl_tac [`back`, `bb'`, `fn`, `fn'`, `front`] >>
     `MEM bb' fn'.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
     asm_rewrite_tac[] >> PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `LIST_REL (\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode))
     (wpre ++ [c]) (middle ++ [ac])` by
    (irule create_halt_reference_instruction_pairs >>
     conj_tac >- simp[MAP_APPEND] >>
     qexists_tac `bb.bb_instructions` >>
     conj_tac
     >- (qpat_assum `wf_function fn` mp_tac >>
         PURE_REWRITE_TAC[wf_function_def, fn_inst_ids_distinct_def] >> strip_tac >>
         `?l r. fn.fn_blocks = l ++ bb::r` by metis_tac[MEM_SPLIT] >>
         fs[MAP_APPEND, FLAT_APPEND, ALL_DISTINCT_APPEND]) >>
     conj_tac
     >- (PURE_REWRITE_TAC[EVERY_MEM] >> rpt strip_tac >>
         `MEM e bb'.bb_instructions /\ ~is_pseudo e.inst_opcode` by
           (fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
         qpat_x_assum `bb'.bb_instructions = _` kall_tac >>
         drule_all dft_fn_rel_lookup_order >>
         simp[dftScheduleOrderTheory.dft_block_rel_def] >> strip_tac >>
         qpat_x_assum `MEM e bb'.bb_instructions` mp_tac >>
         simp[MEM_APPEND, MEM_FILTER] >> fs[EVERY_MEM]) >>
     simp[MAP_APPEND, EVERY_MEM, MEM_APPEND] >>
     qpat_assum `PERM (consumed ++ inst::later) _` (mp_tac o MATCH_MP PERM_MEM_EQ) >>
     simp[MEM_APPEND] >> metis_tac[]) >>
  `LENGTH wpre = LENGTH middle` by
    (qpat_assum `MAP _ middle = MAP _ wpre`
       (mp_tac o AP_TERM ``LENGTH : num list -> num``) >> simp[]) >>
  `~is_flippable c.inst_opcode` by
    (`c.inst_opcode = CREATE \/ c.inst_opcode = CREATE2` by fs[] >>
     simp[is_flippable_def, is_commutative_def, is_comparator_def]) >>
  `ac = c` by
    (qpat_x_assum `LIST_REL _ (wpre ++ [c]) (middle ++ [ac])` mp_tac >>
     simp[LIST_REL_APPEND_EQ]) >>
  `LIST_REL (\i a. a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode))
     (inst::wpre) (inst::middle)` by
    (qpat_x_assum `LIST_REL _ (wpre ++ [c]) (middle ++ [ac])` mp_tac >>
     simp[LIST_REL_APPEND_EQ]) >>
  qabbrev_tac `ws = inst::wpre` >>
  qabbrev_tac `actual = inst::middle` >>
  `inst::later = ws ++ c::wpost` by simp[Abbr `ws`] >>
  `bb.bb_instructions = pseudos ++ (cpre ++ c::after) /\ MEM inst after` by
    metis_tac[] >>
  `MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) (pseudos ++ (consumed ++ (ws ++ c::wpost)))` by
    (qpat_assum `MAP _ bb'.bb_instructions = _` (mp_tac o REWRITE_RULE [GSYM MAP_APPEND]) >>
     qpat_assum `inst::later = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]) >>
  `PERM (consumed ++ (ws ++ c::wpost)) (cpre ++ c::after) /\
   ALL_DISTINCT (cpre ++ c::after) /\
   EVERY (\i. ~is_pseudo i.inst_opcode) (cpre ++ c::after)` by metis_tac[] >>
  `!x z. id_before (cpre ++ c::after) x z /\ id_before (consumed ++ (ws ++ c::wpost)) z x ==>
         dft_gas_swap_pair x z /\ inst_wf x /\ inst_wf z` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `fn'` |-> `fn'`, `bb` |-> `bb`, `bb'` |-> `bb'`,
                `name` |-> `s0.vs_current_bb`, `ps` |-> `pseudos`, `source` |-> `cpre ++ c::after`,
                `target` |-> `consumed ++ (ws ++ c::wpost)`] create_halt_schedule_swaps) >>
     impl_tac >- rpt (first_assum ACCEPT_TAC ORELSE conj_tac) >>
     metis_tac[]) >>
  `EVERY (\i. inst_wf i /\ ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
               i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode) ws /\
   (!i. MEM i ws /\ ~MEM i cpre ==> dft_gas_swap_pair c i) /\
   (!i. MEM i ws /\ MEM i cpre ==> dft_gas_swap_pair i inst)` by
    (mp_tac (Q.INST [`obs` |-> `inst`, `pre` |-> `cpre`, `mid` |-> `wpre`,
        `back` |-> `wpost`, `ps` |-> `pseudos`, `name` |-> `s0.vs_current_bb`,
        `c` |-> `c`, `consumed` |-> `consumed`, `after` |-> `after`,
        `bb` |-> `bb`, `bb'` |-> `bb'`, `fn` |-> `fn`, `fn'` |-> `fn'`]
         create_halt_window_inversions) >>
     impl_tac
     >- (qpat_assum `Abbrev (ws = _)` (fn th => RULE_ASSUM_TAC
           (PURE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] th,
                               GSYM APPEND_ASSOC, APPEND])) >>
         PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     fs[Abbr `ws`, MEM] >> metis_tac[]) >>
  qabbrev_tac `dirty = set (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. ~MEM i cpre) ws)))` >>
  `EVERY (\i. inst_wf i /\ MEM i (cpre ++ after) /\ ~is_pseudo i.inst_opcode) ws` by
    (`ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` by metis_tac[ALL_DISTINCT_PERM] >>
     PURE_REWRITE_TAC[EVERY_MEM] >> qx_gen_tac `i` >> strip_tac >>
     `inst_wf i /\ ~is_pseudo i.inst_opcode` by
       (qpat_assum `EVERY (\i. inst_wf i /\ _) ws` (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >>
        simp[]) >>
     `i <> c` by
       (qpat_x_assum `ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` mp_tac >>
        simp[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     qpat_x_assum `PERM (consumed ++ (ws ++ c::wpost)) _`
       (mp_tac o Q.SPEC `i` o MATCH_MP PERM_MEM_EQ) >> simp[MEM_APPEND]) >>
  `wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  `dirty = set (FLAT (MAP (\i. i.inst_outputs) (FILTER (\i. ~MEM i cpre) ws)))` by
    simp[Abbr `dirty`] >>
  drule_all (Q.INST [`ps` |-> `pseudos`, `pre` |-> `cpre`, `dirty` |-> `dirty`]
    create_halt_window_dirty) >> strip_tac >>
  qabbrev_tac `kept = \i. ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                          DISJOINT (set i.inst_outputs) dirty` >>
  qabbrev_tac `included = \i. MEM i consumed \/ MEM i cpre` >>
  qabbrev_tac `nk = \i. (included i \/ i.inst_opcode = NOP) /\
                          ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE]` >>
  `ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` by metis_tac[ALL_DISTINCT_PERM] >>
  `!i. MEM i ws ==> (kept i <=> nk i)` by
    (qx_gen_tac `i` >> strip_tac >>
     `~MEM i consumed` by
       (qpat_x_assum `ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` mp_tac >>
        simp[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[]) >>
     qpat_x_assum `!i. MEM i ws ==> (_ /\ DISJOINT _ _ <=> _)`
       (mp_tac o Q.SPEC `i`) >>
     unabbrev_all_tac >> simp[] >> tautLib.TAUT_TAC) >>
  `LIST_REL (\i a. (a = i \/ (a = flip_operands i /\ is_flippable i.inst_opcode)) /\
                    (nk i <=> kept a)) ws actual` by
    (qpat_x_assum `LIST_REL _ ws actual` mp_tac >>
     simp[LIST_REL_EL_EQN] >> strip_tac >> simp[] >>
     qx_gen_tac `pos` >> strip_tac >>
     `nk (EL pos ws) <=> kept (EL pos ws)` by
       (qpat_assum `!i. MEM i ws ==> (kept i <=> nk i)`
          (mp_tac o Q.SPEC `EL pos ws`) >> simp[EL_MEM] >> tautLib.TAUT_TAC) >>
     first_x_assum (qspec_then `pos` mp_tac) >> simp[] >> strip_tac >> simp[] >>
     drule create_halt_flip_fields >>
     qunabbrev_tac `kept` >> BETA_TAC >> PURE_REWRITE_TAC[flip_operands_inst_outputs, MEM, OR_CLAUSES] >> tautLib.TAUT_TAC) >>
  `PERM (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) ws)
        (FILTER (\x. ~MEM x consumed /\ MEM x.inst_opcode [CREATE; CREATE2]) cpre)` by
    (irule create_halt_count_creates >> qexistsl_tac [`after`, `wpost`, `c`] >>
     simp[] >> metis_tac[]) >>
  `EVERY (\i. MEM i.inst_opcode [CREATE; CREATE2] ==> MEM i cpre) ws` by
    (PURE_REWRITE_TAC[EVERY_MEM] >> qx_gen_tac `i` >> BETA_TAC >> strip_tac >> DISCH_TAC >>
     qpat_x_assum `PERM (FILTER _ ws) (FILTER _ cpre)`
       (mp_tac o Q.SPEC `i` o MATCH_MP PERM_MEM_EQ) >> simp[MEM_FILTER, MEM] >> fs[MEM]) >>
  `LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws) = m` by
    (`FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws =
      FILTER (\i. MEM i picked /\ MEM i.inst_opcode [CREATE; CREATE2]) ws` by
       (PURE_REWRITE_TAC[FILTER_EQ] >>
        qpat_assum `EVERY (\i. MEM i.inst_opcode [CREATE; CREATE2] ==> MEM i cpre) ws`
          (assume_tac o REWRITE_RULE [EVERY_MEM]) >> metis_tac[]) >>
     qpat_x_assum `FILTER _ ws = FILTER _ ws` (fn th => PURE_REWRITE_TAC [th]) >>
     qunabbrev_tac `ws` >> PURE_REWRITE_TAC[FILTER] >> BETA_TAC >>
     ASM_REWRITE_TAC [AND_CLAUSES, COND_CLAUSES]) >>
  `inv_ev_ftrace orc p d C (consumed ++ FILTER (\x. ~MEM x consumed) cpre) s0 cut` by
    metis_tac[inv_ev_ftrace_append] >>
  `inv_ev_ftrace orc p d C (FILTER included (cpre ++ c::after)) s0 cut` by
    (`FILTER included (cpre ++ c::after) = cpre ++ FILTER (\x. MEM x consumed) (c::after)` by
       (PURE_ONCE_REWRITE_TAC[FILTER_APPEND_DISTRIB] >>
        `FILTER included cpre = cpre` by simp[FILTER_EQ_ID, EVERY_MEM, Abbr `included`] >>
        `FILTER included (c::after) = FILTER (\x. MEM x consumed) (c::after)` by
          (simp[FILTER_EQ] >> qpat_x_assum `ALL_DISTINCT (cpre ++ c::after)` mp_tac >>
           simp[ALL_DISTINCT_APPEND, MEM, Abbr `included`] >> metis_tac[]) >>
        simp[]) >>
     qpat_x_assum `FILTER included (cpre ++ c::after) = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     irule (Q.INST [`srcpre` |-> `cpre`, `srcpost` |-> `c::after`] inv_lookup_completed_prefix_sort) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`bb`, `bb'`, `fn`, `fn'`, `ws ++ c::wpost`,
                   `s0.vs_current_bb`, `pseudos`] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (PURE_REWRITE_TAC[GSYM MAP_APPEND] >> first_assum ACCEPT_TAC))) >>
  `?sr rcreate.
    inv_ev_ftrace orc p d C cpre s0 sr /\ inv_ev_ftrace orc p d C (FILTER nk ws) tOracle rcreate /\
    (!op. MEM op c.inst_operands ==> eval_operand op sr = eval_operand op rcreate) /\
    sr.vs_initial_fmp = rcreate.vs_initial_fmp /\ sr.vs_current_bb = rcreate.vs_current_bb /\
    sr.vs_call_entry_fmp = rcreate.vs_call_entry_fmp /\ sr.vs_call_ctx = rcreate.vs_call_ctx /\
    sr.vs_outcomes = rcreate.vs_outcomes /\ sr.vs_requests = rcreate.vs_requests /\
    LENGTH sr.vs_requests <= LENGTH rcreate.vs_requests +
       LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2])
          (FILTER (\x. ~MEM x (consumed ++ ws)) cpre))` by
    (mp_tac (Q.INST [`sp` |-> `cpre`, `i` |-> `c`, `ss` |-> `after`,
       `a` |-> `ws`, `b` |-> `wpost`, `r` |-> `tOracle`, `u` |-> `cut`,
       `included` |-> `included`, `consumed` |-> `consumed`, `s0` |-> `s0`]
       prefix_create_fields) >>
     impl_tac
     >- (simp[EVERY_MEM, Abbr `included`, inv_memory_observation_def] >>
         rpt conj_tac
         >- (qx_gen_tac `z` >> strip_tac >>
             qpat_x_assum `EVERY (\i. inst_wf i /\ ~is_terminator _ /\ _) ws`
               (mp_tac o Q.SPEC `z` o REWRITE_RULE [EVERY_MEM]) >> simp[])
         >- (qpat_assum `!x z. id_before (cpre ++ c::after) x z /\ _ ==> _` mp_tac >>
             simp[])
         >- fs[MEM]) >>
     strip_tac >> qexistsl_tac [`sr`, `ra`] >> qunabbrev_tac `nk` >> BETA_TAC >> fs[]) >>
  `inv_ev_ftrace orc p d C (FILTER kept actual) tOracle rcreate` by
    (irule create_halt_reference_replay >> qexistsl_tac [`nk`, `ws`] >> simp[]) >>
  `EVERY (\x. ~MEM x.inst_opcode [INVOKE; CALL; STATICCALL; DELEGATECALL]) (FILTER nk ws)` by
    (simp[EVERY_MEM, MEM_FILTER, MEM] >> qx_gen_tac `i` >> strip_tac >>
     qpat_assum `EVERY (\i. inst_wf i /\ ~is_terminator _ /\ _) ws`
       (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >>
     simp[] >> Cases_on `i.inst_opcode` >> simp[write_effects_def, all_effects_def]) >>
  `FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) (FILTER nk ws) =
   FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) ws` by
    (simp[FILTER_FILTER, FILTER_EQ, Abbr `nk`, Abbr `included`] >>
     qx_gen_tac `i` >> strip_tac >>
     qpat_x_assum `EVERY (\i. MEM i.inst_opcode [CREATE; CREATE2] ==> MEM i cpre) ws`
       (mp_tac o Q.SPEC `i` o REWRITE_RULE [EVERY_MEM]) >>
     simp[MEM] >> Cases_on `i.inst_opcode` >> simp[]) >>
  `LENGTH rcreate.vs_requests = LENGTH t.vs_requests + m` by
    (drule_all create_halt_trace_request_length >>
     qpat_assum `LENGTH (FILTER _ ws) = m` (mp_tac o REWRITE_RULE [MEM]) >>
     simp[Abbr `tOracle`] >> decide_tac) >>
  `LENGTH sr.vs_requests <= k` by fs[Abbr `n`] >>
  `ev_reachable orc s C p d fn c sr` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`cpre`, `bb`, `startinst`, `pseudos`, `after`, `s0`] >> simp[]) >>
  `lowered_mem_fact eom C fn c sr` by metis_tac[] >>
  `LENGTH (FILTER creates cpre) = m` by
    (qpat_assum `PERM (FILTER _ ws) (FILTER _ cpre)` (mp_tac o MATCH_MP PERM_LENGTH) >>
     simp[Abbr `creates`]) >>
  `?u. step_inst_base c
        (rcreate with vs_outcomes := TAKE (n - m) rcreate.vs_outcomes) =
       Abort ExHalt_abort u` by
    (`(?u. step_inst_base c sr = Abort ExHalt_abort u) \/
        (m = n /\ ?u. step_inst_base c sr = OK u)` by
       (first_x_assum (qspec_then `sr` mp_tac) >> simp[]) >>
     MATCH_MP_TAC (Q.INST [`s` |-> `sr`] create_halt_clip_exhalt) >>
     `!op. MEM op c.inst_operands ==>
       eval_operand op sr =
       eval_operand op (rcreate with vs_outcomes := TAKE (n - m) rcreate.vs_outcomes)` by
       (qx_gen_tac `opnd` >>
        qpat_assum `!op. MEM op c.inst_operands ==> _` (mp_tac o Q.SPEC `opnd`) >>
        Cases_on `opnd` >> simp[eval_operand_def, lookup_var_def]) >>
     simp[TAKE_0] >>
     metis_tac[]) >>
  qabbrev_tac `j = LENGTH front + LENGTH actual` >>
  `active_inst fn' c (rcreate with vs_inst_idx := j)` by
    (`rcreate.vs_current_bb = tOracle.vs_current_bb` by
       (`EVERY (\i. i.inst_opcode <> INVOKE) (FILTER nk ws)` by
          (qpat_x_assum `EVERY (\x. ~MEM x.inst_opcode _) (FILTER nk ws)` mp_tac >>
           simp[EVERY_MEM, MEM] >> metis_tac[]) >>
        drule_all (Q.SPECL [`FILTER nk ws`, `tOracle`, `rcreate`]
          create_halt_trace_noninvoke_frame) >> simp[]) >>
     `lookup_block rcreate.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
     `MEM bb' fn'.fn_blocks /\ bb'.bb_label = rcreate.vs_current_bb` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     PURE_REWRITE_TAC[active_inst_def] >> qexists_tac `bb'` >>
     simp[Abbr `j`, Abbr `actual`, EL_APPEND_EQN] >> metis_tac[]) >>
  `inst_mem_ranges c sr = inst_mem_ranges c (rcreate with vs_inst_idx := j)` by
    (irule supply_inst_mem_ranges_cong >> simp[eval_op_inst_idx]) >>
  `lowered_mem_fact eom C' fn' c (rcreate with vs_inst_idx := j)` by
    (`active_inst fn c sr` by
       (qpat_x_assum `ev_reachable orc s C p d fn c sr` mp_tac >>
        simp[Once ev_reachable_cases] >> metis_tac[]) >>
     `~decode_read_at fn c sr` by
       (strip_tac >> drule decodeAbortDefsTheory.decode_read_at_opcode >> fs[]) >>
     mp_tac (Q.INST [`fn` |-> `fn`, `inst` |-> `c`, `sS` |-> `sr`,
       `t` |-> `rcreate with vs_inst_idx := j`, `C` |-> `C`, `C'` |-> `C'`,
       `eom` |-> `eom`] halt_observation_paired_fact) >> simp[] >> metis_tac[]) >>
  qabbrev_tac `tCut = t with
    <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb' t;
      vs_outcomes := TAKE n t.vs_outcomes|>` >>
  `~t.vs_call_ctx.cc_static` by
    (`~tOracle.vs_call_ctx.cc_static` by metis_tac[inv_ev_reachable_nonstatic] >>
     fs[Abbr `tOracle`]) >>
  `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by fs[Abbr `tOracle`] >>
  `lookup_block tCut.vs_current_bb fn'.fn_blocks = SOME bb'` by
    (simp[Abbr `tCut`] >> metis_tac[]) >>
  `gas_ahead_agree_upto orc p d fn' tCut n` by
    (irule gas_ahead_agree_upto_bridge >>
     qunabbrev_tac `tCut` >>
     MATCH_MP_TAC (Q.INST [`bb` |-> `bb'`, `os` |-> `TAKE n t.vs_outcomes`] gas_pad_agree) >>
     asm_rewrite_tac[]) >>
  `tCut.vs_inst_idx = LENGTH front` by fs[Abbr `tCut`, Abbr `tOracle`] >>
  `bb'.bb_instructions = front ++ actual ++ c::back` by
    (PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >>
     qpat_assum `Abbrev (actual = _)` (fn th =>
       PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th, APPEND]) >>
     metis_tac[]) >>
  drule_all create_halt_window_actual >> strip_tac >>
  `LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) actual) = m` by
    metis_tac[] >>
  `!i l. MEM i (actual ++ [c]) /\ MEM (Label l) i.inst_operands ==>
         l IN FDOM tCut.vs_labels` by
    (`tOracle.vs_current_bb = t.vs_current_bb` by simp[Abbr `tOracle`] >>
     `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb'` by metis_tac[] >>
     `EVERY (\i. ~is_terminator i.inst_opcode /\ ~is_pseudo i.inst_opcode /\
                 i.inst_opcode <> INVOKE /\
                 Eff_MEMORY NOTIN write_effects i.inst_opcode) actual` by
       (qpat_x_assum `EVERY (\i. inst_wf i /\ ~is_terminator _ /\ _) actual` mp_tac >>
        simp[EVERY_MEM] >> metis_tac[]) >>
     `ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings)` by
       metis_tac[Abbr `tOracle`] >>
     mp_tac (Q.INST [`initial` |-> `s`, `fn` |-> `fn`, `fn'` |-> `fn'`,
          `bb` |-> `bb`, `bb'` |-> `bb'`, `ws` |-> `actual`, `t` |-> `t`,
          `front` |-> `front`, `back` |-> `back`, `c` |-> `c`, `n` |-> `n`]
       create_halt_window_labels_bound) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qunabbrev_tac `tCut` >> simp[]) >>
  `!v. v NOTIN dirty ==> lookup_var v tCut = lookup_var v tOracle` by
    (qunabbrev_tac `tCut` >> qunabbrev_tac `tOracle` >> simp_tac (srw_ss()) [lookup_var_def]) >>
  `tCut with <|vs_vars := tOracle.vs_vars; vs_inst_idx := tOracle.vs_inst_idx;
          vs_outcomes := tOracle.vs_outcomes; vs_gas_readings := tOracle.vs_gas_readings|> = tOracle` by
    (qunabbrev_tac `tCut` >> qunabbrev_tac `tOracle` >>
     simp_tac (srw_ss()) [venom_state_component_equality]) >>
  `tCut.vs_outcomes = TAKE n tOracle.vs_outcomes` by
    (qunabbrev_tac `tCut` >> qunabbrev_tac `tOracle` >> simp_tac (srw_ss()) []) >>
  qabbrev_tac `todo = FILTER (\x. ~MEM x consumed) (cpre ++ c::after)` >>
  `dft_remaining_inv fn bb todo tOracle` by
    (qunabbrev_tac `todo` >> irule inv_ftrace_remaining >>
     `EVERY inst_wf bb.bb_instructions` by
       (qpat_assum `dft_fn_rel fn fn'`
         mp_tac >> PURE_REWRITE_TAC[dft_fn_rel_def, fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     `dft_remaining_inv fn bb (cpre ++ c::after) s0` by metis_tac[] >>
     `ALL_DISTINCT consumed /\ EVERY (\i. MEM i (cpre ++ c::after)) consumed` by
       (qpat_x_assum `ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` mp_tac >>
        qpat_x_assum `PERM (consumed ++ (ws ++ c::wpost)) (cpre ++ c::after)`
          (mp_tac o MATCH_MP PERM_MEM_EQ) >>
        simp[EVERY_MEM, MEM_APPEND, ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexistsl_tac [`C`, `d`, `orc`, `p`, `s0`] >> simp[]) >>
  `PERM (ws ++ c::wpost) todo` by
    (mp_tac (ISPECL (map Term [`(\x. ~MEM x consumed):instruction -> bool`,
           `consumed ++ (ws ++ c::wpost):instruction list`, `cpre ++ c::after:instruction list`])
       PERM_FILTER) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     `FILTER (\x. ~MEM x consumed) (consumed ++ (ws ++ c::wpost)) = ws ++ c::wpost` by
       (PURE_ONCE_REWRITE_TAC[FILTER_APPEND_DISTRIB] >>
        `FILTER (\x. ~MEM x consumed) consumed = []` by simp[FILTER_EQ_NIL, EVERY_MEM] >>
        qpat_assum `FILTER _ consumed = []` (fn th => PURE_REWRITE_TAC [th, APPEND]) >>
        PURE_REWRITE_TAC[FILTER_EQ_ID, EVERY_MEM] >>
        qpat_x_assum `ALL_DISTINCT (consumed ++ (ws ++ c::wpost))` mp_tac >>
        PURE_REWRITE_TAC[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
     qpat_assum `FILTER _ (consumed ++ (ws ++ c::wpost)) = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     qunabbrev_tac `todo` >> simp_tac (srw_ss()) []) >>
  `!prod user. MEM prod todo /\ MEM user todo /\
         id_before (MAP (\i. i.inst_id) bb.bb_instructions) prod.inst_id user.inst_id /\
         id_before (ws ++ c::wpost) user prod ==> dft_gas_swap_pair prod user` by
    (qx_genl_tac [`prod`, `user`] >> strip_tac >>
     `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
       metis_tac[bb_inst_ids_distinct, wf_function_def] >>
     `MEM prod bb.bb_instructions /\ MEM user bb.bb_instructions` by
       (qpat_assum `bb.bb_instructions = pseudos ++ (cpre ++ c::after)`
          (fn th => PURE_REWRITE_TAC [th, MEM_APPEND]) >>
        qpat_assum `MEM prod todo` mp_tac >> qpat_assum `MEM user todo` mp_tac >>
        qunabbrev_tac `todo` >> PURE_REWRITE_TAC[MEM_FILTER, MEM_APPEND] >> tautLib.TAUT_TAC) >>
     `id_before bb.bb_instructions prod user` by metis_tac[id_before_ids_invert] >>
     `id_before (cpre ++ c::after) prod user` by
       (qpat_x_assum `id_before bb.bb_instructions prod user` mp_tac >>
        qpat_assum `bb.bb_instructions = pseudos ++ (cpre ++ c::after)`
          (fn th => PURE_REWRITE_TAC [th, id_before_append]) >>
        `~MEM prod pseudos` by
          (qpat_assum `MEM prod todo` mp_tac >> qunabbrev_tac `todo` >>
           PURE_REWRITE_TAC[MEM_FILTER] >>
           qpat_assum `EVERY (\i. ~is_pseudo i.inst_opcode) (cpre ++ c::after)`
             (mp_tac o Q.SPEC `prod` o REWRITE_RULE [EVERY_MEM]) >>
           qpat_assum `EVERY (\i. is_pseudo i.inst_opcode) pseudos`
             (mp_tac o Q.SPEC `prod` o REWRITE_RULE [EVERY_MEM]) >> BETA_TAC >> tautLib.TAUT_TAC) >>
        simp[] >> metis_tac[id_before_mem]) >>
     metis_tac[id_before_append_right]) >>
  `!a i b v. ws ++ [c] = a ++ i::b /\ MEM v (inst_uses i) ==>
      v IN FDOM tOracle.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a` by
    (rpt strip_tac >>
     `ws ++ c::wpost = a ++ i::(b ++ wpost)` by
       (qpat_assum `ws ++ [c] = _` (mp_tac o AP_TERM ``\xs:instruction list. xs ++ wpost``) >>
        PURE_REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
     mp_tac (Q.INST [`a` |-> `a`, `i` |-> `i`, `b` |-> `b ++ wpost`,
        `fn` |-> `fn`, `bb` |-> `bb`, `s` |-> `tOracle`, `todo` |-> `todo`]
       create_halt_window_operands) >>
     `PERM (a ++ i::(b ++ wpost)) todo` by metis_tac[] >> simp[]) >>
  `!a i b v. actual ++ [c] = a ++ i::b /\ MEM v (inst_uses i) ==>
      v IN FDOM tCut.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) a` by
    (rpt strip_tac >>
     `LIST_REL (\x y. y = x \/ (y = flip_operands x /\ is_flippable x.inst_opcode))
        (ws ++ [c]) (actual ++ [c])` by
       (irule LIST_REL_APPEND_suff >> simp[]) >>
     `?prefix h suffix. ws ++ [c] = prefix ++ h::suffix /\
         LIST_REL (\x y. y = x \/ (y = flip_operands x /\ is_flippable x.inst_opcode)) prefix a /\
         set (inst_uses i) = set (inst_uses h)` by
       (qpat_x_assum `LIST_REL _ (ws ++ [c]) (actual ++ [c])` mp_tac >>
        qpat_assum `actual ++ [c] = a ++ i::b` (fn th => PURE_REWRITE_TAC [th]) >>
        PURE_ONCE_REWRITE_TAC[LIST_REL_SPLIT2] >>
        PURE_REWRITE_TAC[LIST_REL_CONS2] >>
        REPEAT (pop_assum kall_tac) >> metis_tac[create_halt_flip_fields]) >>
     `MEM v (inst_uses h)` by
       (qpat_assum `set (inst_uses i) = set (inst_uses h)`
          (mp_tac o Q.SPEC `v` o SIMP_RULE (srw_ss()) [EXTENSION]) >> simp[]) >>
     `FDOM tCut.vs_vars = FDOM tOracle.vs_vars` by
       (qunabbrev_tac `tCut` >> qunabbrev_tac `tOracle` >> simp_tac (srw_ss()) []) >>
     `v IN FDOM tOracle.vs_vars \/ EXISTS (\x. MEM v x.inst_outputs) prefix` by
       (qpat_assum `!a i b v. ws ++ [c] = _ /\ _ ==> _`
          (MATCH_MP_TAC o Q.SPECL [`prefix`, `h`, `suffix`, `v`]) >>
        ASM_REWRITE_TAC []) >>
     simp[] >>
     `?pos. pos < LENGTH prefix /\ MEM v (EL pos prefix).inst_outputs` by
       (qpat_x_assum `EXISTS _ prefix` mp_tac >> simp[EXISTS_MEM, MEM_EL] >> metis_tac[]) >>
     qpat_x_assum `LIST_REL _ prefix a` mp_tac >> simp[LIST_REL_EL_EQN] >> strip_tac >>
     DISJ2_TAC >> simp[EXISTS_MEM] >>
     qexists_tac `EL pos a` >> conj_tac >- metis_tac[EL_MEM] >>
     qpat_assum `!n. n < LENGTH prefix ==> _` (mp_tac o Q.SPEC `pos`) >>
     simp[flip_operands_inst_outputs] >> metis_tac[flip_operands_inst_outputs]) >>
  `!a i b ra read_cut. actual = a ++ i::b /\ kept i /\
         Eff_MEMORY IN read_effects i.inst_opcode /\
         inv_ev_ftrace orc p d C (FILTER kept a) tOracle ra /\
         read_cut = (ra with vs_inst_idx := LENGTH front + LENGTH a) ==>
         EVERY (\(off,len). len = 0 \/ off + len <= eom \/ w2n read_cut.vs_initial_fmp <= off)
           (inst_mem_ranges i read_cut)` by
    (rpt gen_tac >> strip_tac >>
     `inst_mem_ranges i read_cut = inst_mem_ranges i ra` by
       (irule supply_inst_mem_ranges_cong >> simp[eval_op_inst_idx]) >>
     simp[] >>
     mp_tac (Q.INST [`initial` |-> `s`, `pre` |-> `cpre`, `ps` |-> `pseudos`,
       `first` |-> `startinst`, `union_state` |-> `cut`, `r` |-> `tOracle`]
       halt_window_kept_read_ranges) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         TRY (simp[Abbr `included`, Abbr `nk`] >> NO_TAC)
         >- (rpt gen_tac >> strip_tac >> metis_tac[]) >>
         PURE_REWRITE_TAC [EVERY_MEM] >> qx_gen_tac `wi` >> strip_tac >>
         qpat_assum `EVERY (\i. inst_wf i /\ ~is_terminator _ /\ _) ws`
           (mp_tac o Q.SPEC `wi` o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
     disch_then (qspecl_then [`a`, `i`, `b`, `ra`] mp_tac) >> simp[]) >>
  `sr.vs_current_bb = t.vs_current_bb /\
    lookup_block sr.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `inv_ev_ftrace orc p d C cpre s0 sr`
       (assume_tac o MATCH_MP inv_ev_ftrace_current_bb) >>
     fs[Abbr `tOracle`]) >>
  `?q. get_instruction bb (SUC sr.vs_inst_idx + q) = SOME inst` by
    (`sr.vs_inst_idx = LENGTH pseudos + LENGTH cpre` by
       metis_tac[inv_ev_ftrace_idx] >>
     `bb.bb_instructions = (pseudos ++ cpre) ++ c::after` by
       (qpat_assum `srcpre ++ inst::srcpost = cpre ++ c::after` mp_tac >>
        simp[]) >>
     qpat_assum `MEM inst after` (mp_tac o REWRITE_RULE [MEM_EL]) >>
     disch_then (qx_choose_then `q` strip_assume_tac) >>
     qexists_tac `q` >>
     `SUC sr.vs_inst_idx + q - LENGTH (pseudos ++ cpre) = SUC q` by
       (simp[] >> decide_tac) >>
     `~(SUC sr.vs_inst_idx + q < LENGTH (pseudos ++ cpre))` by
       (simp[] >> decide_tac) >>
     simp[get_instruction_def, EL_APPEND_EQN, EL_CONS] >>
     AP_THM_TAC >> AP_TERM_TAC >> decide_tac) >>
  rename1 `get_instruction bb (SUC sr.vs_inst_idx + q) = SOME inst` >>
  (Q.SUBGOAL_THEN `oversized fn' \/ inst_create_size_ok c rcreate` assume_tac
   >- (Cases_on `inst_create_size_ok c sr`
     >- (disj2_tac >> metis_tac[create_size_ok_agree]) >>
     disj1_tac >> simp[Abbr `oversized`] >>
     qexistsl_tac [`fn`, `bb`, `c`, `sr`, `q`] >> fs[])) >>

  (Q.SUBGOAL_THEN `(?u. step_inst_base c sr = Abort ExHalt_abort u) \/
    (m = n /\ ?u. step_inst_base c sr = OK u)` assume_tac
   >- (first_x_assum (qspec_then `sr` mp_tac) >> simp[])) >>
  (Q.SUBGOAL_THEN
     `ev_step orc p d 0 C c sr = Abort ExHalt_abort (halt_state (set_returndata [] sr)) \/
      LENGTH sr.vs_requests = k /\
      ?u. ev_step orc p d 0 C c sr = OK u /\ k < LENGTH u.vs_requests` assume_tac
   >- (qpat_assum `(?u. step_inst_base c sr = Abort ExHalt_abort u) \/ _`
       (DISJ_CASES_THEN strip_assume_tac)
     >- metis_tac[inv_create_exhalt_from_base] >>
     disj2_tac >>
     rename1 `step_inst_base c sr = OK successor` >>
     `ev_step orc p d 0 C c sr = OK successor` by
       (qpat_assum `MEM c.inst_opcode [CREATE; CREATE2]`
          (mp_tac o REWRITE_RULE [MEM]) >>
        strip_tac >> simp[ev_step_ordinary, step_inst_non_invoke]) >>
     `LENGTH sr.vs_requests = k` by (fs[Abbr `n`] >> decide_tac) >>
     simp[] >>
     drule_all inv_ev_create_request_step >> strip_tac >> fs[Abbr `n`] >> decide_tac)) >>
  `get_instruction bb' j = SOME c` by
    simp[Abbr `j`, get_instruction_def, EL_APPEND_EQN] >>
  qexistsl_tac [`bb'`, `j`, `fn`, `bb`, `c`, `sr`, `q`] >>
  `tCut.vs_current_bb = t.vs_current_bb` by simp[Abbr `tCut`] >>
  simp[] >>
  `create_halt_run M fn' bb' j {} tCut` suffices_by
    (qunabbrev_tac `tCut` >> qunabbrev_tac `n` >> simp[venom_state_fupdcanon]) >>

  `!i. kept i <=> ~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
                  DISJOINT (set i.inst_outputs) dirty` by
    (qunabbrev_tac `kept` >> simp_tac (srw_ss()) []) >>
  `j = LENGTH front + LENGTH actual` by simp_tac (srw_ss()) [Abbr `j`] >>
  `{} SUBSET dirty` by simp_tac (srw_ss()) [] >>
  `LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2]) actual) <= n` by
    ASM_REWRITE_TAC [] >>
  qunabbrev_tac `M` >>
  MATCH_MP_TAC (Q.SPECL [`actual`, `front`, `tCut`, `tOracle`, `{}`, `n`]
    (Q.INST [`C` |-> `C`, `C'` |-> `C'`, `fn` |-> `fn'`, `bb` |-> `bb'`,
      `kept` |-> `kept`, `dirty` |-> `dirty`, `c` |-> `c`, `j` |-> `j`,
      `back` |-> `back`, `eom` |-> `eom`, `oversized` |-> `oversized`]
        create_halt_run_window_size)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qpat_assum `!a i b ra cut. _ ==> EVERY _ (inst_mem_ranges i cut)`
        (fn th => REPEAT (pop_assum kall_tac) >> assume_tac th) >>
      metis_tac[]) >>
  qexists_tac `rcreate` >> ASM_REWRITE_TAC [] >> simp_tac (srw_ss()) [] >>
  qpat_assum `oversized fn' \/ inst_create_size_ok c rcreate` mp_tac >> simp[] >> metis_tac[]
QED


Resume dft_create_halt_core[select_reached]:
  `ev_reachable orc s C p d fn inst sS` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`srcpre`, `bb`, `startinst`, `pseudos`, `srcpost`, `s0`] >>
     simp[]) >>
  `inst_mem_ranges inst sS = inst_mem_ranges inst tOracle` by
    metis_tac[halt_crossing_trace_fields] >>
  `sS.vs_current_bb = tOracle.vs_current_bb /\
    sS.vs_initial_fmp = tOracle.vs_initial_fmp` by
    metis_tac[halt_crossing_trace_fields] >>
  `active_inst fn inst sS /\ active_inst fn' inst tOracle` by
    (conj_tac
     >- (qpat_assum `ev_reachable orc s C p d fn inst sS` mp_tac >>
         rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
     qpat_assum `ev_reachable orc s C' p d fn' inst tOracle` mp_tac >>
     rewrite_tac[Once ev_reachable_cases] >> metis_tac[]) >>
  `inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS` by
    (irule (iffLR inv_ev_ftrace_slice) >>
     conj_tac >- (qexistsl_tac [`pseudos`, `inst::srcpost`] >> simp[APPEND_ASSOC]) >>
     first_assum ACCEPT_TAC) >>
  `decode_read_at fn inst sS ==> decode_read_at (dft_fn fn) inst tOracle` by
    (strip_tac >> irule inv_static_observation_decode_read >>
     conj_tac >- metis_tac[] >>
     qexistsl_tac [`C`, `bb`, `bb'`, `consumed`, `d`, `later`, `orc`, `p`,
       `pseudos`, `s0`, `sS`, `srcpost`, `srcpre`] >> gvs[]) >>
  `k < LENGTH sS.vs_requests` by
    (CCONTR_TAC >> `LENGTH sS.vs_requests <= k` by decide_tac >>
     `lowered_mem_fact eom C fn inst sS` by metis_tac[] >>
     metis_tac[halt_observation_paired_fact]) >>
  `EVERY (\x. dft_gas_swap_pair x inst) (FILTER (\i. ~MEM i consumed) srcpre) /\
   EVERY (\x. dft_gas_swap_pair x inst) (FILTER (\i. MEM i consumed) srcpost)` by
    (fs[EVERY_MEM] >> metis_tac[dft_gas_swap_pair_sym]) >>
  mp_tac (Q.SPECL [`FILTER (\i. ~MEM i consumed) srcpre`, `tOracle`, `u`]
    (Q.INST [`ctx` |-> `C`, `obs` |-> `inst`]
      inv_ev_crossed_request_trace)) >> simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`FILTER (\i. MEM i consumed) srcpost`, `sS`, `u`]
    (Q.INST [`ctx` |-> `C`, `obs` |-> `inst`] inv_ev_crossed_request_trace)) >>
  simp[] >> strip_tac >>
  `LENGTH tOracle.vs_requests = LENGTH t.vs_requests` by simp[Abbr `tOracle`] >>
  `k - LENGTH t.vs_requests <
   LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2])
     (FILTER (\i. ~MEM i consumed) srcpre))` by
    (qpat_assum `tOracle.vs_requests ++ extra = sS.vs_requests ++ extra'`
       (mp_tac o AP_TERM ``LENGTH : call_request list -> num``) >>
     simp[] >> decide_tac) >>
  drule_all (Q.INST [`n` |-> `n`, `obs` |-> `inst`] create_halt_select_crossed_create) >>
  strip_tac >>
  `?cpre cpost. srcpre = cpre ++ c::cpost` by metis_tac[MEM_SPLIT] >>
  `?cut. inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) cpre) tOracle cut` by
    (qpat_assum `srcpre = cpre ++ c::cpost` (fn eq =>
       qpat_assum `inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) srcpre) tOracle u`
         (mp_tac o PURE_ONCE_REWRITE_RULE [eq])) >>
     PURE_REWRITE_TAC[FILTER_APPEND_DISTRIB, inv_ev_ftrace_append] >> metis_tac[]) >>
  qexistsl_tac [`srcpre`, `cpre`, `c`, `cpost ++ inst::srcpost`,
                `wpre`, `wpost`, `cut`] >>
  `LENGTH (FILTER (\i. MEM i srcpre /\ (i.inst_opcode = CREATE \/ i.inst_opcode = CREATE2)) wpre) = n` by
    (qpat_assum `LENGTH (FILTER _ wpre) = _` (assume_tac o REWRITE_RULE [MEM]) >>
     qpat_assum `Abbrev (n = _)` (fn th =>
       PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `LENGTH (FILTER _ wpre) = n` (fn th => PURE_REWRITE_TAC [th]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (simp[MEM_APPEND] >> NO_TAC) >>
  TRY (qpat_assum `MEM c.inst_opcode [CREATE; CREATE2]`
         (ACCEPT_TAC o REWRITE_RULE [MEM]))
  >- (qpat_assum `ALL_DISTINCT (srcpre ++ inst::srcpost)` mp_tac >>
      PURE_REWRITE_TAC[ALL_DISTINCT_APPEND, MEM] >> metis_tac[]) >>
  rpt strip_tac >> DISJ2_TAC >> simp[] >>
  `inv_ev_ftrace orc p d C (c::cpost) sr sS` by
    (qpat_assum `srcpre = cpre ++ c::cpost` (fn eq =>
       qpat_assum `inv_ev_ftrace orc p d C srcpre s0 sS`
         (mp_tac o PURE_ONCE_REWRITE_RULE [eq])) >>
     PURE_REWRITE_TAC [inv_ev_ftrace_append] >> metis_tac[create_halt_ftrace_unique]) >>
  `c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE` by fs[MEM] >>
  qpat_assum `inv_ev_ftrace orc p d C (c::cpost) sr sS`
    (strip_assume_tac o PURE_ONCE_REWRITE_RULE [inv_ev_ftrace_def]) >>
  qpat_assum `c.inst_opcode <> GAS` (fn gas =>
    qpat_assum `c.inst_opcode <> INVOKE` (fn invoke =>
      qpat_assum `ev_step orc p d _ C c sr = OK _`
        (assume_tac o SIMP_RULE bool_ss [gas, invoke, ev_step_ordinary, step_inst_non_invoke]))) >>
  metis_tac[]
QED

Resume dft_create_halt_core[select_halted]:
  `bb.bb_instructions = pseudos ++ (pre ++ x::(post ++ inst::srcpost))` by
    (asm_rewrite_tac[] >> pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  `ev_reachable orc s C p d fn x sX` by
    (irule halt_ftrace_reaches_next >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`pre`, `bb`, `startinst`, `pseudos`, `post ++ inst::srcpost`, `s0`] >>
     simp[]) >>
  qabbrev_tac `m = MIN n (LENGTH (FILTER creates pre))` >>
  `LENGTH (FILTER creates (pre ++ [x])) = SUC (LENGTH (FILTER creates pre))` by
    simp[FILTER_APPEND_DISTRIB, Abbr `creates`] >>
  `m < LENGTH (FILTER creates (pre ++ [x]))` by simp[Abbr `m`, arithmeticTheory.MIN_DEF] >>
  `PERM (consumed ++ inst::later) ((pre ++ [x]) ++ inst::(post ++ srcpost))` by
    (irule PERM_ALL_DISTINCT >>
     qpat_assum `PERM (consumed ++ inst::later) (srcpre ++ inst::srcpost)`
       (fn th => PURE_REWRITE_TAC [MATCH_MP PERM_MEM_EQ th]) >>
     `ALL_DISTINCT (consumed ++ inst::later)` by metis_tac[ALL_DISTINCT_PERM] >>
     fs[ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac[]) >>
  `ALL_DISTINCT ((pre ++ [x]) ++ inst::(post ++ srcpost))` by
    metis_tac[ALL_DISTINCT_PERM] >>
  mp_tac (Q.INST [`n` |-> `m`, `srcpre` |-> `pre ++ [x]`,
      `srcpost` |-> `post ++ srcpost`, `obs` |-> `inst`]
    create_halt_select_crossed_create) >>
  impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     `FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
        (FILTER (\i. ~MEM i consumed) (pre ++ [x])) = FILTER creates (pre ++ [x])` by
       simp[FILTER_FILTER, Abbr `creates`, CONJ_COMM] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`wpre`, `c`, `wpost`] strip_assume_tac) >>
  `?cpre rest. pre ++ [x] = cpre ++ c::rest` by metis_tac[MEM_SPLIT] >>
  `LENGTH cpre <= LENGTH pre` by
    (qpat_assum `pre ++ [x] = _` (mp_tac o AP_TERM ``LENGTH : instruction list -> num``) >>
     simp[] >> decide_tac) >>
  `cpre = TAKE (LENGTH cpre) pre` by
    (qpat_assum `pre ++ [x] = _`
       (mp_tac o AP_TERM ``TAKE (LENGTH (cpre:instruction list)) : instruction list -> instruction list``) >>
     qpat_assum `LENGTH cpre <= LENGTH pre`
       (fn bound => simp_tac bool_ss
         [TAKE_APPEND1, TAKE_LENGTH_ID, arithmeticTheory.LESS_EQ_REFL, bound]) >>
     metis_tac[]) >>
  `pre = cpre ++ DROP (LENGTH cpre) pre` by
    metis_tac[TAKE_DROP] >>
  `?cut. inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) cpre) tOracle cut` by
    (qpat_assum `pre = cpre ++ _` (fn eq =>
       qpat_assum `inv_ev_ftrace orc p d C (FILTER (\i. ~MEM i consumed) pre) tOracle _`
         (mp_tac o PURE_ONCE_REWRITE_RULE [eq])) >>
     PURE_REWRITE_TAC[FILTER_APPEND_DISTRIB, inv_ev_ftrace_append] >> metis_tac[]) >>
  `DROP (LENGTH cpre) pre ++ [x] = c::rest` by
    (qpat_assum `pre ++ [x] = cpre ++ c::rest` mp_tac >>
     qpat_assum `pre = cpre ++ DROP (LENGTH cpre) pre`
       (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp_tac bool_ss [GSYM APPEND_ASSOC, APPEND_11]) >>
  `creates c` by
    (`MEM c later` by simp[MEM_APPEND] >>
     `ALL_DISTINCT (consumed ++ inst::later)` by metis_tac[ALL_DISTINCT_PERM] >>
     qpat_x_assum `ALL_DISTINCT (consumed ++ inst::later)` mp_tac >>
     simp[Abbr `creates`, ALL_DISTINCT_APPEND, MEM] >> metis_tac[]) >>
  qexistsl_tac [`pre ++ [x]`, `cpre`, `c`, `rest ++ (post ++ inst::srcpost)`,
                `wpre`, `wpost`, `m`, `cut`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (simp[MEM_APPEND, Abbr `m`, arithmeticTheory.MIN_DEF] >> NO_TAC) >>
  TRY (qpat_assum `MEM c.inst_opcode [CREATE; CREATE2]`
         (ACCEPT_TAC o REWRITE_RULE [MEM]))
  >- (qpat_assum `pre ++ [x] = cpre ++ c::rest` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      simp[MEM_APPEND])
  >- (qpat_assum `ALL_DISTINCT (srcpre ++ inst::srcpost)` mp_tac >>
      qpat_assum `srcpre = pre ++ x::post` (fn th => PURE_REWRITE_TAC [th]) >>
      simp[ALL_DISTINCT_APPEND, MEM, MEM_APPEND] >> metis_tac[]) >>
  rpt strip_tac >>
  Cases_on `DROP (LENGTH cpre) pre`
  >- (`c = x /\ cpre = pre` by fs[] >>
      `sr = sX` by metis_tac[create_halt_ftrace_unique] >>
      metis_tac[]) >>
  rename1 `DROP (LENGTH cpre) pre = h::tail` >>
  `h = c` by fs[] >>
  `LENGTH (FILTER creates pre) = SUC (m + LENGTH (FILTER creates tail))` by
    (`pre = cpre ++ c::tail` by metis_tac[] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[FILTER_APPEND_DISTRIB]) >>
  `m = n` by
    (qpat_assum `Abbrev (m = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `LENGTH (FILTER creates pre) = SUC _` mp_tac >>
     simp_tac bool_ss [arithmeticTheory.MIN_DEF] >>
     rpt strip_tac >> full_simp_tac bool_ss [] >> decide_tac) >>
  DISJ2_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  `inv_ev_ftrace orc p d C (c::tail) sr sX` by
    (`pre = cpre ++ c::tail` by metis_tac[] >>
     pop_assum (fn eq => qpat_assum `inv_ev_ftrace orc p d C pre s0 sX`
       (mp_tac o PURE_ONCE_REWRITE_RULE [eq])) >>
     PURE_REWRITE_TAC [inv_ev_ftrace_append] >> metis_tac[create_halt_ftrace_unique]) >>
  `c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE` by fs[MEM] >>
  qpat_assum `inv_ev_ftrace orc p d C (c::tail) sr sX`
    (strip_assume_tac o PURE_ONCE_REWRITE_RULE [inv_ev_ftrace_def]) >>
  qexists_tac `u` >>
  qpat_assum `c.inst_opcode <> GAS` (fn gas =>
    qpat_assum `c.inst_opcode <> INVOKE` (fn invoke =>
      qpat_assum `ev_step orc p d _ C c sr = OK u`
        (ACCEPT_TAC o SIMP_RULE bool_ss
          [gas, invoke, ev_step_ordinary, step_inst_non_invoke])))
QED

Finalise dft_create_halt_core

Theorem dft_create_halt_core_exempt:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C s.vs_labels /\ o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s /\
  ~s.vs_call_ctx.cc_static /\
  (!p d fn inst t. ev_reachable orc s C p d fn inst t /\ LENGTH t.vs_requests <= k ==>
     lowered_mem_fact eom C fn inst t) /\
  ev_reachable orc s C' p d fn' inst (t with vs_gas_readings := s.vs_gas_readings) /\
  (!bb' m.
     lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
     t.vs_inst_idx <= m /\ m < LENGTH bb'.bb_instructions /\
     (EL m bb'.bb_instructions).inst_opcode = GAS /\
     EVERY (\i. i.inst_opcode <> INVOKE)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions)) /\
     LENGTH (FILTER (\i. i.inst_opcode = GAS)
       (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))) <
       LENGTH t.vs_gas_readings ==>
     orc (p,d,(EL m bb'.bb_instructions).inst_id) =
     case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                  (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb'.bb_instructions))))
               t.vs_gas_readings of
       [] => 0w
     | r :: _ => r) /\
  LENGTH t.vs_requests <= k /\ ~lowered_mem_fact eom C' fn' inst t ==>
  ?bb. lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb /\
    create_halt_exempt (lowered_mem_fact eom C') fn'
      (t with <|vs_gas_readings := t.vs_gas_readings ++ gas_pad orc p d bb t;
                vs_outcomes := TAKE (k - LENGTH t.vs_requests) t.vs_outcomes|>)
Proof
  strip_tac >>
  `MEM fn' C'.ctx_functions` by metis_tac[ev_reachable_function_member] >>
  `?f. MEM f C.ctx_functions /\ fn' = dft_fn f /\ dft_fn_rel f fn'` by
    (fs[LIST_REL_EL_EQN, MEM_EL] >> metis_tac[]) >>
  `EVERY inst_shape_ok (fn_insts f)` by
    metis_tac[o1_ctx_shape_def, o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM] >>
  `fn_inst_wf fn'` by metis_tac[dftLiftingTheory.dft_fn_inst_wf, dft_fn_rel_def] >>
  mp_tac (SPEC_ALL dft_create_halt_core) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `bb` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `bb` >> conj_tac >- first_assum ACCEPT_TAC >>
  irule create_halt_exempt_mono >>
  conj_tac >-
    (qpat_assum `fn_inst_wf fn'` mp_tac >>
     PURE_REWRITE_TAC[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `create_halt_exempt _ fn' _`
    (EXISTS_TAC o hd o snd o strip_comb o concl) >>
  simp[]
QED
