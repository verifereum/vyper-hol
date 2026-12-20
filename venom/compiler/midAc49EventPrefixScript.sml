Theory midAc49EventPrefix
Ancestors
  gasEventPadding gasOracleReplay gasEvents gasEventsFuel gasCount frameFinitePrefix
  removeUnusedGasProofs loadElimPaddedCalls loadElimPaddedNoncall
  loadElimMemoryRel loadElimPaddedSimHelpers
  venomExecSemantics venomExecProofs venomState venomInst stateFrame
  stateEquiv list rich_list arithmetic

Theorem gas_event_pad_no_deletions:
  !es src tgt. gas_event_pad (\e. F) es src tgt <=>
    gas_prefix (LENGTH es) src = gas_prefix (LENGTH es) tgt
Proof
  Induct >> simp[gas_event_pad_def] >> rpt gen_tac >>
  Cases_on `src` >> Cases_on `tgt` >>
  simp[gas_prefix_suc, SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `0`] gas_prefix_suc)]
QED

Theorem gas_events_successful_replay:
  (!fuel ctx owner i s gs.
     (!e. step_inst fuel ctx i s <> Error e) /\
     gas_prefix (LENGTH (gas_events_step fuel ctx owner i s)) s.vs_gas_readings =
     gas_prefix (LENGTH (gas_events_step fuel ctx owner i s)) gs ==>
     gas_events_step fuel ctx owner i (s with vs_gas_readings := gs) =
     gas_events_step fuel ctx owner i s) /\
  (!fuel ctx owner b s gs.
     (!e. exec_block fuel ctx b s <> Error e) /\
     gas_prefix (LENGTH (gas_events_block fuel ctx owner b s)) s.vs_gas_readings =
     gas_prefix (LENGTH (gas_events_block fuel ctx owner b s)) gs ==>
     gas_events_block fuel ctx owner b (s with vs_gas_readings := gs) =
     gas_events_block fuel ctx owner b s) /\
  (!fuel ctx fn s gs.
     (!e. run_blocks fuel ctx fn s <> Error e) /\
     gas_prefix (LENGTH (gas_events_blocks fuel ctx fn s)) s.vs_gas_readings =
     gas_prefix (LENGTH (gas_events_blocks fuel ctx fn s)) gs ==>
     gas_events_blocks fuel ctx fn (s with vs_gas_readings := gs) =
     gas_events_blocks fuel ctx fn s)
Proof
  ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume gas_events_successful_replay[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def] >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  Cases_on `lookup_function x0 ctx.ctx_functions` >> simp[] >>
  Cases_on `eval_operands x1 s` >> simp[] >>
  rename1 `lookup_function x0 ctx.ctx_functions = SOME callee` >>
  rename1 `eval_operands x1 s = SOME args` >>
  Cases_on `setup_callee callee args s` >> simp[gas_setup_callee] >>
  rename1 `setup_callee callee args s = SOME cs` >>
  `cs.vs_gas_readings = s.vs_gas_readings` by metis_tac[gas_setup_callee_readings] >>
  `!e. run_blocks fuel ctx callee cs <> Error e` by
    (Cases_on `run_blocks fuel ctx callee cs` >> gvs[Once step_inst_def]) >>
  gvs[gas_events_step_def] >> metis_tac[]
QED

Resume gas_events_successful_replay[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `get_instruction b s.vs_inst_idx`
  >- (once_rewrite_tac[gas_events_block_def] >> simp[]) >>
  rename1 `get_instruction b s.vs_inst_idx = SOME i` >> gvs[] >>
  `!e. step_inst fuel ctx i s <> Error e` by
    (Cases_on `step_inst fuel ctx i s` >> gvs[Once exec_block_def]) >>
  qpat_x_assum `gas_prefix _ _ = _` mp_tac >>
  once_rewrite_tac[gas_events_block_def] >> simp[] >>
  Cases_on `step_inst fuel ctx i s` >> gvs[]
  >- suspend "block_ok"
  >> rpt strip_tac >>
  `gas_events_step fuel ctx owner i (s with vs_gas_readings := gs) =
   gas_events_step fuel ctx owner i s` by metis_tac[] >>
  `lift_result (\a b. b = a with vs_gas_readings := DROP (gas_count_step fuel ctx i s) gs)
    (\a b. b = a with vs_gas_readings := DROP (gas_count_step fuel ctx i s) gs)
    (\a b. b = a with vs_gas_readings := DROP (gas_count_step fuel ctx i s) gs)
    (step_inst fuel ctx i s) (step_inst fuel ctx i (s with vs_gas_readings := gs))` by
      (mp_tac (Q.SPECL [`fuel`,`ctx`,`i`,`s`,`fuel`,`gs`]
        remove_unused_step_successful_prefix_threshold) >> simp[] >> metis_tac[gas_events_length]) >>
  once_rewrite_tac[gas_events_block_def] >> simp[] >>
  Cases_on `step_inst fuel ctx i (s with vs_gas_readings := gs)` >> gvs[lift_result_def]
QED

Resume gas_events_successful_replay[block_ok]:
  rename1 `step_inst fuel ctx i s = OK post` >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >> strip_tac
  >- suspend "block_term"
  >> suspend "block_next"
QED

Resume gas_events_successful_replay[block_term]:
  `gas_events_step fuel ctx owner i (s with vs_gas_readings := gs) =
   gas_events_step fuel ctx owner i s` by metis_tac[] >>
  `step_inst fuel ctx i (s with vs_gas_readings := gs) =
   OK (post with vs_gas_readings := DROP (gas_count_step fuel ctx i s) gs)` by
    (mp_tac (Q.SPECL [`fuel`,`ctx`,`i`,`s`,`fuel`,`gs`]
      remove_unused_step_successful_prefix_threshold) >>
     simp[] >>
     impl_tac >- metis_tac[gas_events_length] >> strip_tac >>
     Cases_on `step_inst fuel ctx i (s with vs_gas_readings := gs)` >> gvs[lift_result_def]) >>
  simp[Once gas_events_block_def]
QED

Resume gas_events_successful_replay[block_next]:
  qabbrev_tac `es1 = gas_events_step fuel ctx owner i s` >>
  qabbrev_tac `es2 = gas_events_block fuel ctx owner b (post with vs_inst_idx := SUC s.vs_inst_idx)` >>
  mp_tac (Q.SPECL [`LENGTH (es1:(string # num) list)`, `LENGTH (es2:(string # num) list)`, `s.vs_gas_readings`, `gs`]
    remove_unused_gas_prefix_split) >>
  impl_tac >- metis_tac[ADD_COMM] >> strip_tac >>
  `post.vs_gas_readings = DROP (LENGTH (es1:(string # num) list)) s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`fuel`,`ctx`,`i`,`s`] (cj 1 gas_count_suffix)) >>
     simp[gas_count_suffix_def, Abbr `es1`, gas_events_length]) >>
  `step_inst fuel ctx i (s with vs_gas_readings := gs) =
   OK (post with vs_gas_readings := DROP (LENGTH (es1:(string # num) list)) gs)` by
    (mp_tac (Q.SPECL [`fuel`,`ctx`,`i`,`s`,`fuel`,`gs`]
      remove_unused_step_successful_prefix_threshold) >>
     simp[] >>
     impl_tac >- metis_tac[gas_events_length, Abbr `es1`] >> strip_tac >>
     Cases_on `step_inst fuel ctx i (s with vs_gas_readings := gs)` >> gvs[lift_result_def, Abbr `es1`, gas_events_length]) >>
  `!e. exec_block fuel ctx b (post with vs_inst_idx := SUC s.vs_inst_idx) <> Error e` by
    (qpat_x_assum `!e. exec_block fuel ctx b s <> Error e` mp_tac >>
     simp[Once exec_block_def]) >>
  simp[] >>
  unabbrev_all_tac >> gvs[venom_state_fupdfupds_comp] >> metis_tac[]
QED

Resume gas_events_successful_replay[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fuel` >- fs[Once run_blocks_def] >>
  rename1 `gas_events_blocks (SUC fuel) ctx fn s` >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >- fs[Once run_blocks_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` >>
  qspecl_then [`s`, `b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- suspend "blocks_phi"
  >> fs[Once run_blocks_def]
QED

Resume gas_events_successful_replay[blocks_phi]:
  rename1 `eval_phis s b.bb_instructions = OK phi` >>
  `phi.vs_gas_readings = s.vs_gas_readings` by metis_tac[gas_count_phis_ok] >>
  `eval_phis (s with vs_gas_readings := gs) b.bb_instructions =
    OK (phi with vs_gas_readings := gs)` by metis_tac[remove_unused_phi_replay_ok] >>
  qabbrev_tac `entry = phi with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `entry.vs_gas_readings = s.vs_gas_readings` by simp[Abbr `entry`] >>
  `!e. exec_block fuel ctx b entry <> Error e` by
    (qpat_x_assum `!e. run_blocks (SUC fuel) ctx fn s <> Error e` mp_tac >>
     simp[Once run_blocks_def] >> simp[GSYM (ASSUME ``entry = phi with vs_inst_idx := phi_prefix_length b.bb_instructions``)] >>
     Cases_on `exec_block fuel ctx b entry` >> simp[]) >>
  qpat_x_assum `gas_prefix _ _ = _` mp_tac >>
  once_rewrite_tac[gas_events_blocks_def] >>
  simp[venom_state_fupdfupds_comp] >>
  `((phi with vs_gas_readings := gs) with vs_inst_idx := phi_prefix_length b.bb_instructions) =
   entry with vs_gas_readings := gs` by simp[Abbr `entry`, venom_state_fupdfupds_comp] >>
  asm_rewrite_tac[] >>
  Cases_on `exec_block fuel ctx b entry` >> gvs[]
  >- suspend "blocks_ok"
  >> rpt strip_tac >>
  `gas_prefix (gas_count_block fuel ctx b entry) entry.vs_gas_readings =
   gas_prefix (gas_count_block fuel ctx b entry) gs` by metis_tac[gas_events_length] >>
  mp_tac (Q.SPECL [`fuel`,`ctx`,`b`,`entry`,`fuel`,`gs`]
    remove_unused_block_successful_prefix_threshold) >> simp[] >> strip_tac >>
  Cases_on `exec_block fuel ctx b (entry with vs_gas_readings := gs)` >> gvs[lift_result_def] >>
  unabbrev_all_tac >> gvs[venom_state_fupdfupds_comp] >> metis_tac[]
QED

Resume gas_events_successful_replay[blocks_ok]:
  rename1 `exec_block fuel ctx b entry = OK post` >>
  Cases_on `post.vs_halted` >> simp[] >> strip_tac
  >- suspend "blocks_halted" >>
  suspend "blocks_next"
QED

Resume gas_events_successful_replay[blocks_halted]:
  `gas_prefix (gas_count_block fuel ctx b entry) entry.vs_gas_readings =
   gas_prefix (gas_count_block fuel ctx b entry) gs` by metis_tac[gas_events_length] >>
  mp_tac (Q.SPECL [`fuel`,`ctx`,`b`,`entry`,`fuel`,`gs`]
    remove_unused_block_successful_prefix_threshold) >> simp[] >> strip_tac >>
  Cases_on `exec_block fuel ctx b (entry with vs_gas_readings := gs)` >> gvs[lift_result_def] >>
  unabbrev_all_tac >> gvs[venom_state_fupdfupds_comp] >> metis_tac[]
QED

Resume gas_events_successful_replay[blocks_next]:
  qabbrev_tac `es1 = gas_events_block fuel ctx fn.fn_name b entry` >>
  qabbrev_tac `es2 = gas_events_blocks fuel ctx fn post` >>
  `LENGTH (es1:(string # num) list) = gas_count_block fuel ctx b entry` by simp[Abbr `es1`, gas_events_length] >>
  mp_tac (Q.SPECL [`LENGTH (es1:(string # num) list)`, `LENGTH (es2:(string # num) list)`, `s.vs_gas_readings`, `gs`]
    remove_unused_gas_prefix_split) >>
  impl_tac >- metis_tac[ADD_COMM] >> strip_tac >>
  `post.vs_gas_readings = DROP (LENGTH (es1:(string # num) list)) s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`fuel`,`ctx`,`b`,`entry`] (cj 2 gas_count_suffix)) >> simp[gas_count_suffix_def]) >>
  mp_tac (Q.SPECL [`fuel`,`ctx`,`b`,`entry`,`fuel`,`gs`]
    remove_unused_block_successful_prefix_threshold) >> simp[] >> strip_tac >>
  Cases_on `exec_block fuel ctx b (entry with vs_gas_readings := gs)` >> gvs[lift_result_def] >>
  `!e. run_blocks fuel ctx fn post <> Error e` by
    (qpat_x_assum `!e. run_blocks (SUC fuel) ctx fn s <> Error e` mp_tac >>
     simp[Once run_blocks_def, Abbr `entry`]) >>
  unabbrev_all_tac >> gvs[venom_state_fupdfupds_comp] >> metis_tac[]
QED
Finalise gas_events_successful_replay

Theorem finite_prefix_gas_replay:
  (!C owner b s es. finite_block_prefix C owner b s es ==>
     !gs. gas_prefix (LENGTH es) s.vs_gas_readings = gas_prefix (LENGTH es) gs ==>
          finite_block_prefix C owner b (s with vs_gas_readings := gs) es) /\
  (!C fn s es. finite_run_prefix C fn s es ==>
     !gs. gas_prefix (LENGTH es) s.vs_gas_readings = gas_prefix (LENGTH es) gs ==>
          finite_run_prefix C fn (s with vs_gas_readings := gs) es)
Proof
  ho_match_mp_tac finite_prefix_ind >> rpt conj_tac
  >- (rpt strip_tac >> irule finite_prefix_gas >> simp[] >> metis_tac[])
  >- suspend "invoke"
  >- suspend "next"
  >- suspend "here"
  >> suspend "run_next"
QED

Resume finite_prefix_gas_replay[invoke]:
  rpt strip_tac >> rename1 `setup_callee fn args s = SOME cs` >>
  `cs.vs_gas_readings = s.vs_gas_readings` by metis_tac[gas_setup_callee_readings] >>
  `finite_run_prefix C fn (cs with vs_gas_readings := gs) es` by metis_tac[] >>
  irule finite_prefix_invoke >> simp[gas_setup_callee] >> metis_tac[]
QED

Resume finite_prefix_gas_replay[next]:
  rpt strip_tac >> rename1 `step_inst k C i s = OK post` >>
  qabbrev_tac `pre = gas_events_step k C owner i s` >>
  `LENGTH (pre:(string # num) list) = gas_count_step k C i s` by simp[Abbr `pre`, gas_events_length] >>
  mp_tac (Q.SPECL [`LENGTH (pre:(string # num) list)`, `LENGTH (es:(string # num) list)`, `s.vs_gas_readings`, `gs`]
    remove_unused_gas_prefix_split) >>
  impl_tac >- fs[LENGTH_APPEND] >> strip_tac >>
  `post.vs_gas_readings = DROP (LENGTH (pre:(string # num) list)) s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`k`,`C`,`i`,`s`] (cj 1 gas_count_suffix)) >> simp[gas_count_suffix_def]) >>
  qabbrev_tac `post' = post with vs_gas_readings := DROP (LENGTH (pre:(string # num) list)) gs` >>
  `step_inst k C i (s with vs_gas_readings := gs) = OK post'` by
    (mp_tac (Q.SPECL [`k`,`C`,`i`,`s`,`k`,`gs`] remove_unused_step_successful_prefix_threshold) >>
     simp[] >> strip_tac >> Cases_on `step_inst k C i (s with vs_gas_readings := gs)` >> gvs[lift_result_def, Abbr `post'`]) >>
  `gas_events_step k C owner i (s with vs_gas_readings := gs) = pre` by
    (simp[Abbr `pre`] >> irule (cj 1 gas_events_successful_replay) >> simp[GSYM (ASSUME ``pre = gas_events_step k C owner i s``)]) >>
  `finite_block_prefix C owner b (post' with vs_inst_idx := SUC s.vs_inst_idx) es` by
    (first_x_assum (qspec_then `DROP (LENGTH (pre:(string # num) list)) gs` mp_tac) >>
     simp[Abbr `post'`, venom_state_fupdfupds_comp] >> metis_tac[]) >>
  qpat_x_assum `gas_events_step k C owner i (s with vs_gas_readings := gs) = pre` (assume_tac o SYM) >>
  asm_rewrite_tac[] >> irule finite_prefix_next >> simp[] >> metis_tac[]
QED

Resume finite_prefix_gas_replay[here]:
  rpt strip_tac >> rename1 `eval_phis s b.bb_instructions = OK phi` >>
  `phi.vs_gas_readings = s.vs_gas_readings /\
   eval_phis (s with vs_gas_readings := gs) b.bb_instructions = OK (phi with vs_gas_readings := gs)` by
    metis_tac[remove_unused_phi_replay_ok] >>
  irule finite_prefix_run_here >> simp[] >>
  first_x_assum (qspec_then `gs` mp_tac) >> simp[] >>
  `((phi with vs_gas_readings := gs) with vs_inst_idx := phi_prefix_length b.bb_instructions) =
   ((phi with vs_inst_idx := phi_prefix_length b.bb_instructions) with vs_gas_readings := gs)` by
    simp[venom_state_component_equality] >> fs[venom_state_fupdfupds_comp]
QED

Resume finite_prefix_gas_replay[run_next]:
  rpt strip_tac >> rename1 `eval_phis s b.bb_instructions = OK phi` >>
  rename1 `exec_block k C b _ = OK post` >>
  `phi.vs_gas_readings = s.vs_gas_readings /\
   eval_phis (s with vs_gas_readings := gs) b.bb_instructions = OK (phi with vs_gas_readings := gs)` by
    metis_tac[remove_unused_phi_replay_ok] >>
  qabbrev_tac `entry = phi with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `entry.vs_gas_readings = s.vs_gas_readings` by simp[Abbr `entry`] >>
  qabbrev_tac `pre = gas_events_block k C fn.fn_name b entry` >>
  `LENGTH (pre:(string # num) list) = gas_count_block k C b entry` by simp[Abbr `pre`, gas_events_length] >>
  mp_tac (Q.SPECL [`LENGTH (pre:(string # num) list)`, `LENGTH (es:(string # num) list)`, `s.vs_gas_readings`, `gs`]
    remove_unused_gas_prefix_split) >>
  impl_tac >- fs[LENGTH_APPEND] >> strip_tac >>
  `post.vs_gas_readings = DROP (LENGTH (pre:(string # num) list)) s.vs_gas_readings` by
    (mp_tac (Q.SPECL [`k`,`C`,`b`,`entry`] (cj 2 gas_count_suffix)) >> simp[gas_count_suffix_def]) >>
  qabbrev_tac `post' = post with vs_gas_readings := DROP (LENGTH (pre:(string # num) list)) gs` >>
  `exec_block k C b (entry with vs_gas_readings := gs) = OK post'` by
    (mp_tac (Q.SPECL [`k`,`C`,`b`,`entry`,`k`,`gs`] remove_unused_block_successful_prefix_threshold) >>
     simp[] >> strip_tac >> Cases_on `exec_block k C b (entry with vs_gas_readings := gs)` >> gvs[lift_result_def, Abbr `post'`]) >>
  `gas_events_block k C fn.fn_name b (entry with vs_gas_readings := gs) = pre` by
    (simp[Abbr `pre`] >> irule (cj 2 gas_events_successful_replay) >> simp[GSYM (ASSUME ``pre = gas_events_block k C fn.fn_name b entry``)] >> metis_tac[]) >>
  `finite_run_prefix C fn post' es /\ ~post'.vs_halted` by (simp[Abbr `post'`] >> metis_tac[]) >>
  `((phi with vs_gas_readings := gs) with vs_inst_idx := phi_prefix_length b.bb_instructions) =
   entry with vs_gas_readings := gs` by simp[Abbr `entry`, venom_state_fupdfupds_comp] >>
  qpat_x_assum `gas_events_block k C fn.fn_name b (entry with vs_gas_readings := gs) = pre` (assume_tac o SYM) >>
  mp_tac (Q.SPECL [`C`,`fn`,`s with vs_gas_readings := gs`,`b`,
    `phi with vs_gas_readings := gs`,`k`,`post'`,`es`] finite_prefix_run_next) >>
  simp[venom_state_fupdfupds_comp]
QED
Finalise finite_prefix_gas_replay

Theorem padded_gas_events_successful:
  (!fuel C owner i s t.
     le_padded_control {} s t /\ i.inst_opcode <> MEMTOP /\
     EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
     (!e. step_inst fuel C i s <> Error e) ==>
     gas_events_step fuel C owner i t = gas_events_step fuel C owner i s) /\
  (!fuel C owner b s t.
     le_padded_control {} s t /\ EVERY (\j. j.inst_opcode <> MEMTOP) b.bb_instructions /\
     EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
     (!e. exec_block fuel C b s <> Error e) ==>
     gas_events_block fuel C owner b t = gas_events_block fuel C owner b s) /\
  (!fuel C fn s t.
     le_padded_control {} s t /\ EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts fn) /\
     EVERY (\f. EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions /\
     (!e. run_blocks fuel C fn s <> Error e) ==>
     gas_events_blocks fuel C fn t = gas_events_blocks fuel C fn s)
Proof
  ho_match_mp_tac gas_events_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume padded_gas_events_successful[step]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def] >>
  Cases_on `i.inst_opcode = INVOKE` >> simp[] >>
  Cases_on `decode_invoke i` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `lookup_function x0 C.ctx_functions` >> simp[] >>
  `eval_operands x1 s = eval_operands x1 t` by
    (irule le_padded_operands_agreement >> gvs[le_padded_control_def, padded_exec_equiv_def]) >>
  Cases_on `eval_operands x1 s` >> Cases_on `eval_operands x1 t` >> gvs[] >>
  rename1 `lookup_function x0 C.ctx_functions = SOME callee` >>
  rename1 `eval_operands x1 s = SOME args` >>
  Cases_on `setup_callee callee args s` >- fs[Once step_inst_def] >>
  rename1 `setup_callee callee args s = SOME cs` >>
  `padded_exec_equiv {} s t` by fs[le_padded_control_def] >>
  drule_all le_padded_setup_total >> strip_tac >> simp[] >>
  `!e. run_blocks fuel C callee cs <> Error e` by
    (Cases_on `run_blocks fuel C callee cs` >> gvs[Once step_inst_def]) >>
  `EVERY (\j. j.inst_opcode <> MEMTOP) (fn_insts callee)` by
    (fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  metis_tac[]
QED

Resume padded_gas_events_successful[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[le_padded_control_def] >>
  Cases_on `get_instruction b t.vs_inst_idx` >-
    (once_rewrite_tac[gas_events_block_def] >> simp[]) >>
  rename1 `get_instruction b t.vs_inst_idx = SOME i` >> gvs[] >>
  `i.inst_opcode <> MEMTOP` by (fs[get_instruction_def, EVERY_EL] >> metis_tac[]) >>
  `!e. step_inst fuel C i s <> Error e` by
    (Cases_on `step_inst fuel C i s` >> gvs[Once exec_block_def]) >>
  `gas_events_step fuel C owner i t = gas_events_step fuel C owner i s` by metis_tac[] >>
  `lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
     (step_inst fuel C i s) (step_inst fuel C i t)` by
    metis_tac[cj 1 le_padded_same_program_mutual] >>
  once_rewrite_tac[gas_events_block_def] >> simp[] >>
  Cases_on `step_inst fuel C i s` >> Cases_on `step_inst fuel C i t` >> gvs[lift_result_def] >>
  Cases_on `is_terminator i.inst_opcode` >> simp[] >>
  rename1 `step_inst fuel C i s = OK post` >>
  `!e. exec_block fuel C b (post with vs_inst_idx := SUC s.vs_inst_idx) <> Error e` by
    (qpat_x_assum `!e. exec_block fuel C b s <> Error e` mp_tac >> simp[Once exec_block_def]) >>
  metis_tac[le_padded_control_idx]
QED

Resume padded_gas_events_successful[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `s.vs_current_bb = t.vs_current_bb` by fs[le_padded_control_def] >>
  Cases_on `fuel` >- fs[Once run_blocks_def] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >- fs[Once run_blocks_def] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME b` >>
  `EVERY (\j. j.inst_opcode <> MEMTOP) b.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[fragExecTheory.lookup_block_fn_insts]) >>
  qspecl_then [`s`, `b.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs
  >- suspend "phi" >> fs[Once run_blocks_def]
QED

Resume padded_gas_events_successful[phi]:
  rename1 `eval_phis s b.bb_instructions = OK phi` >>
  drule_all le_padded_phis_total >> strip_tac >>
  rename1 `eval_phis t b.bb_instructions = OK phi'` >>
  qabbrev_tac `entry = phi with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  qabbrev_tac `entry' = phi' with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `le_padded_control {} entry entry'` by simp[Abbr `entry`, Abbr `entry'`, le_padded_control_idx] >>
  `!e. exec_block n C b entry <> Error e` by
    (qpat_x_assum `!e. run_blocks (SUC n) C fn s <> Error e` mp_tac >>
     simp[Once run_blocks_def] >> simp[GSYM (ASSUME ``entry = phi with vs_inst_idx := phi_prefix_length b.bb_instructions``)] >>
     Cases_on `exec_block n C b entry` >> simp[]) >>
  `gas_events_block n C fn.fn_name b entry' = gas_events_block n C fn.fn_name b entry` by
    (unabbrev_all_tac >> metis_tac[]) >>
  `lift_result (le_padded_control {}) (padded_exec_equiv {}) (padded_exec_equiv {})
     (exec_block n C b entry) (exec_block n C b entry')` by
    metis_tac[cj 2 le_padded_same_program_mutual] >>
  once_rewrite_tac[gas_events_blocks_def] >> simp[] >>
  Cases_on `exec_block n C b entry` >> Cases_on `exec_block n C b entry'` >> gvs[lift_result_def] >>
  rename1 `exec_block n C b entry = OK post` >>
  rename1 `exec_block n C b entry' = OK post'` >>
  `post.vs_halted = post'.vs_halted` by
    gvs[le_padded_control_def, padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  Cases_on `post'.vs_halted` >> simp[] >>
  `!e. run_blocks n C fn post <> Error e` by
    (qpat_x_assum `!e. run_blocks (SUC n) C fn s <> Error e` mp_tac >>
     simp[Once run_blocks_def, Abbr `entry`]) >>
  unabbrev_all_tac >> metis_tac[]
QED
Finalise padded_gas_events_successful

Theorem finite_prefix_padded_memory:
  (!C owner b s es. finite_block_prefix C owner b s es ==>
    !t. le_padded_control {} s t /\
        EVERY (\i. i.inst_opcode <> MEMTOP) b.bb_instructions /\
        EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
        finite_block_prefix C owner b t es) /\
  (!C fn s es. finite_run_prefix C fn s es ==>
    !t. le_padded_control {} s t /\
        EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn) /\
        EVERY (\f. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f)) C.ctx_functions ==>
        finite_run_prefix C fn t es)
Proof
  ho_match_mp_tac finite_prefix_ind >> rpt conj_tac
  >- (rpt strip_tac >> irule finite_prefix_gas >> fs[le_padded_control_def] >> metis_tac[])
  >- suspend "invoke"
  >- suspend "next"
  >- suspend "here"
  >> suspend "run_next"
QED

Resume finite_prefix_padded_memory[invoke]:
  rpt strip_tac >> rename1 `setup_callee fn args s = SOME cs` >>
  `s.vs_inst_idx = t.vs_inst_idx /\ padded_exec_equiv {} s t` by fs[le_padded_control_def] >>
  `eval_operands ops s = eval_operands ops t` by
    (irule le_padded_operands_agreement >> fs[padded_exec_equiv_def]) >>
  drule_all le_padded_setup_total >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)` by
    (fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  irule finite_prefix_invoke >> simp[] >> metis_tac[]
QED

Resume finite_prefix_padded_memory[next]:
  rpt strip_tac >> rename1 `step_inst k C i s = OK post` >>
  `s.vs_inst_idx = t.vs_inst_idx` by fs[le_padded_control_def] >>
  `i.inst_opcode <> MEMTOP` by (fs[get_instruction_def, EVERY_EL] >> metis_tac[]) >>
  `?post'. step_inst k C i t = OK post' /\ le_padded_control {} post post'` by
    (mp_tac (Q.SPECL [`k`,`C`,`i`,`s`,`t`] (cj 1 le_padded_same_program_mutual)) >>
     simp[] >> Cases_on `step_inst k C i t` >> simp[lift_result_def]) >>
  `gas_events_step k C owner i s = gas_events_step k C owner i t` by
    (mp_tac (Q.SPECL [`k`,`C`,`owner`,`i`,`s`,`t`] (cj 1 padded_gas_events_successful)) >> simp[]) >>
  `finite_block_prefix C owner b (post' with vs_inst_idx := SUC t.vs_inst_idx) es` by
    metis_tac[le_padded_control_idx] >>
  asm_rewrite_tac[] >> irule finite_prefix_next >> simp[] >> metis_tac[]
QED

Resume finite_prefix_padded_memory[here]:
  rpt strip_tac >> rename1 `eval_phis s b.bb_instructions = OK phi` >>
  `s.vs_current_bb = t.vs_current_bb` by fs[le_padded_control_def] >>
  drule_all le_padded_phis_total >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) b.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[fragExecTheory.lookup_block_fn_insts]) >>
  irule finite_prefix_run_here >> simp[] >> metis_tac[le_padded_control_idx]
QED

Resume finite_prefix_padded_memory[run_next]:
  rpt strip_tac >> rename1 `eval_phis s b.bb_instructions = OK phi` >>
  rename1 `exec_block k C b _ = OK post` >>
  `s.vs_current_bb = t.vs_current_bb` by fs[le_padded_control_def] >>
  drule_all le_padded_phis_total >> strip_tac >>
  rename1 `eval_phis t b.bb_instructions = OK phi'` >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) b.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[fragExecTheory.lookup_block_fn_insts]) >>
  qabbrev_tac `entry = phi with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  qabbrev_tac `entry' = phi' with vs_inst_idx := phi_prefix_length b.bb_instructions` >>
  `le_padded_control {} entry entry'` by simp[Abbr `entry`, Abbr `entry'`, le_padded_control_idx] >>
  `?post'. exec_block k C b entry' = OK post' /\ le_padded_control {} post post'` by
    (mp_tac (Q.SPECL [`k`,`C`,`b`,`entry`,`entry'`] (cj 2 le_padded_same_program_mutual)) >>
     simp[] >> Cases_on `exec_block k C b entry'` >> simp[lift_result_def]) >>
  `gas_events_block k C fn.fn_name b entry = gas_events_block k C fn.fn_name b entry'` by
    (mp_tac (Q.SPECL [`k`,`C`,`fn.fn_name`,`b`,`entry`,`entry'`] (cj 2 padded_gas_events_successful)) >> simp[]) >>
  `post.vs_halted = post'.vs_halted` by
    gvs[le_padded_control_def, padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `finite_run_prefix C fn post' es` by metis_tac[] >>
  mp_tac (Q.SPECL [`C`,`fn`,`t`,`b`,`phi'`,`k`,`post'`,`es`] finite_prefix_run_next) >>
  simp[] >> metis_tac[]
QED
Finalise finite_prefix_padded_memory
