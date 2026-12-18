(* Reflect an actual primitive abort through the enclosing oracle run. *)
Theory dftGasToListAbort
Ancestors
  dftGasToListReachWitness dftGasToListFuel dftGasToListTrace
  dftGasOracleDefs venomExecSemantics venomInst venomState venomWf list
  passSimulationDefs venomExecProofs rich_list dftGasFromListTraceNames[qualified]

Theorem trace_primitive_abort:
  (!orc p d fuel ctx outer s.
    !p0 d0 fn0 inst t a u.
    MEM (TraceVisit p0 d0 fn0 inst t) (trace_step orc p d fuel ctx outer s) /\
    inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
    step_inst_base inst t = Abort a u ==>
    ev_step orc p d fuel ctx outer s = Abort a u) /\
  (!orc p d fuel ctx fn bb s.
    !p0 d0 fn0 inst t a u.
    MEM (TraceVisit p0 d0 fn0 inst t) (trace_block orc p d fuel ctx fn bb s) /\
    inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
    step_inst_base inst t = Abort a u ==>
    ev_block orc p d fuel ctx bb s = Abort a u) /\
  (!orc p d fuel ctx fn s.
    !p0 d0 fn0 inst t a u.
    MEM (TraceVisit p0 d0 fn0 inst t) (trace_blocks orc p d fuel ctx fn s) /\
    inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
    step_inst_base inst t = Abort a u ==>
    ev_blocks orc p d fuel ctx fn s = Abort a u)
Proof
  ho_match_mp_tac oracle_trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume trace_primitive_abort[step]:
  map_every qx_gen_tac [`orc`, `p`, `d`, `fuel`, `ctx`, `inst`, `s`] >>
  strip_tac >> rpt gen_tac >>
  Cases_on `inst.inst_opcode = GAS`
  >- simp[trace_step_eq] >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (Cases_on `decode_invoke inst`
      >- simp[trace_step_eq] >>
      rename1 `decode_invoke inst = SOME pair` >> PairCases_on `pair` >>
      Cases_on `lookup_function pair0 ctx.ctx_functions`
      >- simp[trace_step_eq] >>
      Cases_on `eval_operands pair1 s`
      >- simp[trace_step_eq] >>
      rename1 `lookup_function pair0 ctx.ctx_functions = SOME callee` >>
      rename1 `eval_operands pair1 s = SOME args` >>
      Cases_on `setup_callee callee args s`
      >- simp[trace_step_eq] >>
      simp[trace_step_eq] >> strip_tac >>
      gvs[] >> first_x_assum drule_all >> strip_tac >>
      simp[ev_step_def]) >>
  simp[trace_step_eq]
QED

Resume trace_primitive_abort[block]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx`
  >- simp[Once trace_block_eq] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME outer` >>
  once_rewrite_tac[trace_block_eq, ev_block_def] >> simp[MEM_APPEND] >>
  strip_tac
  >- (gvs[] >> simp[ev_step_def])
  >- (gvs[] >> first_x_assum drule_all >> strip_tac >> simp[]) >>
  Cases_on `ev_step orc p d fuel ctx outer s` >> gvs[] >>
  Cases_on `is_terminator outer.inst_opcode` >> gvs[] >>
  metis_tac[]
QED

Resume trace_primitive_abort[blocks]:
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  namedCases_on `fuel` ["", "small"]
  >- simp[trace_blocks_zero] >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks`
  >- simp[Once trace_blocks_eq] >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  Cases_on `eval_phis s bb.bb_instructions` >>
  once_rewrite_tac[trace_blocks_eq, ev_blocks_def] >> simp[MEM_APPEND] >>
  strip_tac
  >- (gvs[] >> first_x_assum drule_all >> strip_tac >> simp[]) >>
  rename1 `eval_phis s bb.bb_instructions = OK s_phi` >>
  qmatch_asmsub_abbrev_tac `ev_block orc p (SUC d) small ctx bb entry` >>
  Cases_on `ev_block orc p (SUC d) small ctx bb entry` >> gvs[] >>
  rename1 `ev_block orc p (SUC d) small ctx bb entry = OK result` >>
  Cases_on `result.vs_halted` >> gvs[] >>
  metis_tac[]
QED

Finalise trace_primitive_abort

Theorem trace_context_primitive_abort:
  MEM (TraceVisit p d fn inst t) (trace_context orc fuel ctx s) /\
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
  step_inst_base inst t = Abort a u ==>
  ev_context orc fuel ctx s = Abort a u
Proof
  Cases_on `ctx.ctx_entry`
  >- simp[trace_context_def] >>
  rename1 `ctx.ctx_entry = SOME nm` >>
  Cases_on `lookup_function nm ctx.ctx_functions`
  >- simp[trace_context_def] >>
  rename1 `lookup_function nm ctx.ctx_functions = SOME entry_fn` >>
  Cases_on `fn_entry_label entry_fn` >>
  simp[trace_context_def, trace_function_def, ev_context_def, ev_function_def] >>
  metis_tac[cj 3 trace_primitive_abort]
QED

Theorem ev_reachable_primitive_abort:
  EVERY wf_function ctx.ctx_functions /\
  ev_reachable orc s ctx p d fn inst t /\
  inst.inst_opcode <> GAS /\ inst.inst_opcode <> INVOKE /\
  step_inst_base inst t = Abort a u ==>
  !fuel. terminates (ev_context orc fuel ctx s) ==>
    ev_context orc fuel ctx s = Abort a u
Proof
  strip_tac >> drule_all ev_reachable_trace_item >>
  disch_then (qx_choose_then `w` assume_tac) >>
  qx_gen_tac `fuel` >> strip_tac >>
  `w <= w + fuel` by simp[] >>
  drule trace_context_fuel_extension >>
  disch_then (qspecl_then [`s`, `orc`, `ctx`] mp_tac) >>
  rewrite_tac[trace_extension_def] >> strip_tac >>
  `MEM (TraceVisit p d fn inst t) (trace_context orc (w + fuel) ctx s)`
    by metis_tac[MEM_APPEND] >>
  `ev_context orc (w + fuel) ctx s = Abort a u`
    by metis_tac[trace_context_primitive_abort] >>
  `fuel <= w + fuel` by simp[] >>
  drule trace_context_fuel_extension >>
  disch_then (qspecl_then [`s`, `orc`, `ctx`] mp_tac) >>
  rewrite_tac[trace_extension_def] >> strip_tac >>
  Cases_on `ev_context orc fuel ctx s` >> gvs[terminates_def]
QED

open dftGasFromListTraceNamesTheory

Theorem oracle_call_visits_disjoint[local]:
  ~MEM inst.inst_id (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bb.bb_instructions)) /\
  MEM (TraceVisit q e f i u) (trace_step orc p d fuel ctx inst s) /\
  MEM (TraceVisit q e f' i' u') (trace_block orc p d fuel ctx fn bb t) ==> F
Proof
  strip_tac >>
  drule (cj 1 oracle_trace_visit_regions) >> strip_tac >>
  drule (cj 2 oracle_trace_visit_regions) >> strip_tac >>
  `block_region p d [inst.inst_id] (q,e,i'.inst_id)`
    by (irule below_call_region >> qexists_tac `inst.inst_id` >> simp[]) >>
  `!id. MEM id [inst.inst_id] ==>
    ~MEM id (MAP (\i. i.inst_id) (DROP t.vs_inst_idx bb.bb_instructions))` by simp[] >>
  metis_tac[block_regions_disjoint]
QED

Theorem oracle_block_visits_disjoint[local]:
  MEM (TraceVisit q e f i u) (trace_block orc p d fuel ctx fn bb s) /\
  MEM (TraceVisit q e f' i' u') (trace_blocks orc p d fuel ctx fn t) ==> F
Proof
  strip_tac >>
  drule (cj 2 oracle_trace_visit_regions) >> strip_tac >>
  drule (cj 3 oracle_trace_visit_regions) >> strip_tac >>
  `later_region p d (q,e,i.inst_id)` by fs[later_region_def] >>
  metis_tac[block_later_disjoint]
QED

Theorem oracle_step_visit_not_root[local]:
  ~MEM (TraceVisit p d fn i u) (trace_step orc p d fuel ctx inst s)
Proof
  metis_tac[cj 1 oracle_trace_visit_regions, frame_not_below_self]
QED

val distinct_ctx = ``\ctx. EVERY
  (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) f.fn_blocks)
  ctx.ctx_functions``;

Theorem trace_abort_last_walk:
  (!orc p d fuel ctx outer s.
    ^distinct_ctx ctx ==>
    !q e fn c t i u a w.
    MEM (TraceVisit q e fn c t) (trace_step orc p d fuel ctx outer s) /\
    MEM (TraceVisit q e fn i u) (trace_step orc p d fuel ctx outer s) /\
    c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE /\
    step_inst_base c t = Abort a w ==> u.vs_inst_idx <= t.vs_inst_idx) /\
  (!orc p d fuel ctx fn0 bb s.
    ^distinct_ctx ctx /\ ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions) ==>
    !q e fn c t i u a w.
    MEM (TraceVisit q e fn c t) (trace_block orc p d fuel ctx fn0 bb s) /\
    MEM (TraceVisit q e fn i u) (trace_block orc p d fuel ctx fn0 bb s) /\
    c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE /\
    step_inst_base c t = Abort a w ==> u.vs_inst_idx <= t.vs_inst_idx) /\
  (!orc p d fuel ctx fn0 s.
    ^distinct_ctx ctx /\
    EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) fn0.fn_blocks ==>
    !q e fn c t i u a w.
    MEM (TraceVisit q e fn c t) (trace_blocks orc p d fuel ctx fn0 s) /\
    MEM (TraceVisit q e fn i u) (trace_blocks orc p d fuel ctx fn0 s) /\
    c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE /\
    step_inst_base c t = Abort a w ==> u.vs_inst_idx <= t.vs_inst_idx)
Proof
  BETA_TAC >> ho_match_mp_tac oracle_trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume trace_abort_last_walk[step]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on `outer.inst_opcode = GAS` >- simp[trace_step_eq] >>
  Cases_on `outer.inst_opcode = INVOKE` >- (
    Cases_on `decode_invoke outer` >- simp[trace_step_eq] >>
    rename1 `decode_invoke outer = SOME pair` >> PairCases_on `pair` >>
    Cases_on `lookup_function pair0 ctx.ctx_functions` >- simp[trace_step_eq] >>
    rename1 `lookup_function _ _ = SOME callee` >>
    Cases_on `eval_operands pair1 s` >- simp[trace_step_eq] >>
    rename1 `eval_operands _ _ = SOME args` >>
    Cases_on `setup_callee callee args s` >> simp[trace_step_eq] >>
    rename1 `setup_callee callee args s = SOME cs` >>
    `EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) callee.fn_blocks`
      by (fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
    first_x_assum (qspecl_then [`(pair0,pair1)`,`pair0`,`pair1`,`callee`,`args`,`cs`] mp_tac) >>
    simp[]) >>
  simp[trace_step_eq]
QED

Resume trace_abort_last_walk[block]:
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >- simp[Once trace_block_eq] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME outer` >>
  `~MEM outer.inst_id (MAP (\i. i.inst_id) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))`
    by (`ALL_DISTINCT (MAP (\i. i.inst_id) (DROP s.vs_inst_idx bb.bb_instructions))`
          by (rewrite_tac[MAP_DROP] >> irule ALL_DISTINCT_DROP >> simp[]) >>
        drule remaining_ids_step >> strip_tac >> fs[]) >>
  once_rewrite_tac[trace_block_eq] >> simp[MEM_APPEND] >>
  Cases_on `ev_step orc p d fuel ctx outer s` >> simp[] >>
  TRY (rename1 `ev_step _ _ _ _ _ _ _ = OK v` >>
       Cases_on `is_terminator outer.inst_opcode` >> simp[]) >>
  rpt strip_tac >> gvs[oracle_step_visit_not_root] >>
  TRY (first_x_assum drule_all >> simp[] >> NO_TAC) >>
  TRY (drule_all (cj 1 trace_primitive_abort) >> simp[] >> NO_TAC) >>
  TRY (gvs[Once ev_step_def] >> NO_TAC) >>
  TRY (drule_then strip_assume_tac (cj 2 oracle_trace_visit_regions) >> gvs[] >> decide_tac >> NO_TAC) >>
  mp_tac (Q.INST [`inst` |-> `outer`, `fn` |-> `fn0`,
    `t` |-> `v with vs_inst_idx := SUC s.vs_inst_idx`,
    `f` |-> `fn`, `f'` |-> `fn`, `i'` |-> `c`, `u'` |-> `t`]
     oracle_call_visits_disjoint) >> simp[]
QED

Resume trace_abort_last_walk[blocks]:
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  namedCases_on `fuel` ["", "k"] >- simp[trace_blocks_zero] >>
  Cases_on `lookup_block s.vs_current_bb fn0.fn_blocks` >-
    simp[Once trace_blocks_eq] >>
  rename1 `lookup_block _ _ = SOME bb` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    (fs[EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
  Cases_on `eval_phis s bb.bb_instructions` >>
  once_rewrite_tac[trace_blocks_eq] >> simp[MEM_APPEND] >>
  rename1 `eval_phis _ _ = OK sp` >>
  qmatch_goalsub_abbrev_tac `ev_block orc p (SUC d) k ctx bb entry` >>
  Cases_on `ev_block orc p (SUC d) k ctx bb entry` >> simp[] >>
  TRY (rename1 `ev_block _ _ _ _ _ _ _ = OK t0` >> Cases_on `t0.vs_halted` >> simp[]) >>
  rpt strip_tac >> gvs[Abbr `entry`] >>
  FIRST [first_x_assum drule_all >> simp[] >> NO_TAC,
         drule_all oracle_block_visits_disjoint >> simp[]]
QED

Finalise trace_abort_last_walk[local]

Theorem trace_abort_last:
  !orc fuel ctx s p d fn c t i u a w.
    EVERY (\f. EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions))
      f.fn_blocks) ctx.ctx_functions /\
    MEM (TraceVisit p d fn c t) (trace_context orc fuel ctx s) /\
    MEM (TraceVisit p d fn i u) (trace_context orc fuel ctx s) /\
    c.inst_opcode <> GAS /\ c.inst_opcode <> INVOKE /\
    step_inst_base c t = Abort a w /\
    u.vs_current_bb = t.vs_current_bb ==>
    u.vs_inst_idx <= t.vs_inst_idx
Proof
  rpt gen_tac >>
  Cases_on `ctx.ctx_entry` >- simp[trace_context_def] >>
  rename1 `ctx.ctx_entry = SOME nm` >>
  Cases_on `lookup_function nm ctx.ctx_functions` >- simp[trace_context_def] >>
  rename1 `lookup_function nm ctx.ctx_functions = SOME entry_fn` >>
  Cases_on `fn_entry_label entry_fn` >>
  simp[trace_context_def, trace_function_def] >> strip_tac >>
  `EVERY (\bb. ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)) entry_fn.fn_blocks`
    by (fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  rename1 `fn_entry_label entry_fn = SOME lbl` >>
  mp_tac (Q.SPECL [`orc`, `[]`, `0`, `fuel`, `ctx`, `entry_fn`,
    `s with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>`]
    (cj 3 trace_abort_last_walk)) >>
  simp[] >> disch_then drule_all >> simp[]
QED
