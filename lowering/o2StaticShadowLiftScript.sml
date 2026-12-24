(*
 * Scratch statements: what a pass's simulation between two static runs says
 * of their shadows, and which facts of a shadow hold at every static state
 * that has it.  Every Theorem whose proof is `cheat` is a statement only.
 *)
Theory o2StaticShadowLift
Ancestors
  o2StaticShadowRow o2StaticStageLift staticShadowDefs o2PtrRunDriver
  ptrDiscipline decodeAbortDefs unitMemInv unitTransformDefs lowerDloadDefs
  gasEventPadding dftGasOracleDefs dftContractGas o1PassContract
  venomPassSchedule contextRawReachable passSimulationDefs venomWf
  venomExecSemantics venomState
  staticShadowRun staticShadowReachable staticShadowEntry staticShadowFrame
  contextCodegenRel codegenRel calleeTransport list
  frameExecutionHistory frameHistoryDefinitions decodeStopReach o2StaleRunCarry
  lowerDloadPtrRawReachable ptrSafeRun
  loadElimSites o2DseStale o1PassLift o2DynRootsDefs o2FmpLoweringHandoffDefs rich_list
  midRu45Padding[qualified]
Libs
  stepInstBaseLib

(* The carry from a simulation between the two static runs themselves, for
   any two static entries and any dead set.  The simulation is asked only when
   the source's static run does not halt exceptionally: when it does, the
   carry's conclusion holds by static_shadow_identification. *)
Theorem static_shadow_carry_of_static_sim_cond:
  vs.vs_call_ctx.cc_static /\ vs'.vs_call_ctx.cc_static /\
  EVERY wf_function C'.ctx_functions /\
  ((!fuel u. run_context fuel C vs <> Abort ExHalt_abort u) ==>
   ctx_sim D C C' vs vs') ==>
  static_shadow_carry C (static_shadow vs) C' (static_shadow vs')
Proof
  simp[static_shadow_carry_def] >> strip_tac >> strip_tac >>
  Cases_on `static_write_executed C (static_shadow vs)` >> simp[] >>
  `!fuel. static_shadow_run_agree vs (static_shadow vs)
      (run_context fuel C vs) (run_context fuel C (static_shadow vs))` by
    metis_tac[static_shadow_identification] >>
  Cases_on `?m u. run_context m C vs = Abort ExHalt_abort u`
  >- (fs[] >> qexists_tac `m` >>
      qpat_x_assum `!fuel. static_shadow_run_agree _ _ _ _`
        (qspec_then `m` mp_tac) >> simp[] >> metis_tac[]) >>
  fs[] >>
  rename1 `terminates (run_context n C (static_shadow vs))` >>
  `terminates (run_context n C vs)` by
    (qpat_assum `!fuel. static_shadow_run_agree _ _ _ _` (qspec_then `n` mp_tac) >>
     Cases_on `run_context n C vs` >> Cases_on `run_context n C (static_shadow vs)` >>
     gvs[terminates_def]) >>
  `?j. dead_result_rel D (run_context n C vs) (run_context j C' vs')` by
    metis_tac[ctx_sim_def] >>
  `terminates (run_context j C' vs')` by metis_tac[dead_result_rel_terminates] >>
  `!u. run_context j C' vs' <> Abort ExHalt_abort u` by
    (rpt strip_tac >> Cases_on `run_context n C vs` >> gvs[dead_result_rel_def] >>
     Cases_on `a` >> gvs[]) >>
  `static_write_free C' vs'` by
    (simp[static_write_free_def, staticWriteExitTheory.static_write_abort_at_def] >>
     rpt strip_tac >>
     `terminates (run_context fuel C' vs')` by simp[terminates_def] >>
     `run_context fuel C' vs' = run_context j C' vs'` by
       metis_tac[arithmeticTheory.LESS_EQ_CASES, ctorDeployRunBoundedTheory.run_context_terminates_mono] >>
     metis_tac[]) >>
  metis_tac[static_shadow_identification]
QED

(* Corollary of static_shadow_carry_of_static_sim_cond. *)
Theorem static_shadow_carry_of_static_sim:
  vs.vs_call_ctx.cc_static /\ vs'.vs_call_ctx.cc_static /\
  EVERY wf_function C'.ctx_functions /\ ctx_sim D C C' vs vs' ==>
  static_shadow_carry C (static_shadow vs) C' (static_shadow vs')
Proof
  metis_tac[static_shadow_carry_of_static_sim_cond]
QED

(* ===== What a static run reaches, its shadow reaches ===== *)

Triviality shadow_static_ok_no_store:
  s.vs_call_ctx.cc_static /\ step_inst fuel C i s = OK t ==>
  i.inst_opcode <> SSTORE /\ i.inst_opcode <> TSTORE
Proof
  strip_tac >> conj_tac >> strip_tac >> fs[step_inst_non_invoke] >>
  with_opcode_clause (fn clauses => fs(clauses @ [exec_write2_def, AllCaseEqs()])) >>
  rpt strip_tac >> gvs[eval_operands_def, AllCaseEqs()]
QED

Triviality shadow_mode_step_ghost:
  static_shadow_rel s sh /\ static_shadow_rel t th /\
  i.inst_opcode <> SSTORE /\ i.inst_opcode <> TSTORE /\
  tn.t_stor = {} /\ tn.t_trans = {} ==>
  step_prov PG G i t = step_prov PG G i th /\
  mode_step_taint retaint i s t tn = mode_step_taint retaint i sh th tn /\
  (mode_step_taint retaint i s t tn).t_stor = {} /\
  (mode_step_taint retaint i s t tn).t_trans = {}
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!ops. eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  `sh.vs_call_entry_fmp = s.vs_call_entry_fmp /\ sh.vs_fmp = s.vs_fmp /\
   sh.vs_allocas = s.vs_allocas /\ th.vs_returndata = t.vs_returndata /\
   th.vs_allocas = t.vs_allocas /\ th.vs_fmp = t.vs_fmp /\ th.vs_vars = t.vs_vars` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  `source_memory_write_ranges i sh = source_memory_write_ranges i s` by
    simp[source_memory_write_ranges_def, fixed_source_write_range_def, sized_source_write_range_def] >>
  simp[step_prov_def, out_prov_def, lookup_var_def, mode_step_taint_def, alloca_retaint_def,
    step_taint_def, mem_taint_def, step_writes_def, new_site_bytes_def, written_taint_def,
    out_taint_def, imm_taint_def, store_taint_def, adopt_reset_def] >>
  rpt IF_CASES_TAC >> simp[] >>
  Cases_on `FLOOKUP t.vs_allocas i.inst_id` >> simp[]
QED

Triviality shadow_block_ghost:
  static_shadow_rel s sh ==>
  entry_prov fn s G = entry_prov fn sh G /\
  entry_taint_vars fn s tn = entry_taint_vars fn sh tn /\
  (entry_taint_vars fn s tn).t_stor = tn.t_stor /\
  (entry_taint_vars fn s tn).t_trans = tn.t_trans
Proof
  strip_tac >>
  `sh.vs_current_bb = s.vs_current_bb /\ sh.vs_prev_bb = s.vs_prev_bb` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  simp[entry_prov_def, entry_taint_vars_def] >> CASE_TAC >> simp[]
QED

Triviality shadow_frame_forward:
  !Q vs C stk PG G tn fn inst s.
    frame_reachable_while retaint Q vs C stk PG G tn fn inst s ==>
    vs.vs_call_ctx.cc_static /\
    (!G tn fn inst s sh.
      s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ Q G tn fn inst s ==>
      Q G tn fn inst sh) ==>
    s.vs_call_ctx.cc_static /\ tn.t_stor = {} /\ tn.t_trans = {} /\
    ?stk' sh.
      frame_reachable_while retaint Q (static_shadow vs) C stk' PG G tn fn inst sh /\
      static_shadow_rel s sh /\
      LIST_REL (\f f'. f with cf_state := f'.cf_state = f' /\
                       f.cf_state.vs_call_ctx.cc_static /\
                       static_shadow_rel f.cf_state f'.cf_state) stk stk'
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

Resume shadow_frame_forward[ret]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> _ /\ _ /\ _ /\ ?_ _. _` mp_tac >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `LIST_REL _ (_::_) _`
    (strip_assume_tac o REWRITE_RULE [LIST_REL_CONS1, BETA_THM]) >> gvs[] >>
  rename1 `step_inst fuel C i s = IntRet ret t` >>
  rename1 `static_shadow_rel s sh` >>
  rename1 `f with cf_state := saved.cf_state = saved` >>
  rename1 `LIST_REL _ stk shadow_stack` >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  `f.cf_state.vs_inst_idx = saved.cf_state.vs_inst_idx` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  `saved.cf_fn = f.cf_fn /\ saved.cf_inst = f.cf_inst /\ saved.cf_params = f.cf_params /\
   saved.cf_prov = f.cf_prov /\ saved.cf_tvar = f.cf_tvar` by
    (qpat_assum `f with cf_state := saved.cf_state = saved` mp_tac >>
     simp[call_frame_component_equality]) >>
  `(adopt_return_fmp ret (merge_callee_state f.cf_state t)).vs_call_ctx.cc_static` by
    (Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `static_shadow_rel (adopt_return_fmp ret (merge_callee_state f.cf_state t))
                     (adopt_return_fmp ret (merge_callee_state saved.cf_state sh'))` by
    simp[static_shadow_rel_merge_callee, static_shadow_rel_adopt_return] >>
  drule_all static_shadow_bind_outputs >> strip_tac >> simp[] >>
  qexistsl_tac [`shadow_stack`, `th with vs_inst_idx := SUC saved.cf_state.vs_inst_idx`] >>
  simp[static_shadow_rel_updates] >>
  mp_tac (Q.SPECL [`retaint`, `Q`, `static_shadow vs`, `C`, `saved`,
    `shadow_stack`, `PG`, `G`, `tn`, `fn`, `i`, `sh`, `ret`, `sh'`, `th`, `inst'`, `fuel`]
    frame_reachable_while_ret) >> simp[] >>
  metis_tac[static_shadow_rel_updates, static_shadow_active_inst]
QED

Resume shadow_frame_forward[entry]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `enters_block fn (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl;
                    vs_inst_idx := 0 |>) s` >>
  `static_shadow_rel (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    ((static_shadow vs) with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` by
    simp[static_shadow_rel_updates, static_shadow_rel_initial] >>
  `?th. enters_block fn
    ((static_shadow vs) with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) th /\
    static_shadow_rel s th /\ s.vs_call_ctx.cc_static` by
    (irule static_shadow_enters_block >>
     qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
     simp[]) >>
  simp[entry_taint_def] >> qexists_tac `th` >> simp[] >>
  simp[GSYM entry_taint_def] >>
  irule frame_reachable_while_entry >> metis_tac[static_shadow_active_inst]
QED

Resume shadow_frame_forward[next]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> _ /\ _ /\ _ /\ ?_ _. _` mp_tac >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `step_inst fuel C i s = OK t` >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  drule_all shadow_static_ok_no_store >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `s`, `sh` |-> `sh`, `t` |-> `t`, `th` |-> `sh'`]
    shadow_mode_step_ghost) >> simp[] >> strip_tac >>
  `sh.vs_inst_idx = s.vs_inst_idx` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  simp[] >> qexistsl_tac [`stk'`, `sh' with vs_inst_idx := SUC sh.vs_inst_idx`] >>
  simp[static_shadow_rel_updates] >>
  mp_tac (Q.SPECL [`retaint`, `Q`, `static_shadow vs`, `C`, `stk'`,
    `PG`, `G`, `tn`, `fn`, `i`, `inst'`, `sh`, `sh'`, `fuel`]
    frame_reachable_while_next) >> simp[] >>
  metis_tac[static_shadow_rel_updates, static_shadow_active_inst]
QED

Resume shadow_frame_forward[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> _ /\ _ /\ _ /\ ?_ _. _` mp_tac >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rename1 `step_inst fuel C i s = OK t` >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  drule_all static_shadow_enters_block >> strip_tac >>
  `~sh'.vs_halted` by fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  imp_res_tac shadow_block_ghost >>
  simp[] >> qexistsl_tac [`stk'`, `th`] >> simp[] >>
  irule frame_reachable_while_block >> metis_tac[static_shadow_active_inst]
QED

Resume shadow_frame_forward[call]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `_ /\ _ ==> _ /\ _ /\ _ /\ ?_ _. _` mp_tac >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  drule_all static_shadow_setup_callee >> strip_tac >>
  drule_all static_shadow_enters_block >> strip_tac >>
  `(callee_entry_taint retaint G tn fn' inst).t_stor = {} /\
   (callee_entry_taint retaint G tn fn' inst).t_trans = {}` by
    (Cases_on `retaint` >> simp[callee_entry_taint_def]) >>
  simp[] >>
  qexistsl_tac [`<|cf_fn := fn; cf_inst := inst; cf_state := sh;
                   cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk'`, `th'`] >>
  simp[] >> irule frame_reachable_while_call >>
  metis_tac[static_shadow_rel_eval_operands, static_shadow_active_inst]
QED

Finalise shadow_frame_forward[local]

(* The one forward transport: same function, instruction, provenance and
   taint, with the states and the saved frames related.  A fact of every
   state the shadow reaches is so one of every state the static run
   reaches.  It assumes nothing of static-write aborts.  A stop condition
   has to pass from a static state to its shadow.  With no stop condition
   it covers frame_reachable (frame_reachable_unguarded).
   The taint is the same one: in a static run only storage and transient
   taint stay empty, while memory, variable
   and immutable taint can be nonempty and are equal. *)
Theorem static_shadow_frame_reachable_while:
  vs.vs_call_ctx.cc_static /\
  (!G tn fn inst s sh.
     s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ Q G tn fn inst s ==>
     Q G tn fn inst sh) /\
  frame_reachable_while retaint Q vs C stk PG G tn fn inst s ==>
  s.vs_call_ctx.cc_static /\
  ?stk' sh.
    frame_reachable_while retaint Q (static_shadow vs) C stk' PG G tn fn inst sh /\
    static_shadow_rel s sh /\
    LIST_REL (\f f'. f with cf_state := f'.cf_state = f' /\
                     f.cf_state.vs_call_ctx.cc_static /\
                     static_shadow_rel f.cf_state f'.cf_state) stk stk'
Proof
  metis_tac[shadow_frame_forward]
QED

Theorem shadow_site_exempt[local]:
  static_shadow_rel s sh ==> (mem_check_exempt fn inst s <=> mem_check_exempt fn inst sh)
Proof
  strip_tac >> drule static_shadow_rel_decode >> strip_tac >>
  fs[mem_check_exempt_def, in_revert_forward_def, static_shadow_rel_normal_form, static_shadow_def]
QED

Theorem shadow_site_roots[local]:
  static_shadow_rel s sh ==>
  visit_roots R (e,f,i,s) = visit_roots R (e,f,i,sh) /\
  visit_step R (e,f,i,s) = visit_step R (e,f,i,sh)
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  fs[visit_roots_def, visit_step_def, entry_roots_def, block_entry_visit_def,
     gen_step_def, dyn_alloc_site_def, static_shadow_rel_normal_form, static_shadow_def]
QED

Theorem shadow_site_fold[local]:
  !vs pre R. static_shadow_visits_equal vs pre ==>
    FOLDL visit_step R vs = FOLDL visit_step R pre
Proof
  Induct >> simp[] >> namedCases_on `pre` ["", "w ws"] >> simp[] >>
  rpt gen_tac >> PairCases_on `h` >> PairCases_on `w` >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[shadow_site_roots]
QED

Theorem shadow_site_filter[local]:
  !vs pre. static_shadow_visits_equal vs pre ==>
    static_shadow_visits_equal (frame_visits [] vs) (frame_visits [] pre)
Proof
  Induct >> simp[frame_visits_def] >> namedCases_on `pre` ["", "w ws"] >> simp[] >>
  gen_tac >> PairCases_on `h` >> PairCases_on `w` >> simp[] >>
  strip_tac >> gvs[] >> rw[] >> fs[frame_visits_def]
QED

Theorem shadow_site_index[local]:
  static_shadow_visits_equal vs pre /\ k < LENGTH vs ==>
  k < LENGTH (pre ++ rest) /\ roots_at vs k = roots_at (pre ++ rest) k /\
  (!g range. gen_access (roots_at vs k) (EL k vs) g range <=>
              gen_access (roots_at (pre ++ rest) k) (EL k (pre ++ rest)) g range) /\
  (visit_exempt (EL k vs) <=> visit_exempt (EL k (pre ++ rest))) /\
  (le_static_sites_ok fn vs k <=> le_static_sites_ok fn (pre ++ rest) k) /\
  ((\(e,f,i,s). le_static_access_ok fn i s) (EL k vs) <=>
   (\(e,f,i,s). le_static_access_ok fn i s) (EL k (pre ++ rest)))
Proof
  strip_tac >>
  `LENGTH pre = LENGTH vs` by fs[LIST_REL_EL_EQN] >>
  `FOLDL visit_step empty_roots (TAKE k vs) =
   FOLDL visit_step empty_roots (TAKE k pre)` by
    metis_tac[LIST_REL_TAKE, shadow_site_fold] >>
  `static_shadow_visits_equal [EL k vs] [EL k pre]` by fs[LIST_REL_EL_EQN] >>
  qabbrev_tac `v = EL k vs` >> qabbrev_tac `w = EL k pre` >>
  PairCases_on `v` >> PairCases_on `w` >> gvs[] >>
  `roots_at vs k = roots_at (pre ++ rest) k` by
    (simp[roots_at_def, EL_APPEND1, TAKE_APPEND1] >> metis_tac[shadow_site_roots]) >>
  drule static_shadow_rel_memory_ranges >> disch_then (qspec_then `v4` strip_assume_tac) >>
  `!f. mem_check_exempt f v4 v5 <=> mem_check_exempt f v4 w5` by
    metis_tac[shadow_site_exempt] >>
  `w5.vs_allocas = v5.vs_allocas` by fs[static_shadow_rel_normal_form, static_shadow_def] >>
  simp[EL_APPEND1, visit_exempt_def, le_static_sites_ok_def, le_static_access_ok_def] >>
  gen_tac >> Cases >> simp[gen_access_def]
QED

Theorem shadow_site_list[local]:
  static_shadow_visits_equal vs pre /\ dyn_sep (pre ++ rest) /\
  (!k. k < LENGTH (pre ++ rest) ==> le_static_sites_ok fn (pre ++ rest) k) /\
  EVERY (\(e,f,i,s). le_static_access_ok fn i s) (pre ++ rest) ==>
  dyn_sep vs /\ (!k. k < LENGTH vs ==> le_static_sites_ok fn vs k) /\
  EVERY (\(e,f,i,s). le_static_access_ok fn i s) vs
Proof
  strip_tac >>
  `!k g. k < LENGTH vs ==> gen_demanded vs k g ==> gen_demanded (pre ++ rest) k g` by
    (simp[gen_demanded_def] >> rpt strip_tac >> qexistsl_tac [`j`, `r`] >>
     mp_tac (Q.INST [`k` |-> `j`, `rest` |-> `rest`] shadow_site_index) >>
     simp[] >> strip_tac >> fs[]) >>
  fs[dyn_sep_def, EVERY_EL] >> rpt conj_tac >> rpt strip_tac >>
  rename1 `k < LENGTH vs` >>
  mp_tac shadow_site_index >> simp[] >> strip_tac
  >- (qpat_x_assum `!j. _ ==> (!g off len. _) /\ _` (qspec_then `k` mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (mp_tac o Q.SPECL [`g`, `off`, `len`] o CONJUNCT1) >> fs[])
  >- (qpat_x_assum `!j. _ ==> (!g off len. _) /\ _` (qspec_then `k` mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (mp_tac o Q.SPECL [`g1`, `g2`, `b1`, `z1`, `b2`, `z2`] o CONJUNCT2) >>
      fs[]) >>
  `LENGTH vs = LENGTH pre` by fs[LIST_REL_EL_EQN] >>
  fs[EL_APPEND1]
QED

Theorem static_shadow_le_sites_ok:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ le_sites_ok C fn sh ==>
  le_sites_ok C fn s
Proof
  strip_tac >> simp[le_sites_ok_def] >> gen_tac >>
  mp_tac (Q.INST [`fuel` |-> `fuel`, `C` |-> `C`, `fn` |-> `fn`]
    static_shadow_trace_function_prefix) >> simp[] >> strip_tac >>
  fs[le_sites_ok_def, frame_visits_def, FILTER_APPEND_DISTRIB] >>
  irule shadow_site_list >> simp[GSYM frame_visits_def, shadow_site_filter] >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[frame_visits_def, FILTER_APPEND_DISTRIB] >> strip_tac >>
  qexistsl_tac [`frame_visits [] pre`, `frame_visits [] rest`] >>
  drule shadow_site_filter >> simp[frame_visits_def]
QED

(* ===== The readings ===== *)

(* A padding of the shadow's gas reads is one of the static run's: that run
   reads gas at a prefix of the same places (static_shadow_gas_events_prefix,
   with gas_event_pad_prefix).  With s and sh the entry
   states of a static state and its shadow, the readings a stage chose at
   the shadow pair serve the pair with the flag set. *)
Theorem static_shadow_gas_event_pad:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ MEM fn C.ctx_functions /\
  (!fuel. gas_event_pad del (gas_events_blocks fuel C fn sh) src tgt) ==>
  !fuel. gas_event_pad del (gas_events_blocks fuel C fn s) src tgt
Proof
  strip_tac >> gen_tac >>
  irule midRu45PaddingTheory.gas_event_pad_prefix >>
  qexists_tac `gas_events_blocks fuel C fn sh` >>
  simp[static_shadow_gas_events_prefix]
QED

(* ===== Facts of the shadow that hold at the static state ===== *)

Triviality shadow_mem_inv:
  vs.vs_call_ctx.cc_static /\ mem_inv M C (static_shadow vs) /\
  (!fn i s sh. static_shadow_rel s sh /\ M C fn i sh ==> M C fn i s) ==>
  mem_inv M C vs
Proof
  rw[mem_inv_raw_reachable] >>
  drule_all static_shadow_raw_reachable >> metis_tac[]
QED

(* The memory rows of a stage do not read the static flag. *)
Theorem static_shadow_memory_rows:
  vs.vs_call_ctx.cc_static ==>
  (mem_inv raw_mem_ok C (static_shadow vs) ==> mem_inv raw_mem_ok C vs) /\
  (!eom. mem_inv (static_mem_ok eom) C (static_shadow vs) ==>
         mem_inv (static_mem_ok eom) C vs) /\
  (mem_inv dload_offset_ok C (static_shadow vs) ==>
   mem_inv dload_offset_ok C vs) /\
  (mem_inv dload_headroom_ok C (static_shadow vs) ==>
   mem_inv dload_headroom_ok C vs)
Proof
  strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  irule shadow_mem_inv >> simp[] >> rpt gen_tac >> strip_tac >>
  `decode_read_at fn i s <=> decode_read_at fn i sh` by
    metis_tac[static_shadow_rel_decode] >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  drule static_shadow_rel_memory_ranges >> disch_then (qspec_then `i` strip_assume_tac) >>
  gvs[raw_mem_ok_def, inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def,
      dalloca_no_wrap_def, static_mem_ok_def, inst_mem_ranges_def, in_revert_forward_def,
      dload_offset_ok_def, dload_headroom_ok_def,
      static_shadow_rel_normal_form, static_shadow_def] >>
  first_assum ACCEPT_TAC
QED

(* The lowered memory facts do not read the static flag.  Nothing is assumed
   of static-write aborts. *)
Theorem static_shadow_lowered_mem_inv:
  vs.vs_call_ctx.cc_static ==>
  (!eom. mem_inv (lowered_mem_fact eom) C (static_shadow vs) ==>
         mem_inv (lowered_mem_fact eom) C vs) /\
  (o1_lowered_inv C (static_shadow vs) ==> o1_lowered_inv C vs)
Proof
  strip_tac >>
  `!eom. mem_inv (lowered_mem_fact eom) C (static_shadow vs) ==>
         mem_inv (lowered_mem_fact eom) C vs` suffices_by
    metis_tac[o1_lowered_inv_def] >>
  rpt strip_tac >> irule shadow_mem_inv >> simp[] >> rpt gen_tac >> strip_tac >>
  `decode_read_at fn i s <=> decode_read_at fn i sh` by
    metis_tac[static_shadow_rel_decode] >>
  drule static_shadow_rel_memory_ranges >> disch_then (qspec_then `i` strip_assume_tac) >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def, inst_mem_ranges_def,
      in_revert_forward_def, static_shadow_rel_normal_form, static_shadow_def]
QED

(* The pointer row does not read it.  ptr_discipline and ptr_discipline_of
   are ptr_run_ok with a condition on the code alone. *)
Theorem static_shadow_ptr_run_ok:
  vs.vs_call_ctx.cc_static /\ ptr_run_ok F lo C (static_shadow vs) ==>
  ptr_run_ok F lo C vs
Proof
  simp[ptr_run_ok_def] >> strip_tac >> conj_tac
  >- fs[static_shadow_def] >>
  rpt gen_tac >> strip_tac >>
  `?stk' sh.
      frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
        (static_shadow vs) C stk' PG G tn fn inst sh /\ static_shadow_rel s sh` by
    (mp_tac (Q.INST [`retaint` |-> `F`, `Q` |-> `\G tn fn i s. ~decode_stop G tn fn s`,
      `vs` |-> `vs`, `C` |-> `C`, `stk` |-> `stk`, `PG` |-> `PG`, `G` |-> `G`,
      `tn` |-> `tn`, `fn` |-> `fn`, `inst` |-> `inst`, `s` |-> `s`]
      static_shadow_frame_reachable_while) >>
     simp[] >> impl_tac >- metis_tac[static_shadow_rel_decode] >> metis_tac[]) >>
  drule static_shadow_rel_memory_ranges >> strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `decode_stop G tn fn sh <=> decode_stop G tn fn s` by
    metis_tac[static_shadow_rel_decode] >>
  `(ptr_state_ok lo G tn fn inst sh <=> ptr_state_ok lo G tn fn inst s) /\
    (allocas_from lo sh <=> allocas_from lo s) /\
    (allocas_below_fmp sh <=> allocas_below_fmp s)` by
    (drule (iffLR static_shadow_rel_normal_form) >> strip_tac >>
     simp[ptr_state_ok_def, access_ok_def, taint_ok_def, static_shadow_def,
          contextCodegenRelTheory.in_revert_forward_def, allocas_from_def, allocas_below_fmp_def,
          GSYM static_shadow_rel_normal_form]) >>
  qpat_assum `!stk PG G tn fn inst s. _ ==> _`
    (qspecl_then [`stk'`, `PG`, `G`, `tn`, `fn`, `inst`, `sh`] mp_tac) >>
  simp[] >> strip_tac >>
  metis_tac[]
QED

(* The guard stops stepping at a decode prefix. Later points of that frame
   need no comparison of stale sets, since the tail has no stale access. *)
Triviality shadow_history_window:
  frame_history vs C stk PG G tn fn inst s hs h /\
  EVERY wf_function C.ctx_functions /\
  (?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))) ==>
  ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
  (!stale. dse_stale_access_ok stale inst s)
Proof
  strip_tac >> drule_then strip_assume_tac frame_history_current_endpoint >>
  `k < PRE (LENGTH h) /\ PRE (LENGTH h) < LENGTH h` by decide_tac >>
  `EL (PRE (LENGTH h)) h = (inst,s)` by metis_tac[LAST_EL] >>
  mp_tac (Q.INST [`i` |-> `k`, `k` |-> `PRE (LENGTH h)`,
                  `inst` |-> `inst`, `s` |-> `s`] decode_prefix_history_tail) >>
  simp[] >> metis_tac[decode_opcode_silent, dse_stale_access_ok_window]
QED

Triviality shadow_history_stop_append:
  frame_history vs C stk PG G tn fn i s hs h /\
  EVERY wf_function C.ctx_functions /\ decode_stop G tn fn s ==>
  ?k. SUC k < LENGTH (h ++ [p]) /\
      in_decode_abort_prefix fn (SND (EL k (h ++ [p])))
Proof
  strip_tac >>
  drule_then strip_assume_tac frame_history_current_endpoint >>
  drule frame_history_erasure >>
  disch_then (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member)) >>
  `ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s` by
    metis_tac[EVERY_MEM, wf_function_def, frameHistoryDefinitionsTheory.frame_history_active] >>
  drule_all_then strip_assume_tac active_inst_block_lookup >>
  drule_all_then strip_assume_tac decode_stop_at_block >>
  `in_decode_abort_prefix fn s` by
    (Cases_on `MEM i.inst_opcode [MLOAD; ILOAD; SHA3]`
     >- metis_tac[decode_read_at_lookup, decode_read_at_abort_prefix] >>
     metis_tac[decode_abort_prefix_nonread, decode_pure_suffix_abort_prefix]) >>
  qexists_tac `PRE (LENGTH h)` >>
  `PRE (LENGTH h) < LENGTH h` by (Cases_on `h` >> fs[]) >>
  `EL (PRE (LENGTH h)) h = (i,s)` by metis_tac[LAST_EL] >>
  simp[EL_APPEND1] >> decide_tac
QED

Triviality shadow_stale_append:
  frame_history vs C stk PG G tn fn i s hs h /\
  frame_history vs' C stk' PG G tn fn i sh hs' h' /\
  dse_stale_vars fn PG h = dse_stale_vars fn PG h' /\
  static_shadow_rel s sh /\ static_shadow_rel t th ==>
  dse_stale_vars fn PG (h ++ [(j,t)]) =
  dse_stale_vars fn PG (h' ++ [(j,th)])
Proof
  strip_tac >> imp_res_tac dse_stale_vars_append >>
  fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  simp[dse_stale_step_def]
QED

Overload shadow_history_guard[local] =
  ``\G tn fn inst s. ~decode_stop G tn fn s``

Overload shadow_saved_history[local] =
  ``\(f,h) (f',h'). f with cf_state := f'.cf_state = f' /\
      f.cf_state.vs_call_ctx.cc_static /\ static_shadow_rel f.cf_state f'.cf_state /\
      dse_stale_vars f.cf_fn f.cf_params h = dse_stale_vars f'.cf_fn f'.cf_params h'``

Triviality shadow_history_walk:
  !vs C stk PG G tn fn i s hs h.
    frame_history vs C stk PG G tn fn i s hs h ==>
    vs.vs_call_ctx.cc_static /\ EVERY wf_function C.ctx_functions ==>
    (?k. SUC k < LENGTH h /\ in_decode_abort_prefix fn (SND (EL k h))) \/
    s.vs_call_ctx.cc_static /\ tn.t_stor = {} /\ tn.t_trans = {} /\
    ?stk' sh hs' h'.
      frame_history (static_shadow vs) C stk' PG G tn fn i sh hs' h' /\
      frame_reachable_while F shadow_history_guard
        (static_shadow vs) C stk' PG G tn fn i sh /\
      static_shadow_rel s sh /\ dse_stale_vars fn PG h = dse_stale_vars fn PG h' /\
      LIST_REL shadow_saved_history (ZIP (stk,hs)) (ZIP (stk',hs'))
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac
  >- suspend "entry"
  >- suspend "next"
  >- suspend "block"
  >- suspend "call"
  >> suspend "ret"
QED

val shadow_history_step_tac =
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> strip_tac >>
  qpat_x_assum `_ /\ EVERY wf_function _.ctx_functions ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac strip_assume_tac)

val shadow_history_exit_tac =
  `~decode_stop G tn fn s` by metis_tac[decode_frame_window] >>
  `~decode_stop G tn fn sh` by metis_tac[static_shadow_rel_decode]

Resume shadow_history_walk[entry]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `enters_block fn (vs with <|vs_prev_bb := NONE;
                     vs_current_bb := lbl; vs_inst_idx := 0|>) s` >>
  rename1 `active_inst fn i s` >>
  qabbrev_tac `entry = vs with <|vs_prev_bb := NONE;
                                    vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `shadow_entry = static_shadow vs with <|vs_prev_bb := NONE;
                                    vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `entry.vs_call_ctx.cc_static /\ static_shadow_rel entry shadow_entry` by
    simp[Abbr `entry`, Abbr `shadow_entry`, static_shadow_rel_updates, static_shadow_rel_initial] >>
  drule_all_then strip_assume_tac static_shadow_enters_block >>
  rename1 `static_shadow_rel s sh` >>
  disj2_tac >> simp[entry_taint_def] >>
  qexistsl_tac [`[]`, `sh`, `[]`, `[(i,sh)]`] >>
  simp[GSYM entry_taint_def, dse_stale_vars_def, dse_stale_observe_def,
       o2PtrProvenanceTheory.frame_prov_observe_def] >>
  conj_tac
  >- (irule frame_history_entry >> metis_tac[static_shadow_active_inst]) >>
  irule frame_reachable_while_entry >> metis_tac[static_shadow_active_inst]
QED

Resume shadow_history_walk[next]:
  shadow_history_step_tac
  >- (disj1_tac >> qexists_tac `k` >> simp[EL_APPEND1]) >>
  rename1 `step_inst fuel C i s = OK t` >>
  rename1 `static_shadow_rel s sh` >>
  Cases_on `decode_stop G tn fn s`
  >- (disj1_tac >> irule shadow_history_stop_append >> metis_tac[]) >>
  `~decode_stop G tn fn sh` by metis_tac[static_shadow_rel_decode] >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  rename1 `static_shadow_rel t th` >>
  drule_all shadow_static_ok_no_store >> strip_tac >>
  mp_tac (Q.INST [`retaint` |-> `F`, `s` |-> `s`, `sh` |-> `sh`,
    `t` |-> `t`, `th` |-> `th`] shadow_mode_step_ghost) >>
  simp[mode_step_taint_false] >> strip_tac >>
  `sh.vs_inst_idx = s.vs_inst_idx` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  qabbrev_tac `next = th with vs_inst_idx := SUC s.vs_inst_idx` >>
  `static_shadow_rel (t with vs_inst_idx := SUC s.vs_inst_idx) next` by
    simp[Abbr `next`, static_shadow_rel_updates] >>
  rename1 `active_inst fn j (t with vs_inst_idx := SUC s.vs_inst_idx)` >>
  `active_inst fn j next` by metis_tac[static_shadow_active_inst] >>
  disj2_tac >> simp[] >>
  qexistsl_tac [`stk'`, `next`, `hs'`, `h' ++ [(j,next)]`] >>
  simp[] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`static_shadow vs`, `C`, `stk'`, `PG`, `G`, `tn`,
        `fn`, `i`, `j`, `sh`, `th`, `fuel`, `hs'`, `h'`] frame_history_next) >>
      fs[Abbr `next`] >> metis_tac[static_shadow_active_inst]) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `shadow_history_guard`, `static_shadow vs`, `C`,
        `stk'`, `PG`, `G`, `tn`, `fn`, `i`, `j`, `sh`, `th`, `fuel`]
        frame_reachable_while_next) >>
      fs[Abbr `next`, mode_step_taint_false] >> metis_tac[static_shadow_active_inst]) >>
  irule shadow_stale_append >> metis_tac[]
QED

Resume shadow_history_walk[block]:
  shadow_history_step_tac
  >- metis_tac[shadow_history_window] >>
  rename1 `step_inst fuel C i s = OK t` >>
  rename1 `static_shadow_rel s sh` >>
  shadow_history_exit_tac >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  rename1 `static_shadow_rel t th` >>
  drule_all static_shadow_enters_block >> strip_tac >>
  rename1 `static_shadow_rel s1 sh1` >>
  `~th.vs_halted` by fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  imp_res_tac shadow_block_ghost >>
  rename1 `active_inst fn j s1` >>
  `active_inst fn j sh1` by metis_tac[static_shadow_active_inst] >>
  disj2_tac >> simp[] >>
  qexistsl_tac [`stk'`, `sh1`, `hs'`, `h' ++ [(j,sh1)]`] >>
  simp[] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`static_shadow vs`, `C`, `stk'`, `PG`, `G`, `tn`, `fn`,
        `i`, `j`, `sh`, `th`, `sh1`, `fuel`, `hs'`, `h'`] frame_history_block) >>
      simp[] >> metis_tac[static_shadow_active_inst]) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `shadow_history_guard`, `static_shadow vs`, `C`,
        `stk'`, `PG`, `G`, `tn`, `fn`, `i`, `j`, `sh`, `th`, `sh1`, `fuel`]
        frame_reachable_while_block) >>
      simp[] >> metis_tac[static_shadow_active_inst]) >>
  irule shadow_stale_append >> metis_tac[]
QED

Resume shadow_history_walk[call]:
  shadow_history_step_tac
  >- metis_tac[shadow_history_window] >>
  rename1 `static_shadow_rel s sh` >>
  rename1 `frame_history vs C stk PG G tn fn i s hs h` >>
  shadow_history_exit_tac >>
  drule_all static_shadow_setup_callee >> strip_tac >>
  drule_all static_shadow_enters_block >> strip_tac >>
  rename1 `active_inst callee j s1` >>
  rename1 `static_shadow_rel s1 sh1` >>
  `active_inst callee j sh1` by metis_tac[static_shadow_active_inst] >>
  disj2_tac >> simp[] >>
  qexistsl_tac [
    `<|cf_fn := fn; cf_inst := i; cf_state := sh; cf_params := PG;
        cf_prov := G; cf_tvar := tn.t_var|> :: stk'`, `sh1`, `h'::hs'`, `[(j,sh1)]`] >>
  `LENGTH stk = LENGTH hs /\ LENGTH stk' = LENGTH hs'` by
    metis_tac[frame_history_stack_length] >>
  fs[dse_stale_vars_def, dse_stale_observe_def, o2PtrProvenanceTheory.frame_prov_observe_def] >>
  conj_tac
  >- (irule frame_history_call >> metis_tac[static_shadow_rel_eval_operands, static_shadow_active_inst]) >>
  irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
  metis_tac[static_shadow_rel_eval_operands, static_shadow_active_inst]
QED

Resume shadow_history_walk[ret]:
  shadow_history_step_tac
  >- metis_tac[shadow_history_window, step_inst_non_invoke, opcodeClassTheory.step_inst_base_no_intret] >>
  rename1 `step_inst fuel C i s = IntRet ret t` >>
  rename1 `static_shadow_rel s sh` >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `fn` |-> `fn`,
                      `inst` |-> `i`, `s` |-> `s`] decode_frame_window) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> disj1_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >> fs[step_inst_non_invoke] >>
     metis_tac[opcodeClassTheory.step_inst_base_no_intret]) >>
  `~decode_stop G tn fn sh` by metis_tac[static_shadow_rel_decode] >>
  rename1 `frame_history vs C (f::stk) PG G tn fn i s (caller_h::hs) h` >>
  `LENGTH (f::stk) = LENGTH (caller_h::hs) /\ LENGTH stk' = LENGTH hs'` by
    metis_tac[frame_history_stack_length] >>
  `LENGTH (f::stk) = LENGTH stk'` by
    (drule LIST_REL_LENGTH >> simp[LENGTH_ZIP]) >>
  Cases_on `stk'` >> Cases_on `hs'` >> fs[] >>
  rename1 `f with cf_state := saved.cf_state = saved` >>
  rename1 `frame_history (static_shadow vs) C (saved::shadow_stack) PG G tn fn i sh
              (shadow_caller_h::shadow_hs) shadow_h` >>
  mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  rename1 `static_shadow_rel t th` >>
  `f.cf_state.vs_inst_idx = saved.cf_state.vs_inst_idx` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  `saved.cf_fn = f.cf_fn /\ saved.cf_inst = f.cf_inst /\ saved.cf_params = f.cf_params /\
   saved.cf_prov = f.cf_prov /\ saved.cf_tvar = f.cf_tvar` by
    (qpat_assum `f with cf_state := saved.cf_state = saved` mp_tac >>
     simp[call_frame_component_equality]) >>
  `(adopt_return_fmp ret (merge_callee_state f.cf_state t)).vs_call_ctx.cc_static` by
    (Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `static_shadow_rel (adopt_return_fmp ret (merge_callee_state f.cf_state t))
                     (adopt_return_fmp ret (merge_callee_state saved.cf_state th))` by
    simp[static_shadow_rel_merge_callee, static_shadow_rel_adopt_return] >>
  drule_all static_shadow_bind_outputs >> strip_tac >>
  rename1 `static_shadow_rel s1 sh1` >>
  qabbrev_tac `next = sh1 with vs_inst_idx := SUC saved.cf_state.vs_inst_idx` >>
  `static_shadow_rel (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx) next` by
    simp[Abbr `next`, static_shadow_rel_updates] >>
  rename1 `active_inst f.cf_fn j (s1 with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` >>
  `active_inst f.cf_fn j next` by metis_tac[static_shadow_active_inst] >>
  disj2_tac >> simp[] >>
  qexistsl_tac [`shadow_stack`, `next`, `shadow_hs`, `shadow_caller_h ++ [(j,next)]`] >>
  simp[] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`static_shadow vs`, `C`, `saved`, `shadow_stack`,
        `PG`, `G`, `tn`, `fn`, `i`, `sh`, `ret`, `th`, `sh1`, `j`, `fuel`,
        `shadow_hs`, `shadow_h`, `shadow_caller_h`] frame_history_ret) >>
      fs[Abbr `next`] >> metis_tac[static_shadow_active_inst]) >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `shadow_history_guard`, `static_shadow vs`, `C`,
        `saved`, `shadow_stack`, `PG`, `G`, `tn`, `fn`, `i`, `sh`, `ret`,
        `th`, `sh1`, `j`, `fuel`] frame_reachable_while_ret) >>
      fs[Abbr `next`] >> metis_tac[static_shadow_active_inst]) >>
  imp_res_tac dse_stale_vars_resume >> fs[] >> metis_tac[]
QED

Finalise shadow_history_walk[local]

(* The stale-pointer fact, for a stage run at the static state itself.  Of a
   history's states it reads the variables, the frame pointer, the block and
   the access ranges, which a shadow keeps.  driver_stale_run_carry takes it
   from the shadow once every history of the static run is one of the
   shadow's, at one state for the history and the guarded reachability.
   A citation has the well-formedness from the context shape, by
   dft_packet_shape_member_wf. *)
Theorem static_shadow_stale_run_ok:
  vs.vs_call_ctx.cc_static /\ EVERY wf_function C.ctx_functions /\
  o2_stale_run_ok C (static_shadow vs) ==>
  o2_stale_run_ok C vs
Proof
  strip_tac >>
  qabbrev_tac `H = \(fn,PG,h,i,sh) (fn',PG',h',j,s).
    fn = fn' /\ PG = PG' /\ i = j /\
    source_memory_read_ranges i sh = source_memory_read_ranges i s /\
    source_memory_write_ranges i sh = source_memory_write_ranges i s /\
    dse_stale_vars fn PG h = dse_stale_vars fn PG h'` >>
  irule driver_stale_run_carry >>
  qexistsl_tac [`C`, `H`, `static_shadow vs`] >> simp[] >>
  conj_tac
  >- (simp[stale_boundary_ok_def, Abbr `H`, dse_stale_access_ok_def] >> metis_tac[]) >>
  rw[hist_pulls_back_def] >>
  drule shadow_history_walk >> simp[] >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac strip_assume_tac)
  >- metis_tac[shadow_history_window] >>
  disj2_tac >>
  rename1 `frame_history (static_shadow vs) C stk PG G tn fn j sh hs h` >>
  qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `j`, `sh`, `hs`, `h`] >>
  fs[Abbr `H`] >> metis_tac[static_shadow_rel_decode, static_shadow_rel_memory_ranges]
QED

(* An entry state is one for its shadow too: none of the fields it reads is
   masked. *)
Theorem static_shadow_rel_fn_entry_state:
  static_shadow_rel s sh ==> (fn_entry_state fn sh <=> fn_entry_state fn s)
Proof
  rw[static_shadow_rel_normal_form, static_shadow_def] >> simp[fn_entry_state_def]
QED

Triviality shadow_reached_taint:
  vs.vs_call_ctx.cc_static /\ frame_reachable retaint vs C stk PG G tn fn inst s ==>
  s.vs_call_ctx.cc_static /\ tn.t_stor = {} /\ tn.t_trans = {} /\
  ?stk' sh. frame_reachable retaint (static_shadow vs) C stk' PG G tn fn inst sh /\
            static_shadow_rel s sh
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`\G tn fn inst s. T`, `vs`, `C`, `stk`, `PG`, `G`,
                  `tn`, `fn`, `inst`, `s`] shadow_frame_forward) >>
  simp[frame_reachable_unguarded] >> metis_tac[]
QED

Triviality shadow_halt_observed_taint:
  static_shadow_rel s sh /\ tn.t_stor = {} /\ tn.t_trans = {} ==>
  (step_taint i sh th tn).t_stor = (step_taint i s t tn).t_stor /\
  (step_taint i sh th tn).t_trans = (step_taint i s t tn).t_trans /\
  (step_taint i sh th tn).t_imm = (step_taint i s t tn).t_imm /\
  ret_taint tn i sh = ret_taint tn i s
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  Cases_on `i.inst_opcode = SSTORE` >> Cases_on `i.inst_opcode = TSTORE` >>
  gvs[step_taint_def, adopt_reset_def, store_taint_def, imm_taint_def,
      ret_taint_def]
QED

(* The taint of a static run is that of its shadow. *)
Theorem static_shadow_taint_within:
  vs.vs_call_ctx.cc_static /\ taint_within F D C (static_shadow vs) ==>
  taint_within F D C vs
Proof
  strip_tac >> fs[taint_within_def] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      drule_all shadow_reached_taint >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `final_taint _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [final_taint_def]) >>
  drule_all shadow_reached_taint >> strip_tac >>
  mp_tac (Q.SPECL [`fuel`, `C`, `inst`, `s`, `sh`] (cj 1 static_shadow_runs)) >>
  simp[static_shadow_result_rel_def] >> strip_tac >>
  rename1 `step_inst fuel C inst sh = Halt shadow_halt` >>
  `active_inst fn inst sh` by
    (fs[active_inst_def, static_shadow_rel_normal_form, static_shadow_def] >>
     metis_tac[]) >>
  `final_taint F (static_shadow vs) C shadow_halt
      (step_taint inst sh shadow_halt T0) (ret_taint T0 inst sh)` by
    (simp[final_taint_def] >> metis_tac[]) >>
  qpat_x_assum `!h tn R. final_taint F (static_shadow vs) C h tn R ==> _`
    (drule_then strip_assume_tac) >>
  mp_tac (Q.INST [`i` |-> `inst`, `t` |-> `s_h`, `th` |-> `shadow_halt`,
                  `tn` |-> `T0`] shadow_halt_observed_taint) >>
  impl_tac >- simp[] >> strip_tac >>
  gvs[static_shadow_rel_normal_form, static_shadow_def] >> metis_tac[]
QED
