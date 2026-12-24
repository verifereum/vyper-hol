(*
 * Scratch statements around the O2 static row
 * (o2_run_venom_pipeline_static_row, o2StaticHeadlineStatements): the
 * readings of its arms at the static entries.  Every Theorem whose proof
 * is `cheat` is a statement only.
 *)
Theory o2StaticRowAssembly
Ancestors
  o2StaticShadowLift o2StaticShadowRow o2StaticStageLift staticShadowDefs
  staticAbortDefs unitMemInv e2eO2Result e2eO2StaticExit callTrace frameOutcome codegenStaticAbort
  createHaltDefs frameJointTrace frameJointTransition
  o1PassContract o1RequestContract ptrDiscipline staticShadowFrame
  staticWriteExit venomExecSemantics venomState passSimulationDefs list rich_list
  staticShadowBase staticShadowEntry staticShadowReachable frameRawProjection
  contextRawReachable contextCodegenRel venomWf jointRequestCut
  createHaltRun venomEffects venomInst venomExecProofs

(* At a non-static entry no reachable state is in a static-abort prefix. *)
Theorem mem_inv_nonstatic_static_abort_prefix:
  ~vs.vs_call_ctx.cc_static /\
  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/ M ctx fn inst s)
    C vs ==>
  mem_inv M C vs
Proof
  simp[mem_inv_raw_reachable, in_static_abort_prefix_def] >>
  metis_tac[dftGasInvOracleFrameTheory.raw_reachable_call_ctx]
QED

(* ===== The row's memory arm at the static entries ===== *)

Triviality entry_shadow_result:
  s.vs_call_ctx.cc_static ==>
  (?u. run_context fuel C s = Abort ExHalt_abort u) \/
  static_shadow_run_agree s (static_shadow s) (run_context fuel C s)
    (run_context fuel C (static_shadow s))
Proof
  strip_tac >> simp[run_context_def, run_function_def] >>
  Cases_on `C.ctx_entry` >> simp[] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> simp[] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >> simp[] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `v = s with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `sh = static_shadow s with
    <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `v.vs_call_ctx.cc_static /\ static_shadow_rel v sh /\ MEM fn C.ctx_functions` by
    (simp[Abbr `v`, Abbr `sh`, static_shadow_rel_initial, static_shadow_rel_updates] >>
     metis_tac[venomInstTheory.lookup_function_MEM]) >>
  mp_tac (Q.SPECL [`[]`, `0`, `fuel`, `C`, `fn`, `v`, `sh`]
    (cj 3 static_shadow_dichotomy)) >>
  simp[] >> strip_tac
  >- metis_tac[static_write_abort_at_def] >>
  Cases_on `run_blocks fuel C fn v` >> fs[Abbr `v`, Abbr `sh`] >> metis_tac[]
QED

Triviality entry_request_flags:
  LIST_REL (request_agree_except D) xs ys ==>
  LIST_REL (request_agree_except D)
    (rs ++ MAP (\rq. rq with cr_static := T) (DROP (LENGTH rs) xs))
    (rs ++ MAP (\rq. rq with cr_static := T) (DROP (LENGTH rs) ys))
Proof
  strip_tac >> irule LIST_REL_APPEND_suff >> conj_tac
  >- simp[EVERY2_refl, request_agree_except_refl] >>
  simp[LIST_REL_MAP1, LIST_REL_MAP2] >>
  irule LIST_REL_mono >> qexists_tac `request_agree_except D` >>
  simp[LIST_REL_DROP] >>
  simp[request_agree_except_def, extCallOracleTheory.call_request_component_equality]
QED

Triviality entry_shadow_sim:
  s.vs_call_ctx.cc_static /\ t.vs_call_ctx.cc_static /\ s.vs_requests = t.vs_requests /\
  EVERY wf_function C.ctx_functions /\ static_write_free C s /\
  static_shadow_carry C (static_shadow s) C' (static_shadow t) /\
  ctx_sim D C C' (static_shadow s) (static_shadow t) ==>
  ctx_sim D C C' s t
Proof
  simp[ctx_sim_def] >> strip_tac >> rpt strip_tac >>
  qabbrev_tac `r = run_context fuel C s` >>
  qabbrev_tac `rh = run_context fuel C (static_shadow s)` >>
  `static_shadow_run_agree s (static_shadow s) r rh` by
    metis_tac[static_write_free_shadow_run] >>
  `terminates rh` by (Cases_on `r` >> gvs[terminates_def]) >>
  `?n. dead_result_rel D rh (run_context n C' (static_shadow t))` by
    metis_tac[] >>
  qexists_tac `n` >>
  qabbrev_tac `r' = run_context n C' t` >>
  qabbrev_tac `rh' = run_context n C' (static_shadow t)` >>
  Cases_on `?u. r = Abort ExHalt_abort u`
  >- (mp_tac (Q.INST [`s` |-> `t`, `fuel` |-> `n`, `C` |-> `C'`] entry_shadow_result) >>
      fs[dead_result_rel_def] >> Cases_on `rh'` >> Cases_on `r'` >>
      gvs[dead_result_rel_def]) >>
  `~static_write_executed C (static_shadow s)` by
    metis_tac[static_shadow_identification] >>
  `~static_write_executed C' (static_shadow t)` by
    (strip_tac >> fs[static_shadow_carry_def] >>
     `?m u. run_context m C (static_shadow s) = Abort ExHalt_abort u` by
       metis_tac[] >>
     `terminates (run_context m C (static_shadow s))` by simp[terminates_def] >>
     `rh = Abort ExHalt_abort u` by
       (fs[Abbr `rh`] >> metis_tac[arithmeticTheory.LESS_EQ_CASES,
          ctorDeployRunBoundedTheory.run_context_terminates_mono]) >>
     Cases_on `r` >> gvs[]) >>
  `static_shadow_run_agree t (static_shadow t) r' rh'` by
    metis_tac[static_shadow_identification] >>
  Cases_on `r` >> Cases_on `r'` >> gvs[dead_result_rel_def, terminates_def] >>
  rename1 `run_context fuel C s = Halt u` >>
  rename1 `run_context n C' t = Halt v` >>
  rename1 `static_shadow_rel u uh` >> rename1 `static_shadow_rel v vh` >>
  `u.vs_requests = s.vs_requests ++
    MAP (\rq. rq with cr_static := T) (DROP (LENGTH s.vs_requests) uh.vs_requests)` by
    metis_tac[static_shadow_run_requests] >>
  `v.vs_requests = t.vs_requests ++
    MAP (\rq. rq with cr_static := T) (DROP (LENGTH t.vs_requests) vh.vs_requests)` by
    metis_tac[static_shadow_run_requests] >>
  gvs[static_shadow_rel_normal_form, static_shadow_def] >>
  irule entry_request_flags >> first_assum ACCEPT_TAC
QED

(* The driver's conclusion at the static entries themselves, the
   memory disjunct without the static-abort prefix; from here the static
   case is consumed as a non-static entry's.  The output's run may end at a
   static-write abort where the input's halts exceptionally. *)
Theorem o2_static_row_free_at_entry:
  vs_out.vs_call_ctx.cc_static /\ raw_variant fmp vs_in vs_out /\
  EVERY wf_function C.ctx_functions /\
  static_write_free C vs_in /\
  static_shadow_carry C (static_shadow vs_in) C' (static_shadow vs_out) /\
  ctx_sim D C C' (static_shadow vs_in) (static_shadow vs_out) /\
  (o1_lowered_inv C' (static_shadow vs_out) \/
   ((?eom. max_live_eom C' = SOME eom /\
           mem_inv (lowered_mem_fact eom) C' (static_shadow vs_out)) /\
    !fuel. terminates (run_context fuel C (static_shadow vs_in)) ==>
           ?u. run_context fuel C (static_shadow vs_in) = Abort ExHalt_abort u)) ==>
  ctx_sim D C C' vs_in vs_out /\
  (o1_lowered_inv C' vs_out \/
   ((?eom. max_live_eom C' = SOME eom /\
           mem_inv (lowered_mem_fact eom) C' vs_out) /\
    !fuel. terminates (run_context fuel C vs_in) ==>
           ?u. run_context fuel C vs_in = Abort ExHalt_abort u))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs_in.vs_call_ctx.cc_static /\ vs_in.vs_requests = vs_out.vs_requests` by
    fs[raw_variant_def, gas_variant_def, venom_state_component_equality] >>
  conj_tac >- metis_tac[entry_shadow_sim] >>
  mp_tac (Q.INST [`vs` |-> `vs_out`, `C` |-> `C'`] static_shadow_lowered_mem_inv) >>
  simp[] >> strip_tac >>
  Cases_on `o1_lowered_inv C' (static_shadow vs_out)` >- metis_tac[] >>
  fs[] >> disj2_tac >>
  rpt strip_tac >>
  `static_shadow_run_agree vs_in (static_shadow vs_in)
    (run_context fuel C vs_in) (run_context fuel C (static_shadow vs_in))` by
    metis_tac[static_write_free_shadow_run] >>
  `terminates (run_context fuel C (static_shadow vs_in))` by
    (Cases_on `run_context fuel C vs_in` >> gvs[terminates_def]) >>
  `?u. run_context fuel C (static_shadow vs_in) = Abort ExHalt_abort u` by metis_tac[] >>
  Cases_on `run_context fuel C vs_in` >> gvs[terminates_def]
QED

Triviality static_pair_prepend:
  get_instruction bb i = SOME inst /\ ~is_terminator inst.inst_opcode /\
  ~static_abort_terminal_opcode inst.inst_opcode /\
  Eff_MEMORY NOTIN write_effects inst.inst_opcode /\
  static_abort_pair bb (SUC i) j ==>
  static_abort_pair bb i j
Proof
  rewrite_tac[static_abort_pair_def] >> strip_tac >>
  `i <= j` by decide_tac >> asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >> Cases_on `k = i`
  >- (gvs[static_abort_terminal_opcode_def] >>
      rpt conj_tac >> strip_tac >> gvs[write_effects_def, all_effects_def]) >>
  `SUC i <= k` by decide_tac >> metis_tac[]
QED

Triviality create_halt_static_pair:
  !tv s. create_halt_run M fn bb stop tv s ==>
    ?j. static_abort_pair bb s.vs_inst_idx j
Proof
  measureInduct_on `LENGTH bb.bb_instructions - s.vs_inst_idx` >>
  rpt strip_tac >>
  Cases_on `get_instruction bb s.vs_inst_idx` >>
  qpat_x_assum `create_halt_run M fn bb stop tv s`
    (mp_tac o ONCE_REWRITE_RULE [create_halt_run_def]) >> simp[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by fs[get_instruction_def, AllCaseEqs()] >>
  Cases_on `static_abort_terminal_opcode inst.inst_opcode`
  >- (strip_tac >> qexists_tac `s.vs_inst_idx` >>
      fs[static_abort_pair_def, static_abort_terminal_opcode_def, get_instruction_def]) >>
  Cases_on `s.vs_inst_idx = stop`
  >- (gvs[static_abort_terminal_opcode_def, MEM] >> metis_tac[]) >>
  `!u ts. u.vs_inst_idx = SUC s.vs_inst_idx /\ create_halt_run M fn bb stop ts u ==>
      ?j. static_abort_pair bb u.vs_inst_idx j` by
    (rpt strip_tac >>
     first_x_assum (qspec_then `u.vs_inst_idx` mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspec_then `u` mp_tac) >> simp[] >>
     disch_then (qspec_then `ts` mp_tac) >> simp[]) >>
  qpat_x_assum `!m:num. _` kall_tac >>
  Cases_on `MEM inst.inst_opcode [ASSERT; ASSERT_UNREACHABLE]`
  >- (fs[MEM] >> Cases_on `block_step bb s` >>
      rename1 `block_step bb s = (res,finished)` >> Cases_on `res` >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`next_inst s`, `tv`] mp_tac) >>
      simp[next_inst_def, arithmeticTheory.ADD1] >> strip_tac >>
      qexists_tac `j` >> mp_tac (Q.INST [`i` |-> `s.vs_inst_idx`] static_pair_prepend) >>
      simp[is_terminator_def, write_effects_def, empty_effects_def, arithmeticTheory.ADD1]) >>
  `~MEM inst.inst_opcode [CREATE; CREATE2]` by
    fs[static_abort_terminal_opcode_def, MEM] >>
  fs[MEM] >>
  Cases_on `block_step bb s` >> rename1 `block_step bb s = (res,finished)` >>
  Cases_on `res` >> Cases_on `finished` >> simp[] >>
  rename1 `block_step bb s = (OK u,F)` >>
  drule_then assume_tac block_step_increments_idx >>
  drule_all halt_step_ok >> strip_tac >>
  Cases_on `Eff_MEMORY IN read_effects inst.inst_opcode /\ ~M fn inst s` >> fs[]
  >- (Cases_on `inst.inst_outputs` >> fs[] >>
      rename1 `inst.inst_outputs = out::outs` >> Cases_on `outs` >> fs[] >> strip_tac >>
      first_x_assum (qspecl_then [`update_var out 0w u`, `out INSERT tv`] mp_tac) >>
      simp[update_var_inst_idx] >> strip_tac >>
      metis_tac[static_pair_prepend, update_var_inst_idx]) >>
  strip_tac >> metis_tac[static_pair_prepend]
QED

Triviality joint_static_pair_chain:
  !es qs q.
    ALL_DISTINCT (fn_labels fn) /\ joint_chain C q es qs r /\
    (case q of JointConfig _ _ _ _ g _ t _ _ _ _ =>
       g = fn /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
       t.vs_call_ctx.cc_static /\ static_abort_pair bb t.vs_inst_idx j) ==>
    EVERY (\p. case p of JointConfig _ _ _ _ g _ t _ _ _ _ =>
       g = fn /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
       t.vs_call_ctx.cc_static /\ static_abort_pair bb t.vs_inst_idx j) (q::qs)
Proof
  Induct >> Cases_on `qs` >> simp[joint_chain_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `q` >> gvs[] >>
  drule_all joint_static_prefix_step >> strip_tac >> gvs[] >>
  rename1 `joint_chain C (JointConfig stk PG G tn fn i s oms om hs h) es rest r` >>
  first_x_assum irule >> simp[] >>
  qexists_tac `JointConfig stk PG G tn fn i s oms om hs h` >> simp[]
QED

(* Starting at the matched cut, every surviving static visit stays in the
   block at or before the first static write. *)
Theorem static_shadow_create_halt_joint_suffix:
  wf_function fn /\ s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  create_halt_exempt M fn sh /\
  joint_chain C (JointConfig stk PG G tn fn inst s oms om hs h) es qs qlast ==>
  ?bb j. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY (\q. case q of JointConfig _ _ _ _ g _ t _ _ _ _ =>
      g = fn /\ t.vs_current_bb = s.vs_current_bb /\ t.vs_call_ctx.cc_static /\
      static_abort_pair bb t.vs_inst_idx j)
      (JointConfig stk PG G tn fn inst s oms om hs h::qs)
Proof
  strip_tac >> fs[create_halt_exempt_def] >>
  `s.vs_current_bb = sh.vs_current_bb /\ s.vs_inst_idx = sh.vs_inst_idx` by
    fs[static_shadow_rel_def, static_shadow_def, venom_state_component_equality] >>
  drule create_halt_static_pair >> strip_tac >>
  rename1 `static_abort_pair bb sh.vs_inst_idx cut` >>
  qexistsl_tac [`bb`, `cut`] >> simp[] >>
  mp_tac (Q.SPECL [`es`, `qs`, `JointConfig stk PG G tn fn inst s oms om hs h`]
    (Q.INST [`r` |-> `qlast`, `j` |-> `cut`] joint_static_pair_chain)) >>
  fs[wf_function_def] >> strip_tac >>
  fs[EVERY_MEM] >> rpt strip_tac >> rename1 `MEM config qs` >>
  qpat_x_assum `!p. MEM p qs ==> _` (qspec_then `config` mp_tac) >>
  Cases_on `config` >> simp[] >> strip_tac >>
  metis_tac[lookup_block_label]
QED

Overload joint_shadow_match[local] = ``\q r.
  case (q,r) of
    (JointConfig stk _ _ _ fn i s _ _ _ _, JointConfig stk' _ _ _ g j sh _ _ _ _) =>
      fn = g /\ i = j /\ s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
      LIST_REL (\f h. f.cf_fn = h.cf_fn /\ f.cf_inst = h.cf_inst /\
                        f.cf_state.vs_call_ctx.cc_static /\
                        static_shadow_rel f.cf_state h.cf_state) stk stk'``

Triviality joint_shadow_active:
  EVERY wf_function C.ctx_functions /\
  joint_config_reachable vs C (JointConfig stk PG G tn fn i s oms om hs h) /\
  active_inst fn i s /\ active_inst fn j sh /\ static_shadow_rel s sh ==>
  i = j
Proof
  strip_tac >> drule_all joint_config_raw >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  fs[EVERY_MEM, wf_function_def] >>
  metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique, static_shadow_active_inst]
QED

Triviality joint_shadow_block:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\
  enters_block fn s t /\ enters_block fn sh th ==>
  t.vs_call_ctx.cc_static /\ static_shadow_rel t th
Proof
  strip_tac >> drule_all static_shadow_enters_block >> strip_tac >>
  fs[enters_block_def] >> gvs[]
QED

Triviality joint_shadow_update:
  static_shadow_rel s sh ==>
  s.vs_inst_idx = sh.vs_inst_idx /\ s.vs_halted = sh.vs_halted
Proof
  simp[static_shadow_rel_def, static_shadow_def, venom_state_component_equality]
QED

Triviality joint_shadow_bind_return:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ static_shadow_rel t th /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state s t)) = SOME u /\
  bind_outputs outs ret.iret_values (adopt_return_fmp ret (merge_callee_state sh th)) = SOME uh ==>
  u.vs_call_ctx.cc_static /\ static_shadow_rel u uh
Proof
  strip_tac >>
  `(adopt_return_fmp ret (merge_callee_state s t)).vs_call_ctx.cc_static` by
    (Cases_on `ret.iret_adopt_fmp` >> simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `static_shadow_rel (adopt_return_fmp ret (merge_callee_state s t))
    (adopt_return_fmp ret (merge_callee_state sh th))` by
    simp[static_shadow_rel_merge_callee, static_shadow_rel_adopt_return] >>
  drule_all static_shadow_bind_outputs >> simp[]
QED

Triviality joint_shadow_base_result:
  s.vs_call_ctx.cc_static /\ static_shadow_rel s sh /\ step_inst_base i s = r ==>
  static_shadow_result_rel r (step_inst_base i sh)
Proof
  metis_tac[static_shadow_base]
QED

Triviality joint_shadow_matched_step:
  EVERY wf_function C.ctx_functions /\ joint_shadow_match q r /\
  joint_transition C q ev q' /\ joint_transition C r eh r' /\
  joint_config_reachable vs C q' ==>
  joint_shadow_match q' r'
Proof
  Cases_on `q` >> Cases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  qpat_x_assum `joint_transition C _ ev q'` mp_tac >>
  rewrite_tac[Once joint_transition_cases] >> strip_tac >> gvs[] >>
  qpat_x_assum `joint_transition C _ eh r'` mp_tac >>
  rewrite_tac[Once joint_transition_cases] >> strip_tac >> gvs[] >>
  imp_res_tac ptrSafeRunTheory.step_inst_intret_not_invoke >>
  imp_res_tac lowerDloadPtrRuntimeSupportTheory.dload_terminator_not_invoke >>
  gvs[step_inst_non_invoke] >>
  imp_res_tac joint_shadow_base_result >> gvs[static_shadow_result_rel_def]
  >- (imp_res_tac joint_shadow_update >> gvs[static_shadow_rel_updates] >>
      metis_tac[joint_shadow_active, static_shadow_rel_updates])
  >- (drule_all joint_shadow_block >> strip_tac >>
      simp[] >> metis_tac[joint_shadow_active])
  >- (imp_res_tac static_shadow_rel_eval_operands >> gvs[] >>
      drule_all static_shadow_setup_callee >> strip_tac >> gvs[] >>
      drule_all joint_shadow_block >> strip_tac >>
      simp[] >> metis_tac[joint_shadow_active]) >>
  fs[LIST_REL_CONS1] >> gvs[] >>
  imp_res_tac joint_shadow_update >>
  drule_all joint_shadow_bind_return >> strip_tac >> gvs[static_shadow_rel_updates] >>
  metis_tac[joint_shadow_active, static_shadow_rel_updates]
QED

Triviality joint_shadow_matched_initial:
  vs.vs_call_ctx.cc_static /\ EVERY wf_function C.ctx_functions /\
  joint_initial vs C q /\ joint_initial (static_shadow vs) C r ==>
  joint_shadow_match q r
Proof
  strip_tac >>
  `joint_config_reachable vs C q` by metis_tac[joint_initial_reachable] >>
  qpat_x_assum `joint_initial vs C q` mp_tac >>
  rewrite_tac[Once joint_initial_cases] >> strip_tac >> gvs[] >>
  qpat_x_assum `joint_initial (static_shadow vs) C r` mp_tac >>
  rewrite_tac[Once joint_initial_cases] >> strip_tac >> gvs[] >>
  `static_shadow_rel
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    (static_shadow vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)` by
    simp[static_shadow_rel_updates, static_shadow_rel_initial] >>
  `(vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>).vs_call_ctx.cc_static` by
    simp[] >>
  drule_all joint_shadow_block >> strip_tac >> simp[] >>
  metis_tac[joint_shadow_active]
QED

Triviality joint_shadow_matched_index:
  !n q0 es qs q r0 fs rs r.
    vs.vs_call_ctx.cc_static /\ EVERY wf_function C.ctx_functions /\
    joint_trace vs C q0 es qs q /\ joint_trace (static_shadow vs) C r0 fs rs r /\
    n <= LENGTH es /\ n <= LENGTH fs ==>
    joint_shadow_match (EL n (q0::qs)) (EL n (r0::rs))
Proof
  Induct
  >- (rpt gen_tac >> simp[joint_trace_def] >> strip_tac >>
      mp_tac (Q.INST [`q` |-> `q0`, `r` |-> `r0`] joint_shadow_matched_initial) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `n < LENGTH es /\ n < LENGTH fs` by decide_tac >>
  first_x_assum (qspecl_then [`q0`, `es`, `qs`, `q`, `r0`, `fs`, `rs`, `r`] mp_tac) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`n` |-> `n`, `vs0` |-> `vs`, `ctx` |-> `C`]
    (SPEC_ALL joint_trace_edge_at)) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`n` |-> `n`, `vs0` |-> `static_shadow vs`, `ctx` |-> `C`,
      `q0` |-> `r0`, `es` |-> `fs`, `qs` |-> `rs`, `q` |-> `r`]
    (SPEC_ALL joint_trace_edge_at)) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`q` |-> `EL n (q0::qs)`, `r` |-> `EL n (r0::rs)`,
    `ev` |-> `EL n es`, `eh` |-> `EL n fs`,
    `q'` |-> `EL n qs`, `r'` |-> `EL n rs`] joint_shadow_matched_step) >> simp[]
QED

Triviality joint_trace_drop_chain:
  joint_trace vs C q0 es qs q /\ n <= LENGTH es ==>
  joint_chain C (EL n (q0::qs)) (DROP n es) (DROP n qs) q
Proof
  simp[joint_trace_def] >> strip_tac >>
  drule_all joint_chain_split >> strip_tac >>
  qpat_assum `joint_chain C q0 (TAKE n es) _ u`
    (mp_tac o MATCH_MP joint_chain_endpoint) >>
  simp[] >> Cases_on `n` >> simp[EL_TAKE] >> metis_tac[]
QED

Triviality joint_chain_every_end:
  !es qs q. joint_chain C q es qs r /\ EVERY P (q::qs) ==> P r
Proof
  Induct >> Cases_on `qs` >> simp[joint_chain_def] >> metis_tac[EVERY_DEF]
QED

Triviality lowered_mem_shadow:
  static_shadow_rel s sh /\ lowered_mem_fact eom C fn i sh ==>
  lowered_mem_fact eom C fn i s
Proof
  strip_tac >>
  `decode_read_at fn i s <=> decode_read_at fn i sh` by
    metis_tac[static_shadow_rel_decode] >>
  drule static_shadow_rel_memory_ranges >> disch_then (qspec_then `i` strip_assume_tac) >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def, inst_mem_ranges_def,
      in_revert_forward_def, static_shadow_rel_normal_form, static_shadow_def]
QED

(* The memory arm's third disjunct.  create_halt_exempt needs a non-static state, so
   at the static entry the shadow's exempt halt is read as the static
   abort prefix of the old memory disjunct. *)
Theorem static_shadow_joint_arm_abort_prefix:
  vs.vs_call_ctx.cc_static /\
  EVERY wf_function C.ctx_functions /\
  max_live_eom C = SOME eom /\
  joint_trace (static_shadow vs) C q0 evs qs qlast /\
  j0 <= LENGTH evs /\
  EL j0 (q0::qs) = JointConfig stk0 PG0 G0 tn0 fn0 inst0 s0 oms0 om0 hs0 h0 /\
  (!i stk PG G tn fn inst s oms om hs h.
     i < j0 /\
     EL i (q0::qs) = JointConfig stk PG G tn fn inst s oms om hs h ==>
     lowered_mem_fact eom C fn inst s /\ inst_create_size_ok inst s) /\
  ~lowered_mem_fact eom C fn0 inst0 s0 /\
  create_halt_exempt M fn0 s0 ==>
  mem_inv (\ctx fn inst s.
    in_static_abort_prefix fn s \/ lowered_mem_fact eom ctx fn inst s) C vs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  simp[mem_inv_raw_reachable] >> conj_tac
  >- (qpat_x_assum `joint_trace _ _ _ _ _ _` mp_tac >>
      simp[joint_trace_def, Once joint_initial_cases] >> metis_tac[]) >>
  rpt strip_tac >> drule raw_reachable_joint_trace >> strip_tac >>
  rename1 `joint_trace vs C r0 fs rs (JointConfig stk PG G tn fn inst s oms om hs h)` >>
  qabbrev_tac `last = JointConfig stk PG G tn fn inst s oms om hs h` >>
  `EL (LENGTH fs) (r0::rs) = last` by metis_tac[joint_trace_endpoint] >>
  Cases_on `LENGTH fs < j0`
  >- (`LENGTH fs <= LENGTH evs` by decide_tac >>
      mp_tac (Q.SPECL [`LENGTH (fs:origin_event option list)`, `r0`, `fs`, `rs`, `last`,
        `q0`, `evs`, `qs`, `qlast`]
        joint_shadow_matched_index) >>
      Cases_on `EL (LENGTH fs) (q0::qs)` >>
      simp[Abbr `last`] >> strip_tac >> gvs[] >>
      disj2_tac >> irule lowered_mem_shadow >> metis_tac[]) >>
  `j0 <= LENGTH fs` by decide_tac >>
  qpat_x_assum `EL (LENGTH fs) (r0::rs) = last` kall_tac >>
  mp_tac (Q.SPECL [`j0`, `r0`, `fs`, `rs`, `last`, `q0`, `evs`, `qs`, `qlast`]
    joint_shadow_matched_index) >>
  Cases_on `EL j0 (r0::rs)` >> simp[] >> strip_tac >> gvs[] >>
  `joint_config_reachable vs C (EL j0 (r0::rs))` by
    metis_tac[joint_trace_reachable_at] >>
  qpat_assum `EL j0 (r0::rs) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
    (fn eq => qpat_x_assum `joint_config_reachable _ _ _` (assume_tac o REWRITE_RULE[eq])) >>
  drule_all joint_config_raw >> strip_tac >>
  drule raw_reachable_members >> strip_tac >>
  `wf_function fn0` by fs[EVERY_MEM] >>
  `joint_chain C (EL j0 (r0::rs)) (DROP j0 fs) (DROP j0 rs) last` by
    metis_tac[joint_trace_drop_chain] >>
  qpat_assum `EL j0 (r0::rs) = JointConfig _ _ _ _ _ _ _ _ _ _ _`
    (fn eq => qpat_x_assum `joint_chain _ _ _ _ _` (assume_tac o REWRITE_RULE[eq])) >>
  drule_all static_shadow_create_halt_joint_suffix >> strip_tac >>
  drule_all joint_chain_every_end >>
  simp[Abbr `last`, in_static_abort_prefix_def, static_abort_at_def] >>
  metis_tac[]
QED
