Theory o2HistoryTraceBridge
Ancestors
  frameExecutionHistory o2DynRootsDefs dftGasFromListTraceDefs
  frameRawProjection frameExecutionPrefix frameInvokeReturn
  o1PassLift o2PassContract contextCodegenRel venomWf venomInst venomState
  venomExecSemantics venomExecProofs venomInstProofs dftGasFromListTraceNames
  dftGasToListReachBoundary loadElimOccurrence arithmetic finite_map list

Theorem frame_history_trace_prefix_index:
  LIST_REL (\(i,u) (e,g,j,t). g = func /\ i = j /\ u = t) h prefix /\
  k < LENGTH h ==>
  k < LENGTH (prefix ++ suffix) /\
  ?e. EL k (prefix ++ suffix) =
      (e,func,FST (EL k h),SND (EL k h))
Proof
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  simp[EL_APPEND_EQN] >>
  first_x_assum (qspec_then `k` mp_tac) >> simp[] >>
  qabbrev_tac `point = EL k h` >> qabbrev_tac `visit = EL k prefix` >>
  PairCases_on `point` >> PairCases_on `visit` >> simp[]
QED

Theorem successful_step_more_fuel[local]:
  n <= m /\ step_inst n ctx inst s = OK post ==>
  step_inst m ctx inst s = OK post
Proof
  strip_tac >>
  `step_inst m ctx inst s = step_inst n ctx inst s` by
    (irule step_inst_terminates_mono >> simp[terminates_not_error]) >>
  simp[]
QED

Theorem history_return_as_invoke[local]:
  EVERY wf_function ctx.ctx_functions /\
  frame_history vs0 ctx (f::stk) PG G tn func inst s hs h /\
  step_inst fuel ctx inst s = IntRet ret send /\
  bind_outputs f.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state f.cf_state send)) = SOME post ==>
  wf_function f.cf_fn /\ ~is_terminator f.cf_inst.inst_opcode /\
  ?n. step_inst n ctx f.cf_inst f.cf_state = OK post
Proof
  strip_tac >>
  drule frame_history_erasure >>
  disch_then (drule_then strip_assume_tac o MATCH_MP frame_reachable_prefix_stack) >>
  fs[matched_prefix_stack_def] >>
  drule_all execution_prefix_return >> strip_tac >>
  drule_all matched_run_invoke_return >> strip_tac >>
  fs[is_terminator_def] >>
  rename1 `run_blocks n ctx func entry = IntRet ret send` >>
  qexists_tac `n` >> simp[]
QED

Overload visit_matches[local] =
  ``\func (i,u) (e,g,j,t). g = func /\ i = j /\ u = t``

Overload frame_suffix_visits[local] =
  ``\ctx func bb s depth fuel.
    frame_visits []
      (trace_block [] depth fuel ctx func bb s ++
       case exec_block fuel ctx bb s of
         OK post => if post.vs_halted then []
                    else trace_blocks [] depth fuel ctx func post
       | _ => [])``

(* The current block has consumed depth units of fuel from function entry. *)
Overload trace_cursor[local] =
  ``\entry_ok ctx func inst s h.
    ?entry prefix bb depth bound.
      entry_ok entry /\ fn_entry_state func entry /\
      lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
      get_instruction bb s.vs_inst_idx = SOME inst /\
      LIST_REL (visit_matches func) h (prefix ++ [(([],depth,inst.inst_id),func,inst,s)]) /\
      !fuel. bound <= fuel ==>
        frame_visits [] (trace_function (fuel + depth) ctx func entry) =
          prefix ++ frame_suffix_visits ctx func bb s depth fuel``

Theorem frame_visits_trace_step_empty[local]:
  frame_visits path (trace_step path depth fuel ctx func inst s) = []
Proof
  simp[frame_visits_def, FILTER_EQ_NIL, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt strip_tac >>
  drule_then mp_tac (SIMP_RULE bool_ss [EVERY_MEM] (cj 1 trace_regions)) >>
  simp[frame_not_below_self]
QED

val filter_visits = [frame_visits_def, FILTER_APPEND_DISTRIB,
  REWRITE_RULE [frame_visits_def] frame_visits_trace_step_empty];

Theorem frame_suffix_next[local]:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  ~is_terminator inst.inst_opcode /\ step_inst fuel ctx inst s = OK post ==>
  frame_suffix_visits ctx func bb s depth fuel =
    (([],depth,inst.inst_id),func,inst,s)::
      frame_suffix_visits ctx func bb
        (post with vs_inst_idx := SUC s.vs_inst_idx) depth fuel
Proof
  strip_tac >>
  `exec_block fuel ctx bb s =
   exec_block fuel ctx bb (post with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Once exec_block_def] >>
  drule trace_block_visit >> strip_tac >>
  simp filter_visits
QED

Theorem frame_suffix_block[local]:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  is_terminator inst.inst_opcode /\ step_inst (SUC fuel) ctx inst s = OK post /\
  ~post.vs_halted /\
  lookup_block post.vs_current_bb func.fn_blocks = SOME bb' /\
  eval_phis post bb'.bb_instructions = OK sp ==>
  frame_suffix_visits ctx func bb s depth (SUC fuel) =
    (([],depth,inst.inst_id),func,inst,s)::
      frame_suffix_visits ctx func bb'
        (sp with vs_inst_idx := phi_prefix_length bb'.bb_instructions) (SUC depth) fuel
Proof
  strip_tac >>
  `exec_block (SUC fuel) ctx bb s = OK post` by simp[Once exec_block_def] >>
  drule trace_block_visit >> strip_tac >>
  drule_all trace_blocks_enter >> strip_tac >>
  simp filter_visits
QED

Theorem entry_trace_cursor[local]:
  wf_function func /\ entry_ok entry /\ fn_entry_state func entry /\
  enters_block func entry s /\ active_inst func inst s ==>
  trace_cursor entry_ok ctx func inst s [(inst,s)]
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  rename1 `eval_phis entry bb.bb_instructions = OK sp` >>
  `lookup_block sp.vs_current_bb func.fn_blocks = SOME bb` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  drule_all active_inst_lookup_distinct >> simp[] >> strip_tac >> gvs[] >>
  qexistsl_tac [`entry`, `1`, `0`] >> simp[] >>
  gen_tac >>
  `entry with <|vs_current_bb := entry.vs_current_bb; vs_inst_idx := 0|> = entry` by
    fs[fn_entry_state_def, venom_state_component_equality] >>
  fs[fn_entry_state_def, trace_function_def] >>
  drule_all trace_blocks_enter >> strip_tac >>
  simp[GSYM ADD1]
QED

Theorem next_trace_cursor[local]:
  wf_function func /\ trace_cursor entry_ok ctx func inst s h /\
  ~is_terminator inst.inst_opcode /\ step_inst n ctx inst s = OK post /\
  active_inst func next (post with vs_inst_idx := SUC s.vs_inst_idx) ==>
  trace_cursor entry_ok ctx func next (post with vs_inst_idx := SUC s.vs_inst_idx)
    (h ++ [(next,post with vs_inst_idx := SUC s.vs_inst_idx)])
Proof
  simp[] >> strip_tac >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  drule_all active_inst_lookup_distinct >> simp[] >> strip_tac >> gvs[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  rename1 `fn_entry_state func entry` >>
  rename1 `LIST_REL _ h (prefix ++ [(([],depth,_),func,inst,s)])` >>
  qabbrev_tac `prior = prefix ++ [(([],depth,inst.inst_id),func,inst,s)]` >>
  qexistsl_tac [`entry`, `prior`, `depth`, `bound + n`] >>
  simp[LIST_REL_APPEND_suff] >> rpt strip_tac >>
  `n <= fuel /\ bound <= fuel` by decide_tac >>
  `step_inst fuel ctx inst s = OK post` by
    (irule successful_step_more_fuel >> qexists_tac `n` >> simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [] frame_suffix_next) >> strip_tac >>
  qpat_x_assum `!fuel. _ <= fuel ==> _` (qspec_then `fuel` mp_tac) >>
  simp[Abbr `prior`]
QED

Theorem block_trace_cursor[local]:
  wf_function func /\ trace_cursor entry_ok ctx func inst s h /\
  is_terminator inst.inst_opcode /\ step_inst n ctx inst s = OK post /\
  ~post.vs_halted /\ enters_block func post t /\ active_inst func next t ==>
  trace_cursor entry_ok ctx func next t (h ++ [(next,t)])
Proof
  simp[enters_block_def] >> strip_tac >> gvs[] >>
  rename1 `eval_phis post bb'.bb_instructions = OK sp` >>
  `lookup_block sp.vs_current_bb func.fn_blocks = SOME bb'` by
    metis_tac[eval_phis_preserves_current_bb] >>
  `ALL_DISTINCT (fn_labels func)` by fs[wf_function_def] >>
  drule_all active_inst_lookup_distinct >> simp[] >> strip_tac >> gvs[] >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME inst` >>
  rename1 `fn_entry_state func entry` >>
  rename1 `LIST_REL _ h (prefix ++ [(([],depth,_),func,inst,s)])` >>
  qabbrev_tac `prior = prefix ++ [(([],depth,inst.inst_id),func,inst,s)]` >>
  qexistsl_tac [`entry`, `prior`, `SUC depth`, `bound + n`] >>
  simp[LIST_REL_APPEND_suff] >> rpt strip_tac >>
  `n <= SUC fuel /\ bound <= SUC fuel` by decide_tac >>
  `step_inst (SUC fuel) ctx inst s = OK post` by
    (irule successful_step_more_fuel >> qexists_tac `n` >> simp[]) >>
  drule_all (SIMP_RULE (srw_ss()) [] frame_suffix_block) >> strip_tac >>
  qpat_x_assum `!fuel. _ <= fuel ==> _` (qspec_then `SUC fuel` mp_tac) >>
  simp[Abbr `prior`, ADD_CLAUSES]
QED

Theorem history_current_wf[local]:
  EVERY wf_function ctx.ctx_functions /\
  frame_history vs0 ctx stk PG G tn func inst s hs h ==>
  wf_function func
Proof
  strip_tac >> drule frame_history_erasure >>
  disch_then (drule_then strip_assume_tac o MATCH_MP frame_reachable_prefix_stack) >>
  simp[]
QED

Theorem trace_cursor_stack[local]:
  !vs0 ctx stk PG G tn func inst s hs h.
    frame_history vs0 ctx stk PG G tn func inst s hs h ==>
    EVERY wf_function ctx.ctx_functions /\ vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted ==>
    trace_cursor (K T) ctx func inst s h /\
    LIST_REL (\f hf. trace_cursor (K T) ctx f.cf_fn f.cf_inst f.cf_state hf) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> strip_tac
  >- (conj_tac >| [ALL_TAC, simp[]] >> irule entry_trace_cursor >>
      conj_tac >- metis_tac[EVERY_MEM, lookup_function_MEM] >>
      simp[] >>
      qexists_tac `vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      simp[context_fn_entry_state])
  >- (drule_all history_current_wf >> strip_tac >>
      qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >>
      impl_tac >- simp[] >> disch_then (CONJUNCTS_THEN assume_tac) >>
      conj_tac >- (drule_all next_trace_cursor >> simp[]) >>
      first_assum ACCEPT_TAC)
  >- (drule_all history_current_wf >> strip_tac >>
      qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >>
      impl_tac >- simp[] >> disch_then (CONJUNCTS_THEN assume_tac) >>
      conj_tac >- (drule_all block_trace_cursor >> simp[]) >>
      first_assum ACCEPT_TAC)
  >- (qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >>
      impl_tac >- simp[] >> disch_then (CONJUNCTS_THEN assume_tac) >>
      conj_tac
      >- (irule entry_trace_cursor >>
          conj_tac >- metis_tac[EVERY_MEM, lookup_function_MEM] >>
          simp[] >> qexists_tac `cs` >> simp[] >>
          metis_tac[setup_callee_fn_entry_state]) >>
      PURE_REWRITE_TAC[LIST_REL_def] >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >>
      PURE_REWRITE_TAC[ptrDisciplineTheory.call_frame_accfupds, combinTheory.K_THM] >>
      conj_tac
      >- (qpat_x_assum `trace_cursor (K T) ctx func inst s h` mp_tac >> simp[]) >>
      qpat_x_assum `LIST_REL _ stk hs` mp_tac >> simp[]) >>
  drule_all history_return_as_invoke >> strip_tac >>
  qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >>
  impl_tac >- simp[] >>
  disch_then (CONJUNCTS_THEN2 (K ALL_TAC) (mp_tac o PURE_REWRITE_RULE [LIST_REL_def])) >>
  disch_then (CONJUNCTS_THEN2
    (assume_tac o CONV_RULE (RATOR_CONV BETA_CONV THENC BETA_CONV)) assume_tac) >>
  conj_tac >- (drule_all next_trace_cursor >> simp[]) >>
  first_assum ACCEPT_TAC
QED

Theorem trace_cursor_prefix[local]:
  trace_cursor entry_ok ctx func inst s h ==>
  ?fuel s0 prefix suffix.
    entry_ok s0 /\ fn_entry_state func s0 /\
    frame_visits [] (trace_function fuel ctx func s0) = prefix ++ suffix /\
    LIST_REL (visit_matches func) h prefix
Proof
  simp[] >> strip_tac >>
  rename1 `LIST_REL _ h (prior ++ [(([],depth,_),func,inst,s)])` >>
  rename1 `fn_entry_state func entry` >>
  drule trace_block_visit >> strip_tac >>
  qexistsl_tac [`bound + depth`, `entry`,
    `prior ++ [(([],depth,inst.inst_id),func,inst,s)]`] >>
  qpat_x_assum `!fuel. _ <= fuel ==> _` (qspec_then `bound` mp_tac) >>
  simp filter_visits
QED

Theorem frame_history_trace_prefix:
  !vs0 ctx stk PG G tn func inst s hs h.
    frame_history vs0 ctx stk PG G tn func inst s hs h ==>
    o1_ctx_shape_at ShapeO2 ctx /\ vs0.vs_vars = FEMPTY /\ ~vs0.vs_halted ==>
    ?fuel s0 prefix suffix.
      fn_entry_state func s0 /\
      frame_visits [] (trace_function fuel ctx func s0) = prefix ++ suffix /\
      LIST_REL (visit_matches func) h prefix
Proof
  rpt strip_tac >>
  `EVERY wf_function ctx.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all trace_cursor_stack >>
  disch_then (ACCEPT_TAC o SIMP_RULE (srw_ss()) [] o MATCH_MP trace_cursor_prefix o CONJUNCT1)
QED

(* PHI entries determine the state of the next instruction visit. *)
Definition le_occ_visits_def:
  le_occ_visits [] = [] /\
  le_occ_visits (StepOcc bb n fuel u v :: es) =
    (EL n bb.bb_instructions,u) :: le_occ_visits es /\
  le_occ_visits (PhiOcc bb u v :: es) = le_occ_visits es
End

Theorem le_occ_visits_append:
  !es tail. le_occ_visits (es ++ tail) = le_occ_visits es ++ le_occ_visits tail
Proof
  Induct >> simp[le_occ_visits_def] >> Cases_on `h` >> simp[le_occ_visits_def]
QED

Theorem le_occ_visits_at:
  !h k. k < LENGTH (le_occ_visits h) ==>
  ?pre bb n fuel u v tail.
    h = pre ++ StepOcc bb n fuel u v :: tail /\
    LENGTH (le_occ_visits pre) = k /\
    EL k (le_occ_visits h) = (EL n bb.bb_instructions,u)
Proof
  Induct >- simp[le_occ_visits_def] >>
  qx_gen_tac `q` >>
  namedCases_on `q` ["bb n fuel u v", "bb u v"] >>
  simp[le_occ_visits_def] >> rpt gen_tac >> strip_tac
  >- (Cases_on `k`
      >- (qexistsl [`[]`, `bb`, `n`, `fuel`, `u`, `v`, `h`] >>
          simp[le_occ_visits_def]) >>
      fs[] >> first_x_assum drule >> strip_tac >>
      qexists_tac `StepOcc bb n fuel u v :: pre` >>
      simp[le_occ_visits_def] >> metis_tac[]) >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `PhiOcc bb u v :: pre` >> simp[le_occ_visits_def] >> metis_tac[]
QED

Triviality le_occ_prefix_trace_cursor:
  !C fn s0 es i s. le_occ_prefix C fn s0 es i s ==>
    wf_function fn /\ fn_entry_state fn s0 ==>
    trace_cursor ($= s0) C fn i s (le_occ_visits es ++ [(i,s)])
Proof
  ho_match_mp_tac le_occ_prefix_strongind >> rpt conj_tac >> rpt gen_tac >> strip_tac >>
  strip_tac
  >- (PURE_REWRITE_TAC[le_occ_visits_def, APPEND] >>
      match_mp_tac (Q.INST [`entry_ok` |-> `$= s0`, `entry` |-> `s0`]
        entry_trace_cursor) >> simp[enters_block_def] >> metis_tac[])
  >> (qpat_x_assum `wf_function fn /\ fn_entry_state fn s0 ==> _` mp_tac >>
      impl_tac >- simp[] >> disch_then assume_tac)
  >- (drule_all (Q.INST [`entry_ok` |-> `$= s0`] next_trace_cursor) >>
      simp[le_occ_visits_append, le_occ_visits_def, APPEND_ASSOC]) >>
  `enters_block fn u (p with vs_inst_idx := phi_prefix_length next.bb_instructions)` by
    (simp[enters_block_def] >> metis_tac[]) >>
  drule_all (Q.INST [`entry_ok` |-> `$= s0`] block_trace_cursor) >>
  simp[le_occ_visits_append, le_occ_visits_def, APPEND_ASSOC]
QED

Theorem le_occ_prefix_trace_visits:
  le_occ_prefix C fn s0 es i s /\ wf_function fn /\ fn_entry_state fn s0 ==>
  ?fuel prefix suffix.
    frame_visits [] (trace_function fuel C fn s0) = prefix ++ suffix /\
    LIST_REL (visit_matches fn) (le_occ_visits es ++ [(i,s)]) prefix
Proof
  strip_tac >> drule_all le_occ_prefix_trace_cursor >>
  disch_then (mp_tac o MATCH_MP trace_cursor_prefix) >> simp[]
QED

Theorem frame_reach_trace_function_visit:
  wf_function f /\ fn_entry_state f s0 /\ frame_reach X f s0 i s ==>
  ?fuel j e. j < LENGTH (frame_visits [] (trace_function fuel X f s0)) /\
    EL j (frame_visits [] (trace_function fuel X f s0)) = (e,f,i,s)
Proof
  strip_tac >> drule_all le_occ_prefix_annotate >>
  disch_then (qx_choose_then `es` assume_tac) >>
  drule_all le_occ_prefix_trace_visits >>
  disch_then (qx_choosel_then [`fuel`, `pre`, `rest`] strip_assume_tac) >>
  `LENGTH (le_occ_visits es) < LENGTH (le_occ_visits es ++ [(i,s)])` by simp[] >>
  drule_all frame_history_trace_prefix_index >>
  disch_then (qspec_then `rest` strip_assume_tac) >>
  qexistsl_tac [`fuel`, `LENGTH (le_occ_visits es)`] >>
  fs[EL_APPEND_EQN]
QED
