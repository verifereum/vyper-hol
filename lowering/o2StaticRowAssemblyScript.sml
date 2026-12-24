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
  cheat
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
  cheat
QED
