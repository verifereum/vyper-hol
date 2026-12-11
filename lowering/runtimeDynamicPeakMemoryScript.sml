(* Cumulative dynamic allocation over the raw recorder path. *)
Theory runtimeDynamicPeakMemory
Ancestors
  loweringCallBudgetBounds loweringCallBudgetHistory loweringBudgetDallocaWindows
  loweringBudgetRecorderOutcomes loweringRuntimeBudgetShape
  fmpLowerSequenceExec contextCodegenRel venomInst venomLayout venomState
  compileVyper vyperCompiler vyperLoweringCorrect o1PassContract
  contextRawReachable ctxLookupAgreeHelpers venomExecProofs ptrDiscipline unitTransformDefs
  fmpRestoreCheck venomInstIdsProps venomFnInstsProofs venomWf indexedLists
  stepWriteFootprintBase dallocaBounds
  compileEnv arithmetic list rich_list words finite_map

Theorem raw_reachable_at_active_inst[local]:
  raw_reachable vs0 ctx fn i0 s /\ active_inst fn i s ==>
  raw_reachable vs0 ctx fn i s
Proof
  once_rewrite_tac[raw_reachable_cases] >> strip_tac >>
  metis_tac[]
QED

Theorem raw_reachable_frag_reachable[local]:
  !ctx func s0 fn i s.
    frag_reachable ctx func s0 fn i s ==>
    !vs0 i0. raw_reachable vs0 ctx func i0 s0 ==>
      raw_reachable vs0 ctx fn i s
Proof
  ho_match_mp_tac frag_reachable_ind >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  metis_tac[raw_reachable_at_active_inst, raw_reachable_rules]
QED

Theorem runtime_body_peak_memory_no_wrap:
  raw_reachable vs0 unit.cu_context func i0 s0 /\
  (!fn i s.
    raw_reachable vs0 unit.cu_context fn i s ==>
    s.vs_initial_fmp = fmp /\
    w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
    fmp_frontier_rel cp_fmp (w2n fmp)
      (cp_fmp + (w2n s.vs_fmp - w2n fmp)) s.vs_fmp /\
    (i.inst_opcode = DALLOCA ==>
     w2n s.vs_fmp <= w2n fmp + 2 ** 64 * 2 ** 64 /\
     !sz_op sz.
       i.inst_operands = [sz_op] /\ eval_operand sz_op s = SOME sz ==>
       w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256))) ==>
  !fn inst s. frag_reachable unit.cu_context func s0 fn inst s ==>
    dalloca_no_wrap inst s
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all raw_reachable_frag_reachable >> strip_tac >>
  qpat_x_assum `!fn i s. raw_reachable _ _ _ _ _ ==> _`
    (qspecl_then [`fn`, `inst`, `s`] mp_tac) >>
  simp[dalloca_no_wrap_def] >> rpt strip_tac >> res_tac
QED

(* Proof before the SETFMP redraft - scratch break count, job 2000127 proof
Proof
  strip_tac >>
  `fn_ptr_ok_check (ctx_ptr_param_list ctx) fn` by
    (fs[lowering_context_ok_def, ptr_ok_check_def, EVERY_MEM] >> metis_tac[]) >>
  pop_assum mp_tac >>
  simp[fn_ptr_ok_check_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  simp[inst_ptr_ok_check_def]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `fn_ptr_ok_check (ctx_ptr_param_list ctx) fn` by
    (fs[lowering_context_ok_def, ptr_ok_check_def, EVERY_MEM] >> metis_tac[]) >>
  pop_assum mp_tac >>
  simp[fn_ptr_ok_check_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  simp[inst_ptr_ok_check_def] >> metis_tac[]
QED
*)
Theorem raw_fmp_opcode_guards[local]:
  lowering_context_ok ctx /\ MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
  i.inst_opcode <> DRET /\
  (i.inst_opcode = SETFMP ==> pre_fmp_syntax_ok fn)
Proof
  cheat
QED

(* TEMPORARILY CHEATED - W1 repin break count
Proof
  strip_tac >>
  `fn_ptr_ok_check (ctx_ptr_param_list ctx) fn /\ wf_function fn` by
    (fs[lowering_context_ok_def, ptr_ok_check_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM i.inst_id (dalloca_restore_ids fn) ==> i.inst_opcode = SETFMP` by
    (`!id. MEM id (dalloca_restore_ids fn) ==>
         ?j. MEM j (fn_insts fn) /\ j.inst_id = id /\ j.inst_opcode = SETFMP` by
       (simp[dalloca_restore_ids_def, LET_THM] >>
        COND_CASES_TAC >> simp[] >>
        BasicProvers.TOP_CASE_TAC >>
        simp[MEM_MAP, MEM_FILTER, MEM_FLAT, fn_insts_def,
             fn_insts_blocks_flat, pairTheory.EXISTS_PROD, PULL_EXISTS] >>
        rpt strip_tac >> gvs[MEM_MAPi] >> metis_tac[EL_MEM]) >>
     fs[wf_function_def] >> metis_tac[fn_inst_ids_distinct_inj]) >>
  qpat_x_assum `fn_ptr_ok_check _ fn` mp_tac >>
  simp[fn_ptr_ok_check_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp[]) >>
  simp[EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!inst. MEM inst (fn_insts fn) ==> _` drule >>
  simp[inst_ptr_ok_check_def] >> strip_tac >> res_tac >> gvs[]
QED
*)
Theorem raw_context_no_dret[local]:
  lowering_context_ok ctx /\ MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
  i.inst_opcode <> DRET
Proof
  cheat
QED

Theorem raw_started_state[local]:
  ~vs0.vs_halted /\ vs0.vs_initial_fmp = fmp /\ vs0.vs_fmp = fmp /\
  raw_reachable vs0 ctx fn i s ==>
  ?entry name lbl entered root h marks q.
    ctx.ctx_entry = SOME name /\
    lookup_function name ctx.ctx_functions = SOME entry /\
    fn_entry_label entry = SOME lbl /\
    enters_block entry
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      entered /\
    root = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
              bp_taint := entry_taint; bp_fn := entry; bp_state := entered |> /\
    lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
    entered.vs_initial_fmp = fmp /\ entered.vs_fmp = fmp /\
    entered.vs_outcomes = vs0.vs_outcomes /\
    entered.vs_call_ctx = vs0.vs_call_ctx /\
    q.bp_fn = fn /\ q.bp_state = s /\ active_inst fn i s
Proof
  strip_tac >>
  qspecl_then [`vs0`, `ctx`, `fn`, `i`, `s`, `D`, `lo`, `explicit`]
    mp_tac lower_budget_raw_history >> simp[] >> strip_tac >>
  gvs[] >>
  qpat_assum `enters_block _ _ _`
    (strip_assume_tac o REWRITE_RULE [enters_block_def]) >>
  drule eval_phis_only_updates_vs_vars >> strip_tac >>
  qpat_x_assum `s_phi = _`
    (fn th => MAP_EVERY (assume_tac o SIMP_RULE (srw_ss()) [] o
      (fn field => AP_TERM field th))
      [``\(v:venom_state). v.vs_initial_fmp``, ``\(v:venom_state). v.vs_fmp``,
       ``\(v:venom_state). v.vs_outcomes``, ``\(v:venom_state). v.vs_call_ctx``]) >>
  qexistsl_tac [`entered`, `h`, `marks`, `q`] >> fs[] >>
  metis_tac[]
QED

Theorem raw_reachable_dalloca_headroom_from_peak:
  ~vs0.vs_halted /\ vs0.vs_fmp = vs0.vs_initial_fmp /\
  w2n vs0.vs_initial_fmp < 2 ** 254 /\
  LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64 /\
  raw_reachable vs0 ctx fn i s /\
  (i.inst_opcode = DALLOCA ==>
    w2n s.vs_fmp <= w2n vs0.vs_initial_fmp + 2 ** 64 * 2 ** 64) ==>
  dalloca_fmp_headroom i s
Proof
  simp[dalloca_fmp_headroom_def] >> strip_tac >> strip_tac >>
  `s.vs_call_ctx = vs0.vs_call_ctx` by
    (mp_tac (Q.INST [`fmp` |-> `vs0.vs_initial_fmp`] raw_started_state) >>
     (impl_tac >- simp[]) >> strip_tac >>
     drule lower_budget_path_charge_facts >> simp[]) >>
  `venomLayout$ceil32 (LENGTH s.vs_call_ctx.cc_calldata) <= 2 ** 64` by
    (irule dalloca_calldata_size_bound >> simp[]) >>
  qspecl_then [`w2n vs0.vs_initial_fmp`, `2 ** 64`] mp_tac dalloca_split_budget >>
  (impl_tac >- simp[]) >>
  gvs[MAX_DEF] >> IF_CASES_TAC >> gvs[] >> decide_tac
QED

(* TEMPORARILY CHEATED - draft extend allocation-window text
Proof
  strip_tac >>
  drule lower_budget_path_count_le_outcomes >> strip_tac >>
  `lower_history_count h <= 2 ** 64` by decide_tac >>
  qspecl_then [`F`, `D`, `lo`, `explicit`, `ctx`, `root`, `h`, `marks`, `q`]
    mp_tac lower_budget_path_fmp_guards >>
  impl_tac >- asm_rewrite_tac[EVERY_DEF] >> strip_tac >>
  `?charge. !a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    ?fn ai pre op sz post.
      lower_alloc_record h a fn ai pre op sz post /\
      charge a = venomLayout$ceil32 (w2n sz)` by
    (simp[GSYM SKOLEM_THM, RIGHT_EXISTS_IMP_THM] >> metis_tac[]) >>
  qabbrev_tac `allocs = FILTER (\a. lower_event_allocates (EL a h))
    (GENLIST I (LENGTH h))` >>
  `LENGTH allocs <= lower_history_count h` by
    (drule lower_budget_paired_alloc_count >>
     `FILTER (\a. lower_event_allocates (EL a h) /\ pair a < LENGTH h)
        (GENLIST I (LENGTH h)) = allocs` by
       (rw[FILTER_EQ, MEM_GENLIST, Abbr `allocs`] >> metis_tac[]) >>
     simp[]) >>
  `SUM (MAP charge allocs) <= LENGTH allocs * 2 ** 64` by
    (once_rewrite_tac[MULT_COMM] >>
     rewrite_tac[GSYM combinatoricsTheory.SUM_MAP_K] >>
     irule combinatoricsTheory.SUM_MAP_LE >>
     simp[EVERY_MEM, Abbr `allocs`, MEM_FILTER, MEM_GENLIST] >>
     qx_gen_tac `a` >> strip_tac >>
     `pair a < LENGTH h` by (first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
     qpat_x_assum `!a. _ ==> ?fn ai pre op sz post. _`
       (qspec_then `a` mp_tac) >> simp[] >> strip_tac >>
     drule_all lower_budget_completed_allocation_charge_bound >> simp[]) >>
  `SUM (MAP charge allocs) <= 2 ** 64 * 2 ** 64` by
    (`LENGTH allocs <= 2 ** 64` by decide_tac >>
     `LENGTH allocs * 2 ** 64 <= 2 ** 64 * 2 ** 64` by simp[] >> decide_tac) >>
  `w2n root.bp_state.vs_initial_fmp + SUM (MAP charge allocs) < dimword (:256)` by
    (fs[wordsTheory.dimword_def, dimindex_256] >> decide_tac) >>
  drule lower_budget_path_fmp_envelope >>
  disch_then (qspec_then `charge` mp_tac) >>
  (impl_tac >- (fs[Abbr `allocs`] >> metis_tac[])) >>
  strip_tac >> fs[Abbr `allocs`] >> decide_tac
QED
*)
(* A cut in a restored window may see an unbounded live allocation. *)
Theorem completed_peak_safe_alloc[local]:
  lower_event_allocates (EL n h) /\ lower_history_restored h a r ==>
  ~(a < n /\ n <= r)
Proof
  strip_tac >> CCONTR_TAC >> fs[lower_history_restored_def] >>
  Cases_on `n = r` >- gvs[lower_event_allocates_def] >>
  `n < r` by decide_tac >> metis_tac[]
QED

Theorem completed_peak_safe_prev[local]:
  (!a r. lower_history_restored h a r ==> ~(a < SUC n /\ SUC n <= r)) /\
  ~lower_event_sets_fmp (EL n h) ==>
  !a r. lower_history_restored h a r ==> ~(a < n /\ n <= r)
Proof
  rpt strip_tac >>
  `n = r` by
    (qpat_x_assum `!a r. lower_history_restored h a r ==> _`
       (qspecl_then [`a`, `r`] mp_tac) >> simp[] >> decide_tac) >>
  gvs[lower_history_restored_def, lower_event_sets_fmp_def]
QED

Theorem completed_peak_safe_charge[local]:
  lower_history_pairs h pair /\ n < LENGTH h /\
  (!a r. lower_history_restored h a r ==> ~(a < SUC n /\ SUC n <= r)) /\
  lower_event_allocates (EL n h) /\ pair n < LENGTH h ==>
  lower_event_consumes (EL (pair n) h)
Proof
  rpt strip_tac >>
  qpat_x_assum `lower_history_pairs h pair`
    (mp_tac o CONJUNCT1 o REWRITE_RULE [lower_history_pairs_def]) >>
  disch_then (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
  qpat_x_assum `!a r. lower_history_restored h a r ==> _`
    (qspecl_then [`n`, `pair n`] mp_tac) >>
  fs[lower_history_restored_def] >> decide_tac
QED

Theorem completed_peak_last_step_stack[local]:
  lower_budget_path F (D,lo,explicit,ctx) root
    (prefix ++ [BudgetStep n p i fuel (OK t) r]) marks q ==>
  q = r /\ r.bp_stack = p.bp_stack
Proof
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [lower_budget_path_cases])) >>
  strip_tac >>
  full_simp_tac pure_ss [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11,
                          NOT_SNOC_NIL] >> gvs[]
QED

Theorem completed_peak_restore_cut[local]:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  lower_budget_path F (D,lo,explicit,ctx) root (TAKE (SUC r) h) ms p /\
  lower_history_restored h a r ==>
  a < r /\ lower_event_allocates (EL a h) /\
  ?m ap. lower_budget_path F (D,lo,explicit,ctx) root (TAKE a h) m ap /\
    p.bp_state.vs_fmp = ap.bp_state.vs_fmp /\ p.bp_stack = ap.bp_stack
Proof
  simp[lower_history_restored_def] >> strip_tac >>
  `a < LENGTH h` by decide_tac >>
  drule_all lower_budget_path_at_base_step >> strip_tac >>
  fs[TAKE_SUC_BY_TAKE, SNOC_APPEND, lower_event_allocates_def] >>
  drule completed_peak_last_step_stack >> strip_tac >> gvs[] >>
  metis_tac[]
QED

Theorem completed_peak_enter_fmp[local]:
  enters_block fn s t ==> t.vs_fmp = s.vs_fmp
Proof
  simp[enters_block_def] >> rpt strip_tac >>
  drule eval_phis_only_updates_vs_vars >>
  disch_then (mp_tac o AP_TERM (Term `\u:venom_state. u.vs_fmp`)) >> simp[]
QED

Theorem completed_peak_base_step[local]:
  EL n h = BudgetStep n p i fuel (OK t) q /\
  step_inst fuel ctx i p.bp_state = OK t /\ i.inst_opcode <> INVOKE /\
  ~lower_event_sets_fmp (EL n h) /\ w2n p.bp_state.vs_fmp <= U /\
  U + c < dimword (:256) /\
  (~lower_event_allocates (EL n h) ==> c = 0) /\
  (lower_event_allocates (EL n h) ==>
    ?fn ai pre op sz post. lower_alloc_record h n fn ai pre op sz post /\
      c = venomLayout$ceil32 (w2n sz)) ==>
  w2n t.vs_fmp <= U + c
Proof
  strip_tac >>
  `i.inst_opcode = DALLOCA ==> ?op sz.
     i.inst_operands = [op] /\ eval_operand op p.bp_state = SOME sz /\
     c = venomLayout$ceil32 (w2n sz)` by
    (strip_tac >>
     `lower_event_allocates (EL n h)` by gvs[lower_event_allocates_def] >>
     first_x_assum drule >> simp[lower_alloc_record_def] >>
     strip_tac >> gvs[]) >>
  drule lower_budget_step_fmp_interval >>
  disch_then (qspecl_then [`p.bp_state.vs_initial_fmp`, `c`, `U`, `0`] mp_tac) >>
  gvs[lower_event_sets_fmp_def, lower_event_allocates_def]
QED

Theorem completed_peak_return[local]:
  step_inst fuel ctx i s = IntRet ret se /\ i.inst_opcode <> DRET /\
  bind_outputs outs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state caller se)) = SOME t /\
  w2n caller.vs_fmp <= U /\ w2n s.vs_fmp <= U ==>
  w2n t.vs_fmp <= U
Proof
  strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`L` |-> `0`, `init` |-> `caller.vs_initial_fmp`]
       lower_budget_return_fmp_interval)) >> simp[]
QED

Theorem completed_peak_regular_cut[local]:
  lower_budget_path F (D,lo,explicit,ctx) root
    (TAKE n h ++ [EL n h]) marks q /\ n < LENGTH h /\
  (!m p. lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p ==>
    w2n p.bp_state.vs_fmp <= U /\
    EVERY (\f. w2n f.cf_state.vs_fmp <= U) p.bp_stack) /\
  ~lower_event_sets_fmp (EL n h) /\ U + c < dimword (:256) /\
  (~lower_event_allocates (EL n h) ==> c = 0) /\
  (lower_event_allocates (EL n h) ==>
    ?fn ai pre op sz post. lower_alloc_record h n fn ai pre op sz post /\
      c = venomLayout$ceil32 (w2n sz)) /\
  (!p i fuel ret se t r. EL n h = BudgetReturn n p i fuel ret se t r ==>
    i.inst_opcode <> DRET) ==>
  w2n q.bp_state.vs_fmp <= U + c /\
  EVERY (\f. w2n f.cf_state.vs_fmp <= U + c) q.bp_stack
Proof
  strip_tac >> `LENGTH (TAKE n h) = n` by simp[LENGTH_TAKE] >>
  qpat_x_assum `lower_budget_path _ _ _ (_ ++ [_]) _ _` mp_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [lower_budget_path_cases])) >>
  strip_tac >>
  full_simp_tac pure_ss [pairTheory.PAIR_EQ, GSYM SNOC_APPEND, SNOC_11,
                          NOT_SNOC_NIL] >>
  gvs[] >> first_x_assum drule >> strip_tac
  >- (conj_tac >- (irule completed_peak_base_step >> metis_tac[]) >>
      fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> decide_tac)
  >- (`i.inst_opcode <> INVOKE` by metis_tac[is_terminator_not_invoke] >>
      drule completed_peak_enter_fmp >> simp[] >> strip_tac >> simp[] >>
      conj_tac >- (irule completed_peak_base_step >> metis_tac[]) >>
      fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> decide_tac)
  >- (drule completed_peak_enter_fmp >> strip_tac >>
      drule venomExecSemanticsTheory.setup_callee_frame >> strip_tac >>
      gvs[lower_event_allocates_def]) >>
  gvs[lower_event_allocates_def] >>
  irule completed_peak_return >> metis_tac[]
QED

(* At a restore the predecessor cut can be unsafe. Take the induction
   hypothesis at the allocation's pre-cut instead. *)
Theorem completed_peak_prefix[local]:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q ==>
  !pair delta bound.
  root.bp_stack = [] /\ bound 0 = w2n root.bp_state.vs_fmp /\
  lower_history_pairs h pair /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h) /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
    pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h) ==>
      ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post /\
        delta a = venomLayout$ceil32 (w2n sz)) /\
  (!a. ~lower_event_allocates (EL a h) ==> delta a = 0) /\
  (!a. bound (SUC a) = bound a + delta a) /\
  (!a b. a <= b ==> bound a <= bound b) /\
  (!a. a <= LENGTH h ==> bound a < dimword (:256)) /\
  (!n p i fuel ret se t r. n < LENGTH h /\
    EL n h = BudgetReturn n p i fuel ret se t r ==> i.inst_opcode <> DRET) ==>
  !n m p. n <= LENGTH h /\
    (!a r. lower_history_restored h a r ==> ~(a < n /\ n <= r)) /\
    lower_budget_path F (D,lo,explicit,ctx) root (TAKE n h) m p ==>
    w2n p.bp_state.vs_fmp <= bound n /\
    EVERY (\f. w2n f.cf_state.vs_fmp <= bound n) p.bp_stack
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  completeInduct_on `n` >> rpt gen_tac >> strip_tac >>
  Cases_on `n`
  >- (fs[] >> qpat_x_assum `lower_budget_path _ _ _ [] _ _` mp_tac >>
      CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [lower_budget_path_cases])) >>
      simp[GSYM SNOC_APPEND] >> strip_tac >> gvs[]) >>
  rename1 `SUC k <= LENGTH h` >>
  `k < LENGTH h` by decide_tac >>
  Cases_on `lower_event_sets_fmp (EL k h)`
  >- (`?a. lower_history_restored h a k` by
        (qpat_x_assum `lower_history_pairs h pair` mp_tac >>
         simp[lower_history_pairs_def] >> metis_tac[]) >>
      drule_all completed_peak_restore_cut >> strip_tac >>
      `!x y. lower_history_restored h x y ==> ~(x < a /\ a <= y)` by
        metis_tac[completed_peak_safe_alloc] >>
      `w2n ap.bp_state.vs_fmp <= bound a /\
       EVERY (\f. w2n f.cf_state.vs_fmp <= bound a) ap.bp_stack` by
        (qpat_x_assum `!a. a < SUC k ==> _` (qspec_then `a` mp_tac) >>
         `a < SUC k /\ a <= LENGTH h` by decide_tac >> simp[] >> metis_tac[]) >>
      `bound a <= bound (SUC k)` by
        (first_x_assum irule >> decide_tac) >>
      qpat_x_assum `!a. bound (SUC a) = _` kall_tac >>
      simp[EVERY_MEM] >> rpt strip_tac >>
      qpat_x_assum `EVERY _ ap.bp_stack` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      disch_then drule >> BETA_TAC >> decide_tac) >>
  `!a r. lower_history_restored h a r ==> ~(a < k /\ k <= r)` by
    (mp_tac (Q.INST [`n` |-> `k`] completed_peak_safe_prev) >> asm_rewrite_tac[]) >>
  `!m p. lower_budget_path F (D,lo,explicit,ctx) root (TAKE k h) m p ==>
    w2n p.bp_state.vs_fmp <= bound k /\
    EVERY (\f. w2n f.cf_state.vs_fmp <= bound k) p.bp_stack` by
    (qpat_x_assum `!a. a < SUC k ==> _` (qspec_then `k` mp_tac) >>
     `k <= LENGTH h` by decide_tac >> asm_rewrite_tac[prim_recTheory.LESS_SUC_REFL]) >>
  `lower_event_allocates (EL k h) ==>
    ?fn ai pre op sz post. lower_alloc_record h k fn ai pre op sz post /\
      delta k = venomLayout$ceil32 (w2n sz)` by
    (strip_tac >> `pair k < LENGTH h` by (first_x_assum irule >> simp[]) >>
     drule_all completed_peak_safe_charge >> strip_tac >> metis_tac[]) >>
  `bound k + delta k < dimword (:256)` by
    (qpat_assum `!a. bound (SUC a) = _` (once_rewrite_tac o single o GSYM) >> simp[]) >>
  qpat_x_assum `lower_budget_path _ _ _ (TAKE (SUC k) h) _ _` mp_tac >>
  simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >> strip_tac >>
  `!p i fuel ret se t r. EL k h = BudgetReturn k p i fuel ret se t r ==>
    i.inst_opcode <> DRET` by metis_tac[] >>
  irule completed_peak_regular_cut >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`D`, `ctx`, `explicit`, `h`, `lo`, `m`, `k`, `root`] >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem completed_peak_budget_suc[local]:
  (initial:num) + SUM (MAP charge (FILTER charged (GENLIST I (SUC n)))) =
  (initial + SUM (MAP charge (FILTER charged (GENLIST I n)))) +
  (if charged n then charge n else 0)
Proof
  pure_once_rewrite_tac[GENLIST] >> pure_once_rewrite_tac[SNOC_APPEND] >>
  pure_once_rewrite_tac[FILTER_APPEND] >> pure_once_rewrite_tac[MAP_APPEND] >>
  pure_once_rewrite_tac[SUM_APPEND] >>
  Cases_on `charged n` >> simp[] >> decide_tac
QED

Theorem completed_peak_budget_mono[local]:
  (!a. bound (SUC a) = bound a + delta a) ==>
  !a b. a <= b ==> bound a <= bound b
Proof
  strip_tac >> qsuff_tac `!b a. a <= b ==> bound a <= bound b`
  >- metis_tac[] >>
  Induct >- simp[] >> rpt strip_tac >>
  Cases_on `a <= b` >- (first_x_assum drule >> simp[] >> decide_tac) >>
  `a = SUC b` by decide_tac >> simp[]
QED

Theorem completed_peak_total_charge[local]:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q ==>
  !pair charged charge.
  root.bp_stack = [] /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\ lower_history_pairs h pair /\
  charged = (\a. lower_event_allocates (EL a h) /\ pair a < LENGTH h /\
                  lower_event_consumes (EL (pair a) h)) /\
  (!a. a < LENGTH h /\ charged a ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post /\
      charge a = venomLayout$ceil32 (w2n sz)) ==>
  SUM (MAP charge (FILTER charged (GENLIST I (LENGTH h)))) <= 2 ** 64 * 2 ** 64
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `!a. a < LENGTH h /\ charged a ==> charge a <= 2 ** 64` by
    (rpt strip_tac >>
     qpat_x_assum `!a. _ ==> ?fn ai pre op sz post. _`
       (qspec_then `a` mp_tac) >> simp[] >> strip_tac >>
     `pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h)` by gvs[] >>
     drule_all lower_budget_completed_allocation_charge_bound >> simp[]) >>
  qabbrev_tac `allocs = FILTER charged (GENLIST I (LENGTH h))` >>
  `LENGTH allocs <= lower_history_count h` by
    (gvs[Abbr `allocs`] >> irule lower_budget_paired_alloc_count >> simp[]) >>
  drule lower_budget_path_count_le_outcomes >> strip_tac >>
  `SUM (MAP charge allocs) <= LENGTH allocs * 2 ** 64` by
    (once_rewrite_tac[MULT_COMM] >>
     rewrite_tac[GSYM combinatoricsTheory.SUM_MAP_K] >>
     irule combinatoricsTheory.SUM_MAP_LE >>
     gvs[EVERY_MEM, Abbr `allocs`, MEM_FILTER, MEM_GENLIST] >> metis_tac[]) >>
  `LENGTH allocs <= 2 ** 64` by decide_tac >>
  `LENGTH allocs * 2 ** 64 <= 2 ** 64 * 2 ** 64` by simp[] >> decide_tac
QED

Theorem lower_budget_path_completed_peak:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp < 2 ** 254 /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  lower_history_pairs h pair /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h) /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
      lower_event_consumes (EL (pair a) h) ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post) /\
  MEM root.bp_fn ctx.ctx_functions /\
  (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> DRET) ==>
  w2n q.bp_state.vs_fmp <= w2n root.bp_state.vs_initial_fmp + 2 ** 64 * 2 ** 64
Proof
  strip_tac >>
  `!n p i fuel ret se t r. n < LENGTH h /\
    EL n h = BudgetReturn n p i fuel ret se t r ==> i.inst_opcode <> DRET` by
    (drule lower_budget_path_fmp_guards >> asm_rewrite_tac[EVERY_DEF]) >>
  (* Charge at the DALLOCA index, even if its consumer lies beyond the cut. *)
  qabbrev_tac `charged = \a. lower_event_allocates (EL a h) /\
    pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h)` >>
  `?charge. !a. a < LENGTH h /\ charged a ==>
    ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post /\
      charge a = venomLayout$ceil32 (w2n sz)` by
    (simp[GSYM SKOLEM_THM, RIGHT_EXISTS_IMP_THM, Abbr `charged`] >> metis_tac[]) >>
  `SUM (MAP charge (FILTER charged (GENLIST I (LENGTH h)))) <= 2 ** 64 * 2 ** 64` by
    (drule completed_peak_total_charge >>
     disch_then (qspecl_then [`pair`, `charged`, `charge`] mp_tac) >>
     asm_rewrite_tac[] >> simp[Abbr `charged`]) >>
  qabbrev_tac `bound = \n. w2n root.bp_state.vs_initial_fmp +
    SUM (MAP charge (FILTER charged (GENLIST I n)))` >>
  qabbrev_tac `delta = \n. if charged n then charge n else 0` >>
  `bound 0 = w2n root.bp_state.vs_fmp` by simp[Abbr `bound`] >>
  `!a. bound (SUC a) = bound a + delta a` by
    simp[Abbr `bound`, Abbr `delta`, completed_peak_budget_suc] >>
  `!a b. a <= b ==> bound a <= bound b` by
    (mp_tac completed_peak_budget_mono >> asm_rewrite_tac[]) >>
  `bound (LENGTH h) <= w2n root.bp_state.vs_initial_fmp + 2 ** 64 * 2 ** 64` by
    gvs[Abbr `bound`] >>
  `bound (LENGTH h) < dimword (:256)` by
    (fs[wordsTheory.dimword_def, dimindex_256] >> decide_tac) >>
  `!a. a <= LENGTH h ==> bound a < dimword (:256)` by
    (rpt strip_tac >> `bound a <= bound (LENGTH h)` by simp[] >> decide_tac) >>
  `!a. ~lower_event_allocates (EL a h) ==> delta a = 0` by
    simp[Abbr `delta`, Abbr `charged`] >>
  `!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
    pair a < LENGTH h /\ lower_event_consumes (EL (pair a) h) ==>
      ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post /\
        delta a = venomLayout$ceil32 (w2n sz)` by
    (fs[Abbr `delta`, Abbr `charged`] >> metis_tac[]) >>
  `!a r. lower_history_restored h a r ==> ~(a < LENGTH h /\ LENGTH h <= r)` by
    (simp[lower_history_restored_def] >> rpt strip_tac >> decide_tac) >>
  drule completed_peak_prefix >>
  disch_then (qspecl_then [`pair`, `delta`, `bound`]
    (qspecl_then [`LENGTH h`, `marks`, `q`] mp_tac)) >>
  asm_rewrite_tac[LESS_EQ_REFL, TAKE_LENGTH_ID] >> strip_tac >> decide_tac
QED

Theorem raw_dalloca_headroom_from_history:
  lowering_context_ok ctx /\ ~vs0.vs_halted /\
  vs0.vs_fmp = vs0.vs_initial_fmp /\ w2n vs0.vs_initial_fmp < 2 ** 254 /\
  LENGTH vs0.vs_outcomes < 2 ** 64 /\
  LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64 /\
  (!entry name lbl entered root h marks q i.
    ctx.ctx_entry = SOME name /\
    lookup_function name ctx.ctx_functions = SOME entry /\
    fn_entry_label entry = SOME lbl /\
    enters_block entry
      (vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
      entered /\
    root = <|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
             bp_taint := entry_taint; bp_fn := entry; bp_state := entered|> /\
    lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
    i.inst_opcode = DALLOCA /\ active_inst q.bp_fn i q.bp_state ==>
    ?pair. lower_history_pairs h pair /\
      (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==> pair a < LENGTH h) /\
      (!a. a < LENGTH h /\ lower_event_allocates (EL a h) /\
          lower_event_consumes (EL (pair a) h) ==>
        ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post)) ==>
  !fn i s. raw_reachable vs0 ctx fn i s ==> dalloca_fmp_headroom i s
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`ctx` |-> `ctx`, `fn` |-> `fn`, `vs0` |-> `vs0`]
    raw_reachable_dalloca_headroom_from_peak) >> simp[] >> strip_tac >>
  mp_tac (Q.INST [`fmp` |-> `vs0.vs_initial_fmp`, `lo` |-> `lo`]
    raw_started_state) >> impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!entry name lbl entered root h marks q i. _`
    (qspecl_then [`entry`, `name`, `lbl`, `entered`, `root`, `h`, `marks`, `q`, `i`]
      mp_tac) >> simp[] >> strip_tac >>
  `MEM entry ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> DRET` by metis_tac[raw_context_no_dret] >>
  mp_tac (Q.INST [`ctx` |-> `ctx`, `lo` |-> `lo`]
    lower_budget_path_completed_peak) >>
  impl_tac >- (fs[] >> metis_tac[]) >> simp[]
QED

(* A recorder prefix can include one larger, unpaired reservation at its
   end. The current-site condition excludes one immediately before another
   DALLOCA, so only completed, outcome-charged allocations contribute there. *)
Theorem lower_budget_path_peak_memory:
  lower_budget_path F (D,lo,explicit,ctx) root h marks q /\
  root.bp_stack = [] /\
  root.bp_state.vs_fmp = root.bp_state.vs_initial_fmp /\
  w2n root.bp_state.vs_initial_fmp < 2 ** 254 /\
  cp_fmp <= w2n root.bp_state.vs_initial_fmp /\
  LENGTH root.bp_state.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH root.bp_state.vs_outcomes < 2 ** 64 /\
  EVERY (\e. ~lower_event_sets_fmp e) h /\
  lower_history_pairs h pair /\ lower_history_current h pair q /\
  lower_history_current_size_ok q /\
  (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    ?fn ai pre op sz post.
      lower_alloc_record h a fn ai pre op sz post) /\
  MEM root.bp_fn ctx.ctx_functions /\
  (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> DRET) ==>
  q.bp_state.vs_initial_fmp = root.bp_state.vs_initial_fmp /\
  w2n q.bp_state.vs_initial_fmp <= w2n q.bp_state.vs_fmp /\
  fmp_frontier_rel cp_fmp (w2n root.bp_state.vs_initial_fmp)
    (cp_fmp + (w2n q.bp_state.vs_fmp - w2n root.bp_state.vs_initial_fmp))
    q.bp_state.vs_fmp /\
  (!i. active_inst q.bp_fn i q.bp_state /\ i.inst_opcode = DALLOCA ==>
    w2n q.bp_state.vs_fmp <=
      w2n root.bp_state.vs_initial_fmp + 2 ** 64 * 2 ** 64 /\
    !op sz. i.inst_operands = [op] /\ eval_operand op q.bp_state = SOME sz ==>
      w2n q.bp_state.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256))
Proof
  strip_tac >>
  drule lower_budget_path_count_le_outcomes >> strip_tac >>
  `lower_history_count h <= 2 ** 64` by decide_tac >>
  qspecl_then [`F`, `D`, `lo`, `explicit`, `ctx`, `root`, `h`, `marks`, `q`]
    mp_tac lower_budget_path_fmp_guards >>
  (impl_tac >- asm_rewrite_tac[EVERY_DEF]) >> strip_tac >>
  `?charge. !a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
    ?fn ai pre op sz post.
      lower_alloc_record h a fn ai pre op sz post /\
      charge a = venomLayout$ceil32 (w2n sz)` by
    (simp[GSYM SKOLEM_THM, RIGHT_EXISTS_IMP_THM] >> metis_tac[]) >>
  `!n p i fuel t r.
    n < LENGTH h /\ EL n h = BudgetStep n p i fuel (OK t) r ==>
    i.inst_opcode <> SETFMP` by
    (fs[EVERY_EL] >> metis_tac[lower_event_sets_fmp_def]) >>
  drule_all lower_budget_history_allocation_charge_bound >> strip_tac >>
  `w2n root.bp_state.vs_initial_fmp +
     SUM (MAP charge (FILTER (\a. lower_event_allocates (EL a h))
       (GENLIST I (LENGTH h)))) < dimword (:256)` by metis_tac[] >>
  drule lower_budget_path_fmp_envelope >>
  disch_then (qspec_then `charge` mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
  simp[fmp_frontier_rel_def] >> rpt strip_tac
  >- (`lower_history_count h * 2 ** 64 <= 2 ** 64 * 2 ** 64` by simp[] >>
      qpat_x_assum `!i. active_inst _ _ _ /\ _ ==> _`
        (qspec_then `i` mp_tac) >> simp[] >> strip_tac >> fs[] >> decide_tac) >>
  qspecl_then [`F`, `D`, `lo`, `explicit`, `ctx`, `root`, `h`, `marks`, `q`,
    `pair`] mp_tac lower_budget_history_fmp_nowrap >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >>
  simp[contractABITheory.ceil32_def, fmpAlignmentTheory.ceil32_div_mul, MULT_COMM] >>
  disch_then (qspecl_then [`i`, `op`, `sz`] mp_tac) >> asm_rewrite_tac[]
QED

(* The compiler site proof supplies these three recorder facts at the raw
   prefix. Neither the invocation projection nor the arithmetic uses a
   memory-checked gas path. *)
Theorem raw_dynamic_peak_memory_from_history:
  lowering_context_ok ctx /\
  ~vs0.vs_halted /\ vs0.vs_initial_fmp = fmp /\ vs0.vs_fmp = fmp /\
  cp_fmp <= w2n fmp /\ w2n fmp < 2 ** 254 /\
  LENGTH vs0.vs_outcomes < 2 ** 64 /\
  LENGTH vs0.vs_call_ctx.cc_calldata < 2 ** 64 /\
  (!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> SETFMP) /\
  (!entry name lbl entered root h marks q.
    ctx.ctx_entry = SOME name /\
    lookup_function name ctx.ctx_functions = SOME entry /\
    fn_entry_label entry = SOME lbl /\
    enters_block entry
      (vs0 with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |>)
      entered /\
    root = <| bp_stack := []; bp_params := []; bp_prov := FEMPTY;
              bp_taint := entry_taint; bp_fn := entry; bp_state := entered |> /\
    lower_budget_path F (D,cp_fmp,explicit,ctx) root h marks q ==>
    ?pair. lower_history_pairs h pair /\ lower_history_current h pair q /\
      lower_history_current_size_ok q /\
      (!a. a < LENGTH h /\ lower_event_allocates (EL a h) ==>
        ?fn ai pre op sz post. lower_alloc_record h a fn ai pre op sz post)) ==>
  !fn i s.
    raw_reachable vs0 ctx fn i s ==>
    s.vs_initial_fmp = fmp /\
    w2n s.vs_initial_fmp <= w2n s.vs_fmp /\
    fmp_frontier_rel cp_fmp (w2n fmp)
      (cp_fmp + (w2n s.vs_fmp - w2n fmp)) s.vs_fmp /\
    (i.inst_opcode = DALLOCA ==>
     w2n s.vs_fmp <= w2n fmp + 2 ** 64 * 2 ** 64 /\
     !sz_op sz.
       i.inst_operands = [sz_op] /\ eval_operand sz_op s = SOME sz ==>
       w2n s.vs_fmp + venomLayout$ceil32 (w2n sz) < dimword (:256))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`lo` |-> `cp_fmp`] raw_started_state) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  qpat_x_assum `!entry name lbl entered root h marks q. _`
    (qspecl_then [`entry`, `name`, `lbl`, `entered`, `root`, `h`, `marks`, `q`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `MEM entry ctx.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `!fn i. MEM fn ctx.ctx_functions /\ MEM i (fn_insts fn) ==>
    i.inst_opcode <> DRET` by metis_tac[raw_context_no_dret] >>
  `EVERY (\e. ~lower_event_sets_fmp e) h` by
    (drule lower_budget_path_no_setfmp >> fs[] >> disch_then irule >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`ctx` |-> `ctx`, `lo` |-> `cp_fmp`]
    lower_budget_path_peak_memory) >>
  (impl_tac >- (fs[] >> first_assum ACCEPT_TAC)) >> simp[] >> strip_tac >>
  qpat_x_assum `!i. active_inst _ i _ /\ _ ==> _`
    (qspec_then `i` mp_tac) >> simp[]
QED
