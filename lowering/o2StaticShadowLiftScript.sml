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
  o1PassLift
  venomExecSemantics venomState
  staticShadowRun staticShadowReachable staticShadowEntry staticShadowFrame
  contextCodegenRel codegenRel calleeTransport list
  readWindowTransport[qualified]
  loadElimSites o2DseStale o2DynRootsDefs o2FmpLoweringHandoffDefs rich_list
Libs
  stepInstBaseLib

(* The carry from a simulation between the two static runs themselves, for
   any two static entries and any dead set. *)
Theorem static_shadow_carry_of_static_sim:
  vs.vs_call_ctx.cc_static /\ vs'.vs_call_ctx.cc_static /\
  EVERY wf_function C'.ctx_functions /\ ctx_sim D C C' vs vs' ==>
  static_shadow_carry C (static_shadow vs) C' (static_shadow vs')
Proof
  cheat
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
   taint stay empty (static_frame_no_store_taint), while memory, variable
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

Theorem shadow_decode_step_frame[local]:
  (pure_decode_opcode i.inst_opcode \/
   MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) /\
  step_inst_base i s = OK t ==>
  step_inst_base i (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) =
    OK (t with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> Cases_on `i.inst_opcode = NOP`
  >- with_opcode_clause fs >>
  `!op. eval_operand op
    (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) =
    eval_operand op s` by (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  mp_tac (Q.INST [`i'` |-> `i`, `u` |-> `s`, `u1` |-> `t`,
    `t` |-> `s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`]
    readWindowTransportTheory.decode_window_step_operand_values) >>
  simp[listTheory.LIST_REL_EL_EQN, eval_operand_def, lookup_var_def] >>
  fs[] >> strip_tac >> gvs[update_var_def, venom_state_fupdcanon]
QED

Theorem shadow_pure_decode_frame[local]:
  pure_decode_run xs s ==>
  pure_decode_run xs (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  qid_spec_tac `s` >> Induct_on `xs` >> simp[decodeAbortDefsTheory.pure_decode_run_def] >>
  rpt gen_tac >> disch_then DISJ_CASES_TAC
  >- (disj1_tac >> fs[decodeAbortDefsTheory.decode_fault_at_def] >>
      Cases_on `c` >> fs[eval_operand_def, lookup_var_def]) >>
  pop_assum (CONJUNCTS_THEN2 assume_tac (qx_choose_then `u` strip_assume_tac)) >>
  disj2_tac >> asm_rewrite_tac[] >>
  qexists_tac `u with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>` >>
  conj_tac >- metis_tac[shadow_decode_step_frame, listTheory.MEM] >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[venom_state_fupdcanon]
QED

Theorem shadow_decode_prefix_frame[local]:
  decode_abort_prefix_at bb s ==>
  decode_abort_prefix_at bb
    (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  simp[decodeAbortDefsTheory.decode_abort_prefix_at_def] >> IF_CASES_TAC >> simp[] >>
  strip_tac >- (
    qexistsl_tac [`m`,
      `s' with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`, `out`] >>
    asm_rewrite_tac[] >>
    conj_tac >- metis_tac[shadow_decode_step_frame, listTheory.MEM] >>
    gen_tac >> first_x_assum (qspec_then `v` mp_tac) >>
    disch_then (mp_tac o MATCH_MP shadow_pure_decode_frame) >>
    simp[update_var_def, venom_state_fupdcanon]) >>
  metis_tac[shadow_pure_decode_frame]
QED

Theorem shadow_decode_reloc_frame[local]:
  decode_prefix_reloc_ok G tn fn s ==>
  decode_prefix_reloc_ok G tn fn
    (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>)
Proof
  simp[decode_prefix_reloc_ok_def] >> strip_tac >> qexists_tac `bb` >> simp[] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `t.vs_call_ctx = cc` (SUBST_ALL_TAC o SYM) >>
  qpat_assum `!reloc t. _`
    (qspecl_then [`reloc`, `t with vs_call_ctx := s.vs_call_ctx`] mp_tac) >>
  simp[lookup_var_def] >>
  impl_tac >- (fs[lookup_var_def] >> metis_tac[]) >>
  IF_CASES_TAC >> simp[] >> strip_tac
  >- (qexistsl_tac [`m`, `t' with <|vs_call_ctx := t.vs_call_ctx;
        vs_outcomes := t.vs_outcomes; vs_requests := t.vs_requests|>`, `out`] >>
      asm_rewrite_tac[] >> conj_tac
      >- (mp_tac (Q.INST [`i` |-> `EL s.vs_inst_idx bb.bb_instructions`,
            `s` |-> `t with vs_call_ctx := s.vs_call_ctx`, `t` |-> `t'`,
            `cc` |-> `t.vs_call_ctx`, `os` |-> `t.vs_outcomes`,
            `rs` |-> `t.vs_requests`] shadow_decode_step_frame) >>
          simp[venom_state_fupdcanon] >> metis_tac[]) >>
      gen_tac >> mp_tac (Q.INST
        [`s` |-> `update_var out v t' with vs_inst_idx := SUC t.vs_inst_idx`,
         `xs` |-> `TAKE (m - s.vs_inst_idx) (DROP (SUC s.vs_inst_idx) bb.bb_instructions)`,
         `cc` |-> `t.vs_call_ctx`, `os` |-> `t.vs_outcomes`, `rs` |-> `t.vs_requests`]
        shadow_pure_decode_frame) >>
      simp[update_var_def, venom_state_fupdcanon] >>
      fs[update_var_def]) >>
  mp_tac (Q.INST [`s` |-> `t with vs_call_ctx := s.vs_call_ctx`,
    `xs` |-> `DROP s.vs_inst_idx bb.bb_instructions`,
    `cc` |-> `t.vs_call_ctx`, `os` |-> `t.vs_outcomes`, `rs` |-> `t.vs_requests`]
    shadow_pure_decode_frame) >>
  simp[venom_state_fupdcanon]
QED

Theorem shadow_decode_prefix_eq[local]:
  decode_abort_prefix_at bb (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) <=>
  decode_abort_prefix_at bb s
Proof
  eq_tac >- (
    mp_tac (Q.INST [`s` |-> `s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`,
      `cc` |-> `s.vs_call_ctx`, `os` |-> `s.vs_outcomes`, `rs` |-> `s.vs_requests`]
      shadow_decode_prefix_frame) >> simp[venom_state_fupdcanon]) >>
  metis_tac[shadow_decode_prefix_frame]
QED

Theorem shadow_decode_reloc_eq[local]:
  decode_prefix_reloc_ok G tn fn (s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>) <=>
  decode_prefix_reloc_ok G tn fn s
Proof
  eq_tac >- (
    mp_tac (Q.INST [`s` |-> `s with <|vs_call_ctx := cc; vs_outcomes := os; vs_requests := rs|>`,
      `cc` |-> `s.vs_call_ctx`, `os` |-> `s.vs_outcomes`, `rs` |-> `s.vs_requests`]
      shadow_decode_reloc_frame) >> simp[venom_state_fupdcanon]) >>
  metis_tac[shadow_decode_reloc_frame]
QED

Theorem shadow_decode_stop_frame[local]:
  static_shadow_rel s sh ==> (decode_stop G tn fn s <=> decode_stop G tn fn sh)
Proof
  simp[static_shadow_rel_normal_form] >> strip_tac >>
  simp[decode_stop_def, static_shadow_def, venom_state_fupdcanon,
       decodeAbortDefsTheory.in_decode_abort_prefix_def,
       shadow_decode_prefix_eq, shadow_decode_reloc_eq]
QED

(* The two decode conditions do not read the flag, nor what a shadow masks. *)
Theorem static_shadow_rel_decode:
  static_shadow_rel s sh ==>
  (decode_stop G tn fn sh <=> decode_stop G tn fn s) /\
  (decode_read_at fn inst sh <=> decode_read_at fn inst s)
Proof
  strip_tac >> conj_tac >- metis_tac[shadow_decode_stop_frame] >>
  fs[static_shadow_rel_normal_form] >>
  simp[decode_read_at_def, static_shadow_def, venom_state_fupdcanon, shadow_decode_prefix_eq]
QED

Theorem shadow_site_ranges[local]:
  static_shadow_rel s sh ==>
  source_memory_read_ranges inst s = source_memory_read_ranges inst sh /\
  source_memory_write_ranges inst s = source_memory_write_ranges inst sh
Proof
  strip_tac >>
  `!op. eval_operand op sh = eval_operand op s` by simp[static_shadow_rel_eval_operand] >>
  `!ops. eval_operands ops sh = eval_operands ops s` by simp[static_shadow_rel_eval_operands] >>
  `sh.vs_call_entry_fmp = s.vs_call_entry_fmp` by
    fs[static_shadow_rel_normal_form, static_shadow_def] >>
  simp[source_memory_read_ranges_def, memory_range_of_operands_def, dret_memory_read_ranges_def,
       source_memory_write_ranges_def, fixed_source_write_range_def, sized_source_write_range_def]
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
  drule shadow_site_ranges >> disch_then (qspec_then `v4` strip_assume_tac) >>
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
  cheat
QED

(* One oracle and one reading list serve DFT at a static state and at its
   shadow. *)
Theorem dft_gas_replay_witness_static_shadow:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ vs.vs_call_ctx.cc_static ==>
  ?orc rds. FINITE {e | orc e <> 0w} /\
    !s. s = vs \/ s = static_shadow vs ==>
      (!fuel. gas_res_rel (run_context fuel C' s) (ev_context orc fuel C' s)) /\
      (!fn inst t. raw_reachable s C' fn inst t ==>
         ?p d. ev_reachable orc s C' p d fn inst
                 (t with vs_gas_readings := s.vs_gas_readings) /\
               gas_ahead_agree orc p d fn t) /\
      (!fuel. gas_res_rel (run_context fuel C (s with vs_gas_readings := rds))
                (ev_context orc fuel C s)) /\
      (!p d fn inst t. ev_reachable orc s C p d fn inst t ==>
         ?ws. raw_reachable (s with vs_gas_readings := rds) C fn inst
                (t with vs_gas_readings := ws))
Proof
  cheat
QED

(* ===== Facts of the shadow that hold at the static state ===== *)

(* The memory rows of a stage do not read the static flag. *)
Theorem static_shadow_memory_rows:
  vs.vs_call_ctx.cc_static ==>
  (raw_unit_memory_ok C (static_shadow vs) ==> raw_unit_memory_ok C vs) /\
  (mem_inv raw_mem_ok C (static_shadow vs) ==> mem_inv raw_mem_ok C vs) /\
  (!eom. mem_inv (static_mem_ok eom) C (static_shadow vs) ==>
         mem_inv (static_mem_ok eom) C vs) /\
  (mem_inv dload_offset_ok C (static_shadow vs) ==>
   mem_inv dload_offset_ok C vs) /\
  (mem_inv dload_headroom_ok C (static_shadow vs) ==>
   mem_inv dload_headroom_ok C vs)
Proof
  cheat
QED

(* The lowered memory facts do not read the static flag.  Nothing is assumed
   of static-write aborts. *)
Theorem static_shadow_lowered_mem_inv:
  vs.vs_call_ctx.cc_static ==>
  (!eom. mem_inv (lowered_mem_fact eom) C (static_shadow vs) ==>
         mem_inv (lowered_mem_fact eom) C vs) /\
  (o1_lowered_inv C (static_shadow vs) ==> o1_lowered_inv C vs)
Proof
  cheat
QED

(* The pointer row does not read it.  ptr_discipline and ptr_discipline_of
   are ptr_run_ok with a condition on the code alone. *)
Theorem static_shadow_ptr_run_ok:
  vs.vs_call_ctx.cc_static /\ ptr_run_ok F lo C (static_shadow vs) ==>
  ptr_run_ok F lo C vs
Proof
  cheat
QED

(* The stale-pointer fact, for a stage run at the static state itself.  Of a
   history's states it reads the variables, the frame pointer, the block and
   the access ranges, which a shadow keeps.  driver_stale_run_carry takes it
   from the shadow once every history of the static run is one of the
   shadow's, at one state for the history and the guarded reachability. *)
Theorem static_shadow_stale_run_ok:
  vs.vs_call_ctx.cc_static /\ o2_stale_run_ok C (static_shadow vs) ==>
  o2_stale_run_ok C vs
Proof
  cheat
QED

(* An entry state is one for its shadow too: none of the fields it reads is
   masked. *)
Theorem static_shadow_rel_fn_entry_state:
  static_shadow_rel s sh ==> (fn_entry_state fn sh <=> fn_entry_state fn s)
Proof
  cheat
QED

(* A static frame never taints storage or transient storage. *)
Theorem static_frame_no_store_taint:
  vs.vs_call_ctx.cc_static /\
  frame_reachable F vs C stk PG G tn fn inst s ==>
  tn.t_stor = {} /\ tn.t_trans = {}
Proof
  cheat
QED

Theorem static_shadow_taint_within:
  vs.vs_call_ctx.cc_static /\ taint_within F D C (static_shadow vs) ==>
  taint_within F D C vs
Proof
  cheat
QED
