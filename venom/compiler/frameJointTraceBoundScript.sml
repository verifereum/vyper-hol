Theory frameJointTraceBound
Ancestors
  frameJointTrace frameJointTransition ptrSafeRun ptrDiscipline
  contextCodegenRel dftGasToListReachBoundary dftGasToListBound
  passSimulationDefs venomExecSemantics venomInstProofs venomState
  venomInst list arithmetic

Theorem frame_run_call_result[local]:
  ALL_DISTINCT (fn_labels caller) /\ active_inst caller ivk s /\
  terminates (frame_run fuel C caller s) /\
  ivk.inst_opcode = INVOKE /\ decode_invoke ivk = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
  enters_block callee cs s1 ==>
  ?k. fuel = SUC k /\ terminates (frame_run k C callee s1) /\
      (!ret se post. frame_run k C callee s1 = IntRet ret se /\
        bind_outputs ivk.inst_outputs ret.iret_values
          (adopt_return_fmp ret (merge_callee_state s se)) = SOME post ==>
        step_inst fuel C ivk s = OK post)
Proof
  strip_tac >> drule_all active_inst_lookup_distinct >> strip_tac >>
  rename1 `get_instruction bb s.vs_inst_idx = SOME ivk` >>
  `!e. block_run fuel C caller bb s <> Error e` by
    (Cases_on `frame_run fuel C caller s` >>
     gvs[frame_run_def, terminates_def]) >>
  `!e. step_inst fuel C ivk s <> Error e` by
    metis_tac[block_run_head] >>
  `terminates (run_blocks fuel C callee cs)` by
    (Cases_on `run_blocks fuel C callee cs` >>
     gvs[Once step_inst_def, terminates_def]) >>
  namedCases_on `fuel` ["", "k"] >- gvs[Once run_blocks_def, terminates_def] >>
  `run_blocks (SUC k) C callee cs = frame_run k C callee s1` by
    metis_tac[frame_run_enters_block] >>
  simp[] >> rpt strip_tac >>
  simp[Once step_inst_def] >> metis_tac[]
QED

(* A saved caller reserves its continuation, with its child's actual result
   determining the aggregate INVOKE step if the child returns. *)
val suspended_ok = ``\C stk ks r.
  LENGTH stk = LENGTH ks /\
  FOLDR (\(fr,k) P child.
    MEM fr.cf_fn C.ctx_functions /\
    active_inst fr.cf_fn fr.cf_inst fr.cf_state /\
    fr.cf_inst.inst_opcode = INVOKE /\
    terminates (frame_run k C fr.cf_fn fr.cf_state) /\
    (!ret se post. child = IntRet ret se /\
      bind_outputs fr.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state fr.cf_state se)) =
        SOME post ==> step_inst k C fr.cf_inst fr.cf_state = OK post) /\
    P (frame_run k C fr.cf_fn fr.cf_state))
    (\_:exec_result. T) (ZIP (stk,ks)) r``;

val point_budget = ``\C M (w:num->num) q k ks n.
  case q of JointConfig stk PG G tn fn i s oms om hs h =>
    MEM fn C.ctx_functions /\ active_inst fn i s /\
    terminates (frame_run k C fn s) /\
    ^suspended_ok C stk ks (frame_run k C fn s) /\
    n = (M - s.vs_inst_idx) * w k +
      SUM (MAP (\(fr,j). (M - SUC fr.cf_state.vs_inst_idx) * w j)
        (ZIP (stk,ks)))``;

Theorem active_inst_index_bound[local]:
  context_block_bound M C /\ MEM fn C.ctx_functions /\
  active_inst fn i s ==> s.vs_inst_idx < M
Proof
  rw[context_block_bound_def, function_block_bound_def, active_inst_def] >>
  metis_tac[LESS_LESS_EQ_TRANS]
QED

Theorem frame_run_next_result[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  ~is_terminator i.inst_opcode /\ step_inst fuel C i s = OK post ==>
  frame_run fuel C fn (post with vs_inst_idx := SUC s.vs_inst_idx) =
  frame_run fuel C fn s
Proof
  strip_tac >> drule_all active_inst_lookup_distinct >> strip_tac >>
  `post.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_control_flow] >>
  simp[frame_run_def] >> metis_tac[block_run_step]
QED

Theorem frame_run_return_result[local]:
  ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
  step_inst k C i s = IntRet ret se ==>
  !fuel. frame_run fuel C fn s = IntRet ret se
Proof
  strip_tac >> drule_all active_inst_lookup_distinct >> strip_tac >>
  `i.inst_opcode <> INVOKE` by metis_tac[step_inst_intret_not_invoke] >>
  gen_tac >>
  `step_inst fuel C i s = IntRet ret se` by
    metis_tac[step_inst_non_invoke_fuel] >>
  simp[frame_run_def, block_run_def, Once exec_block_def]
QED

Theorem joint_call_budget[local]:
  context_block_bound M C /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions /\
  (!j. 0 < w j /\ M * w j < w (SUC j)) /\
  ^point_budget C M w q fuel ks n /\ joint_transition C q NONE q' ==>
  ?fuel' ks' n'. ^point_budget C M w q' fuel' ks' n' /\ n' < n
Proof
  simp[Once joint_transition_cases] >> rpt strip_tac >> gvs[] >>
  rename1 `active_inst caller ivk s` >>
  `ALL_DISTINCT (fn_labels caller)` by fs[EVERY_MEM] >>
  drule_all frame_run_call_result >> strip_tac >>
  rename1 `fuel = SUC child_fuel` >> gvs[] >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `s.vs_inst_idx < M` by metis_tac[active_inst_index_bound] >>
  qexistsl_tac [`child_fuel`, `SUC child_fuel::ks`] >> simp[] >>
  `w child_fuel * (M - s1.vs_inst_idx) <= M * w child_fuel` by
    simp[Once MULT_COMM, LE_MULT_LCANCEL, LE_MULT_RCANCEL] >>
  `M - s.vs_inst_idx = SUC (M - SUC s.vs_inst_idx)` by decide_tac >>
  pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[MULT_CLAUSES] >>
  qpat_x_assum `!j. 0 < w j /\ _`
    (qspec_then `child_fuel` strip_assume_tac) >>
  decide_tac
QED

Theorem joint_return_budget[local]:
  context_block_bound M C /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions /\
  (!j. 0 < w j /\ M * w j < w (SUC j)) /\
  ^point_budget C M w q fuel ks n /\
  joint_transition C q (SOME (OriginResume k fn i s ret se post)) q' ==>
  ?fuel' ks' n'. ^point_budget C M w q' fuel' ks' n' /\ n' < n
Proof
  simp[joint_transition_return] >> rpt strip_tac >> gvs[] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM] >>
  `frame_run fuel C fn s = IntRet ret se` by
    metis_tac[frame_run_return_result] >>
  namedCases_on `ks` ["", "parent_fuel rest"] >> gvs[] >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by fs[EVERY_MEM] >>
  `step_inst parent_fuel C f.cf_inst f.cf_state = OK post` by
    metis_tac[] >>
  `~is_terminator f.cf_inst.inst_opcode` by simp[is_terminator_def] >>
  drule_all frame_run_next_result >> strip_tac >>
  qexistsl_tac [`parent_fuel`, `rest`] >> simp[] >>
  `s.vs_inst_idx < M` by metis_tac[active_inst_index_bound] >>
  `0 < w fuel * (M - s.vs_inst_idx)` by simp[MULT_POS] >>
  decide_tac
QED

Theorem joint_ordinary_budget[local]:
  context_block_bound M C /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions /\
  (!j. 0 < w j /\ M * w j < w (SUC j)) /\
  ^point_budget C M w q fuel ks n /\
  joint_transition C q (SOME (OriginOrdinary k post)) q' ==>
  ?fuel' ks' n'. ^point_budget C M w q' fuel' ks' n' /\ n' < n
Proof
  simp[Once joint_transition_cases] >> rpt strip_tac >> gvs[] >>
  rename1 `active_inst fn i s` >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM] >>
  `step_inst fuel C i s = OK post` by metis_tac[step_inst_non_invoke_fuel] >>
  drule_all frame_run_next_result >> strip_tac >>
  qexistsl_tac [`fuel`, `ks`] >> simp[] >>
  `s.vs_inst_idx < M` by metis_tac[active_inst_index_bound] >>
  `M - s.vs_inst_idx = SUC (M - SUC s.vs_inst_idx)` by decide_tac >>
  pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[MULT_CLAUSES]
QED

Theorem joint_block_budget[local]:
  context_block_bound M C /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions /\
  (!j. 0 < w j /\ M * w j < w (SUC j)) /\
  ^point_budget C M w q fuel ks n /\
  joint_transition C q (SOME (OriginBlock k post)) q' ==>
  ?fuel' ks' n'. ^point_budget C M w q' fuel' ks' n' /\ n' < n
Proof
  simp[Once joint_transition_cases] >> rpt strip_tac >> gvs[] >>
  rename1 `step_inst k C i s = OK post` >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i` by
    metis_tac[active_inst_lookup_distinct] >>
  pop_assum strip_assume_tac >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  `step_inst fuel C i s = OK post` by metis_tac[step_inst_non_invoke_fuel] >>
  `frame_run fuel C fn s = run_blocks fuel C fn post` by
    (simp[frame_run_def] >> metis_tac[block_run_terminator]) >>
  namedCases_on `fuel` ["", "next_fuel"]
  >- gvs[Once run_blocks_def, terminates_def] >>
  `run_blocks (SUC next_fuel) C fn post = frame_run next_fuel C fn s1` by
    metis_tac[frame_run_enters_block] >>
  gvs[] >> qexistsl_tac [`next_fuel`, `ks`] >> simp[] >>
  `s.vs_inst_idx < M` by metis_tac[active_inst_index_bound] >>
  `w next_fuel * (M - s1.vs_inst_idx) <= M * w next_fuel` by
    simp[Once MULT_COMM, LE_MULT_LCANCEL, LE_MULT_RCANCEL] >>
  `w (SUC next_fuel) <= w (SUC next_fuel) * (M - s.vs_inst_idx)` by
    simp[GSYM MULT_RIGHT_1, LE_MULT_LCANCEL] >>
  qpat_x_assum `!j. 0 < w j /\ _`
    (qspec_then `next_fuel` strip_assume_tac) >>
  decide_tac
QED

Theorem joint_transition_budget[local]:
  context_block_bound M C /\
  EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions /\
  (!j. 0 < w j /\ M * w j < w (SUC j)) /\
  ^point_budget C M w q fuel ks n /\ joint_transition C q ev q' ==>
  ?fuel' ks' n'. ^point_budget C M w q' fuel' ks' n' /\ n' < n
Proof
  strip_tac >> drule joint_transition_label_cases >> strip_tac >>
  pop_assum SUBST_ALL_TAC
  >- (drule_all joint_call_budget >> simp[])
  >- (drule_all joint_ordinary_budget >> simp[])
  >- (drule_all joint_block_budget >> simp[]) >>
  drule_all joint_return_budget >> simp[]
QED

Theorem joint_chain_budget[local]:
  !es qs q r fuel ks n.
    context_block_bound M C /\
    EVERY (\fn. ALL_DISTINCT (fn_labels fn)) C.ctx_functions /\
    (!j. 0 < w j /\ M * w j < w (SUC j)) /\
    ^point_budget C M w q fuel ks n /\ joint_chain C q es qs r ==>
    LENGTH es <= n
Proof
  Induct >- simp[] >>
  Cases_on `qs` >- simp[joint_chain_def] >>
  PURE_REWRITE_TAC [joint_chain_def, LENGTH] >> rpt strip_tac >>
  drule_all joint_transition_budget >> strip_tac >>
  qpat_x_assum `!qs q r fuel ks n. _` drule_all >>
  strip_tac >> decide_tac
QED

Theorem joint_initial_budget[local]:
  context_block_bound M C /\ terminates (run_context fuel C vs0) /\
  joint_initial vs0 C q ==>
  ?k n. fuel = SUC k /\ ^point_budget C M w q k [] n /\ n <= M * w k
Proof
  simp[Once joint_initial_cases] >> rpt strip_tac >> gvs[] >>
  fs[run_context_def, run_function_def] >>
  namedCases_on `fuel` ["", "k"] >- gvs[Once run_blocks_def, terminates_def] >>
  `run_blocks (SUC k) C fn
    (vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) =
    frame_run k C fn s1` by metis_tac[frame_run_enters_block] >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  gvs[] >> simp[Once MULT_COMM, LE_MULT_LCANCEL, LE_MULT_RCANCEL]
QED

Theorem joint_trace_length_bound:
  !unit fuel.
    EVERY (\fn. ALL_DISTINCT (fn_labels fn)) unit.cu_context.ctx_functions ==>
    ?B. !vs0 q0 evs qs q.
      terminates (run_context fuel unit.cu_context vs0) /\
      joint_trace vs0 unit.cu_context q0 evs qs q ==> LENGTH evs <= B
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`unit.cu_context`] strip_assume_tac context_block_bound_exists >>
  rename1 `context_block_bound M unit.cu_context` >>
  qabbrev_tac `w = \j. (SUC M) ** j` >>
  `!j. 0 < w j /\ M * w j < w (SUC j)` by
    simp[Abbr `w`, EXP, MULT_CLAUSES, EXP_POS] >>
  qexists_tac `M * w (PRE fuel)` >>
  simp[joint_trace_def] >> rpt strip_tac >>
  drule_all joint_initial_budget >> disch_then (qspec_then `w` strip_assume_tac) >>
  qpat_x_assum `fuel = SUC _` SUBST_ALL_TAC >>
  drule_all joint_chain_budget >> simp[] >> decide_tac
QED
