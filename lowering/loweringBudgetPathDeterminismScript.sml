Theory loweringBudgetPathDeterminism
Ancestors
  loweringCallBudgetHistory loweringBudgetStoreRecorder
  contextCodegenRel ptrDiscipline venomExecSemantics venomInst venomInstProofs1
  ptrSafeRun lowerDloadPtrRawReachable list rich_list

Theorem budget_path_fn_members[local]:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    !D lo explicit ctx. cfg = (D,lo,explicit,ctx) /\
      MEM root.bp_fn ctx.ctx_functions /\
      EVERY (\fr. MEM fr.cf_fn ctx.ctx_functions) root.bp_stack ==>
      MEM q.bp_fn ctx.ctx_functions /\
      EVERY (\fr. MEM fr.cf_fn ctx.ctx_functions) q.bp_stack
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  gvs[] >> metis_tac[lookup_function_MEM]
QED

Theorem lower_budget_path_current_fn_mem:
  !checked D lo explicit ctx p h marks q.
    p.bp_stack = [] /\ MEM p.bp_fn ctx.ctx_functions /\
    lower_budget_path checked (D,lo,explicit,ctx) p h marks q ==>
    MEM q.bp_fn ctx.ctx_functions
Proof
  metis_tac[budget_path_fn_members, EVERY_DEF]
QED

Theorem budget_active_unique[local]:
  !fn i j s.
    ALL_DISTINCT (fn_labels fn) /\ active_inst fn i s /\
    active_inst fn j s ==> i = j
Proof
  metis_tac[active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem budget_enters_unique[local]:
  !fn s a b. enters_block fn s a /\ enters_block fn s b ==> a = b
Proof
  simp[enters_block_def] >> rpt strip_tac >> gvs[]
QED

Theorem budget_path_sync[local]:
  !checked cfg root h marks q.
    lower_budget_path checked cfg root h marks q ==>
    !D lo explicit ctx checked2 D2 lo2 explicit2 h2 marks2 q2.
      cfg = (D,lo,explicit,ctx) /\
      root.bp_stack = [] /\ MEM root.bp_fn ctx.ctx_functions /\
      (!fn. MEM fn ctx.ctx_functions ==> ALL_DISTINCT (fn_labels fn)) /\
      lower_budget_path checked2 (D2,lo2,explicit2,ctx) root h2 marks2 q2 /\
      LENGTH h = LENGTH h2 ==>
      q = q2 /\ MAP lower_event_consumes h = MAP lower_event_consumes h2
Proof
  ho_match_mp_tac lower_budget_path_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac
  >- (qpat_x_assum `lower_budget_path checked2 _ _ _ _ _` mp_tac >>
      once_rewrite_tac[lower_budget_path_cases] >>
      strip_tac >> gvs[]) >>
  gvs[] >>
  qpat_x_assum `lower_budget_path checked2 _ _ _ _ _` mp_tac >>
  once_rewrite_tac[lower_budget_path_cases] >>
  strip_tac >> gvs[LENGTH_APPEND] >>
  `q = p /\ MAP lower_event_consumes h = MAP lower_event_consumes h'`
    by metis_tac[] >>
  `ALL_DISTINCT (fn_labels q.bp_fn)` by
    metis_tac[lower_budget_path_current_fn_mem] >>
  qpat_x_assum `!checked2' D2' lo2' explicit2' h2' marks2' q2'. _` kall_tac >>
  qpat_x_assum `!fn. MEM fn ctx.ctx_functions ==> _` kall_tac >>
  rpt (qpat_x_assum `lower_budget_path _ _ _ _ _ _` kall_tac) >>
  gvs[] >> imp_res_tac budget_active_unique >>
  rpt (qpat_x_assum `a = (b:instruction)` SUBST_ALL_TAC) >>
  imp_res_tac step_inst_intret_not_invoke >>
  `!op. is_terminator op ==> op <> INVOKE` by
    (rpt strip_tac >> gvs[venomInstTheory.is_terminator_def]) >>
  qpat_assum `!op. is_terminator op ==> _` imp_res_tac >>
  gvs[step_inst_non_invoke, lower_event_consumes_def] >>
  metis_tac[budget_enters_unique]
QED

Theorem lower_budget_path_cursor_sync:
  !checked1 checked2 D1 lo1 explicit1 D2 lo2 explicit2 ctx p
    h1 marks1 q1 h2 marks2 q2.
    p.bp_stack = [] /\ MEM p.bp_fn ctx.ctx_functions /\
    (!fn. MEM fn ctx.ctx_functions ==> ALL_DISTINCT (fn_labels fn)) /\
    lower_budget_path checked1 (D1,lo1,explicit1,ctx) p h1 marks1 q1 /\
    lower_budget_path checked2 (D2,lo2,explicit2,ctx) p h2 marks2 q2 /\
    LENGTH h1 = LENGTH h2 ==>
    q1 = q2 /\ MAP lower_event_consumes h1 = MAP lower_event_consumes h2
Proof
  metis_tac[budget_path_sync]
QED

Theorem lower_budget_path_equal_length_sync:
  !checked1 checked2 D1 lo1 explicit1 D2 lo2 explicit2 ctx p
    h1 marks1 q1 h2 marks2 q2.
    p.bp_stack = [] /\ MEM p.bp_fn ctx.ctx_functions /\
    (!fn. MEM fn ctx.ctx_functions ==>
      ALL_DISTINCT (fn_labels fn) /\
      !bb. MEM bb fn.fn_blocks ==>
        phi_prefix_length bb.bb_instructions = 0) /\
    lower_budget_path checked1 (D1,lo1,explicit1,ctx) p h1 marks1 q1 /\
    lower_budget_path checked2 (D2,lo2,explicit2,ctx) p h2 marks2 q2 /\
    LENGTH h1 = LENGTH h2 ==>
    q1 = q2 /\ MAP lower_event_consumes h1 = MAP lower_event_consumes h2
Proof
  metis_tac[lower_budget_path_cursor_sync]
QED

Definition lower_budget_entry_point_def:
  lower_budget_entry_point vs C p <=>
    ?name lbl.
      ~vs.vs_halted /\ C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME p.bp_fn /\
      fn_entry_label p.bp_fn = SOME lbl /\
      enters_block p.bp_fn
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) p.bp_state /\
      p.bp_stack = [] /\ p.bp_params = [] /\ p.bp_prov = FEMPTY /\
      p.bp_taint = entry_taint
End

Theorem lower_budget_entry_point_unique:
  lower_budget_entry_point vs C p /\ lower_budget_entry_point vs C q ==> p = q
Proof
  simp [lower_budget_entry_point_def] >> rpt strip_tac >>
  rename1 `fn_entry_label p.bp_fn = SOME a` >>
  rename1 `fn_entry_label q.bp_fn = SOME b` >>
  `p.bp_fn = q.bp_fn` by metis_tac[optionTheory.SOME_11] >>
  `a = b` by metis_tac[optionTheory.SOME_11] >>
  `p.bp_state = q.bp_state` by metis_tac[budget_enters_unique] >>
  simp[lower_budget_point_component_equality]
QED

Theorem lower_budget_entry_point_reachable_while:
  lower_budget_entry_point vs C p /\ active_inst p.bp_fn i p.bp_state ==>
  frame_reachable_while Q vs C p.bp_stack p.bp_params p.bp_prov p.bp_taint p.bp_fn i p.bp_state
Proof
  simp[lower_budget_entry_point_def] >>
  metis_tac[frame_reachable_while_entry]
QED

Theorem lower_budget_entry_point_members:
  lower_budget_entry_point vs C p ==>
  p.bp_stack = [] /\ MEM p.bp_fn C.ctx_functions
Proof
  simp[lower_budget_entry_point_def] >> metis_tac[lookup_function_MEM]
QED

Theorem lower_budget_reachable_while_recorded:
  frame_reachable_while Q vs C stk PG G tn fn i s /\ ~vs.vs_halted ==>
  ?p history marks.
    lower_budget_entry_point vs C p /\
    lower_budget_path F (D,lo,explicit,C) p history marks
      <|bp_stack := stk; bp_params := PG; bp_prov := G;
        bp_taint := tn; bp_fn := fn; bp_state := s|> /\
    EVERY (lower_event_obeys Q) history
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule lower_budget_frame_history_while >>
  disch_then (qspecl_then [`D`, `lo`, `explicit`] mp_tac) >> simp[] >>
  disch_then (qx_choosel_then [`name`,`entry`,`lbl`,`entered`,`history`,`marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`<|bp_stack := []; bp_params := []; bp_prov := FEMPTY;
     bp_taint := entry_taint; bp_fn := entry; bp_state := entered|>`, `history`, `marks`] >>
  simp[lower_budget_entry_point_def] >> metis_tac[]
QED

Theorem lower_budget_path_reachable_while:
  !checked cfg root history marks q.
    lower_budget_path checked cfg root history marks q ==>
    !D lo explicit C Q vs.
      cfg = (D,lo,explicit,C) /\
      (!i. active_inst root.bp_fn i root.bp_state ==>
        frame_reachable_while Q vs C root.bp_stack root.bp_params
          root.bp_prov root.bp_taint root.bp_fn i root.bp_state) /\
      EVERY (lower_event_obeys Q) history ==>
      !i. active_inst q.bp_fn i q.bp_state ==>
        frame_reachable_while Q vs C q.bp_stack q.bp_params
          q.bp_prov q.bp_taint q.bp_fn i q.bp_state
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[EVERY_APPEND, lower_event_obeys_def] >>
  rpt strip_tac >> first_x_assum (qspecl_then [`Q`, `vs`] mp_tac) >> simp[] >>
  disch_then (drule_then assume_tac)
  >- metis_tac[frame_reachable_while_next]
  >- metis_tac[frame_reachable_while_block]
  >- metis_tac[frame_reachable_while_call]
  >- metis_tac[frame_reachable_while_ret]
QED

(* The replay's endpoint has the actual run's provenance and taint,
   even when the two traces choose different fuels. *)
Theorem lower_budget_path_replay_reachable_while:
  lower_budget_path replay_checked (D,lo,explicit,C) root replay rmarks q /\
  lower_budget_path actual_checked (D',lo',explicit',C) root actual amarks last_point /\
  LENGTH replay <= LENGTH actual /\
  root.bp_stack = [] /\ MEM root.bp_fn C.ctx_functions /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  (!i. active_inst root.bp_fn i root.bp_state ==>
    frame_reachable_while Q vs C root.bp_stack root.bp_params
      root.bp_prov root.bp_taint root.bp_fn i root.bp_state) /\
  EVERY (lower_event_obeys Q) actual /\
  active_inst q.bp_fn inst q.bp_state ==>
  frame_reachable_while Q vs C q.bp_stack q.bp_params
    q.bp_prov q.bp_taint q.bp_fn inst q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `lower_budget_path actual_checked _ _ actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `LENGTH replay` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`p`, `marks`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `p = q` by
    (mp_tac (Q.SPECL [`replay_checked`, `actual_checked`, `D`, `lo`, `explicit`,
      `D'`, `lo'`, `explicit'`, `C`, `root`, `replay`, `rmarks`, `q`,
      `TAKE (LENGTH (replay:lower_budget_event list)) actual`, `marks`, `p`]
      lower_budget_path_cursor_sync) >>
     simp[LENGTH_TAKE, arithmeticTheory.MIN_DEF] >> metis_tac[]) >>
  qpat_x_assum `p = q` SUBST_ALL_TAC >>
  qpat_assum `lower_budget_path actual_checked _ root (TAKE _ actual) marks q`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_reachable_while)) >>
  disch_then (qspecl_then [`D'`, `lo'`, `explicit'`, `C`, `Q`, `vs`] mp_tac) >>
  simp[EVERY_TAKE]
QED

Theorem lower_budget_replay_reachable_while:
  lower_budget_entry_point vs C root /\
  lower_budget_path replay_checked (D,lo,explicit,C) root replay rmarks q /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  frame_reachable_while Q vs C stk PG G tn fn i s /\
  (!actual marks.
     lower_budget_path F (D,lo,explicit,C) root actual marks
       <|bp_stack := stk; bp_params := PG; bp_prov := G;
         bp_taint := tn; bp_fn := fn; bp_state := s|> /\
     EVERY (lower_event_obeys Q) actual ==> LENGTH replay <= LENGTH actual) /\
  active_inst q.bp_fn inst q.bp_state ==>
  frame_reachable_while Q vs C q.bp_stack q.bp_params
    q.bp_prov q.bp_taint q.bp_fn inst q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~vs.vs_halted` by fs[lower_budget_entry_point_def] >>
  mp_tac (SPEC_ALL lower_budget_reachable_while_recorded) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`p`,`actual`,`marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `p = root` by metis_tac[lower_budget_entry_point_unique] >>
  qpat_x_assum `p = root` SUBST_ALL_TAC >>
  `LENGTH replay <= LENGTH actual` by metis_tac[] >>
  drule lower_budget_entry_point_members >> strip_tac >>
  `!i. active_inst root.bp_fn i root.bp_state ==>
    frame_reachable_while Q vs C root.bp_stack root.bp_params
      root.bp_prov root.bp_taint root.bp_fn i root.bp_state` by
    metis_tac[lower_budget_entry_point_reachable_while] >>
  drule_all lower_budget_path_replay_reachable_while >>
  disch_then ACCEPT_TAC
QED

Theorem lower_budget_replay_next:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks q /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  EVERY (lower_event_obeys Q) actual /\
  LENGTH replay < LENGTH actual ==>
  ?ev marks next i.
    lower_budget_path F (D,lo,explicit,C) root (replay ++ [ev]) marks next /\
    active_inst q.bp_fn i q.bp_state /\ Q q.bp_prov q.bp_taint q.bp_fn i q.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  qabbrev_tac `n = LENGTH (replay:lower_budget_event list)` >>
  qpat_assum `lower_budget_path F _ root actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `SUC n` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qx_choosel_then [`at_cut`, `marks`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `TAKE (SUC n) actual = TAKE n actual ++ [EL n actual]` by
    simp[TAKE_SUC_BY_TAKE, SNOC_APPEND] >>
  `lower_event_obeys Q (EL n actual)` by fs[EVERY_EL] >>
  qpat_x_assum `lower_budget_path F _ root (TAKE (SUC n) actual) marks at_cut`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [pairTheory.PAIR_EQ,
      GSYM SNOC_APPEND, SNOC_11, NOT_SNOC_NIL] o
     ONCE_REWRITE_RULE [lower_budget_path_cases] o
     PURE_ONCE_REWRITE_RULE [ASSUME ``TAKE (SUC n) actual = TAKE n actual ++ [EL n actual]``]) >>
  gvs[SNOC_APPEND, lower_event_obeys_def] >>
  `LENGTH (TAKE n actual) = LENGTH (replay:lower_budget_event list)` by
    simp[LENGTH_TAKE, Abbr `n`] >>
  drule_all_then (assume_tac o CONJUNCT1) lower_budget_path_cursor_sync >>
  gvs[] >>
  qpat_assum `_ = EL n actual` (fn eq =>
    qpat_assum `lower_budget_event_CASE (EL n actual) _ _ _`
      (assume_tac o SIMP_RULE (srw_ss()) [] o PURE_ONCE_REWRITE_RULE [GSYM eq])) >>
  qexists_tac `EL n actual` >>
  qpat_assum `_ = EL n actual` (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `Abbrev (n = _)`
    (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th])
  >- (irule_at (Pos hd) lower_budget_path_next >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_block >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_call >> simp[] >> metis_tac[])
  >- (irule_at (Pos hd) lower_budget_path_ret >> simp[] >> metis_tac[])
QED

Theorem lower_budget_replay_cut_bounds_guarded_path:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks q /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  EVERY (lower_event_obeys Q) actual /\
  (!i. active_inst q.bp_fn i q.bp_state ==> ~Q q.bp_prov q.bp_taint q.bp_fn i q.bp_state) ==>
  LENGTH actual <= LENGTH replay
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  CCONTR_TAC >> fs[arithmeticTheory.NOT_LESS_EQUAL] >>
  drule_all_then strip_assume_tac lower_budget_replay_next >> res_tac
QED
