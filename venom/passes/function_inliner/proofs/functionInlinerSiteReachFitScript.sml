Theory functionInlinerSiteReachFit
Ancestors
  functionInlinerSiteGuard functionInlinerSiteStep functionInlinerSiteRel
  o1LowerDloadStackFrontier allocaBudgetProps venomMemProps loweringCallBudgetHistory
  loweringBudgetPathDeterminism loweringBudgetStoreRecorder lowerDloadPtrRawReachable rich_list
  unitTransformDefs venomExecSemantics venomInst venomState
  finite_map list words arithmetic

Theorem inl_guarded_step_bound[local]:
  inliner_allocation_fits vs C inst s /\
  s.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  inst.inst_opcode <> INVOKE /\ step_inst fuel C inst s = OK s' ==>
  s'.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s'.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  strip_tac >>
  `step_inst_base inst s = OK s'` by metis_tac[step_inst_non_invoke] >>
  Cases_on `inst.inst_opcode = ALLOCA`
  >- (drule_all step_inst_base_alloca_effect >>
      Cases_on `inst.inst_id IN FDOM s.vs_allocas` >> simp[] >>
      strip_tac >> gvs[inliner_allocation_fits_def, FLOOKUP_DEF] >>
      metis_tac[]) >>
  `s'.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[step_inst_base_preserves_alloca_next] >> simp[]
QED

(* A return restores the saved caller's frontier, so carry the same
   bounds on every saved frame as on the current state. *)
Theorem inl_guarded_stack_frontier[local]:
  !vs C stk PG G tn fn inst s.
    guarded_frame_reachable vs C stk PG G tn fn inst s ==>
    s.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
    EVERY (\f. f.cf_state.vs_alloca_next < dimword (:256) /\
               (ctx_has_dalloca C ==>
                f.cf_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) stk
Proof
  ho_match_mp_tac guarded_frame_reachable_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac
  >- (drule ld_enters_block_frontier >> simp[])
  >- (drule_all inl_guarded_step_bound >> simp[] >> metis_tac[])
  >- (`inst.inst_opcode <> INVOKE` by
        (strip_tac >> gvs[is_terminator_def]) >>
      drule_all inl_guarded_step_bound >>
      drule ld_enters_block_frontier >> simp[] >> metis_tac[])
  >- (drule ld_enters_block_frontier >>
      drule ld_setup_callee_frontier >> simp[] >> metis_tac[]) >>
  drule ld_return_frontier >> gvs[]
QED

Theorem inl_reach_guarded_frontier:
  guarded_frame_reachable vs C stk PG G tn fn inst s ==>
  s.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> s.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  metis_tac[inl_guarded_stack_frontier]
QED

Theorem inl_budget_path_frontiers:
  !checked cfg root history marks point.
    lower_budget_path checked cfg root history marks point ==>
    !D lo explicit C vs.
      cfg = (D,lo,explicit,C) /\
      root.bp_state.vs_alloca_next < dimword (:256) /\
      (ctx_has_dalloca C ==> root.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
      EVERY (\f. f.cf_state.vs_alloca_next < dimword (:256) /\
                 (ctx_has_dalloca C ==>
                  f.cf_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) root.bp_stack /\
      EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) history ==>
      point.bp_state.vs_alloca_next < dimword (:256) /\
      (ctx_has_dalloca C ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
      EVERY (\f. f.cf_state.vs_alloca_next < dimword (:256) /\
                 (ctx_has_dalloca C ==>
                  f.cf_state.vs_alloca_next <= w2n vs.vs_initial_fmp)) point.bp_stack
Proof
  ho_match_mp_tac lower_budget_path_ind >> rpt conj_tac >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  gvs[EVERY_APPEND,lower_event_obeys_def] >>
  first_x_assum (qspec_then `vs` mp_tac) >> simp[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS)
  >- (drule_all_then strip_assume_tac inl_guarded_step_bound >> simp[])
  >- (`i.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >>
      drule_all_then strip_assume_tac inl_guarded_step_bound >>
      drule ld_enters_block_frontier >> simp[])
  >- (drule ld_enters_block_frontier >> drule ld_setup_callee_frontier >> simp[])
  >> drule ld_return_frontier >> simp[]
QED

Theorem inl_budget_replay_frame:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay <= LENGTH actual /\ EVERY (lower_event_obeys Q) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  frame_reachable_while Q vs C point.bp_stack point.bp_params
    point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  `!j. active_inst root.bp_fn j root.bp_state ==>
    frame_reachable_while Q vs C root.bp_stack root.bp_params
      root.bp_prov root.bp_taint root.bp_fn j root.bp_state` by
    metis_tac[lower_budget_entry_point_reachable_while] >>
  drule_all_then ACCEPT_TAC lower_budget_path_replay_reachable_while
QED

Theorem inl_budget_replay_alloca_reach:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay <= LENGTH actual /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  guarded_frame_reachable vs C point.bp_stack point.bp_params
    point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s`]
    (SPEC_ALL inl_budget_replay_frame)) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (mp_tac o MATCH_MP (SPEC_ALL inl_frame_reachable_while_guarded)) >>
  simp[]
QED

Theorem inl_budget_replay_guard:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay < LENGTH actual /\ EVERY (lower_event_obeys Q) actual /\
  active_inst point.bp_fn i point.bp_state ==>
  Q point.bp_prov point.bp_taint point.bp_fn i point.bp_state
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  `MEM point.bp_fn C.ctx_functions` by metis_tac[lower_budget_path_current_fn_mem] >>
  drule_all lower_budget_replay_next >> strip_tac >>
  metis_tac[active_inst_block_lookup,optionTheory.SOME_11]
QED

Theorem inl_budget_replay_allocation_fit:
  lower_budget_entry_point vs C root /\
  (!f. MEM f C.ctx_functions ==> ALL_DISTINCT (fn_labels f)) /\
  lower_budget_path F (D,lo,explicit,C) root actual amarks last_point /\
  lower_budget_path F (D,lo,explicit,C) root replay rmarks point /\
  LENGTH replay < LENGTH actual /\
  EVERY (lower_event_obeys (\G tn fn i s. inliner_allocation_fits vs C i s)) actual /\
  vs.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  active_inst point.bp_fn i point.bp_state ==>
  inliner_allocation_fits vs C i point.bp_state /\
  point.bp_state.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C ==> point.bp_state.vs_alloca_next <= w2n vs.vs_initial_fmp)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then strip_assume_tac lower_budget_entry_point_members >>
  `root.bp_state.vs_alloca_next = vs.vs_alloca_next` by
    (qpat_assum `lower_budget_entry_point vs C root` mp_tac >>
     PURE_REWRITE_TAC [lower_budget_entry_point_def] >> strip_tac >>
     drule ld_enters_block_frontier >> simp[]) >>
  qpat_assum `lower_budget_path F _ root actual _ _`
    (mp_tac o MATCH_MP (SPEC_ALL lower_budget_path_take)) >>
  disch_then (qspec_then `LENGTH (replay:lower_budget_event list)` mp_tac) >>
  impl_tac >- decide_tac >>
  disch_then (qx_choosel_then [`at_cut`, `marks`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `at_cut = point` by
    (irule (cj 1 lower_budget_path_cursor_sync) >>
     qexistsl_tac [`D`,`D`,`F`,`F`,`C`,`explicit`,`explicit`,
       `TAKE (LENGTH (replay:lower_budget_event list)) actual`,`replay`,
       `lo`,`lo`,`marks`,`rmarks`,`root`] >>
     simp[LENGTH_TAKE] >> decide_tac) >>
  qpat_x_assum `at_cut = point` SUBST_ALL_TAC >>
  qpat_assum `lower_budget_path F _ root (TAKE _ actual) marks point`
    (mp_tac o MATCH_MP (SPEC_ALL inl_budget_path_frontiers)) >>
  disch_then (qspecl_then [`D`,`lo`,`explicit`,`C`,`vs`] mp_tac) >>
  impl_tac >- simp[EVERY_TAKE] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[] >>
  mp_tac (BETA_RULE (Q.INST
    [`Q` |-> `\G tn fn i s. inliner_allocation_fits vs C i s`]
    (SPEC_ALL inl_budget_replay_guard))) >>
  asm_rewrite_tac[]
QED

(* A cached target allocation covers a fresh source allocation only if
   its cache entry has the right size and is still unpaid. *)
Theorem inl_reach_source_fit:
  inl_R lo D tn sites dyn clone_ids (f::fs) t /\
  t.vs_alloca_next < dimword (:256) /\
  (ctx_has_dalloca C' ==> t.vs_alloca_next <= w2n vs.vs_initial_fmp) /\
  inliner_allocation_fits vs C' target t /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inst.inst_opcode = target.inst_opcode /\
  (inst.inst_opcode = ALLOCA ==> alloca_size inst = alloca_size target) /\
  (inst.inst_opcode = ALLOCA /\
   FLOOKUP f.if_state.vs_allocas inst.inst_id = NONE /\
   FLOOKUP t.vs_allocas target.inst_id <> NONE ==>
   (?b. FLOOKUP t.vs_allocas target.inst_id = SOME (b,alloca_size inst)) /\
   target.inst_id NOTIN inl_paid_allocas (f::fs)) /\
  (inst.inst_opcode = DALLOCA ==>
   !sz_op sz. inst.inst_operands = [sz_op] /\
              eval_operand sz_op f.if_state = SOME sz ==>
     ?top tsz. target.inst_operands = [top] /\ eval_operand top t = SOME tsz /\
               venomLayout$ceil32 (w2n sz) = venomLayout$ceil32 (w2n tsz)) ==>
  inliner_allocation_fits vs C inst f.if_state
Proof
  strip_tac >> simp[inliner_allocation_fits_def] >> conj_tac
  >- (strip_tac >>
      Cases_on `FLOOKUP t.vs_allocas target.inst_id = NONE`
      >- (drule inl_R_alloca_next >> strip_tac >>
          Cases_on `ctx_has_dalloca C` >>
          gvs[inliner_allocation_fits_def] >> decide_tac) >>
      `?b. FLOOKUP t.vs_allocas target.inst_id = SOME (b,alloca_size inst)` by
        metis_tac[] >>
      `target.inst_id NOTIN inl_paid_allocas (f::fs)` by metis_tac[] >>
      `inl_frontier (f::fs) f.if_state t` by fs[inl_R_def] >>
      drule_all inl_frontier_cached_alloca >> strip_tac >>
      Cases_on `ctx_has_dalloca C` >> gvs[] >> decide_tac) >>
  simp[dalloca_no_wrap_def] >> rpt strip_tac >>
  `w2n f.if_state.vs_fmp <= w2n t.vs_fmp` by fs[inl_R_def] >>
  `?top tsz. target.inst_operands = [top] /\ eval_operand top t = SOME tsz /\
             venomLayout$ceil32 (w2n sz) = venomLayout$ceil32 (w2n tsz)` by metis_tac[] >>
  `w2n t.vs_fmp + venomLayout$ceil32 (w2n tsz) < dimword (:256)` by
    (fs[inliner_allocation_fits_def, dalloca_no_wrap_def] >> decide_tac) >>
  decide_tac
QED
