Theory functionInlinerSiteFitHistoryAlloc
Ancestors
  functionInlinerSiteFitAllocNext functionInlinerSiteFitHistoryMaps
  functionInlinerSiteFitHistory functionInlinerSiteFitBoundary functionInlinerSiteRun
  frameJointTransition o1LowerDloadOccurrence o1LowerDloadJointRelation
  finite_map list

Theorem inl_fit_live_history_alloc_next:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_fit_live_history vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) /\
  MEM i.inst_opcode [ALLOCA;DALLOCA] /\ inliner_allocation_fits vs C i s /\
  (!n owner U B HP H f fs a suspended sites dyn.
    inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    i.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
       z = alloca_size i)) /\
  (!n owner U B HP H f fs a suspended sites dyn op sz.
    inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
      n owner U B HP H f fs a suspended sites dyn /\
    occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
    i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ eval_operand op s = SOME sz ==>
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz) /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' ==>
  inl_fit_live_history vs C C' lo D site q'
Proof
  pure_rewrite_tac[inl_fit_live_history_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?n owner U B HP H f fs a ss sites dyn. _` strip_assume_tac >>
  qhdtm_assum `inl_fit_at` (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
  `i.inst_opcode = ALLOCA /\ FLOOKUP s.vs_allocas i.inst_id = NONE ==>
    a.ia_inst.inst_id NOTIN inl_paid_allocas (f::fs) /\
    (!c z. FLOOKUP a.ia_state.vs_allocas a.ia_inst.inst_id = SOME (c,z) ==>
       z = alloca_size i)` by metis_tac[] >>
  `!op sz. i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\
    eval_operand op s = SOME sz ==>
    a.ia_inst.inst_operands = [inl_map_operand f.if_var op] /\
    eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME sz` by metis_tac[] >>
  drule_all inl_fit_alloc_next_at >> strip_tac >>
  `ld_joint_erasure sites B` by
    (qhdtm_assum `inl_site_boundary`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
     first_assum ACCEPT_TAC) >>
  `~MEM owner (MAP (\u. u.of_owner) U)` by
    (qhdtm_assum `occurrence_annotation_ok`
       (mp_tac o CONJUNCT1 o PURE_REWRITE_RULE [occurrence_annotation_ok_def]) >>
     simp_tac (srw_ss()) []) >>
  drule_all inl_fit_saved_static_advance >> strip_tac >>
  qhdtm_x_assum `joint_transition`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  pure_rewrite_tac[inl_fit_live_history_def] >>
  qexistsl_tac [`n`,`owner`,`U`,`occurrence_sites_step owner B i sp`,`HP`,
    `occurrence_step owner HP H i sp`,`f'`,`fs`,`na`,`ss`,`sites'`,`dyn'`] >>
  asm_rewrite_tac[] >> irule inl_fit_history_advance >>
  qexistsl_tac [`a`,`dyn`,`sites`] >> asm_rewrite_tac[]
QED
