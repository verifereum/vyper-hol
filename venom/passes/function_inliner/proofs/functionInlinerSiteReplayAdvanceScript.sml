Theory functionInlinerSiteReplayAdvance
Ancestors
  functionInlinerSiteReplayReturnFrames functionInlinerSiteShape
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteStep
  functionInlinerSiteReplayAdvanceCode
  taintAgree
  functionInlinerSiteReplayAdvanceEffects unitShapeDefs allocaFrontierBound
  lowerDloadSourceInterface ptrDiscipline
  o1PassContract unitTransformDefs
  functionInlinerSiteInv functionInlinerContract o1LowerDloadOccurrence
  o1LowerDloadJointRelation o1LowerDloadRelocationKernel frameJointTransition frameExecutionPrefix
  contextCodegenRel contextCodegenRelProps venomExecSemantics venomExecProofs
  venomInst venomInstProofs venomState venomWf lowerDloadPtrRawReachable
  finite_map list arithmetic
  singleUseExpansionSupplySim[qualified]

Triviality inl_replay_clone_active:
  inl_site_layout C C' id ist ist' site /\
  inl_clone_pc site.site_prefix s t /\ active_inst site.site_callee i s ==>
  ?j. active_inst site.site_target j t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_callee` by fs[inl_site_layout_def, LET_THM] >>
  `MEM s.vs_current_bb (fn_labels site.site_callee)` by
    (fs[active_inst_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `~MEM t.vs_current_bb (fn_labels site.site_caller) /\ t.vs_current_bb <> site.site_return`
    by (qpat_assum `inl_site_layout _ _ _ _ _ _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
        fs[inl_clone_pc_def] >> metis_tac[]) >>
  drule inl_site_selected_invoke >> strip_tac >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  drule_all inl_site_clone_active >> simp[]
QED

Triviality inl_replay_caller_active:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_caller_pc site.site_block.bb_label site.site_index site.site_return s t /\
  active_inst site.site_caller i s /\ i.inst_opcode <> PHI ==>
  ?j. active_inst site.site_target j t
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  `ALL_DISTINCT (fn_labels site.site_caller)` by fs[venomWfTheory.wf_function_def] >>
  `site.site_index < LENGTH site.site_block.bb_instructions` by decide_tac >>
  drule_all inl_site_caller_active >> strip_tac >> metis_tac[]
QED

Theorem inl_site_position_active:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_frame_position site f fs a /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode <> PHI ==>
  ?j. active_inst a.ia_fn j a.ia_state
Proof
  Cases_on `fs` >> simp[inl_site_frame_position_def] >> strip_tac
  >- (Cases_on `f.if_fn = site.site_caller` >> fs[]
      >- metis_tac[inl_replay_caller_active] >>
      qexists_tac `i` >> fs[active_inst_def] >> metis_tac[]) >>
  metis_tac[inl_replay_clone_active]
QED

Triviality inl_replay_next_position:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> INVOKE /\
  sn.vs_current_bb = f.if_state.vs_current_bb /\
  sn.vs_inst_idx = SUC f.if_state.vs_inst_idx /\
  tn.vs_current_bb = a.ia_state.vs_current_bb /\
  tn.vs_inst_idx = SUC a.ia_state.vs_inst_idx ==>
  inl_site_frame_position site (f with if_state := sn) fs (a with ia_state := tn)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fs` >> fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[] >>
  `~(f.if_state.vs_current_bb = site.site_block.bb_label /\
     f.if_state.vs_inst_idx = site.site_index)` by
    (strip_tac >>
     qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
     `ALL_DISTINCT (fn_labels site.site_caller)` by fs[venomWfTheory.wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
     `i = call` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
  drule_all inl_caller_pc_next >> simp[inl_caller_pc_def, LET_THM, next_inst_def, ADD1]
QED

(* Fetch the successor only after advancing the target PC. The fetch may
   point at the splice jump, a clone PARAM's assignment, or a clone RET's
   first instruction; those cases need no inference about the opcode. *)
Theorem inl_site_replay_next_activation:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode <> INVOKE /\
  ~is_terminator i.inst_opcode /\ ~is_terminator a.ia_inst.inst_opcode /\
  step_inst fuel C i f.if_state = OK sp /\
  step_inst tfuel C' a.ia_inst a.ia_state = OK tp /\
  active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) /\
  ni.inst_opcode <> PHI ==>
  ?b. inl_at_activation vs C' b /\ b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
      b.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
      inl_site_frame_position site
        (f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx) fs b
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `sp.vs_current_bb = f.if_state.vs_current_bb /\ tp.vs_current_bb = a.ia_state.vs_current_bb`
    by metis_tac[step_preserves_control_flow] >>
  qabbrev_tac `f' = f with if_state := sp with vs_inst_idx := SUC f.if_state.vs_inst_idx` >>
  qabbrev_tac `a' = a with ia_state := tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx` >>
  `inl_site_frame_position site f' fs a'` by
    (simp[Abbr`f'`, Abbr`a'`] >> irule inl_replay_next_position >>
     simp[] >> metis_tac[]) >>
  `active_inst f'.if_fn ni f'.if_state` by simp[Abbr`f'`] >>
  drule_all inl_site_position_active >> strip_tac >>
  qexists_tac `a' with ia_inst := j` >>
  simp[Abbr`a'`] >>
  conj_tac
  >- (fs[inl_at_activation_def] >>
      metis_tac[execution_prefix_active, execution_prefix_next]) >>
  Cases_on `fs` >> fs[inl_site_frame_position_def] >>
  IF_CASES_TAC >> fs[]
QED
