Theory functionInlinerSiteReplayAdvance
Ancestors
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteStep
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReplayAdvanceBlock
  functionInlinerSiteReplayAdvanceAllocation functionInlinerSiteReplayAdvanceLayout taintAgree
  functionInlinerSiteReplayAdvanceEffects functionInlinerSiteReplayAdvanceOrdinary unitShapeDefs allocaFrontierBound
  lowerDloadSourceInterface ptrDiscipline functionInlinerSiteReplayAdvanceResume
  functionInlinerSiteReplayResume o1PassContract unitTransformDefs
  functionInlinerSiteInv functionInlinerContract o1LowerDloadOccurrence
  o1LowerDloadJointRelation o1LowerDloadRelocationKernel frameJointTransition frameExecutionPrefix
  contextCodegenRel contextCodegenRelProps venomExecSemantics venomExecProofs
  venomInst venomInstProofs venomState venomWf lowerDloadPtrRawReachable
  finite_map list arithmetic

(* Changing the active PC, or growing the maps, does not alter a suspended
   target INVOKE's callee and entry state. *)
Theorem inl_saved_activations_advance:
  !suspended stk U child child'.
    inl_saved_activations vs C lo D site sites dyn child stk U suspended /\
    child'.ia_fn = child.ia_fn /\ child'.ia_entry = child.ia_entry /\
    sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
    inl_saved_activations vs C lo D site sites' dyn' child' stk U suspended
Proof
  Induct >> simp[inl_saved_activations_def] >>
  gen_tac >> PairCases_on `h` >> simp[inl_saved_activations_def] >>
  rpt gen_tac >> strip_tac >>
  qexistsl_tac [`cf`, `stk'`, `ofr`, `U'`, `tn`, `sites0`, `dyn0`] >>
  `inl_target_call C h2 child'` by fs[inl_target_call_def] >>
  `sites0 SUBMAP sites' /\ dyn0 SUBMAP dyn'` by metis_tac[SUBMAP_TRANS] >>
  simp[] >>
  Cases_on `h1` >> fs[] >- metis_tac[] >>
  rename1 `case rest of [] => _ | _ => _` >>
  Cases_on `rest` >> fs[] >> metis_tac[]
QED

Theorem inl_param_values_extend_maps:
  inl_param_values sites dyn HP PG ps qs /\ sites SUBMAP sites' /\ dyn SUBMAP dyn' ==>
  inl_param_values sites' dyn' HP PG ps qs
Proof
  simp[inl_param_values_def] >> strip_tac >>
  rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `inl_value_agree sites dyn hp pg _ _ _` >>
  Cases_on `hp` >- (Cases_on `pg` >> simp[inl_value_agree_def, pairTheory.UNCURRY] >>
    PairCases_on `x` >> simp[inl_value_agree_def] >> metis_tac[SUBMAP_FLOOKUP_EQN]) >>
  simp[inl_value_agree_def, ld_value_agree_def] >> metis_tac[SUBMAP_FLOOKUP_EQN]
QED

(* The occurrence must be the one obtained by stepping the input annotation,
   not a fresh annotation inferred from the same raw successor. *)
Triviality inl_replay_next_occurrence:
  inl_occurrence_at vs C (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel post)) q' ==>
  inl_occurrence_at vs C q' n owner U (occurrence_sites_step owner B i post) HP
    (occurrence_step owner HP H i post)
Proof
  strip_tac >> gvs[joint_transition_ordinary, inl_occurrence_at_def] >>
  irule occ_frame_reachable_next >> metis_tac[]
QED

Triviality inl_replay_block_occurrence:
  inl_occurrence_at vs C (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel post)) q' ==>
  inl_occurrence_at vs C q' n owner U B HP (entry_prov fn post H)
Proof
  strip_tac >> gvs[joint_transition_block_iff, inl_occurrence_at_def] >>
  irule occ_frame_reachable_block >> metis_tac[]
QED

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
  qpat_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions /\
   (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    fs[get_instruction_def, AllCaseEqs()] >>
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

Triviality inl_replay_next_available:
  inl_available ren s t /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  inst_wf i /\ inst_wf j /\ i.inst_opcode <> PHI /\ j.inst_opcode <> PHI /\
  ~is_terminator i.inst_opcode /\ ~is_terminator j.inst_opcode /\
  j.inst_outputs = MAP ren i.inst_outputs ==>
  inl_available ren sp tp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `FDOM sp.vs_vars = FDOM s.vs_vars UNION set i.inst_outputs /\
   FDOM tp.vs_vars = FDOM t.vs_vars UNION set j.inst_outputs` by
    metis_tac[step_inst_base_fdom] >>
  `sp.vs_labels = s.vs_labels /\ tp.vs_labels = t.vs_labels` by
    metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all] >>
  fs[inl_available_def, lookup_var_def, FLOOKUP_DEF, MEM_MAP,
     optionTheory.IS_SOME_EXISTS, AllCaseEqs()] >> metis_tac[optionTheory.NOT_NONE_SOME]
QED

(* Relocation has established the relation on the post-step states but
   has not consumed the successor fetch. Assemble the boundary only after
   the successor is shown to be the active instruction of this activation. *)
Theorem inl_site_replay_next_pack:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' /\
  (!ni. active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
        ni.inst_opcode <> PHI) /\
  ~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE /\
  step_inst_base a.ia_inst a.ia_state = OK tp /\
  inl_R lo D (step_taint i s sp tn) sites' dyn' (inl_site_clone_ids site)
    ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
       if_prov := step_prov PG G i sp; if_tvar := (step_taint i s sp tn).t_var|>)::fs) tp /\
  inl_available f.if_var sp tp /\
  EVERY (\g. inl_available g.if_var g.if_state tp) fs /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp ==>
  ?f' b. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    inl_site_boundary vs C C' lo D site q' n owner U
    (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp)
    f' fs b suspended sites' dyn'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_occurrence_at vs C (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H` by
    fs[inl_occurrence_at_def, inl_site_boundary_def] >>
  drule_all inl_replay_next_occurrence >> strip_tac >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK tp` by simp[step_inst_non_invoke] >>
  `inst'.inst_opcode <> PHI /\ active_inst f.if_fn i f.if_state /\
   step_inst fuel C i f.if_state = OK sp /\
   active_inst f.if_fn inst' (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx)` by
    metis_tac[] >>
  drule_all inl_site_replay_next_activation >> strip_tac >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `f0 = f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
       if_prov := step_prov PG G i sp; if_tvar := (step_taint i s sp tn).t_var|>` >>
  qexistsl_tac [`f0 with if_state := sn`, `b`] >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  fs[inl_site_boundary_def, inl_occurrence_at_def] >>
  `sp.vs_inst_idx = s.vs_inst_idx /\ tp.vs_inst_idx = a.ia_state.vs_inst_idx /\
   sp.vs_params = s.vs_params /\ tp.vs_params = a.ia_state.vs_params` by
    metis_tac[step_preserves_control_flow, step_preserves_params] >>
  `inl_R lo D (step_taint i s sp tn) sites' dyn' (inl_site_clone_ids site)
    ((f0 with if_state := sn)::fs) (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by
    (qpat_assum `inl_R _ _ _ sites' dyn' _ _ _` (mp_tac o MATCH_MP inl_R_next_inst) >>
     simp[Abbr`sn`, Abbr`f0`, next_inst_def, ADD1]) >>
  `inl_site_frame_position site (f0 with if_state := sn) fs b` by
    (Cases_on `fs` >> Cases_on `f.if_fn = site.site_caller` >>
     gvs[Abbr`f0`, Abbr`sn`, inl_site_frame_position_def]) >>
  `inl_available f0.if_var sn b.ia_state /\
   EVERY (\g. inl_available g.if_var g.if_state b.ia_state) fs` by
    (simp[Abbr`f0`, Abbr`sn`, EVERY_MEM, inl_available_def, lookup_var_def] >>
     fs[EVERY_MEM, inl_available_def, lookup_var_def] >> metis_tac[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn' sn b.ia_state` by
    (qpat_assum `b.ia_state = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `inl_dynamic_geometry _ dyn' sp tp` mp_tac >>
     simp_tac (bool_ss) [Abbr`sn`, inl_dynamic_geometry_def, venom_state_accfupds] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `(fs = [] ==> inl_param_values sites' dyn' HP PG sn.vs_params b.ia_state.vs_params)` by
    (simp[Abbr`sn`] >> metis_tac[inl_param_values_extend_maps]) >>
  `!xs Us. inl_saved_activations vs C' lo D site sites dyn a xs Us suspended ==>
           inl_saved_activations vs C' lo D site sites' dyn' b xs Us suspended` by
    (rpt strip_tac >> irule inl_saved_activations_advance >> metis_tac[]) >>
  Cases_on `fs` >> gvs[Abbr`f0`] >>
  TRY (rename1 `case rest of [] => _ | _ => _` >> Cases_on `rest` >> gvs[]) >>
  asm_rewrite_tac[] >> rpt conj_tac >> asm_rewrite_tac[] >>
  TRY (first_x_assum irule >> asm_rewrite_tac[]) >>
  metis_tac[inl_param_values_extend_maps]
QED

Triviality inl_replay_ordinary_pack:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' /\
  i.inst_opcode <> PHI /\ a.ia_inst.inst_opcode <> PHI /\
  ~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE /\
  inst_wf a.ia_inst /\ a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  step_inst_base a.ia_inst a.ia_state = OK tp /\
  inl_R lo D (step_taint i s sp tn) sites' dyn' (inl_site_clone_ids site)
    ((f with <|if_state := sp; if_occ := occurrence_step owner HP H i sp;
       if_prov := step_prov PG G i sp; if_tvar := (step_taint i s sp tn).t_var|>)::rest) tp /\
  sites SUBMAP sites' /\ dyn SUBMAP dyn' /\
  ld_joint_erasure sites' (occurrence_sites_step owner B i sp) /\
  ld_joint_geometry sites' (FEMPTY : (num # num) |-> (num # num)) lo
    (owner::MAP (\u. u.of_owner) U) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites'
    (FEMPTY : (num # num) |-> (num # num))) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn' sp tp ==>
  ?f' b. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    inl_site_boundary vs C C' lo D site q' n owner U
    (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp)
    f' rest b suspended sites' dyn'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  qpat_assum `EVERY _ (f::rest)` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  `inl_available f.if_var s a.ia_state` by metis_tac[] >>
  `inl_available f.if_var sp tp` by metis_tac[inl_replay_next_available] >>
  `EVERY (\g. inl_available g.if_var g.if_state tp) rest` by
    (`FDOM tp.vs_vars = FDOM a.ia_state.vs_vars UNION set a.ia_inst.inst_outputs /\
      tp.vs_labels = a.ia_state.vs_labels` by
       metis_tac[step_inst_base_fdom, venomInstProofs1Theory.step_inst_base_preserves_all] >>
     fs[EVERY_MEM, inl_available_def, lookup_var_def, FLOOKUP_DEF] >>
     rpt strip_tac >> res_tac >>
     Cases_on `g.if_var v IN FDOM a.ia_state.vs_vars` >> fs[]) >>
  `!ni. active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) ==>
        ni.inst_opcode <> PHI` by metis_tac[inl_advance_next_nonphi] >>
  drule_all inl_site_replay_next_pack >> simp[]
QED

(* Most ordinary effects do not change either allocation map. *)
Triviality inl_site_replay_fixed_effect:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_shape_ok C /\ mem_inv raw_mem_ok C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' /\
  ~MEM i.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET] /\
  ~MEM a.ia_inst.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET; INVOKE] /\
  ~is_terminator a.ia_inst.inst_opcode /\ inst_wf a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f rest HP PG i
    (OK sp) (step_inst_base a.ia_inst a.ia_state) ==>
  ?f' b. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    inl_site_boundary vs C C' lo D site q' n owner U B HP
    (occurrence_step owner HP H i sp) f' rest b suspended sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  qpat_x_assum `inl_effect_result _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[inl_effect_result_def, LET_THM] >> strip_tac >>
  `sp.vs_fmp = s.vs_fmp /\ t.vs_fmp = a.ia_state.vs_fmp` by
    (fs[] >> metis_tac[step_inst_base_OK_fmp_frame]) >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sp t` by
    (qpat_assum `inl_dynamic_geometry _ _ s _` mp_tac >>
     pure_rewrite_tac[inl_dynamic_geometry_def] >> asm_simp_tac bool_ss []) >>
  `occurrence_sites_step owner B i sp = B /\ sites SUBMAP sites /\ dyn SUBMAP dyn` by
    fs[occurrence_sites_step_def, SUBMAP_REFL] >>
  `ld_joint_erasure sites (occurrence_sites_step owner B i sp)` by simp[] >>
  `i.inst_opcode <> PHI /\ a.ia_inst.inst_opcode <> PHI /\ a.ia_inst.inst_opcode <> INVOKE` by fs[] >>
  drule_all inl_replay_ordinary_pack >> simp[]
QED

Theorem inl_site_replay_dalloca:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_site_inv D C vs ist /\ o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inlined_dallocas_fit vs C' /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' /\ i.inst_opcode = DALLOCA ==>
  ?f' b dyn'. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\ dyn SUBMAP dyn' /\
    inl_site_boundary vs C C' lo D site q' n owner U B HP
    (occurrence_step owner HP H i sp) f' rest b suspended sites dyn'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  drule_all inl_advance_dalloca_effect >> strip_tac >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs` by fs[inliner_site_inv_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all inl_advance_source_code >> strip_tac >>
  `wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
   ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\ ~is_param_opcode i.inst_opcode` by
    simp[is_param_opcode_def] >>
  drule_all inl_site_replay_value_code >> strip_tac >>
  `inst_wf a.ia_inst` by
    (qpat_x_assum `inst_wf i` mp_tac >> fs[inst_wf_def, inl_operands_mapped_def]) >>
  `i.inst_opcode <> PHI /\ a.ia_inst.inst_opcode <> PHI /\
   ~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE /\
   sites SUBMAP sites /\ ld_joint_erasure sites (occurrence_sites_step owner B i sp)` by
    simp[is_terminator_def, occurrence_sites_step_def, SUBMAP_REFL] >>
  drule_all inl_replay_ordinary_pack >> simp[occurrence_sites_step_def] >> metis_tac[]
QED

Theorem inl_site_replay_alloca:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inliner_site_inv D C vs ist /\ o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  lo <= vs.vs_alloca_next /\ inlined_frames_fit vs C /\ inlined_frames_fit vs C' /\
  (ctx_has_dalloca C ==> ctx_has_dalloca C') /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginOrdinary fuel sp)) q' /\ i.inst_opcode = ALLOCA ==>
  ?f' b sites'. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\ sites SUBMAP sites' /\
    inl_site_boundary vs C C' lo D site q' n owner U
    (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp)
    f' rest b suspended sites' dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
  `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
  drule_all inl_advance_alloca_effect >> strip_tac >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs` by fs[inliner_site_inv_def] >>
  `i.inst_opcode <> PHI /\ a.ia_inst.inst_opcode <> PHI /\
   ~is_terminator a.ia_inst.inst_opcode /\ a.ia_inst.inst_opcode <> INVOKE /\
   dyn SUBMAP dyn` by simp[is_terminator_def, SUBMAP_REFL] >>
  drule_all inl_replay_ordinary_pack >> metis_tac[]
QED

Triviality inl_replay_phi_entry_fields:
  !instrs s t. eval_phis s instrs = OK t ==>
    t.vs_fmp = s.vs_fmp /\ t.vs_params = s.vs_params
Proof
  Induct >> simp[eval_phis_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[update_var_def] >> metis_tac[]
QED

Triviality inl_replay_enter_fields:
  enters_block fn (jump_to lbl s) t ==>
  t.vs_fmp = s.vs_fmp /\ t.vs_params = s.vs_params /\ t.vs_halted = s.vs_halted
Proof
  simp[enters_block_def, jump_to_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule inl_replay_phi_entry_fields >> drule eval_phis_preserves_halted >> simp[]
QED

Triviality inl_replay_first_nonphi:
  !xs. phi_prefix_length xs < LENGTH xs ==>
       (EL (phi_prefix_length xs) xs).inst_opcode <> PHI
Proof
  Induct >> simp[phi_prefix_length_def] >> gen_tac >>
  Cases_on `h.inst_opcode = PHI` >> simp[]
QED

Triviality inl_replay_enter_nonphi:
  ALL_DISTINCT (fn_labels fn) /\ enters_block fn s t /\ active_inst fn i t ==>
  i.inst_opcode <> PHI
Proof
  strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
  gvs[enters_block_def, AllCaseEqs()] >>
  drule eval_phis_preserves_current_bb >> strip_tac >>
  fs[get_instruction_def, AllCaseEqs()] >>
  metis_tac[inl_replay_first_nonphi, optionTheory.SOME_11]
QED

Theorem inl_site_replay_block_pack:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  wf_function fn /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel (jump_to l s))) q' /\
  enters_block fn (jump_to l s) sn /\
  is_terminator a.ia_inst.inst_opcode /\
  step_inst_base a.ia_inst a.ia_state = OK (jump_to k a.ia_state) /\
  enters_block a.ia_fn (jump_to k a.ia_state) t /\
  inl_site_frame_position site (f with if_state := sn) rest (a with ia_state := t) /\
  inl_R lo D (entry_taint_vars fn (jump_to l s) tn) sites dyn (inl_site_clone_ids site)
    ((f with <|if_state := sn;
       if_occ := entry_prov fn (jump_to l s) H;
       if_prov := entry_prov fn (jump_to l s) G;
       if_tvar := (entry_taint_vars fn (jump_to l s) tn).t_var|>)::rest) t /\
  inl_available f.if_var sn t /\ EVERY (\g. inl_available g.if_var g.if_state t) rest ==>
  ?f' b. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    inl_site_boundary vs C C' lo D site q' n owner U B HP
    (entry_prov fn (jump_to l s) H) f' rest b suspended sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_occurrence_at vs C (JointConfig stk PG G tn fn i s oms om hs h) n owner U B HP H` by
    fs[inl_occurrence_at_def, inl_site_boundary_def] >>
  drule_all inl_replay_block_occurrence >> strip_tac >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `s1 = sn` by gvs[enters_block_def, AllCaseEqs()] >>
  qpat_x_assum `s1 = sn` SUBST_ALL_TAC >>
  `inst'.inst_opcode <> PHI` by metis_tac[inl_replay_enter_nonphi, wf_function_def] >>
  qabbrev_tac `f1 = f with if_state := sn` >>
  qabbrev_tac `a1 = a with ia_state := t` >>
  `?j. active_inst a1.ia_fn j a1.ia_state` by
    (`active_inst f1.if_fn inst' f1.if_state` by simp[Abbr`f1`] >>
     drule_all inl_site_position_active >> simp[]) >>
  qabbrev_tac `b = a1 with ia_inst := j` >>
  `inl_at_activation vs C' b` by
    (`a.ia_inst.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
     `~(jump_to k a.ia_state).vs_halted` by
       (`~s.vs_halted` by fs[jump_to_def] >>
        qpat_assum `inl_R _ _ tn _ _ _ _ _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
        simp[jump_to_def] >> metis_tac[]) >>
     fs[Abbr`b`, Abbr`a1`, inl_at_activation_def] >>
     `active_inst a.ia_fn a.ia_inst a.ia_state` by
       (drule execution_prefix_active >> simp[]) >>
     irule execution_prefix_block >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`0`, `a.ia_inst`, `jump_to k a.ia_state`, `a.ia_state`] >>
     simp[step_inst_non_invoke] >> simp[jump_to_def]) >>
  `sn.vs_fmp = s.vs_fmp /\ t.vs_fmp = a.ia_state.vs_fmp /\
   sn.vs_params = s.vs_params /\ t.vs_params = a.ia_state.vs_params` by
    metis_tac[inl_replay_enter_fields] >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn sn t` by
    (qpat_x_assum `inl_dynamic_geometry _ dyn s _` mp_tac >>
     asm_rewrite_tac[inl_dynamic_geometry_def]) >>
  `!xs Us. inl_saved_activations vs C' lo D site sites dyn a xs Us suspended ==>
           inl_saved_activations vs C' lo D site sites dyn b xs Us suspended` by
    (rpt strip_tac >> irule inl_saved_activations_advance >>
     qexistsl_tac [`a`, `dyn`, `sites`] >> simp[Abbr`b`, Abbr`a1`, SUBMAP_REFL]) >>
  qexistsl_tac [`f1 with <|if_occ := entry_prov fn (jump_to l s) H;
       if_prov := entry_prov fn (jump_to l s) G;
       if_tvar := (entry_taint_vars fn (jump_to l s) tn).t_var|>`, `b`] >>
  qpat_x_assum `q' = _` SUBST_ALL_TAC >>
  fs[inl_site_boundary_def, inl_occurrence_at_def, Abbr`f1`, Abbr`b`, Abbr`a1`] >>
  Cases_on `rest` >> gvs[inl_site_frame_position_def] >>
  TRY (Cases_on `f.if_fn = site.site_caller` >> gvs[]) >>
  TRY (rename1 `case tail of [] => _ | _ => _` >> Cases_on `tail` >> gvs[]) >>
  metis_tac[]
QED

Theorem inl_site_replay_block:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h)
    (SOME (OriginBlock fuel post)) q' ==>
  ?f' b. b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    inl_site_boundary vs C C' lo D site q' n owner U B HP
    (entry_prov fn post H) f' rest b suspended sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?lbl. fn_entry_label site.site_callee = SOME lbl` by
    (`wf_function site.site_callee` by fs[inl_site_layout_def, LET_THM] >>
     fs[wf_function_def, fn_has_entry_def, fn_entry_label_def] >>
     Cases_on `site.site_callee.fn_blocks` >> fs[entry_block_def]) >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_block_iff]) >>
  `step_inst_base i s = OK post` by
    (`i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >> fs[step_inst_non_invoke]) >>
  drule_all inl_advance_block_effect >> strip_tac >>
  qpat_x_assum `post = jump_to _ _` SUBST_ALL_TAC >>
  drule_all inl_site_replay_block_pack >> simp[]
QED

(* Assemble advancing replay once an ordinary instruction's local effect has
   been established. Allocation and block-entry steps need no such premise. *)
Theorem inl_site_replay_advance_pack:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\
  inlined_frames_fit vs C /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a rest ss stk U sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev q' /\
  ((?fuel post. ev = SOME (OriginBlock fuel post)) \/
   (?fuel sp. ev = SOME (OriginOrdinary fuel sp) /\
     (i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA ==>
       ~MEM i.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET] /\
       ~MEM a.ia_inst.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET; INVOKE] /\
       ~is_terminator a.ia_inst.inst_opcode /\ inst_wf a.ia_inst /\
       a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
       inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f rest HP PG i
         (OK sp) (step_inst_base a.ia_inst a.ia_state)))) ==>
  ?B' H' f' b sites' dyn'.
    inl_site_boundary vs C C' lo D site q' n owner U B' HP H' f' rest b ss sites' dyn' /\
    inl_joint_resume vs C C' lo D site q' U b rest ss sites' dyn' /\
    (case q' of JointConfig stk' PG' G' tn' fn' i' s' oms' om' hs' h' =>
      occurrence_annotation_ok (dyn_floor C vs) n owner U B' HP H' stk' PG' G' s')
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `?lbl. fn_entry_label site.site_callee = SOME lbl` by
    (`wf_function site.site_callee` by fs[inl_site_layout_def, LET_THM] >>
     fs[wf_function_def, fn_has_entry_def, fn_entry_label_def] >>
     Cases_on `site.site_callee.fn_blocks` >> fs[entry_block_def]) >>
  qpat_x_assum `(?fuel post. ev = SOME (OriginBlock fuel post)) \/ _`
    (DISJ_CASES_THEN strip_assume_tac) >> gvs[]
  >- (drule_all inl_site_replay_block >> strip_tac >>
      drule_all inl_advance_resume_block >> strip_tac >> metis_tac[]) >>
  `inliner_shape_ok C /\ mem_inv raw_mem_ok C vs` by fs[inliner_site_inv_def] >>
  Cases_on `i.inst_opcode = ALLOCA`
  >- (`lo <= vs.vs_alloca_next /\ (ctx_has_dalloca C ==> ctx_has_dalloca C')` by
        (fs[ptr_discipline_def] >> metis_tac[inl_site_layout_dalloca]) >>
      drule_all inl_site_replay_alloca >> strip_tac >>
      `dyn SUBMAP dyn` by simp[SUBMAP_REFL] >>
      drule_all inl_advance_resume_ordinary >> strip_tac >> metis_tac[]) >>
  Cases_on `i.inst_opcode = DALLOCA`
  >- (drule_all inl_site_replay_dalloca >> strip_tac >>
      `sites SUBMAP sites /\ occurrence_sites_step owner B i sp = B` by
        simp[SUBMAP_REFL, occurrence_sites_step_def] >>
      `inl_site_boundary vs C C' lo D site q' n owner U
         (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp)
         f' rest b ss sites dyn'` by simp[] >>
      drule_all inl_advance_resume_ordinary >> strip_tac >> metis_tac[]) >>
  `~MEM i.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET] /\
   ~MEM a.ia_inst.inst_opcode [PHI; ALLOCA; DALLOCA; SETFMP; DRET; INVOKE] /\
   ~is_terminator a.ia_inst.inst_opcode /\ inst_wf a.ia_inst /\
   a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
   inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f rest HP PG i
      (OK sp) (step_inst_base a.ia_inst a.ia_state)` by simp[] >>
  drule_all inl_site_replay_fixed_effect >> strip_tac >>
  `sites SUBMAP sites /\ dyn SUBMAP dyn /\ occurrence_sites_step owner B i sp = B` by
    simp[SUBMAP_REFL, occurrence_sites_step_def] >>
  `inl_site_boundary vs C C' lo D site q' n owner U
     (occurrence_sites_step owner B i sp) HP (occurrence_step owner HP H i sp)
     f' rest b ss sites dyn` by simp[] >>
  drule_all inl_advance_resume_ordinary >> strip_tac >> metis_tac[]
QED

(* The selected prefix excludes a cut-safe forwarding head.  Ordinary
   instructions are replayed at their actual annotated boundary, while a
   block edge enters the next target block and completes its PHI prefix. *)
Theorem inl_site_replay_advance:
  inl_site_layout C C' id ist ist' site /\ inliner_site_inv D C vs ist /\
  o1_run_state_ok vs /\ ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs /\
  inlined_frames_fit vs C /\ inlined_frames_fit vs C' /\ inlined_dallocas_fit vs C' /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a ss sites dyn /\
  inl_joint_resume vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h) U a rest ss sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev q' /\
  ((?fuel post. ev = SOME (OriginBlock fuel post)) \/ (?fuel post. ev = SOME (OriginOrdinary fuel post))) /\
  ~(?bb sz. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            revert_forward_pair bb s.vs_inst_idx (s.vs_inst_idx+sz) /\ rfp_cut_safe_at fn s) ==>
  ?B' H' f' b sites' dyn'.
    inl_site_boundary vs C C' lo D site q' n owner U B' HP H' f' rest b ss sites' dyn' /\
    inl_joint_resume vs C C' lo D site q' U b rest ss sites' dyn' /\
    (case q' of JointConfig stk' PG' G' tn' fn' i' s' oms' om' hs' h' =>
      occurrence_annotation_ok (dyn_floor C vs) n owner U B' HP H' stk' PG' G' s')
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inl_replay_resume vs C C' lo D site a rest ss stk U sites dyn` by fs[inl_joint_resume_def] >>
  qpat_x_assum `(?fuel post. ev = SOME (OriginBlock fuel post)) \/ _` (DISJ_CASES_THEN strip_assume_tac)
  >- (irule inl_site_replay_advance_pack >> metis_tac[]) >>
  qpat_x_assum `ev = SOME (OriginOrdinary _ _)` SUBST_ALL_TAC >>
  rename1 `joint_transition C _ (SOME (OriginOrdinary fuel sp)) q'` >>
  `i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA ==>
   ~MEM i.inst_opcode [PHI;ALLOCA;DALLOCA;SETFMP;DRET] /\
   ~MEM a.ia_inst.inst_opcode [PHI;ALLOCA;DALLOCA;SETFMP;DRET;INVOKE] /\
   ~is_terminator a.ia_inst.inst_opcode /\ inst_wf a.ia_inst /\
   a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
   inl_effect_result lo D tn sites dyn (inl_site_clone_ids site) f rest HP PG i
     (OK sp) (step_inst_base a.ia_inst a.ia_state)` by
    (strip_tac >> qpat_assum `joint_transition _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_ordinary]) >>
     `step_inst_base i s = OK sp` by metis_tac[step_inst_non_invoke] >>
     drule_all inl_advance_ordinary_certificate >> simp[]) >>
  irule inl_site_replay_advance_pack >> metis_tac[]
QED
