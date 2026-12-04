Theory functionInlinerSiteReplayReturnBind
Ancestors
  functionInlinerSiteRun functionInlinerSiteCall o1LowerDloadJointRestore
  tailMergeStep frameExecutionPrefix functionInlinerWf venomExecSemantics
  venomExecProofs venomState venomInst venomWf lowerDloadPtrRawReachable
  finite_map list pred_set

Theorem inl_replay_bind_fields:
  bind_outputs outs vals (merge_callee_state s u) = SOME p ==>
  p.vs_current_bb = s.vs_current_bb /\ p.vs_inst_idx = s.vs_inst_idx /\
  p.vs_fmp = s.vs_fmp /\ p.vs_params = s.vs_params /\
  p.vs_labels = s.vs_labels
Proof
  disch_then (mp_tac o MATCH_MP ld_bind_outputs_vars_only) >>
  disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[merge_callee_state_def]
QED

Theorem inl_replay_retained_return_activation:
  inl_at_activation vs C a0 /\ inl_at_activation vs C a /\
  wf_function a0.ia_fn /\ wf_function a.ia_fn /\ inl_target_call C a0 a /\
  step_inst k C a.ia_inst a.ia_state = IntRet ret a.ia_state /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs a0.ia_inst.inst_outputs ret.iret_values
      (merge_callee_state a0.ia_state a.ia_state) = SOME p ==>
  ?b. inl_at_activation vs C b /\ b.ia_fn = a0.ia_fn /\
      b.ia_entry = a0.ia_entry /\
      b.ia_state = p with vs_inst_idx := SUC a0.ia_state.vs_inst_idx
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_replay_bind_fields >> strip_tac >>
  gvs[inl_at_activation_def, inl_target_call_def] >>
  `active_inst a0.ia_fn a0.ia_inst a0.ia_state` by
    metis_tac[execution_prefix_active] >>
  `ALL_DISTINCT (fn_labels a0.ia_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  `SUC a0.ia_state.vs_inst_idx < LENGTH bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >>
     irule (REWRITE_RULE [GSYM arithmeticTheory.ADD1] invoke_before_terminator) >> simp[]) >>
  `active_inst a0.ia_fn (EL (SUC a0.ia_state.vs_inst_idx) bb.bb_instructions)
     (p with vs_inst_idx := SUC a0.ia_state.vs_inst_idx)` by
    (simp[contextCodegenRelTheory.active_inst_def] >> qexists_tac `bb` >>
     simp[] >> metis_tac[simplifyCfgDefsTheory.lookup_block_member_label]) >>
  qexists_tac `<|ia_fn := a0.ia_fn; ia_entry := a0.ia_entry;
    ia_inst := EL (SUC a0.ia_state.vs_inst_idx) bb.bb_instructions;
    ia_state := p with vs_inst_idx := SUC a0.ia_state.vs_inst_idx|>` >>
  simp[] >> irule inl_retained_return_prefix >> simp[] >>
  qexistsl_tac [`args`, `a.ia_fn`, `a0.ia_inst`, `a.ia_entry`, `k`, `name`,
    `ops`, `ret`, `a.ia_inst`, `a.ia_state`, `a.ia_state`] >>
  simp[adopt_return_fmp_def]
QED

Theorem inl_replay_untouched_available:
  inl_available ren s t /\
  bind_outputs outs vals (merge_callee_state t u) = SOME p /\
  (!v. v IN FDOM s.vs_vars ==> ~MEM (ren v) outs) ==>
  inl_available ren s p
Proof
  strip_tac >> drule inl_replay_bind_fields >> strip_tac >>
  gvs[inl_available_def] >> rpt strip_tac >>
  `v IN FDOM s.vs_vars` by (CCONTR_TAC >> fs[lookup_var_def, FLOOKUP_DEF]) >>
  `lookup_var (ren v) p = lookup_var (ren v) (merge_callee_state t u)` by
    metis_tac[bind_outputs_lookup_outside] >>
  fs[lookup_var_def, merge_callee_state_def]
QED

Theorem inl_replay_available_after_merge:
  inl_available ren s t ==> inl_available ren s (merge_callee_state t u)
Proof
  simp[inl_available_def, lookup_var_def, merge_callee_state_def]
QED

Theorem inl_replay_bind_available:
  inl_available ren s t /\ ALL_DISTINCT outs /\ INJ ren UNIV UNIV /\
  bind_outputs outs vals (merge_callee_state s u) = SOME p /\
  bind_outputs (MAP ren outs) vals t = SOME q ==>
  inl_available ren p q
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP ren outs)` by
    (irule ALL_DISTINCT_MAP_INJ >> fs[INJ_DEF, EVERY_MEM]) >>
  simp[inl_available_def] >> conj_tac
  >- (qpat_assum `bind_outputs outs _ _ = _` (mp_tac o MATCH_MP ld_bind_outputs_vars_only) >>
      qpat_assum `bind_outputs (MAP _ _) _ _ = _` (mp_tac o MATCH_MP ld_bind_outputs_vars_only) >>
      rpt disch_tac >>
      qpat_assum `p = _` (fn ps => qpat_assum `q = _` (fn qt =>
        PURE_ONCE_REWRITE_TAC [ps, qt])) >> fs[inl_available_def, merge_callee_state_def]) >>
  rpt strip_tac >> Cases_on `MEM v outs`
  >- (fs[MEM_EL] >>
      rename1 `EL k outs` >>
      `k < LENGTH (MAP ren outs)` by simp[] >>
      `lookup_var (EL k (MAP ren outs)) q = SOME (EL k vals)` by
        (irule bind_outputs_lookup_position >> simp[] >>
         goal_assum (drule_at Any)) >> gvs[EL_MAP]) >>
  `~MEM (ren v) (MAP ren outs)` by (fs[MEM_MAP, INJ_DEF] >> metis_tac[]) >>
  `lookup_var v p = lookup_var v (merge_callee_state s u) /\
   lookup_var (ren v) q = lookup_var (ren v) t` by
    metis_tac[bind_outputs_lookup_outside] >>
  fs[lookup_var_def, merge_callee_state_def, inl_available_def]
QED

Theorem inl_replay_retained_binding:
  inl_R lo D before sites dyn clone_ids (f::fs) a.ia_state /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  ld_shared_agree D f.if_state.vs_call_ctx.cc_address tn s t /\
  s.vs_returndata = t.vs_returndata /\
  EVERY (\g. inl_available g.if_var g.if_state a.ia_state) (f::fs) /\
  ALL_DISTINCT outs /\ INJ f.if_var UNIV UNIV /\
  (!g v k. MEM g fs /\ MEM v outs /\ k IN FDOM g.if_state.vs_vars ==>
     g.if_var k <> f.if_var v) /\
  ret.iret_adopt_fmp = NONE /\
  bind_outputs outs ret.iret_values (merge_callee_state f.if_state s) = SOME p ==>
  ?q. bind_outputs (MAP f.if_var outs) ret.iret_values
           (merge_callee_state a.ia_state t) = SOME q /\
      EVERY (\g. inl_available g.if_var g.if_state q) ((f with if_state := p)::fs) /\
      inl_R lo D tn sites dyn clone_ids
        ((f with <| if_state := p;
           if_occ := DRESTRICT f.if_occ (COMPL (set outs));
           if_prov := DRESTRICT f.if_prov (COMPL (set outs));
           if_tvar := DRESTRICT f.if_tvar (COMPL (set outs)) |>)::fs) q
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_retained_return >> strip_tac >>
  goal_assum (drule_at Any) >> simp[] >>
  qpat_x_assum `EVERY _ (f::fs)` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  conj_tac
  >- (`inl_available f.if_var f.if_state (merge_callee_state a.ia_state t)` by
        simp[inl_replay_available_after_merge] >>
      metis_tac[inl_replay_bind_available]) >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  irule inl_replay_untouched_available >> goal_assum (drule_at Any) >>
  conj_tac
  >- (simp[MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `EVERY _ fs` (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]
QED

Theorem inl_replay_retained_position:
  inl_site_frame_position site f fs a /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) /\
  b.ia_fn = a.ia_fn /\
  s.vs_current_bb = f.if_state.vs_current_bb /\
  s.vs_inst_idx = SUC f.if_state.vs_inst_idx /\
  b.ia_state.vs_current_bb = a.ia_state.vs_current_bb /\
  b.ia_state.vs_inst_idx = SUC a.ia_state.vs_inst_idx ==>
  inl_site_frame_position site
    (f with <|if_state := s; if_occ := H; if_prov := G; if_tvar := tv|>) fs b
Proof
  Cases_on `fs` >>
  simp[inl_site_frame_position_def, inl_caller_pc_def, inl_clone_pc_def, LET_THM] >>
  rpt strip_tac >>
  Cases_on `f.if_fn = site.site_caller` >> gvs[] >>
  Cases_on `f.if_state.vs_current_bb = site.site_block.bb_label` >> gvs[] >>
  Cases_on `site.site_index < f.if_state.vs_inst_idx` >> gvs[] >>
  decide_tac
QED

Theorem inl_replay_return_bump_rel:
  inl_R lo D tn sites dyn clone_ids (f::fs) t ==>
  inl_R lo D tn sites dyn clone_ids
    ((f with if_state := f.if_state with vs_inst_idx := i)::fs)
    (t with vs_inst_idx := j)
Proof
  disch_tac >>
  `!s:venom_state. !k. s with <|vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := k|> = s with vs_inst_idx := k` by
    simp[venom_state_component_equality] >>
  drule functionInlinerSiteStepTheory.inl_R_set_pc >>
  disch_then (qspecl_then [`t.vs_prev_bb`, `j`, `t.vs_current_bb`,
    `f.if_state.vs_prev_bb`, `i`, `f.if_state.vs_current_bb`] mp_tac) >> simp[]
QED

Theorem inl_replay_available_set_idx:
  inl_available ren s t ==>
  inl_available ren (s with vs_inst_idx := i) (t with vs_inst_idx := j)
Proof
  simp[inl_available_def, lookup_var_def]
QED
