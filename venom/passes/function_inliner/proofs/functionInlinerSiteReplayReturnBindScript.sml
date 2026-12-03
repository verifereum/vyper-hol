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

Theorem inl_replay_available_after_merge:
  inl_available ren s t ==> inl_available ren s (merge_callee_state t u)
Proof
  simp[inl_available_def, lookup_var_def, merge_callee_state_def]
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
