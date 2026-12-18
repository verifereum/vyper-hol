Theory loadElimRoundComposition
Ancestors
  loadElimRoundHistory loadElimRoundReachableSSA loadElimStaticPhiClosure
  loadElimStaticPointClosure loadElimRoundWf loadElimRoundUniqueness
  loadElimRoundNames loadElimActionFreshness loadElimRoundStructure
  loadElimOriginHelpers loadElimDefs loadElimKeyShapeInvariant loadElimPhiCapture
  loadElimMemoryRel loadElimPaddedNoncall loadElimResultComposition
  loadElimOccurrence loadElimFrozenLattice dfAnalyzeProofs memAliasProofs
  venomExecSemantics venomExecProofs venomWf venomInst cfgTransform stateEquiv finite_map pred_set list

Triviality le_round_output_member:
  v IN set (fn_all_assignments fn) <=>
  ?bb i. MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions /\ MEM v i.inst_outputs
Proof
  simp[fn_all_assignments_def, MEM_nub, MEM_FLAT, MEM_MAP, inst_defs_def, PULL_EXISTS] >>
  metis_tac[]
QED

Triviality le_round_outputs_in_vars:
  set (fn_all_assignments fn) SUBSET set (fn_all_vars fn)
Proof
  simp[SUBSET_DEF, le_round_output_member, fn_all_vars_def,
    MEM_FLAT, MEM_MAP, MEM_APPEND, PULL_EXISTS] >> metis_tac[]
QED

Triviality le_find_join_label:
  !cfg seen lbl. (!b x. MEM b (cfg_preds_of cfg x) ==> allowed b) /\ allowed lbl ==>
    allowed (find_join_block cfg seen lbl)
Proof
  ho_match_mp_tac find_join_block_ind >> rpt gen_tac >> strip_tac >> strip_tac >>
  ONCE_REWRITE_TAC [find_join_block_def] >>
  Cases_on `lbl IN seen` >> simp[] >>
  Cases_on `cfg_preds_of cfg lbl` >> simp[] >>
  Cases_on `t` >> fs[] >> metis_tac[MEM]
QED

Triviality le_round_action_label:
  fn_labels fn = fn_labels original /\
  MEM pa (FST (collect_phi_actions su m visit (cfg_analyze original) result original fn)) ==>
  MEM pa.pa_join_lbl (fn_labels fn)
Proof
  strip_tac >> drule collect_phi_actions_member >> strip_tac >>
  drule le_compute_phi_action_certificate >> strip_tac >>
  `MEM bb.bb_label (fn_labels original)` by metis_tac[fn_labels_def, MEM_MAP] >>
  qpat_x_assum `pa.pa_join_lbl = _` SUBST1_TAC >>
  qpat_x_assum `fn_labels fn = fn_labels original` SUBST1_TAC >>
  irule (BETA_RULE (Q.INST [`allowed` |-> `\lbl. MEM lbl (fn_labels original)`] le_find_join_label)) >>
  conj_tac >- (rpt gen_tac >>
    mp_tac (Q.SPECL [`original`, `x`] preds_subset_fn_labels) >>
    SIMP_TAC bool_ss [EVERY_MEM] >> disch_then (qspec_then `b` ACCEPT_TAC)) >>
  first_assum ACCEPT_TAC
QED

Triviality le_round_fresh_is_output:
  wf_function fn /\ fn_labels fn = fn_labels original /\
  out = FST (load_elim_one su visit (cfg_analyze original) result original fn) ==>
  load_elim_one_fresh su visit (cfg_analyze original) result original fn SUBSET
    set (fn_all_assignments out)
Proof
  strip_tac >>
  simp[load_elim_one_fresh_def, load_elim_fresh_vars_def, SUBSET_DEF,
    pairTheory.UNCURRY, MEM_MAP, PULL_EXISTS, le_round_output_member] >>
  rpt strip_tac >>
  rename1 `MEM pa (FST (collect_phi_actions _ _ _ _ _ _ _))` >>
  `?bb. lookup_block pa.pa_join_lbl fn.fn_blocks = SOME bb` by
    (`MEM pa.pa_join_lbl (fn_labels fn)` by metis_tac[le_round_action_label] >>
     qpat_x_assum `fn_labels fn = fn_labels original` kall_tac >>
     fs[fn_labels_def, MEM_MAP, wf_function_def] >> metis_tac[MEM_lookup_block]) >>
  qpat_x_assum `lookup_block pa.pa_join_lbl fn.fn_blocks = SOME bb`
    (strip_assume_tac o MATCH_MP (Q.INST [`su` |-> `su`, `ctx` |-> `visit`,
      `g` |-> `cfg_analyze original`, `result` |-> `result`, `original` |-> `original`]
      le_round_block_coordinates)) >>
  qexistsl [`tb`, `<|inst_id := pa.pa_phi_id; inst_opcode := PHI;
    inst_operands := pa.pa_phi_ops; inst_outputs := [pa.pa_phi_out]|>`] >>
  simp[MEM_APPEND, phis_for_block_def, MEM_MAP, MEM_FILTER] >>
  metis_tac[lookup_block_MEM]
QED

Triviality le_round_assignments_mono:
  fn_inst_wf fn /\ le_configured_context visit /\
  out = FST (load_elim_one su visit g result original fn) ==>
  set (fn_all_assignments fn) SUBSET set (fn_all_assignments out)
Proof
  simp[SUBSET_DEF, le_round_output_member, PULL_EXISTS] >>
  rpt strip_tac >>
  drule_all le_round_retains_outputs >> strip_tac >>
  metis_tac[]
QED
