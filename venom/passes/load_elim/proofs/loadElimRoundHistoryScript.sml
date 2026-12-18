Theory loadElimRoundHistory
Ancestors
  loadElimFrozenStep loadElimFrozenLattice loadElimStaticPointClosure
  loadElimRoundStructure loadElimOccurrenceInvariants loadElimOccurrence
  loadElimCaptureEntry loadElimCaptureSteps loadElimCaptureInvariant
  loadElimPaddedCalls loadElimPaddedNoncall loadElimMemoryRel
  loadElimHomogeneousCurrentness loadElimLastWriter
  contextCodegenRel venomExecSemantics venomExecProofs venomExecProps
  venomState stateEquiv stateFrame venomWf arithmetic list

Triviality le_round_source_slot:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_current_bb = t.vs_current_bb /\
  s.vs_inst_idx + LENGTH tb.bb_instructions =
    t.vs_inst_idx + LENGTH bb.bb_instructions /\
  t.vs_inst_idx < LENGTH tb.bb_instructions ==>
  active_inst fn (EL s.vs_inst_idx bb.bb_instructions) s
Proof
  rw[active_inst_def] >> qexists `bb` >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  metis_tac[lookup_block_MEM, lookup_block_label]
QED

Theorem le_round_source_entry:
  le_configured_context ctx /\
  out = FST (load_elim_one su ctx g result original fn) /\
  wf_function fn /\ wf_function out /\
  lookup_block r.vs_current_bb out.fn_blocks = SOME tb /\
  le_padded_control G (u with vs_inst_idx := 0) (r with vs_inst_idx := 0) /\
  DISJOINT G (set (fn_all_vars fn)) /\
  eval_phis r tb.bb_instructions = OK q /\
  active_inst out j (q with vs_inst_idx := phi_prefix_length tb.bb_instructions) ==>
  ?bb p i. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    eval_phis u bb.bb_instructions = OK p /\
    active_inst fn i (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) /\
    phi_prefix_length bb.bb_instructions + LENGTH tb.bb_instructions =
      phi_prefix_length tb.bb_instructions + LENGTH bb.bb_instructions
Proof
  strip_tac >>
  qpat_x_assum `le_padded_control _ _ _`
    (strip_assume_tac o REWRITE_RULE [le_padded_control_normalized]) >>
  `u.vs_labels = r.vs_labels` by
    fs[padded_exec_equiv_def, execution_frame_def, venom_state_component_equality] >>
  `fn_labels out = fn_labels fn` by metis_tac[le_round_labels] >>
  `MEM tb out.fn_blocks /\ tb.bb_label = r.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `?bb. lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[le_round_current_label_lookup] >>
  pop_assum strip_assume_tac >>
  `lookup_block u.vs_current_bb
      (FST (load_elim_one su ctx g result original fn)).fn_blocks = SOME tb` by metis_tac[] >>
  drule_all le_frozen_round_source_phis >> strip_tac >>
  drule_all le_round_phi_offset >> strip_tac >>
  `p.vs_current_bb = u.vs_current_bb /\ q.vs_current_bb = r.vs_current_bb` by
    (conj_tac
     >- (qpat_assum `eval_phis u _ = OK p` (mp_tac o AP_TERM ``\s:venom_state. s.vs_current_bb`` o MATCH_MP eval_phis_only_updates_vs_vars) >> simp[]) >>
     qpat_assum `eval_phis r _ = OK q` (mp_tac o AP_TERM ``\s:venom_state. s.vs_current_bb`` o MATCH_MP eval_phis_only_updates_vs_vars) >> simp[]) >>
  drule_all le_active_inst_lookup >> strip_tac >>
  `bb' = tb` by
    (qpat_x_assum `lookup_block (_ with vs_inst_idx := _).vs_current_bb _ = _` mp_tac >>
     simp[] >> metis_tac[optionTheory.SOME_11]) >>
  qexistsl [`bb`, `p`, `EL (phi_prefix_length bb.bb_instructions) bb.bb_instructions`] >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC
  >- (simp[active_inst_def] >> qexists `bb` >>
      `MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb` by
        metis_tac[lookup_block_MEM, lookup_block_label] >>
      fs[] >> decide_tac) >>
  decide_tac
QED
