(* Positions and taken edges of raw execution, expressed in the function
   used by the reclaim analysis. No erased execution is needed. *)
Theory fmpSourceErasedPoint
Ancestors
  fmpRestoreEraseShape fmpRestoreErase fmpRestoreErasePlan fmpStepChunk fmpStepList
  frameHistoryCfg frameCfgBoundary ptrDiscipline contextCodegenRel
  passSimulationProps venomWfProps venomWf venomExecProofs venomExecSemantics
  venomState venomInst cfgDefs livenessDefs list rich_list arithmetic

Theorem fmp_source_erased_active:
  wf_function fn /\ active_inst fn i s ==>
  ?bb eb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    s.vs_inst_idx < LENGTH bb.bb_instructions /\
    EL s.vs_inst_idx bb.bb_instructions = i /\
    lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME eb /\
    eb.bb_label = bb.bb_label /\
    eb.bb_instructions = FILTER (\j. j.inst_opcode <> SETFMP) bb.bb_instructions /\
    (i.inst_opcode <> SETFMP ==>
      fmp_erased_index bb.bb_instructions s.vs_inst_idx < LENGTH eb.bb_instructions /\
      EL (fmp_erased_index bb.bb_instructions s.vs_inst_idx) eb.bb_instructions = i)
Proof
  strip_tac >> fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[wf_lookup_block] >>
  qexistsl_tac [`bb`, `bb with bb_instructions :=
    FILTER (\j. j.inst_opcode <> SETFMP) bb.bb_instructions`] >>
  simp[fmp_strip_lookup_block] >> strip_tac >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode <> SETFMP` by simp[] >>
  drule_all fmp_erased_index_insts >> simp[]
QED

Theorem fmp_source_erased_phis:
  !insts. list_prefix (\i. i.inst_opcode = PHI) insts ==>
  collect_phis (FILTER (\i. i.inst_opcode <> SETFMP) insts) = collect_phis insts /\
  phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) insts) = phi_prefix_length insts /\
  fmp_erased_index insts (phi_prefix_length insts) =
    phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) insts)
Proof
  Induct >> simp[list_prefix_def, fmp_erased_index_def, phi_prefix_length_def,
                 collect_phis_def] >>
  rpt strip_tac >> Cases_on `h.inst_opcode = PHI` >> gvs[phi_prefix_length_def,
      collect_phis_def, fmp_erased_index_def] >>
  Cases_on `h.inst_opcode = SETFMP` >> simp[phi_prefix_length_def, collect_phis_def] >>
  `EVERY (\i. i.inst_opcode <> PHI) (FILTER (\i. i.inst_opcode <> SETFMP) insts)` by
    gvs[EVERY_MEM, MEM_FILTER] >>
  drule no_phis_phi_prefix_length_zero >> strip_tac >> simp[] >>
  Cases_on `FILTER (\i. i.inst_opcode <> SETFMP) insts` >>
  gvs[collect_phis_def, phi_prefix_length_def]
QED

Theorem fmp_source_erased_entry:
  wf_function fn /\ enters_block fn s t ==>
  ?bb eb. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME eb /\
    eb.bb_label = bb.bb_label /\
    eb.bb_instructions = FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions /\
    collect_phis eb.bb_instructions = collect_phis bb.bb_instructions /\
    t.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
    fmp_erased_index bb.bb_instructions t.vs_inst_idx =
      phi_prefix_length eb.bb_instructions
Proof
  strip_tac >> drule enters_block_control_labels >> strip_tac >>
  fs[enters_block_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  `list_prefix (\i. i.inst_opcode = PHI) bb.bb_instructions` by
    fs[bb_well_formed_list] >>
  drule fmp_source_erased_phis >> simp[] >> strip_tac >>
  qexists_tac `bb with bb_instructions :=
    FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >> simp[fmp_strip_lookup_block]
QED

Theorem fmp_source_erased_block_edge:
  wf_function fn /\ active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst fuel C i s = OK post /\ ~post.vs_halted /\ enters_block fn post t ==>
  ?pb epb sb esb.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME pb /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME sb /\
    lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME epb /\
    lookup_block t.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME esb /\
    fn_cfg_edge (strip_dalloca_restores fn) s.vs_current_bb t.vs_current_bb /\
    MEM t.vs_current_bb
      (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) s.vs_current_bb) /\
    post.vs_current_bb = t.vs_current_bb /\
    post.vs_prev_bb = SOME s.vs_current_bb /\ t.vs_prev_bb = SOME s.vs_current_bb /\
    epb.bb_instructions <> [] /\
    fmp_erased_index pb.bb_instructions s.vs_inst_idx = PRE (LENGTH epb.bb_instructions) /\
    EL (PRE (LENGTH epb.bb_instructions)) epb.bb_instructions = i /\
    fmp_erased_index sb.bb_instructions t.vs_inst_idx = phi_prefix_length esb.bb_instructions /\
    collect_phis esb.bb_instructions = collect_phis sb.bb_instructions
Proof
  strip_tac >> drule_all active_terminator_cfg_transition >> strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  `fn_cfg_edge (strip_dalloca_restores fn) s.vs_current_bb t.vs_current_bb` by
    simp[fmp_strip_cfg] >>
  `MEM t.vs_current_bb
      (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) s.vs_current_bb)` by
    (irule fn_cfg_edge_succs >> asm_rewrite_tac[]) >>
  drule enters_block_control_labels >> strip_tac >>
  drule_all fmp_source_erased_active >> strip_tac >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME pb` >>
  rename1 `lookup_block s.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME epb` >>
  `i.inst_opcode <> SETFMP` by (strip_tac >> gvs[is_terminator_def]) >>
  first_x_assum drule >> strip_tac >>
  `bb_well_formed epb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  `fmp_erased_index pb.bb_instructions s.vs_inst_idx = PRE (LENGTH epb.bb_instructions)` by
    metis_tac[bb_well_formed_def] >>
  drule_all fmp_source_erased_entry >> strip_tac >>
  rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME sb` >>
  rename1 `lookup_block t.vs_current_bb (strip_dalloca_restores fn).fn_blocks = SOME esb` >>
  `epb.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `EL (PRE (LENGTH epb.bb_instructions)) epb.bb_instructions = i` by metis_tac[] >>
  qexistsl_tac [`pb`, `epb`, `sb`, `esb`] >> gvs[]
QED

Theorem fmp_source_erased_reachable:
  EVERY wf_function C.ctx_functions /\ frame_reachable F vs C stk PG G tn fn i s ==>
  MEM s.vs_current_bb (cfg_analyze (strip_dalloca_restores fn)).cfg_dfs_pre
Proof
  strip_tac >> drule_all frame_reachable_cfg_histories >> strip_tac >>
  drule frame_history_cfg_invariant >> simp[] >> strip_tac >>
  `wf_function fn` by gvs[EVERY_MEM] >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  irule fn_reachable_in_cfg_dfs_pre >> simp[] >>
  `fn_reachable fn s.vs_current_bb` suffices_by simp[fn_reachable_def, fmp_strip_cfg] >>
  gvs[frame_history_cfg_def] >>
  irule is_fn_path_all_reachable >> qexists_tac `history_visits h` >>
  simp[fn_reachable_def] >> metis_tac[MEM_LAST_NOT_NIL, relationTheory.RTC_REFL]
QED
