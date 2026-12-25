Theory fmpStageBlockSimEntryShape
Ancestors
  fmpStageControl fmpStageControlSeedPhi[qualified] fmpRestoreEraseShape[qualified]
  fmpStageOpBase venomExecProofs venomWfProps
  cfgWf cfgHelpers livenessProofs fmpStepRewrite fmpStepRewriteSupply
  fmpStepRewriteOrigin makeSsaCurrentLiveTransport fmpStageFmpStepsInvokePosition
  fmpEntryRootPhase fmpLowerDefs fmpStageReclaimSound fmpStageRel contextCodegenRel
  fmpStageFmpStepsEntryState fmpLowerSequenceExec venomLayout words relation finite_map
  venomExecSemantics venomState venomInst frameCfgBoundary list

Theorem fmp_entry_jump_successor[local]:
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi s = OK (jump_to lbl s) ==>
  MEM lbl (get_successors bi)
Proof
  strip_tac >>
  `bi.inst_opcode <> INVOKE` by gvs[] >>
  gvs[step_inst_non_invoke] >>
  gvs[step_inst_base_opcode_eqs, get_successors_def] >>
  gvs[AllCaseEqs(), jump_to_def] >>
  first_x_assum (mp_tac o AP_TERM ``\s:venom_state. s.vs_current_bb``) >>
  simp[] >> strip_tac >>
  gvs[is_terminator_def, get_label_def] >>
  all_tac
  >- (IF_CASES_TAC >> simp[])
  >- (IF_CASES_TAC >> simp[]) >>
  drule extract_labels_filtered >> strip_tac >>
  IF_CASES_TAC >> simp[] >> metis_tac[EL_MEM]
QED

Theorem fmp_entry_jump_edge:
  wf_function fn /\ first_block_no_preds fn /\ active_inst fn bi s /\
  MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi s = OK (jump_to lbl s) ==>
  ?bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    SUC s.vs_inst_idx = LENGTH bb.bb_instructions /\
    MEM lbl (bb_succs bb) /\
    fn_cfg_edge fn s.vs_current_bb lbl /\
    lbl <> (HD fn.fn_blocks).bb_label
Proof
  strip_tac >> drule_all fmp_entry_jump_successor >> strip_tac >>
  qpat_x_assum `active_inst _ _ _` mp_tac >>
  simp[contextCodegenRelTheory.active_inst_def] >> strip_tac >>
  `bb_well_formed bb` by metis_tac[venomWfTheory.wf_function_def] >>
  `is_terminator bi.inst_opcode` by gvs[is_terminator_def] >>
  `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
    metis_tac[venomWfTheory.bb_well_formed_def] >>
  `bi = LAST bb.bb_instructions` by
    (Cases_on `bb.bb_instructions` >> gvs[LAST_EL]) >>
  `MEM lbl (bb_succs bb)` by
    (Cases_on `bb.bb_instructions` >> gvs[bb_succs_def, MEM_nub, MEM_REVERSE]) >>
  qexists_tac `bb` >> simp[] >>
  conj_tac
  >- (irule MEM_lookup_block >>
      gvs[venomWfTheory.wf_function_def, fn_labels_def]) >>
  conj_tac >- (simp[venomWfTheory.fn_cfg_edge_def] >> metis_tac[]) >>
  gvs[unitShapeDefsTheory.first_block_no_preds_def, EVERY_MEM] >>
  metis_tac[]
QED

Theorem fmp_entry_indexed_phis[local]:
  !insts k s restores out leftover s'.
  fmp_lower_indexed infos ctx runner label k s restores insts =
    SOME (out,leftover,s') /\
  (!n base. n < phi_prefix_length insts ==>
    ~MEM ((label,k+n),base) restores) ==>
  collect_phis out = collect_phis insts /\
  phi_prefix_length out = phi_prefix_length insts
Proof
  Induct
  >- simp[fmpLowerDefsTheory.fmp_lower_indexed_def,
          livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
  rpt gen_tac >>
  simp[fmpLowerIndexedPropsTheory.fmp_lower_indexed_cons] >>
  strip_tac >> gvs[] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`bases = []` by
        (drule fmpLowerIndexedPropsTheory.fmp_select_point_restores_once >> strip_tac >>
         qpat_x_assum `!n base. _` (qspec_then `0` mp_tac) >>
         simp[phi_prefix_length_def] >>
         Cases_on `bases` >> gvs[] >> metis_tac[]) >>
      gvs[fmpLowerDefsTheory.fmp_emit_restores_def] >>
      drule fmp_lower_inst_phi >> simp[] >> strip_tac >> gvs[] >>
      simp[livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
      first_x_assum irule >> goal_assum (drule_at Any) >>
      rpt strip_tac >>
      drule fmpLowerIndexedPropsTheory.fmp_select_point_restores_once >> strip_tac >>
      qpat_x_assum `!n base. _` (qspec_then `SUC n` mp_tac) >>
      gvs[phi_prefix_length_def, arithmeticTheory.ADD_CLAUSES,
          arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  drule fmp_lower_inst_phi >> simp[] >> strip_tac >>
  drule fmp_lower_inst_terminal >> strip_tac >>
  drule fmp_emit_restores_not_phi >> strip_tac >>
  Cases_on `prefix` >> Cases_on `head` >>
  gvs[livenessDefsTheory.collect_phis_def, phi_prefix_length_def]
QED

Theorem fmp_entry_root_label:
  fmp_stage_root infos ctx fn = SOME (rl,rp) ==>
  rl = (HD fn.fn_blocks).bb_label
Proof
  simp[fmpStageRelTheory.fmp_stage_root_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
QED

Theorem fmp_entry_phi_plan_absent[local]:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  n < phi_prefix_length bb.bb_instructions ==>
  ~((lbl,n) IN FDOM (fmp_stage_plan infos ctx fn))
Proof
  strip_tac >> strip_tac >>
  drule_all fmp_stage_plan_point >> strip_tac >>
  ` (EL n bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[phi_prefix_length_el_phi] >>
  gvs[fmpReclaimDefsTheory.fmp_is_reclaim_point_def,
      fmpReclaimDefsTheory.fmp_callee_info_def,
      fmpAnalysisDefsTheory.fmp_invoke_target_def]
QED

Theorem fmp_entry_phi_tidx:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lbl <> (HD fn.fn_blocks).bb_label /\
  n <= phi_prefix_length bb.bb_instructions ==>
  fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root infos ctx fn) lbl bb.bb_instructions n = n
Proof
  Induct_on `n`
  >- (rpt strip_tac >>
      `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) ==> lbl <> rl` by
        metis_tac[fmp_entry_root_label] >>
      Cases_on `fmp_stage_root infos ctx fn` >>
      simp[fmpStageRelTheory.fmp_stage_tidx_def] >>
      rename1 `SOME x` >> PairCases_on `x` >> gvs[]) >>
  rpt strip_tac >>
  `n < phi_prefix_length bb.bb_instructions` by decide_tac >>
  `~((lbl,n) IN FDOM (fmp_stage_plan infos ctx fn))` by
    metis_tac[fmp_entry_phi_plan_absent] >>
  `(EL n bb.bb_instructions).inst_opcode = PHI` by
    metis_tac[phi_prefix_length_el_phi] >>
  `!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\ lbl = rl ==>
    rp <> SUC n` by metis_tac[fmp_entry_root_label] >>
  `(EL n bb.bb_instructions).inst_opcode <> DALLOCA /\
   (EL n bb.bb_instructions).inst_opcode <> SETFMP` by simp[] >>
  drule_all fmp_stage_tidx_suc >> simp[]
QED

Triviality collect_phis_strip:
  !xs. list_prefix (\i. i.inst_opcode = PHI) xs ==>
    collect_phis (FILTER (\i. i.inst_opcode <> SETFMP) xs) = collect_phis xs /\
    phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) xs) = phi_prefix_length xs
Proof
  Induct >- simp[livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI`
  >- simp[fmpStepListTheory.list_prefix_def, livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
  simp[fmpStepListTheory.list_prefix_def, livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
  Cases_on `h.inst_opcode = SETFMP` >> simp[] >>
  strip_tac >>
  `collect_phis xs = [] /\ phi_prefix_length xs = 0` by
    (Cases_on `xs` >> gvs[livenessDefsTheory.collect_phis_def, phi_prefix_length_def]) >>
  Cases_on `FILTER (\i. i.inst_opcode <> SETFMP) xs` >>
  fs[livenessDefsTheory.collect_phis_def, phi_prefix_length_def, EVERY_MEM, MEM_FILTER] >>
  metis_tac[MEM]
QED

Theorem fmp_entry_block_phis:
  fmp_stage_lowered infos ctx runner fn fn' /\
  MEM bb fn.fn_blocks /\
  bb_well_formed bb /\
  lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  bb.bb_label <> (HD fn.fn_blocks).bb_label ==>
  ?bb'. lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    collect_phis bb'.bb_instructions = collect_phis bb.bb_instructions /\
    phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions
Proof
  strip_tac >>
  `collect_phis (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) = collect_phis bb.bb_instructions /\
   phi_prefix_length (FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions) =
     phi_prefix_length bb.bb_instructions` by
    (irule collect_phis_strip >> fs[fmpStepChunkTheory.bb_well_formed_list]) >>
  qabbrev_tac `ebb = bb with bb_instructions := FILTER (\i. i.inst_opcode <> SETFMP) bb.bb_instructions` >>
  `lookup_block bb.bb_label (strip_dalloca_restores fn).fn_blocks = SOME ebb` by
    simp[fmpRestoreErasePlanTheory.fmp_strip_lookup_block, Abbr `ebb`] >>
  reverse (Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
           (info.fi_needs_fmp \/ info.fi_publishes_fmp)`)
  >- (drule_all fmp_stage_unlowered >> strip_tac >> qexists_tac `ebb` >> simp[Abbr `ebb`]) >>
  qpat_x_assum `_ /\ ?info. _`
    (CONJUNCTS_THEN2 assume_tac
      (qx_choose_then `info` (CONJUNCTS_THEN assume_tac))) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_rewrite >> strip_tac >>
  `MEM ebb efn.fn_blocks /\ ebb.bb_label = bb.bb_label` by
    (simp[Abbr `ebb`] >> metis_tac[lookup_block_MEM]) >>
  drule_all fmpStageControlLayoutTheory.fmp_control_checked_walk >> strip_tac >>
  `wf_function efn` by
    fs[fmpReclaimDefsTheory.analyze_fmp_reclaims_def, AllCaseEqs()] >>
  `!j b. j < phi_prefix_length ebb.bb_instructions ==> ~MEM ((ebb.bb_label,j),b) rs0` by
    (rpt strip_tac >>
     `FLOOKUP plan (ebb.bb_label,j) = SOME b` by metis_tac[] >>
     `j < LENGTH ebb.bb_instructions` by
       (irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
        qexists_tac `phi_prefix_length ebb.bb_instructions` >> simp[phi_prefix_length_le]) >>
     `MEM ((ebb.bb_label,j),b) (fmp_plan_to_alist efn plan)` by
       simp[fmpLowerPropsTheory.MEM_fmp_plan_to_alist_FLOOKUP] >>
     drule_all fmpStepStructuralTheory.analyze_fmp_reclaims_not_phi >>
     simp[phi_prefix_length_el_phi]) >>
  `collect_phis code = collect_phis bb.bb_instructions /\
   phi_prefix_length code = phi_prefix_length bb.bb_instructions` by
    (drule fmp_entry_indexed_phis >> simp[Abbr `ebb`] >> disch_then irule >> metis_tac[]) >>
  `fn_entry_label efn = fn_entry_label fn` by
    simp[fmpRestoreEraseShapeTheory.fmp_strip_entry_label] >>
  `bb.bb_label <> THE (fn_entry_label efn)` by
    (Cases_on `fn.fn_blocks` >>
     gvs[fmpRestoreEraseTheory.strip_dalloca_restores_def, fn_entry_label_def, entry_block_def, FIND_thm, lookup_block_def]) >>
  `lookup_block bb.bb_label out = SOME (bb with bb_instructions := code)` by
    (Cases_on `blocks` >- gvs[lookup_block_def, FIND_thm] >>
     drule fmpStepLayoutTheory.fmp_lower_blocks_preserves_labels >> strip_tac >>
     `h.bb_label = THE (fn_entry_label fn)` by
       (Cases_on `fn.fn_blocks` >>
        gvs[fmpRestoreEraseTheory.strip_dalloca_restores_def,
            fn_entry_label_def, entry_block_def, MAP_MAP_o, combinTheory.o_DEF]) >>
     `bb.bb_label <> h.bb_label` by metis_tac[] >>
     drule_all fmpStageControlLayoutTheory.fmp_control_install_other >> strip_tac >>
     `ebb with bb_instructions := code = bb with bb_instructions := code` by
       simp[Abbr `ebb`] >>
     metis_tac[]) >>
  qabbrev_tac `prior = bb with bb_instructions := code` >>
  Cases_on `FLOOKUP roots bb.bb_label`
  >- (qexists_tac `prior` >> simp[fmp_install_entry_roots_def] >>
      dep_rewrite.DEP_REWRITE_TAC[passSimulationPropsTheory.lookup_block_map] >>
      (conj_tac >-
        (gen_tac >> qmatch_goalsub_rename_tac `FLOOKUP roots x.bb_label` >>
         Cases_on `FLOOKUP roots x.bb_label` >> simp[])) >>
      simp[Abbr `prior`]) >>
  rename1 `FLOOKUP roots bb.bb_label = SOME j` >>
  `j.inst_opcode <> PHI` by
    (qpat_x_assum `if fn_is_context_entry ectx efn /\ _ then _ else _` mp_tac >>
     `fn_is_context_entry ectx efn = fn_is_context_entry ctx fn` by
       metis_tac[fmpRestoreEraseEntryTheory.fmp_strip_context_entry] >>
     Cases_on `fn_is_context_entry ctx fn /\ info.fi_needs_fmp` >> simp[]
     >- (strip_tac >> drule_all fmp_make_entry_roots_bound >>
         disch_then (qspec_then `0` strip_assume_tac) >> simp[]) >>
     strip_tac >> gvs[FLOOKUP_EMPTY]) >>
  drule_all fmp_install_entry_root_lookup >>
  disch_then (qspec_then `THE (fn_entry_label efn)` strip_assume_tac) >>
  `!xs. collect_phis (TAKE (phi_prefix_length xs) xs ++ [j] ++
                        DROP (phi_prefix_length xs) xs) = collect_phis xs /\
        phi_prefix_length (TAKE (phi_prefix_length xs) xs ++ [j] ++
                             DROP (phi_prefix_length xs) xs) = phi_prefix_length xs` by
    (Induct >> simp[livenessDefsTheory.collect_phis_def, phi_prefix_length_def] >>
     gen_tac >> Cases_on `h.inst_opcode = PHI` >>
     simp[livenessDefsTheory.collect_phis_def, phi_prefix_length_def]) >>
  qpat_x_assum `!xs. collect_phis _ = _ /\ _` (qspec_then `code` strip_assume_tac) >>
  gvs[Abbr `prior`]
QED

Theorem fmp_entry_jump_dfs:
  wf_function fn /\ all_reachable fn /\ first_block_no_preds fn /\
  active_inst fn bi s /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi s = OK (jump_to lbl s) ==>
  MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre
Proof
  strip_tac >> drule_all fmp_entry_jump_edge >> strip_tac >>
  `MEM s.vs_current_bb (fn_labels fn)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `MEM lbl (fn_labels fn)` by
    metis_tac[venomWfTheory.wf_function_def, venomWfTheory.fn_succs_closed_def] >>
  metis_tac[current_all_labels_dfs_pre]
QED

Theorem fmp_entry_jump_phase:
  wf_function fn /\ all_reachable fn /\ first_block_no_preds fn /\
  active_inst fn bi s /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi s = OK (jump_to lbl s) /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root infos ctx fn = SOME (entry,rp) ==>
  (fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx =
     FmpBeforeUse ==> ~MEM lbl (fmp_entry_after_use infos fn)) /\
  (fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx =
     FmpAfterUse ==>
     !idx. fmp_stage_entry_phase infos ctx fn lbl idx = FmpAfterUse /\
           fmp_stage_root_at infos ctx fn lbl = NONE)
Proof
  strip_tac >> drule_all fmp_entry_jump_edge >> strip_tac >>
  drule_all fmp_entry_jump_dfs >> strip_tac >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) s.vs_current_bb)` by
    (qpat_assum `bb.bb_label = _` (SUBST1_TAC o SYM) >>
     irule bb_succs_in_cfg_succs >> fs[venomWfTheory.wf_function_def]) >>
  reverse conj_tac
  >- metis_tac[fmp_entry_lock_successor] >>
  strip_tac >> strip_tac >>
  `IS_SOME (fmp_stage_root infos ctx fn)` by simp[] >>
  drule_all fmp_stage_entry_roots_defined >> strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  `wf_function efn` by simp[Abbr `efn`, fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `erase_dalloca_restores infos fn = efn` by fs[Abbr `efn`, fmp_stage_lowered_def] >>
  `MEM lbl (fmp_entry_after_use infos efn)` by
    (simp[Abbr `efn`] >> metis_tac[fmpStageControlSeedPhiTheory.fmp_control_after_use_strip]) >>
  `~MEM s.vs_current_bb (fmp_entry_after_use infos efn)` by
    (strip_tac >> fs[Abbr `efn`, fmp_stage_entry_phase_def, fmp_entry_phase_def]) >>
  `MEM s.vs_current_bb (cfg_analyze efn).cfg_dfs_pre` by
    (irule fn_reachable_in_cfg_dfs_pre >> simp[] >>
     `fn_reachable fn s.vs_current_bb` by metis_tac[all_reachable_def] >>
     fs[Abbr `efn`, venomWfTheory.fn_reachable_def, fmpRestoreEraseShapeTheory.fmp_strip_cfg,
        fmpRestoreEraseShapeTheory.fmp_strip_entry_label]) >>
  `MEM lbl (cfg_succs_of (cfg_analyze efn) s.vs_current_bb)` by
    simp[Abbr `efn`, fmp_strip_cfg_edge] >>
  `MEM s.vs_current_bb roots` by
    (irule fmp_entry_root_at_lock >> qexistsl_tac [`efn`, `infos`] >> simp[] >>
     disj2_tac >> qexists_tac `lbl` >> simp[]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
      [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
    (qpat_x_assum `active_inst fn bi s` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[venomWfTheory.wf_function_def] >>
     imp_res_tac MEM_lookup_block >>
     gvs[fn_labels_def] >> fs[MEM]) >>
  `?pos. fmp_stage_root_at infos ctx fn s.vs_current_bb =
      SOME (s.vs_current_bb,pos) /\ pos <= s.vs_inst_idx` by
    (irule fmp_stage_entry_root_at_active >>
     rpt conj_tac >> fs[GSYM markerTheory.Abbrev_def, MEM] >>
     metis_tac[]) >>
  qpat_x_assum `fmp_stage_entry_phase _ _ _ _ _ = FmpBeforeUse` mp_tac >>
  simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem fmp_locked_floor_jump:
  fmp_locked_floor C' fmp0 raw0 fn sb lo stk ts (SOME floor) /\
  wf_function fn /\ first_block_no_preds fn /\
  active_inst fn bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k C bi sb = OK (jump_to lbl sb) /\
  enters_block fn (jump_to lbl sb) s1 ==>
  fmp_locked_floor C' fmp0 raw0 fn s1 lo stk ts (SOME floor)
Proof
  strip_tac >>
  `s1.vs_current_bb = lbl /\ s1.vs_fmp = sb.vs_fmp` by
    (drule enters_block_control_labels >>
     drule fmp_enters_block_frontier >> simp[jump_to_def]) >>
  drule_all fmp_entry_jump_edge >> strip_tac >>
  `MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb)` by
    (qpat_assum `bb.bb_label = _` (SUBST1_TAC o SYM) >>
     irule bb_succs_in_cfg_succs >> fs[venomWfTheory.wf_function_def]) >>
  qpat_x_assum `MEM bi.inst_opcode _` kall_tac >>
  Cases_on `stk` >> Cases_on `ts`
  >- (gvs[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
      Cases_on `fmp_stage_entry_phase infos ctx fn sb.vs_current_bb sb.vs_inst_idx` >>
      fs[] >> drule_all fmp_entry_lock_successor >> strip_tac >>
      first_x_assum (qspec_then `s1.vs_inst_idx` strip_assume_tac) >>
      drule_all fmp_entry_floor_successor >> strip_tac >>
      qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[])
  >- (rename1 `fmp_locked_floor _ _ _ _ _ _ [] (p::_) _` >>
      PairCases_on `p` >> gvs[fmp_locked_floor_def, fmp_entry_snapshot_def])
  >- gvs[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  rename1 `fmp_locked_floor _ _ _ _ _ _ (_::_) (p::_) _` >>
  PairCases_on `p` >> gvs[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  metis_tac[]
QED

Theorem fmp_entry_nonentry_root_position:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lbl <> (HD fn.fn_blocks).bb_label /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,rp) ==>
  rp = phi_prefix_length bb.bb_instructions
Proof
  simp[fmp_stage_root_at_def, AllCaseEqs()] >>
  strip_tac >> drule alistTheory.ALOOKUP_MEM >>
  Cases_on `fmp_stage_root infos ctx fn` >> simp[fmp_stage_roots_def] >>
  rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
  drule fmp_entry_root_label >> strip_tac >> simp[] >>
  IF_CASES_TAC >> simp[MEM_MAP] >> rpt strip_tac >> gvs[]
QED

Theorem fmp_entry_phi_tidx_roots:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  lbl <> (HD fn.fn_blocks).bb_label ==>
  fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions
    (phi_prefix_length bb.bb_instructions) =
  phi_prefix_length bb.bb_instructions +
    if IS_SOME (fmp_stage_root_at infos ctx fn lbl) then 1 else 0
Proof
  strip_tac >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root infos ctx fn) lbl bb.bb_instructions
      (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
    (irule fmp_entry_phi_tidx >> simp[]) >>
  `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions
      (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
    (Cases_on `fmp_stage_root infos ctx fn` >> fs[] >>
     rename1 `fmp_stage_root _ _ _ = SOME root` >> PairCases_on `root` >>
     drule fmp_entry_root_label >> strip_tac >> gvs[fmp_stage_tidx_def]) >>
  Cases_on `fmp_stage_root_at infos ctx fn lbl` >> fs[] >>
  rename1 `fmp_stage_root_at _ _ _ _ = SOME root` >> PairCases_on `root` >>
  `root0 = lbl` by gvs[fmp_stage_root_at_def, AllCaseEqs()] >> gvs[] >>
  drule_all fmp_entry_nonentry_root_position >> strip_tac >> fs[fmp_stage_tidx_def]
QED

Theorem fmp_lowered_entry_roots_layout:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn = SOME (entry,rp) ==>
  ?labels roots s0 s1 blocks.
    fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels /\
    fmp_make_entry_roots (cfg_analyze (strip_dalloca_restores fn)) fn.fn_bb_eom runner s0 labels =
      SOME (roots,s1) /\
    MAP (\bb. bb.bb_label) blocks = fn_labels fn /\
    fn'.fn_blocks = fmp_install_entry_roots entry roots blocks
Proof
  strip_tac >>
  qpat_assum `fmp_stage_root _ _ _ = _`
    (strip_assume_tac o SRULE [fmp_stage_root_def, AllCaseEqs()]) >>
  `?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
    (Cases_on `FLOOKUP infos fn.fn_name` >> fs[]) >>
  pop_assum strip_assume_tac >>
  drule fmpStageControlLayoutTheory.fmp_control_rewrite >>
  disch_then (qspec_then `info` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qpat_x_assum `if fn_is_context_entry ectx efn /\ _ then _ else _` mp_tac >>
  simp[fmpRestoreEraseEntryTheory.fmp_strip_context_entry] >> strip_tac >>
  `THE (fn_entry_label efn) = entry` by
    (qpat_assum `efn = _` SUBST1_TAC >>
     pure_rewrite_tac[fmpRestoreEraseShapeTheory.fmp_strip_entry_label] >>
     fs[fn_entry_label_def, entry_block_def]) >>
  drule fmpStepLayoutTheory.fmp_install_root_preserves_labels >> strip_tac >>
  drule fmpStepLayoutTheory.fmp_lower_blocks_preserves_labels >> strip_tac >>
  qexistsl_tac [`labels`, `roots`, `layout_s`, `s1`, `out`] >>
  qpat_x_assum `efn = _` SUBST_ALL_TAC >>
  `THE (fn_entry_label fn) = entry` by
    fs[fmpRestoreEraseShapeTheory.fmp_strip_entry_label] >>
  gvs[fn_labels_def, fmpRestoreEraseTheory.strip_dalloca_restores_def,
      MAP_MAP_o, combinTheory.o_DEF]
QED

Triviality after_phi_prefix_insert:
  !xs root. root.inst_opcode <> PHI ==>
    phi_prefix_length (TAKE (phi_prefix_length xs) xs ++
      [root] ++ DROP (phi_prefix_length xs) xs) = phi_prefix_length xs
Proof
  Induct >> simp[phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[phi_prefix_length_def]
QED

Theorem fmp_lowered_entry_root_installation[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn /\
  fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,pos) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  (!l end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound ==> end_bound <= eom) ==>
  ?prior n id bound.
    lookup_block lbl fn'.fn_blocks = SOME (prior with bb_instructions :=
      TAKE n prior.bb_instructions ++
      [mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]] ++
      DROP n prior.bb_instructions) /\
    n = (if lbl = entry then
          LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) prior.bb_instructions)
        else phi_prefix_length prior.bb_instructions) /\
    bound <= eom /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
      ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= bound)
Proof
  strip_tac >> drule_all fmp_lowered_entry_roots_layout >> strip_tac >>
  `MEM lbl labels` by
    (qpat_x_assum `fmp_stage_root_at _ _ _ _ = _` mp_tac >>
     simp[fmp_stage_root_at_def, fmp_stage_roots_def, AllCaseEqs()] >>
     strip_tac >> drule alistTheory.ALOOKUP_MEM >> simp[MEM_MAP] >> metis_tac[]) >>
  `?root. FLOOKUP roots lbl = SOME root` by
    (drule fmp_entry_roots_domain >> simp[optionTheory.IS_SOME_EXISTS]) >>
  `?prior. lookup_block lbl blocks = SOME prior` by
    (`MEM lbl (fn_labels fn)` by
       (simp[fn_labels_def, MEM_MAP] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
     `ALL_DISTINCT (MAP (\b. b.bb_label) blocks)` by
       fs[venomWfTheory.wf_function_def] >>
     qpat_assum `MAP _ blocks = fn_labels _` (fn th => fs[GSYM th, MEM_MAP]) >>
     metis_tac[MEM_lookup_block]) >>
  drule_all fmp_install_entry_root_lookup >>
  disch_then (qspec_then `entry` strip_assume_tac) >>
  `?bound. root.inst_opcode = INITIAL_FMP /\ root.inst_operands = [Lit (n2w bound)] /\
    root.inst_outputs = [runner] /\ bound <= eom /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
       ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= bound)` by
    (drule_all fmp_make_entry_roots_bound >>
     disch_then (qspec_then `eom` strip_assume_tac) >>
     qexists_tac `bound` >> fs[EVERY_MEM] >>
     conj_tac >- metis_tac[] >>
     gen_tac >> strip_tac >>
     `RTC (\a b. MEM b (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) a)) lbl l` by
       (irule fmp_strip_cfg_path >> first_assum ACCEPT_TAC) >>
     first_x_assum drule >> simp[]) >>
  `root = mk_inst root.inst_id INITIAL_FMP [Lit (n2w bound)] [runner]` by
    (drule_all fmp_make_entry_roots_metadata >>
     simp[mk_inst_def, instruction_component_equality]) >>
  qexistsl_tac [`prior`, `n`, `root.inst_id`, `bound`] >>
  simp[] >>
  qpat_assum `root = mk_inst _ _ _ _` (fn th => once_rewrite_tac[GSYM th]) >> simp[]
QED

Theorem fmp_lowered_initial_root:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn /\
  fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn = SOME (lbl,0) /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,0) /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ entry_fn_no_params fn' /\
  (!l end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound ==> end_bound <= eom) ==>
  ?bb' id bound tail.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    bb'.bb_instructions = mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]::tail /\
    bound <= eom /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
      ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= bound)
Proof
  strip_tac >> drule_all fmp_lowered_entry_root_installation >>
  disch_then (qx_choosel_then [`prior`, `n`, `id`, `bound`] strip_assume_tac) >>
  qabbrev_tac `installed = prior with bb_instructions :=
    TAKE n prior.bb_instructions ++
    [mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]] ++
    DROP n prior.bb_instructions` >>
  `MEM installed fn'.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode) installed.bb_instructions` by
    (qpat_x_assum `entry_fn_no_params _` mp_tac >>
     simp[o1PassContractTheory.entry_fn_no_params_def, EVERY_MEM, fn_insts_def,
          o1PassContractTheory.fn_insts_blocks_MEM] >> metis_tac[]) >>
  `EVERY (\i. ~is_param_opcode i.inst_opcode)
    (TAKE n prior.bb_instructions ++
     [mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]] ++
     DROP n prior.bb_instructions)` by
    (qpat_x_assum `EVERY _ installed.bb_instructions` mp_tac >>
     simp[Abbr `installed`]) >>
  `FILTER (\i. is_param_opcode i.inst_opcode) prior.bb_instructions = []` by
    (simp[FILTER_EQ_NIL] >>
     qspecl_then [`n`, `prior.bb_instructions : instruction list`]
       (fn th => once_rewrite_tac[GSYM th]) TAKE_DROP >>
     fs[EVERY_APPEND]) >>
  gvs[] >> qexistsl_tac [`id`, `bound`] >> simp[Abbr `installed`]
QED

Theorem fmp_lowered_entry_jump_root:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn /\
  fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,pos) /\ lbl <> entry /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  (!l end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound ==> end_bound <= eom) ==>
  ?bb' id bound.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    get_instruction bb' (phi_prefix_length bb.bb_instructions) =
      SOME (mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]) /\
    bound <= eom /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
      ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= bound)
Proof
  strip_tac >> drule_all fmp_lowered_entry_root_installation >>
  disch_then (qx_choosel_then [`prior`, `n`, `id`, `bound`] strip_assume_tac) >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl /\ lbl <> (HD fn.fn_blocks).bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label, fmp_entry_root_label] >>
  `bb_well_formed bb` by fs[venomWfTheory.wf_function_def] >>
  drule fmp_entry_block_phis >> disch_then (qspec_then `bb` mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  `phi_prefix_length prior.bb_instructions <= LENGTH prior.bb_instructions` by
    simp[phi_prefix_length_le] >>
  qpat_x_assum `phi_prefix_length (_ ++ _) = _` mp_tac >>
  simp[Q.SPECL [`prior.bb_instructions`, `mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]`]
         after_phi_prefix_insert, mk_inst_def] >> strip_tac >>
  qexistsl_tac [`id`, `bound`] >>
  simp[get_instruction_def, LENGTH_TAKE, EL_APPEND_EQN] >>
  metis_tac[arithmeticTheory.LESS_EQ_IFF_LESS_SUC, arithmeticTheory.ADD1]
QED

Theorem fmp_run_installed_entry_root_floor:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,s.vs_inst_idx) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  get_instruction bb' t.vs_inst_idx = SOME (mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]) /\
  s.vs_current_bb = lbl /\ t.vs_current_bb = lbl /\ s.vs_inst_idx = t.vs_inst_idx /\
  w2n t.vs_initial_fmp = fmp0 /\ bound <= eom /\
  (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
     ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= bound) /\
  initial_fmp_value fmp0 eom <= w2n (raw : bytes32) /\
  w2n raw <= w2n s.vs_fmp ==>
  ?seed t1 floor.
    t1 = (update_var runner (n2w seed) t) with vs_inst_idx := SUC t.vs_inst_idx /\
    fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
    (!k. fmp_target_run k C' fn.fn_name t 1 t1) /\
    lookup_var runner t1 = SOME (n2w seed) /\ fmp0 <= seed /\ seed <= w2n raw /\
    fmp_locked_floor C' fmp0 (w2n raw) fn s seed [] [] floor /\
    floor = (if fmp_stage_entry_phase infos ctx fn lbl s.vs_inst_idx = FmpAfterUse
             then SOME seed else NONE) /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
       ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= seed)
Proof
  strip_tac >>
  drule_all fmp_entry_seed_bounds >> strip_tac >>
  qabbrev_tac `seed = initial_fmp_value fmp0 bound` >>
  `!k. fmp_target_run k C' fn.fn_name t 1
    ((update_var runner (n2w seed) t) with vs_inst_idx := SUC t.vs_inst_idx)` by
    (gen_tac >> qpat_x_assum `Abbrev (seed = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     `lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
      get_instruction bb' t.vs_inst_idx = SOME (mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner])` by
       simp[] >>
     drule_all fmp_target_run_initial_fmp >> simp[]) >>
  `!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
       ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= seed` by
    metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  `fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed` by
    (simp[fmp_entry_floor_witness_def] >>
     qexistsl_tac [`id`, `n2w bound`] >>
     simp[RTC_REFL, Abbr `seed`]) >>
  Cases_on `fmp_stage_entry_phase infos ctx fn lbl s.vs_inst_idx`
  >- (qpat_x_assum `fmp_stage_entry_phase _ _ _ _ _ = FmpBeforeUse` mp_tac >>
      fs[fmp_stage_entry_phase_def, fmp_entry_phase_def] >> IF_CASES_TAC >> simp[])
  >- (qexistsl_tac [`seed`,
        `(update_var runner (n2w seed) t) with vs_inst_idx := SUC t.vs_inst_idx`,
        `NONE`] >>
      simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE,
           fmp_locked_floor_def, fmp_entry_snapshot_def] >>
      qexistsl_tac [`infos`, `ctx`, `runner`] >>
      gvs[fmp_frontier_rel_def]) >>
  qexistsl_tac [`seed`,
    `(update_var runner (n2w seed) t) with vs_inst_idx := SUC t.vs_inst_idx`,
    `SOME seed`] >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE,
       fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  gvs[fmp_frontier_rel_def]
QED
Theorem fmp_run_installed_entry_root:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,s.vs_inst_idx) /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn'.fn_blocks = SOME bb' /\
  get_instruction bb' t.vs_inst_idx = SOME (mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner]) /\
  s.vs_current_bb = lbl /\ t.vs_current_bb = lbl /\ s.vs_inst_idx = t.vs_inst_idx /\
  w2n t.vs_initial_fmp = fmp0 /\ bound <= eom /\
  (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
     ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= bound) /\
  initial_fmp_value fmp0 eom <= w2n (raw : bytes32) /\
  w2n raw <= w2n s.vs_fmp ==>
  ?seed t1 floor.
    t1 = (update_var runner (n2w seed) t) with vs_inst_idx := SUC t.vs_inst_idx /\
    fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
    (!k. fmp_target_run k C' fn.fn_name t 1 t1) /\
    lookup_var runner t1 = SOME (n2w seed) /\ fmp0 <= seed /\ seed <= w2n raw /\
    fmp_locked_floor C' fmp0 (w2n raw) fn s seed [] [] floor /\
    (floor = SOME seed <=>
      fmp_stage_entry_phase infos ctx fn lbl s.vs_inst_idx = FmpAfterUse) /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
       ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= seed)
Proof
  strip_tac >>
  drule_all fmp_run_installed_entry_root_floor >> strip_tac >>
  qexistsl_tac [`seed`, `t1`, `floor`] >> gvs[] >>
  IF_CASES_TAC >> simp[]
QED

Theorem fmp_run_entry_jump_root:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn /\
  fn_is_context_entry ctx fn /\ fmp_stage_root infos ctx fn = SOME (entry,rp) /\
  fmp_stage_root_at infos ctx fn lbl = SOME (lbl,s.vs_inst_idx) /\ lbl <> entry /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ s.vs_current_bb = lbl /\
  t.vs_current_bb = lbl /\ t.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
  s.vs_inst_idx = t.vs_inst_idx /\ w2n t.vs_initial_fmp = fmp0 /\
  (!l end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound ==> end_bound <= eom) /\
  initial_fmp_value fmp0 eom <= w2n (raw : bytes32) /\
  w2n raw <= w2n s.vs_fmp ==>
  ?seed t1 floor.
    t1 = (update_var runner (n2w seed) t) with vs_inst_idx := SUC t.vs_inst_idx /\
    fmp_entry_floor_witness infos ctx runner fn fn' fmp0 lbl seed /\
    (!k. fmp_target_run k C' fn.fn_name t 1 t1) /\
    lookup_var runner t1 = SOME (n2w seed) /\ fmp0 <= seed /\ seed <= w2n raw /\
    fmp_locked_floor C' fmp0 (w2n raw) fn s seed [] [] floor /\
    (floor = SOME seed <=>
      fmp_stage_entry_phase infos ctx fn lbl s.vs_inst_idx = FmpAfterUse) /\
    (!l. RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a)) lbl l ==>
       ?end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound /\ end_bound <= seed)
Proof
  strip_tac >> drule_all fmp_lowered_entry_jump_root >> strip_tac >>
  irule fmp_run_installed_entry_root >> rpt (goal_assum (drule_at Any)) >>
  simp[] >> metis_tac[]
QED

Theorem fmp_entry_first_block_before_use:
  wf_function fn /\ first_block_no_preds fn /\ fn_entry_label fn = SOME lbl /\
  fmp_stage_root_at infos ctx fn lbl = NONE ==>
  fmp_stage_entry_phase infos ctx fn lbl 0 = FmpBeforeUse
Proof
  strip_tac >>
  `wf_function (strip_dalloca_restores fn)` by
    metis_tac[fmpRestoreEraseShapeTheory.fmp_strip_wf_function] >>
  `!l. ~MEM lbl (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) l)` by
    (rpt strip_tac >>
     `fn_cfg_edge (strip_dalloca_restores fn) l lbl` by
       metis_tac[makeSsaCurrentAnalysisTheory.current_cfg_edge_succs] >>
     `fn_cfg_edge fn l lbl` by
       metis_tac[fmpRestoreEraseShapeTheory.fmp_strip_cfg] >>
     qpat_x_assum `fn_cfg_edge _ _ _` (strip_assume_tac o SRULE [venomWfTheory.fn_cfg_edge_def]) >>
     qpat_x_assum `fn_entry_label _ = _` mp_tac >>
     Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, unitShapeDefsTheory.first_block_no_preds_def, EVERY_MEM] >>
     metis_tac[]) >>
  simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
  IF_CASES_TAC >> simp[] >>
  qpat_x_assum `MEM lbl (fmp_entry_after_use _ _)`
    (strip_assume_tac o SRULE [fmp_entry_after_use_def, MEM_FLAT, MEM_MAP, PULL_EXISTS]) >>
  gvs[] >> rename1 `MEM lbl (SND (dfs_pre_walk _ [] succ))` >>
  `RTC (\a b. MEM b (cfg_succs_of (cfg_analyze (strip_dalloca_restores fn)) a)) succ lbl` by
    (drule dfs_pre_walk_sound_thm >> simp[cfgDefsTheory.cfg_succs_of_def]) >>
  pop_assum (strip_assume_tac o ONCE_REWRITE_RULE [RTC_CASES2]) >>
  metis_tac[]
QED

Theorem fmp_entry_pending_floor_lock:
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_entry_floor_witness infos ctx runner fn fn' fmp0 sb.vs_current_bb seed /\
  fmp_frontier_rel seed raw0 seed sb.vs_fmp /\
  MEM lbl (cfg_succs_of (cfg_analyze fn) sb.vs_current_bb) /\
  MEM lbl (fmp_entry_after_use infos fn) /\ enters_block fn (jump_to lbl sb) s1 ==>
  fmp_locked_floor C' fmp0 raw0 fn s1 seed [] [] (SOME seed)
Proof
  strip_tac >>
  `s1.vs_current_bb = lbl /\ s1.vs_fmp = sb.vs_fmp` by
    (drule enters_block_control_labels >>
     drule fmp_enters_block_frontier >> simp[jump_to_def]) >>
  `fn.fn_fmp_signature = NONE` by
    (Cases_on `fn.fn_fmp_signature` >>
     fs[fmp_entry_floor_witness_def, fmp_stage_root_at_def,
        fmp_stage_roots_def, fmp_stage_root_def, alistTheory.ALOOKUP_def]) >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  `wf_function (strip_dalloca_restores fn)` by
    (qpat_x_assum `fmp_stage_lowered _ _ _ _ _` mp_tac >>
     simp[fmp_stage_lowered_def] >> strip_tac >>
     `(strip_dalloca_restores fn).fn_fmp_signature = NONE` by
       simp[fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
     qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _` mp_tac >>
     simp[fmpLowerDefsTheory.fmp_lower_function_with_info_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[fmpReclaimDefsTheory.analyze_fmp_reclaims_def, AllCaseEqs()]) >>
  drule_all fmpStageControlSeedPhiTheory.fmp_control_after_use_strip >> strip_tac >>
  drule_all fmp_entry_after_use_has_no_root >>
  disch_then (qspec_then `s1.vs_inst_idx` strip_assume_tac) >>
  drule_all fmp_entry_floor_successor >> strip_tac >>
  simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> fs[fmp_frontier_rel_def]
QED

Theorem fmp_entry_jump_forget_runner:
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn)) /\
  enters_block fn (jump_to lbl sb) s1 ==>
  fmp_locked_floor C' fmp0 raw0 fn s1 fmp0 [] [] NONE
Proof
  strip_tac >> drule enters_block_control_labels >> simp[jump_to_def] >> strip_tac >>
  simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  simp[fmp_stage_entry_phase_def, fmp_entry_phase_def]
QED
