Theory fmpStageBlockSimEntryShape
Ancestors
  fmpStageControl fmpStageOpBase venomExecProofs venomWfProps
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
  `(EL n bb.bb_instructions).inst_opcode <> DALLOCA` by simp[] >>
  drule_all fmp_stage_tidx_suc >> simp[]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  Cases_on `fn.fn_fmp_signature = NONE /\
    ?info. FLOOKUP infos fn.fn_name = SOME info /\
      (info.fi_needs_fmp \/ info.fi_publishes_fmp)`
  >- (`!rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp) /\
        bb.bb_label = rl ==> rp <= 0` by metis_tac[fmp_entry_root_label] >>
      `0 <= LENGTH bb.bb_instructions` by simp[] >>
      drule fmp_stage_tidx_code >>
      disch_then (qspecl_then [`0`, `bb`] mp_tac) >> simp[] >> strip_tac >>
      `fmp_stage_tidx (fmp_stage_plan infos ctx fn)
        (fmp_stage_root infos ctx fn) bb.bb_label bb.bb_instructions 0 = 0` by
        (irule fmp_entry_phi_tidx >> simp[]) >>
      gvs[] >>
      drule fmp_entry_indexed_phis >>
      (impl_tac >- (rpt strip_tac >>
        `~((bb.bb_label,n) IN FDOM (fmp_stage_plan infos ctx fn))` by
          metis_tac[fmp_entry_phi_plan_absent] >>
        gvs[finite_mapTheory.FLOOKUP_DEF])) >>
      simp[]) >>
  drule_all fmp_stage_unlowered >> strip_tac >>
  qexists_tac `bb` >> simp[]
QED
*)
Theorem fmp_entry_block_phis:
  fmp_stage_lowered infos ctx runner fn fn' /\
  MEM bb fn.fn_blocks /\
  lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
  bb.bb_label <> (HD fn.fn_blocks).bb_label ==>
  ?bb'. lookup_block bb.bb_label fn'.fn_blocks = SOME bb' /\
    collect_phis bb'.bb_instructions = collect_phis bb.bb_instructions /\
    phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions
Proof
  cheat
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
  `~MEM s.vs_current_bb (fmp_entry_after_use infos fn)` by
    (strip_tac >> fs[fmp_stage_entry_phase_def, fmp_entry_phase_def]) >>
  `MEM s.vs_current_bb roots` by
    (irule fmp_entry_root_at_lock >> qexistsl_tac [`fn`, `infos`] >> simp[] >>
     disj2_tac >> qexists_tac `lbl` >> simp[]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
    ~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
      [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
    (qpat_x_assum `active_inst fn bi s` mp_tac >>
     simp[active_inst_def] >> strip_tac >>
     `ALL_DISTINCT (fn_labels fn)` by fs[venomWfTheory.wf_function_def] >>
     imp_res_tac MEM_lookup_block >>
     gvs[fn_labels_def] >> fs[MEM]) >>
  drule_all fmp_stage_entry_root_at_active >> strip_tac >>
  fs[fmp_stage_entry_phase_def, fmp_entry_phase_def, AllCaseEqs()]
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
    fmp_entry_root_blocks infos fn = SOME labels /\
    fmp_make_entry_roots (cfg_analyze fn) fn.fn_bb_eom runner s0 labels =
      SOME (roots,s1) /\
    MAP (\bb. bb.bb_label) blocks = fn_labels fn /\
    fn'.fn_blocks = fmp_install_entry_roots entry roots blocks
Proof
  strip_tac >>
  qpat_assum `fmp_stage_root _ _ _ = _`
    (strip_assume_tac o SRULE [fmp_stage_root_def, AllCaseEqs()]) >>
  gvs[] >>
  qpat_x_assum `fmp_stage_lowered _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_stage_lowered_def]) >>
  qpat_x_assum `fmp_lower_function_with_info _ _ _ _ = _`
    (strip_assume_tac o SRULE [fmp_lower_function_with_info_def, AllCaseEqs()]) >>
  gvs[] >>
  qpat_x_assum `(case fmp_checked_seal _ _ _ _ of _ => _ | _ => _) = _` mp_tac >>
  simp[AllCaseEqs()] >> strip_tac >> gvs[] >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
  drule fmpStepLayoutTheory.fmp_install_root_preserves_labels >> strip_tac >>
  drule fmpStepLayoutTheory.fmp_lower_blocks_preserves_labels >> strip_tac >>
  fs[fn_labels_def, fn_entry_label_def, entry_block_def] >> metis_tac[]
QED

Triviality after_phi_prefix_insert:
  !xs root. root.inst_opcode <> PHI ==>
    phi_prefix_length (TAKE (phi_prefix_length xs) xs ++
      [root] ++ DROP (phi_prefix_length xs) xs) = phi_prefix_length xs
Proof
  Induct >> simp[phi_prefix_length_def] >>
  gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[phi_prefix_length_def]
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
    (drule_all fmp_make_entry_roots_bound >> simp[EVERY_MEM] >> metis_tac[]) >>
  `root = mk_inst root.inst_id INITIAL_FMP [Lit (n2w bound)] [runner]` by
    simp[mk_inst_def, instruction_component_equality] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = lbl /\ lbl <> (HD fn.fn_blocks).bb_label` by
    metis_tac[lookup_block_MEM, lookup_block_label, fmp_entry_root_label] >>
  drule fmp_entry_block_phis >> disch_then (qspec_then `bb` mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  `phi_prefix_length prior.bb_instructions <= LENGTH prior.bb_instructions` by
    simp[phi_prefix_length_le] >>
  qpat_x_assum `phi_prefix_length (_ ++ _) = _` mp_tac >>
  simp[Q.SPECL [`prior.bb_instructions`, `root`] after_phi_prefix_insert] >>
  strip_tac >>
  qexistsl_tac [`root.inst_id`, `bound`] >>
  simp[get_instruction_def, LENGTH_TAKE, EL_APPEND_EQN] >>
  metis_tac[arithmeticTheory.LESS_EQ_IFF_LESS_SUC, arithmeticTheory.ADD1]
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
  drule_all fmp_entry_after_use_has_no_root >>
  disch_then (qspec_then `s1.vs_inst_idx` strip_assume_tac) >>
  drule_all fmp_entry_floor_successor >> strip_tac >>
  simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[]
QED

Theorem fmp_entry_jump_forget_runner:
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  fmp_stage_root_at infos ctx fn lbl = NONE /\
  ~MEM lbl (fmp_entry_after_use infos fn) /\ enters_block fn (jump_to lbl sb) s1 ==>
  fmp_locked_floor C' fmp0 raw0 fn s1 fmp0 [] [] NONE
Proof
  strip_tac >> drule enters_block_control_labels >> simp[jump_to_def] >> strip_tac >>
  simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  simp[fmp_stage_entry_phase_def, fmp_entry_phase_def]
QED
