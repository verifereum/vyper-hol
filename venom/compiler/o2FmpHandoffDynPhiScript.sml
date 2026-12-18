Theory o2FmpHandoffDynPhi
Ancestors
  o2FmpHandoffDynMap o2FmpHandoffDynRoots o2FmpHandoffDynSep
  o2FmpHandoffFrame o2FmpHandoffOrdinary o2FmpSourceSites o2PassContract
  o2FmpLoweringHandoffDefs
  fmpStageBlockSimEntryAssembly fmpStageBlockSimEntryShape fmpStageFocus
  fmpStageRel fmpRestoreErase fmpLowerDefs o1FrameLockstep frameCfgBoundary
  contextCodegenRel venomExecProofs venomWf venomInst venomState
  ptrDiscipline livenessDefs finite_map list

Theorem fmp_dyn_jump_gen_step:
  inst_wf i /\ MEM i.inst_opcode [JMP; JNZ; DJMP] ==>
  o2FmpLoweringHandoffDefs$gen_step i t R = R
Proof
  strip_tac >>
  `is_terminator i.inst_opcode` by fs[is_terminator_def] >>
  `i.inst_outputs = []` by metis_tac[terminator_no_outputs] >>
  fs[o2FmpLoweringHandoffDefsTheory.gen_step_def,
     o2FmpLoweringHandoffDefsTheory.dyn_alloc_site_def, set_prov_def, MEM, DRESTRICT_UNIV]
QED

Theorem fmp_dyn_entered_visit_roots:
  enters_block fn s t ==>
  o2FmpLoweringHandoffDefs$visit_roots R (ev,fn,i,t) =
  o2FmpLoweringHandoffDefs$entry_roots fn t R
Proof
  strip_tac >> drule enters_block_control_labels >> strip_tac >>
  fs[enters_block_def, o2FmpLoweringHandoffDefsTheory.visit_roots_def,
     o2FmpLoweringHandoffDefsTheory.block_entry_visit_def]
QED

Triviality fmp_dyn_phi_lookup:
  collect_phis ts = collect_phis ss /\
  FLOOKUP (o2FmpLoweringHandoffDefs$phis_roots prev (vars : string |-> num # num) ts) v = SOME g ==>
  ?u. phi_eff prev v ss = SOME (Var u) /\ FLOOKUP vars u = SOME g
Proof
  strip_tac >>
  `phi_eff prev v ts = phi_eff prev v ss` by
    (`phi_read prev v ts = phi_read prev v ss` by
       metis_tac[fmp_entry_phi_read_collect] >>
     simp[phi_eff_def]) >>
  qpat_x_assum `FLOOKUP _ v = SOME g` mp_tac >>
  simp[fmp_dyn_phi_roots_as_prov, FLOOKUP_phis_prov] >>
  Cases_on `phi_eff prev v ss` >> simp[] >>
  rename1 `phi_eff prev v ss = SOME op` >>
  Cases_on `op` >> simp[op_prov_def]
QED

Triviality fmp_dyn_jump_phi_origin:
  fmp_handoff_frame_pre fr T D pt.fdp_prefix pt.fdp_sites pt.fdp_lo
    pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst a pt.fdp_target /\
  a = fmp_handoff_align pt.fdp_source pt.fdp_target /\
  MEM pt.fdp_inst.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k fr.hfr_source pt.fdp_inst a = OK (jump_to lbl a) /\
  enters_block fr.hfr_fn (jump_to lbl a) next.fdp_source /\
  enters_block fr.hfr_fn' (jump_to lbl pt.fdp_target) tphi /\
  next.fdp_prov = entry_prov fr.hfr_fn (jump_to lbl a) pt.fdp_prov /\
  MEM v (fmp_dyn_live fr next) /\
  FLOOKUP (o2FmpLoweringHandoffDefs$entry_roots fr.hfr_fn' tphi R).re_vars v = SOME g ==>
  ?u. MEM u (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars u = SOME g /\
      FLOOKUP next.fdp_prov v = FLOOKUP pt.fdp_prov u
Proof
  strip_tac >>
  drule fmp_handoff_pre_reachable >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `first_block_no_preds fr.hfr_fn` by
    fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def] >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  drule_all fmp_entry_jump_phis_at >>
  disch_then (qx_choosel_then [`pb`, `bb`, `bt`, `epb`, `ebb`, `tentry`]
    strip_assume_tac) >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn' /\
   a.vs_current_bb = pt.fdp_target.vs_current_bb` by
    fs[fmp_frame_rel_at_def, LET_THM] >>
  `lookup_block bb.bb_label fr.hfr_fn.fn_blocks = SOME bb /\
   bb.bb_label <> (HD fr.hfr_fn.fn_blocks).bb_label` by simp[] >>
  drule_all fmp_entry_block_phis >>
  disch_then (qx_choose_then `bt'` strip_assume_tac) >>
  `bt' = bt` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bt' = bt` SUBST_ALL_TAC >>
  `tphi.vs_current_bb = lbl /\ tphi.vs_prev_bb = SOME a.vs_current_bb` by
    (qpat_assum `enters_block fr.hfr_fn' _ tphi`
       (mp_tac o MATCH_MP enters_block_control_labels) >> simp[jump_to_def]) >>
  qpat_assum `tphi.vs_current_bb = lbl` (fn loc =>
  qpat_assum `tphi.vs_prev_bb = SOME a.vs_current_bb` (fn prev =>
  qpat_assum `lookup_block lbl fr.hfr_fn'.fn_blocks = SOME bt` (fn lookup =>
    qpat_x_assum `FLOOKUP (o2FmpLoweringHandoffDefs$entry_roots _ _ _).re_vars _ = _`
      (assume_tac o SIMP_RULE (srw_ss())
        [o2FmpLoweringHandoffDefsTheory.entry_roots_def, loc, prev, lookup])))) >>
  drule_all fmp_dyn_phi_lookup >> strip_tac >>
  qexists_tac `u` >> simp[] >>
  conj_tac
  >- (`next.fdp_source.vs_current_bb = lbl /\
       next.fdp_source.vs_inst_idx = phi_prefix_length bb.bb_instructions` by
        (qpat_assum `next.fdp_source = _` (fn th =>
           mp_tac (AP_TERM ``(\s:venom_state. s.vs_current_bb)`` th) >>
           mp_tac (AP_TERM ``(\s:venom_state. s.vs_inst_idx)`` th)) >>
         SIMP_TAC (srw_ss()) [jump_to_def]) >>
      qpat_assum `next.fdp_source.vs_current_bb = lbl` (fn loc =>
      qpat_assum `next.fdp_source.vs_inst_idx = _` (fn idx =>
      qpat_assum `lookup_block lbl fr.hfr_fn.fn_blocks = SOME bb` (fn lookup =>
      qpat_assum `fmp_erased_index bb.bb_instructions (phi_prefix_length _) = _` (fn erased =>
        qpat_x_assum `MEM v (fmp_dyn_live fr next)`
          (assume_tac o SIMP_RULE (srw_ss()) [fmp_dyn_live_def, LET_THM, loc, idx, lookup, erased]))))) >>
      drule_all fmp_entry_lowered_analysis >> strip_tac >>
      drule_all fmp_entry_effect_live_erased >>
      qpat_assum `a = _` (fn align =>
      qpat_assum `lookup_block a.vs_current_bb fr.hfr_fn.fn_blocks = SOME pb` (fn lookup =>
      qpat_assum `fmp_erased_index pb.bb_instructions a.vs_inst_idx = _` (fn idx =>
        SIMP_TAC (srw_ss()) ([align, fmp_handoff_align_def, fmp_dyn_live_def, LET_THM] @
          map (SIMP_RULE (srw_ss()) [align, fmp_handoff_align_def]) [lookup, idx]))))) >>
  qpat_assum `phi_eff (SOME a.vs_current_bb) v bb.bb_instructions = _` (fn eff =>
  qpat_assum `lookup_block lbl fr.hfr_fn.fn_blocks = SOME bb` (fn lookup =>
  qpat_assum `a = _` (fn align =>
  qpat_assum `next.fdp_prov = _` (fn prov =>
    SIMP_TAC (srw_ss()) [prov, entry_prov_def, jump_to_def, lookup,
      FLOOKUP_phis_prov, eff, SIMP_RULE (srw_ss()) [align] eff, op_prov_def]))))
QED

(* Use the jump point after the optional restore and the immediate PHI entry. *)
Theorem fmp_dyn_generation_map_jump:
  fmp_handoff_frame_pre fr T D pt.fdp_prefix pt.fdp_sites pt.fdp_lo
    pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst a pt.fdp_target /\
  fmp_handoff_frame_pre fr next.fdp_restored D next.fdp_prefix next.fdp_sites
    next.fdp_lo next.fdp_floor next.fdp_prov next.fdp_taint next.fdp_inst
    (fmp_handoff_align next.fdp_source next.fdp_target) next.fdp_target /\
  a = fmp_handoff_align pt.fdp_source pt.fdp_target /\
  MEM pt.fdp_inst.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k fr.hfr_source pt.fdp_inst a = OK (jump_to lbl a) /\
  enters_block fr.hfr_fn (jump_to lbl a) next.fdp_source /\
  enters_block fr.hfr_fn' (jump_to lbl pt.fdp_target) tphi /\
  next.fdp_prov = entry_prov fr.hfr_fn (jump_to lbl a) pt.fdp_prov /\
  next.fdp_sites SUBMAP pt.fdp_sites /\
  fmp_dyn_generation_map fr pt R rmap /\
  R' = o2FmpLoweringHandoffDefs$entry_roots fr.hfr_fn' tphi R ==>
  fmp_dyn_generation_map fr next R' rmap /\
  !g. fmp_dyn_live_generation fr next R' g ==> fmp_dyn_live_generation fr pt R g
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `R'.re_sites = R.re_sites` by
    (qpat_assum `R' = _` SUBST1_TAC >>
     simp[o2FmpLoweringHandoffDefsTheory.entry_roots_def] >> CASE_TAC >> simp[]) >>
  `!v g. MEM v (fmp_dyn_live fr next) /\ FLOOKUP R'.re_vars v = SOME g ==>
    fmp_dyn_live_generation fr pt R g /\
    ?site. FLOOKUP rmap g = SOME site /\ FLOOKUP next.fdp_prov v = SOME site` by
    (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `R' = _` (fn th =>
       qpat_assum `FLOOKUP R'.re_vars v = SOME g` (assume_tac o REWRITE_RULE [th])) >>
     drule_all fmp_dyn_jump_phi_origin >> strip_tac >>
     simp[fmp_dyn_live_generation_def] >> conj_tac >- metis_tac[] >>
     qpat_assum `fmp_dyn_generation_map fr pt R rmap`
       (mp_tac o Q.SPECL [`u`, `g`] o CONJUNCT1 o CONJUNCT2 o
         REWRITE_RULE [fmp_dyn_generation_map_def]) >>
     simp[] >> metis_tac[]) >>
  conj_tac
  >- (irule fmp_dyn_generation_map_restrict >> conj_tac
      >- (qexistsl_tac [`R`, `pt`] >> asm_rewrite_tac[]) >>
      qexists_tac `D` >> first_assum ACCEPT_TAC) >>
  simp[fmp_dyn_live_generation_def] >> rpt strip_tac >>
  qpat_assum `!v g. _` (qspecl_then [`v`, `g`] mp_tac) >>
  simp[fmp_dyn_live_generation_def]
QED
