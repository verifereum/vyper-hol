Theory o2FmpFrameInvariant
Ancestors
  o2FmpFrameEntry o2FmpLoweringHandoffDefs o2FmpSplice o2FmpSourceSites
  o2FmpCallEntry o1PassLift frameRawProjection contextRawReachable
  fmpStageFocus fmpStageRel fmpStageOpFrame fmpStageReclaimSound
  fmpLowerSequenceExec fmpEntryRootPhase fmpLedgerProps fmpWfDefs venomLayout
  o1PassContract o2PassContract contextCodegenRel contextActiveInstProps
  venomExecProofs venomExecSemantics venomInst venomInstProps fnBlockBodySteps venomWf venomState
  fmpRestoreErase fmpRestoreEraseProps fmpRestoreEraseCertified fmpSourceRestoreCertificate
  fmpStageDallocaInput fmpStageFmpStepsInvokePosition
  ptrDisciplineEmptyTaint fmpRestoreCheck words finite_map arithmetic list

Definition fmp_stretch_frame_inv_def:
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
      sm stk fl elo lo s <=>
    (~fn_is_context_entry X g ==>
      fmp_frontier_rel (case fl of NONE => fmp0 | SOME n => n)
        raw0 elo (n2w (fmp_frame_base raw0 stk))) /\
    (~fn_is_context_entry X g /\ fmp_sig_flag (\sig. sig.fms_has_fmp_param) g' ==>
      fl <> NONE) /\
    (fn_is_context_entry X g ==>
      fn_is_context_entry ctx g /\
      case fmp_stage_entry_phase infos ctx g s.vs_current_bb s.vs_inst_idx of
        FmpBeforeUse => fl = NONE
      | FmpPendingRoot => fl = NONE
      | FmpAfterUse =>
          fl = SOME seed /\
          fmp_entry_floor_witness infos ctx runner g g' fmp0 s.vs_current_bb seed) /\
    (!n. fl = SOME n ==> fmp0 <= n) /\
    (~fn_is_context_entry X g ==>
      fmp_stretch_floor sm raw0 lo eom stk s.vs_fmp fl) /\
    (fn_is_context_entry X g ==> !n. fl = SOME n ==>
      n <= raw0 /\ n <= lo /\ fmp_sites_ok sm n raw0 lo s.vs_fmp /\
      ?ending. FLOOKUP g.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= n)
End

Theorem fmp_stretch_internal_entry_inv:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    sm lo stk PG G tn p fl g g' ei s t /\
  ~fn_is_context_entry X g ==>
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom sm stk fl lo lo
    (s with vs_gas_readings := t.vs_gas_readings) /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm
Proof
  strip_tac >>
  qpat_x_assum `fmp_stretch_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SRULE [fmp_stretch_entry_def, LET_THM]) >>
  qpat_x_assum `!gs. ?stk_gs. _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  `fmp_frame_base (w2n fmp) stk = w2n s.vs_fmp` by
    (drule_all fmp_frame_reachable_entry_base >>
     drule fmp_stack_gas_variant_base >> simp[fmp_src_root_def]) >>
  simp[fmp_stretch_frame_inv_def] >>
  Cases_on `fl` >> fs[fmp_stretch_floor_def] >>
  simp[FLOOKUP_EXT, FUN_EQ_THM] >>
  qx_gen_tac `key` >> PairCases_on `key` >>
  simp[FLOOKUP_DRESTRICT] >>
  Cases_on `FLOOKUP sm (key0,key1)` >> simp[] >>
  rename1 `FLOOKUP sm (_,_) = SOME site` >> PairCases_on `site` >>
  fs[fmp_sites_ok_def] >> res_tac >> decide_tac
QED

Triviality fmp_context_focus_floor_geometry:
  fn_is_context_entry ctx g /\
  fmp_stage_entry_phase infos ctx g s.vs_current_bb s.vs_inst_idx = FmpAfterUse /\
  fmp_entry_floor_witness infos ctx runner g g' fmp0 s.vs_current_bb seed /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom
    eb elo lo restored g g' PG G tn s t (SOME seed) ==>
  fmp0 <= seed /\ seed <= raw0 /\ seed <= lo /\
  fmp_sites_ok sm seed raw0 lo s.vs_fmp /\
  ?ending. FLOOKUP g.fn_bb_eom s.vs_current_bb = SOME ending /\ ending <= seed
Proof
  strip_tac >>
  drule fmp_entry_floor_witness_block_end >> strip_tac >>
  `fmp0 <= seed` by
    (qpat_assum `fmp_entry_floor_witness _ _ _ _ _ _ _ _`
       (strip_assume_tac o SRULE [fmp_entry_floor_witness_def]) >>
     gvs[initial_fmp_value_def] >>
     mp_tac (Q.INST [`n` |-> `MAX (w2n (bound:bytes32)) fmp0`] ceil32_ge) >> rw[MAX_DEF] >> decide_tac) >>
  `fmp_stage_roots infos ctx g <> []` by
    (strip_tac >> fs[fmp_entry_floor_witness_def, fmp_stage_root_at_def]) >>
  `~fmp_stage_before_root infos ctx g s.vs_current_bb s.vs_inst_idx` by
    simp[fmp_stage_before_root_def] >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SRULE [fmp_focus_rel_at_def]) >>
  simp[] >>
  qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
  Cases_on `fmp_stage_roots infos ctx g` >> fs[] >>
  strip_tac >>
  qpat_x_assum `fmp_stage_frontier _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[fmp_stage_frontier_def, fmp_frontier_rel_def] >>
  strip_tac >> simp[] >>
  fs[fmp_ledger_ok_def] >> decide_tac
QED

Theorem fmp_stretch_context_entry_inv:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  runner = FST (fresh_ir_var sp) /\
  fmp_stretch_root D X X' vs' fmp eom gs /\
  fmp_stretch_entry D X (fmp_src_root vs' fmp gs) vs' fmp eom
    FEMPTY fmp0 [] PG G tn p NONE g g' ei s t /\
  lookup_function g.fn_name X.ctx_functions = SOME g /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp g out /\
  out.fpo_function = g' /\
  fmp_lowering_view X' g observed /\
  fmp_stretch_callees Del X X' vs' fmp eom g /\
  fn_is_context_entry X g /\
  fmp_stage_lowered infos observed.cu_context runner g g' ==>
  ?n t0 lo0 fl0 lbl bb'.
    fn_entry_label g' = SOME lbl /\
    lookup_block lbl g'.fn_blocks = SOME bb' /\
    n <= 1 /\ t.vs_inst_idx + n < LENGTH bb'.bb_instructions /\
    (!k. fmp_target_run k X' g'.fn_name t n t0) /\
    (n = 0 /\ t0 = t \/
     n = 1 /\ ?id bound tail.
       bb'.bb_instructions =
         mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
       t0 = (update_var runner (n2w (initial_fmp_value fmp0 (w2n bound))) t)
              with vs_inst_idx := 1) /\
    fmp_focus_rel_at infos observed.cu_context runner lo0
      D FEMPTY fmp0 raw0 eom raw0 fmp0 lo0 F g g' PG G tn
      (s with vs_gas_readings := t.vs_gas_readings) t0 fl0 /\
    fmp_stretch_frame_inv infos observed.cu_context runner lo0 X g g'
      fmp0 raw0 eom FEMPTY [] fl0 fmp0 lo0
      (s with vs_gas_readings := t.vs_gas_readings)
Proof
  strip_tac >> drule_all fmp_stretch_context_entry >>
  disch_then (qx_choosel_then [`n`, `t0`, `lo0`, `fl0`, `lbl`, `bb'`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`n`, `t0`, `lo0`, `fl0`, `lbl`, `bb'`] >>
  simp[fmp_stretch_frame_inv_def] >>
  Cases_on `fmp_stage_entry_phase infos observed.cu_context g
              s.vs_current_bb s.vs_inst_idx` >> fs[] >>
  drule_at (Pos last) fmp_context_focus_floor_geometry >> gvs[] >> simp[fmp_sites_ok_def, FLOOKUP_EMPTY]
QED

Triviality raw_reachable_no_phi:
  !vr X g i s. raw_reachable vr X g i s ==>
  EVERY wf_function X.ctx_functions ==> i.inst_opcode <> PHI
Proof
  ho_match_mp_tac raw_reachable_strongind >> rpt conj_tac >>
  rpt gen_tac >> ntac 2 strip_tac
  >- (irule functionInlinerSiteShapeTheory.entered_active_non_phi >> metis_tac[lookup_function_MEM, EVERY_MEM])
  >- (drule_all step_preserves_control_flow >> strip_tac >>
      drule raw_reachable_members >> simp[EVERY_MEM] >> strip_tac >>
      `wf_function g` by metis_tac[EVERY_MEM] >>
      fs[active_inst_def] >>
      `bb' = bb` by metis_tac[wf_lookup_block, optionTheory.SOME_11] >>
      gvs[] >>
      strip_tac >>
      `bb_well_formed bb` by (fs[wf_function_def, EVERY_MEM] >> metis_tac[]) >>
      `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
      drule_all phi_before_non_phi >> simp[])
  >- (irule functionInlinerSiteShapeTheory.entered_active_non_phi >>
      drule raw_reachable_members >> metis_tac[EVERY_MEM])
  >> irule functionInlinerSiteShapeTheory.entered_active_non_phi >>
  metis_tac[lookup_function_MEM, EVERY_MEM]
QED

Theorem frame_reachable_no_phi:
  EVERY wf_function X.ctx_functions /\
  frame_reachable F vr X stk PG G tn g i s /\ active_inst g i s ==>
  i.inst_opcode <> PHI
Proof
  metis_tac[frame_reachable_raw, raw_reachable_no_phi]
QED

Theorem fmp_context_phase_suc:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  fn_is_context_entry X g /\
  fmp_stage_lowered infos ctx runner g g' /\ active_inst g i s /\
  i.inst_opcode <> PHI ==>
  fmp_stage_entry_phase infos ctx g s.vs_current_bb (SUC s.vs_inst_idx) =
    fmp_stage_entry_phase infos ctx g s.vs_current_bb s.vs_inst_idx
Proof
  strip_tac >>
  `wf_function g /\ entry_fn_no_params g` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM,
        fn_is_context_entry_def] >>
     res_tac >> fs[o1_fn_shape_at_def]) >>
  `i.inst_opcode <> RETPC_PARAM` by
    (drule active_inst_mem_fn_insts >> fs[entry_fn_no_params_def, EVERY_MEM] >>
     strip_tac >> res_tac >> gvs[is_param_opcode_iff]) >>
  irule fmp_entry_phase_ordinary_suc >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb g.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block] >>
  metis_tac[fmp_ordinary_root_at_boundary, MEM]
QED

Theorem fmp_stretch_frame_inv_ordinary:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  fmp_stage_lowered infos ctx runner g g' /\ active_inst g i s /\
  ~is_terminator i.inst_opcode /\
  ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
  step_inst k X i s = OK u /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo s /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry ==>
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom sm stk fl elo lo
    (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry
Proof
  strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `MEM i (fn_insts g)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_opcode <> ALLOCA /\ pre_fmp_opcode i.inst_opcode` by
    (fs[EVERY_MEM, pre_fmp_syntax_ok_def] >> metis_tac[]) >>
  `u.vs_fmp = s.vs_fmp` by metis_tac[fmp_source_nonalloc_frontier, MEM] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  `i.inst_opcode <> PHI` by metis_tac[step_inst_ok_imp_not_phi] >>
  Cases_on `fn_is_context_entry X g` >> fs[fmp_stretch_frame_inv_def] >>
  drule_all fmp_context_phase_suc >> simp[]
QED

Theorem fmp_stretch_frame_inv_block_entry:
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo s /\
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst k X i s = OK (jump_to lbl s) /\ enters_block g (jump_to lbl s) s1 /\
  fmp_focus_rel_at infos ctx runner seed1 D sm fmp0 raw0 eom
    (fmp_frame_base raw0 stk) elo lo1 F g g' PG
    (entry_prov g (jump_to lbl s) G) (entry_taint_vars g (jump_to lbl s) tn)
    s1 t1 fl1 /\
  (fn_is_context_entry X g ==>
    case fmp_stage_entry_phase infos ctx g s1.vs_current_bb s1.vs_inst_idx of
      FmpBeforeUse => fl1 = NONE
    | FmpPendingRoot => fl1 = NONE
    | FmpAfterUse =>
        fl1 = SOME seed1 /\
        fmp_entry_floor_witness infos ctx runner g g' fmp0 s1.vs_current_bb seed1) /\
  (~fn_is_context_entry X g ==> fl1 = fl) /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry ==>
  fmp_stretch_frame_inv infos ctx runner seed1 X g g' fmp0 raw0 eom
    sm stk fl1 elo lo1 s1 /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `s1.vs_fmp = s.vs_fmp` by
    (drule fmp_enters_block_frontier >> simp[jump_to_def]) >>
  qpat_x_assum `MEM _ [JMP; JNZ; DJMP]` kall_tac >>
  Cases_on `fn_is_context_entry X g` >> fs[fmp_stretch_frame_inv_def]
  >- (Cases_on `fmp_stage_entry_phase infos ctx g s1.vs_current_bb s1.vs_inst_idx` >>
      fs[] >> drule_all fmp_context_focus_floor_geometry >> strip_tac >> gvs[]) >>
  Cases_on `fl` >> gvs[fmp_stretch_floor_def] >>
  fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def, fmp_frontier_rel_def] >>
  decide_tac
QED

Theorem fmp_stretch_frame_inv_invoke:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  fmp_stage_lowered infos ctx runner g g' /\ active_inst g i s /\
  i.inst_opcode = INVOKE /\
  fmp_stretch_res D X vr eom sm fl callee_stk callee r r' /\
  invoke_result i.inst_outputs s r = OK u /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo s /\
  stack_gas_variant stk stk1 /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry ==>
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom sm stk1 fl elo lo
    (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk1} = sm_entry
Proof
  strip_tac >>
  `u.vs_current_bb = s.vs_current_bb /\ u.vs_fmp = s.vs_fmp` by
    (Cases_on `r` >> fs[invoke_result_def, AllCaseEqs()] >>
     Cases_on `r'` >> fs[fmp_stretch_res_def] >>
     drule_all source_return_vars >> strip_tac >>
     drule bind_outputs_allocation_frame >>
     simp[adopt_return_fmp_def, merge_callee_state_def]) >>
  `i.inst_opcode <> PHI` by simp[] >>
  drule fmp_stack_gas_variant_base >> strip_tac >>
  Cases_on `fn_is_context_entry X g` >> fs[fmp_stretch_frame_inv_def]
  >- (drule_all fmp_context_phase_suc >> simp[]) >>
  Cases_on `stk` >> Cases_on `stk1` >> fs[stack_gas_variant_def] >>
  `stack_gas_variant (h::t) (h'::t')` by simp[stack_gas_variant_def] >>
  qpat_assum `stack_gas_variant (h::t) (h'::t')` (fn th =>
    irule (iffLR (SPEC_ALL (MATCH_MP (SPEC_ALL fmp_stack_gas_variant_floor) th)))) >>
  simp[]
QED

Triviality fmp_source_restore_roots:
  fmp_stage_lowered infos ctx runner g g' /\
  g.fn_fmp_signature = NONE /\ MEM i (fn_insts g) /\ i.inst_opcode = SETFMP ==>
  fmp_stage_roots infos ctx g <> []
Proof
  strip_tac >>
  `pre_fmp_syntax_ok g` by fs[fmp_stage_lowered_def] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts g)` by
    (qpat_assum `FILTER _ _ = [alloc]` (mp_tac o AP_TERM ``MEM (alloc:instruction)``) >>
     simp[MEM_FILTER]) >>
  drule_all fmp_dalloca_lowered_needs >> strip_tac >>
  drule_all fmp_stage_root_exists >> strip_tac >>
  Cases_on `fn_is_context_entry ctx g` >-
    (`IS_SOME (fmp_stage_root infos ctx g)` by simp[] >>
     drule_all fmp_stage_entry_roots_defined >> strip_tac >>
     drule fmp_entry_roots_nonempty >> simp[fmp_stage_roots_def]) >>
  simp[fmp_stage_roots_def]
QED

Triviality fmp_source_restore_cut_region:
  wf_function g /\ g.fn_fmp_signature = NONE /\
  active_inst g i s /\ i.inst_opcode = SETFMP /\ step_inst k X i s = OK u /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo F g g' PG G tv s t ==>
  ?r. i.inst_operands = [Var r.fr_mark] /\
      lookup_var r.fr_mark s = SOME u.vs_fmp /\ elo <= r.fr_lo
Proof
  strip_tac >>
  `fmp_stage_lowered infos ctx runner g g'` by fs[fmp_frame_rel_at_def] >>
  `MEM i (fn_insts g)` by metis_tac[active_inst_mem_fn_insts] >>
  drule_all fmp_source_restore_roots >> strip_tac >>
  `erase_dalloca_restores infos g = strip_dalloca_restores g` by
    fs[fmp_stage_lowered_def] >>
  qpat_x_assum `active_inst _ _ _`
    (strip_assume_tac o SRULE [active_inst_def]) >>
  `lookup_block s.vs_current_bb g.fn_blocks = SOME bb` by
    metis_tac[wf_lookup_block] >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SETFMP` by simp[] >>
  `?block. MEM (block,s.vs_inst_idx) (certified_dalloca_restores infos g)` by
    (qpat_assum `MEM bb g.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qexists `n` >> irule fmp_erased_restore_certified >> gvs[]) >>
  drule fmp_certified_restore_point >> strip_tac >>
  drule_all fmp_source_restore_head >> strip_tac >>
  qpat_x_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
  Cases_on `fmp_stage_roots infos ctx g` >> fs[] >> strip_tac >>
  `~fmp_stage_before_root infos ctx g s.vs_current_bb s.vs_inst_idx` by
    (strip_tac >> gvs[]) >>
  gvs[] >>
  rename1 `MAP _ regions = _` >> Cases_on `regions` >> gvs[] >>
  rename1 `elo <= region.fr_lo` >> qexists `region` >> simp[] >>
  Cases_on `lookup_var region.fr_mark s` >>
  gvs[step_inst_non_invoke, step_inst_base_def, eval_operand_def]
QED

Theorem fmp_source_restore_cut_sites:
  fmp_sites_ok sm n raw0 lo old ==>
  fmp_sites_ok
    (DRESTRICT sm {key | FST key + SND key <= w2n new /\
                         sm ' key <> (r.fr_lo,r.fr_site)}) n raw0 lo new
Proof
  simp[fmp_sites_ok_def, FLOOKUP_DRESTRICT, AllCaseEqs()] >>
  metis_tac[]
QED

Triviality fmp_source_restore_inherited_sites:
  eb <= w2n (u:bytes32) /\ elo <= r.fr_lo /\
  (!b z c id. FLOOKUP sm (b,z) = SOME (c,id) ==>
    (eb <= b <=> elo <= c) /\ (b < eb ==> b + z <= eb)) ==>
  DRESTRICT (DRESTRICT sm {key | FST key + SND key <= w2n u /\
                               sm ' key <> (r.fr_lo,r.fr_site)})
    {key | FST key < eb} = DRESTRICT sm {key | FST key < eb}
Proof
  strip_tac >> simp[FLOOKUP_EXT, FUN_EQ_THM] >>
  qx_gen_tac `key` >> PairCases_on `key` >>
  Cases_on `key0 < eb` >> simp[FLOOKUP_DRESTRICT] >>
  Cases_on `FLOOKUP sm (key0,key1)`
  >- (IF_CASES_TAC >> simp[]) >>
  rename1 `FLOOKUP sm (_,_) = SOME site` >> PairCases_on `site` >>
  qpat_assum `!b z c id. _` drule >> strip_tac >>
  `key0 + key1 <= w2n u /\ site0 <> r.fr_lo` by decide_tac >>
  fs[FLOOKUP_DEF]
QED

Theorem fmp_stretch_frame_inv_source_restore_cut:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  fmp_stage_lowered infos ctx runner g g' /\ active_inst g i s /\
  i.inst_opcode = SETFMP /\ step_inst k X i s = OK u /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo s /\
  (!n. fmp_sites_ok sm n raw0 lo s.vs_fmp ==> fmp_sites_ok sm1 n raw0 lo u.vs_fmp) /\
  (sm = FEMPTY ==> sm1 = FEMPTY) ==>
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm1 stk fl elo lo (u with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >>
  `i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  Cases_on `fn_is_context_entry X g` >> fs[fmp_stretch_frame_inv_def]
  >- (drule_all fmp_context_phase_suc >> strip_tac >> simp[] >>
      Cases_on `fl` >> fs[] >> metis_tac[]) >>
  Cases_on `fl` >> fs[fmp_stretch_floor_def] >> metis_tac[]
QED

Theorem fmp_stretch_frame_inv_source_restore:
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  fmp_stretch_root D X X' vs' fmp eom gf /\
  (!gs. ?stk_gs. stack_gas_variant stk stk_gs /\
    frame_reachable F (fmp_src_root vs' fmp (p ++ gs)) X stk_gs PG G tn
      g i (s with vs_gas_readings := gs)) /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       g i (s with vs_gas_readings := zs0)) /\
  source_frame_sites raw0 stk PG G g s /\
  active_inst g i s /\ i.inst_opcode = SETFMP /\ step_inst k X i s = OK u /\
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom
    (fmp_frame_base raw0 stk) elo lo F g g' PG G tn s t fl /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk fl elo lo s /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry ==>
  ?r sm1.
    i.inst_operands = [Var r.fr_mark] /\
    lookup_var r.fr_mark s = SOME u.vs_fmp /\
    elo <= r.fr_lo /\
    sm1 = DRESTRICT sm {key | FST key + SND key <= w2n u.vs_fmp /\
                              sm ' key <> (r.fr_lo,r.fr_site)} /\
    fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
      sm1 stk fl elo lo (u with vs_inst_idx := SUC s.vs_inst_idx) /\
    DRESTRICT sm1 {key | FST key < fmp_frame_base raw0 stk} = sm_entry
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!gs. ?stk_gs. _`
    (qspec_then `s.vs_gas_readings` strip_assume_tac) >>
  fs[] >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `fmp_stage_lowered infos ctx runner g g'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> PHI` by
    simp[is_terminator_def] >>
  `source_frame_sites (w2n fmp) stk PG (step_prov PG G i u) g
    (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.INST [`fn` |-> `g`, `fn'` |-> `g'`, `fuel` |-> `k`] fmp_stretch_source_next_sites) >>
     simp[] >> metis_tac[]) >>
  `fmp_frame_base raw0 stk <= w2n u.vs_fmp` by fs[source_frame_sites_def] >>
  fs[fmp_focus_rel_at_def] >>
  drule_all fmp_source_restore_cut_region >> strip_tac >>
  qabbrev_tac `sm1 = DRESTRICT sm {key | FST key + SND key <= w2n u.vs_fmp /\
                                       sm ' key <> (r.fr_lo,r.fr_site)}` >>
  `DRESTRICT sm1 {key | FST key < fmp_frame_base raw0 stk} = sm_entry` by
    (qpat_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SRULE [fmp_frame_rel_at_def, LET_THM]) >>
     qpat_assum `DRESTRICT sm _ = sm_entry` (SUBST1_TAC o SYM) >>
     qunabbrev_tac `sm1` >> irule fmp_source_restore_inherited_sites >>
     simp[] >> qexists `elo` >> gvs[] >> metis_tac[]) >>
  `!n. fmp_sites_ok sm n raw0 lo s.vs_fmp ==> fmp_sites_ok sm1 n raw0 lo u.vs_fmp` by
    (simp[Abbr `sm1`] >> metis_tac[fmp_source_restore_cut_sites]) >>
  `sm = FEMPTY ==> sm1 = FEMPTY` by simp[Abbr `sm1`] >>
  `fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm1 stk fl elo lo (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (drule_all fmp_stretch_frame_inv_source_restore_cut >> simp[]) >>
  qexists `r` >> gvs[Abbr `sm1`]
QED

Theorem fmp_stretch_frame_inv_dalloca:
  fmp_stretch_root D X X' vs' fmp eom gr /\ MEM g X.ctx_functions /\
  active_inst g i s /\ i.inst_opcode = DALLOCA /\ step_inst k X i s = OK u /\
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm stk (SOME floor_seed) elo lo s /\
  fmp_focus_rel_at infos ctx runner seed D sm1 fmp0 raw0 eom
    (fmp_frame_base raw0 stk) elo (lo + z) F g g' PG
    (step_prov PG G i u) (step_taint i s u tn)
    (u with vs_inst_idx := SUC s.vs_inst_idx) t1 (SOME floor_seed) /\
  DRESTRICT sm1 {key | FST key < fmp_frame_base raw0 stk} =
    DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} /\
  DRESTRICT sm {key | FST key < fmp_frame_base raw0 stk} = sm_entry ==>
  fmp_stretch_frame_inv infos ctx runner seed X g g' fmp0 raw0 eom
    sm1 stk (SOME floor_seed) elo (lo + z) (u with vs_inst_idx := SUC s.vs_inst_idx) /\
  DRESTRICT sm1 {key | FST key < fmp_frame_base raw0 stk} = sm_entry
Proof
  strip_tac >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> PHI` by
    simp[is_terminator_def] >>
  drule_all step_preserves_control_flow >> strip_tac >>
  `fmp_sites_ok sm1 floor_seed raw0 (lo + z) u.vs_fmp` by
    fs[fmp_focus_rel_at_def] >>
  `fmp_stage_lowered infos ctx runner g g'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  Cases_on `fn_is_context_entry X g` >> fs[fmp_stretch_frame_inv_def]
  >- (drule_all fmp_context_phase_suc >> simp[] >> decide_tac) >>
  fs[fmp_stretch_floor_def] >> decide_tac
QED
