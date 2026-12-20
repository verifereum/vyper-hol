Theory o2FmpHandoffControl
Ancestors
  o2FmpHandoffOrdinary o2FmpHandoffFrame o2FmpFrameInvariant
  o2FmpBlockEntry o2FmpBackward o2FmpSourceSites o2FmpLoweringHandoffDefs
  fmpStageBlockSim fmpStageBlockSimCode fmpStageTermSimJump
  fmpStageRunnerFacts fmpStageFocus fmpStageRel fmpEntryRootPhase
  frameContinuationReplay frameReachableAssignAlias dftGasToListReplay
  ctxLookupAgreeHelpers o2FmpSplice dftGasToListReachBoundary o1LowerDloadRunnerBoundary
  o1PassContract o1LowerDloadShared contextCodegenRel ptrDiscipline
  decodeStopReach decodeAbortDefs gasCount gasOracleReplay passSimulationDefs
  venomWf venomExecProofs venomExecSemantics venomInst venomState analysisSimDefs
  finite_map list rich_list

Theorem fmp_handoff_exec_prefix:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  lookup_block t.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b' /\
  fmp_handoff_prefix fr b' t n tb c /\
  get_instruction b' tb.vs_inst_idx = SOME i ==>
  !k. exec_block k fr.hfr_target b' t = exec_block k fr.hfr_target b' tb
Proof
  strip_tac >>
  drule_all fmp_handoff_target_run_slice >>
  strip_tac >>
  qpat_x_assum `fmp_handoff_prefix _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_prefix_def]) >>
  `tb.vs_inst_idx = t.vs_inst_idx + n` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[] >> strip_tac >> simp[]) >>
  `t.vs_inst_idx + n < LENGTH b'.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  gen_tac >>
  irule fmp_target_run_exec_block >>
  qexistsl_tac [`fr.hfr_fn'`, `n`, `fr.hfr_fn'.fn_name`] >>
  fs[wf_function_def, EVERY_MEM]
QED

Theorem fmp_handoff_jump_reach[local]:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn i s t /\
  ~decode_stop G tn fr.hfr_fn s /\
  is_terminator i.inst_opcode /\
  step_inst 0 fr.hfr_source i s = OK u /\ ~u.vs_halted /\
  enters_block fr.hfr_fn u s1 /\ active_inst fr.hfr_fn j s1 ==>
  fmp_handoff_reach fr p j (entry_prov fr.hfr_fn u G)
    (entry_taint_vars fr.hfr_fn u tn) s1 /\
  ?ss. stack_gas_variant fr.hfr_stack ss /\
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      (fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ t.vs_gas_readings))
      fr.hfr_source ss fr.hfr_params (entry_prov fr.hfr_fn u G)
      (entry_taint_vars fr.hfr_fn u tn) fr.hfr_fn j s1
Proof
  strip_tac >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[step_inst_ok_terminator_jump, MEM] >>
  qpat_x_assum `fmp_handoff_frame_pre _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_frame_pre_def]) >>
  qpat_assum `fmp_handoff_reach _ _ _ _ _ _`
    (qspec_then `t.vs_gas_readings` strip_assume_tac o REWRITE_RULE [fmp_handoff_reach_def]) >>
  rename1 `stack_gas_variant fr.hfr_stack stk` >>
  `(s with vs_gas_readings := t.vs_gas_readings) = s` by simp[venom_state_component_equality] >>
  qpat_assum `(s with vs_gas_readings := t.vs_gas_readings) = s`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  conj_tac
  >- (`gas_count_step 0 fr.hfr_source i s = 0` by
        (fs[Once gas_count_step_def, MEM] >> metis_tac[]) >>
      `!zs. step_inst 0 fr.hfr_source i (s with vs_gas_readings := zs) =
         OK (u with vs_gas_readings := zs)` by
        (mp_tac (Q.INST [`N` |-> `0`, `C` |-> `fr.hfr_source`, `c` |-> `0`]
           step_inst_ok_replay) >>
         simp[terminates_def, gas_prefix_def] >> metis_tac[]) >>
      rw[fmp_handoff_reach_def] >>
      qpat_x_assum `fmp_handoff_reach _ _ _ _ _ _`
        (qspec_then `zs` strip_assume_tac o REWRITE_RULE [fmp_handoff_reach_def]) >>
      qexists_tac `ss` >> simp[] >>
      mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`,
        `fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ zs)`,
        `fr.hfr_source`, `ss`, `fr.hfr_params`, `G`, `tn`, `fr.hfr_fn`,
        `i`, `j`, `s with vs_gas_readings := zs`, `u with vs_gas_readings := zs`,
        `s1 with vs_gas_readings := zs`, `0`] frame_reachable_while_block) >>
      simp[entry_prov_def, entry_taint_vars_def,decode_stop_gas_readings] >>
      metis_tac[enters_block_gas_update]) >>
  qexists_tac `stk` >> simp[] >>
  mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`,
    `fmp_src_root fr.hfr_root fr.hfr_raw_fmp (p ++ t.vs_gas_readings)`,
    `fr.hfr_source`, `stk`, `fr.hfr_params`, `G`, `tn`, `fr.hfr_fn`,
    `i`, `j`, `s`, `u`, `s1`, `0`] frame_reachable_while_block) >>
  simp[]
QED

Theorem fmp_handoff_entered_block[local]:
  enters_block fn s t ==>
  ?b. lookup_block t.vs_current_bb fn.fn_blocks = SOME b /\
      (!x y. revert_forward_pair b x y ==>
             ~(x < t.vs_inst_idx /\ t.vs_inst_idx <= y))
Proof
  strip_tac >>
  drule frame_continuation_entry >> strip_tac >>
  qexists_tac `b` >> simp[] >>
  drule_all frame_alias_entry_index >> strip_tac >>
  rpt gen_tac >> disch_tac >> CCONTR_TAC >> gvs[] >>
  `x < phi_prefix_length b.bb_instructions` by simp[] >>
  drule phi_prefix_length_el_phi >> strip_tac >>
  gvs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()]
QED

Theorem fmp_handoff_jump_landed_layout:
  wf_function fr.hfr_fn /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fmp_handoff_frame_pre fr T D p sm lo fl G tn i a tb /\
  (~fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl = fr.hfr_entry_floor) /\
  DRESTRICT sm {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
    fr.hfr_entry_sites /\
  ~decode_stop G tn fr.hfr_fn a /\ is_terminator i.inst_opcode /\
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst 0 fr.hfr_source i a = OK (jump_to lbl a) /\
  enters_block fr.hfr_fn (jump_to lbl a) s1 /\ active_inst fr.hfr_fn j s1 ==>
  ?b1 b1' tphi n t1 lo1 fl1.
    enters_block fr.hfr_fn' (jump_to lbl tb) tphi /\
    lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b1' /\
    fmp_handoff_prefix fr b1' tphi n t1 0 /\
    (tphi = t1 \/
     ?id bound. get_instruction b1' tphi.vs_inst_idx =
         SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
       !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi 1 t1) /\
    fmp_handoff_point fr D p sm lo1 fl1 (entry_prov fr.hfr_fn (jump_to lbl a) G)
      (entry_taint_vars fr.hfr_fn (jump_to lbl a) tn) j b1 b1' s1 t1
Proof
  strip_tac >>
  `fr.hfr_fn.fn_name = fr.hfr_fn'.fn_name` by metis_tac[lookup_function_selected_name] >>
  drule fmp_handoff_pre_reachable >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~(jump_to lbl a).vs_halted` by simp[jump_to_def] >>
  drule_all (Q.INST [`u` |-> `jump_to lbl a`] fmp_handoff_jump_reach) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`, `stk`] strip_assume_tac) >>
  drule fmp_stack_gas_variant_base >> strip_tac >>
  `(fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp /\
    case fmp_stage_entry_phase fr.hfr_infos fr.hfr_context fr.hfr_fn
           a.vs_current_bb a.vs_inst_idx of
      FmpBeforeUse => fl = NONE
    | FmpPendingRoot => fl = NONE
    | FmpAfterUse =>
        fl = SOME seed /\ fmp_entry_floor_witness fr.hfr_infos fr.hfr_context
          fr.hfr_runner fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
          a.vs_current_bb seed)` by
    fs[fmp_stretch_frame_inv_def] >>
  drule_all fmp_stretch_block_entry_prefix >>
  disch_then (qx_choosel_then [`tphi`, `n`, `t1`, `lo1`, `b1'`, `seed1`, `fl1`]
    (map_every assume_tac o CONJUNCTS)) >>
  `tphi.vs_current_bb = lbl` by
    (drule frame_continuation_entry >> simp[jump_to_def]) >>
  `lookup_block tphi.vs_current_bb fr.hfr_fn'.fn_blocks = SOME b1'` by simp[] >>
  `!k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi n t1` by metis_tac[] >>
  `fmp_handoff_prefix fr b1' tphi n t1 0` by
    (simp[fmp_handoff_prefix_def] >>
     Cases_on `n = 0` >- simp[] >>
     `n = 1` by decide_tac >>
     gvs[TAKE1_DROP, get_instruction_def, is_terminator_def, mk_inst_def]) >>
  `(fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    case fmp_stage_entry_phase fr.hfr_infos fr.hfr_context fr.hfr_fn
           s1.vs_current_bb s1.vs_inst_idx of
      FmpBeforeUse => fl1 = NONE
    | FmpPendingRoot => fl1 = NONE
    | FmpAfterUse =>
        fl1 = SOME seed1 /\ fmp_entry_floor_witness fr.hfr_infos fr.hfr_context
          fr.hfr_runner fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
          s1.vs_current_bb seed1) /\
   (~fn_is_context_entry fr.hfr_source fr.hfr_fn ==> fl1 = fl)` by
    (Cases_on `fn_is_context_entry fr.hfr_source fr.hfr_fn` >> fs[]) >>
  `fmp_focus_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed1 D sm
    (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) fr.hfr_eom
    (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack) fr.hfr_entry_lo lo1 F
    fr.hfr_fn fr.hfr_fn' fr.hfr_params (entry_prov fr.hfr_fn (jump_to lbl a) G)
    (entry_taint_vars fr.hfr_fn (jump_to lbl a) tn) s1 t1 fl1` by
    (qpat_assum `!raw0. fmp_frame_base raw0 stk = _`
       (fn th => ONCE_REWRITE_TAC [GSYM (Q.SPEC `w2n fr.hfr_raw_fmp` th)]) >>
     first_assum ACCEPT_TAC) >>
  `fmp_stretch_frame_inv fr.hfr_infos fr.hfr_context fr.hfr_runner seed1
    fr.hfr_source fr.hfr_fn fr.hfr_fn' (w2n fr.hfr_root.vs_initial_fmp)
    (w2n fr.hfr_raw_fmp) fr.hfr_eom sm fr.hfr_stack fl1 fr.hfr_entry_lo lo1 s1` by
    (drule_all fmp_stretch_frame_inv_block_entry >> simp[]) >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  drule_all fmp_stretch_source_block_sites >> strip_tac >>
  `source_frame_sites (w2n fr.hfr_raw_fmp) fr.hfr_stack fr.hfr_params
    (entry_prov fr.hfr_fn (jump_to lbl a) G) fr.hfr_fn s1` by
    metis_tac[source_frame_sites_stack_gas] >>
  `fmp_handoff_frame fr F D sm lo1 fl1 (entry_prov fr.hfr_fn (jump_to lbl a) G)
     (entry_taint_vars fr.hfr_fn (jump_to lbl a) tn) s1 t1` by
    (simp[fmp_handoff_frame_def] >> qexists_tac `seed1` >> simp[] >>
     strip_tac >>
     Cases_on `fmp_stage_entry_phase fr.hfr_infos fr.hfr_context fr.hfr_fn
       s1.vs_current_bb s1.vs_inst_idx` >> fs[]) >>
  `t1.vs_current_bb = lbl` by
    (drule fmp_handoff_frame_sync >>
     qpat_assum `enters_block fr.hfr_fn (jump_to lbl a) s1`
       (mp_tac o MATCH_MP frame_continuation_entry) >>
     simp[jump_to_def]) >>
  `~s1.vs_halted` by
    (qpat_assum `enters_block fr.hfr_fn (jump_to lbl a) s1`
       (mp_tac o MATCH_MP ld_enters_block_halted) >>
     simp[jump_to_def]) >>
  `s1.vs_gas_readings = tb.vs_gas_readings` by
    (qpat_assum `enters_block fr.hfr_fn (jump_to lbl a) s1`
       (strip_assume_tac o MATCH_MP frame_continuation_entry) >>
     simp[jump_to_def]) >>
  `fmp_handoff_frame_pre fr F D p sm lo1 fl1 (entry_prov fr.hfr_fn (jump_to lbl a) G)
     (entry_taint_vars fr.hfr_fn (jump_to lbl a) tn) j s1 t1` by
    (simp[fmp_handoff_frame_pre_def, fmp_handoff_root_def] >>
     metis_tac[]) >>
  `fmp_handoff_align s1 t1 = s1` by
    (simp[fmp_handoff_align_def, venom_state_component_equality] >> metis_tac[]) >>
  `?b1. lookup_block s1.vs_current_bb fr.hfr_fn.fn_blocks = SOME b1 /\
           get_instruction b1 s1.vs_inst_idx = SOME j /\
           !x y. revert_forward_pair b1 x y ==>
                 ~(x < s1.vs_inst_idx /\ s1.vs_inst_idx <= y)` by
    (qpat_assum `enters_block fr.hfr_fn (jump_to lbl a) s1`
       (strip_assume_tac o MATCH_MP fmp_handoff_entered_block) >>
     mp_tac (Q.SPECL [`fr.hfr_fn`, `j`, `s1`] active_inst_lookup_distinct) >>
     fs[wf_function_def] >> metis_tac[]) >>
  `!x y. same_after_assigns (REVERSE (TAKE t1.vs_inst_idx b1'.bb_instructions)) x y ==>
     eval_operand x t1 = eval_operand y t1` by
    (`!x y. same_after_assigns (REVERSE (TAKE tphi.vs_inst_idx b1'.bb_instructions)) x y ==>
       eval_operand x tphi = eval_operand y tphi` by
       (mp_tac (Q.INST [`fn` |-> `fr.hfr_fn'`, `s` |-> `jump_to lbl tb`,
          `t` |-> `tphi`, `bb` |-> `b1'`] frame_alias_entry_index) >>
        simp[] >> metis_tac[frame_alias_phi_prefix]) >>
     mp_tac (Q.INST [`k` |-> `0`, `C'` |-> `fr.hfr_target`,
       `name` |-> `fr.hfr_fn'.fn_name`, `fn'` |-> `fr.hfr_fn'`, `bb'` |-> `b1'`,
       `t` |-> `tphi`, `u` |-> `t1`] fmp_payload_alias_run) >>
     simp[] >> metis_tac[]) >>
  qexistsl_tac [`b1`, `b1'`, `tphi`, `n`, `t1`, `lo1`, `fl1`] >>
  Q.SUBGOAL_THEN `tphi = t1 \/
   ?id bound. get_instruction b1' tphi.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
     !k. fmp_target_run k fr.hfr_target fr.hfr_fn'.fn_name tphi 1 t1` assume_tac
  >- (Cases_on `n = 0`
     >- (disj1_tac >> qpat_assum `!k. fmp_target_run k _ fr.hfr_fn'.fn_name _ _ _`
           (mp_tac o REWRITE_RULE [fmp_target_run_def] o Q.SPEC `0`) >>
         simp[run_insts_def] >> rw[] >> simp[venom_state_component_equality]) >>
     `n = 1` by decide_tac >> fs[] >> metis_tac[]) >>
  asm_simp_tac bool_ss [] >> simp[fmp_handoff_point_def] >>
  rpt gen_tac >> disch_tac >>
  qpat_assum `!x y. revert_forward_pair b1 x y ==> _` drule >>
  simp[]
QED

Theorem fmp_handoff_jump_proved:
  wf_function fr.hfr_fn' /\
  lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
  fr.hfr_context.ctx_entry = fr.hfr_source.ctx_entry /\
  (fn_is_context_entry fr.hfr_source fr.hfr_fn ==>
    fr.hfr_entry_lo = w2n fr.hfr_root.vs_initial_fmp) ==>
  fmp_handoff_jump fr
Proof
  strip_tac >> simp[fmp_handoff_jump_def] >> rpt gen_tac >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `fmp_handoff_point _ _ _ _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [fmp_handoff_point_def]) >>
  qabbrev_tac `a = fmp_handoff_align s t` >>
  drule_all fmp_handoff_restore_prefix >>
  disch_then (qx_choosel_then [`n`, `tb`, `sm0`, `cut`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `fmp_handoff_frame_pre fr T _ _ _ _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o MATCH_MP fmp_handoff_pre_reachable) >>
  qpat_x_assum `?seed stk. _` (qx_choosel_then [`seed`, `stk`] strip_assume_tac) >>
  `~decode_stop G tn fr.hfr_fn a` by
    simp[Abbr `a`, fmp_handoff_align_def, decode_stop_gas_readings] >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[step_inst_ok_terminator_jump, MEM] >>
  `?lbl. u = jump_to lbl a` by
    (mp_tac (Q.INST [`inst` |-> `i`, `k` |-> `0`, `C` |-> `fr.hfr_source`,
       `s` |-> `a`, `t` |-> `a`, `r` |-> `OK u`] jump_success_transport) >>
     simp[terminates_def] >> metis_tac[]) >>
  qpat_x_assum `u = jump_to lbl a` SUBST_ALL_TAC >>
  `fmp_handoff_reach fr p i G tn a` by fs[fmp_handoff_frame_pre_def] >>
  Q.SUBGOAL_THEN `?ss. stack_gas_variant stk ss /\
    frame_reachable F (fmp_src_root fr.hfr_root fr.hfr_raw_fmp fr.hfr_filling)
      fr.hfr_source ss fr.hfr_params G tn fr.hfr_fn i
      (a with vs_gas_readings := s.vs_gas_readings)` ASSUME_TAC
  >- (drule_all fmp_handoff_reach_fixed >> strip_tac >>
     qexists_tac `ss` >> simp[] >> metis_tac[frame_reachable_while_unrestricted]) >>
  drule_all fmp_stretch_jump_step >>
  disch_then (qx_choose_then `bt` (map_every assume_tac o CONJUNCTS)) >>
  `bt = b'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `bt = b'` SUBST_ALL_TAC >>
  `fr.hfr_fn.fn_name = fr.hfr_fn'.fn_name` by metis_tac[lookup_function_selected_name] >>
  `lookup_function fr.hfr_fn'.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn'` by metis_tac[] >>
  drule_all fmp_handoff_exec_prefix >> strip_tac >>
  `DRESTRICT sm0 {key | FST key < fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack} =
   fr.hfr_entry_sites` by metis_tac[] >>
  qexists_tac `jump_to lbl tb` >> simp[] >>
  drule_all fmp_stretch_source_sites_static >> strip_tac >>
  `fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn'` by
    fs[fmp_focus_rel_at_def, fmp_frame_rel_at_def] >>
  `fn_labels fr.hfr_fn' = fn_labels fr.hfr_fn` by metis_tac[fmp_stage_lowered_shape] >>
  conj_tac
  >- (qx_gen_tac `s1` >> strip_tac >>
      `MEM lbl (fn_labels fr.hfr_fn)` by
        (drule frame_continuation_entry >> simp[jump_to_def] >> strip_tac >>
         fs[fn_labels_def, MEM_MAP] >> metis_tac[lookup_block_label, lookup_block_MEM]) >>
      qpat_x_assum `MEM lbl (fn_labels fr.hfr_fn)` (assume_tac o REWRITE_RULE [fn_labels_def]) >>
      drule_all fmp_stretch_back_block_entry >>
      disch_then (qx_choosel_then [`s0`, `j`] strip_assume_tac) >>
      `s0 = s1` by (fs[enters_block_def] >> gvs[]) >>
      qpat_x_assum `s0 = s1` SUBST_ALL_TAC >>
      drule_all fmp_handoff_jump_landed_layout >>
      disch_then (qx_choosel_then [`b1`, `b1'`, `tphi`, `m`, `t1`, `lo1`, `fl1`]
        strip_assume_tac) >>
      qexistsl_tac [`b1`, `b1'`, `j`, `tphi`, `m`, `t1`, `sm0`, `lo1`, `fl1`] >>
      simp[]) >>
  strip_tac >>
  drule frame_continuation_enters >> strip_tac >>
  drule frame_continuation_entry >> simp[jump_to_def] >> strip_tac >>
  `MEM lbl (fn_labels fr.hfr_fn')` by
    (PURE_REWRITE_TAC [fn_labels_def, MEM_MAP] >> metis_tac[lookup_block_label, lookup_block_MEM]) >>
  `MEM lbl (MAP (\bb. bb.bb_label) fr.hfr_fn.fn_blocks)` by
    (PURE_REWRITE_TAC [GSYM fn_labels_def] >> metis_tac[]) >>
  drule_all fmp_stretch_back_block_entry >> simp[jump_to_def] >> metis_tac[]
QED
