Theory o2FmpBlockEntry
Ancestors
  o2FmpSourceSites o2FmpLoweringHandoffDefs o2PassContract o1PassContract
  fmpStageBlockSimEntryAssembly fmpStageBlockSimEntryShape
  fmpStageFmpStepsCallAbi fmpStageFmpStepsRestoreControl
  fmpStageOpBase fmpStageOpCode fmpStageTermSimJump
  fmpStageFocus fmpStageRel fmpLowerSequenceExec fmpRestoreErase fmpWfDefs
  fmpEntryRootPhase fmpStageControl o1ScheduleDecompHelpers venomWf
  venomExecProofs cfgDefs livenessDefs venomLayout
  o1LowerDloadRelocationKernel o1LowerDloadShared
  decodeStopReach decodeAbortDefs ptrStaticDiscipline ptrDiscipline
  contextActiveInstProps contextCodegenRel unitShapeDefs o2UnitShapeDefs
  fmpRestoreCheck passSimulationDefs venomExecSemantics venomInst venomState finite_map list

Theorem fmp_stretch_jump_operands:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g bi sb /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       g bi (sb with vs_gas_readings := zs0)) /\
  active_inst g bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) (fmp_frame_base (w2n fmp) stk) elo lo restored g g' PG G tn.t_var sb tb /\
  MEM op bi.inst_operands /\ eval_operand op sb = SOME x ==>
  eval_operand op tb = SOME x
Proof
  strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `wf_function g /\ opaque_use_ok g` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def, fn_shape_ok_at_def]) >>
  `frame_reachable_while F (\G tn g i s. ~decode_stop G tn g s)
     (fmp_src_root vs' fmp gf) X stk1 PG G tn g bi (sb with vs_gas_readings := zs0) /\
     ~decode_stop G tn g (sb with vs_gas_readings := zs0)` by
    (irule frame_reachable_while_not_decode_stop >>
     gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> metis_tac[]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gf)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable g` by fs[EVERY_MEM] >>
  rename1 `EVERY (fn_static_o2_ptr_ok P) X.ctx_functions` >>
  `taint_ok g tn bi (sb with vs_gas_readings := zs0)` by metis_tac[ptr_state_ok_def] >>
  `taint_ok g tn bi sb` by (qpat_x_assum `taint_ok _ _ _ _` mp_tac >> fs[MEM] >> gvs[taint_ok_def,source_memory_read_ranges_def]) >>
  `FDOM G SUBSET fn_pv P g` by
    (drule fmp_stage_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[]) >>
  `ptr_use_static_o2_ok P (fn_pv P g) bi` by
    (irule fmp_static_use_retained >> fs[EVERY_MEM, MEM] >>
     metis_tac[active_inst_mem_fn_insts]) >>
  drule_all fmp_frame_jump_operand >> simp[]
QED

Theorem fmp_stretch_jump_step:
  fmp_stretch_root D X X' vs' fmp eom gf /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g bi sb /\
  (?stk1. stack_gas_variant stk stk1 /\
     frame_reachable F (fmp_src_root vs' fmp gf) X stk1 PG G tn
       g bi (sb with vs_gas_readings := zs0)) /\
  active_inst g bi sb /\ ~sb.vs_halted /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T g g' PG G tn sb tb fl /\
  step_inst k X bi sb = OK (jump_to lbl sb) ==>
  ?bb. lookup_block tb.vs_current_bb g'.fn_blocks = SOME bb /\
    get_instruction bb tb.vs_inst_idx = SOME bi /\ active_inst g' bi tb /\
    ~ (jump_to lbl tb).vs_halted /\
    !k'. step_inst k' X' bi tb = OK (jump_to lbl tb) /\
         exec_block k' X' bb tb = OK (jump_to lbl tb)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `wf_function g` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  `sb.vs_labels = tb.vs_labels /\ ~tb.vs_halted` by fs[fmp_frame_rel_at_def] >>
  `!op x. MEM op bi.inst_operands /\ eval_operand op sb = SOME x ==>
         eval_operand op tb = SOME x` by
    (rpt strip_tac >> drule_all fmp_stretch_jump_operands >> simp[]) >>
  `terminates (OK (jump_to lbl sb))` by simp[terminates_def] >>
  drule_all jump_success_transport >>
  disch_then (qspec_then `X'` (qx_choose_then `dest` strip_assume_tac)) >>
  `pre_fmp_opcode bi.inst_opcode /\ is_terminator bi.inst_opcode /\
    ~MEM bi.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by
    fs[MEM, pre_fmp_opcode_def, is_terminator_def] >>
  `dest = lbl` by fs[jump_to_def, venom_state_component_equality] >>
  qpat_x_assum `dest = lbl` SUBST_ALL_TAC >>
  `~T ==> ~is_terminator bi.inst_opcode` by simp[] >>
  drule_all fmp_frame_target_fetch_at >> strip_tac >>
  `~tb.vs_halted` by fs[] >>
  qexists_tac `bb` >> simp[jump_to_def] >>
  once_rewrite_tac [exec_block_def] >> simp[jump_to_def]
QED

Theorem fmp_focus_jump_prefix_rel[local]:
  fmp_focus_rel_at infos ctx runner seed D sm fmp0 raw0 eom eb elo lo T
    g g' PG G tn sb tb fl /\
  fmp_frame_rel_at infos ctx runner seed1 sm fmp0 raw0 eb elo next_lo F g g' PG
    (entry_prov g (jump_to lbl sb) G)
    (entry_taint_vars g (jump_to lbl sb) tn).t_var s1 t1 /\
  (next_lo = lo \/ sm = FEMPTY) /\ (fl1 = fl \/ fl = NONE) /\
  s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars; vs_inst_idx := s1.vs_inst_idx|> /\
  t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars; vs_inst_idx := t1.vs_inst_idx|> /\
  sb.vs_gas_readings = tb.vs_gas_readings ==>
  s1.vs_fmp = sb.vs_fmp /\ s1.vs_gas_readings = t1.vs_gas_readings /\
  fmp_focus_rel_at infos ctx runner seed1 D sm fmp0 raw0 eom eb elo next_lo F
    g g' PG (entry_prov g (jump_to lbl sb) G)
    (entry_taint_vars g (jump_to lbl sb) tn) s1 t1 fl1
Proof
  DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_focus_rel_at_def]) >>
  drule_all fmp_entry_jump_memory >> strip_tac >>
  `fmp_sites_ok sm fmp0 raw0 next_lo sb.vs_fmp` by
    (Cases_on `next_lo = lo` >- fs[] >> fs[fmp_sites_ok_def, FLOOKUP_EMPTY]) >>
  qpat_x_assum `s1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  qpat_x_assum `t1 = _`
    (strip_assume_tac o SRULE [venom_state_component_equality, jump_to_def]) >>
  simp[fmp_focus_rel_at_def] >>
  Cases_on `lookup_block lbl g.fn_blocks` >>
  gvs[ld_shared_agree_def, entry_taint_vars_def, jump_to_def]
QED

Theorem fmp_stretch_block_entry_prefix:
  fmp_stretch_root D X X' vs' fmp eom gr /\ ctx.ctx_entry = X.ctx_entry /\
  frame_reachable F (fmp_src_root vs' fmp gs) X stk PG G tn g bi sb /\
  active_inst g bi sb /\ MEM bi.inst_opcode [JMP; JNZ; DJMP] /\
  lookup_function g.fn_name X'.ctx_functions = SOME g' /\
  fmp_focus_rel_at infos ctx runner seed D sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo lo T g g' PG G tn sb tb fl /\
  (fn_is_context_entry X g ==> elo = w2n vs'.vs_initial_fmp /\
    case fmp_stage_entry_phase infos ctx g sb.vs_current_bb sb.vs_inst_idx of
      FmpBeforeUse => fl = NONE
    | FmpPendingRoot => fl = NONE
    | FmpAfterUse => fl = SOME seed /\
        fmp_entry_floor_witness infos ctx runner g g' (w2n vs'.vs_initial_fmp)
          sb.vs_current_bb seed) /\
  sb.vs_gas_readings = tb.vs_gas_readings /\
  step_inst k X bi sb = OK (jump_to lbl sb) /\
  enters_block g (jump_to lbl sb) s1 /\ active_inst g inst s1 ==>
  ?u n t1 next_lo bt seed1 fl1.
    enters_block g' (jump_to lbl tb) u /\ n <= 1 /\
    lookup_block lbl g'.fn_blocks = SOME bt /\
    (n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions) /\
    (n = 0 \/ ?id bound. get_instruction bt u.vs_inst_idx =
       SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])) /\
    (!kf. fmp_target_run kf X' g.fn_name u n t1) /\
    s1.vs_gas_readings = t1.vs_gas_readings /\ s1.vs_fmp = sb.vs_fmp /\
    fmp_focus_rel_at infos ctx runner seed1 D sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) eom (fmp_frame_base (w2n fmp) stk) elo next_lo F g g' PG
      (entry_prov g (jump_to lbl sb) G)
      (entry_taint_vars g (jump_to lbl sb) tn) s1 t1 fl1 /\
    (if fn_is_context_entry X g then
       case fmp_stage_entry_phase infos ctx g s1.vs_current_bb s1.vs_inst_idx of
         FmpBeforeUse => fl1 = NONE
       | FmpPendingRoot => fl1 = NONE
       | FmpAfterUse => fl1 = SOME seed1 /\
           fmp_entry_floor_witness infos ctx runner g g' (w2n vs'.vs_initial_fmp)
             s1.vs_current_bb seed1
     else n = 0 /\ next_lo = lo /\ seed1 = seed /\ fl1 = fl)
Proof
  strip_tac >>
  drule ptrSafeRunTheory.frame_reachable_functions_member >> strip_tac >>
  `wf_function g /\ fn_inst_wf g /\ first_block_no_preds g /\ first_block_no_phi g /\
    ctx_distinct_fn_names X` by
    (fs[fmp_stretch_root_def, o1_ctx_shape_at_def, ctx_wf_def, EVERY_MEM] >>
     res_tac >> gvs[o1_fn_shape_at_def]) >>
  `fmp_stage_input D X (fmp_src_root vs' fmp gr)` by fs[fmp_stretch_root_def] >>
  qpat_x_assum `fmp_stage_input _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_input_def, o1_static_inv_def]) >>
  `all_reachable g /\ ssa_form g /\ g.fn_fmp_signature = NONE` by
    (fs[fmp_free_ctx_def, EVERY_MEM] >> res_tac >> fs[]) >>
  `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp)
     (w2n fmp) (fmp_frame_base (w2n fmp) stk) elo lo T g g' PG G tn.t_var sb tb /\
    fmp_sites_ok sm (w2n vs'.vs_initial_fmp) (w2n fmp) lo sb.vs_fmp /\
    (fl = NONE ==> sm = FEMPTY)` by
    (fs[fmp_focus_rel_at_def] >> Cases_on `fl` >> fs[]) >>
  `fmp_stage_lowered infos ctx runner g g'` by fs[fmp_frame_rel_at_def] >>
  drule_all fmp_entry_jump_phis_at >> strip_tac >>
  rename1 `lookup_block sb.vs_current_bb g.fn_blocks = SOME pb` >>
  rename1 `lookup_block lbl g.fn_blocks = SOME bb` >>
  rename1 `lookup_block lbl g'.fn_blocks = SOME bt` >>
  rename1 `lookup_block sb.vs_current_bb (strip_dalloca_restores g).fn_blocks = SOME epb` >>
  rename1 `lookup_block lbl (strip_dalloca_restores g).fn_blocks = SOME ebb` >>
  rename1 `enters_block g' (jump_to lbl tb) u` >>
  `s1.vs_current_bb = lbl /\ s1.vs_inst_idx = phi_prefix_length bb.bb_instructions` by
    (qpat_assum `s1 = _` (fn th => once_rewrite_tac [th]) >> simp[jump_to_def]) >>
  `s1 = (jump_to lbl sb) with <|vs_vars := s1.vs_vars; vs_inst_idx := s1.vs_inst_idx|> /\
    u = (jump_to lbl tb) with <|vs_vars := u.vs_vars; vs_inst_idx := u.vs_inst_idx|>` by
    (conj_tac
     >- (qpat_assum `s1 = _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
     qpat_assum `u = _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  `!kf. fmp_target_run kf X' g.fn_name u 0 u` by
    (`u.vs_current_bb = lbl /\ u.vs_inst_idx <= LENGTH bt.bb_instructions` by
       (qpat_x_assum `u = _ with <|vs_vars := u.vs_vars;
               vs_inst_idx := phi_prefix_length bb.bb_instructions|>`
          (fn th => once_rewrite_tac [th]) >> simp[jump_to_def, phi_prefix_length_le]) >>
     irule fmp_restore_target_run_zero >> qexistsl [`bt`, `g'`] >> simp[]) >>
  `fmp_stage_root_at infos ctx g lbl = NONE /\
    (fmp_stage_roots infos ctx g <> [] ==>
      (fmp_stage_before_root infos ctx g sb.vs_current_bb sb.vs_inst_idx <=>
       fmp_stage_before_root infos ctx g lbl (phi_prefix_length bb.bb_instructions))) ==>
    fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp)
      (w2n fmp) (fmp_frame_base (w2n fmp) stk) elo lo F g g' PG
      (entry_prov g (jump_to lbl sb) G) (entry_taint_vars g (jump_to lbl sb) tn).t_var s1 u` by
    (strip_tac >>
     `fmp_stage_tidx (fmp_stage_plan infos ctx g) NONE lbl bb.bb_instructions
        (phi_prefix_length bb.bb_instructions) = phi_prefix_length bb.bb_instructions` by
       (drule_all fmp_entry_phi_tidx_roots >>
        disch_then (qspecl_then [`infos`, `ctx`] mp_tac) >> simp[]) >>
     irule fmp_entry_jump_frame_at >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl [`bb`, `pb`, `tb`] >>
     conj_tac
     >- (rpt gen_tac >> strip_tac >>
         irule fmp_entry_restricted_cover_jump >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         conj_tac >- (qexistsl [`bb`, `ebb`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         conj_tac >- goal_assum (drule_at Any) >>
         rpt (conj_tac >- first_assum ACCEPT_TAC) >>
         qexistsl [`fmp_erased_index pb.bb_instructions sb.vs_inst_idx`, `epb`] >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by
       (qpat_assum `EL sb.vs_inst_idx pb.bb_instructions = bi` SUBST1_TAC >>
        first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `fn_is_context_entry X g <=> fn_is_context_entry ctx g` by fs[fn_is_context_entry_def] >>
  Cases_on `fn_is_context_entry X g`
  >- (
    `stk = []` by
      (irule fmp_entry_jump_stack >> simp[GSYM fn_is_context_entry_def] >> metis_tac[]) >>
    `elo = w2n vs'.vs_initial_fmp` by fs[] >>
    qpat_x_assum `stk = []` SUBST_ALL_TAC >>
    qpat_x_assum `elo = _` SUBST_ALL_TAC >>
    `fn_is_context_entry ctx g` by fs[] >>
    Cases_on `fmp_stage_root_at infos ctx g lbl`
    >- (
      Cases_on `fmp_stage_entry_phase infos ctx g lbl (phi_prefix_length bb.bb_instructions) =
        FmpAfterUse`
      >- (
        `?entry rp. fmp_stage_root infos ctx g = SOME (entry,rp)` by
          (Cases_on `fmp_stage_root infos ctx g`
           >- (drule_all fmp_entry_no_roots_phase >>
               disch_then (qspecl_then [`lbl`, `phi_prefix_length bb.bb_instructions`] assume_tac) >>
               fs[]) >>
           metis_tac[pairTheory.PAIR]) >>
        `fmp_stage_roots infos ctx g <> []` by
          (drule_all fmp_lowered_entry_roots_layout >> strip_tac >>
           drule fmp_entry_roots_nonempty >> fs[fmp_stage_roots_def]) >>
        `fmp_stage_entry_phase infos ctx g sb.vs_current_bb sb.vs_inst_idx <> FmpBeforeUse` by
          (`MEM lbl (fmp_entry_after_use infos g)` by
             (`MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores g))` by
                (qpat_x_assum `fmp_stage_entry_phase infos ctx g lbl _ = FmpAfterUse` mp_tac >>
                 simp[fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
                 IF_CASES_TAC >> simp[]) >>
              mp_tac (Q.INST [`lbl` |-> `lbl`, `fn` |-> `g`, `infos` |-> `infos`]
                fmp_entry_after_use_erasure) >>
              impl_tac >- fs[fmp_stage_lowered_def] >> simp[]) >>
           drule_all fmp_entry_jump_phase >> simp[]) >>
        `~fmp_stage_before_root infos ctx g sb.vs_current_bb sb.vs_inst_idx /\
          ~fmp_stage_before_root infos ctx g lbl (phi_prefix_length bb.bb_instructions)` by
          simp[fmp_stage_before_root_def] >>
        `fl = SOME seed \/ fl = NONE` by
          (Cases_on `fmp_stage_entry_phase infos ctx g sb.vs_current_bb sb.vs_inst_idx` >> fs[]) >>
        `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp)
          (w2n fmp) (fmp_frame_base (w2n fmp) []) (w2n vs'.vs_initial_fmp) lo F g g' PG
          (entry_prov g (jump_to lbl sb) G) (entry_taint_vars g (jump_to lbl sb) tn).t_var s1 u`
          by fs[] >>
        `fmp_entry_floor_witness infos ctx runner g g' (w2n vs'.vs_initial_fmp) lbl seed` by
          (qpat_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ F _ _ _ _ _ s1 u`
             (mp_tac o REWRITE_RULE [fmp_frame_rel_at_def, LET_THM]) >>
           Cases_on `fmp_stage_roots infos ctx g` >- fs[] >>
           simp[] >> strip_tac >>
           qpat_x_assum `lbl = u.vs_current_bb` SUBST_ALL_TAC >>
           qpat_assum `phi_prefix_length bb.bb_instructions = phi_prefix_length bt.bb_instructions`
             (fn eq => qpat_x_assum `if _ then _ else _`
               (mp_tac o PURE_REWRITE_RULE [GSYM eq])) >>
           qpat_assum `~fmp_stage_before_root infos ctx g u.vs_current_bb _`
             (fn th => PURE_REWRITE_TAC [EQF_INTRO th, COND_CLAUSES]) >>
           strip_tac >>
           first_assum ACCEPT_TAC) >>
        qexistsl [`u`, `0`, `u`, `lo`, `bt`, `seed`, `SOME seed`] >>
        mp_tac (Q.INST [`seed1` |-> `seed`, `next_lo` |-> `lo`, `fl1` |-> `SOME seed`,
          `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
          `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) []`, `elo` |-> `w2n vs'.vs_initial_fmp`,
          `t1` |-> `u`] fmp_focus_jump_prefix_rel) >>
        simp[] >>
        qpat_assum `phi_prefix_length bb.bb_instructions = phi_prefix_length bt.bb_instructions`
          (fn eq => qpat_assum `fmp_stage_entry_phase infos ctx g lbl _ = FmpAfterUse`
            (fn phase => simp[ONCE_REWRITE_RULE [eq] phase]))) >>
      `fl = NONE` by
        (Cases_on `fmp_stage_entry_phase infos ctx g sb.vs_current_bb sb.vs_inst_idx` >>
         fs[] >> drule_all fmp_entry_lock_successor >>
         disch_then (qspec_then `phi_prefix_length bb.bb_instructions` strip_assume_tac) >> fs[]) >>
      `sm = FEMPTY` by fs[] >>
      qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
      `w2n vs'.vs_initial_fmp <= w2n fmp` by
        fs[fmp_stretch_root_def, fmp_variant_room_def] >>
      `fmp_frame_rel_at infos ctx runner seed FEMPTY (w2n vs'.vs_initial_fmp)
        (w2n fmp) (fmp_frame_base (w2n fmp) []) (w2n vs'.vs_initial_fmp) (w2n vs'.vs_initial_fmp)
        F g g' PG (entry_prov g (jump_to lbl sb) G) (entry_taint_vars g (jump_to lbl sb) tn).t_var
        s1 u` by
        (Cases_on `fmp_stage_root infos ctx g`
         >- (`lo = w2n vs'.vs_initial_fmp` by
               (qpat_assum `fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _ sb tb`
                  (mp_tac o REWRITE_RULE [fmp_frame_rel_at_def, LET_THM, fmp_stage_roots_def]) >>
                simp[]) >>
             qpat_x_assum `lo = _` SUBST_ALL_TAC >>
             qpat_assum `_ ==> fmp_frame_rel_at _ _ _ _ _ _ _ _ _ _ F _ _ _ _ _ s1 u` mp_tac >>
             simp[fmp_stage_roots_def]) >>
         `~MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores g))` by
           (CCONTR_TAC >> fs[fmp_stage_entry_phase_def, fmp_entry_phase_def]) >>
         `fmp_frame_rel FEMPTY (w2n vs'.vs_initial_fmp) (w2n fmp) (w2n fmp)
            (w2n vs'.vs_initial_fmp) lo T g g' PG G tn.t_var sb tb` by
           metis_tac[fmp_frame_rel_at_iff, fmp_frame_base_def] >>
         simp[fmp_frame_base_def] >> drule_all fmp_entry_jump_drop_frame_at >> simp[]) >>
      qexistsl [`u`, `0`, `u`, `w2n vs'.vs_initial_fmp`, `bt`, `seed`, `NONE`] >>
      mp_tac (Q.INST [`seed1` |-> `seed`, `next_lo` |-> `w2n vs'.vs_initial_fmp`, `fl1` |-> `NONE`,
        `sm` |-> `FEMPTY`, `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
        `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) []`, `elo` |-> `w2n vs'.vs_initial_fmp`,
        `t1` |-> `u`] fmp_focus_jump_prefix_rel) >> simp[] >>
      qpat_assum `phi_prefix_length bb.bb_instructions = phi_prefix_length bt.bb_instructions`
        (fn eq => qpat_assum `fmp_stage_entry_phase infos ctx g lbl _ <> FmpAfterUse`
          (assume_tac o ONCE_REWRITE_RULE [eq])) >>
      Cases_on `fmp_stage_entry_phase infos ctx g lbl (phi_prefix_length bt.bb_instructions)` >>
      fs[]) >>
    `fl = NONE` by
      (Cases_on `fmp_stage_entry_phase infos ctx g sb.vs_current_bb sb.vs_inst_idx` >>
       fs[] >> drule_all fmp_entry_lock_successor >> simp[]) >>
    `sm = FEMPTY` by fs[] >>
    qpat_x_assum `sm = FEMPTY` SUBST_ALL_TAC >>
    `?entry rp. fmp_stage_root infos ctx g = SOME (entry,rp) /\
       entry = (HD g.fn_blocks).bb_label` by
      (Cases_on `fmp_stage_root infos ctx g` >>
       fs[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
       metis_tac[fmp_entry_root_label, pairTheory.PAIR]) >>
    `fmp_stage_root_at infos ctx g lbl = SOME (lbl,s1.vs_inst_idx)` by
      (`?rp. fmp_stage_root_at infos ctx g lbl = SOME (lbl,rp)` by
        (qpat_assum `fmp_stage_root_at infos ctx g lbl = SOME _` mp_tac >>
         simp[NoAsms,fmp_stage_root_at_def,optionTheory.OPTION_MAP_EQ_SOME] >>
         disch_then (qx_choose_then `pos` (fn hit =>
           qexists_tac `pos` >> ACCEPT_TAC (cj 1 hit)))) >>
       drule_all fmp_entry_nonentry_root_position >> simp[]) >>
    `!l ending. FLOOKUP g.fn_bb_eom l = SOME ending ==> ending <= eom` by
      (`lookup_function g.fn_name X.ctx_functions = SOME g` by
         fs[ctx_distinct_fn_names_def, ctx_fn_names_def, lookup_function_member_iff] >>
       `X.ctx_entry = SOME g.fn_name` by fs[fn_is_context_entry_def] >>
       fs[fmp_stretch_root_def] >> metis_tac[]) >>
    `initial_fmp_value (w2n vs'.vs_initial_fmp) eom <= w2n fmp` by
      fs[fmp_stretch_root_def, fmp_variant_room_def] >>
    `u.vs_current_bb = lbl /\ u.vs_inst_idx = phi_prefix_length bb.bb_instructions /\
      w2n u.vs_initial_fmp = w2n vs'.vs_initial_fmp /\ w2n fmp <= w2n s1.vs_fmp` by
      (qpat_assum `u = _ with <|vs_vars := u.vs_vars;
          vs_inst_idx := phi_prefix_length bb.bb_instructions|>`
         (fn th => once_rewrite_tac [th]) >>
       qpat_assum `s1 = _ with <|vs_vars := s1.vs_vars;
          vs_inst_idx := phi_prefix_length bb.bb_instructions|>`
         (fn th => once_rewrite_tac [th]) >>
       fs[jump_to_def, fmp_frame_rel_at_def, fmp_frame_base_def]) >>
    `lbl <> entry /\ s1.vs_inst_idx = u.vs_inst_idx` by fs[] >>
    drule_all (Q.INST [`fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw` |-> `fmp`,
      `s` |-> `s1`, `t` |-> `u`]
      (INST_TYPE [alpha |-> ``:venom_state``] fmp_run_entry_jump_root)) >> strip_tac >>
    rename1 `fmp_entry_floor_witness infos ctx runner g g' _ lbl seed1` >>
    `fmp_frame_rel FEMPTY (w2n vs'.vs_initial_fmp) (w2n fmp) (w2n fmp)
       (w2n vs'.vs_initial_fmp) lo T g g' PG G tn.t_var sb tb` by
      metis_tac[fmp_frame_rel_at_iff, fmp_frame_base_def] >>
    `fmp_stage_root_at infos ctx g lbl = SOME (lbl,phi_prefix_length bb.bb_instructions)` by fs[] >>
    drule_all fmp_entry_root_destination_frame_at >> strip_tac >>
    `t1 = (jump_to lbl tb) with <|vs_vars := t1.vs_vars; vs_inst_idx := t1.vs_inst_idx|>` by
      (qpat_assum `t1 = _` (fn th => once_rewrite_tac [th]) >>
       qpat_assum `u = _` (fn th => once_rewrite_tac [th]) >>
       simp[update_var_def, jump_to_def]) >>
    `?id bound. get_instruction bt u.vs_inst_idx =
        SOME (mk_inst id INITIAL_FMP [Lit bound] [runner])` by
      (qpat_assum `fmp_entry_floor_witness _ _ _ _ _ _ _ _`
         (strip_assume_tac o REWRITE_RULE [fmp_entry_floor_witness_def]) >>
       `rl = lbl` by fs[] >>
       qpat_x_assum `rl = lbl` SUBST_ALL_TAC >>
       `ri = u.vs_inst_idx` by metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ] >>
       `bb' = bt` by fs[] >>
       qexistsl [`id`, `bound`] >> metis_tac[]) >>
    `u.vs_inst_idx + 1 < LENGTH bt.bb_instructions` by
      (`wf_function g'` by metis_tac[fmp_stage_lowered_wf] >>
       `bb_well_formed bt` by metis_tac[wf_function_def, lookup_block_MEM] >>
       qpat_x_assum `get_instruction bt u.vs_inst_idx = _`
         (strip_assume_tac o SRULE [get_instruction_def, AllCaseEqs()]) >>
       CCONTR_TAC >> `u.vs_inst_idx = PRE (LENGTH bt.bb_instructions)` by decide_tac >>
       qpat_x_assum `bb_well_formed bt` (strip_assume_tac o REWRITE_RULE [bb_well_formed_def]) >>
       qpat_x_assum `is_terminator (LAST bt.bb_instructions).inst_opcode` mp_tac >>
       `LAST bt.bb_instructions = EL u.vs_inst_idx bt.bb_instructions` by
         (qpat_assum `u.vs_inst_idx = PRE _` (fn th => PURE_REWRITE_TAC [th]) >>
          irule LAST_EL >> simp[]) >>
       qpat_assum `LAST bt.bb_instructions = _` (fn th => PURE_REWRITE_TAC [th]) >>
       simp[mk_inst_def, is_terminator_def]) >>
    qabbrev_tac `fl1 = if fmp_stage_entry_phase infos ctx g lbl s1.vs_inst_idx = FmpAfterUse
      then SOME seed1 else NONE` >>
    qpat_x_assum `fmp_focus_rel_at _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _ sb tb fl`
      (assume_tac o REWRITE_RULE [fmp_frame_base_def]) >>
    mp_tac (Q.INST [`next_lo` |-> `seed1`, `fl1` |-> `fl1`, `sm` |-> `FEMPTY`,
      `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
      `eb` |-> `w2n (fmp:256 word)`, `elo` |-> `w2n vs'.vs_initial_fmp`]
      fmp_focus_jump_prefix_rel) >>
    impl_tac
    >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
        conj_tac >- simp[] >> conj_tac >- simp[] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
    DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS) >>
    qexistsl [`u`, `1`, `t1`, `seed1`, `bt`, `seed1`, `fl1`] >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- simp[] >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- (DISJ2_TAC >> first_assum ACCEPT_TAC) >>
    conj_tac >- (DISJ2_TAC >> qexistsl [`id`, `bound`] >> first_assum ACCEPT_TAC) >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    conj_tac >- (PURE_REWRITE_TAC [fmp_frame_base_def] >> first_assum ACCEPT_TAC) >>
    qpat_assum `s1.vs_current_bb = lbl` (fn th => PURE_REWRITE_TAC [th]) >>
    Cases_on `fmp_stage_entry_phase infos ctx g lbl s1.vs_inst_idx` >>
    simp[Abbr `fl1`]) >>
  `~fn_is_context_entry ctx g` by fs[] >>
  `sb.vs_inst_idx < LENGTH pb.bb_instructions /\
    MEM (EL sb.vs_inst_idx pb.bb_instructions).inst_opcode [JMP; JNZ; DJMP]` by fs[] >>
  drule_all fmp_entry_jump_callee_phase >>
  disch_then (qspec_then `phi_prefix_length bb.bb_instructions` strip_assume_tac) >>
  `fmp_frame_rel_at infos ctx runner seed sm (w2n vs'.vs_initial_fmp)
    (w2n fmp) (fmp_frame_base (w2n fmp) stk) elo lo F g g' PG
    (entry_prov g (jump_to lbl sb) G) (entry_taint_vars g (jump_to lbl sb) tn).t_var s1 u` by fs[] >>
  qexistsl [`u`, `0`, `u`, `lo`, `bt`, `seed`, `fl`] >>
  mp_tac (Q.INST [`seed1` |-> `seed`, `next_lo` |-> `lo`, `fl1` |-> `fl`,
    `fmp0` |-> `w2n vs'.vs_initial_fmp`, `raw0` |-> `w2n (fmp:256 word)`,
    `eb` |-> `fmp_frame_base (w2n (fmp:256 word)) stk`, `t1` |-> `u`]
    fmp_focus_jump_prefix_rel) >> simp[]
QED
