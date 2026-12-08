(* The selected FMP entry cut does not require a nonstatic call. *)
Theory gasFocusFmpCutEntryStatic
Ancestors
  gasFocusFmpStagePin fmpStageFmpStepsEntryLayout
  fmpStageFmpStepsEntryAnalysis fmpStageFmpStepsEntryState
  fmpStageFmpStepsRestoreControl o1LowerDloadSourceEntry
  fmpStageRel fmpLedgerProps fmpLowerSequenceExec o1PassContract
  o1LowerDloadShared o1LowerDloadRelocationKernel venomState
  unitTransformDefs ptrDiscipline finite_map words list
  fmpStageBlockSimEntryShape fmpEntryRootPhase fmpStepShape fmpStepRestrictions
  venomLayout venomInst irSupply relation

Triviality cut_entry_frame_static:
  o1_initial_state_ok v /\ v.vs_fmp = v.vs_initial_fmp /\ code_layout_valid v /\
  wf_function fn /\ fn_entry_label fn = SOME lbl /\
  fmp_stage_lowered infos ctx runner fn fn' /\ fn_is_context_entry ctx fn /\
  (fmp_stage_root infos ctx fn = NONE \/
   fmp_stage_root infos ctx fn = SOME (lbl,0)) /\
  w2n v.vs_initial_fmp <= seed /\ seed <= w2n fmp /\
  ((fmp_stage_root_at infos ctx fn lbl = NONE /\
    fmp_stage_before_root infos ctx fn lbl 0 /\ idx = 0 /\ seed = w2n v.vs_initial_fmp) \/
   (fmp_stage_root_at infos ctx fn lbl = SOME (lbl,0) /\
    ~fmp_stage_before_root infos ctx fn lbl 0 /\ idx = 1 /\
    fmp_entry_floor_witness infos ctx runner fn fn' (w2n v.vs_initial_fmp) lbl seed /\
    FLOOKUP vars runner = SOME (n2w seed))) ==>
  fmp_frame_rel FEMPTY (w2n v.vs_initial_fmp) (w2n fmp)
    (w2n fmp) (w2n v.vs_initial_fmp) seed F fn fn' [] FEMPTY entry_taint.t_var
    (v with <|vs_fmp := fmp; vs_initial_fmp := fmp;
              vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
    (v with <|vs_vars := vars; vs_prev_bb := NONE;
              vs_current_bb := lbl; vs_inst_idx := idx|>)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fmp_stage_roots infos ctx fn <> [] ==>
     ?env states st.
       fmp_base_analyze (fn_insts fn) = SOME env /\
       fmp_reclaim_states infos fn = SOME states /\
       df_at NONE states lbl 0 = SOME st /\ st.frs_stack = []` by
    (strip_tac >>
     qpat_x_assum `fmp_stage_root _ _ _ = NONE \/ _` strip_assume_tac >>
     gvs[fmp_stage_roots_def] >>
     drule_all fmp_stage_entry_analysis >> simp[]) >>
  simp[fmp_frame_rel_def] >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  qpat_x_assum `fmp_stage_root_at _ _ _ _ = NONE /\ _ \/ _` strip_assume_tac
  >- (gvs[o1_initial_state_ok_def, fmp_stage_tidx_def,
            fmp_env_rel_def, fmp_params_rel_def, fmp_value_rel_def,
            ld_value_agree_def, word_agree_except_def, lookup_var_def,
            fmp_frontier_rel_def, fmp_frame_covers_def, fmp_ledger_link_def] >>
      Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >> metis_tac[])
  >> `fmp_stage_roots infos ctx fn <> []` by
       (strip_tac >> fs[fmp_stage_root_at_def]) >>
  `?bb init bound.
       MEM (lbl,0) (fmp_stage_roots infos ctx fn) /\
       lookup_block lbl fn'.fn_blocks = SOME bb /\
       MEM init bb.bb_instructions /\ init.inst_opcode = INITIAL_FMP /\
       init.inst_operands = [Lit bound] /\ init.inst_outputs = [runner] /\
       seed = initial_fmp_value (w2n v.vs_initial_fmp) (w2n bound)` by
    (qpat_x_assum `fmp_entry_floor_witness _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_entry_floor_witness_def] >> strip_tac >> gvs[] >>
     qexistsl_tac [`mk_inst id INITIAL_FMP [Lit bound] [runner]`, `bound`] >>
     gvs[fmp_stage_root_at_def, get_instruction_def, AllCaseEqs(), mk_inst_def] >>
     Cases_on `bb.bb_instructions` >> gvs[] >> metis_tac[alistTheory.ALOOKUP_MEM]) >>
  gvs[o1_initial_state_ok_def, fmp_stage_tidx_def,
      fmp_env_rel_def, fmp_params_rel_def, fmp_value_rel_def,
      ld_value_agree_def, word_agree_except_def, lookup_var_def,
      fmp_frontier_rel_def, fmp_frame_covers_def, fmp_ledger_link_def] >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[] >>
  qexistsl_tac [`lbl`, `0`, `bb`, `init`, `bound`] >> simp[]
QED

Triviality cut_entry_stage_static:
  o1_initial_state_ok v /\
  lookup_function fn.fn_name C4.ctx_functions = SOME fn' /\
  s = (v with <|vs_fmp := fmp; vs_initial_fmp := fmp;
               vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) /\
  t = (v with <|vs_vars := vars; vs_prev_bb := NONE;
               vs_current_bb := lbl; vs_inst_idx := idx|>) /\
  w2n v.vs_initial_fmp <= seed /\ seed <= w2n fmp /\
  fmp_locked_floor C4 (w2n v.vs_initial_fmp) (w2n fmp) fn s seed [] [] floor /\
  fmp_frame_rel FEMPTY (w2n v.vs_initial_fmp) (w2n fmp)
    (w2n fmp) (w2n v.vs_initial_fmp) seed F fn fn' [] FEMPTY entry_taint.t_var s t ==>
  fmp_stage_rel D C4 FEMPTY (w2n v.vs_initial_fmp) (w2n fmp) eom F
    [] [] FEMPTY entry_taint fn s seed t []
Proof
  strip_tac >>
  gvs[fmp_stage_rel_def, fmp_sites_ok_def, fmp_saved_rel_def,
       fmp_frame_base_def, fmp_frame_lo_def, fmp_ld_sites_def,
       FMAP_MAP2_FEMPTY, ld_memory_agree_empty, o1_initial_state_ok_def] >>
  conj_tac
  >- (qexists_tac `floor` >> Cases_on `floor` >>
      gvs[fmp_locked_floor_def, fmp_entry_snapshot_def, AllCaseEqs(),
          fmp_sites_ok_def, fmp_frontier_rel_def, FLOOKUP_EMPTY] >>
      qexistsl_tac [`infos`, `ctx`, `runner`] >> simp[]) >>
  mp_tac (Q.INST [`s` |-> `v`, `A` |-> `v.vs_call_ctx.cc_address`,
                   `tn` |-> `entry_taint`] ld_shared_agree_refl) >>
  simp[ld_shared_agree_def]
QED

Theorem focus_fmp_cut_entry_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C3 C4 /\
  C3.ctx_entry = SOME name /\ lookup_function name C3.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\ wf_function fn /\ entry_fn_no_params fn /\
  first_block_no_phi fn /\ first_block_no_preds fn /\
  fn.fn_fmp_signature = NONE /\ pre_fmp_ops fn /\ o1_ctx_shape C4 /\
  o1_initial_state_ok v /\ v.vs_fmp = v.vs_initial_fmp /\ code_layout_valid v /\
  max_live_eom C4 = SOME eom /\ fmp_variant_room (SOME fmp) C4 v /\
  (!l end_bound. FLOOKUP fn.fn_bb_eom l = SOME end_bound ==> end_bound <= eom) /\
  u = v with <|vs_fmp := fmp; vs_initial_fmp := fmp|> /\
  enters_block fn
    (u with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s ==>
  ?fn' bb p t seed.
    lookup_function name C4.ctx_functions = SOME fn' /\
    fn_entry_label fn' = SOME lbl /\
    first_block_no_phi fn' /\
    lookup_block lbl fn'.fn_blocks = SOME bb /\
    (!k. fmp_target_run k C4 name
      (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) p t) /\
    fmp_stage_rel D C4 FEMPTY (w2n v.vs_initial_fmp) (w2n fmp) eom F
      [] [] FEMPTY entry_taint fn s seed t [] /\
    ((p = 0 /\ t = (v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) \/
     (p = 1 /\ ?id bound runner tail.
        bb.bb_instructions = mk_inst id INITIAL_FMP [Lit bound] [runner]::tail /\
        t = (update_var runner (n2w (initial_fmp_value (w2n v.vs_initial_fmp) (w2n bound))) v)
            with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>))
Proof
  strip_tac >>
  drule_all focus_fmp_selected_root_pin >>
  disch_then (qx_choosel_then [`fn'`, `infos`, `ctx`, `runner`] strip_assume_tac) >>
  `fn.fn_name = name /\ fn'.fn_name = name` by
    metis_tac[fmpAnalysisPropsTheory.lookup_function_name] >>
  `C4.ctx_entry = SOME name` by fs[ctx_pass_stage_def] >>
  `o1_fn_shape C4 fn'` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[venomExecPropsTheory.lookup_function_MEM]) >>
  `first_block_no_phi fn' /\ entry_fn_no_params fn'` by fs[o1_fn_shape_def] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[dload_no_phi_entry] >> strip_tac >>
  qabbrev_tac `t0 = v with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `?bs. lookup_block lbl fn.fn_blocks = SOME bs` by
    (Cases_on `fn.fn_blocks` >>
     gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm]) >>
  `w2n v.vs_initial_fmp <= w2n fmp /\
    initial_fmp_value (w2n v.vs_initial_fmp) eom <= w2n fmp` by gvs[fmp_variant_room_def] >>
  `fn_is_context_entry ctx fn` by simp[] >>
  drule_all fmp_entry_root_position >>
  disch_then (qspec_then `infos` assume_tac) >>
  Cases_on `fmp_stage_root_at infos ctx fn lbl`
  >- (drule_all fmp_entry_first_block_before_use >>
      disch_then assume_tac >>
      `fmp_stage_before_root infos ctx fn lbl 0` by simp[fmp_stage_before_root_def] >>
      `fmp_locked_floor C4 (w2n v.vs_initial_fmp) (w2n fmp) fn s
        (w2n v.vs_initial_fmp) [] [] NONE` by
        (simp[fmp_locked_floor_def, fmp_entry_snapshot_def] >>
         qexistsl_tac [`infos`, `ctx`, `runner`] >> gvs[]) >>
      `t0 = v with <|vs_vars := v.vs_vars; vs_prev_bb := NONE;
                     vs_current_bb := lbl; vs_inst_idx := 0|>` by
        simp[Abbr `t0`, venom_state_component_equality] >>
      `fmp_frame_rel FEMPTY (w2n v.vs_initial_fmp) (w2n fmp)
        (w2n fmp) (w2n v.vs_initial_fmp) (w2n v.vs_initial_fmp)
        F fn fn' [] FEMPTY entry_taint.t_var s t0` by
        (qpat_assum `s = _` SUBST1_TAC >>
         qpat_assum `t0 = _` SUBST1_TAC >>
         irule (SRULE [] cut_entry_frame_static) >> simp[] >>
         qexistsl_tac [`ctx`, `infos`, `runner`] >> gvs[]) >>
      `fmp_stage_rel D C4 FEMPTY (w2n v.vs_initial_fmp) (w2n fmp) eom F
        [] [] FEMPTY entry_taint fn s (w2n v.vs_initial_fmp) t0 []` by
        (mp_tac (Q.INST [`idx` |-> `0`, `floor` |-> `NONE:num option`, `t` |-> `t0`,
                         `vars` |-> `v.vs_vars`, `seed` |-> `w2n v.vs_initial_fmp`]
                  cut_entry_stage_static |> SRULE[]) >>
         impl_tac >- (rpt conj_tac >> gvs[venom_state_component_equality]) >>
         qpat_assum `s = _` (fn th => once_rewrite_tac[th]) >>
         qpat_assum `t0 = _` (fn th => once_rewrite_tac[th]) >>
         simp[]) >>
      drule_all fmp_entry_target_block >> strip_tac >>
      qexistsl_tac [`bb`, `0`, `t0`, `w2n v.vs_initial_fmp`] >>
      simp[Abbr `t0`] >> conj_tac
      >- (irule fmp_restore_target_run_zero >> simp[] >> metis_tac[]) >>
      gvs[]) >>
  `fmp_stage_root infos ctx fn = SOME (lbl,0) /\
    fmp_stage_root_at infos ctx fn lbl = SOME (lbl,0)` by
    (qpat_x_assum `fmp_stage_root _ _ _ = NONE \/ _` strip_assume_tac >>
     gvs[fmp_stage_root_at_def, fmp_stage_roots_def, AllCaseEqs()] >>
     drule alistTheory.ALOOKUP_MEM >> simp[MEM_MAP, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_lowered_initial_root >>
  disch_then (qx_choosel_then [`bb`, `id`, `bound`, `tail`] strip_assume_tac) >>
  `s.vs_inst_idx = 0 /\ s.vs_current_bb = lbl /\ s.vs_fmp = fmp /\
    t0.vs_inst_idx = 0 /\ t0.vs_current_bb = lbl /\ t0.vs_initial_fmp = v.vs_initial_fmp` by
    gvs[Abbr `t0`] >>
  `get_instruction bb t0.vs_inst_idx = SOME (mk_inst id INITIAL_FMP [Lit (n2w bound)] [runner])` by
    simp[get_instruction_def] >>
  mp_tac (Q.INST [`t` |-> `t0`, `C'` |-> `C4`, `bb'` |-> `bb`,
                  `fmp0` |-> `w2n v.vs_initial_fmp`, `raw` |-> `fmp`]
           fmp_run_installed_entry_root) >>
  impl_tac >- gvs[] >>
  disch_then (qx_choosel_then [`seed`, `t1`, `floor`] strip_assume_tac) >>
  `~fmp_stage_before_root infos ctx fn lbl 0` by
    (simp[fmp_stage_before_root_def, fmp_stage_entry_phase_def, fmp_entry_phase_def] >>
     IF_CASES_TAC >> simp[]) >>
  `t1 = v with <|vs_vars := v.vs_vars |+ (runner,n2w seed); vs_prev_bb := NONE;
                 vs_current_bb := lbl; vs_inst_idx := 1|>` by
    simp[Abbr `t0`, update_var_def, venom_state_component_equality] >>
  `fmp_frame_rel FEMPTY (w2n v.vs_initial_fmp) (w2n fmp)
    (w2n fmp) (w2n v.vs_initial_fmp) seed F fn fn' [] FEMPTY entry_taint.t_var s t1` by
    (qpat_assum `s = _` SUBST1_TAC >>
     qpat_assum `t1 = v with <|vs_vars := _; vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 1|>` SUBST1_TAC >>
     irule (SRULE [] cut_entry_frame_static) >> simp[] >>
     qexistsl_tac [`ctx`, `infos`, `runner`] >> gvs[FLOOKUP_UPDATE]) >>
  `fmp_stage_rel D C4 FEMPTY (w2n v.vs_initial_fmp) (w2n fmp) eom F
    [] [] FEMPTY entry_taint fn s seed t1 []` by
    (mp_tac (Q.INST [`idx` |-> `1`, `t` |-> `t1`,
                     `vars` |-> `v.vs_vars |+ (runner,n2w seed)`] cut_entry_stage_static |> SRULE[]) >>
     impl_tac >- (rpt conj_tac >> gvs[venom_state_component_equality]) >>
     qpat_assum `s = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `t1 = v with <|vs_vars := _; vs_prev_bb := NONE;
                              vs_current_bb := lbl; vs_inst_idx := 1|>`
       (fn th => once_rewrite_tac[th]) >>
     simp[]) >>
  qexistsl_tac [`bb`, `1`, `t1`, `seed`] >>
  simp[] >>
  conj_tac >- gvs[Abbr `t0`] >>
  conj_tac >- gvs[] >>
  qexistsl_tac [`id`, `n2w bound`, `runner`] >>
  `seed = initial_fmp_value (w2n v.vs_initial_fmp) (w2n (n2w bound : bytes32))` by
    (qpat_x_assum `fmp_entry_floor_witness _ _ _ _ _ _ _ _` mp_tac >>
     simp[fmp_entry_floor_witness_def] >> strip_tac >> gvs[get_instruction_def] >>
     gvs[mk_inst_def]) >>
  gvs[update_var_def, venom_state_component_equality]
QED
