Theory fmpStageFmpStepsDallocaFloor
Ancestors
  ptrSafeRun[qualified]
  fmpStageFmpStepsDallocaExec fmpStageFmpStepsCallMatch fmpStageFmpStepsRetSource
  fmpStageRunnerFacts lowerDloadLiveAllocation fmpStageFmpStepsCallAbi
  fmpStageFmpStepsInvokePosition fmpStageOpBase fmpStageRel fmpLowerDefs
  fmpRestoreErase fmpRestoreEraseShape o1PassContract venomInst venomExecSemantics venomFnScheduleRunnerProps list

Triviality fmp_entry_after_use_suc:
  fmp_stage_entry_phase infos ctx fn lbl idx = FmpAfterUse ==>
  fmp_stage_entry_phase infos ctx fn lbl (SUC idx) = FmpAfterUse
Proof
  simp[fmp_stage_entry_phase_def] >>
  Cases_on `fmp_stage_root_at infos ctx fn lbl` >> simp[] >>
  PairCases_on `x` >>
  simp[fmpEntryRootPhaseTheory.fmp_entry_phase_def] >>
  Cases_on `MEM lbl (fmp_entry_after_use infos (strip_dalloca_restores fn))` >> simp[] >>
  Cases_on `EXISTS (\bb. bb.bb_label = lbl)
    (fmp_entry_touch_blocks infos (strip_dalloca_restores fn))` >>
  Cases_on `x1 <= idx` >> Cases_on `x1 <= SUC idx` >>
  simp[] >> decide_tac
QED

(* The selected callee takes an FMP parameter only after its bottom caller
   has crossed the entry root. This pins the same floor across DALLOCA. *)
Theorem fmp_dalloca_locked_floor:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering) (o1_walk_view rpolicy 3) C C' /\
  o1_ctx_shape C /\ o1_pre 3 C C' /\ fmp_free_ctx C /\
  callee_first names C.ctx_functions /\
  frame_reachable F vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = DALLOCA /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  fmp_locked_floor C' fmp0 raw0 fn s lo stk ts floor /\
  snext.vs_current_bb = s.vs_current_bb /\
  snext.vs_inst_idx = SUC s.vs_inst_idx /\
  w2n snext.vs_fmp = w2n s.vs_fmp + z ==>
  ?seed. floor = SOME seed /\ seed <= lo /\
    fmp_locked_floor C' fmp0 raw0 fn snext (lo+z) stk ts (SOME seed)
Proof
  strip_tac >>
  `!f. MEM f C.ctx_functions ==>
     wf_function f /\ all_reachable f /\ f.fn_fmp_signature = NONE /\
     lookup_function f.fn_name C.ctx_functions = SOME f` by
    (rpt strip_tac >>
     fs[o1_ctx_shape_def, o1_fn_shape_def, o1_pre_def, o1_fn_row_def,
        fmp_free_ctx_def, make_ssa_input_ok_def, EVERY_MEM] >>
     irule venomInstPropsTheory.lookup_function_self >>
     fs[venomWfTheory.ctx_wf_def, venomWfTheory.ctx_distinct_fn_names_def,
        ctx_fn_names_def]) >>
  `!f. MEM f C.ctx_functions ==> ?f' observed sp pis.
      lookup_function f.fn_name C'.ctx_functions = SOME f' /\
      analyze_fmp_context (strip_ctx_dalloca_restores observed.cu_context) = SOME pis /\
      fmp_stage_lowered pis observed.cu_context (FST (fresh_ir_var sp)) f f' /\
      observed.cu_context.ctx_entry = C.ctx_entry /\
      o1_walk_view rpolicy 3 C' f observed /\ wf_function f'` by
    (rpt strip_tac >>
     `lookup_function f.fn_name C.ctx_functions = SOME f` by metis_tac[] >>
     drule_all concretizeStageLookupTheory.ctx_pass_stage_lookup >> strip_tac >>
     rename1 `fn_pass_step _ _ observed sp f out` >>
     `ir_supply_covers_fn sp f` by
       (irule fmpStepBridgeTheory.ir_supply_covers_unit_member >>
        qexists `observed` >>
        gvs[fn_pass_step_def] >> metis_tac[lookup_unique_function_member]) >>
     drule fmpStepBridgeTheory.fmp_fn_pass_step_lookup >> strip_tac >>
     drule fmpStepBridgeTheory.fmp_fn_pass_step_result >> strip_tac >>
     `pre_fmp_syntax_ok f` by
       (fs[o1_pre_def, o1_fn_row_def, EVERY_MEM] >> metis_tac[]) >>
     `o1_fn_shape C f` by (fs[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
     `o1_fn_shape observed.cu_context f` by
       (qpat_assum `o1_fn_shape C f` (mp_tac o REWRITE_RULE [o1_fn_shape_def]) >>
        simp[o1_fn_shape_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
     `o1_fn_shape (strip_ctx_dalloca_restores observed.cu_context)
        (strip_dalloca_restores f)` by
       simp[fmp_strip_ctx_shape_fn, fmp_strip_o1_fn_shape] >>
     `wf_function out.fpo_function` by
       (drule fmp_strip_supply_covers >>
        metis_tac[fmpStepShapeTheory.fmp_lower_function_wf_function]) >>
     gvs[fmp_lower_function_def, AllCaseEqs()] >>
     qexistsl [`observed`, `sp`, `infos`] >>
     simp[fmp_stage_lowered_def] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by metis_tac[ptrSafeRunTheory.frame_reachable_functions_member] >>
  `wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE` by metis_tac[] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
         MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
         s.vs_inst_idx < LENGTH bb.bb_instructions /\
         inst = EL s.vs_inst_idx bb.bb_instructions` by
    (qpat_assum `active_inst fn inst s` (mp_tac o REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
     strip_tac >> qexists `bb` >> simp[] >>
     irule venomExecProofsTheory.MEM_lookup_block >>
     fs[venomWfTheory.wf_function_def, fn_labels_def]) >>
  qpat_assum `!f. MEM f C.ctx_functions ==> ?f' observed sp pis. _`
    (qspec_then `fn` (fn th => qpat_assum `MEM fn C.ctx_functions`
      (qx_choosel_then [`fn'`, `obs`, `supply`, `infos`] strip_assume_tac o MATCH_MP th))) >>
  qabbrev_tac `ctx = obs.cu_context` >>
  qabbrev_tac `runner = FST (fresh_ir_var supply)` >>
  `MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >> simp[] >> metis_tac[EL_MEM]) >>
  `?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
    metis_tac[fmpStageDallocaInputTheory.fmp_dalloca_lowered_needs] >>
  `?rl rp. fmp_stage_root infos ctx fn = SOME (rl,rp)` by metis_tac[fmp_stage_root_exists] >>
  `!parent ivk ps nm ops child' sig.
      MEM parent C.ctx_functions /\ active_inst parent ivk ps /\
      ivk.inst_opcode = INVOKE /\ decode_invoke ivk = SOME (nm,ops) /\
      lookup_function nm C'.ctx_functions = SOME child' /\
      child'.fn_fmp_signature = SOME sig /\ sig.fms_has_fmp_param ==>
      ?parent' pi pc pr.
        lookup_function parent.fn_name C'.ctx_functions = SOME parent' /\
        fmp_stage_lowered pi pc pr parent parent' /\
        (C.ctx_entry = SOME parent.fn_name ==>
          fn_is_context_entry pc parent /\
          fmp_stage_entry_phase pi pc parent ps.vs_current_bb ps.vs_inst_idx =
            FmpAfterUse) /\
        (C.ctx_entry <> SOME parent.fn_name ==>
          ?sig'. parent'.fn_fmp_signature = SOME sig' /\ sig'.fms_has_fmp_param)` by
    (rpt strip_tac >>
     `wf_function parent /\ all_reachable parent /\ parent.fn_fmp_signature = NONE` by
       metis_tac[] >>
     `lookup_function parent.fn_name C.ctx_functions = SOME parent` by metis_tac[] >>
     qpat_assum `!f. MEM f C.ctx_functions ==> ?f' observed sp pis. _`
       (qspec_then `parent` (fn th => qpat_assum `MEM parent C.ctx_functions`
         (qx_choosel_then [`parent'`, `observed`, `sp`, `pis`] strip_assume_tac o MATCH_MP th))) >>
     `MEM nm (fn_invoke_targets parent)` by
       metis_tac[lowerDloadLiveAllocationTheory.active_invoke_target] >>
     drule_all fmp_call_walk_signature >> strip_tac >>
     `FLOOKUP pis nm = SOME (fmp_info_of_signature sig)` by
       (rename1 `lookup_function nm observed.cu_context.ctx_functions = SOME seen` >>
        `lookup_function nm (strip_ctx_dalloca_restores observed.cu_context).ctx_functions =
           SOME (strip_dalloca_restores seen)` by
          simp[strip_ctx_dalloca_restores_def, lookup_function_map,
               fmpRestoreEraseShapeTheory.fmp_strip_fn_name] >>
        `MEM (strip_dalloca_restores seen)
           (strip_ctx_dalloca_restores observed.cu_context).ctx_functions /\
         (strip_dalloca_restores seen).fn_name = nm` by
          metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
        `(strip_dalloca_restores seen).fn_fmp_signature = SOME sig` by
          simp[strip_dalloca_restores_def] >>
        drule_all fmpAnalysisPropsTheory.analyze_fmp_context_sealed_lookup >> simp[]) >>
     qpat_assum `active_inst parent ivk ps`
       (strip_assume_tac o PURE_REWRITE_RULE [contextCodegenRelTheory.active_inst_def]) >>
     rename1 `MEM call_bb parent.fn_blocks` >>
     `lookup_block ps.vs_current_bb parent.fn_blocks = SOME call_bb` by
       (irule venomExecProofsTheory.MEM_lookup_block >>
        fs[venomWfTheory.wf_function_def, fn_labels_def]) >>
     `MEM ps.vs_current_bb (cfg_analyze parent).cfg_dfs_pre` by
       (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
        simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
     `fmp_callee_info pis ivk = SOME (fmp_info_of_signature sig)` by
       fs[fmpReclaimDefsTheory.fmp_callee_info_def, fmpAnalysisDefsTheory.fmp_invoke_target_def, decode_invoke_def, AllCaseEqs()] >>
     `MEM call_bb (fmp_entry_touch_blocks pis parent)` by
       (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
        qexists_tac `ivk` >> simp[fmpAnalysisDefsTheory.fmp_info_of_signature_def] >> metis_tac[EL_MEM]) >>
     `IS_SOME (fmp_stage_root pis observed.cu_context parent)` by
       (drule_all fmp_stage_root_iff_touch >> metis_tac[MEM]) >>
     qexistsl [`parent'`, `pis`, `observed.cu_context`,
               `FST (fresh_ir_var sp)`] >>
     gvs[fmpWfDefsTheory.fn_is_context_entry_def] >>
     conj_tac
     >- (strip_tac >>
         qpat_assum `IS_SOME (fmp_stage_root pis observed.cu_context parent)`
           (strip_assume_tac o PURE_REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
         rename1 `fmp_stage_root pis observed.cu_context parent = SOME root` >>
         PairCases_on `root` >>
         `fn_is_context_entry observed.cu_context parent` by simp[fmpWfDefsTheory.fn_is_context_entry_def] >>
         `~MEM (EL ps.vs_inst_idx call_bb.bb_instructions).inst_opcode
             [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
         drule_all (Q.INST [`infos` |-> `pis`, `ctx` |-> `observed.cu_context`]
                     fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_touch_locked) >>
         simp[]) >>
     strip_tac >>
     `~fn_is_context_entry observed.cu_context parent` by simp[fmpWfDefsTheory.fn_is_context_entry_def] >>
     `parent.fn_fmp_signature = NONE` by metis_tac[] >>
     drule_all fmp_call_lowered_signature_root >> metis_tac[]) >>
  `!frames child cs P Q U j st child' sig.
      frame_reachable F vs C frames P Q U child j st /\
      matched_prefix_stack vs C frames child cs /\ frames <> [] /\
      lookup_function child.fn_name C'.ctx_functions = SOME child' /\
      child'.fn_fmp_signature = SOME sig /\ sig.fms_has_fmp_param ==>
      ?entry' ei ec er.
        lookup_function (LAST frames).cf_fn.fn_name C'.ctx_functions = SOME entry' /\
        fmp_stage_lowered ei ec er (LAST frames).cf_fn entry' /\
        fn_is_context_entry ec (LAST frames).cf_fn /\
        fmp_stage_entry_phase ei ec (LAST frames).cf_fn
          (LAST frames).cf_state.vs_current_bb (LAST frames).cf_state.vs_inst_idx =
          FmpAfterUse` by
    (Induct >- simp[] >>
     gen_tac >>
     rename1 `_ (caller::frames)` >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `matched_prefix_stack _ _ (_::_) _ _`
       (strip_assume_tac o REWRITE_RULE [frameRawProjectionTheory.matched_prefix_stack_def]) >>
     `nm = child.fn_name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     `?tn0. frame_reachable F vs C frames caller.cf_params caller.cf_prov tn0
         caller.cf_fn caller.cf_inst caller.cf_state /\ MEM caller.cf_fn C.ctx_functions` by
       (qpat_assum `frame_reachable F _ _ (caller::frames) _ _ _ _ _ _`
          (mp_then Any mp_tac fmp_stage_saved_source) >>
        disch_then (qspecl_then [`[]`, `caller`, `frames`] mp_tac) >>
        simp[] >> metis_tac[ptrSafeRunTheory.frame_reachable_functions_member]) >>
     qpat_assum `!parent ivk ps nm ops child' sig. _`
       (qspecl_then [`caller.cf_fn`, `caller.cf_inst`, `caller.cf_state`,
                    `nm`, `ops`, `child'`, `sig`] mp_tac) >>
     simp[] >> strip_tac >>
     Cases_on `frames` >> fs[LAST_DEF]
     >- (drule frame_reachable_entry_frame >> simp[] >> strip_tac >>
         `C.ctx_entry = SOME caller.cf_fn.fn_name` by
           metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
         metis_tac[]) >>
     `C.ctx_entry <> SOME caller.cf_fn.fn_name` by
       (qpat_assum `matched_prefix_stack _ _ (_::_) caller.cf_fn _`
          (strip_assume_tac o REWRITE_RULE [frameRawProjectionTheory.matched_prefix_stack_def]) >>
        `?tn1. frame_reachable F vs C t' h.cf_params h.cf_prov tn1 h.cf_fn h.cf_inst h.cf_state` by
          (qpat_assum `frame_reachable F _ _ (h::t') _ _ _ _ _ _` (mp_then Any mp_tac fmp_stage_saved_source) >>
           disch_then (qspecl_then [`[]`, `h`, `t'`] mp_tac) >> simp[] >> metis_tac[]) >>
        metis_tac[fmpStageRunnerFactsTheory.fmp_invoke_not_entry,
          ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
     metis_tac[]) >>
  qpat_assum `fmp_stage_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_def]) >>
  qpat_assum `fmp_locked_floor _ _ _ _ _ _ _ _ floor`
    (mp_tac o REWRITE_RULE [fmp_locked_floor_def]) >>
  disch_then (qx_choosel_then [`entry`, `src`, `elo`, `entry'`, `infos'`, `ctx'`, `er'`]
               strip_assume_tac) >>
  `fmp_stage_entry_phase infos' ctx' entry src.vs_current_bb src.vs_inst_idx =
      FmpAfterUse` by
    (Cases_on `stk = []`
     >- (`entry = fn /\ src = s` by
           (drule fmp_entry_snapshot_source >> simp[]) >>
         qpat_x_assum `entry = fn` SUBST_ALL_TAC >>
         qpat_x_assum `src = s` SUBST_ALL_TAC >>
         `entry' = fn'` by metis_tac[optionTheory.SOME_11] >>
         qpat_x_assum `entry' = fn'` SUBST_ALL_TAC >>
         `fn_inst_ids_distinct fn'` by fs[venomWfTheory.wf_function_def] >>
         `fn_is_context_entry ctx fn` by
           (drule frame_reachable_entry_frame >> simp[] >>
            fs[fmpWfDefsTheory.fn_is_context_entry_def] >>
            metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name]) >>
         `MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
           (irule makeSsaCurrentLiveTransportTheory.current_all_labels_dfs_pre >>
            simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
         `MEM bb (fmp_entry_touch_blocks infos fn)` by
           (simp[fmpEntryRootPhaseTheory.fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
            qexists_tac `inst` >> simp[fmpAnalysisDefsTheory.fmp_opcode_needs_fmp_def] >>
            metis_tac[EL_MEM]) >>
         `fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx = FmpAfterUse` by
           (`~MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode
                 [PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by
              (qpat_assum `inst = EL _ _` (SUBST1_TAC o SYM) >> simp[]) >>
            drule_all (Q.INST [`infos` |-> `infos`, `ctx` |-> `ctx`, `runner` |-> `runner`]
                        fmpStageFmpStepsInvokePositionTheory.fmp_stage_entry_touch_locked) >>
            simp[]) >>
         metis_tac[fmp_stage_entry_phase_agrees]) >>
     `?cs. matched_prefix_stack vs C stk fn cs` by
       (`EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
        drule frameRawProjectionTheory.frame_reachable_prefix_stack >>
        disch_then drule >> metis_tac[]) >>
     `~fn_is_context_entry ctx fn` by
       (Cases_on `stk` >> fs[] >>
        qpat_assum `matched_prefix_stack _ _ (_::_) _ _`
          (strip_assume_tac o REWRITE_RULE [frameRawProjectionTheory.matched_prefix_stack_def]) >>
        `?tn1. frame_reachable F vs C t' h.cf_params h.cf_prov tn1 h.cf_fn h.cf_inst h.cf_state` by
          (qpat_assum `frame_reachable F _ _ (h::t') _ _ _ fn _ _`
             (mp_then Any mp_tac fmp_stage_saved_source) >>
           disch_then (qspecl_then [`[]`, `h`, `t'`] mp_tac) >>
           simp[] >> metis_tac[]) >>
        `nm = fn.fn_name` by metis_tac[ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
        `C.ctx_entry <> SOME nm` by
          (drule_all fmpStageRunnerFactsTheory.fmp_invoke_not_entry >> simp[]) >>
        fs[fmpWfDefsTheory.fn_is_context_entry_def] >> metis_tac[]) >>
     `fn.fn_fmp_signature = NONE` by metis_tac[] >>
     `?sig. fn'.fn_fmp_signature = SOME sig /\ sig.fms_has_fmp_param` by
       (drule_all fmp_call_lowered_signature_root >> simp[]) >>
     `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` by metis_tac[] >>
     qpat_assum `!frames child cs P Q U j st child' sig. _`
       (qspecl_then [`stk`,`fn`,`cs`,`PG`,`G`,`tn`,`inst`,`s`,`fn'`,`sig`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then (qx_choosel_then [`observed_entry`, `ei`, `ec`, `er`] strip_assume_tac) >>
     `entry = (LAST stk).cf_fn /\ src = (LAST stk).cf_state` by
       (drule fmp_entry_snapshot_source >> simp[]) >>
     `MEM entry C.ctx_functions` by
       (drule frame_reachable_entry_frame >> simp[] >> metis_tac[lookup_function_MEM]) >>
     `wf_function entry /\ all_reachable entry /\ entry.fn_fmp_signature = NONE` by
       metis_tac[] >>
     `fn_inst_ids_distinct entry'` by
       (qpat_assum `!f. MEM f C.ctx_functions ==> ?f' observed sp pis. _`
          (qspec_then `entry` (fn th => qpat_assum `MEM entry C.ctx_functions`
            (strip_assume_tac o MATCH_MP th))) >>
        metis_tac[optionTheory.SOME_11, venomWfTheory.wf_function_def]) >>
     `observed_entry = entry'` by metis_tac[optionTheory.SOME_11] >>
     `fmp_stage_lowered ei ec er entry entry' /\ fn_is_context_entry ec entry /\
      fmp_stage_entry_phase ei ec entry src.vs_current_bb src.vs_inst_idx = FmpAfterUse` by
       gvs[] >>
     mp_tac
       (Q.INST [`infos` |-> `infos'`, `ctx` |-> `ctx'`, `runner` |-> `er'`,
                `infos2` |-> `ei`, `ctx2` |-> `ec`, `runner2` |-> `er`,
                `fn` |-> `entry`, `fn'` |-> `entry'`, `lbl` |-> `src.vs_current_bb`,
                `idx` |-> `src.vs_inst_idx`]
         fmp_stage_entry_phase_agrees) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `?seed. floor = SOME seed /\
     fmp_entry_floor_witness infos' ctx' er' entry entry' fmp0 src.vs_current_bb seed /\
     seed <= raw0 /\ seed <= elo /\ raw0 <= w2n src.vs_fmp` by (fs[] >> metis_tac[]) >>
  `fmp_frame_lo fmp0 ts <= lo` by
    (qpat_assum `fmp_frame_rel _ _ _ _ _ _ T fn _ _ _ _ s t`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
     first_assum ACCEPT_TAC) >>
  `!frames saved top start_fn start_state ent snap_state bound.
       fmp_saved_rel C' sm fmp0 raw0 frames saved /\
       fmp_frame_lo fmp0 saved <= top /\
       fmp_entry_snapshot start_fn start_state top frames saved = SOME (ent,snap_state,bound) ==>
       bound <= top` by
    (Induct >- (Cases_on `saved` >> simp[fmp_saved_rel_def, fmp_entry_snapshot_def]) >>
     Cases_on `saved` >> simp[fmp_saved_rel_def] >>
     rename1 `fmp_saved_rel _ _ _ _ _ (pair::saved)` >>
     PairCases_on `pair` >>
     simp[fmp_saved_rel_def, fmp_frame_lo_def, fmp_entry_snapshot_def] >>
     rpt strip_tac >>
     rename1 `fmp_entry_snapshot caller.cf_fn caller.cf_state pair1 frames saved = _` >>
     `fmp_frame_lo fmp0 saved <= pair1` by
       (qpat_assum `fmp_frame_rel _ _ _ _ _ pair1 _ _ _ _ _ _ _ _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
        simp[]) >>
     qpat_assum `!saved top start_fn start_state ent snap_state bound. fmp_saved_rel _ _ _ _ frames saved /\ _ ==> _`
       (qspecl_then [`saved`, `pair1`, `caller.cf_fn`, `caller.cf_state`,
                     `ent`, `snap_state`, `bound`] mp_tac) >>
     simp[] >> decide_tac) >>
  `elo <= lo` by metis_tac[] >>
  `seed <= lo` by decide_tac >>
  `fmp_locked_floor C' fmp0 raw0 fn snext (lo+z) stk ts (SOME seed)` by
    (PURE_REWRITE_TAC [fmp_locked_floor_def] >>
     Cases_on `stk = []`
     >- (`ts = []` by (Cases_on `ts` >> fs[fmp_saved_rel_def]) >>
         `entry = fn /\ src = s /\ elo = lo` by fs[fmp_entry_snapshot_def] >>
         qpat_x_assum `entry = fn` SUBST_ALL_TAC >>
         qpat_x_assum `src = s` SUBST_ALL_TAC >>
         qpat_x_assum `elo = lo` SUBST_ALL_TAC >>
         `fmp_stage_entry_phase infos' ctx' fn s.vs_current_bb (SUC s.vs_inst_idx) =
             FmpAfterUse` by
           (irule fmp_entry_after_use_suc >> first_assum ACCEPT_TAC) >>
         qexistsl [`fn`, `snext`, `lo+z`, `entry'`, `infos'`, `ctx'`, `er'`] >>
         gvs[fmp_entry_snapshot_def] >> decide_tac) >>
     `fmp_entry_snapshot fn snext (lo+z) stk ts = SOME (entry,src,elo)` by
       (Cases_on `stk` >> Cases_on `ts` >> fs[fmp_saved_rel_def] >>
        rename1 `fmp_entry_snapshot _ _ _ (_::_) (pair::_) = _` >>
        PairCases_on `pair` >> fs[fmp_entry_snapshot_def]) >>
     qexistsl [`entry`, `src`, `elo`, `entry'`, `infos'`, `ctx'`, `er'`] >>
     gvs[]) >>
  qexists `seed` >> simp[]
QED
