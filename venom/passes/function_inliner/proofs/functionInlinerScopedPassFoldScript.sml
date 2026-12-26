Theory functionInlinerScopedPassFold
Ancestors
  functionInlinerScopedBoundary functionInlinerScopedTerminal
  functionInlinerScopedRoom functionInlinerScopedCountDefs
  functionInlinerScopedDecoderTransport functionInlinerPassEntry
  functionInlinerScopedGuard[qualified,ignore_grammar]
  functionInlinerSiteRun functionInlinerSiteInv functionInlinerSitePtr o2FunctionInlinerContract
  o2PtrRow o1PassContract o1PipelineCompose o1DretDesugarContract unitMemInv
  functionInlinerDefs functionInlinerRestoreDiscipline functionInlinerContract
  functionInlinerFirstSplice functionInlinerRemovalShape functionInlinerOrigin
  functionInlinerRemovalAgree
  fcgDefs fcgPostorder fcgCorrectnessProof cfgHelpers ctxLookupAgree
  venomInst relation list pair
  ptrDiscipline unitTransformDefs passSimulationDefs stateEquivProps ctxLookupAgreeHelpers
  functionInlinerSiteGuard functionInlinerSiteGuardedMemory functionInlinerSiteShape
  functionInlinerSiteAccessAllocation functionInlinerSiteReachFrameFmp functionInlinerSiteStep
  decodeStopReach decodeAbortDefs contextRawReachable lowerDloadRequestObservation
  o2PtrRunDriver lowerDloadDefs contextCodegenRel venomExecSemantics ptrDisciplineAgree
  functionInlinerSiteGuardedTaint functionInlinerSiteReachSync
  o1LowerDloadShared o1ContractLowerDloadTaint venomState
  concretizePtrCoverageStaticMemReachability opcodeClass venomMemProps words pred_set
  functionInlinerRound functionInlinerSnapshotGraph functionInlinerSnapshotFoldShape
  functionInlinerSnapshotScan[qualified,ignore_grammar]
  functionInlinerDallocaClone[qualified,ignore_grammar] functionInlinerDallocaFold[qualified,ignore_grammar]
  functionInlinerSiteFitEntry[qualified,ignore_grammar] venomWf[qualified,ignore_grammar]
Overload scoped_room[local] =
  “\vs C. mem_inv
    (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    C vs”

Theorem inliner_o2_stage_inv_from_site:
  inliner_site_inv_at ShapeO2 D C vs ist /\
  inlined_allocas_fit vs C /\
  mem_inv (\ctx fn inst s.
    s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254) C vs ==>
  inliner_stage_inv_at ShapeO2 D C vs
Proof
  strip_tac >>
  `inliner_shape_ok_at ShapeO2 C` by fs[inliner_site_inv_at_def] >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inlined_allocas_fit_dload_headroom >>
  fs[inliner_site_inv_at_def, inliner_stage_inv_at_def, src_inv_of_def,
     inliner_ptr_row_at_def, inliner_code_pred_def] >>
  conj_tac >- (qexists_tac `lo` >> simp[]) >>
  fs[EVERY_MEM, inliner_fn_row_def] >> metis_tac[]
QED

Overload scoped_windows[local] =
  “\C. !f b a m k r.
    MEM f (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    extend_decode_window_ok f b a m k r”

Overload scoped_pointer_row[local] =
  “\P W C. (!nm. W nm SUBSET P nm) /\
    EVERY (inliner_fn_row ShapeO2 P) C.ctx_functions /\
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx C)”

Overload scoped_fixed_site[local] =
  “\P W lo D C vs ist. inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    scoped_pointer_row P W C”

Overload scoped_fixed_stage[local] =
  “\P W D C vs. inliner_stage_inv_at ShapeO2 D C vs /\ scoped_pointer_row P W C”

Overload scoped_context_result[local] =
  “\P W C. !D vs threshold C'.
      C' = function_inliner_ctx threshold C /\
      o1_run_state_ok vs /\ dead_wf D /\
      scoped_fixed_stage P W D C vs /\ inliner_scoped_input_guard C /\
      inliner_o2_input_memory_ok_at F C vs /\ scoped_windows C /\
      inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\ scoped_room vs C' ==>
      ctx_sim D C C' vs vs /\ ?k. inliner_site_inv_at ShapeO2 D C' vs k /\ scoped_pointer_row P W C'”

Overload scoped_pass_result[local] =
  “\P W C. !D vs threshold C'.
    C' = function_inliner_ctx threshold C /\
    o1_run_state_ok vs /\ dead_wf D /\
    scoped_fixed_stage P W D C vs /\
    (inliner_scoped_input_guard C /\ scoped_windows C) /\
    inliner_o2_input_memory_ok_at F C vs /\
    inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C' vs ==>
    ctx_sim D C C' vs vs /\ scoped_fixed_stage P W D C' vs”

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `C' = function_inliner_ctx threshold C` SUBST_ALL_TAC >>
  `scoped_room vs (function_inliner_ctx threshold C)` by
    (fs[mem_inv_raw_reachable] >>
     simp[inl_scoped_headroom_at_def] >>
     rpt gen_tac >> strip_tac >>
     first_x_assum (drule_then strip_assume_tac) >>
     conj_tac >- decide_tac >> metis_tac[]) >>
  `mem_inv (\ctx fn i s. s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254)
     (function_inliner_ctx threshold C) vs` by
    (fs[mem_inv_raw_reachable] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`D`, `vs`, `threshold`,
    `function_inliner_ctx threshold C`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  drule_all_then ACCEPT_TAC inliner_o2_stage_inv_from_site
QED
*)
Theorem inliner_o2_pass_from_scoped_context:
  !P W C.
    scoped_windows C /\ scoped_context_result P W C ==> scoped_pass_result P W C
Proof
  qx_genl_tac [`ptrmap`,`writes`,`C`] >>
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `C' = function_inliner_ctx threshold C` SUBST_ALL_TAC >>
  `scoped_room vs (function_inliner_ctx threshold C)` by
    (fs[mem_inv_raw_reachable] >>
     simp[inl_scoped_headroom_at_def] >>
     rpt gen_tac >> strip_tac >>
     first_x_assum (drule_then strip_assume_tac) >>
     conj_tac >- decide_tac >> metis_tac[]) >>
  `mem_inv (\ctx fn i s. s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254)
     (function_inliner_ctx threshold C) vs` by
    (fs[mem_inv_raw_reachable] >> metis_tac[]) >>
  qpat_x_assum `scoped_context_result ptrmap writes C` (qspecl_then [`D`, `vs`, `threshold`,
    `function_inliner_ctx threshold C`] mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `k` (strip_assume_tac o BETA_RULE))) >>
  asm_rewrite_tac[] >>
  drule_all_then ACCEPT_TAC inliner_o2_stage_inv_from_site
QED

Overload scoped_fits[local] =
  “\vs C. inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\ scoped_room vs C”

Overload scoped_entry[local] =
  “\P W. !D C vs threshold.
    scoped_fixed_stage P W D C vs /\ inliner_scoped_input_guard C /\
    inliner_o2_input_memory_ok_at F C vs ==>
    ?walk ist lo.
      function_inliner_ctx threshold C =
        function_inliner_loop (LENGTH C.ctx_functions) C walk threshold ist /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
      scoped_fixed_site P W lo D C vs ist”

Theorem inliner_scoped_site_inv_full_at:
  inliner_scoped_site_inv_at shape lo D C vs ist /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs ==>
  inliner_site_inv_at shape D C vs ist
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  `vs.vs_allocas = FEMPTY /\ vs.vs_vars = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp`
    by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!stk PG G tn fn i s. frame_reachable F vs C stk PG G tn fn i s ==>
     guarded_frame_reachable vs C stk PG G tn fn i s` by
    metis_tac[frame_reachable_guarded] >>
  `!fn i s. raw_reachable vs C fn i s ==>
     inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    fs[mem_inv_raw_reachable] >>
  `!stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s ==>
    access_ok lo G fn i s /\ taint_ok fn tn i s /\
    (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
    dload_offset_ok C fn i s /\ inl_halt_taint_at D tn i s /\
    (!fuel post. active_inst fn i s /\ i.inst_opcode <> INVOKE /\
      step_inst fuel C i s = OK post ==> inl_effect_request_scope D tn s (OK post))` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     mp_tac (Q.INST [`pending` |-> `inl_restore_interior_at`]
       (SPEC_ALL inl_scoped_checked_reachable_from_fits)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac o BETA_RULE) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `!stk PG G tn fn i s. _ ==> dload_offset_ok _ _ _ _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!stk PG G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s ==>
    ptr_state_ok lo G tn fn i s /\
    (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s)` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[ptr_state_ok_def]) >>
  `ptr_run_ok F lo C vs` by
    (simp[ptr_run_ok_def] >> rpt gen_tac >> disch_tac >>
     `frame_reachable F vs C stk PG G tn fn inst s` by
       metis_tac[frame_reachable_while_unrestricted] >>
     `guarded_frame_reachable vs C stk PG G tn fn inst s` by metis_tac[] >>
     drule_all_then strip_assume_tac inl_guarded_prefix_allocas >>
     simp[] >> Cases_on `decode_stop G tn fn s` >> simp[] >>
     `frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn inst s` by
       (irule inl_reach_strengthen >> goal_assum (drule_at Any) >>
        simp[cut_safe_decode_stop_def]) >>
     `~cut_safe_decode_stop G tn fn s` by fs[cut_safe_decode_stop_def] >>
     metis_tac[]) >>
  `ptr_discipline_of F (inliner_code_pred shape) lo C vs` by
    (simp[ptr_discipline_of_run_ok] >>
     drule_then (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS))
       inliner_ptr_row_at_code_pred >>
     qexists_tac `pol` >> first_assum ACCEPT_TAC) >>
  `inliner_uncut_rfp_checked lo C vs` by
    (simp[inliner_uncut_rfp_checked_def] >> metis_tac[]) >>
  `!fn i s. raw_reachable vs C fn i s ==>
      raw_mem_ok C fn i s /\ dload_offset_ok C fn i s /\
      (inst_mem_below_frontiers i s \/ in_revert_forward fn s \/ cut_safe_decode_read_at fn i s)` by
    (rpt gen_tac >> disch_tac >> drule ptr_raw_reachable_frame >> strip_tac >>
     `guarded_frame_reachable vs C stk PG G tn fn i s` by metis_tac[] >>
     drule_then strip_assume_tac guarded_frame_reachable_members >>
     Q.SUBGOAL_THEN
       `inst_mem_below_frontiers i s \/ in_revert_forward fn s \/ cut_safe_decode_read_at fn i s`
       assume_tac
     >- (drule frame_reachable_until_decode >> strip_tac
        >- (`frame_reachable_while F (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
               vs C stk PG G tn fn i s` by
              (irule inl_reach_strengthen >> goal_assum (drule_at Any) >>
               simp[cut_safe_decode_stop_def]) >>
            Cases_on `cut_safe_decode_stop G tn fn s`
            >- (drule_all guarded_decode_stop_memory >> metis_tac[]) >>
            `access_ok lo G fn i s` by
              (qpat_assum `!stk PG G tn fn i s. frame_reachable_while F _ vs C stk PG G tn fn i s /\
                 _ ==> ptr_state_ok lo G tn fn i s /\ _` drule_all >>
               simp[ptr_state_ok_def]) >>
            qpat_assum `EVERY inl_restore_discipline _`
              (assume_tac o SIMP_RULE bool_ss [functionInlinerContractTheory.reachable_ctx_def,
                fcgReachableContextTheory.reachable_ctx_def]) >>
            drule_all (SIMP_RULE bool_ss [functionInlinerContractTheory.reachable_ctx_def,
              fcgReachableContextTheory.reachable_ctx_def]
              guarded_site_frame_restore_memory_at) >> metis_tac[]) >>
        metis_tac[inl_decode_tail_no_memory]) >>
     `dload_offset_ok C fn i s` by
       (Cases_on `MEM i.inst_opcode [DLOAD; DLOADBYTES]` >-
          (drule inliner_nonwindow_checked_reach >>
           impl_tac >- gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >>
           qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _ /\ _ /\
               dload_offset_ok _ _ _ _ /\ _`
             (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
           simp[]) >>
        fs[dload_offset_ok_def, MEM]) >>
     `dalloca_no_wrap i s` by
       (qpat_assum `inlined_dallocas_fit vs C`
          (drule_then ACCEPT_TAC o REWRITE_RULE [inlined_dallocas_fit_def])) >>
     drule_all_then strip_assume_tac inl_guarded_prefix_fmp >>
     `s.vs_alloca_next < dimword (:256)` by
       (drule inl_guarded_prefix_cache >> disch_then (qspec_then `lo` mp_tac) >>
        simp[inl_guarded_cache_def]) >>
     simp[raw_mem_ok_def, inst_mem_ok_in_fn_def] >>
     fs[in_revert_forward_def, cut_safe_decode_read_at_def] >> metis_tac[]) >>
  `taint_within F D C vs` by
    (PURE_REWRITE_TAC [taint_within_def] >> conj_tac
     >- (qx_genl_tac [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fuel`,`post`] >>
         disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
         drule_all_then assume_tac ld_request_growth_external >>
         drule inliner_nonwindow_checked_reach >>
         impl_tac >- gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >>
         qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _ /\ _ /\
             dload_offset_ok _ _ _ _ /\ _`
           (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qspecl_then [`fuel`,`post`] mp_tac o last o CONJUNCTS) >>
         simp[inl_effect_request_scope_def]) >>
     qx_genl_tac [`t`,`tt`,`Rt`] >> PURE_REWRITE_TAC [final_taint_def] >>
     disch_then (qx_choosel_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`,`fuel`]
       (MAP_EVERY assume_tac o CONJUNCTS)) >>
     `step_inst_base i s = Halt t` by
       (qpat_assum `step_inst fuel C i s = Halt t` mp_tac >>
        qpat_assum `i.inst_opcode <> INVOKE` (fn th =>
          PURE_REWRITE_TAC [MATCH_MP (SPEC_ALL step_inst_non_invoke) th]) >> simp[]) >>
     drule_then assume_tac step_inst_halt_opcodes >>
     drule inliner_nonwindow_checked_reach >>
     impl_tac >- gvs[MEM, pure_decode_opcode_def, operand_only_opcode_def] >> strip_tac >>
     qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _ /\ _ /\
         dload_offset_ok _ _ _ _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspec_then `t` mp_tac o PURE_REWRITE_RULE [inl_halt_taint_at_def, LET_THM]
       o (fn th => List.nth (CONJUNCTS th, 4))) >>
     BETA_TAC >> asm_rewrite_tac[]) >>
  qpat_assum `scoped_room vs C`
    (assume_tac o CONJUNCT1 o REWRITE_RULE [mem_inv_raw_reachable]) >>
  simp[inliner_site_inv_at_def, mem_inv_raw_reachable,
       functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def] >>
  conj_tac >- (qexists_tac `lo` >> simp[] >> metis_tac[]) >>
  fs[functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]
QED

Overload scoped_output_site_inv[local] =
  “\P W. !lo D C vs ist. scoped_fixed_site P W lo D C vs ist /\
    o1_run_state_ok vs /\ scoped_fits vs C ==>
    inliner_site_inv_at ShapeO2 D C vs ist /\ scoped_pointer_row P W C”

Overload scoped_loop[local] =
  “\P W. !n C walk threshold ist C' lo D vs.
    function_inliner_loop n C walk threshold ist = C' /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\
    scoped_fixed_site P W lo D C vs ist /\ scoped_windows C ==>
    (?k. scoped_fixed_site P W lo D C' vs k) /\
    (scoped_fits vs C' ==> scoped_fits vs C /\ ctx_sim D C C' vs vs)”

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `!D C vs threshold. _ ==> ?walk ist lo. _`
    (qspecl_then [`D`,`C`,`vs`,`threshold`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qx_choosel_then [`walk`,`ist`,`lo`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!n C walk threshold ist C' lo D vs. _ ==> _`
    (qspecl_then [`LENGTH C.ctx_functions`,`C`,`walk`,`threshold`,`ist`,
                  `C'`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `k` assume_tac) assume_tac) >>
  `inliner_shape_ok_at ShapeO2 C'` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inlined_allocas_fit_frames_fit >>
  `scoped_fits vs C'` by (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- metis_tac[] >>
  qexists_tac `k` >>
  qpat_x_assum `!lo D C vs ist. _ ==> inliner_site_inv_at _ _ _ _ _`
    (qspecl_then [`lo`,`D`,`C'`,`vs`,`k`] mp_tac) >>
  asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_context_from_scoped_loop:
  !P W C.
    scoped_entry P W /\ scoped_windows C /\ scoped_loop P W /\ scoped_output_site_inv P W ==>
    scoped_context_result P W C
Proof
  qx_genl_tac [`ptrmap`,`writes`,`C`] >>
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `!D C vs threshold. _ ==> ?walk ist lo. _`
    (qspecl_then [`D`,`C`,`vs`,`threshold`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qx_choosel_then [`walk`,`ist`,`lo`]
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!n C walk threshold ist C' lo D vs. _ ==> _`
    (qspecl_then [`LENGTH C.ctx_functions`,`C`,`walk`,`threshold`,`ist`,
                  `C'`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (CONJUNCTS_THEN2 (qx_choose_then `k` (strip_assume_tac o BETA_RULE)) assume_tac) >>
  `inliner_shape_ok_at ShapeO2 C'` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  drule_all_then assume_tac inlined_allocas_fit_frames_fit >>
  `scoped_fits vs C'` by (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- metis_tac[] >>
  qexists_tac `k` >>
  qpat_x_assum `!lo D C vs ist. _ ==> inliner_site_inv_at _ _ _ _ _ /\ _`
    (qspecl_then [`lo`,`D`,`C'`,`vs`,`k`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `C' = _` SUBST_ALL_TAC >>
  qpat_assum `function_inliner_ctx _ _ = function_inliner_loop _ _ _ _ _`
    (PURE_ONCE_REWRITE_TAC o single o GSYM) >> asm_rewrite_tac[]
QED

Overload scoped_round[local] =
  “\P W. !C walk threshold ist C' walk' ist' lo D vs.
    function_inliner_round C walk threshold ist = SOME (C',walk',ist') /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) walk /\
    o1_run_state_ok vs /\ dead_wf D /\
    scoped_fixed_site P W lo D C vs ist /\ scoped_windows C ==>
    EVERY (\nm. fcg_is_reachable (fcg_analyze C') nm) walk' /\
    scoped_fixed_site P W lo D C' vs ist' /\
    (scoped_fits vs C' ==> scoped_fits vs C /\ ctx_sim D C C' vs vs)”

Triviality scoped_loop_refl:
  inliner_scoped_site_inv_at ShapeO2 lo D C vs ist ==>
  (?k. inliner_scoped_site_inv_at ShapeO2 lo D C vs k) /\
  ctx_sim D C C vs vs
Proof
  strip_tac >> conj_tac >- metis_tac[] >>
  simp[ctx_sim_def] >> rpt strip_tac >>
  qexists_tac `fuel` >>
  irule unit_result_rel_dead_result_rel >>
  `inliner_shape_ok_at ShapeO2 C` by fs[inliner_scoped_site_inv_at_def] >>
  `(?post. run_context fuel C vs = Halt post) \/
   (?tag post. run_context fuel C vs = Abort tag post)` by
    metis_tac[inl_context_result_cases_at] >>
  gvs[unit_result_rel_def, observable_equiv_refl]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_tac >> Induct
  >- (simp_tac bool_ss [CONJUNCT1 function_inliner_loop_def] >>
      rpt gen_tac >> strip_tac >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) scoped_loop_refl >> asm_rewrite_tac[]) >>
  rpt gen_tac >>
  Cases_on `function_inliner_round C walk threshold ist`
  >- (qpat_assum `function_inliner_round _ _ _ _ = NONE`
        (fn th => simp_tac bool_ss [Once function_inliner_loop_def, th,
                                   optionTheory.option_case_def]) >>
      strip_tac >> qpat_x_assum `C = C'` (SUBST_ALL_TAC o SYM) >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) scoped_loop_refl >>
      asm_rewrite_tac[]) >>
  PairCases_on `x` >>
  rename1 `function_inliner_round C walk threshold ist = SOME (A,next,j)` >>
  qpat_assum `function_inliner_round _ _ _ _ = SOME _`
    (fn th => simp_tac bool_ss [Once function_inliner_loop_def, th,
             optionTheory.option_case_def, pairTheory.pair_case_thm]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!C walk threshold ist C' walk' ist' lo D vs. _ ==> _`
    (qspecl_then [`C`,`walk`,`threshold`,`ist`,`A`,`next`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `scoped_windows A` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`,`C'` |-> `A`,`walk'` |-> `next`,
                     `ist'` |-> `j`] (SPEC_ALL inl_scoped_round_decode_windows_at)) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `!C walk threshold ist C' lo D vs. _ ==> _`
    (qspecl_then [`A`,`next`,`threshold`,`j`,`C'`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  `scoped_fits vs A /\ ctx_sim D A C' vs vs` by metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C A vs vs` by metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED
*)
Theorem inliner_o2_loop_from_scoped_round:
  !P W.
    scoped_round P W ==> scoped_loop P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_tac >> Induct
  >- (simp_tac bool_ss [CONJUNCT1 function_inliner_loop_def] >>
      rpt gen_tac >> strip_tac >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) scoped_loop_refl >> asm_rewrite_tac[]) >>
  rpt gen_tac >>
  Cases_on `function_inliner_round C walk threshold ist`
  >- (qpat_assum `function_inliner_round _ _ _ _ = NONE`
        (fn th => simp_tac bool_ss [Once function_inliner_loop_def, th,
                                   optionTheory.option_case_def]) >>
      strip_tac >> qpat_x_assum `C = C'` (SUBST_ALL_TAC o SYM) >>
      drule_then (CONJUNCTS_THEN2 assume_tac assume_tac) scoped_loop_refl >>
      asm_rewrite_tac[]) >>
  PairCases_on `x` >>
  rename1 `function_inliner_round C walk threshold ist = SOME (A,next,j)` >>
  qpat_assum `function_inliner_round _ _ _ _ = SOME _`
    (fn th => simp_tac bool_ss [Once function_inliner_loop_def, th,
             optionTheory.option_case_def, pairTheory.pair_case_thm]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!C walk threshold ist C' walk' ist' lo D vs. _ ==> _`
    (qspecl_then [`C`,`walk`,`threshold`,`ist`,`A`,`next`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `scoped_windows A` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`,`C'` |-> `A`,`walk'` |-> `next`,
                     `ist'` |-> `j`] (SPEC_ALL inl_scoped_round_decode_windows_at)) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `!C walk threshold ist C' lo D vs. _ ==> _`
    (qspecl_then [`A`,`next`,`threshold`,`j`,`C'`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  conj_tac >-
    (qpat_x_assum `?k. _` (qx_choose_then `k` (strip_assume_tac o BETA_RULE)) >>
     qexists_tac `k` >> asm_rewrite_tac[]) >>
  disch_tac >>
  `scoped_fits vs A /\ ctx_sim D A C' vs vs` by metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C A vs vs` by metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED

Overload scoped_candidate[local] =
  “\P W. !C callee ist A j lo D vs.
    o1_run_state_ok vs /\ dead_wf D /\
    scoped_fixed_site P W lo D C vs ist /\ scoped_windows C /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    C.ctx_entry <> SOME callee.fn_name /\
    inline_candidate C (fcg_analyze C) callee ist = (A,j) ==>
    scoped_fixed_site P W lo D A vs j /\
    ~fcg_is_reachable (fcg_analyze A) callee.fn_name /\
    (ctx_has_dalloca A ==> ctx_has_dalloca (remove_function callee.fn_name A)) /\
    (!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze C) nm <=> fcg_is_reachable (fcg_analyze A) nm)) /\
    (scoped_fits vs A ==> scoped_fits vs C /\ ctx_sim D C A vs vs)”

Overload scoped_removal[local] =
  “\P W. !A name lo D vs j.
    scoped_fixed_site P W lo D A vs j /\
    ~fcg_is_reachable (fcg_analyze A) name /\
    (ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A)) ==>
    scoped_fixed_site P W lo D (remove_function name A) vs j /\
    (!fuel. run_context fuel (remove_function name A) vs = run_context fuel A vs) /\
    (scoped_fits vs (remove_function name A) ==> scoped_fits vs A)”

Triviality select_inline_candidate_not_entry_at:
  select_inline_candidate C (fcg_analyze C) threshold walk = SOME name /\
  inliner_shape_ok_at shape C ==> C.ctx_entry <> SOME name
Proof
  strip_tac >> drule select_inline_candidate_snapshot >> strip_tac >>
  `?i. MEM i (fcg_get_call_sites (fcg_analyze C) name)` by
    (Cases_on `fcg_get_call_sites (fcg_analyze C) name` >> gvs[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  drule_all fcgAnalysisPropsTheory.fcg_analyze_call_sites_sound >> strip_tac >>
  `MEM func (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (simp[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  metis_tac[inliner_reachable_invoke_not_entry_at,
            functionInlinerContractTheory.reachable_ctx_def,
            fcgReachableContextTheory.reachable_ctx_def]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `function_inliner_round _ _ _ _ = SOME _` mp_tac >>
  simp_tac bool_ss [function_inliner_round_def, LET_THM] >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  simp_tac (srw_ss()) [] >>
  rename1 `select_inline_candidate C _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> simp_tac (srw_ss()) [] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >>
  rename1 `inline_candidate C _ _ _ = (A,j)` >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  `callee.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (simp[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER] >>
     drule select_inline_candidate_snapshot >>
     fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  `inliner_shape_ok_at ShapeO2 C` by
    (qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D C vs ist`
       (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def])) >>
  `C.ctx_entry <> SOME callee.fn_name` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`] (SPEC_ALL select_inline_candidate_not_entry_at)) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `scoped_candidate`
    (qspecl_then [`C`,`callee`,`ist`,`A`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_removal` (qspecl_then [`A`,`name`,`lo`,`D`,`vs`,`j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok_at ShapeO2 A` by
    (qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D A vs j`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [inliner_scoped_site_inv_at_def])) >>
  `ctx_wf A` by drule_then ACCEPT_TAC functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  qpat_x_assum `remove_function name A = C'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `FILTER _ walk = walk'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `j = ist'` (SUBST_ALL_TAC o SYM) >>
  rpt conj_tac
  >- (simp[EVERY_MEM, MEM_FILTER] >>
      rpt strip_tac >>
      `fcg_is_reachable (fcg_analyze A) nm` by
        (qpat_assum `EVERY _ walk` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         metis_tac[]) >>
      metis_tac[remove_function_reachable_names])
  >- first_assum ACCEPT_TAC >>
  disch_tac >>
  `scoped_fits vs A` by metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C A vs vs` by metis_tac[] >>
  conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `ctx_sim D C A vs vs` mp_tac >>
  rewrite_tac[ctx_sim_def] >>
  asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_round_from_candidate_removal:
  !P W.
    scoped_candidate P W /\ scoped_removal P W ==> scoped_round P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `function_inliner_round _ _ _ _ = SOME _` mp_tac >>
  simp_tac bool_ss [function_inliner_round_def, LET_THM] >>
  Cases_on `select_inline_candidate C (fcg_analyze C) threshold walk` >>
  simp_tac (srw_ss()) [] >>
  rename1 `select_inline_candidate C _ _ _ = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >> simp_tac (srw_ss()) [] >>
  rename1 `lookup_function name C.ctx_functions = SOME callee` >>
  Cases_on `inline_candidate C (fcg_analyze C) callee ist` >>
  rename1 `inline_candidate C _ _ _ = (A,j)` >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  `callee.fn_name = name` by metis_tac[lookup_function_selected_name] >>
  `MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (PURE_REWRITE_TAC [functionInlinerContractTheory.reachable_ctx_def] >>
     simp_tac (srw_ss()) [MEM_FILTER] >>
     drule select_inline_candidate_snapshot >>
     fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  `inliner_shape_ok_at ShapeO2 C` by
    (qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D C vs ist`
       (ACCEPT_TAC o CONJUNCT1 o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def])) >>
  `C.ctx_entry <> SOME callee.fn_name` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`] (SPEC_ALL select_inline_candidate_not_entry_at)) >>
     asm_rewrite_tac[]) >>
  qpat_x_assum `scoped_candidate ptrmap writes`
    (qspecl_then [`C`,`callee`,`ist`,`A`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_removal ptrmap writes` (qspecl_then [`A`,`name`,`lo`,`D`,`vs`,`j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> metis_tac[]) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok_at ShapeO2 A` by
    (qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D A vs j`
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [inliner_scoped_site_inv_at_def])) >>
  `ctx_wf A` by drule_then ACCEPT_TAC functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  qpat_x_assum `remove_function name A = C'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `FILTER _ walk = walk'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `j = ist'` (SUBST_ALL_TAC o SYM) >>
  rpt conj_tac >> asm_rewrite_tac[]
  >- (simp[EVERY_MEM, MEM_FILTER] >>
      rpt strip_tac >>
      `fcg_is_reachable (fcg_analyze A) nm` by
        (qpat_assum `EVERY _ walk` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         metis_tac[]) >>
      metis_tac[remove_function_reachable_names]) >>
  disch_tac >>
  `scoped_fits vs A` by metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C A vs vs` by metis_tac[] >>
  conj_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `ctx_sim D C A vs vs` mp_tac >>
  rewrite_tac[ctx_sim_def] >>
  asm_rewrite_tac[]
QED

Theorem inliner_o2_splice_ctx_sim:
  scoped_windows C /\ inl_site_layout C C' id ist ist' site /\
  inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
  ctx_wf C' /\ fmp_free_ctx C' /\ dead_wf D /\ o1_run_state_ok vs /\
  scoped_fits vs C' ==>
  ctx_sim D C C' vs vs
Proof
  strip_tac >> rewrite_tac[ctx_sim_def] >> rpt strip_tac >>
  `inl_target_result D C' vs (run_context fuel C vs)` by
    (mp_tac (Q.INST [`shape` |-> `ShapeO2`, `r` |-> `run_context fuel C vs`]
       (SPEC_ALL inl_scoped_splice_result_at)) >> fs[]) >>
  fs[inl_target_result_def] >> metis_tac[]
QED

Triviality inliner_o2_reachable_edge:
  ctx_wf C /\ inliner_shape_ok_at ShapeO2 C /\
  fcg_is_reachable (fcg_analyze C) caller /\
  fcg_callee_edge (fcg_analyze C) caller callee ==>
  fcg_is_reachable (fcg_analyze C) callee
Proof
  strip_tac >>
  `fn_directly_calls C caller callee` by
    (irule fcg_analyze_callees_sound_proof >>
     fs[fcg_callee_edge_def, fmap_lookup_list_fcg_callees] >> metis_tac[]) >>
  fs[fn_directly_calls_def] >>
  `MEM func (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (simp[reachable_ctx_def, MEM_FILTER] >>
     metis_tac[lookup_function_MEM, lookup_function_selected_name]) >>
  drule_all_then strip_assume_tac inliner_root_invoke_at >>
  gvs[reachable_ctx_def, MEM_FILTER]
QED

Triviality inliner_o2_entry_walk_reachable:
  inliner_shape_ok_at ShapeO2 C /\ C.ctx_entry = SOME entry ==>
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm)
    (build_call_walk (fcg_analyze C) entry)
Proof
  strip_tac >> drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  simp[EVERY_MEM, build_call_walk_eq_fcg_postorder, fcg_postorder_def] >>
  `!nm. RTC (fcg_callee_edge (fcg_analyze C)) entry nm ==>
        fcg_is_reachable (fcg_analyze C) nm` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> conj_tac
     >- simp[fcg_analyze_entry_reachable] >>
     metis_tac[inliner_o2_reachable_edge]) >>
  rpt strip_tac >> drule dfs_post_walk_sound_thm >>
  rewrite_tac[GSYM fcg_callee_edge_def, ETA_AX] >> simp[]
QED

Overload initial_inline_state[local] =
  “\C. <| is_inline_count := 0; is_label_counter := 0;
    is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
      (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |>”

Overload scoped_entry_seed[local] =
  “!D C vs.
      inliner_stage_inv_at ShapeO2 D C vs /\ inliner_scoped_input_guard C /\
      inliner_o2_input_memory_ok_at F C vs ==>
      inliner_site_inv_at ShapeO2 D C vs (initial_inline_state C)”

Theorem inliner_o2_scoped_entry_seed:
  scoped_entry_seed
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok_at ShapeO2 C` by fs[inliner_stage_inv_at_def] >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions_at >>
  `EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
     (functionInlinerContract$reachable_ctx C).ctx_functions` by
    (qpat_assum `inliner_scoped_input_guard C` mp_tac >>
     simp_tac (srw_ss())
       [functionInlinerScopedGuardTheory.inliner_scoped_input_guard_def, fn_labels_def, EVERY_MAP,
       cfgTransformPropsTheory.fn_all_vars_in, cfgTransformPropsTheory.inst_vars_in_operands,
       EVERY_MEM, MEM_MAP, Excl "isPREFIX", Excl "isPREFIX_def"] >>
     metis_tac[]) >>
  qpat_x_assum `inliner_o2_input_memory_ok_at F C vs`
    (CONJUNCTS_THEN2
       (qx_choose_then `input_lo` (MAP_EVERY assume_tac o CONJUNCTS)) assume_tac o
     PURE_REWRITE_RULE [inliner_o2_input_memory_ok_at_def]) >>
  qpat_x_assum `inliner_stage_inv_at ShapeO2 D C vs`
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
       (qx_choosel_then [`ptrmap`,`wmap`] (MAP_EVERY assume_tac o CONJUNCTS))) o
     PURE_REWRITE_RULE [inliner_stage_inv_at_def]) >>
  fs[src_inv_of_def, functionInlinerScopedGuardTheory.inliner_scoped_input_guard_def] >>
  `!lo. inliner_uncut_rfp_checked lo C vs` by
    (rw[inliner_uncut_rfp_checked_def] >>
     `MEM fn (functionInlinerContract$reachable_ctx C).ctx_functions` by
       (drule_then assume_tac frame_reachable_while_unrestricted >>
        drule_all_then ACCEPT_TAC frame_reachable_inliner_ctx) >>
     gvs[rfp_cut_safe_at_def] >>
     metis_tac[selected_block_mem]) >>
  `EVERY inl_restore_discipline (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx C).ctx_functions` by fs[EVERY_MEM] >>
  simp[inliner_site_inv_at_def, inliner_code_pred_def, inliner_ptr_row_at_def,
    inliner_fn_row_def, inliner_site_fresh_def, functionInlinerWfTheory.inliner_initial_id_bound] >>
  conj_tac
  >- (qexists_tac `input_lo` >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`ptrmap`,`wmap`] >> fs[EVERY_MEM, inliner_fn_row_def]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_tac >> rpt gen_tac >> strip_tac >>
  `inliner_site_inv_at ShapeO2 D C vs (initial_inline_state C)` by
    (first_x_assum (qspecl_then [`D`,`C`,`vs`] mp_tac) >> asm_rewrite_tac[]) >>
  drule_then (qx_choose_then `lo` assume_tac) inliner_site_inv_scoped_at >>
  qexistsl_tac [
    `case C.ctx_entry of NONE => [] | SOME entry => build_call_walk (fcg_analyze C) entry`,
    `initial_inline_state C`, `lo`] >>
  simp_tac bool_ss [function_inliner_ctx_def, LET_THM] >>
  conj_tac >- (Cases_on `C.ctx_entry` >> simp[] >>
    `inliner_shape_ok_at ShapeO2 C` by fs[inliner_stage_inv_at_def] >>
    drule_all_then ACCEPT_TAC inliner_o2_entry_walk_reachable) >>
  first_assum ACCEPT_TAC
QED
*)
Theorem inliner_o2_entry_from_seed:
  !P W.
    scoped_entry_seed ==> scoped_entry P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  `inliner_site_inv_at ShapeO2 D C vs (initial_inline_state C)` by
    (first_x_assum (qspecl_then [`D`,`C`,`vs`] mp_tac) >> asm_rewrite_tac[]) >>
  drule_then (qx_choose_then `lo` assume_tac) inliner_site_inv_scoped_at >>
  qexistsl_tac [
    `case C.ctx_entry of NONE => [] | SOME entry => build_call_walk (fcg_analyze C) entry`,
    `initial_inline_state C`, `lo`] >>
  simp_tac bool_ss [function_inliner_ctx_def, LET_THM] >>
  conj_tac >- (Cases_on `C.ctx_entry` >> simp[] >>
    `inliner_shape_ok_at ShapeO2 C` by fs[inliner_stage_inv_at_def] >>
    drule_all_then ACCEPT_TAC inliner_o2_entry_walk_reachable) >>
  asm_rewrite_tac[]
QED

Overload scoped_layout[local] =
  “!C reach callee id ist fns j.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach ==>
    (fns = C.ctx_functions /\ j = ist) \/
    ?site. site.site_callee = callee /\
      inl_site_layout C (C with ctx_functions := fns) id ist j site”

Theorem inliner_o2_scoped_layout:
  scoped_layout
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions_at >>
  drule_all_then ACCEPT_TAC inl_site_layout_from_context_functions
QED

Overload scoped_site_invariant[local] =
  “\P W. !C reach callee id ist fns j lo D vs.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ scoped_fixed_site P W lo D C vs ist /\
    scoped_windows C ==>
    scoped_fixed_site P W lo D (C with ctx_functions := fns) vs j”

Triviality scoped_site_request_scope_at:
  scoped_windows C /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' /\
  i.inst_opcode <> INVOKE /\ step_inst fuel C' i s = OK t ==>
  inl_effect_request_scope D tn s (OK t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp[inl_effect_request_scope_def] >> disch_tac >>
  mp_tac (SPEC_ALL inl_scoped_site_checked_request_at) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`src`,`st`,`post`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_effect_request_scope D st src (OK post)`
    (mp_tac o SIMP_RULE bool_ss [inl_effect_request_scope_def, exec_result_11]) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `src`, `t` |-> `s`, `tn` |-> `st`, `tt` |-> `tn`]
    (SPEC_ALL guarded_shared_storage_taint)) >>
  asm_rewrite_tac[]
QED

Triviality scoped_site_halt_taint_at:
  scoped_windows C /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  ctx_wf C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  inl_halt_taint_at D tn i s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  PURE_REWRITE_TAC [inl_halt_taint_at_def, LET_THM] >> BETA_TAC >>
  qx_gen_tac `t` >> disch_tac >>
  `i.inst_opcode <> INVOKE` by
    (drule opcodeClassTheory.step_inst_base_halt_opcodes >> simp[MEM] >> strip_tac >> gvs[]) >>
  `step_inst 0 C' i s = Halt t` by
    (drule step_inst_non_invoke >> disch_then (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`fuel` |-> `0`] (SPEC_ALL inl_scoped_site_checked_final_at)) >>
  BETA_TAC >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`sh`,`st`,`R`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_reach_shared_taint _ _`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inl_reach_shared_taint_def]) >>
  mp_tac (Q.INST [`s` |-> `sh`,`tn` |-> `st`,`tt` |-> `step_taint i s t tn`]
    (SPEC_ALL guarded_shared_storage_taint)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> asm_rewrite_tac[] >> conj_tac
  >- (drule_all ld_shared_immutables_observe >> strip_tac >>
      irule dead_imm_taint_transport >> goal_assum drule >> metis_tac[]) >>
  irule dead_ret_taint_transport >> goal_assum drule >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem inl_scoped_site_ordinary_at:
  scoped_windows C /\
  inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
  inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
  ~cut_safe_decode_stop G tn fn s /\
  inl_site_layout C C' id ist ist' site /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  inliner_shape_ok_at shape C' /\ o1_run_state_ok vs /\ dead_wf D /\ fmp_free_ctx C' ==>
  (~in_revert_forward fn s ==> access_ok lo G fn i s) /\ taint_ok fn tn i s /\
  dload_offset_ok C' fn i s /\ inl_halt_taint_at D tn i s /\
  (!fuel post. active_inst fn i s /\ i.inst_opcode <> INVOKE /\
    step_inst fuel C' i s = OK post ==> inl_effect_request_scope D tn s (OK post))
Proof
  BETA_TAC >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `ctx_wf C'` by drule_then ACCEPT_TAC functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  mp_tac (SPEC_ALL inl_scoped_site_prefix_state_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (qspec_then `fn` assume_tac)) >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- metis_tac[]
  >- (mp_tac (SPEC_ALL inl_scoped_site_checked_dload_at) >> asm_rewrite_tac[])
  >- (mp_tac (BETA_RULE (SPEC_ALL scoped_site_halt_taint_at)) >> asm_rewrite_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`t` |-> `post`] (SPEC_ALL scoped_site_request_scope_at))) >>
  asm_rewrite_tac[]
QED

Theorem inline_at_site_shape_ok_at:
  inline_at_site reach callee site_id C.ctx_functions ist = (fns,ist') /\
  MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (functionInlinerContract$reachable_ctx C).ctx_functions /\
  EVERY (\fn. inliner_code_pred shape P fn /\ (shape = ShapeO2 ==> ptr_defs_ok P fn)) fns ==>
  inliner_shape_ok_at shape (C with ctx_functions := fns) /\
  inliner_site_fresh (C with ctx_functions := fns) ist' /\
  EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
    (functionInlinerContract$reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  strip_tac >> Cases_on `shape`
  >- (mp_tac (SPEC_ALL inline_at_site_shape_ok) >>
      fs[inliner_code_pred_def, EVERY_MEM, functionInlinerContractTheory.reachable_ctx_def,
         fcgReachableContextTheory.reachable_ctx_def]) >>
  `EVERY (\fn. ptr_defs_ok P fn /\ phi_ptr_ok P fn) fns` by
    fs[inliner_code_pred_def, EVERY_MEM, o2_ptr_ok_def] >>
  mp_tac (SPEC_ALL inline_at_site_o2_shape_ok) >>
  fs[functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]
QED

(* The selected splice's unchecked shape and checked-point obligations. *)
Theorem inl_scoped_site_close_at:
  !C C' reach id ist j site lo D vs.
    inline_at_site reach site.site_callee id C.ctx_functions ist = (C'.ctx_functions,j) /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    C' = C with ctx_functions := C'.ctx_functions /\
    inl_site_layout C C' id ist j site /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    scoped_windows C /\ fmp_free_ctx C' /\ inliner_ptr_row_at ShapeO2 C' ==>
    inliner_shape_ok_at ShapeO2 C' /\ inliner_site_fresh C' j /\
    EVERY inl_restore_discipline (functionInlinerContract$reachable_ctx C').ctx_functions /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx C').ctx_functions /\
    !stk PG G tn fn i s.
      inl_scoped_checked_reachable inl_restore_interior_at vs C' stk PG G tn fn i s /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) C' fn i s /\
      ~cut_safe_decode_stop G tn fn s ==>
      access_ok lo G fn i s /\ taint_ok fn tn i s /\
      (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s) /\
      dload_offset_ok C' fn i s /\ inl_halt_taint_at D tn i s /\
      (!fuel post. active_inst fn i s /\ i.inst_opcode <> INVOKE /\
        step_inst fuel C' i s = OK post ==> inl_effect_request_scope D tn s (OK post))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  qpat_x_assum `scoped_layout`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`] mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN2 (MAP_EVERY assume_tac o CONJUNCTS)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- gvs[] >>
  qpat_assum `inliner_ptr_row_at ShapeO2 C`
    (qx_choosel_then [`ptrmap`,`wmap`] (MAP_EVERY assume_tac o CONJUNCTS) o
     PURE_REWRITE_RULE [inliner_ptr_row_at_def]) >>
  `EVERY (\fn. fn_defs_reach_uses fn /\ o2_ptr_ok ptrmap fn /\
    o2_ptr_ok ptrmap (reachable_fn fn) /\ ptr_defs_ok ptrmap fn /\
    ptr_defs_ok ptrmap (reachable_fn fn)) C.ctx_functions` by
    fs[EVERY_MEM, inliner_fn_row_def] >>
  drule_at (Pat `inline_at_site _ _ _ _ _ = _`)
    (Q.SPECL [`ptrmap`,`wmap`] inline_at_site_o2_ptr_clauses) >>
  disch_then (qspecl_then [`wmap`,`ptrmap`] mp_tac) >>
  simp_tac bool_ss [inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def,
                   fcgReachableContextTheory.reachable_ctx_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [inliner_fn_row_def,
     functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `C'.ctx_functions = fns /\ C'.ctx_global_reserved = C.ctx_global_reserved` by simp[Abbr `C'`] >>
  `inliner_ptr_row_at ShapeO2 C'` by
    (simp_tac bool_ss [inliner_ptr_row_at_def, inliner_fn_row_def,
       functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def] >>
     qexistsl_tac [`ptrmap`,`wmap`] >> fs[EVERY_MEM, inliner_fn_row_def]) >>
  `EVERY (\fn. fn.fn_eom = NONE) fns` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all inline_at_site_function_origin >> strip_tac
     >- fs[EVERY_MEM] >>
     drule inline_one_site_fmp_metadata >> fs[EVERY_MEM]) >>
  mp_tac (Q.SPECL [`C`,`C'`,`reach`,`id`,`ist`,`j`,`site`,`lo`,`D`,`vs`]
    inl_scoped_site_close_at) >>
  BETA_TAC >> impl_tac >-
    fs[Abbr `C'`, functionInlinerContractTheory.reachable_ctx_def,
       fcgReachableContextTheory.reachable_ctx_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp_tac bool_ss [inliner_scoped_site_inv_at_def, fixed_region_reserved_def,
    functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [fixed_region_reserved_def,
    functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  asm_rewrite_tac[] >> conj_tac >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_scoped_site_invariant_from_layout:
  !P W.
    scoped_layout ==> scoped_site_invariant P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >> disch_tac >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  qpat_x_assum `scoped_layout`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`] mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (DISJ_CASES_THEN2 (MAP_EVERY assume_tac o CONJUNCTS)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- gvs[] >>
  drule_at (Pat `inline_at_site _ _ _ _ _ = _`)
    (Q.SPECL [`ptrmap`,`writes`] inline_at_site_o2_ptr_clauses) >>
  disch_then (qspecl_then [`writes`,`ptrmap`] mp_tac) >>
  simp_tac bool_ss [inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def,
                   fcgReachableContextTheory.reachable_ctx_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [inliner_fn_row_def,
     functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  impl_tac >- fs[EVERY_MEM, inliner_fn_row_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `C'.ctx_functions = fns /\ C'.ctx_global_reserved = C.ctx_global_reserved` by simp[Abbr `C'`] >>
  `scoped_pointer_row ptrmap writes C'` by
    fs[EVERY_MEM, inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def] >>
  `inliner_ptr_row_at ShapeO2 C'` by
    (rewrite_tac[inliner_ptr_row_at_def, functionInlinerContractTheory.reachable_ctx_def,
                 fcgReachableContextTheory.reachable_ctx_def] >>
     qexistsl_tac [`ptrmap`,`writes`] >>
     fs[EVERY_MEM, inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def]) >>
  `EVERY (\fn. fn.fn_eom = NONE) fns` by
    (simp[EVERY_MEM] >> rpt strip_tac >>
     drule_all inline_at_site_function_origin >> strip_tac
     >- fs[EVERY_MEM] >>
     drule inline_one_site_fmp_metadata >> fs[EVERY_MEM]) >>
  mp_tac (Q.SPECL [`C`,`C'`,`reach`,`id`,`ist`,`j`,`site`,`lo`,`D`,`vs`]
    inl_scoped_site_close_at) >>
  BETA_TAC >> impl_tac >-
    fs[Abbr `C'`, functionInlinerContractTheory.reachable_ctx_def,
       fcgReachableContextTheory.reachable_ctx_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  simp_tac bool_ss [inliner_scoped_site_inv_at_def, fixed_region_reserved_def,
    functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [fixed_region_reserved_def,
    functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  asm_rewrite_tac[] >> conj_tac >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]
QED

Overload scoped_site_fit_back[local] =
  “!C reach callee id ist fns j lo D vs.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    scoped_fits vs (C with ctx_functions := fns) ==>
    scoped_fits vs C”

Theorem inliner_o2_scoped_site_fit_back:
  scoped_site_fit_back
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions_at >>
  drule_all inl_site_layout_from_context_functions >>
  disch_then (DISJ_CASES_THEN2 (MAP_EVERY assume_tac o CONJUNCTS)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- gvs[] >>
  qpat_assum `inliner_ptr_row_at ShapeO2 C`
    (qx_choosel_then [`ptrmap`,`wmap`] (MAP_EVERY assume_tac o CONJUNCTS) o
     PURE_REWRITE_RULE [inliner_ptr_row_at_def]) >>
  `EVERY (\fn. fn_defs_reach_uses fn /\ o2_ptr_ok ptrmap fn /\
    o2_ptr_ok ptrmap (reachable_fn fn) /\ ptr_defs_ok ptrmap fn /\
    ptr_defs_ok ptrmap (reachable_fn fn)) C.ctx_functions` by
    fs[EVERY_MEM, inliner_fn_row_def] >>
  mp_tac (Q.INST [`site_id` |-> `id`, `ist'` |-> `j`]
    (Q.SPECL [`ptrmap`,`wmap`] inline_at_site_o2_ptr_clauses)) >>
  simp_tac bool_ss [inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def,
    fcgReachableContextTheory.reachable_ctx_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [inliner_fn_row_def,
    functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `EVERY (\fn. ptr_defs_ok ptrmap fn /\ phi_ptr_ok ptrmap fn) fns` by
    fs[EVERY_MEM, o2_ptr_ok_def] >>
  `inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns)` by
    (mp_tac (Q.INST [`site_id` |-> `id`, `ist'` |-> `j`, `P` |-> `ptrmap`]
       (SPEC_ALL inline_at_site_o2_shape_ok)) >>
     fs[functionInlinerContractTheory.reachable_ctx_def,
        fcgReachableContextTheory.reachable_ctx_def]) >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `ctx_wf C'` by drule_then ACCEPT_TAC functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  `!ef ei es. raw_reachable vs C ef ei es ==>
    inliner_allocation_fits vs C ei es /\
    inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es` by
    (rpt gen_tac >> disch_tac >>
     mp_tac (Q.INST [`shape` |-> `ShapeO2`, `ist'` |-> `j`]
       (SPEC_ALL inl_scoped_site_source_fit_at)) >>
     asm_rewrite_tac[]) >>
  `ctx_has_dalloca C ==> ctx_has_dalloca C'` by
    (simp[Abbr `C'`] >> metis_tac[inline_at_site_has_dalloca]) >>
  `(?ef ei es. raw_reachable vs C ef ei es) ==>
    vs.vs_alloca_next < dimword (:256) /\
    (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (disch_then (qx_choosel_then [`ef`,`ei`,`es`] assume_tac) >>
     drule_then (strip_assume_tac o PURE_REWRITE_RULE [frameJointTraceTheory.joint_trace_def])
       jointRequestCutTheory.raw_reachable_joint_trace >>
     drule_all functionInlinerSiteFitEntryTheory.inl_fit_target_entry >> strip_tac >>
     qpat_assum `inlined_frames_fit vs C'`
       (mp_tac o CONJUNCT2 o PURE_REWRITE_RULE [inlined_frames_fit_def]) >>
     metis_tac[]) >>
  `?name fn lbl. C.ctx_entry = SOME name /\
      lookup_function name C.ctx_functions = SOME fn /\ fn_entry_label fn = SOME lbl` by
    (`ctx_wf C` by drule_then ACCEPT_TAC functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
     `?name fn. C.ctx_entry = SOME name /\ MEM fn C.ctx_functions /\ fn.fn_name = name` by
       (fs[venomWfTheory.ctx_wf_def, venomWfTheory.ctx_has_entry_def, ctx_fn_names_def, MEM_MAP] >> metis_tac[]) >>
     `lookup_function name C.ctx_functions = SOME fn` by
       metis_tac[ctx_wf_lookup_function_self] >>
     `wf_function fn` by fs[EVERY_MEM] >>
     `?lbl. fn_entry_label fn = SOME lbl` by
       (Cases_on `fn.fn_blocks` >>
        fs[venomWfTheory.wf_function_def, venomWfTheory.fn_has_entry_def, fn_entry_label_def, entry_block_def]) >>
     metis_tac[]) >>
  qpat_x_assum `!ef ei es. raw_reachable vs C ef ei es ==> _` mp_tac >>
  qpat_x_assum `(?ef ei es. raw_reachable vs C ef ei es) ==> _` mp_tac >>
  asm_simp_tac bool_ss [inlined_frames_fit_def, inlined_dallocas_fit_def,
    mem_inv_raw_reachable, inliner_allocation_fits_def, BETA_THM] >>
  metis_tac[]
QED

Overload scoped_site[local] =
  “\P W. !C reach callee id ist fns j lo D vs.
    inline_at_site reach callee id C.ctx_functions ist = (fns,j) /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ scoped_fixed_site P W lo D C vs ist /\
    scoped_windows C ==>
    scoped_fixed_site P W lo D (C with ctx_functions := fns) vs j /\
    scoped_windows (C with ctx_functions := fns) /\
    (scoped_fits vs (C with ctx_functions := fns) ==>
      scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fns) vs vs)”

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_site_invariant`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (mp_tac (Q.INST [`shape` |-> `ShapeO2`, `ist'` |-> `j`]
       (SPEC_ALL inl_scoped_site_decode_windows_at)) >> asm_rewrite_tac[]) >>
  disch_tac >>
  qpat_x_assum `scoped_site_fit_back`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  qpat_x_assum `scoped_layout`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 assume_tac assume_tac)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- (qpat_x_assum `fns = C.ctx_functions` SUBST_ALL_TAC >>
      simp_tac (srw_ss()) [] >> drule_then (ACCEPT_TAC o CONJUNCT2) scoped_loop_refl) >>
  qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D (C with ctx_functions := fns) vs j`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  `ctx_wf (C with ctx_functions := fns)` by
    qpat_assum `inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns)`
      (ACCEPT_TAC o MATCH_MP functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at) >>
  mp_tac (Q.INST [`C'` |-> `C with ctx_functions := fns`, `ist'` |-> `j`]
    (SPEC_ALL inliner_o2_splice_ctx_sim)) >> asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_site_from_layout_fit:
  !P W.
    scoped_layout /\ scoped_site_invariant P W /\ scoped_site_fit_back ==> scoped_site P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_site_invariant ptrmap writes`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (mp_tac (Q.INST [`shape` |-> `ShapeO2`, `ist'` |-> `j`]
       (SPEC_ALL inl_scoped_site_decode_windows_at)) >> asm_rewrite_tac[]) >>
  disch_tac >>
  qpat_x_assum `scoped_site_fit_back`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `inliner_scoped_site_inv_at ShapeO2 lo D C vs ist`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  qpat_x_assum `scoped_layout`
    (qspecl_then [`C`,`reach`,`callee`,`id`,`ist`,`fns`,`j`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 (CONJUNCTS_THEN2 assume_tac assume_tac)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- (qpat_x_assum `fns = C.ctx_functions` SUBST_ALL_TAC >>
      simp_tac (srw_ss()) [] >> drule_then (ACCEPT_TAC o CONJUNCT2) scoped_loop_refl) >>
  qpat_assum `scoped_fixed_site ptrmap writes lo D (C with ctx_functions := fns) vs j`
    (MAP_EVERY assume_tac o CONJUNCTS o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def] o BETA_RULE) >>
  `ctx_wf (C with ctx_functions := fns)` by
    qpat_assum `inliner_shape_ok_at ShapeO2 (C with ctx_functions := fns)`
      (ACCEPT_TAC o MATCH_MP functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at) >>
  mp_tac (Q.INST [`C'` |-> `C with ctx_functions := fns`, `ist'` |-> `j`]
    (SPEC_ALL inliner_o2_splice_ctx_sim)) >> asm_rewrite_tac[]
QED

Overload scoped_snapshot[local] =
  “\P W. !C callee ist fns j lo D vs.
    o1_run_state_ok vs /\ dead_wf D /\
    scoped_fixed_site P W lo D C vs ist /\ scoped_windows C /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    C.ctx_entry <> SOME callee.fn_name /\
    FOLDL (\(fs,k) site.
      inline_at_site (fcg_analyze C).fcg_reachable callee site.inst_id fs k)
      (C.ctx_functions,ist)
      (fcg_get_call_sites (fcg_analyze C) callee.fn_name) = (fns,j) ==>
    scoped_fixed_site P W lo D (C with ctx_functions := fns) vs j /\
    ~fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) callee.fn_name /\
    (ctx_has_dalloca (C with ctx_functions := fns) ==>
     ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns))) /\
    (!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze C) nm <=>
        fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm)) /\
    (scoped_fits vs (C with ctx_functions := fns) ==>
     scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fns) vs vs)”

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [inline_candidate_def, LET_THM] >> pairarg_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `FOLDL _ _ _ = _` (fn eq =>
    qpat_x_assum `(\(a,b). _) _ = _` (strip_assume_tac o
      SIMP_RULE bool_ss [eq, UNCURRY, PAIR_EQ])) >>
  qpat_x_assum `_ = A` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = j` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `scoped_snapshot`
    (qspecl_then [`C`,`callee`,`ist`,`fns'`,`ist'`,`lo`,`D`,`vs`] mp_tac) >>
  asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_candidate_from_snapshot:
  !P W.
    scoped_snapshot P W ==> scoped_candidate P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_tac >> rpt gen_tac >>
  PURE_REWRITE_TAC [inline_candidate_def, LET_THM] >> pairarg_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `FOLDL _ _ _ = _` (fn eq =>
    qpat_x_assum `(\(a,b). _) _ = _` (strip_assume_tac o
      SIMP_RULE bool_ss [eq, UNCURRY, PAIR_EQ])) >>
  qpat_x_assum `_ = A` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `_ = j` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `scoped_snapshot ptrmap writes`
    (qspecl_then [`C`,`callee`,`ist`,`fns'`,`ist'`,`lo`,`D`,`vs`] mp_tac) >>
  asm_rewrite_tac[]
QED

Overload snapshot_step[local] =
  “\reach callee (fs,k) site. inline_at_site reach callee site.inst_id fs k”

Overload snapshot_ready[local] =
  “\C reach callee ist sites.
    !pre site rest fs k.
      sites = pre ++ site::rest /\
      FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) pre = (fs,k) ==>
      MEM callee (functionInlinerContract$reachable_ctx
        (C with ctx_functions := fs)).ctx_functions /\
      EVERY (\nm. fcg_is_reachable (fcg_analyze (C with ctx_functions := fs)) nm) reach”

Triviality scoped_snapshot_frontier:
  !pre C reach callee ist fs j rest ptrmap writes.
    FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) pre = (fs,j) /\
    inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\ fmp_free_ctx C /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx C).ctx_functions /\
    (!nm. writes nm SUBSET ptrmap nm) /\ EVERY (inliner_fn_row ShapeO2 ptrmap) C.ctx_functions /\
    inline_ptr_ok ptrmap writes (functionInlinerContract$reachable_ctx C) /\
    MEM callee C.ctx_functions /\
    (!nm. nm <> callee.fn_name ==>
       (MEM nm reach <=> fcg_is_reachable (fcg_analyze C) nm)) /\
    ALL_DISTINCT (MAP (\i. i.inst_id) (pre ++ rest)) /\
    (!i. pending_invoke C callee.fn_name i <=> MEM i (pre ++ rest)) ==>
    inliner_shape_ok_at ShapeO2 (C with ctx_functions := fs) /\
    MEM callee fs /\
    (!nm. nm <> callee.fn_name ==>
       (MEM nm reach <=> fcg_is_reachable (fcg_analyze (C with ctx_functions := fs)) nm)) /\
    (!i. pending_invoke (C with ctx_functions := fs) callee.fn_name i <=> MEM i rest)
Proof
  Induct >- simp[] >>
  simp[FOLDL, UNCURRY] >> rpt gen_tac >> strip_tac >>
  rename1 `inline_at_site reach callee h.inst_id C.ctx_functions ist` >>
  Cases_on `inline_at_site reach callee h.inst_id C.ctx_functions ist` >>
  rename1 `inline_at_site _ _ _ _ _ = (mid,k)` >>
  fs[] >> `pending_invoke C callee.fn_name h` by simp[] >>
  drule_all candidate_snapshot_step >> simp[] >> strip_tac >>
  `EVERY (\fn. fn_defs_reach_uses fn /\ o2_ptr_ok ptrmap fn /\
    o2_ptr_ok ptrmap (reachable_fn fn) /\ ptr_defs_ok ptrmap fn /\
    ptr_defs_ok ptrmap (reachable_fn fn)) C.ctx_functions` by
    fs[EVERY_MEM, inliner_fn_row_def] >>
  drule_at (Pat `inline_at_site _ _ _ _ _ = _`)
    (Q.SPECL [`ptrmap`,`writes`] inline_at_site_o2_ptr_clauses) >>
  disch_then (qspecl_then [`writes`,`ptrmap`] mp_tac) >>
  simp_tac bool_ss [inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def,
                   fcgReachableContextTheory.reachable_ctx_def] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [inliner_fn_row_def,
    functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  impl_tac >- fs[] >> strip_tac >>
  `EVERY (\fn. inliner_code_pred ShapeO2 ptrmap fn /\ ptr_defs_ok ptrmap fn) mid` by
    fs[EVERY_MEM, inliner_code_pred_def] >>
  mp_tac (Q.INST [`shape` |-> `ShapeO2`, `fns` |-> `mid`,
    `ist'` |-> `k`, `site_id` |-> `h.inst_id`,
    `P` |-> `ptrmap`] inline_at_site_shape_ok_at) >>
  fs[functionInlinerContractTheory.reachable_ctx_def,
     fcgReachableContextTheory.reachable_ctx_def] >> strip_tac >>
  first_x_assum (qspecl_then [`C with ctx_functions := mid`,`reach`,`callee`,`k`,
    `fs`,`j`,`rest`,`ptrmap`,`writes`] mp_tac) >>
  fs[inliner_fn_row_def, functionInlinerContractTheory.reachable_ctx_def,
     fcgReachableContextTheory.reachable_ctx_def] >>
  disch_then irule >> conj_tac
  >- (gen_tac >> simp[] >> metis_tac[MEM_MAP]) >>
  fs[EVERY_MEM, inliner_fn_row_def]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_tac >> ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- (simp_tac (srw_ss()) [] >> rpt gen_tac >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
      disch_tac >> drule_then (ACCEPT_TAC o CONJUNCT2) scoped_loop_refl) >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `FOLDL _ _ (SNOC entry sites) = (fns,j)` >>
  Cases_on `FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) sites` >>
  rename1 `FOLDL _ _ sites = (fs,k)` >>
  `snapshot_ready C reach callee ist sites` by
    (qx_genl_tac [`pre`,`h`,`rest`,`rs`,`m`] >> strip_tac >>
     qpat_assum `snapshot_ready C reach callee ist (SNOC entry sites)`
       (qspecl_then [`pre`,`h`,`SNOC entry rest`,`rs`,`m`] mp_tac) >>
     impl_tac >- (conj_tac
       >- (PURE_REWRITE_TAC [GSYM SNOC_CONS, APPEND_SNOC] >>
           AP_TERM_TAC >> first_assum ACCEPT_TAC) >>
       first_assum ACCEPT_TAC) >>
     DISCH_THEN ACCEPT_TAC) >>
  qpat_x_assum `!C reach callee ist fns j lo D vs. _ ==> _`
    (qspecl_then [`C`,`reach`,`callee`,`ist`,`fs`,`k`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `snapshot_ready C reach callee ist (SNOC _ sites)`
    (qspecl_then [`sites`,`entry`,`[]`,`fs`,`k`] mp_tac) >>
  simp_tac bool_ss [SNOC_APPEND] >> asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qpat_assum `FOLDL _ _ sites = (fs,k)` (fn prefix =>
    qpat_x_assum `FOLDL _ _ (SNOC _ sites) = (fns,j)`
      (assume_tac o SIMP_RULE bool_ss [FOLDL_SNOC, UNCURRY, FST, SND, prefix])) >>
  qpat_x_assum `scoped_site`
    (qspecl_then [`C with ctx_functions := fs`,`reach`,`callee`,`entry.inst_id`,
      `k`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  simp_tac (srw_ss()) [] >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
  disch_tac >>
  `scoped_fits vs (C with ctx_functions := fs) /\
   ctx_sim D (C with ctx_functions := fs) (C with ctx_functions := fns) vs vs` by
    metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fs) vs vs` by
    metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED
*)
Triviality inliner_o2_scoped_fold_sites:
  !P W.
    scoped_site P W ==>
    !sites C reach callee ist fns j lo D vs.
      o1_run_state_ok vs /\ dead_wf D /\
      scoped_fixed_site P W lo D C vs ist /\ scoped_windows C /\
      snapshot_ready C reach callee ist sites /\
      FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) sites = (fns,j) ==>
      scoped_fixed_site P W lo D (C with ctx_functions := fns) vs j /\
      scoped_windows (C with ctx_functions := fns) /\
      (scoped_fits vs (C with ctx_functions := fns) ==>
       scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fns) vs vs)
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_tac >> ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- (simp_tac (srw_ss()) [] >> rpt gen_tac >>
      disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
      disch_tac >> drule_then (ACCEPT_TAC o CONJUNCT2) scoped_loop_refl) >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rename1 `FOLDL _ _ (SNOC entry sites) = (fns,j)` >>
  Cases_on `FOLDL (snapshot_step reach callee) (C.ctx_functions,ist) sites` >>
  rename1 `FOLDL _ _ sites = (fs,k)` >>
  `snapshot_ready C reach callee ist sites` by
    (qx_genl_tac [`pre`,`h`,`rest`,`rs`,`m`] >> strip_tac >>
     qpat_assum `snapshot_ready C reach callee ist (SNOC entry sites)`
       (qspecl_then [`pre`,`h`,`SNOC entry rest`,`rs`,`m`] mp_tac) >>
     impl_tac >- (conj_tac
       >- (PURE_REWRITE_TAC [GSYM SNOC_CONS, APPEND_SNOC] >>
           AP_TERM_TAC >> first_assum ACCEPT_TAC) >>
       first_assum ACCEPT_TAC) >>
     DISCH_THEN ACCEPT_TAC) >>
  qpat_x_assum `!C reach callee ist fns j lo D vs. _ ==> _`
    (qspecl_then [`C`,`reach`,`callee`,`ist`,`fs`,`k`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `snapshot_ready C reach callee ist (SNOC _ sites)`
    (qspecl_then [`sites`,`entry`,`[]`,`fs`,`k`] mp_tac) >>
  simp_tac bool_ss [SNOC_APPEND] >> asm_rewrite_tac[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  qpat_assum `FOLDL _ _ sites = (fs,k)` (fn prefix =>
    qpat_x_assum `FOLDL _ _ (SNOC _ sites) = (fns,j)`
      (assume_tac o SIMP_RULE bool_ss [FOLDL_SNOC, UNCURRY, FST, SND, prefix])) >>
  qpat_x_assum `scoped_site ptrmap writes`
    (qspecl_then [`C with ctx_functions := fs`,`reach`,`callee`,`entry.inst_id`,
      `k`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  simp_tac (srw_ss()) [] >> impl_tac >- fs[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
  disch_tac >>
  `scoped_fits vs (C with ctx_functions := fs) /\
   ctx_sim D (C with ctx_functions := fs) (C with ctx_functions := fns) vs vs` by
    metis_tac[] >>
  `scoped_fits vs C /\ ctx_sim D C (C with ctx_functions := fs) vs vs` by
    metis_tac[] >>
  metis_tac[ctx_sim_trans]
QED

Triviality scoped_snapshot_frontier_from_inv:
  inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
  MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
  fcg_get_call_sites (fcg_analyze C) callee.fn_name = pre ++ rest /\
  FOLDL (snapshot_step (fcg_analyze C).fcg_reachable callee)
    (C.ctx_functions,ist) pre = (fs,j) ==>
  inliner_shape_ok_at ShapeO2 (C with ctx_functions := fs) /\
  MEM callee fs /\
  (!nm. nm <> callee.fn_name ==>
    (fcg_is_reachable (fcg_analyze C) nm <=>
     fcg_is_reachable (fcg_analyze (C with ctx_functions := fs)) nm)) /\
  (!i. pending_invoke (C with ctx_functions := fs) callee.fn_name i <=> MEM i rest)
Proof
  strip_tac >> fs[inliner_scoped_site_inv_at_def] >>
  qpat_x_assum `inliner_ptr_row_at _ _`
    (qx_choosel_then [`ptrmap`,`writes`] strip_assume_tac o
     PURE_REWRITE_RULE [inliner_ptr_row_at_def]) >>
  drule candidate_shape_index_facts >> strip_tac >>
  qpat_assum `fcg_get_call_sites _ _ = _` (fn eq =>
    drule_all_then (qspec_then `callee.fn_name`
      (assume_tac o REWRITE_RULE [eq, MAP_APPEND])) snapshot_ids_distinct) >>
  mp_tac (Q.SPECL [`pre`,`C`,`(fcg_analyze C).fcg_reachable`,`callee`,`ist`,
    `fs`,`j`,`rest`,`ptrmap`,`writes`] scoped_snapshot_frontier) >>
  fs[fcg_is_reachable_def, pending_invoke_snapshot,
     functionInlinerContractTheory.reachable_ctx_def,
     fcgReachableContextTheory.reachable_ctx_def, MEM_FILTER]
QED

Overload scoped_snapshot_calls[local] =
  “!C callee ist lo D vs.
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions ==>
    snapshot_ready C (fcg_analyze C).fcg_reachable callee ist
      (fcg_get_call_sites (fcg_analyze C) callee.fn_name)”

Theorem inliner_o2_snapshot_calls:
  scoped_snapshot_calls
Proof
  rpt gen_tac >> disch_then strip_assume_tac >> rpt gen_tac >> strip_tac >>
  drule_all scoped_snapshot_frontier_from_inv >> strip_tac >>
  qabbrev_tac `A = C with ctx_functions := fs` >>
  `pending_invoke A callee.fn_name site` by simp[] >>
  `!nm. nm <> callee.fn_name ==>
    (MEM nm (fcg_analyze C).fcg_reachable <=> fcg_is_reachable (fcg_analyze A) nm)`
    by simp[GSYM fcg_is_reachable_def] >>
  mp_tac (Q.INST [`G` |-> `A`,`shape` |-> `ShapeO2`,
    `reach` |-> `(fcg_analyze C).fcg_reachable`] candidate_pending_inputs_at) >>
  fs[Abbr `A`, functionInlinerContractTheory.reachable_ctx_def,
     fcgReachableContextTheory.reachable_ctx_def]
QED

Overload scoped_snapshot_prune[local] =
  “!C callee ist fns j lo D vs.
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    C.ctx_entry <> SOME callee.fn_name /\
    FOLDL (snapshot_step (fcg_analyze C).fcg_reachable callee)
      (C.ctx_functions,ist) (fcg_get_call_sites (fcg_analyze C) callee.fn_name) = (fns,j) ==>
    ~fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) callee.fn_name /\
    (ctx_has_dalloca (C with ctx_functions := fns) ==>
     ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns))) /\
    (!nm. nm <> callee.fn_name ==>
       (fcg_is_reachable (fcg_analyze C) nm <=>
        fcg_is_reachable (fcg_analyze (C with ctx_functions := fns)) nm))”

Theorem inliner_o2_snapshot_prune_from_dalloca:
  (!C callee ist fns j lo D vs.
    inliner_scoped_site_inv_at ShapeO2 lo D C vs ist /\
    MEM callee (functionInlinerContract$reachable_ctx C).ctx_functions /\
    C.ctx_entry <> SOME callee.fn_name /\
    FOLDL (snapshot_step (fcg_analyze C).fcg_reachable callee)
      (C.ctx_functions,ist) (fcg_get_call_sites (fcg_analyze C) callee.fn_name) = (fns,j) /\
    ctx_has_dalloca (C with ctx_functions := fns) ==>
    ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := fns))) ==>
  scoped_snapshot_prune
Proof
  disch_tac >> rpt gen_tac >> strip_tac >>
  `fcg_get_call_sites (fcg_analyze C) callee.fn_name =
     fcg_get_call_sites (fcg_analyze C) callee.fn_name ++ []` by simp[] >>
  drule_all scoped_snapshot_frontier_from_inv >> simp[] >> strip_tac >>
  drule functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >> strip_tac >>
  conj_tac >- (irule no_pending_invoke_unreachable >> simp[]) >>
  metis_tac[]
QED

Theorem inliner_o2_scoped_snapshot_prune:
  scoped_snapshot_prune
Proof
  SUBGOAL_THEN (lhand (concl inliner_o2_snapshot_prune_from_dalloca))
    (ACCEPT_TAC o MATCH_MP inliner_o2_snapshot_prune_from_dalloca) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `EXISTS (\i. i.inst_opcode = DALLOCA) (fn_insts callee)`
  >- (`inliner_shape_ok_at ShapeO2 C` by fs[inliner_scoped_site_inv_at_def] >>
      drule candidate_shape_index_facts >> strip_tac >>
      `fcg_is_reachable (fcg_analyze C) callee.fn_name` by
        fs[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER] >>
      Cases_on `fcg_get_call_sites (fcg_analyze C) callee.fn_name`
      >- (`!i. ~pending_invoke C callee.fn_name i` by simp[pending_invoke_snapshot] >>
          metis_tac[no_pending_invoke_unreachable]) >>
      rename1 `fcg_get_call_sites _ _ = site::rest` >>
      `pending_invoke C callee.fn_name site` by simp[pending_invoke_snapshot] >>
      qpat_x_assum `pending_invoke C callee.fn_name site`
        (strip_assume_tac o PURE_REWRITE_RULE [pending_invoke_def]) >>
      rename1 `site.inst_operands = Label callee.fn_name::args` >>
      rename1 `MEM site (fn_insts caller)` >>
      `caller.fn_name <> callee.fn_name` by
        drule_all_then ACCEPT_TAC inliner_reachable_call_target_not_self_at >>
      `MEM caller C.ctx_functions /\ MEM caller.fn_name (fcg_analyze C).fcg_reachable` by
        fs[functionInlinerContractTheory.reachable_ctx_def, MEM_FILTER, fcg_is_reachable_def] >>
      Cases_on `inline_at_site (fcg_analyze C).fcg_reachable callee site.inst_id
         C.ctx_functions ist` >>
      rename1 `inline_at_site _ _ _ _ _ = (mid,k)` >>
      drule_all functionInlinerSnapshotScanTheory.inline_at_site_snapshot_hit >> strip_tac >>
      drule_all functionInlinerDallocaCloneTheory.inline_one_site_copies_dalloca >> strip_tac >>
      rename1 `inline_one_site caller callee site.inst_id ist = SOME (out,k)` >>
      `out.fn_name = caller.fn_name` by metis_tac[inline_one_site_name] >>
      `ctx_has_dalloca (remove_function callee.fn_name (C with ctx_functions := mid))` by
        (simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
         qexists_tac `out` >> fs[GSYM EXISTS_MEM, MEM_APPEND]) >>
      mp_tac (Q.SPECL [`rest`,`(fcg_analyze C).fcg_reachable`,`callee`,
        `C with ctx_functions := mid`,`k`,`fns`,`j`]
        functionInlinerDallocaFoldTheory.inline_site_fold_dalloca_witness) >>
      fs[FOLDL, UNCURRY] >> metis_tac[]) >>
  `fcg_get_call_sites (fcg_analyze C) callee.fn_name =
     fcg_get_call_sites (fcg_analyze C) callee.fn_name ++ []` by simp[] >>
  drule_all scoped_snapshot_frontier_from_inv >> simp[] >> strip_tac >>
  drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  qpat_x_assum `ctx_has_dalloca (C with ctx_functions := fns)` mp_tac >>
  simp[ctx_has_dalloca_def, remove_function_def, EXISTS_MEM, MEM_FILTER] >>
  disch_then (qx_choose_then `fn` strip_assume_tac) >>
  `!g. MEM g fns ==> lookup_function g.fn_name fns = SOME g` by
    (gen_tac >> mp_tac (Q.INST [`C` |-> `C with ctx_functions := fns`,
       `fn` |-> `g`] (SPEC_ALL ctx_wf_lookup_function_self)) >> simp[]) >>
  `fn.fn_name <> callee.fn_name` by
    (strip_tac >> `fn = callee` by metis_tac[optionTheory.SOME_11] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  qexists_tac `fn` >> simp[] >> qexists_tac `inst` >> simp[]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_snapshot_calls`
    (qspecl_then [`C`,`callee`,`ist`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  drule_then (qspec_then `fcg_get_call_sites (fcg_analyze C) callee.fn_name` mp_tac)
    inliner_o2_scoped_fold_sites >>
  disch_then (qspecl_then [`C`,`(fcg_analyze C).fcg_reachable`,`callee`,
    `ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_snapshot_prune`
    (qspecl_then [`C`,`callee`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_snapshot_from_scoped_sites:
  !P W.
    scoped_site P W /\ scoped_snapshot_calls /\ scoped_snapshot_prune ==> scoped_snapshot P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_snapshot_calls`
    (qspecl_then [`C`,`callee`,`ist`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  drule_then (qspec_then `fcg_get_call_sites (fcg_analyze C) callee.fn_name` mp_tac)
    (Q.SPECL [`ptrmap`,`writes`] inliner_o2_scoped_fold_sites) >>
  disch_then (qspecl_then [`C`,`(fcg_analyze C).fcg_reachable`,`callee`,
    `ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_snapshot_prune`
    (qspecl_then [`C`,`callee`,`ist`,`fns`,`j`,`lo`,`D`,`vs`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[]
QED

Overload scoped_removal_inv_fit[local] =
  “\P W. !A name lo D vs j.
    scoped_fixed_site P W lo D A vs j /\
    ~fcg_is_reachable (fcg_analyze A) name /\
    (ctx_has_dalloca A ==> ctx_has_dalloca (remove_function name A)) ==>
    scoped_fixed_site P W lo D (remove_function name A) vs j /\
    (scoped_fits vs (remove_function name A) ==> scoped_fits vs A)”

Triviality scoped_checked_removal_back:
  ctx_agree R C E /\ E.ctx_entry = C.ctx_entry /\
  (!entry. C.ctx_entry = SOME entry ==> R entry) /\
  (ctx_has_dalloca E <=> ctx_has_dalloca C) /\
  inl_scoped_checked_reachable inl_restore_interior_at vs E stk PG G tn fn i s ==>
  inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
  (!fuel. active_inst fn i s ==> step_inst fuel E i s = step_inst fuel C i s)
Proof
  strip_tac >>
  `!i s. inliner_allocation_fits vs E i s <=> inliner_allocation_fits vs C i s` by
    simp[inliner_allocation_fits_def] >>
  `!fn i s.
      inl_scoped_headroom_at (inl_restore_interior_at fn s) E fn i s <=>
      inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    simp[inl_scoped_headroom_at_def] >>
  fs[inl_scoped_checked_reachable_def] >>
  drule_all frame_reachable_while_ctx_agree_back >> simp[]
QED

Theorem remove_function_scoped_inv_at:
  inliner_scoped_site_inv_at shape lo D C vs ist /\
  ~fcg_is_reachable (fcg_analyze C) name /\
  (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
  inliner_scoped_site_inv_at shape lo D (remove_function name C) vs ist /\
  (!fuel. run_context fuel (remove_function name C) vs = run_context fuel C vs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `inliner_scoped_site_inv_at shape _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_all_then strip_assume_tac remove_function_shape_transport_at >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  qabbrev_tac `E = remove_function name C` >>
  `E.ctx_entry = C.ctx_entry /\ E.ctx_global_reserved = C.ctx_global_reserved` by
    simp[Abbr `E`, remove_function_def] >>
  `ctx_has_dalloca E <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `!fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) E fn i s <=>
            inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    simp[inl_scoped_headroom_at_def] >>
  `!stk PG G tn fn i s.
    inl_scoped_checked_reachable inl_restore_interior_at vs E stk PG G tn fn i s ==>
    inl_scoped_checked_reachable inl_restore_interior_at vs C stk PG G tn fn i s /\
    (!fuel. active_inst fn i s ==> step_inst fuel E i s = step_inst fuel C i s)` by
    (rpt gen_tac >> disch_tac >> drule_all_then ACCEPT_TAC scoped_checked_removal_back) >>
  reverse conj_tac
  >- (gen_tac >> sym_tac >> irule run_context_ctx_agree >> metis_tac[]) >>
  PURE_REWRITE_TAC [inliner_scoped_site_inv_at_def] >> BETA_TAC >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[]
  >- simp[Abbr `E`, remove_function_def, EVERY_FILTER_IMP]
  >- fs[fmp_free_ctx_def, Abbr `E`, remove_function_def, EVERY_FILTER_IMP]
  >- fs[fixed_region_reserved_def]
  >- (qpat_assum `inliner_ptr_row_at shape C`
        (qx_choosel_then [`pol`,`foot`] (MAP_EVERY assume_tac o CONJUNCTS) o
         PURE_REWRITE_RULE [inliner_ptr_row_at_def]) >>
      PURE_REWRITE_TAC [inliner_ptr_row_at_def] >>
      qexistsl_tac [`pol`,`foot`] >>
      simp[] >> simp[Abbr `E`, remove_function_def, EVERY_FILTER_IMP])
  >- (fs[functionInlinerContractTheory.reachable_ctx_def,
         fcgReachableContextTheory.reachable_ctx_def])
  >- (fs[functionInlinerContractTheory.reachable_ctx_def,
         fcgReachableContextTheory.reachable_ctx_def])
  >- (first_assum irule >> first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
      qpat_assum `!stk PG G tn fn i s. inl_scoped_checked_reachable _ _ E _ _ _ _ _ _ _ ==> _`
        (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
      `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (qpat_assum `!fn i s. inl_scoped_headroom_at _ E fn i s <=> _`
      (irule o iffLR o Q.SPECL [`fn`,`i`,`s`]) >> first_assum ACCEPT_TAC) >>
      qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _`
        (drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `!stk PG G tn fn i s. inl_scoped_checked_reachable _ _ E _ _ _ _ _ _ _ ==> _`
    (drule_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    (qpat_assum `!fn i s. inl_scoped_headroom_at _ E fn i s <=> _`
      (irule o iffLR o Q.SPECL [`fn`,`i`,`s`]) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!stk PG G tn fn i s. _ ==> dload_offset_ok C fn i s /\ _`
    (drule_all_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  conj_tac >- (PURE_REWRITE_TAC [dload_offset_ok_def] >>
    first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [dload_offset_ok_def])) >>
  first_assum ACCEPT_TAC
QED

Theorem remove_function_scoped_fits:
  ctx_wf C /\ ~fcg_is_reachable (fcg_analyze C) name /\
  (ctx_has_dalloca C ==> ctx_has_dalloca (remove_function name C)) ==>
  (inlined_frames_fit vs (remove_function name C) <=> inlined_frames_fit vs C) /\
  (inlined_dallocas_fit vs (remove_function name C) <=> inlined_dallocas_fit vs C) /\
  (mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
      (remove_function name C) vs <=>
   mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all remove_function_run_agreement >>
  disch_then (qx_choose_then `R` strip_assume_tac) >>
  `(remove_function name C).ctx_entry = C.ctx_entry` by simp[remove_function_def] >>
  `ctx_has_dalloca (remove_function name C) <=> ctx_has_dalloca C` by
    metis_tac[remove_function_has_dalloca_source] >>
  `!fn i s. raw_reachable vs (remove_function name C) fn i s <=> raw_reachable vs C fn i s` by
    metis_tac[raw_reachable_ctx_agree, ctx_agree_sym] >>
  conj_tac >- simp[inlined_frames_fit_def] >>
  conj_tac >- simp[inlined_dallocas_fit_def] >>
  eq_tac >> disch_tac >> irule mem_inv_ctx_agree
  >- (qexistsl_tac [`R`,`remove_function name C`] >>
      fs[inl_scoped_headroom_at_def, ctx_agree_sym]) >>
  qexistsl_tac [`R`,`C`] >> fs[inl_scoped_headroom_at_def]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  BETA_TAC >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then (assume_tac o CONJUNCT1) remove_function_scoped_inv_at >>
  asm_rewrite_tac[] >>
  `inliner_shape_ok_at ShapeO2 A` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  drule_all remove_function_scoped_fits >> simp[]
QED
*)
Theorem inliner_o2_scoped_removal_inv_fit:
  !P W.
    scoped_removal_inv_fit P W
Proof
  BETA_TAC >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then (assume_tac o CONJUNCT1) remove_function_scoped_inv_at >>
  `inliner_shape_ok_at ShapeO2 A` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  drule_all_then assume_tac reachable_ctx_remove_function >>
  asm_rewrite_tac[] >>
  conj_tac
  >- simp[remove_function_def, EVERY_FILTER_IMP] >>
  drule_all remove_function_scoped_fits >> simp[]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_removal_inv_fit`
    (qspecl_then [`A`,`name`,`lo`,`D`,`vs`,`j`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
  `inliner_shape_ok_at ShapeO2 A` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  drule_all_then strip_assume_tac remove_function_run_agreement >>
  gen_tac >> sym_tac >> irule run_context_ctx_agree >>
  conj_tac >- simp[remove_function_def] >> qexists_tac `R` >> asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_removal_from_inv_fit:
  !P W.
    scoped_removal_inv_fit P W ==> scoped_removal P W
Proof
  qx_genl_tac [`ptrmap`,`writes`] >> BETA_TAC >>
  disch_tac >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `scoped_removal_inv_fit ptrmap writes`
    (qspecl_then [`A`,`name`,`lo`,`D`,`vs`,`j`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> asm_rewrite_tac[] >>
  `inliner_shape_ok_at ShapeO2 A` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then assume_tac functionInlinerSiteShapeTheory.inliner_shape_ctx_wf_at >>
  drule_all_then strip_assume_tac remove_function_run_agreement >>
  gen_tac >> sym_tac >> irule run_context_ctx_agree >>
  conj_tac >- simp[remove_function_def] >> qexists_tac `R` >> asm_rewrite_tac[]
QED

(* TEMPORARILY CHEATED - thread one map through the scoped fold.
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `scoped_entry` by
    (mp_tac inliner_o2_entry_from_seed >> asm_rewrite_tac[]) >>
  `scoped_site` by
    (mp_tac inliner_o2_site_from_layout_fit >> asm_rewrite_tac[]) >>
  `scoped_snapshot` by
    (mp_tac inliner_o2_snapshot_from_scoped_sites >> asm_rewrite_tac[]) >>
  `scoped_candidate` by
    (mp_tac inliner_o2_candidate_from_snapshot >> asm_rewrite_tac[]) >>
  `scoped_removal` by
    (mp_tac inliner_o2_removal_from_inv_fit >> asm_rewrite_tac[]) >>
  `scoped_round` by
    (mp_tac inliner_o2_round_from_candidate_removal >> asm_rewrite_tac[]) >>
  `scoped_loop` by
    (mp_tac inliner_o2_loop_from_scoped_round >> asm_rewrite_tac[]) >>
  `scoped_context_result C` by
    (mp_tac (Q.INST [`C` |-> `C`] (SPEC_ALL inliner_o2_context_from_scoped_loop)) >> asm_rewrite_tac[]) >>
  mp_tac (SPEC_ALL inliner_o2_pass_from_scoped_context) >> asm_rewrite_tac[]
QED
*)
Theorem inliner_o2_pass_from_scoped_sites:
  !P W C.
    scoped_entry_seed /\ scoped_windows C /\ scoped_output_site_inv P W /\
    scoped_layout /\ scoped_site_invariant P W /\ scoped_site_fit_back /\
    scoped_snapshot_calls /\ scoped_snapshot_prune /\ scoped_removal_inv_fit P W ==>
    scoped_pass_result P W C
Proof
  qx_genl_tac [`ptrmap`,`writes`,`C`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `scoped_entry ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_entry_from_seed) >> asm_rewrite_tac[]) >>
  `scoped_site ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_site_from_layout_fit) >> asm_rewrite_tac[]) >>
  `scoped_snapshot ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_snapshot_from_scoped_sites) >> asm_rewrite_tac[]) >>
  `scoped_candidate ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_candidate_from_snapshot) >> asm_rewrite_tac[]) >>
  `scoped_removal ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_removal_from_inv_fit) >> asm_rewrite_tac[]) >>
  `scoped_round ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_round_from_candidate_removal) >> asm_rewrite_tac[]) >>
  `scoped_loop ptrmap writes` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`] inliner_o2_loop_from_scoped_round) >> asm_rewrite_tac[]) >>
  `scoped_context_result ptrmap writes C` by
    (mp_tac (Q.SPECL [`ptrmap`,`writes`,`C`] inliner_o2_context_from_scoped_loop) >> asm_rewrite_tac[]) >>
  mp_tac (Q.SPECL [`ptrmap`,`writes`,`C`] inliner_o2_pass_from_scoped_context) >> asm_rewrite_tac[]
QED

Theorem inliner_o2_pass_from_scoped_sites_exists:
  !C.
    scoped_entry_seed /\ scoped_windows C /\
    scoped_layout /\ scoped_site_fit_back /\ scoped_snapshot_calls /\ scoped_snapshot_prune /\
    (!P W. scoped_output_site_inv P W /\ scoped_site_invariant P W /\
      scoped_removal_inv_fit P W) ==>
    !D vs threshold C'.
      C' = function_inliner_ctx threshold C /\
      o1_run_state_ok vs /\ dead_wf D /\
      inliner_stage_inv_at ShapeO2 D C vs /\
      (inliner_scoped_input_guard C /\ scoped_windows C) /\
      inliner_o2_input_memory_ok_at F C vs /\
      inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
      mem_inv (\ctx fn inst s.
        s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
        (ctx_has_dalloca ctx ==> w2n s.vs_fmp < 2 ** 254)) C' vs ==>
      ctx_sim D C C' vs vs /\ inliner_stage_inv_at ShapeO2 D C' vs
Proof
  BETA_TAC >> gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_stage_inv_at ShapeO2 D C vs`
    (qx_choosel_then [`ptrmap`,`writes`] (MAP_EVERY assume_tac o CONJUNCTS) o
     el 3 o CONJUNCTS o PURE_REWRITE_RULE [inliner_stage_inv_at_def]) >>
  qpat_x_assum `!P W. _` (qspecl_then [`ptrmap`,`writes`] strip_assume_tac) >>
  `EVERY (inliner_fn_row ShapeO2 ptrmap) C.ctx_functions` by
    (PURE_REWRITE_TAC [EVERY_MEM, inliner_fn_row_def] >>
     first_assum (ACCEPT_TAC o BETA_RULE o PURE_REWRITE_RULE [EVERY_MEM])) >>
  mp_tac (Q.SPECL [`ptrmap`,`writes`,`C`] inliner_o2_pass_from_scoped_sites) >>
  BETA_TAC >> asm_rewrite_tac[] >>
  disch_then (qspecl_then [`D`,`vs`,`threshold`,`C'`] mp_tac) >>
  qpat_x_assum `C' = _` SUBST_ALL_TAC >> asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[]
QED
