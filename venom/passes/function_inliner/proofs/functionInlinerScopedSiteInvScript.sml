Theory functionInlinerScopedSiteInv
Ancestors
  functionInlinerScopedBoundary functionInlinerScopedRoom functionInlinerScopedTerminal functionInlinerSiteGuardedMemory
  functionInlinerSiteInvStatic functionInlinerSiteGuard functionInlinerSiteReachFrameFmp
  functionInlinerSiteAccessAllocation functionInlinerSiteReachSync functionInlinerSiteShape
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract functionInlinerRestoreContract
  decodeStopReach decodeAbortDefs frameRawProjection contextRawReachable
  functionInlinerSiteFitEntry jointRequestCut frameJointTrace
  lowerDloadRequestObservation o1ContractLowerDloadTaint o1LowerDloadShared o1PassContract ptrDiscipline
  unitMemInv unitTransformDefs contextCodegenRel lowerDloadDefs
  ptrDisciplineEmptyTaint concretizePtrCoverageStaticMemReachability
  opcodeClass passSimulationDefs stateEquiv venomExecSemantics venomMemProps list words pred_set

(* Widen the shared-state agreement masks to the source dead sets. *)
Theorem guarded_shared_storage_taint:
  dead_wf D /\ s.vs_call_ctx.cc_address = t.vs_call_ctx.cc_address /\
  ld_shared_agree D s.vs_call_ctx.cc_address tn s t /\
  tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
    (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
  tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
    (s.vs_transient s.vs_call_ctx.cc_address) /\
  tt.t_stor SUBSET tn.t_stor /\ tt.t_trans SUBSET tn.t_trans ==>
  tt.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
    (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
  tt.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
    (t.vs_transient t.vs_call_ctx.cc_address)
Proof
  strip_tac >> conj_tac
  >- (drule_all ld_shared_accounts_observe >> simp[accounts_agree_except_def] >>
      strip_tac >> irule dead_stor_taint_transport >> goal_assum drule >>
      simp[] >> metis_tac[]) >>
  drule_all ld_shared_transient_observe >> simp[transient_agree_except_def] >>
  strip_tac >> irule dead_trans_taint_transport >> goal_assum drule >>
  simp[] >> metis_tac[]
QED

Triviality scoped_site_request_scope_at:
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
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`src`,`st`,`post`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  qpat_assum `inl_effect_request_scope D st src (OK post)`
    (mp_tac o SIMP_RULE bool_ss [inl_effect_request_scope_def, exec_result_11]) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `src`, `t` |-> `s`, `tn` |-> `st`, `tt` |-> `tn`]
    (SPEC_ALL guarded_shared_storage_taint)) >>
  impl_tac >- (asm_rewrite_tac[]) >>
  disch_then ACCEPT_TAC
QED

Triviality scoped_site_halt_taint_at:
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
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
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

Theorem inl_scoped_site_inv_preserved_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist ==>
  inliner_scoped_site_inv_at shape lo D (C with ctx_functions := fns) vs ist'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (strip_assume_tac o BETA_RULE o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions_at >>
  drule_all inl_site_layout_from_context_functions >>
  disch_then (DISJ_CASES_THEN2 (MAP_EVERY assume_tac o CONJUNCTS)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- gvs[] >>
  drule_all_then strip_assume_tac inline_at_site_inv_static_at >>
  rename1 `lookup_function _ fns = SOME entry_fn` >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `C'.ctx_functions = fns /\ C'.ctx_global_reserved = C.ctx_global_reserved` by simp[Abbr `C'`] >>
  `ctx_wf C'` by drule_then ACCEPT_TAC functionInlinerOriginTheory.inliner_shape_ctx_wf_at >>
  `fixed_region_reserved lo C'` by fs[fixed_region_reserved_def] >>
  PURE_REWRITE_TAC [inliner_scoped_site_inv_at_def] >> BETA_TAC >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- simp[]
  >- simp[]
  >- (qexistsl_tac [`P`,`W'`] >> simp[]) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS)
  >- (mp_tac (SPEC_ALL inl_scoped_site_prefix_state_at) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then (CONJUNCTS_THEN2 assume_tac
        (fn th => mp_tac (Q.SPEC `fn` th) >> mp_tac (Q.SPEC `fn with fn_blocks := []` th))) >>
      simp[in_revert_forward_def] >> rpt strip_tac >>
      mp_tac (Q.INST [`t` |-> `post`] (SPEC_ALL scoped_site_request_scope_at)) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  conj_tac
  >- (mp_tac (SPEC_ALL inl_scoped_site_checked_dload_at) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  mp_tac (SPEC_ALL scoped_site_halt_taint_at) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC
QED

Theorem inl_scoped_site_inv_preserved:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv lo D C vs ist ==>
  inliner_scoped_site_inv lo D (C with ctx_functions := fns) vs ist'
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_inv_preserved_at))
QED

Theorem inl_scoped_site_fit_back_at:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
  inlined_frames_fit vs (C with ctx_functions := fns) /\
  inlined_dallocas_fit vs (C with ctx_functions := fns) /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (C with ctx_functions := fns) vs ==>
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `inliner_scoped_site_inv_at shape lo D C vs ist`
    (strip_assume_tac o PURE_REWRITE_RULE [inliner_scoped_site_inv_at_def]) >>
  drule_then (MAP_EVERY assume_tac o CONJUNCTS) inliner_shape_context_functions_at >>
  drule_all inl_site_layout_from_context_functions >>
  disch_then (DISJ_CASES_THEN2 (MAP_EVERY assume_tac o CONJUNCTS)
    (qx_choose_then `site` (MAP_EVERY assume_tac o CONJUNCTS)))
  >- gvs[] >>
  drule_all_then strip_assume_tac inline_at_site_inv_static_at >>
  rename1 `lookup_function _ fns = SOME entry_fn` >>
  qabbrev_tac `C' = C with ctx_functions := fns` >>
  `ctx_wf C'` by drule_then ACCEPT_TAC functionInlinerOriginTheory.inliner_shape_ctx_wf_at >>
  `!ef ei es. raw_reachable vs C ef ei es ==>
     inliner_allocation_fits vs C ei es /\
     inl_scoped_headroom_at (inl_restore_interior_at ef es) C ef ei es` by
    (rpt gen_tac >> disch_tac >>
     mp_tac (SPEC_ALL inl_scoped_site_source_fit_at) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
  `(?ef ei es. raw_reachable vs C ef ei es) ==>
   vs.vs_alloca_next < dimword (:256) /\
   (ctx_has_dalloca C ==> vs.vs_alloca_next <= w2n vs.vs_initial_fmp)` by
    (disch_then (qx_choosel_then [`ef`,`ei`,`es`] assume_tac) >>
     drule_then (strip_assume_tac o PURE_REWRITE_RULE [frameJointTraceTheory.joint_trace_def])
       jointRequestCutTheory.raw_reachable_joint_trace >>
     drule_all inl_fit_target_entry >> strip_tac >>
     `ctx_has_dalloca C ==> ctx_has_dalloca C'` by metis_tac[inl_site_layout_has_dalloca_distinct, inliner_shape_context_functions_at] >>
     qpat_assum `inlined_frames_fit vs C'`
       (mp_tac o CONJUNCT2 o PURE_REWRITE_RULE [inlined_frames_fit_def]) >>
     impl_tac >- metis_tac[] >> metis_tac[]) >>
  qpat_x_assum `!ef ei es. raw_reachable vs C ef ei es ==> _` mp_tac >>
  qpat_x_assum `(?ef ei es. raw_reachable vs C ef ei es) ==> _` mp_tac >>
  qpat_assum `inliner_shape_ok_at shape C` (mp_tac o MATCH_MP inliner_shape_entry_witness_at) >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[inlined_frames_fit_def, inlined_dallocas_fit_def, mem_inv_raw_reachable,
       inliner_allocation_fits_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_scoped_site_fit_back:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv lo D C vs ist /\
  inlined_frames_fit vs (C with ctx_functions := fns) /\
  inlined_dallocas_fit vs (C with ctx_functions := fns) /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (C with ctx_functions := fns) vs ==>
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_scoped_site_fit_back_at))
QED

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
  drule_then strip_assume_tac inliner_shape_entry_witness_at >>
  rename1 `lookup_function _ C.ctx_functions = SOME entry_fn` >>
  `vs.vs_allocas = FEMPTY /\ vs.vs_vars = FEMPTY /\ vs.vs_fmp = vs.vs_initial_fmp`
    by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `!stk PG G tn fn i s. frame_reachable vs C stk PG G tn fn i s ==>
     guarded_frame_reachable vs C stk PG G tn fn i s` by
    metis_tac[frame_reachable_guarded] >>
  `!fn i s. raw_reachable vs C fn i s ==>
     inl_scoped_headroom_at (inl_restore_interior_at fn s) C fn i s` by
    fs[mem_inv_raw_reachable] >>
  `!stk PG G tn fn i s.
    frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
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
    frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
      vs C stk PG G tn fn i s /\ ~cut_safe_decode_stop G tn fn s ==>
    ptr_state_ok lo G tn fn i s /\
    (~rfp_cut_safe_at fn s ==> access_ok lo G (fn with fn_blocks := []) i s)` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_assum `!stk PG G tn fn i s. _ ==> access_ok _ _ _ _ _ /\ _`
       (qspecl_then [`stk`,`PG`,`G`,`tn`,`fn`,`i`,`s`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp[ptr_state_ok_def]) >>
  `ptr_discipline lo C vs /\ inliner_uncut_rfp_checked lo C vs` by
    (simp[ptr_discipline_def, inliner_uncut_rfp_checked_def] >> reverse conj_tac
     >- metis_tac[] >>
     qexists_tac `P` >> simp[] >> rpt gen_tac >> disch_tac >>
     `frame_reachable vs C stk PG G tn fn inst s` by
       metis_tac[frame_reachable_while_unrestricted] >>
     `guarded_frame_reachable vs C stk PG G tn fn inst s` by metis_tac[] >>
     drule_all_then strip_assume_tac inl_guarded_prefix_allocas >>
     simp[] >> Cases_on `decode_stop G tn fn s` >> simp[] >>
     `frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
        vs C stk PG G tn fn inst s` by
       (irule inl_reach_strengthen >> goal_assum (drule_at Any) >>
        simp[cut_safe_decode_stop_def]) >>
     `~cut_safe_decode_stop G tn fn s` by fs[cut_safe_decode_stop_def] >>
     metis_tac[]) >>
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
        >- (`frame_reachable_while (\G tn fn i s. ~cut_safe_decode_stop G tn fn s)
               vs C stk PG G tn fn i s` by
              (irule inl_reach_strengthen >> goal_assum (drule_at Any) >>
               simp[cut_safe_decode_stop_def]) >>
            Cases_on `cut_safe_decode_stop G tn fn s`
            >- (drule_all guarded_decode_stop_memory >> metis_tac[]) >>
            `access_ok lo G fn i s` by
              (qpat_assum `!stk PG G tn fn i s. frame_reachable_while _ vs C stk PG G tn fn i s /\
                 _ ==> ptr_state_ok lo G tn fn i s /\ _` drule_all >>
               simp[ptr_state_ok_def]) >>
            drule_all guarded_site_frame_restore_memory_at >> metis_tac[]) >>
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
  `taint_within D C vs` by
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
  simp[inliner_site_inv_at_def, mem_inv_raw_reachable] >> conj_tac
  >- (qexists_tac `lo` >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`P`,`W'`] >> simp[]
QED

Theorem inliner_scoped_site_inv_full:
  inliner_scoped_site_inv lo D C vs ist /\ o1_run_state_ok vs /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s) C vs ==>
  inliner_site_inv D C vs ist
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_site_inv_at_o1, inliner_scoped_site_inv_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inliner_scoped_site_inv_full_at))
QED

Theorem inl_scoped_site_inv:
  inline_at_site reach callee id C.ctx_functions ist = (fns,ist') /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
  inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
  inlined_frames_fit vs (C with ctx_functions := fns) /\
  inlined_dallocas_fit vs (C with ctx_functions := fns) /\
  mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
    (C with ctx_functions := fns) vs ==>
  inliner_site_inv D (C with ctx_functions := fns) vs ist'
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then (qx_choose_then `lo` assume_tac) inliner_site_inv_scoped >>
  drule_all_then assume_tac inl_scoped_site_inv_preserved >>
  drule_all_then ACCEPT_TAC inliner_scoped_site_inv_full
QED

Theorem inl_scoped_site_correct_at:
  !shape lo D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_scoped_site_inv_at shape lo D C vs ist /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) /\
    mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
      (C with ctx_functions := fns) vs ==>
    ctx_sim D C (C with ctx_functions := fns) vs vs /\
    inliner_scoped_site_inv_at shape lo D (C with ctx_functions := fns) vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t.
        run_context fuel' (C with ctx_functions := fns) vs =
          Abort Revert_abort t /\
        t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac inl_scoped_site_inv_preserved_at >>
  `inliner_shape_ok_at shape C /\ inliner_site_fresh C ist` by
    fs[inliner_scoped_site_inv_at_def] >>
  `inliner_shape_ok_at shape (C with ctx_functions := fns) /\
   fmp_free_ctx (C with ctx_functions := fns)` by fs[inliner_scoped_site_inv_at_def] >>
  drule_then assume_tac functionInlinerOriginTheory.inliner_shape_ctx_wf_at >>
  qpat_assum `inliner_shape_ok_at shape C`
    (MAP_EVERY assume_tac o CONJUNCTS o MATCH_MP inliner_shape_context_functions_at) >>
  `!fuel. terminates (run_context fuel C vs) ==>
     inl_target_result D (C with ctx_functions := fns) vs (run_context fuel C vs)` by
    (gen_tac >> disch_tac >> drule_all inl_site_layout_from_context_functions >> strip_tac
     >- (gvs[inl_target_result_def] >> qexists_tac `fuel` >> conj_tac
         >- (`(?post. run_context fuel C vs = Halt post) \/
               (?tag post. run_context fuel C vs = Abort tag post)` by
               (mp_tac (Q.INST [`r` |-> `run_context fuel C vs`]
                 (SPEC_ALL inl_context_result_cases_at)) >> simp[]) >>
             irule unit_result_rel_dead_result_rel >>
             simp[unit_result_rel_def, observable_equiv_def]) >>
         metis_tac[]) >>
     mp_tac (Q.INST [`C'` |-> `C with ctx_functions := fns`, `id` |-> `site_id`,
       `r` |-> `run_context fuel C vs`] (SPEC_ALL inl_scoped_splice_result_at)) >>
     simp[]) >>
  simp[ctx_sim_def] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp[inl_target_result_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[terminates_def, inl_target_result_def] >> metis_tac[]
QED

Theorem inl_scoped_site_correct:
  !D C vs reach callee site_id ist fns ist'.
    inline_at_site reach callee site_id C.ctx_functions ist = (fns, ist') /\
    MEM callee (reachable_ctx C).ctx_functions /\
    EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
    o1_run_state_ok vs /\ dead_wf D /\ inliner_site_inv D C vs ist /\
    inlined_frames_fit vs C /\ inlined_dallocas_fit vs C /\
    inlined_frames_fit vs (C with ctx_functions := fns) /\
    inlined_dallocas_fit vs (C with ctx_functions := fns) /\
    mem_inv (\ctx fn i s. inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn i s)
      (C with ctx_functions := fns) vs ==>
    ctx_sim D C (C with ctx_functions := fns) vs vs /\
    inliner_site_inv D (C with ctx_functions := fns) vs ist' /\
    !fuel s. run_context fuel C vs = Abort Revert_abort s ==>
      ?fuel' t.
        run_context fuel' (C with ctx_functions := fns) vs =
          Abort Revert_abort t /\
        t.vs_returndata = s.vs_returndata
Proof
  rpt gen_tac >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all_then assume_tac inl_scoped_site_inv >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_site_inv_def] >>
  `inliner_shape_ok (C with ctx_functions := fns) /\
   fmp_free_ctx (C with ctx_functions := fns)` by fs[inliner_site_inv_def] >>
  drule_then assume_tac inliner_shape_ctx_wf >>
  `!fuel. terminates (run_context fuel C vs) ==>
     inl_target_result D (C with ctx_functions := fns) vs (run_context fuel C vs)` by
    (gen_tac >> disch_tac >> drule_all inl_site_layout >> strip_tac
     >- (gvs[inl_target_result_def] >> qexists_tac `fuel` >> conj_tac
         >- (`(?post. run_context fuel C vs = Halt post) \/
               (?tag post. run_context fuel C vs = Abort tag post)` by
               (irule inl_context_result_cases >> simp[] >>
                qexistsl_tac [`C`,`fuel`,`vs`] >> simp[]) >>
             irule unit_result_rel_dead_result_rel >>
             simp[unit_result_rel_def, observable_equiv_def]) >>
         metis_tac[]) >>
     irule inl_scoped_splice_result >> simp[] >>
     qexistsl_tac [`C`,`fuel`,`site_id`,`ist`,`ist'`,`site`] >> simp[]) >>
  simp[ctx_sim_def] >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp[inl_target_result_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `fuel` mp_tac) >>
  simp[terminates_def, inl_target_result_def] >> metis_tac[]
QED
