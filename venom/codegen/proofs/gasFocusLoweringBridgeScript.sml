Theory gasFocusLoweringBridge
Ancestors
  o2ConcretizeSharedPilotScratch
  concretizeAnalysisMetadataSchedule[qualified]
  gasFocusConcretizeCutFrameAccess gasFocusConcretizeCutFrameSupport
  gasFocusConcretizeCutTaintWithin gasFocusLayoutStaticPrefixEvents
  gasFocusFmpCutFieldMemory gasFocusFmpCutFieldEvents concretizeStageShape
  concretizeStageBlockEnd o1LowerDloadClosure ptrDiscipline pointerConfinedDefs list
  o1ComposeSupport gasFocusConcretizeCutCoverage o1PassContract o1SafeUpto
  unitTransformDefs lowerDloadDefs unitMemInv venomPassSchedule venomPassDispatcher
  o1SafeUptoOf concretizePtrRow

(* C2 and C3 share the raw filling. C4 uses the corresponding lowered
   root, while the finite GAS prefix can use a different fuel at each stage. *)
Theorem focus_lowering_cut_bridge:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C2 C3 /\
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (o1_walk_view rpolicy 3) C3 C4 /\
  o1_ctx_shape C2 /\ o1_ctx_shape C3 /\ o1_ctx_shape C4 /\ o1_pre 3 C3 C4 /\
  o1_initial_state_ok root4 /\ root4.vs_fmp = root4.vs_initial_fmp /\
  code_layout_valid root4 /\
  w2n root4.vs_initial_fmp <= w2n fmp /\
  root3 = root4 with <|vs_fmp := fmp; vs_initial_fmp := fmp|> /\
  dead_wf D /\
  o1_ptr_safe_upto D lo n C2 root3 /\
  mem_inv (\ctx fn inst s. gas_cut n root3 s ==> dload_headroom_ok ctx fn inst s) C2 root3 /\
  (!fn inst s. raw_reachable root3 C2 fn inst s /\ gas_cut n root3 s ==>
    raw_mem_ok C2 fn inst s /\ dload_offset_ok C2 fn inst s) /\
  alloca_frontier_upto n C2 root3 /\
  EVERY ssa_form C2.ctx_functions /\ EVERY all_reachable C2.ctx_functions /\
  EVERY fn_defs_reach_uses C2.ctx_functions /\ ctx_inst_ids_distinct C2 /\
  callee_first names C2.ctx_functions /\
  max_live_eom C3 = SOME eom /\
  fmp_variant_room (SOME fmp) C4 root4 /\
  C2.ctx_entry = SOME nm /\ lookup_function nm C2.ctx_functions = SOME fn2 /\
  fn_entry_label fn2 = SOME lbl /\
  n <= LENGTH (gas_events_blocks fuel2 C2 fn2 (root3 with <|vs_prev_bb := NONE; vs_current_bb := lbl;
    vs_inst_idx := 0|>)) ==>
  mem_inv (\ctx fn inst u. gas_cut n root4 u ==> lowered_mem_fact eom ctx fn inst u)
    C4 root4 /\
  ?fn4 fuel4.
    C4.ctx_entry = SOME nm /\ lookup_function nm C4.ctx_functions = SOME fn4 /\
    fn_entry_label fn4 = SOME lbl /\
    n <= LENGTH (gas_events_blocks fuel4 C4 fn4 (root4 with <|vs_prev_bb := NONE; vs_current_bb := lbl;
      vs_inst_idx := 0|>)) /\
    TAKE n (gas_events_blocks fuel4 C4 fn4 (root4 with <|vs_prev_bb := NONE; vs_current_bb := lbl;
      vs_inst_idx := 0|>)) =
      TAKE n (gas_events_blocks fuel2 C2 fn2 (root3 with <|vs_prev_bb := NONE; vs_current_bb := lbl;
        vs_inst_idx := 0|>))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `o1_initial_state_ok root3 /\ root3.vs_fmp = root3.vs_initial_fmp /\
   code_layout_valid root3` by
    (simp[] >> gvs[o1_initial_state_ok_def, code_layout_valid_def]) >>
  `EVERY (o1_fn_row 3) C3.ctx_functions` by fs[o1_pre_def] >>
  `EVERY (\fn. fn.fn_eom = NONE) C2.ctx_functions /\ fmp_free_ctx C2` by
    fs[o1_ptr_safe_upto_def] >>
  drule_all_then assume_tac concretize_stage_ssa_form >>
  `EVERY (\fn. EXISTS (\i. i.inst_opcode = SETFMP /\ pre_fmp_syntax_ok fn)
       (fn_insts fn) ==> affine_pointer_ops fn (ptr_roots (K {}) fn)) C2.ctx_functions` by
    (qpat_assum `o1_ptr_safe_upto D lo n C2 root3`
       (strip_assume_tac o REWRITE_RULE [o1_ptr_safe_upto_def, ptr_discipline_upto_def]) >>
     simp[EVERY_MEM] >> rpt strip_tac >>
     `fn_ptr_ok P fn` by fs[EVERY_MEM] >>
     irule affine_pointer_ops_empty_roots >>
     qexists_tac `P` >> fs[fn_ptr_ok_def]) >>
  drule_all_then assume_tac concretize_stage_fmp_free >>
  drule_all_then assume_tac concretize_stage_callee_first >>
  `max_live_eom C4 = SOME eom` by
    (`max_live_eom C4 = max_live_eom C3` by
       (irule ctx_pass_stage_max_live_eom >> goal_assum (drule_at Any) >>
        simp[fn_pass_static_layout_effect_def, fn_pass_tag_def]) >>
     metis_tac[]) >>
  drule_all_then assume_tac fmp_variant_room_raw_eom >>
  `eom < 2 ** 254` by
    (qpat_assum `fmp_variant_room (SOME fmp) C4 root4` mp_tac >>
     simp[NoAsms, fmp_variant_room_def, Excl "EXP"] >> strip_tac >>
     qpat_assum `!e. max_live_eom C4 = SOME e ==> _`
       (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  `eom <= w2n root3.vs_initial_fmp` by simp[] >>
  `(ctx_has_dalloca C2 ==> eom <= w2n root3.vs_initial_fmp)` by simp[] >>
  `concretize_view_mems_kept (o1_walk_view rpolicy 2) C3` by
    simp[concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept] >>
  imp_res_tac o1_ctx_shape_implies_o2 >>
  imp_res_tac o1_ptr_safe_upto_implies_of >>
  imp_res_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] o1_ptr_safe_upto_of_mono)
    (Q.GENL [`P`,`fn`] fn_ptr_ok_concretize_ptr_ok)) >>
  drule_all_then (assume_tac o CONJUNCT1) focus_concretize_cut_fields_cut_headroom >>
  drule_all_then assume_tac focus_concretize_cut_taint_within >>
  mp_tac (Q.INST [`C` |-> `C2`, `C'` |-> `C3`, `vs` |-> `root3`,
    `view` |-> `o1_walk_view rpolicy 2`]
    focus_concretize_cut_frame_access_block) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >>
  `!fn inst s. raw_reachable root3 C3 fn inst s /\ gas_cut n root3 s ==>
     dalloca_no_wrap inst s` by
    (qpat_assum `mem_inv _ C3 root3` (mp_tac o PURE_REWRITE_RULE [mem_inv_raw_reachable]) >>
     simp[NoAsms, static_mem_ok_def] >> metis_tac[]) >>
  `!stk PG G tn fn inst s.
      frame_reachable F root3 C3 stk PG G tn fn inst s /\ gas_cut n root3 s ==>
      (frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
         root3 C3 stk PG G tn fn inst s /\ ~decode_stop G tn fn s ==>
       access_ok eom G fn inst s /\ taint_ok fn tn inst s) /\
      allocas_from eom s /\ (ctx_has_dalloca C3 ==> allocas_below_fmp s) /\
      (?P. fn_static_ptr_ok P fn /\ (inst.inst_opcode <> SETFMP ==> ptr_use_static_ok P (fn_pv P fn) inst) /\
           FDOM G SUBSET fn_pv P fn)` by
    (rpt gen_tac >> strip_tac >>
     drule_all_then strip_assume_tac focus_concretize_cut_frame_support_ptr_safe >>
     (rpt conj_tac >| [
       strip_tac >>
       qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ _ _ _ _ _ _ _ _ _ /\ _ /\ _ ==> _ /\ _`
         (drule_all_then (fn th => ACCEPT_TAC (CONJ (cj 1 th) (cj 2 th)))),
       first_assum ACCEPT_TAC,
       first_assum ACCEPT_TAC,
       qexists_tac `P` >> simp[]])) >>
  qabbrev_tac `s3 = root3 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  qabbrev_tac `s4 = root4 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `s3 = root3 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> /\
   s4 = root4 with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` by
    simp[Abbr `s3`, Abbr `s4`] >>
  `ctx_has_dalloca C2 ==> ?m. max_live_eom C3 = SOME m /\ m <= w2n root3.vs_initial_fmp` by simp[] >>
  `?fuel3 fn3. C3.ctx_entry = SOME nm /\
     lookup_function nm C3.ctx_functions = SOME fn3 /\ fn_entry_label fn3 = SOME lbl /\
     n <= LENGTH (gas_events_blocks fuel3 C3 fn3 s3) /\
     TAKE n (gas_events_blocks fuel3 C3 fn3 s3) = TAKE n (gas_events_blocks fuel2 C2 fn2 s3)` by
    (irule focus_layout_stage_prefix_events_static >>
     rpt (goal_assum (drule_at Any)) >> conj_tac
     >- (qx_gen_tac `ending` >> strip_tac >>
         `ending = eom` by metis_tac[optionTheory.SOME_11] >>
         qpat_assum `fmp_variant_room (SOME fmp) C4 root4`
           (mp_tac o PURE_REWRITE_RULE [fmp_variant_room_def]) >>
         simp[]) >>
     metis_tac[]) >>
  `!entry src. C3.ctx_entry = SOME entry /\
       lookup_function entry C3.ctx_functions = SOME src ==>
       !l ending. FLOOKUP src.fn_bb_eom l = SOME ending ==> ending <= eom` by
    (rpt strip_tac >> drule_all (PURE_REWRITE_RULE
      [concretizeAnalysisMetadataScheduleTheory.concretize_o1_walk_view_mems_kept, AND_CLAUSES]
      (Q.INST [`view` |-> `o1_walk_view rpolicy 2`] concretize_stage_block_end_le_max_live)) >> simp[]) >>
  `!stk PG G tn fn inst s.
      frame_reachable F root3 C3 stk PG G tn fn inst s /\ gas_cut n root3 s ==>
      !entry src bound.
        C3.ctx_entry = SOME entry /\ lookup_function entry C3.ctx_functions = SOME src /\
        FLOOKUP src.fn_bb_eom
          (if stk = [] then s.vs_current_bb else (LAST stk).cf_state.vs_current_bb) = SOME bound ==>
        bound <= eom /\
        (frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
           root3 C3 stk PG G tn fn inst s /\ ~decode_stop G tn fn s ==>
         access_ok bound G fn inst s)` by
    (rpt strip_tac >- metis_tac[] >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ _ _ _ _ _ _ _ _ _ /\ _ /\ _ ==> _ /\ _`
       (drule_all_then (drule_all_then ACCEPT_TAC o cj 3))) >>
  `!l ending. FLOOKUP fn3.fn_bb_eom l = SOME ending ==> ending <= eom` by
    metis_tac[] >>
  conj_tac >- (drule_all focus_fmp_cut_target_memory_fields >> simp[]) >>
  `!stk PG G tn fn inst s.
      frame_reachable F root3 C3 stk PG G tn fn inst s /\ gas_cut n root3 s ==>
      (frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
         root3 C3 stk PG G tn fn inst s /\ ~decode_stop G tn fn s ==>
       access_ok eom G fn inst s /\ taint_ok fn tn inst s) /\
      (?P. fn_static_ptr_ok P fn /\ FDOM G SUBSET fn_pv P fn /\
           (inst.inst_opcode <> SETFMP ==> ptr_use_static_ok P (fn_pv P fn) inst))` by metis_tac[] >>
  mp_tac (Q.INST [`rp` |-> `rpolicy`, `C3` |-> `C3`, `C4` |-> `C4`,
    `v` |-> `root4`, `vs` |-> `root3`, `fmp` |-> `fmp`, `eom` |-> `eom`,
    `D` |-> `D`, `n` |-> `n`, `names` |-> `names`, `name` |-> `nm`,
    `fn` |-> `fn3`, `lbl` |-> `lbl`, `s3` |-> `s3`, `s4` |-> `s4`,
    `fuel` |-> `fuel3`] focus_fmp_cut_prefix_events_fields) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `fn4` strip_assume_tac) >>
  `C4.ctx_entry = SOME nm` by
    (qpat_assum `ctx_pass_stage _ _ _ C3 C4`
       (mp_tac o REWRITE_RULE [ctx_pass_stage_def]) >> simp[]) >>
  qexistsl [`fn4`, `fuel4`] >> asm_rewrite_tac[]
QED
