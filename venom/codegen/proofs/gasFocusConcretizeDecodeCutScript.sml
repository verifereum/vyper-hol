Theory gasFocusConcretizeDecodeCut
Ancestors
  concretizePtrDecodeCut concretizeDecodeRun concretizeDecodeAnchor concretizeDecodeSuffix
  concretizeDecodeRelocation concretizeDecodeTargetStop
  gasFocusConcretizeGhostCutHistory concretizePtrDallocaGhostInterface
  concretizePtrPlacementBounds concretizeStepStructure
  concretizePtrPairedPrefix concretizePtrParamShape concretizePtrPairedFields
  concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrChronologicalHistory concretizePtrPrefixLedger
  concretizePtrAllocationOwnership concretizePtrOwnerSeeds
  concretizePtrLedgerAlignment concretizePtrRequestHistory concretizePtrTaintContent
  concretizePtrStagePlacements concretizePtrStageBounds concretizePtrSharedFields
  gasFocusConcretizeHistoricalCut gasFocusConcretizeCutActualWrite o1SafeUpto
  o1PassContract venomPassSchedule venomWf unitMemInv decodeAbortDefs
  ptrDiscipline venomInst venomState venomExecSemantics finite_map option
  words pred_set rich_list list arithmetic

Theorem ptr_decode_live_owner[local]:
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  ptr_ledger_erases floor births TG a.po_prov /\
  FLOOKUP a.po_prov v = SOME (b,sz) /\ FLOOKUP TG v = SOME (token,aid) ==>
  ?d. d <= LENGTH a.po_stack /\
      EL (LENGTH a.po_stack - d) tokens = token /\
      FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz)
Proof
  strip_tac >>
  `FLOOKUP births (token,aid) = SOME (b,sz)` by
    (qpat_assum `ptr_ledger_erases _ _ _ _`
       (mp_tac o Q.SPEC `v` o CONJUNCT1 o REWRITE_RULE [ptr_ledger_erases_def]) >>
     simp[ptr_owner_erases_def]) >>
  drule_all ptr_live_birth_owner_cache >> metis_tac[]
QED

Theorem ptr_decode_same_tag_upto[local]:
  ptr_source_ownership vs C h a tokens registry births PT TG saved /\
  ptr_ledger_erases (dyn_floor C vs) births TG a.po_prov /\
  ptr_observation_reachable vs C a /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  vs.vs_allocas = FEMPTY /\ gas_cut n vs a.po_state /\
  FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
  0 < sz ==> FLOOKUP TG u = FLOOKUP TG v
Proof
  strip_tac >>
  `!w. FLOOKUP a.po_prov w = SOME (b,sz) ==>
    (FLOOKUP TG w = NONE ==> dyn_floor C vs <= b) /\
    (!token aid. FLOOKUP TG w = SOME (token,aid) ==>
      ?d. d <= LENGTH a.po_stack /\
        EL (LENGTH a.po_stack - d) tokens = token /\
        FLOOKUP (ptr_owner_view d a).cf_state.vs_allocas aid = SOME (b,sz))` by
    (rpt strip_tac
     >- (qpat_assum `ptr_ledger_erases _ _ _ _`
           (mp_tac o Q.SPEC `w` o CONJUNCT1 o REWRITE_RULE [ptr_ledger_erases_def]) >>
         simp[ptr_owner_erases_def]) >>
     drule_all ptr_decode_live_owner >> simp[]) >>
  `!w. FLOOKUP a.po_prov w = SOME (b,sz) /\ IS_SOME (FLOOKUP TG w) ==>
    b + sz <= dyn_floor C vs` by
    (rpt strip_tac >>
     Cases_on `FLOOKUP TG w` >> fs[] >>
     PairCases_on `x` >>
     qpat_assum `!w. FLOOKUP a.po_prov w = SOME (b,sz) ==> _`
       (qspec_then `w` mp_tac) >>
     simp[] >> strip_tac >>
     drule_all ptr_cut_owner_below_floor >> simp[]) >>
  `ptr_active_alloc_geometry (a.po_state :: MAP (\f. f.cf_state) a.po_stack)` by
    (fs[ptr_observation_reachable_def] >> metis_tac[ptr_frame_alloc_geometry]) >>
  mp_tac (Q.INST [`floor` |-> `dyn_floor C vs`, `a` |-> `a`, `TG` |-> `TG`,
    `tokens` |-> `tokens`, `b` |-> `b`, `sz` |-> `sz`, `u` |-> `u`, `v` |-> `v`]
    (INST_TYPE [alpha |-> ``:num``] ptr_decode_same_tag_from_layout)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Theorem ptr_paired_decode_relocation_upto[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  ?bb bbt move.
    ptr_paired_cursor lp a at /\
    (!v. FLOOKUP TG v = NONE ==> move v = FST (THE (FLOOKUP a.po_prov v))) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> FLOOKUP TG u = FLOOKUP TG v) /\
    (!v. ~retpc_var a.po_fn v ==> ~retpc_var at.po_fn v) /\
    lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
    lookup_block at.po_state.vs_current_bb at.po_fn.fn_blocks = SOME bbt /\
    get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
    (!prefix tail. DROP a.po_state.vs_inst_idx bb.bb_instructions = prefix ++ tail /\
      EVERY (\i. MEM i.inst_opcode [MLOAD; ILOAD; SHA3] \/
                  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT) prefix ==>
      ?tail'. DROP at.po_state.vs_inst_idx bbt.bb_instructions = prefix ++ tail') /\
    (!v b sz. FLOOKUP a.po_prov v = SOME (b,sz) ==>
      (move v = b \/ move v + sz < dimword (:256)) /\
      (b + sz < 2 ** 254 ==> move v + sz < 2 ** 254)) /\
    (!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
      0 < sz ==> move u = move v) /\
    (!v. ~retpc_var a.po_fn v /\ op_taint a.po_taint (Var v) = {} ==>
      lookup_var v at.po_state =
        OPTION_MAP (reloc_var_val a.po_prov move v) (lookup_var v a.po_state)) /\
    (!v. ~retpc_var a.po_fn v /\ IS_SOME (lookup_var v a.po_state) ==>
      IS_SOME (lookup_var v at.po_state)) /\
    at.po_state.vs_labels = a.po_state.vs_labels /\
    at.po_state.vs_call_ctx = a.po_state.vs_call_ctx /\
    at.po_state.vs_returndata = a.po_state.vs_returndata /\
    at.po_state.vs_code = a.po_state.vs_code /\
    at.po_state.vs_data_section = a.po_state.vs_data_section
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ptr_paired_memory_endpoint >> strip_tac >>
  drule ptr_paired_memory_placements >> strip_tac >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  drule ptr_chrono_history_reachable >> strip_tac >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_assum `ptr_observation_reachable _ _ _` (mp_tac o REWRITE_RULE
       [ptr_observation_reachable_def]) >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  drule_all ptr_decode_cursor_prefix >> strip_tac >>
  `EVERY (\f. EVERY inst_wf (fn_insts f)) C.ctx_functions` by
    metis_tac[o1_ctx_shape_instructions_wf] >>
  `a.po_state.vs_gas_readings = at.po_state.vs_gas_readings` by
    (fs[ptr_paired_sample_def] >>
     drule ptr_history_content_control >>
     simp[ptr_taint_control_def, concretizePtrOpaqueRetpcTheory.ptr_core_shared_def, ptr_shared_fields_def]) >>
  `gas_cut n vs a.po_state` by fs[gas_cut_def] >>
  `vs.vs_allocas = FEMPTY` by fs[unitTransformDefsTheory.o1_initial_state_ok_def] >>
  drule_all ptr_source_ownership_erases_upto >> strip_tac >>
  `!u v b sz. FLOOKUP a.po_prov u = SOME (b,sz) /\ FLOOKUP a.po_prov v = SOME (b,sz) /\
    0 < sz ==> FLOOKUP TG u = FLOOKUP TG v` by
    (rpt strip_tac >> irule ptr_decode_same_tag_upto >> rpt (goal_assum (drule_at Any))) >>
  drule_all ptr_decode_relocation_witness >> strip_tac >>
  qexistsl_tac [`bb`, `bbt`, `move`] >>
  simp[Excl "EXP"]
QED

Theorem ptr_paired_decode_cursor_read_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3] ==>
  decode_read_at at.po_fn at.po_inst at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_decode_relocation_upto >> strip_tac >>
  drule_all ptr_decode_cursor_relocated_read >> simp[]
QED

Theorem ptr_paired_decode_cursor_abort_prefix_upto[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  ptr_discipline_upto lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  in_decode_abort_prefix at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `MEM a.po_inst.inst_opcode [MLOAD; ILOAD; SHA3]`
  >- (drule_all ptr_paired_decode_cursor_read_upto >>
      simp[decode_read_at_def, in_decode_abort_prefix_def] >> metis_tac[]) >>
  drule_all ptr_paired_decode_relocation_upto >> strip_tac >>
  `pure_decode_run (DROP at.po_state.vs_inst_idx bbt.bb_instructions) at.po_state` by
    (irule decode_stop_relocated_pure_run >>
     qexistsl_tac [`a.po_prov`, `bb`, `a.po_fn`, `a.po_inst`,
                   `move`, `a.po_state`, `a.po_taint`] >>
     simp[Excl "EXP"]) >>
  simp[in_decode_abort_prefix_def, decode_abort_prefix_at_def] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  `get_instruction bbt at.po_state.vs_inst_idx =
     SOME (EL at.po_state.vs_inst_idx bbt.bb_instructions)` by simp[get_instruction_def] >>
  drule_all decode_suffix_pure_head >>
  fs[pure_decode_opcode_def, operand_only_opcode_def]
QED

Theorem ptr_paired_decode_stop_relocated_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  o1_ptr_safe_upto D lo n C vs /\ alloca_frontier_upto n C vs /\
  gas_cut n vs at.po_state /\ fixed_region_reserved lo C /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\
  max_live_eom C' = SOME eom /\ (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\i. ~in_revert_forward (EL i h).po_fn (EL i h).po_state) done /\
  EVERY (\i. ~decode_stop (EL i h).po_prov (EL i h).po_taint
    (EL i h).po_fn (EL i h).po_state) done /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
  decode_stop at.po_prov at.po_taint at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_discipline_upto lo n C vs` by fs[o1_ptr_safe_upto_def] >>
  drule_all focus_concretize_cut_ghost_endpoint_ptr_safe >> strip_tac >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule_all ptr_paired_decode_relocation_upto >>
  disch_then (qx_choose_then `bb` (qx_choose_then `bbt` (qx_choose_then `layout_move`
    (map_every assume_tac o CONJUNCTS)))) >>
  `in_decode_abort_prefix at.po_fn at.po_state` by
    (drule_all ptr_paired_decode_cursor_abort_prefix_upto >> simp[]) >>
  `ALL_DISTINCT (fn_labels at.po_fn)` by
    (drule_all ptr_paired_decode_labels >> simp[]) >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (drule ptr_paired_memory_transcript >> strip_tac >>
     drule ptr_structural_transcript_erasure >> strip_tac >>
     drule ptr_structural_trace_source >> strip_tac >>
     drule ptr_chrono_history_reachable >> simp[ptr_observation_reachable_def] >>
     simp[Once frame_reachable_cases] >> metis_tac[]) >>
  qpat_assum `ptr_dalloca_ghost_sample lo _ _ births _ a at`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [ptr_dalloca_ghost_sample_def, ptr_dalloca_ghost_compare_def]) >>
  `!op. op_taint at.po_taint op SUBSET op_taint a.po_taint op` by
    metis_tac[ptr_dalloca_ghost_vars_op_taint] >>
  `!v site. FLOOKUP at.po_prov v = SOME site ==> FLOOKUP a.po_prov v = SOME site` by
    fs[ptr_dalloca_ghost_vars_def] >>
  PURE_ONCE_REWRITE_TAC [decode_stop_def] >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac
  >- (rpt strip_tac >> irule venomExecProofsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
    `TG` |-> `TG`, `layout_move` |-> `layout_move`] ptr_decode_reloc_ok_from_layout) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])) >>
  disch_then ACCEPT_TAC
QED
