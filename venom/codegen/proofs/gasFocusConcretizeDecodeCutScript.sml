Theory gasFocusConcretizeDecodeCut
Ancestors
  o1SafeUptoOf
  concretizePtrRow
  o2PassContract[qualified]
  concretizeAnalysisMetadataSchedule[qualified]
  decodeStopReach[qualified]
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

Theorem ptr_paired_decode_stop_relocated_upto:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    view C C' /\
  concretize_view_mems_kept view C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  o1_ptr_safe_upto_of fn_concretize_ptr_ok D lo n C vs /\ alloca_frontier_upto n C vs /\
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
  `ptr_discipline_upto_of F fn_concretize_ptr_ok lo n C vs` by fs[o1_ptr_safe_upto_of_def] >>
  drule_all focus_concretize_cut_ghost_endpoint_ptr_safe >> strip_tac >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule_all ptr_paired_decode_relocation_upto >>
  disch_then (qx_choose_then `bb` (qx_choose_then `bbt` (qx_choose_then `layout_move`
    (map_every assume_tac o CONJUNCTS)))) >>
  `in_decode_abort_prefix at.po_fn at.po_state` by
    (drule_all ptr_paired_decode_cursor_abort_prefix_upto >> simp[]) >>
  `ALL_DISTINCT (fn_labels at.po_fn)` by
    (drule_all ptr_paired_decode_labels >> simp[]) >>
  drule ptr_dalloca_ghost_sample_active_fields >> strip_tac >>
  `!v site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE` by
    (rpt gen_tac >> disch_then (fn value =>
      conj_tac
      >- qpat_assum `!v site. FLOOKUP at.po_prov v = SOME site ==>
                     FLOOKUP a.po_prov v = SOME site` (ACCEPT_TAC o C MATCH_MP value) >>
      qpat_assum `!v site. FLOOKUP at.po_prov v = SOME site ==>
                   FLOOKUP TG v = NONE` (ACCEPT_TAC o C MATCH_MP value))) >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
    `TG` |-> `TG`, `layout_move` |-> `layout_move`] ptr_decode_stop_from_layout) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
