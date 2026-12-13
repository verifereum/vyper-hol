Theory concretizeDecodeCutGhosts
Ancestors
  concretizeDecodeCutCallers concretizeDecodeCutForwarding
  concretizePtrDallocaGhostHistory concretizePtrDallocaGhostInterface
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrChronologicalHistory
  concretizePtrStructuralTrace concretizePtrStructuralTranscript concretizePtrEventEmbedding
  ptrDiscipline contextCodegenRel o1PassContract venomPassSchedule unitMemInv
  list finite_map pred_set words arithmetic

Theorem ptr_paired_decode_cursor_ghosts:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                          (EL n h).po_fn (EL n h).po_state) done /\
  fixed_region_reserved lo C /\ EVERY ssa_form C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  (!op. op_taint at.po_taint op SUBSET op_taint a.po_taint op) /\
  (!v site. FLOOKUP at.po_prov v = SOME site ==>
    FLOOKUP a.po_prov v = SOME site /\ FLOOKUP TG v = NONE) /\
  (!v site. FLOOKUP TG v = NONE /\ FLOOKUP a.po_prov v = SOME site ==>
    FLOOKUP at.po_prov v = SOME site)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_memory_decode_no_forwarding >> strip_tac >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_callers >> strip_tac >>
  `ptr_paired_prefix R lp positions lo vs C C'
     h a ht at done tokens registry births PT TG saved entries H calls ws` by
    simp[ptr_paired_prefix_memory_iff] >>
  mp_tac ptr_dalloca_ghost_history_endpoint >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `ptr_dalloca_ghost_sample lo (dyn_floor C vs) FEMPTY births
    (\token aid. F) a at`
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [ptr_dalloca_ghost_sample_def, ptr_dalloca_ghost_compare_def]) >>
  `!op. op_taint at.po_taint op SUBSET op_taint a.po_taint op` by
    metis_tac[ptr_dalloca_ghost_vars_op_taint] >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qpat_assum `ptr_dalloca_ghost_vars _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [ptr_dalloca_ghost_vars_def]) >>
  simp[]
QED
