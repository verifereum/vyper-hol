Theory requestCutConcretizeGhosts
Ancestors
  lowerDloadDefs unitTransformDefs
  concretizePtrDallocaGhostHistory concretizePtrDallocaGhostInterface
  concretizePtrStructuralTranscript concretizePtrStructuralTrace
  concretizePtrChronologicalHistory concretizePtrEventEmbedding
  concretizePtrPairedPrefix o1PassContract list arithmetic

Theorem request_cut_concretize_ghost_masks:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C Ct /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\
  EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ fixed_region_reserved lo C /\ ptr_discipline F lo C vs /\
  EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\ ctx_inst_ids_distinct C /\
  callee_first names C.ctx_functions /\ EVERY all_reachable C.ctx_functions /\
  EVERY fn_defs_reach_uses C.ctx_functions /\ max_live_eom Ct = SOME eom /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) /\
  EVERY (\n. ~in_revert_forward (EL n h).po_fn (EL n h).po_state) done /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                         (EL n h).po_fn (EL n h).po_state) done ==>
  at.po_taint.t_stor SUBSET a.po_taint.t_stor /\
  at.po_taint.t_trans SUBSET a.po_taint.t_trans
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`C'` |-> `Ct`] ptr_dalloca_ghost_history_endpoint) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  fs[ptr_dalloca_ghost_sample_def, ptr_dalloca_ghost_compare_def]
QED
