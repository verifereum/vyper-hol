Theory concretizeDecodeCutStop
Ancestors
  o2ConcretizeSharedPilotScratch
  concretizeDecodeRelocation concretizeDecodeCutGhosts concretizeDecodeTargetStop concretizePtrDecodeCut
  concretizePtrPairedPrefix concretizePtrStructuralTrace concretizePtrStructuralTranscript
  concretizePtrChronologicalHistory ptrDiscipline
  o1PassContract venomPassSchedule unitMemInv venomWf venomExecProofs venomInst
  list rich_list arithmetic words

Theorem ptr_paired_prefix_decode_stop_relocated:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline F lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!n. max_live_eom C' = SOME n ==> n < 2 ** 254) /\
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                          (EL n h).po_fn (EL n h).po_state) done /\
  fixed_region_reserved lo C /\ EVERY pre_fmp_syntax_ok C.ctx_functions /\
  EVERY ssa_form C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  decode_stop at.po_prov at.po_taint at.po_fn at.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  imp_res_tac o1_ctx_shape_implies_o2 >>
  drule_all ptr_paired_decode_prefix_ghosts >> strip_tac >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule_all ptr_paired_decode_layout_witness >>
  disch_then (qx_choosel_then [`bb`, `bbt`, `layout_move`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all ptr_paired_decode_cursor_abort_prefix >> strip_tac >>
  drule_all ptr_paired_decode_labels >> strip_tac >>
  mp_tac (Q.INST [`a` |-> `a`, `at` |-> `at`, `lp` |-> `lp`, `bbt` |-> `bbt`,
    `TG` |-> `TG`, `layout_move` |-> `layout_move`] ptr_decode_stop_from_layout) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
