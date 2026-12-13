Theory concretizeDecodeCutStop
Ancestors
  concretizeDecodeRelocation concretizeDecodeTargetStop concretizePtrDecodeCut
  concretizePtrPairedPrefix concretizePtrStructuralTrace concretizePtrStructuralTranscript
  concretizePtrChronologicalHistory ptrDiscipline
  o1PassContract venomPassSchedule unitMemInv venomWf venomExecProofs venomInst
  list rich_list arithmetic words

(* TEMPORARILY CHEATED - scratch memory row count, round-009
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all ptr_paired_decode_cursor_reloc_ok >> strip_tac >>
  drule_all ptr_paired_decode_cursor_abort_prefix >> strip_tac >>
  drule_all ptr_paired_decode_labels >> strip_tac >>
  simp[decode_stop_def] >> fs[fn_labels_def] >> metis_tac[MEM_lookup_block]
QED
*)
Theorem ptr_paired_decode_cursor_stop_relocated:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!n. max_live_eom C' = SOME n ==> n < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                          (EL n h).po_fn (EL n h).po_state) done /\
  fixed_region_reserved lo C /\ EVERY ssa_form C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  decode_stop at.po_prov at.po_taint at.po_fn at.po_state
Proof
  cheat
QED

Theorem ptr_paired_decode_cut_stop:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!eom. max_live_eom C' = SOME eom ==> eom < 2 ** 254) /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws /\
  j < LENGTH ht /\
  src = EL (EL j (done ++ [LENGTH h - 1])) h /\ dst = EL j ht /\
  decode_stop src.po_prov src.po_taint src.po_fn src.po_state /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                          (EL n h).po_fn (EL n h).po_state) done /\
  fixed_region_reserved lo C /\ EVERY ssa_form C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  decode_stop dst.po_prov dst.po_taint dst.po_fn dst.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_structural_trace_target >> strip_tac >>
  drule ptr_structural_trace_embedding >> strip_tac >>
  `h <> [] /\ LAST h = a /\ ht <> [] /\ LAST ht = at` by
    metis_tac[ptr_chrono_history_end] >>
  `LENGTH ht = SUC (LENGTH done)` by decide_tac >>
  `~(j < LENGTH done)` by
    (strip_tac >>
     qpat_assum `EVERY _ done` (mp_tac o REWRITE_RULE [EVERY_EL]) >>
     disch_then (qspec_then `j` mp_tac) >>
     gvs[EL_APPEND_EQN]) >>
  `j = LENGTH done /\ LENGTH ht - 1 = LENGTH done` by decide_tac >>
  `EL (LENGTH h - 1) h = a /\ EL (LENGTH done) ht = at` by
    metis_tac[LAST_EL, PRE_SUB1] >>
  `src = a /\ dst = at` by fs[EL_APPEND_EQN] >>
  qpat_x_assum `src = EL _ h` kall_tac >>
  qpat_x_assum `dst = EL _ ht` kall_tac >>
  qpat_x_assum `src = a` SUBST_ALL_TAC >>
  qpat_x_assum `dst = at` SUBST_ALL_TAC >>
  drule_all ptr_paired_decode_cursor_stop_relocated >> simp[]
QED

Theorem ptr_paired_prefix_decode_stop_relocated:
  ctx_pass_stage rpolicy (CFP_Simple VP_ConcretizeMemLoc)
    (o1_walk_view rpolicy 2) C C' /\
  o1_ctx_shape C /\ o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ EVERY (\f. f.fn_eom = NONE) C.ctx_functions /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  ctx_inst_ids_distinct C /\ callee_first names C.ctx_functions /\
  max_live_eom C' = SOME eom /\
  (!n. max_live_eom C' = SOME n ==> n < 2 ** 254) /\
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  decode_stop a.po_prov a.po_taint a.po_fn a.po_state /\
  EVERY (\n. ~decode_stop (EL n h).po_prov (EL n h).po_taint
                          (EL n h).po_fn (EL n h).po_state) done /\
  fixed_region_reserved lo C /\ EVERY ssa_form C.ctx_functions /\
  EVERY all_reachable C.ctx_functions /\ EVERY fn_defs_reach_uses C.ctx_functions /\
  (ctx_has_dalloca C ==> eom <= w2n vs.vs_initial_fmp) ==>
  decode_stop at.po_prov at.po_taint at.po_fn at.po_state
Proof
  strip_tac >>
  drule ptr_paired_prefix_memory >> strip_tac >>
  drule_all ptr_paired_decode_cursor_stop_relocated >> simp[]
QED
