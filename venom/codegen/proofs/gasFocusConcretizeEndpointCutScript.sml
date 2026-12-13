Theory gasFocusConcretizeEndpointCut
Ancestors
  concretizePtrPairedPrefix concretizePtrStructuralTranscript
  concretizePtrStructuralTrace concretizePtrDeletedGapHistory
  concretizePtrChronologicalHistory concretizePtrSourceOwnership
  concretizePtrRequestHistory concretizePtrTaintContent
  concretizePtrPairedFields concretizePtrSharedFields concretizePtrOpaqueRetpc
  concretizeLayoutCutSafe o1SafeUpto

(* The paired endpoint retains readings even though request histories differ. *)
Theorem ptr_paired_endpoint_readings:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws ==>
  a.po_state.vs_gas_readings = at.po_state.vs_gas_readings
Proof
  strip_tac >> drule ptr_paired_prefix_endpoint >> strip_tac >>
  fs[ptr_paired_sample_def] >> drule ptr_history_content_control >>
  simp[ptr_taint_control_def, ptr_core_shared_def, ptr_shared_fields_def]
QED

(* Localize bounded source safety at the paired target's current cut. *)
Theorem ptr_paired_endpoint_cut_safety:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  ptr_discipline_upto lo n C vs /\ gas_cut n vs at.po_state ==>
  frame_reachable vs C a.po_stack a.po_params a.po_prov a.po_taint
    a.po_fn a.po_inst a.po_state /\
  gas_cut n vs a.po_state /\
  (frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s) vs C
      a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state /\
   ~decode_stop a.po_prov a.po_taint a.po_fn a.po_state ==>
   access_ok lo a.po_prov a.po_fn a.po_inst a.po_state /\
   taint_ok a.po_fn a.po_taint a.po_inst a.po_state) /\
  allocas_from lo a.po_state /\
  (ctx_has_dalloca C ==> allocas_below_fmp a.po_state)
Proof
  strip_tac >>
  drule ptr_paired_endpoint_readings >> strip_tac >>
  `gas_cut n vs a.po_state` by fs[gas_cut_def] >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_ownership >> strip_tac >>
  drule ptr_gap_ownership_history >> strip_tac >>
  drule ptr_chrono_history_reachable >>
  simp[ptr_observation_reachable_def] >> strip_tac >>
  drule_all frame_reachable_allocas_upto >> strip_tac >>
  simp[] >> strip_tac >>
  drule_all ptr_discipline_upto_at >> simp[]
QED

Theorem ptr_paired_endpoint_while:
  ptr_paired_prefix R lp positions lo vs C Ct
    h a ht at done tokens registry births PT TG saved entries H calls ws /\
  EVERY (\i. ~decode_stop (EL i h).po_prov (EL i h).po_taint
    (EL i h).po_fn (EL i h).po_state) done ==>
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C a.po_stack a.po_params a.po_prov a.po_taint a.po_fn a.po_inst a.po_state
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ptr_paired_prefix_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_chrono_history_end >> strip_tac >>
  `LENGTH h - 1 < LENGTH h /\ EL (LENGTH h - 1) h = a` by
    (Cases_on `h` >> fs[listTheory.LAST_EL, arithmeticTheory.PRE_SUB1]) >>
  drule (Q.INST [`n` |-> `LENGTH h - 1`] (SPEC_ALL ptr_structural_trace_source_while)) >> simp[]
QED
