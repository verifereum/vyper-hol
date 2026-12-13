Theory concretizeDecodeTargetStop
Ancestors
  concretizePtrPairedPrefix concretizePtrPairedFields
  concretizeStepStructure concretizePtrChronologicalHistory concretizePtrOperationalOpcodes
  concretizePtrStructuralTrace concretizePtrStructuralTranscript
  ptrDiscipline decodeAbortDefs
  venomExecProofs venomExecSemantics venomInst venomWf contextCodegenRel
  list rich_list arithmetic o1PassContract venomPassSchedule unitMemInv
  unitTransformDefs concretizeMemLocDefs finite_map pred_set words

Theorem ptr_while_chrono_snoc[local]:
  ptr_chrono_history vs C h a /\ ptr_chrono_step C a b /\
  EVERY (\a. Q a.po_prov a.po_taint a.po_fn a.po_inst a.po_state) (FRONT h) /\
  Q a.po_prov a.po_taint a.po_fn a.po_inst a.po_state ==>
  ?ht. ptr_chrono_history vs C ht b /\
       EVERY (\a. Q a.po_prov a.po_taint a.po_fn a.po_inst a.po_state) (FRONT ht)
Proof
  strip_tac >>
  qexists_tac `h ++ [b]` >>
  conj_tac >- metis_tac[ptr_chrono_history_rules] >>
  drule ptr_chrono_history_end >> strip_tac >>
  simp[FRONT_APPEND] >>
  qpat_assum `h <> []` (fn th =>
    ONCE_REWRITE_TAC [GSYM (MATCH_MP APPEND_FRONT_LAST th)]) >>
  simp[EVERY_APPEND]
QED

Theorem ptr_while_has_chrono_history:
  !Q vs ctx stk PG G tn fn inst s.
    frame_reachable_while Q vs ctx stk PG G tn fn inst s ==>
    ?h. ptr_chrono_history vs ctx h (ptr_observe stk PG G tn fn inst s) /\
        EVERY (\a. Q a.po_prov a.po_taint a.po_fn a.po_inst a.po_state) (FRONT h)
Proof
  ho_match_mp_tac frame_reachable_while_ind >> rpt conj_tac
  >- (rpt strip_tac >>
      qexists_tac `[ptr_observe [] [] FEMPTY entry_taint fn inst s]` >>
      simp[] >> irule (cj 1 ptr_chrono_history_rules) >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  irule ptr_while_chrono_snoc >>
  rpt (goal_assum (drule_at Any)) >>
  simp[ptr_observe_def] >>
  metis_tac[SIMP_RULE (srw_ss()) [ptr_observe_def] ptr_chrono_step_rules]
QED

Theorem ptr_paired_decode_labels:
  o1_ctx_shape C /\
  ptr_paired_memory_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H ws ==>
  ALL_DISTINCT (fn_labels at.po_fn)
Proof
  strip_tac >>
  drule ptr_paired_memory_endpoint >> strip_tac >>
  drule ptr_paired_memory_transcript >> strip_tac >>
  drule ptr_structural_transcript_erasure >> strip_tac >>
  drule ptr_structural_trace_source >> strip_tac >>
  drule ptr_chrono_history_reachable >> strip_tac >>
  `MEM a.po_fn C.ctx_functions` by
    (fs[ptr_observation_reachable_def] >> metis_tac[ptr_frame_context_membership]) >>
  `ALL_DISTINCT (fn_labels a.po_fn)` by
    fs[o1_ctx_shape_def, o1_fn_shape_def, wf_function_def, EVERY_MEM] >>
  qpat_x_assum `ptr_paired_code _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ptr_paired_code_def]) >>
  `fn_labels at.po_fn = fn_labels (concretize_function_with_positions (lp a.po_fn) a.po_fn)` by
    simp[fn_labels_def] >>
  fs[concretize_positions_labels]
QED
