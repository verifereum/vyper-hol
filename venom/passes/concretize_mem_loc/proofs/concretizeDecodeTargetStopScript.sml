Theory concretizeDecodeTargetStop
Ancestors
  o2PassContract[qualified]
  concretizePtrPairedPrefix concretizePtrPairedFields
  concretizeStepStructure concretizePtrChronologicalHistory concretizePtrOperationalOpcodes
  concretizePtrStructuralTrace concretizePtrStructuralTranscript
  ptrDiscipline decodeAbortDefs
  venomExecProofs venomExecSemantics venomInst venomWf contextCodegenRel
  list rich_list arithmetic o1PassContract venomPassSchedule unitMemInv
  unitTransformDefs concretizeMemLocDefs finite_map pred_set words

Theorem ptr_paired_decode_labels:
  o1_ctx_shape_at ShapeO2 C /\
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
    fs[o2PassContractTheory.o1_ctx_shape_at_def, o2PassContractTheory.o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >>
  qpat_x_assum `ptr_paired_code _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ptr_paired_code_def]) >>
  `fn_labels at.po_fn = fn_labels (concretize_function_with_positions (lp a.po_fn) a.po_fn)` by
    simp[fn_labels_def] >>
  fs[concretize_positions_labels]
QED
