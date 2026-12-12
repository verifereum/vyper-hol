Theory concretizePtrPairedEntryBlock
Ancestors
  concretizePtrPairedPrefix concretizePtrPairedFields concretizePtrOwnerPath
  list rich_list arithmetic

Theorem ptr_paired_entry_block:
  ptr_paired_prefix R lp positions lo vs C C'
    h a ht at done tokens registry births PT TG saved entries H calls ws ==>
  (ptr_owner_view 0 a).cf_state.vs_current_bb =
  (ptr_owner_view 0 at).cf_state.vs_current_bb
Proof
  strip_tac >>
  drule ptr_paired_prefix_endpoint >> strip_tac >>
  drule ptr_paired_prefix_callers >> strip_tac >>
  fs[ptr_paired_callers_def] >>
  Cases_on `a.po_stack = []`
  >- fs[ptr_owner_view_def, ptr_paired_cursor_def] >>
  qabbrev_tac `n = LENGTH a.po_stack - 1` >>
  `n < LENGTH a.po_stack` by
    (simp[Abbr `n`] >> Cases_on `a.po_stack` >> fs[]) >>
  `at.po_stack <> [] /\ LENGTH at.po_stack - 1 = n` by
    (fs[Abbr `n`] >> Cases_on `at.po_stack` >> fs[]) >>
  `LENGTH a.po_stack - 1 = n` by simp[Abbr `n`] >>
  simp[ptr_owner_view_def] >>
  `ptr_paired_call h ht done H (EL n a.po_stack) (EL n at.po_stack)
     (EL n saved) (EL n calls)` by (first_x_assum irule >> fs[]) >>
  Cases_on `EL n calls` >> rename1 `EL n calls = (si,ti)` >>
  fs[ptr_paired_call_def] >>
  qpat_x_assum `ptr_paired_frame (EL n a.po_stack) _`
    (strip_assume_tac o REWRITE_RULE[ptr_paired_frame_def]) >>
  qpat_x_assum `ptr_paired_frame (EL n at.po_stack) _`
    (strip_assume_tac o REWRITE_RULE[ptr_paired_frame_def]) >>
  drule ptr_paired_prefix_samples >>
  disch_then (strip_assume_tac o REWRITE_RULE[ptr_paired_samples_def, ptr_sample_list_def]) >>
  `ti < LENGTH ht` by decide_tac >>
  drule_all (Q.INST [`j` |-> `ti`] ptr_paired_prefix_alignment) >>
  simp[EL_APPEND_EQN, ptr_paired_cursor_def]
QED
