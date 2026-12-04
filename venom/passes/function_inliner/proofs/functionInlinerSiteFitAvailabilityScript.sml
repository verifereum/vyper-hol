Theory functionInlinerSiteFitAvailability
Ancestors
  functionInlinerSiteRun venomState finite_map pred_set list option

(* Availability depends on variable domains, not on the bound values. *)
Theorem inl_fit_available_extend:
  !v s t s' t' outs.
    inl_available v s t /\ s'.vs_labels = s.vs_labels /\
    t'.vs_labels = t.vs_labels /\
    FDOM s'.vs_vars SUBSET (FDOM s.vs_vars UNION set outs) /\
    (FDOM t.vs_vars UNION set (MAP v outs)) SUBSET FDOM t'.vs_vars ==>
    inl_available v s' t'
Proof
  simp[inl_available_def, lookup_var_def, IS_SOME_EXISTS, flookup_thm,
       SUBSET_DEF] >>
  metis_tac[MEM_MAP_f]
QED
