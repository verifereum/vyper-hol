Theory functionInlinerSiteFitFreshVars
Ancestors
  functionInlinerSiteInv functionInlinerWf functionInlinerDefs
  contextCodegenRel o1LowerDloadOccurrence string list

Theorem inl_fit_reachable_var_fresh:
  inliner_site_fresh C ist /\ MEM fn (reachable_ctx C).ctx_functions /\
  MEM u (fn_all_vars fn) ==> u <> STRCAT (inline_prefix ist.is_inline_count) v
Proof
  strip_tac >>
  `~isPREFIX (inline_prefix ist.is_inline_count) u` by
    (irule inline_label_bound_fresh >>
     fs[inliner_site_fresh_def, EVERY_MEM, MEM_APPEND] >> metis_tac[]) >>
  metis_tac[isPREFIX_STRCAT]
QED
