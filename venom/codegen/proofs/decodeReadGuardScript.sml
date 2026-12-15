Theory decodeReadGuard
Ancestors
  unitMemInv contextPlanLayoutProps contextCodegenRel decodeAbortDefs words list pair arithmetic

Theorem decode_read_guard_disjoint:
  generate_context_plan ctx = SOME cpl /\
  n2w cpl.cp_initial_fmp = vs.vs_initial_fmp /\
  (decode_read_at fn inst vs ==>
   EVERY (\(off,len). len = 0 \/ off + len <= cpl.cp_max_static_eom \/
                     w2n vs.vs_initial_fmp <= off)
     (inst_mem_ranges inst vs)) /\
  (decode_read_at fn inst vs \/ source_memory_reads_disjoint cpl inst vs) ==>
  source_memory_reads_disjoint cpl inst vs
Proof
  strip_tac >> Cases_on `decode_read_at fn inst vs` >> fs[] >>
  drule generate_context_plan_spill_gap >> strip_tac >>
  `w2n vs.vs_initial_fmp = cpl.cp_initial_fmp` by
    (qpat_assum `n2w _ = vs.vs_initial_fmp` (once_rewrite_tac o single o SYM) >>
     simp[w2n_n2w]) >>
  irule bounded_inst_mem_reads_disjoint >>
  qexistsl_tac [`cpl.cp_max_static_eom`, `cpl.cp_initial_fmp`] >>
  fs[] >> metis_tac[]
QED
