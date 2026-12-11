Theory decodeReadGuard
Ancestors
  unitMemInv contextPlanLayoutProps contextCodegenRel decodeAbortDefs words list pair arithmetic

Theorem generated_plan_decode_reads_disjoint:
  generate_context_plan ctx = SOME cpl /\
  n2w cpl.cp_initial_fmp = vs.vs_initial_fmp /\
  EVERY (\(off,len). len = 0 \/ off + len <= cpl.cp_max_static_eom \/
                     (w2n vs.vs_initial_fmp <= off /\ off + len <= w2n vs.vs_fmp))
    (inst_mem_ranges inst vs) ==>
  source_memory_reads_disjoint cpl inst vs
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule generate_context_plan_spill_gap >> strip_tac >>
  `w2n vs.vs_initial_fmp = cpl.cp_initial_fmp` by
    (qpat_assum `n2w _ = vs.vs_initial_fmp` (once_rewrite_tac o single o SYM) >>
     simp[w2n_n2w]) >>
  pure_rewrite_tac[source_memory_reads_disjoint_def, EVERY_MEM] >>
  gen_tac >> strip_tac >>
  rename1 `MEM rng (source_memory_read_ranges inst vs)` >> PairCases_on `rng` >>
  rename1 `MEM (off,len) (source_memory_read_ranges inst vs)` >> simp[] >>
  `MEM (off,len) (inst_mem_ranges inst vs)` by simp[inst_mem_ranges_def] >>
  qpat_x_assum `EVERY _ (inst_mem_ranges inst vs)`
    (mp_tac o Q.SPEC `(off,len)` o PURE_REWRITE_RULE [EVERY_MEM]) >>
  simp[] >> strip_tac >> gvs[] >> disj2_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `!r. MEM r cpl.cp_regions ==> _` (qspec_then `r` mp_tac) >>
  simp[] >> decide_tac
QED

Theorem decode_read_guard_disjoint:
  generate_context_plan ctx = SOME cpl /\
  n2w cpl.cp_initial_fmp = vs.vs_initial_fmp /\
  (decode_read_at fn inst vs ==>
   EVERY (\(off,len). len = 0 \/ off + len <= cpl.cp_max_static_eom \/
                     (w2n vs.vs_initial_fmp <= off /\ off + len <= w2n vs.vs_fmp))
     (inst_mem_ranges inst vs)) /\
  (decode_read_at fn inst vs \/ source_memory_reads_disjoint cpl inst vs) ==>
  source_memory_reads_disjoint cpl inst vs
Proof
  strip_tac >> irule generated_plan_decode_reads_disjoint >> metis_tac[]
QED
