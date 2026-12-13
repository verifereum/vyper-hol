Theory createMovedReadTrial
Ancestors
  o1ComposeSupport
  o1ContractCfgNorm
  o1PassContract
  unitMemInv
  contextPlanLayoutProps
  contextCodegenRel
  decodeAbortDefs
  venomPassDispatcher
  venomPassSchedule
  venomState
  stackPlanGen
  asmSem
  words
  list
  arithmetic

Theorem moved_read_bytes_in_spill_layout:
  lowered_mem_fact eom C func inst pre_read /\
  ~in_revert_forward func pre_read /\ ~decode_read_at func inst pre_read /\
  (!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==>
       eom <= r.sr_spill_base /\ r.sr_spill_end <= w2n pre_read.vs_initial_fmp) /\
  (!op. MEM op inst.inst_operands ==> eval_operand op t = eval_operand op pre_read) /\
  t.vs_memory = pre_read.vs_memory /\
  context_memory_rel cpl t.vs_memory a.as_memory ==>
  source_memory_reads_disjoint cpl inst t /\
  !off len j. MEM (off,len) (source_memory_read_ranges inst t) /\ j < len ==>
    read_byte (off + j) a.as_memory = read_byte (off + j) pre_read.vs_memory
Proof
  strip_tac >>
  drule_then assume_tac supply_read_ranges_cong >>
  `source_memory_reads_disjoint cpl inst pre_read` by
    (fs[lowered_mem_fact_def] >> drule_all lowered_reads_disjoint >> simp[]) >>
  `source_memory_reads_disjoint cpl inst t` by
    gvs[source_memory_reads_disjoint_def] >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  gvs[context_memory_rel_def] >>
  sym_tac >> qpat_x_assum `!i. ~context_spill_byte _ i ==> _` irule >>
  CCONTR_TAC >> fs[context_spill_byte_def] >>
  fs[source_memory_reads_disjoint_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges inst pre_read) ==> _`
    (qspecl_then [`off`, `len`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (DISJ_CASES_THEN2 assume_tac (qspec_then `r` mp_tac))
  >- fs[] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `j < len` mp_tac >>
  qpat_x_assum `r.sr_spill_base <= _` mp_tac >>
  qpat_x_assum `_ < r.sr_spill_end` mp_tac >>
  rpt (pop_assum (K all_tac)) >> decide_tac
QED

Theorem dft_moved_read_bytes_outside_spills:
  ctx_pass_stage policy (CFP_Simple VP_DFT) view C C' /\
  generate_context_plan C' = SOME cpl /\ o1_lowered_inv C initial /\
  cpl.cp_initial_fmp = w2n pre_read.vs_initial_fmp /\
  raw_reachable initial C func inst pre_read /\
  ~in_revert_forward func pre_read /\ ~decode_read_at func inst pre_read /\
  (!op. MEM op inst.inst_operands ==> eval_operand op t = eval_operand op pre_read) /\
  t.vs_memory = pre_read.vs_memory /\
  context_memory_rel cpl t.vs_memory a.as_memory ==>
  source_memory_reads_disjoint cpl inst t /\
  !off len j. MEM (off,len) (source_memory_read_ranges inst t) /\ j < len ==>
    read_byte (off + j) a.as_memory = read_byte (off + j) pre_read.vs_memory
Proof
  strip_tac >>
  drule_then assume_tac (SIMP_RULE (srw_ss())
    [fn_pass_tag_def, fn_pass_static_layout_effect_def]
    (Q.INST [`pass` |-> `CFP_Simple VP_DFT`] ctx_pass_stage_max_live_eom)) >>
  drule generate_context_plan_spill_gap >> strip_tac >>
  fs[o1_lowered_inv_def, mem_inv_raw_reachable] >>
  `eom = cpl.cp_max_static_eom` by metis_tac[optionTheory.SOME_11] >>
  `lowered_mem_fact cpl.cp_max_static_eom C func inst pre_read` by fs[] >>
  `!r. MEM r cpl.cp_regions /\ r.sr_spill_base < r.sr_spill_end ==>
     cpl.cp_max_static_eom <= r.sr_spill_base /\
     r.sr_spill_end <= w2n pre_read.vs_initial_fmp` by metis_tac[] >>
  drule_all_then strip_assume_tac moved_read_bytes_in_spill_layout >>
  fs[] >> first_assum ACCEPT_TAC
QED
