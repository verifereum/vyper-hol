(*
 * LowerDload against the O1 pass contract: the output keeps raw memory
 * safety on its reachable states.
 * Kept in its own theory so its proof can be worked on apart from the
 * other rows; o1ContractLowerDloadStage assembles them.
 *
 * TOP-LEVEL:
 *   lower_dload_stage_mem
 *)
Theory o1ContractLowerDloadMem
Ancestors
  o1ContractLowerDload o1PassContract ptrDiscipline unitMemInv
  lowerDloadDefs venomPassSchedule list lowerDloadRawCoverage lowerDloadCurrentSafety
  lowerDloadPtrStatic

Triviality ld_decode_tail_current_raw:
  get_instruction bb s.vs_inst_idx = SOME inst /\
  pure_decode_run (DROP s.vs_inst_idx bb.bb_instructions) s /\
  s.vs_alloca_next < 2 ** 254 /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  raw_mem_ok C fn inst s
Proof
  strip_tac >>
  `s.vs_alloca_next < dimword (:256)` by
    (fs[wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  drule_all ld_pure_decode_head >>
  qpat_x_assum `s.vs_alloca_next < dimword (:256)` mp_tac >>
  qpat_x_assum `w2n s.vs_initial_fmp <= w2n s.vs_fmp` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  Cases_on `inst.inst_opcode` >>
  simp[decodeAbortDefsTheory.pure_decode_opcode_def,
       decodeAbortDefsTheory.operand_only_opcode_def, raw_mem_ok_def,
       unitTransformDefsTheory.inst_mem_ok_in_fn_def,
       unitTransformDefsTheory.inst_mem_below_frontiers_def,
       unitTransformDefsTheory.dalloca_no_wrap_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]
QED

(* The output's reachable states keep raw memory safety. *)
Theorem lower_dload_stage_mem_static:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ (o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs) /\
    o1_src_inv D C vs /\ callee_first names C.ctx_functions ==>
    mem_inv raw_mem_ok C' vs
Proof
  rpt strip_tac >>
  drule_all lowerDloadStageAmbientTheory.ld_stage_ambient_static >> strip_tac >>
  `mem_inv raw_mem_ok C vs` by fs[o1_src_inv_def] >>
  RULE_ASSUM_TAC BETA_RULE >>
  rewrite_tac[mem_inv_raw_reachable] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `ctx_has_dalloca C' ==> ctx_has_dalloca C` by
    metis_tac[lower_dload_stage_no_dalloca] >>
  drule_all (BETA_RULE ld_raw_coverage_fixed_static) >>
  disch_then (fn th =>
    mp_tac (REWRITE_RULE [DISJ_ASSOC] th)) >>
  disch_then (DISJ_CASES_THEN2 assume_tac strip_assume_tac)
  >- suspend "owned_or_forward"
  >> drule_all ld_decode_tail_current_raw >> simp[]
QED
Resume lower_dload_stage_mem_static[owned_or_forward]:
  irule (BETA_RULE ld_owned_or_forward_current_raw_static) >>
  goal_assum (drule_at Any) >>
  drule_all (BETA_RULE ld_raw_fixed_ambient_static) >> strip_tac >>
  qpat_x_assum `!fn. MEM fn C.ctx_functions ==> _` drule >>
  simp[] >> strip_tac >> simp[] >>
  qpat_x_assum `!fn. MEM fn C.ctx_functions ==> (_ /\ _) /\ _` drule >>
  simp[] >> strip_tac >> simp[]
QED

Finalise lower_dload_stage_mem_static

Theorem lower_dload_stage_mem:
  !rpolicy D view C C' vs names.
    ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
    dead_wf D /\ o1_ctx_shape C /\ o1_run_state_ok vs /\
    o1_src_inv D C vs /\ callee_first names C.ctx_functions ==>
    mem_inv raw_mem_ok C' vs
Proof
  rpt strip_tac >> irule lower_dload_stage_mem_static >>
  gvs[o1_run_state_ok_def] >> metis_tac[]
QED
