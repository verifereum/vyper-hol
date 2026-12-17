Theory fmpStageDallocaInput
Ancestors
  fmpStageRel fmpRestoreErase fmpRestoreEraseProps fmpAnalysisProps fmpStageFmpStepsRestorePosition
  venomExecSemantics unitTransformDefs passSimulationDefs list words finite_map
Overload ceil32[local] = “venomLayout$ceil32”

Theorem fmp_dalloca_source:
  inst.inst_opcode = DALLOCA /\ dalloca_no_wrap inst s /\
  step_inst k C inst s = r /\ terminates r ==>
  ?size_op sz out s1.
    inst.inst_operands = [size_op] /\ inst.inst_outputs = [out] /\
    eval_operand size_op s = SOME sz /\ r = OK s1 /\
    s1 = update_var out s.vs_fmp
      (s with vs_fmp := n2w (w2n s.vs_fmp + ceil32 (w2n sz))) /\
    w2n s.vs_fmp + ceil32 (w2n sz) < dimword (:256)
Proof
  strip_tac >>
  gvs[step_inst_non_invoke, step_inst_base_def, AllCaseEqs(), terminates_def] >>
  gvs[unitTransformDefsTheory.dalloca_no_wrap_def] >>
  simp[GSYM word_add_n2w, WORD_ADD_COMM]
QED

Theorem fmp_dalloca_lowered_needs:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = DALLOCA ==>
  ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp
Proof
  strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ectx = strip_ctx_dalloca_restores ctx` >>
  `analyze_fmp_context ectx = SOME infos /\
    lookup_function fn.fn_name ctx.ctx_functions = SOME fn` by
    fs[fmp_stage_lowered_def] >>
  `efn.fn_name = fn.fn_name /\ efn.fn_fmp_signature = NONE` by
    simp[Abbr `efn`, fmpRestoreEraseTheory.strip_dalloca_restores_def] >>
  `MEM efn ectx.ctx_functions` by
    (simp[Abbr `efn`, Abbr `ectx`, fmpRestoreEraseTheory.strip_ctx_dalloca_restores_def, MEM_MAP] >>
     qexists_tac `fn` >> metis_tac[venomInstTheory.lookup_function_MEM]) >>
  `MEM inst (fn_insts efn)` by
    simp[Abbr `efn`, fmpRestoreErasePropsTheory.strip_dalloca_restores_insts, MEM_FILTER] >>
  drule fmpAnalysisPropsTheory.analyze_fmp_context_valid >>
  simp[fmpAnalysisDefsTheory.fmp_info_valid_def] >> strip_tac >>
  `?targets info. fmp_function_targets ectx efn = SOME targets /\
    FLOOKUP infos fn.fn_name = SOME info /\
    fmp_join_target_info infos targets (fmp_direct_info efn) = SOME info` by
    metis_tac[] >>
  drule fmpAnalysisPropsTheory.fmp_join_target_info_needs_iff >>
  simp[fmpAnalysisDefsTheory.fmp_direct_info_def] >>
  metis_tac[fmp_scan_dalloca_needs]
QED
