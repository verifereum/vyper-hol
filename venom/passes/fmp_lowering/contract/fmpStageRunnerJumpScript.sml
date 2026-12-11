Theory fmpStageRunnerJump
Ancestors
  fmpStageBlockSimEntryAssembly fmpStageBlockSimCode fmpStageOpCode
  fmpStageRunnerFacts fmpStageOpBase concretizeLayoutEntryFlags
  o1LowerDloadSourceEntry o1PassContract fmpStageRel fmpStageRelWithMarks contextCodegenRel
  ptrDiscipline venomExecProofs venomExecSemantics venomWf venomState venomInst
  analysisSimDefs passSimulationDefs unitTransformDefs words list

fun unw th = SIMP_RULE bool_ss [] (GEN_ALL th);

Theorem fmp_runner_jump:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_result D C C' vs (w2n vs'.vs_initial_fmp) (w2n fmp) eom
    stk PG fn ts (OK se) (OK te) /\
  terminates (run_blocks k C fn se) ==>
  ?ns1 ninst nG ntn nsm nlo tp n nt1 nbb.
    enters_block fn se ns1 /\ active_inst fn ninst ns1 /\
    frame_reachable vs C stk PG nG ntn fn ninst ns1 /\
    fmp_stage_rel_with_marks D C' nsm (w2n vs'.vs_initial_fmp) (w2n fmp) eom F
      stk PG nG ntn fn ns1 nlo nt1 ts /\
    enters_block fn' te tp /\ n <= 1 /\
    (!m. fmp_target_run m C' fn.fn_name tp n nt1) /\
    (!m. exec_block m C' nbb tp = exec_block m C' nbb nt1) /\
    lookup_block te.vs_current_bb fn'.fn_blocks = SOME nbb /\
    nt1.vs_current_bb = te.vs_current_bb
Proof
  simp[Once fmp_stage_result_def] >> strip_tac >>
  `fn'' = fn'` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `fn'' = fn'` SUBST_ALL_TAC >>
  `~vs.vs_halted` by fs[fmp_stage_ctx_def, o1_initial_state_ok_def] >>
  `~sb.vs_halted` by metis_tac[concretizeLayoutEntryFlagsTheory.layout_reachable_frame_flags] >>
  `terminates (step_inst kb C bi sb)` by simp[terminates_def] >>
  `MEM bi.inst_opcode [JMP; JNZ; DJMP]` by simp[] >>
  drule fmp_stage_rel_with_marks_imp >> strip_tac >>
  drule_all (unw fmp_stage_jump_step) >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmp_stage_target_shape >> strip_tac >>
  `inst' = bi'` by metis_tac[active_inst_unique] >>
  `se = jump_to lbl sb /\ te = jump_to lbl tb` by metis_tac[TypeBase.one_one_of ``:exec_result``] >>
  qpat_x_assum `te = _` SUBST_ALL_TAC >>
  qpat_x_assum `se = _` SUBST_ALL_TAC >>
  drule_all ld_terminating_run_entry >> strip_tac >>
  drule_all_then
    (qx_choosel_then [`u`,`n`,`t1`,`next_lo`,`bt`] (MAP_EVERY assume_tac o CONJUNCTS))
    (unw fmp_stage_block_entry_prefix_with_marks) >>
  `frame_reachable vs C stk PG (entry_prov fn (jump_to lbl sb) G)
     (entry_taint_vars fn (jump_to lbl sb) tn) fn i s1` by
    (irule frame_reachable_block >> simp[] >>
     qexistsl_tac [`kb`,`bi`,`sb`] >> simp[is_terminator_def]) >>
  `t1.vs_current_bb = lbl /\ u.vs_current_bb = lbl` by
    (qpat_assum `fmp_stage_rel_with_marks _ _ _ _ _ _ F _ _ _ _ _ s1 next_lo t1 _`
       (strip_assume_tac o MATCH_MP fmp_stage_rel_lowered o MATCH_MP fmp_stage_rel_with_marks_imp) >>
     fs[enters_block_def, jump_to_def] >>
     imp_res_tac eval_phis_preserves_current_bb >>
     qpat_x_assum `s1 = _` SUBST_ALL_TAC >> fs[]) >>
  qexistsl_tac [`s1`,`i`,`entry_prov fn (jump_to lbl sb) G`,
    `entry_taint_vars fn (jump_to lbl sb) tn`,`sm`,`next_lo`,`u`,`n`,`t1`,`bt`] >>
  simp[jump_to_def] >> gen_tac >>
  (qpat_x_assum `n = 0 \/ u.vs_inst_idx + n < LENGTH bt.bb_instructions` strip_assume_tac
   >- (qpat_x_assum `n = 0` SUBST_ALL_TAC >>
       qpat_assum `!kf. fmp_target_run kf _ _ _ 0 _`
         (qspec_then `m` (SUBST1_TAC o MATCH_MP fmp_target_run_zero)) >>
       simp[]) >>
   `exec_block m C' bt u = exec_block m C' bt t1` by
     (irule fmp_target_run_exec_block >>
      qexistsl_tac [`fn'`,`n`,`fn.fn_name`] >> fs[]) >>
   fs[])
QED
