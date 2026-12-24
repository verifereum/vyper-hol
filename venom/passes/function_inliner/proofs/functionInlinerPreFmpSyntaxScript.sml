Theory functionInlinerPreFmpSyntax
Ancestors
  functionInlinerSnapshotFoldShape
  functionInlinerDallocaClone functionInlinerSiteLayout functionInlinerSiteShape functionInlinerDefs
  fmpRestoreEraseProps fmpRestoreCheck icfOutputsSingle
  o2FunctionInlinerContract o2PassContract functionInlinerContract unitShapeDefs venomWf venomInst list pred_set

Triviality inline_one_site_pre_fmp_syntax:
  inline_one_site caller callee site ist = SOME (out,ist') /\
  pre_fmp_syntax_ok caller /\ pre_fmp_syntax_ok callee /\ fn_inst_wf out /\
  icf_outputs_single_def {DALLOCA} out ==>
  pre_fmp_syntax_ok out
Proof
  strip_tac >> irule pre_fmp_syntax_ok_intro >> rpt strip_tac >>
  `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> JMP /\ i.inst_opcode <> PHI` by
    gvs[pre_fmp_opcode_def] >>
  `i.inst_opcode = SETFMP` by
    (drule_all inline_one_site_opcode_origin >> metis_tac[pre_fmp_syntax_ok_opcode]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
  `i.inst_outputs = []` by (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  simp[] >>
  drule_all inline_one_site_nonsynth_origin >> strip_tac
  >- (drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
      `MEM alloc (fn_insts caller)` by metis_tac[MEM_FILTER, MEM] >>
      `MEM alloc (fn_insts out)` by metis_tac[inline_one_site_retains_dalloca] >>
      qexistsl_tac [`v`, `alloc`] >> simp[] >>
      metis_tac[icf_outputs_single_def_writer_filter, IN_SING, MEM]) >>
  `j.inst_opcode = SETFMP` by simp[] >>
  drule_all pre_fmp_syntax_ok_restore >> strip_tac >>
  `MEM alloc (fn_insts callee)` by metis_tac[MEM_FILTER, MEM] >>
  drule_all inline_one_site_keeps_cloned_dalloca_fields >>
  simp[inline_inst_fields_def, clone_instruction_def,
       clone_operand_def] >> strip_tac >>
  qexists_tac `copy` >> simp[] >>
  metis_tac[icf_outputs_single_def_writer_filter, IN_SING, MEM]
QED

Theorem inline_at_site_pre_fmp_syntax_o2:
  inline_at_site reach callee site C.ctx_functions ist = (fns,ist') /\
  inliner_shape_ok_at ShapeO2 C /\ inliner_site_fresh C ist /\
  MEM callee (reachable_ctx C).ctx_functions /\
  EVERY (\nm. fcg_is_reachable (fcg_analyze C) nm) reach /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY pre_fmp_syntax_ok (reachable_ctx C).ctx_functions ==>
  EVERY pre_fmp_syntax_ok (reachable_ctx (C with ctx_functions := fns)).ctx_functions
Proof
  strip_tac >>
  drule_all inline_at_site_shape_ok_o2 >> strip_tac >>
  drule_all inline_at_site_dalloca_single_writers >> strip_tac >>
  simp[EVERY_MEM] >> rpt strip_tac >>
  rename1 `pre_fmp_syntax_ok out` >>
  drule_all inline_at_site_reachable_origin_at >>
  strip_tac >- metis_tac[EVERY_MEM] >>
  irule inline_one_site_pre_fmp_syntax >>
  `fn_inst_wf out` by
    (fs[inliner_shape_ok_at_def, o1_ctx_shape_at_def, o1_fn_shape_at_def, reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
     metis_tac[]) >>
  metis_tac[EVERY_MEM]
QED

Theorem function_inliner_ctx_pre_fmp_syntax_o2:
  inliner_shape_ok_at ShapeO2 C /\
  EVERY (icf_outputs_single_def {DALLOCA}) (reachable_ctx C).ctx_functions /\
  EVERY (\fn. EVERY (\l. ~isPREFIX "inl" l) (fn_labels fn ++ fn_all_vars fn))
    (reachable_ctx C).ctx_functions /\
  EVERY pre_fmp_syntax_ok (reachable_ctx C).ctx_functions ==>
  EVERY pre_fmp_syntax_ok (reachable_ctx (function_inliner_ctx threshold C)).ctx_functions
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.INST [`R` |-> `\A. EVERY pre_fmp_syntax_ok A.ctx_functions`]
    function_inliner_ctx_reachable_invariant_o2)) >>
  simp[] >> impl_tac
  >- (rpt gen_tac >> strip_tac >> drule_all inline_at_site_pre_fmp_syntax_o2 >> simp[]) >>
  simp[]
QED
