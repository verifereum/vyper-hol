(* The two O2 linear row contracts, with their split lemmas in the
   SimplifyCFG and FmpLowering theories. *)
Theory o2WalkLinearSplitsScratch
Ancestors
  o2FnRowCheck fnScheduleRowContract o2PassContract o1PassContract
  o2UnitShapeDefs o2UnitShapeProps unitShapeDefs dretDesugarDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunner irSupply
  o2WalkCertIntro o2WalkStepWrappers o2WalkFirstRepeat o2WalkSimplifyCfg
  o2RowSimplifyCfg o2RowLabelAdd o2RowReachable o2ScfgDjumpSccpRow
  simplifyCfgDefs simplifyCfgCorrectness simplifyCfgPhiProps o1ContractSimplifyCfg
  o2RowPreFmp fmpStepBridge
  fmpStepContract fmpStepMakeSsa fmpStepOpaque fmpStepRetpcShape fmpStepShape
  fmpStepRestrictions fmpRestoreEraseShape fmpRestoreEraseSsa
  fmpAnalysisDefs fmpLowerDefs fmpRestoreCheck cfgWf venomWf venomInst list

Theorem o2_walk_simplify_cfg_linear:
  !rp. rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 0 rp
       (CFP_Simple VP_SimplifyCFG)
Proof
  gen_tac >> irule o2_walk_step_linear >>
  simp[o2_fn_passes_def, rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  drule_all_then strip_assume_tac o2_simplify_cfg_structural >>
  mp_tac (Q.SPECL [`0`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_SimplifyCFG`] o2_walk_first_repeat_facts) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  `MEM (CFP_Simple VP_SimplifyCFG) o2_fn_passes` by simp[o2_fn_passes_def] >>
  drule_all_then assume_tac o2_walk_step_memtop_absent >>
  qpat_x_assum `o2_fn_row 0 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def, Excl "isPREFIX"]) >>
  `wf_function fn /\ fn_inst_wf fn /\ fn_shape_ok_at ShapeO2 fn /\
   first_block_no_preds fn` by fs[o1_fn_shape_at_components] >>
  drule_all_then assume_tac simplify_cfg_fn_ok_no_phi >>
  drule_all_then assume_tac o2_simplify_cfg_no_late_params >>
  drule_all_then assume_tac o2_simplify_cfg_pre_fmp_syntax_ok_defs_reach >>
  drule_all_then assume_tac o2_simplify_cfg_no_alloca_names >>
  drule_all_then assume_tac simplify_cfg_preserves_defs_reach_uses_at >>
  drule_then assume_tac simplify_cfg_establishes_all_reachable >>
  drule_then assume_tac simplify_cfg_fn_no_phi >>
  drule_then assume_tac (SIMP_RULE (srw_ss()) [GSYM simplify_cfg_fn_def]
    o2_simplify_cfg_no_label_second_add) >>
  drule_then SUBST_ALL_TAC simplify_cfg_pass_step_function >>
  simp[o2_fn_row_def, Excl "isPREFIX"]
QED

Theorem o2_walk_fmp_lowering_linear:
  !rp. rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp 37 rp
       (CFP_Simple VP_FmpLowering)
Proof
  gen_tac >> irule o2_walk_step_linear >>
  simp[o2_fn_passes_def, rows_step_contract_with_shape_def] >>
  rpt gen_tac >> strip_tac >>
  drule_all_then assume_tac walk_step_input_shape >>
  mp_tac (Q.SPECL [`observed`, `s`, `fn`, `out`]
    (REWRITE_RULE [o1_step_contract_with_shape_def]
      (Q.INST [`shape` |-> `ShapeO2`, `rpolicy` |-> `rp`]
        fmp_step_contract_with_shape))) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.SPECL [`37`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_FmpLowering`] o2_walk_first_repeat_facts) >>
  simp[o2_fn_passes_def] >> strip_tac >>
  `MEM (CFP_Simple VP_FmpLowering) o2_fn_passes` by simp[o2_fn_passes_def] >>
  drule_all_then assume_tac o2_walk_step_memtop_absent >>
  qpat_x_assum `o2_fn_row 37 fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def]) >>
  drule_all_then strip_assume_tac fmp_fn_pass_step_ssa_input_facts >>
  drule_all_then assume_tac o2_fmp_lowering_all_reachable >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`ALLOCA`, `CFP_Simple VP_FmpLowering`,
        `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     simp[EVAL ``TAKE 18 (DROP 37 o2_fn_passes)``]) >>
  drule_then (assume_tac o CONJUNCT1) fmp_fn_pass_step_result >>
  drule_then assume_tac fmp_lower_function_canonical_param_prefix >>
  `fmp_lower_function_with_restores observed.cu_context s fn =
      SOME (out.fpo_function,out.fpo_supply)` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[fn_pass_step_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  drule_all_then assume_tac (SIMP_RULE (srw_ss()) [] o2_fmp_lowering_no_label_second_add) >>
  simp[o2_fn_row_def] >> first_assum ACCEPT_TAC
QED
