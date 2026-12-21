Theory o2WalkCleanupContracts
Ancestors
  o2WalkFirstRepeat
  o2WalkAffine o2WalkAssign o2WalkRemoveUnused o2WalkCse
  o2WalkStepWrappers o2WalkCertIntro o2WalkCert o2FnRowCheck
  o2RowPseudos o2RowPreFmp o2RowLabelAdd
  o2DseSyntax o2ScfgOpcodeAbsenceEarly o2ScfgDjumpSccpRow
  fnScheduleRowContract o2PassContract o1PassContract o2UnitShapeDefs o2UnitShapeProps
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  affineFoldingWfSsa affineFoldingDefs assignElimPassProofs assignElimStructure assignElimPreserve
  assignElimDefs removeUnusedDefs removeUnusedCarries cseDefs cseWfSsa
  cseReachability cfgReachability venomWeakSsaDefs
  venomWf venomInst list

fun solve_row_from source = drule_all_then (fn th => mp_tac th >> simp[] >> NO_TAC) source

val unfold_walk_rows =
  qpat_x_assum `o2_fn_row _ fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def, Excl "isPREFIX"]) >>
  asm_simp_tac (srw_ss()) [o2_fn_row_def, Excl "isPREFIX"]

Triviality o2_walk_affine_shared:
  MEM k [3; 14; 46] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_AffineFolding)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_AffineFolding`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_walk_cert_affine >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `out.fpo_function = af_transform_function fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_AffineFolding`,
       `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def, Excl "isPREFIX"]) >>
  qpat_x_assum `out.fpo_function = _` (fn th => SUBST_ALL_TAC th >> assume_tac th) >>
  qpat_x_assum `MEM k [3; 14; 46]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  unfold_walk_rows >> rpt conj_tac >>
  FIRST [
    solve_row_from (SPEC_ALL o2_affine_folding_pre_fmp_syntax_ok),
    solve_row_from (SPEC_ALL o2_affine_folding_no_late_params),
    solve_row_from (SPEC_ALL o2_affine_folding_pseudos_prefix),
    solve_row_from (SPEC_ALL o2_affine_folding_canonical_params),
    solve_row_from (SIMP_RULE (srw_ss()) [] o2_affine_folding_no_label_second_add),
    solve_row_from (SPEC_ALL af_preserves_wf_ssa),
    solve_row_from af_preserves_all_reachable,
    solve_row_from walk_cert_no_alloca_names,
    solve_row_from (SIMP_RULE (srw_ss()) []
      (Q.INST [`op` |-> `ALLOCA`] scfg_opcode_absence_affine))]
QED

Theorem o2_walk_affine_linear_steps:
  MEM k [3; 14; 46] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_AffineFolding)
Proof
  strip_tac >> irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_affine_shared]
QED

Theorem o2_walk_affine_table_step:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 46 rp (CFP_Simple VP_AffineFolding)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_affine_shared]
QED

Triviality o2_walk_assign_shared:
  MEM k [7; 13; 18; 20; 31; 34; 51; 53] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_AssignElimination)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_AssignElimination`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_walk_cert_assign_elimination >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `out.fpo_function = assign_elim_function fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `wf_function fn /\ fn_inst_wf fn /\ EVERY (inst_shape_ok_at ShapeO2) (fn_insts fn)` by
    fs[o1_fn_shape_at_def, fn_shape_ok_at_components] >>
  `assign_elim_pin_label_safe fn` by simp[assign_elim_pin_shape_o2_label_safe] >>
  `fn_cfg_edge (assign_elim_function fn) = fn_cfg_edge fn` by
    (irule pin_cfg_edge >> fs[assign_elim_pin_label_safe_def] >> first_assum ACCEPT_TAC) >>
  `ssa_weak fn` by
    (`wf_ssa fn \/ ssa_weak fn` suffices_by metis_tac[wf_ssa_ssa_weak] >>
     fs[o2_fn_row_def]) >>
  `ssa_form fn` by fs[ssa_weak_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_AssignElimination`,
       `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def, Excl "isPREFIX"]) >>
  qpat_x_assum `out.fpo_function = _` (fn th => SUBST_ALL_TAC th >> assume_tac th) >>
  qpat_x_assum `MEM k [7; 13; 18; 20; 31; 34; 51; 53]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  unfold_walk_rows >> rpt conj_tac >>
  FIRST [
    solve_row_from (SPEC_ALL o2_assign_elimination_pre_fmp_syntax_ok),
    solve_row_from (SPEC_ALL o2_assign_elimination_no_late_params),
    solve_row_from (SPEC_ALL o2_assign_elimination_pseudos_prefix),
    solve_row_from (SPEC_ALL o2_assign_elimination_canonical_params),
    solve_row_from (SIMP_RULE (srw_ss()) [] o2_assign_elimination_no_label_second_add),
    solve_row_from assign_elim_pin_preserves_wf_ssa,
    solve_row_from assign_elim_pin_preserves_ssa_weak,
    irule cfg_preserves_all_reachable >> qexists_tac `fn` >> simp[pin_labels, pin_entry_label],
    solve_row_from walk_cert_no_alloca_names,
    solve_row_from (SIMP_RULE (srw_ss()) []
      (Q.INST [`op` |-> `ALLOCA`] scfg_opcode_absence_assign_elim))]
QED

Theorem o2_walk_assign_linear_steps:
  MEM k [7; 13; 18; 20; 31; 34; 51; 53] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_AssignElimination)
Proof
  strip_tac >> irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_assign_shared]
QED

Theorem o2_walk_assign_table_steps:
  MEM k [51; 53] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv k rp (CFP_Simple VP_AssignElimination)
Proof
  strip_tac >> irule o2_walk_step_djmp_tail >> fs[o2_walk_assign_shared]
QED

Triviality o2_walk_remove_unused_shared:
  MEM k [27; 32; 35; 44; 49; 54; 56] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_RemoveUnusedVariables)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_RemoveUnusedVariables`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_walk_cert_remove_unused >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `out.fpo_function = remove_unused_function fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_RemoveUnusedVariables`,
       `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def, Excl "isPREFIX"]) >>
  qpat_x_assum `out.fpo_function = _` (fn th => SUBST_ALL_TAC th >> assume_tac th) >>
  qpat_x_assum `MEM k [27; 32; 35; 44; 49; 54; 56]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  unfold_walk_rows >> rpt conj_tac >>
  FIRST [
    solve_row_from (SPEC_ALL o2_remove_unused_pre_fmp_syntax_ok),
    solve_row_from (SPEC_ALL o2_remove_unused_pseudos_prefix),
    solve_row_from (SPEC_ALL o2_remove_unused_canonical_params),
    solve_row_from (SIMP_RULE (srw_ss()) [] o2_remove_unused_no_label_second_add),
    solve_row_from remove_unused_preserves_wf_ssa,
    solve_row_from remove_unused_preserves_all_reachable,
    solve_row_from (BETA_RULE (Q.INST
      [`property` |-> `\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES`]
      remove_unused_function_preserves_inst_property)),
    solve_row_from (SIMP_RULE (srw_ss()) []
      (Q.INST [`property` |-> `\i. i.inst_opcode <> ALLOCA`] remove_unused_function_preserves_inst_property))]
QED

Theorem o2_walk_remove_unused_linear_steps:
  MEM k [27; 32; 35; 44; 49; 54; 56] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_RemoveUnusedVariables)
Proof
  strip_tac >> irule o2_walk_step_linear >> simp[o2_fn_passes_def, o2_walk_remove_unused_shared]
QED

Theorem o2_walk_remove_unused_table_steps:
  MEM k [44; 49; 54; 56] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv k rp (CFP_Simple VP_RemoveUnusedVariables)
Proof
  strip_tac >> irule o2_walk_step_djmp_tail >> fs[o2_walk_remove_unused_shared]
QED

Triviality o2_walk_cse_shared:
  (k = 33 /\ cutoff = 6) \/ (k = 52 /\ cutoff = 20) ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_CSE cutoff)
Proof
  disch_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all walk_step_input_shape >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_CSE cutoff`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  drule_all o2_walk_cert_cse >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `out.fpo_function = cse_function cutoff fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_CSE cutoff`,
       `rp`, `observed`, `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_passes_def, o2_fn_row_def, Excl "isPREFIX"]) >>
  `wf_function fn /\ fn_inst_wf fn` by fs[o1_fn_shape_at_def] >>
  qpat_x_assum `out.fpo_function = _` (fn th => SUBST_ALL_TAC th >> assume_tac th) >>
  qpat_x_assum `(k = 33 /\ cutoff = 6) \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
  gvs[o2_fn_row_def, Excl "isPREFIX"] >> rpt conj_tac >>
  FIRST [
    solve_row_from (SPEC_ALL o2_cse_pre_fmp_syntax_ok),
    solve_row_from (SPEC_ALL o2_cse_pseudos_prefix),
    solve_row_from (SPEC_ALL o2_cse_canonical_params),
    solve_row_from (SIMP_RULE (srw_ss()) [] o2_cse_no_label_second_add),
    solve_row_from (SPEC_ALL cse_preserves_wf_ssa),
    solve_row_from (SPEC_ALL cse_preserves_all_reachable),
    (mp_tac (Q.SPECL [`ALLOCA`, `CFP_CSE 20`, `rp`, `observed`, `s`, `fn`, `out`]
       o2_fn_pass_preserves_opcode_absence) >> simp[o2_fn_passes_def] >> NO_TAC)]
QED

Theorem o2_walk_cse_linear_steps:
  (k = 33 /\ cutoff = 6) \/ (k = 52 /\ cutoff = 20) ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_CSE cutoff)
Proof
  strip_tac >> irule o2_walk_step_linear >> gvs[o2_fn_passes_def, o2_walk_cse_shared]
QED

Theorem o2_walk_cse_table_step:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 52 rp (CFP_CSE 20)
Proof
  irule o2_walk_step_djmp_tail >> simp[o2_walk_cse_shared]
QED
