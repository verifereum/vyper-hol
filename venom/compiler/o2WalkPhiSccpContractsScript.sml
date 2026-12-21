Theory o2WalkPhiSccpContracts
Ancestors
  o2WalkFirstRepeat
  o2WalkPhi o2WalkSccp o2WalkCert o2WalkCertIntro o2WalkStepWrappers
  o2RowPhiElimination o2RowPseudos o2RowPreFmp o2RowLabelAdd
  o2FnRowCheck fnScheduleRowContract o2PassContract o1PassContract
  o2ScfgDjumpSccpRow o2ScfgDjumpAbsence o2OpcodeAbsenceEarly
  venomPassSchedule venomPassDispatcher o2UnitShapeDefs venomWf venomInst
  sccpDefs venomFnInstsProofs list

Triviality o2_walk_phi_elimination_shared:
  MEM k [2;10;17;39;50] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row k rp (CFP_Simple VP_PhiElimination)
Proof
  strip_tac >> simp[rows_step_contract_with_shape_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac walk_step_input_shape >>
  drule_all o2_walk_cert_phi_elimination >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  asm_rewrite_tac[] >>
  drule_all_then ACCEPT_TAC (SPEC_ALL o2_phi_elimination_row_step)
QED

Theorem o2_walk_phi_elimination_linear_steps:
  MEM k [2;10;17;39;50] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_PhiElimination)
Proof
  strip_tac >> irule o2_walk_step_linear >>
  simp[o2_fn_passes_def, o2_walk_phi_elimination_shared]
QED

Theorem o2_walk_phi_elimination_table_step:
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv 50 rp (CFP_Simple VP_PhiElimination)
Proof
  irule o2_walk_step_djmp_tail >>
  simp[Q.INST [`k` |-> `50`] o2_walk_phi_elimination_shared]
QED

Triviality o2_walk_sccp_contract_result:
  MEM k [5;11;19;40] /\ o2_fn_row k fn /\ scfg_djmp_inv (k <= 16) fn /\
  fn_pass_step rp (CFP_Simple VP_SCCP) observed s fn out /\
  o1_ctx_shape_at ShapeO2 observed.cu_context /\ ir_supply_inst_ok s ==>
  o1_fn_shape_at ShapeO2 observed.cu_context out.fpo_function /\
  fresh_names_ok s fn out.fpo_function /\
  label_map_sources_ok fn out.fpo_function out.fpo_label_map /\
  ir_supply_inst_ok out.fpo_supply /\
  o2_fn_row (SUC k) out.fpo_function /\
  scfg_djmp_inv (SUC k <= 16) out.fpo_function
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then assume_tac walk_step_input_shape >>
  mp_tac (Q.SPECL [`k`, `rp`, `observed`, `s`, `fn`, `out`,
    `CFP_Simple VP_SCCP`] o2_walk_first_repeat_facts) >>
  impl_tac >- (simp[] >> fs[o2_fn_passes_def] >> gvs[]) >> strip_tac >>
  `o2_fn_row_djmp_inv k fn` by simp[o2_fn_row_djmp_inv_def] >>
  drule_all o2_walk_cert_sccp >> strip_tac >>
  drule_all walk_cert_structural >> strip_tac >>
  `wf_ssa fn` by (fs[o2_fn_row_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  `fn_shape_ok_at ShapeO2 fn /\ wf_function fn /\ fn_inst_wf fn /\
    first_block_no_phi fn /\ first_block_no_preds fn` by fs[o1_fn_shape_at_def] >>
  drule_all (SPEC_ALL o2_sccp_row) >> strip_tac >>
  `sccp_function fn = SOME out.fpo_function` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [fn_pass_step_def, execute_configured_fn_pass_def] >>
     simp[fn_pass_output_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts out.fpo_function)` by
    (mp_tac (Q.SPECL [`MEMTOP`, `CFP_Simple VP_SCCP`, `rp`, `observed`,
      `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
     fs[o2_fn_row_def, o2_fn_passes_def]) >>
  qpat_x_assum `MEM k [5;11;19;40]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `o2_fn_row _ fn`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [o2_fn_row_def, Excl "isPREFIX"]) >>
  qpat_assum `scfg_djmp_inv _ out.fpo_function`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  simp[Once o2_fn_row_def, Excl "isPREFIX"] >>
  rpt conj_tac >>
  FIRST [
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_sccp_pre_fmp_syntax_ok),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_sccp_no_late_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_sccp_pseudos_prefix),
    drule_all_then ACCEPT_TAC (SPEC_ALL o2_sccp_canonical_params),
    drule_all_then ACCEPT_TAC (SPEC_ALL walk_cert_no_alloca_names),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] o2_sccp_no_label_second_add),
    drule_all_then ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (Q.INST
      [`op` |-> `ALLOCA`, `excluded` |-> `ALLOCA`] o2_opcode_absence_sccp))]
QED

Theorem o2_walk_sccp_table_steps:
  MEM k [5;11;19;40] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_djmp_inv k rp (CFP_Simple VP_SCCP)
Proof
  strip_tac >> simp[rows_step_contract_with_shape_def, o2_fn_row_djmp_inv_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `k <= 41` by fs[] >>
  `scfg_djmp_inv (k <= 16) fn` by fs[] >>
  drule_all o2_walk_sccp_contract_result >> simp[]
QED

Theorem o2_walk_sccp_linear_steps:
  MEM k [5;11;19;40] ==>
  rows_step_contract_with_shape ShapeO2 o2_fn_row_no_djmp k rp (CFP_Simple VP_SCCP)
Proof
  strip_tac >> simp[rows_step_contract_with_shape_def, o2_fn_row_no_djmp_def] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `scfg_djmp_inv (k <= 16) fn` by
    (irule scfg_djmp_inv_of_no_djmp >>
     fs[EVERY_MEM] >> rpt strip_tac >>
     metis_tac[MEM_fn_insts, rich_listTheory.LAST_MEM]) >>
  drule_all o2_walk_sccp_contract_result >> strip_tac >> simp[] >>
  mp_tac (Q.SPECL [`DJMP`, `CFP_Simple VP_SCCP`, `rp`, `observed`,
    `s`, `fn`, `out`] o2_fn_pass_preserves_opcode_absence) >>
  simp[o2_fn_passes_def]
QED
