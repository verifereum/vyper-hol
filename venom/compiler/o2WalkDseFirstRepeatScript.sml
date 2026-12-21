Theory o2WalkDseFirstRepeat
Ancestors
  o2WalkDseRound o2DseSyntax firstRepeatCfg firstRepeatPhi deadStoreElimDefs
  deadStoreElimRefDefs deadStoreElimStructure passSharedDefs passTransform simplifyCfgDataflow cfgTransform
  o2FnRowCheck o2WalkCertIntro o2PassContract o1PassContract o2UnitShapeDefs
  venomPassSchedule venomPassDispatcher venomFnScheduleRunnerProps
  venomWf venomInst list rich_list

Triviality dse_first_repeat_round:
  fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
  fn_first_repeat_preds_bounded (dse_single_pass ids space fn) /\
  fn_first_repeat_phis_non_degenerate (dse_single_pass ids space fn)
Proof
  strip_tac >> qabbrev_tac `out = dse_single_pass ids space fn` >>
  `fn_entry_label out = fn_entry_label fn` by
    (Cases_on `fn.fn_blocks` >>
     simp[Abbr `out`, dse_single_pass_def, function_map_transform_def,
          fn_entry_label_def, entry_block_def, block_map_transform_label]) >>
  `!lbl. fn_first_repeat_label out lbl ==> fn_first_repeat_label fn lbl` by
    (simp[fn_first_repeat_label_def] >> rpt strip_tac >>
     rename1 `is_fn_path out (entry::(tail ++ [lbl]))` >>
     qexistsl_tac [`entry`, `tail`] >> simp[] >>
     irule (GEN_ALL is_fn_path_edge_mono) >> qexists_tac `out` >>
     gvs[Abbr `out`, dse_cfg_and_dominates]) >>
  `!lbl. num_preds out lbl = num_preds fn lbl` by
    simp[Abbr `out`, dse_single_pass_def, function_map_transform_def,
         num_preds_def, block_preds_def, FILTER_MAP, dse_block_succs, combinTheory.o_DEF] >>
  conj_tac >- metis_tac[fn_first_repeat_preds_bounded_def] >>
  `out.fn_blocks = MAP (block_map_transform (dse_inst ids space)) fn.fn_blocks` by
    simp[Abbr `out`, dse_single_pass_def, function_map_transform_def] >>
  simp[fn_first_repeat_phis_non_degenerate_def, block_map_transform_def, MEM_MAP, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  rename1 `MEM i bb.bb_instructions` >>
  qpat_x_assum `(dse_inst ids space i).inst_opcode = PHI` mp_tac >>
  simp[dse_inst_def] >> IF_CASES_TAC >> simp[mk_nop_inst_def] >> strip_tac >>
  qpat_x_assum `fn_first_repeat_phis_non_degenerate fn`
    (mp_tac o Q.SPECL [`bb`, `i`] o REWRITE_RULE [fn_first_repeat_phis_non_degenerate_def]) >>
  simp[] >> metis_tac[]
QED

Theorem dse_first_repeat_function:
  !space fn.
    MEM space [AddrSp_Memory; AddrSp_Storage; AddrSp_Transient] /\
    wf_function fn /\ fn_inst_wf fn /\
    EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn) /\
    fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
    fn_first_repeat_preds_bounded (dse_ref_function_space space fn) /\
    fn_first_repeat_phis_non_degenerate (dse_ref_function_space space fn)
Proof
  rpt gen_tac >> strip_tac >>
  match_mp_tac (Q.INST [`property` |-> `\f. fn_first_repeat_preds_bounded f /\
    fn_first_repeat_phis_non_degenerate f`] dse_ref_function_space_induct |> BETA_RULE) >>
  simp[dse_first_repeat_round] >> metis_tac[dse_first_repeat_round]
QED

Theorem dse_first_repeat_step:
  !k rp observed s fn out space.
    MEM k [28; 29; 30] /\ o2_fn_row k fn /\
    EL k o2_fn_passes = CFP_DeadStoreElimination space /\
    fn_pass_step rp (CFP_DeadStoreElimination space) observed s fn out /\
    o1_ctx_shape_at ShapeO2 observed.cu_context /\
    fn_first_repeat_preds_bounded fn /\ fn_first_repeat_phis_non_degenerate fn ==>
    fn_first_repeat_preds_bounded out.fpo_function /\
    fn_first_repeat_phis_non_degenerate out.fpo_function
Proof
  rpt gen_tac >> strip_tac >>
  drule_all walk_step_input_shape >> strip_tac >>
  qpat_x_assum `MEM k [28; 29; 30]`
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o SIMP_RULE (srw_ss()) []) >>
  fs[o2_fn_passes_def] >>
  `EVERY (\i. i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES) (fn_insts fn)` by
    fs[o2_fn_row_def] >>
  `out.fpo_function = dse_ref_function_space space fn` by
    gvs[fn_pass_step_def, execute_configured_fn_pass_def, fn_pass_output_def, AllCaseEqs()] >>
  simp[] >> irule (SPEC_ALL dse_first_repeat_function) >> fs[o1_fn_shape_at_def]
QED
