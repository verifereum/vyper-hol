Theory fmpStageFmpStepsEntryLayout
Ancestors
  venomPassDispatcher
  fmpStageRel venomExecSemantics irSupply venomFnScheduleRunner
  venomFnScheduleRunnerProps contextCodegenRel
  fmpStageOpBase fmpStageOpBaseActual fmpStepBridge concretizeStageLookup
  fmpStepLayout fmpStepRestrictionClosure fmpAnalysisProps
  fmpLowerDefs o1PassContract venomExecProofs
  venomInst list finite_map fmpRestoreEraseShape fmpRestoreEraseEntry fmpStageControlLayout fmpRestoreEraseProps

Theorem fmp_entry_source_shape:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  C.ctx_entry = SOME name /\
  lookup_function name C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\
  enters_block fn
    (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) s1 ==>
  fn.fn_name = name /\ entry_fn_no_params fn /\
  s1 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>
Proof
  strip_tac >>
  `fn.fn_name = name` by metis_tac[lookup_function_name] >>
  `o1_fn_shape C fn` by
    (gvs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM] >>
     metis_tac[lookup_function_MEM]) >>
  gvs[o1_fn_shape_def] >>
  Cases_on `fn.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def] >>
  `phi_prefix_length h.bb_instructions = 0 /\
   (!s. eval_phis s h.bb_instructions = OK s)` by
    (qpat_x_assum `first_block_no_phi fn` mp_tac >>
     simp[first_block_no_phi_def] >> Cases_on `h.bb_instructions` >>
     simp[phi_prefix_length_def, eval_phis_def]) >>
  gvs[enters_block_def, lookup_block_def, FIND_thm]
QED

Theorem fmp_entry_split_empty[local]:
  entry_fn_no_params fn /\
  split_fmp_entry fn = SOME (FmpEntryLayout users pc tail) ==>
  users = [] /\ pc = NONE
Proof
  strip_tac >>
  `pc = NONE` by metis_tac[split_fmp_entry_no_params_retpc] >> simp[] >>
  drule split_fmp_entry_users >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  gvs[entry_fn_no_params_def, fn_insts_def, fn_insts_blocks_def,
      EVERY_APPEND] >>
  Cases_on `users` >> gvs[is_param_opcode_def]
QED

Theorem fmp_entry_root_position:
  fn_is_context_entry ctx fn /\ entry_fn_no_params fn /\
  fn_entry_label fn = SOME lbl ==>
  fmp_stage_root infos ctx fn = NONE \/
  fmp_stage_root infos ctx fn = SOME (lbl,0)
Proof
  simp[fmp_stage_root_def] >> rpt strip_tac >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `fn.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def] >>
  Cases_on `split_fmp_entry fn` >> simp[] >>
  Cases_on `x` >> simp[] >>
  drule_all fmp_entry_split_empty >> strip_tac >> gvs[] >>
  simp[callLayoutDefsTheory.OPTION_TO_LIST_def]
QED

Theorem fmp_entry_target_block:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn_entry_label fn = SOME lbl ==>
  ?bb. lookup_block lbl fn'.fn_blocks = SOME bb
Proof
  strip_tac >>
  `fn_entry_label fn' = SOME lbl` by
    (gvs[fmp_stage_lowered_def] >>
     `fmp_lower_function (strip_ctx_dalloca_restores ctx) sp
        (strip_dalloca_restores fn) = SOME (fn',sp')` by
       simp[fmp_lower_function_def] >>
     drule fmp_lower_function_preserves_entry_label >> simp[]) >>
  Cases_on `fn'.fn_blocks` >>
  gvs[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm]
QED

Theorem fmp_entry_initial_prefix:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fn.fn_fmp_signature = NONE /\ fn_is_context_entry ctx fn /\
  entry_fn_no_params fn /\ fn_entry_label fn = SOME lbl /\
  fmp_stage_root infos ctx fn = SOME (lbl,0) /\
  fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME roots /\ MEM lbl roots ==>
  ?bb id bound tail.
    lookup_block lbl fn'.fn_blocks = SOME bb /\
    bb.bb_instructions = mk_inst id INITIAL_FMP [Lit bound] [runner] :: tail
Proof
  strip_tac >>
  `?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
    (Cases_on `FLOOKUP infos fn.fn_name` >> gvs[fmp_stage_root_def, AllCaseEqs()]) >>
  drule fmp_control_rewrite >> disch_then (qspec_then `info` mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  `entry_fn_no_params (strip_dalloca_restores fn)` by
    (fs[entry_fn_no_params_def, strip_dalloca_restores_insts, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  drule_all fmp_entry_split_empty >> strip_tac >> gvs[] >>
  `root = NONE` by
    gvs[fmp_make_root_layout_def, AllCaseEqs()] >>
  `EVERY (\b. EVERY (\i. ~is_param_opcode i.inst_opcode) b.bb_instructions)
     blocks` by
    (drule fmpStepRewriteTheory.fmp_lower_blocks_every >>
     disch_then (qspec_then `\i. ~is_param_opcode i.inst_opcode` irule) >>
     conj_tac
     >- (rpt strip_tac >>
         drule_at (Pat `fmp_lower_inst _ _ _ _ _ = _`) fmp_lower_inst_no_params >>
         disch_then irule >>
         fs[entry_fn_no_params_def, EVERY_MEM] >>
         metis_tac[venomFnInstsProofsTheory.MEM_fn_insts, MEM]) >>
     rpt strip_tac >>
     drule_at (Pat `fmp_emit_restores _ _ _ = _`)
       fmpStepRewriteTheory.fmp_emit_restores_every >>
     disch_then irule >> simp[mk_inst_def, is_param_opcode_def]) >>
  qmatch_asmsub_rename_tac `fmp_make_entry_roots _ _ _ _ roots = SOME (root_map,_)` >>
  `?init. FLOOKUP root_map lbl = SOME init` by
    (drule fmpEntryRootPhaseTheory.fmp_entry_roots_domain >>
     disch_then (qspec_then `lbl` mp_tac) >>
     Cases_on `FLOOKUP root_map lbl` >> simp[]) >>
  `?iid w. init = mk_inst iid INITIAL_FMP [Lit w] [runner]` by
    (drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_bound >>
     disch_then (qspec_then `0` strip_assume_tac) >>
     drule_all fmpEntryRootPhaseTheory.fmp_make_entry_roots_metadata >> strip_tac >>
     qexistsl_tac [`init.inst_id`, `n2w bound`] >>
     simp[Once instruction_component_equality, mk_inst_def]) >>
  `fn_entry_label (strip_dalloca_restores fn) = SOME lbl` by simp[] >>
  drule fmp_lower_blocks_preserves_labels >> strip_tac >>
  Cases_on `blocks` >>
  gvs[fmp_install_root_def, callLayoutDefsTheory.OPTION_TO_LIST_def,
      fn_entry_label_def, entry_block_def, fn_labels_def] >>
  `h.bb_label = (HD fn.fn_blocks).bb_label` by
    (Cases_on `fn.fn_blocks` >> gvs[fmpRestoreEraseTheory.strip_dalloca_restores_def]) >>
  `FILTER (\i. is_param_opcode i.inst_opcode) h.bb_instructions = []` by
    simp[FILTER_EQ_NIL] >>
  gvs[fmp_install_entry_roots_def, lookup_block_def, FIND_thm] >>
  qexistsl_tac [`iid`, `w`] >> simp[]
QED
