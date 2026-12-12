(*
 * INVOKE's call step, the matching half: the target's INVOKE at the
 * control map's index calls the lowered callee, with the runner appended
 * exactly when the callee takes an FMP parameter.
 *
 * TOP-LEVEL:
 *   fmp_call_match - the target INVOKE matching a source INVOKE
 *)
Theory fmpStageFmpStepsCallMatch
Ancestors
  fmpStageFmpStepsCallAbi
  fmpStageFmpStepsInvokePosition fmpStageRunnerFacts fmpStageDallocaFrontier
  dftGasToListReachBoundary
  venomInstIdsProps unitShapeDefs
  fmpStageOpBase fmpStageControl fmpStageRel fmpLowerDefs fmpLowerProps fmpStepLayout fcgBridge
  fmpAnalysisDefs fmpAnalysisProps fmpWfDefs o1PassContract contextCodegenRel
  fmpRestoreErase fmpRestoreEraseShape fmpRestoreEraseProps
  fmpEntryRootPhase makeSsaCurrentLiveTransport fmpReclaimDefs
  venomInst venomExecSemantics venomWf list rich_list finite_map words arithmetic

Theorem call_collect_member:
  !insts targets inst nm ops.
  fmp_collect_invokes insts = SOME targets /\ MEM inst insts /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) ==>
  MEM nm targets
Proof
  Induct >> simp[fmp_collect_invokes_def] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >>
  gvs[fmp_invoke_target_def, decode_invoke_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem call_needs_caller[local]:
  analyze_fmp_context ctx = SOME infos /\ MEM fn ctx.ctx_functions /\
  fn.fn_fmp_signature = NONE /\ MEM inst (fn_insts fn) /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  FLOOKUP infos nm = SOME ci /\ ci.fi_needs_fmp ==>
  ?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp
Proof
  strip_tac >> drule analyze_fmp_context_valid >>
  simp[fmp_info_valid_def] >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  `MEM nm targets` by
    (gvs[fmp_function_targets_def, AllCaseEqs()] >>
     metis_tac[call_collect_member]) >>
  drule fmp_join_target_info_needs_iff >> strip_tac >> metis_tac[]
QED

Theorem call_frame_witness[local]:
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t /\
  wf_function fn /\ ALL_DISTINCT (fn_labels fn') /\
  active_inst fn inst s /\ active_inst fn' inst' t /\
  inst.inst_opcode = INVOKE ==>
  ?infos ctx runner.
    fmp_stage_lowered infos ctx runner fn fn' /\
    inst'.inst_id = inst.inst_id /\
    (fmp_stage_roots infos ctx fn <> [] /\
     ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx ==>
      lookup_var runner t = SOME (n2w lo))
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\
     EL s.vs_inst_idx bb.bb_instructions = inst` by
    (gvs[active_inst_def] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  `(EL s.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  `?bb' k. lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb' /\
     k = t.vs_inst_idx /\ k < LENGTH bb'.bb_instructions /\
     ((fmp_stage_root infos ctx fn = NONE /\ EL k bb'.bb_instructions = inst) \/
      ?sp sp'. fmp_lower_inst infos (strip_ctx_dalloca_restores ctx) runner sp inst = SOME ([EL k bb'.bb_instructions],sp'))` by
    (drule_all fmp_stage_invoke_at >> strip_tac >>
     drule_all fmp_invoke_root_offset >> strip_tac >>
     `j = t.vs_inst_idx` by
       (qpat_assum `j = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
        qpat_assum `t.vs_inst_idx = _` (fn th => CONV_TAC (RAND_CONV (REWR_CONV th))) >>
        qpat_assum `!plan. fmp_stage_tidx plan _ _ _ _ = _`
          (qspec_then `fmp_stage_plan infos ctx fn` mp_tac) >>
        qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
          (fn th => simp_tac bool_ss [th, optionTheory.option_case_def]) >>
        disch_then (fn th => once_rewrite_tac[th]) >> REFL_TAC) >>
     qexistsl_tac [`bb'`, `j`] >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `EL k bb'.bb_instructions = inst'` by
    (qpat_assum `active_inst fn' inst' t`
       (mp_then Any mp_tac dftGasToListReachBoundaryTheory.active_inst_lookup_distinct) >>
     disch_then (fn th => qpat_assum `ALL_DISTINCT (fn_labels fn')`
       (strip_assume_tac o MATCH_MP th)) >>
     qpat_assum `get_instruction _ t.vs_inst_idx = SOME inst'` mp_tac >>
     qpat_assum `k = t.vs_inst_idx` (fn th => once_rewrite_tac[GSYM th]) >>
     qpat_assum `s.vs_current_bb = t.vs_current_bb` (fn th =>
       qpat_x_assum `lookup_block t.vs_current_bb fn'.fn_blocks = _`
         (assume_tac o REWRITE_RULE [GSYM th])) >>
     `bb'' = bb'` by
       (qpat_assum `lookup_block s.vs_current_bb fn'.fn_blocks = SOME bb'`
          (fn th => fs[th])) >>
     qpat_x_assum `bb'' = bb'` SUBST_ALL_TAC >>
     simp_tac (srw_ss()) [get_instruction_def, ASSUME ``k < LENGTH bb'.bb_instructions``]) >>
  `inst'.inst_id = inst.inst_id` by
    (gvs[] >> drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]) >>
  qexistsl_tac [`infos`, `ctx`, `runner`] >>
  simp[] >> strip_tac >>
  Cases_on `fmp_stage_roots infos ctx fn` >> gvs[]
QED

Theorem call_lowered_id[local]:
  inst.inst_opcode = INVOKE /\
  fmp_lower_inst infos ctx runner sp inst = SOME ([j],sp') ==>
  j.inst_id = inst.inst_id
Proof
  strip_tac >> drule_all fmp_lower_invoke_inst >> strip_tac >> gvs[]
QED

(* Why: target ids are distinct, so the target INVOKE with the source's id
   is the one any witness of the lowering puts there. *)
Theorem call_witness_target[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ wf_function fn /\
  fn_inst_ids_distinct fn' /\ active_inst fn inst s /\
  inst.inst_opcode = INVOKE /\
  MEM inst' (fn_insts fn') /\ inst'.inst_id = inst.inst_id ==>
  (fmp_stage_root infos ctx fn = NONE /\ inst' = inst) \/
  ?sp sp'. fmp_lower_inst infos (strip_ctx_dalloca_restores ctx) runner sp inst = SOME ([inst'],sp')
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     s.vs_inst_idx < LENGTH bb.bb_instructions /\
     EL s.vs_inst_idx bb.bb_instructions = inst` by
    (gvs[active_inst_def] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  `!lbl b p. lookup_block lbl fn'.fn_blocks = SOME b /\
     p < LENGTH b.bb_instructions /\
     (EL p b.bb_instructions).inst_id = inst.inst_id ==>
     EL p b.bb_instructions = inst'` by
    (rpt strip_tac >> irule fn_inst_ids_distinct_inj >>
     conj_tac >- simp[] >> qexists `fn'` >> simp[] >>
     simp[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM, EL_MEM]) >>
  qpat_x_assum `EL _ _ = inst` (SUBST_ALL_TAC o SYM) >>
  drule_all fmp_stage_invoke_at >> strip_tac
  >- (disj1_tac >> simp[] >> metis_tac[]) >>
  disj2_tac >> imp_res_tac call_lowered_id >> metis_tac[]
QED

Theorem call_lowered_resolve[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn.fn_fmp_signature = NONE /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) ==>
  ?callee sig. lookup_function nm ctx.ctx_functions = SOME callee /\
    callee.fn_fmp_signature = SOME sig /\
    FLOOKUP infos nm = SOME (fmp_info_of_signature sig) /\
    MEM fn ctx.ctx_functions
Proof
  strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ectx = strip_ctx_dalloca_restores ctx` >>
  `efn.fn_fmp_signature = NONE` by simp[Abbr `efn`, strip_dalloca_restores_def] >>
  `MEM inst (fn_insts efn)` by
    simp[Abbr `efn`, strip_dalloca_restores_insts, MEM_FILTER] >>
  fs[fmp_stage_lowered_def] >>
  `fmp_lower_input infos ectx efn` by
    gvs[fmp_lower_function_with_info_def, AllCaseEqs()] >>
  `IS_SOME (fmp_resolve_invoke infos ectx inst)` by
    (gvs[fmp_lower_input_def, fmp_lower_blocks_shape_def,
         fmp_lower_insts_shape_def, EVERY_MEM, fn_insts_def, fn_insts_blocks_MEM] >>
     `fmp_lower_inst_shape infos ectx inst` by metis_tac[] >>
     gvs[fmp_lower_inst_shape_def]) >>
  Cases_on `fmp_resolve_invoke infos ectx inst` >> gvs[] >>
  PairCases_on `x` >> drule fmp_resolve_invoke_some >> strip_tac >>
  qpat_x_assum `lookup_function name ectx.ctx_functions = _`
    mp_tac >>
  simp[Abbr `ectx`, strip_ctx_dalloca_restores_def, lookup_function_map] >>
  Cases_on `lookup_function name ctx.ctx_functions` >>
  strip_tac >> gvs[decode_invoke_def, strip_dalloca_restores_def] >>
  metis_tac[lookup_function_MEM]
QED

Theorem call_witness_decode[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\ fn.fn_fmp_signature = NONE /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\
  ((fmp_stage_root infos ctx fn = NONE /\ inst' = inst) \/
   ?sp sp'. fmp_lower_inst infos (strip_ctx_dalloca_restores ctx) runner sp inst = SOME ([inst'],sp')) ==>
  ?callee sig.
    lookup_function nm ctx.ctx_functions = SOME callee /\
    callee.fn_fmp_signature = SOME sig /\
    FLOOKUP infos nm = SOME (fmp_info_of_signature sig) /\
    inst'.inst_opcode = INVOKE /\
    decode_invoke inst' = SOME (nm,ops ++ if sig.fms_has_fmp_param then [Var runner] else []) /\
    (sig.fms_has_fmp_param ==> IS_SOME (fmp_stage_root infos ctx fn))
Proof
  rpt gen_tac >> disch_then (fn th => map_every assume_tac (CONJUNCTS th)) >>
  drule_all call_lowered_resolve >> strip_tac >>
  `sig.fms_has_fmp_param ==> IS_SOME (fmp_stage_root infos ctx fn)` by
    (strip_tac >>
     `analyze_fmp_context (strip_ctx_dalloca_restores ctx) = SOME infos` by
       fs[fmp_stage_lowered_def] >>
     `?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp` by
       (mp_tac (Q.INST [`ctx` |-> `strip_ctx_dalloca_restores ctx`,
                       `fn` |-> `strip_dalloca_restores fn`,
                       `ci` |-> `fmp_info_of_signature sig`]
             call_needs_caller) >>
        `MEM (strip_dalloca_restores fn) (strip_ctx_dalloca_restores ctx).ctx_functions` by
          (simp[strip_ctx_dalloca_restores_def, MEM_MAP] >> qexists_tac `fn` >> simp[]) >>
        simp[strip_dalloca_restores_insts, MEM_FILTER, fmp_info_of_signature_def] >>
        simp[strip_dalloca_restores_def]) >>
     drule_all fmp_stage_root_exists >> strip_tac >> simp[]) >>
  qexistsl [`callee`,`sig`] >> simp[] >>
  qpat_x_assum `_ \/ _` strip_assume_tac >- gvs[] >>
  drule_at (Pos last) fmp_lower_invoke_inst >> simp[] >> strip_tac >>
  drule fmp_resolve_invoke_some >> strip_tac >>
  imp_res_tac lookup_function_name >>
  gvs[decode_invoke_def, fmp_info_of_signature_def]
QED

Theorem lowered_invoke_touch_count[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  wf_function fn /\ fn.fn_fmp_signature = NONE /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) ==>
  ?j args. MEM j (fn_insts fn') /\ j.inst_id = inst.inst_id /\
    decode_invoke j = SOME (nm,args) /\
    LENGTH args = LENGTH ops + (if
      (case fmp_callee_info infos inst of SOME c => c.fi_needs_fmp | NONE => F)
      then 1 else 0)
Proof
  strip_tac >>
  `?bb idx. lookup_block bb.bb_label fn.fn_blocks = SOME bb /\
     idx < LENGTH bb.bb_instructions /\ EL idx bb.bb_instructions = inst` by
    (qpat_x_assum `MEM inst (fn_insts fn)` mp_tac >>
     simp[fn_insts_def, fn_insts_blocks_MEM] >> strip_tac >>
     qpat_x_assum `MEM inst bb.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qexistsl_tac [`bb`, `n`] >> simp[] >>
     irule venomExecProofsTheory.MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `(EL idx bb.bb_instructions).inst_opcode = INVOKE` by simp[] >>
  drule_all fmp_stage_invoke_at >> strip_tac >>
  `fmp_stage_root infos ctx fn = NONE /\ EL j bb'.bb_instructions = inst \/
   ?sp sp'. fmp_lower_inst infos (strip_ctx_dalloca_restores ctx) runner sp inst =
     SOME ([EL j bb'.bb_instructions],sp')` by metis_tac[] >>
  qpat_assum `fmp_stage_lowered infos ctx runner _ _`
    (mp_then (Pos hd) (qspecl_then [`ops`,`nm`,`EL j bb'.bb_instructions`,`inst`] mp_tac)
       call_witness_decode) >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  `(EL j bb'.bb_instructions).inst_id = inst.inst_id` by
    metis_tac[call_lowered_id] >>
  `MEM (EL j bb'.bb_instructions) (fn_insts fn')` by
    (pure_rewrite_tac[fn_insts_def, MEM_fn_insts_blocks_iff] >>
     qexists_tac `bb'` >>
     imp_res_tac venomExecProofsTheory.lookup_block_MEM >>
     imp_res_tac EL_MEM >> asm_rewrite_tac[]) >>
  qexistsl_tac [`EL j bb'.bb_instructions`,
    `ops ++ if sig.fms_has_fmp_param then [Var runner] else []`] >>
  simp[] >>
  fs[fmp_callee_info_def, fmp_invoke_target_def, decode_invoke_def, AllCaseEqs(),
     fmp_info_of_signature_def] >>
  Cases_on `sig.fms_has_fmp_param` >> simp[]
QED

Triviality filter_predicates_agree:
  !xs. (!x. MEM x xs ==> P x = Q x) ==> FILTER P xs = FILTER Q xs
Proof
  Induct >> simp[] >> metis_tac[]
QED

Triviality runner_argument_count:
  (!p. ((if p then (1:num) else 0) = 0) <=> ~p) /\
  (!p q. ((if p then (1:num) else 0) = (if q then (1:num) else 0)) <=> (p <=> q))
Proof
  conj_tac >- (Cases >> simp[]) >> Cases >> simp[] >> Cases >> simp[]
QED

Triviality fmp_stage_inst_touch_agrees:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\
  wf_function fn /\ fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE /\
  MEM inst (fn_insts fn) ==>
  (case fmp_callee_info infos inst of SOME c => c.fi_needs_fmp | NONE => F) =
  (case fmp_callee_info infos2 inst of SOME c => c.fi_needs_fmp | NONE => F)
Proof
  strip_tac >>
  Cases_on `inst.inst_opcode <> INVOKE`
  >- simp[fmp_callee_info_def, fmp_invoke_target_def] >>
  Cases_on `decode_invoke inst`
  >- (Cases_on `inst.inst_operands` >> fs[decode_invoke_def, fmp_callee_info_def,
         fmp_invoke_target_def] >> Cases_on `h` >>
      fs[decode_invoke_def, fmp_callee_info_def, fmp_invoke_target_def]) >>
  rename1 `decode_invoke inst = SOME p` >> PairCases_on `p` >>
  fs[] >>
  qpat_assum `fmp_stage_lowered infos ctx runner fn fn'`
    (fn th => drule_all (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
     (GEN_ALL lowered_invoke_touch_count)) th)) >> strip_tac >>
  qpat_assum `fmp_stage_lowered infos2 ctx2 runner2 fn fn'`
    (fn th => drule_all (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
     (GEN_ALL lowered_invoke_touch_count)) th)) >> strip_tac >>
  rename1 `MEM j2 (fn_insts fn')` >>
  `j = j2` by (irule fn_inst_ids_distinct_inj >> metis_tac[]) >>
  Cases_on `fmp_callee_info infos inst` >>
  Cases_on `fmp_callee_info infos2 inst` >>
  gvs[] >> fs[runner_argument_count]
QED

Theorem fmp_stage_touch_agrees:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\
  wf_function fn /\ fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE ==>
  fmp_entry_touch_blocks infos fn = fmp_entry_touch_blocks infos2 fn
Proof
  strip_tac >> simp[fmp_entry_touch_blocks_def] >>
  irule filter_predicates_agree >> simp[] >> rpt strip_tac >>
  rename1 `MEM bb fn.fn_blocks` >>
  Cases_on `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` >> simp[EXISTS_MEM] >>
  `!inst. MEM inst bb.bb_instructions ==> MEM inst (fn_insts fn)` by
    (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  metis_tac[fmp_stage_inst_touch_agrees]
QED

Triviality fmp_stage_erased_touch_agrees:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\
  wf_function fn /\ fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE ==>
  fmp_entry_touch_blocks infos (strip_dalloca_restores fn) =
  fmp_entry_touch_blocks infos2 (strip_dalloca_restores fn)
Proof
  strip_tac >> simp[fmp_entry_touch_blocks_def] >>
  irule filter_predicates_agree >> simp[] >> rpt strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  rename1 `MEM bb efn.fn_blocks` >>
  Cases_on `MEM bb.bb_label (cfg_analyze efn).cfg_dfs_pre` >> simp[EXISTS_MEM] >>
  `!inst. MEM inst bb.bb_instructions ==> MEM inst (fn_insts fn)` by
    (rpt strip_tac >>
     `MEM inst (fn_insts efn)` by
       (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
     fs[Abbr `efn`, strip_dalloca_restores_insts, MEM_FILTER]) >>
  metis_tac[fmp_stage_inst_touch_agrees]
QED

Triviality collect_invokes_target:
  !xs targets. fmp_collect_invokes xs = SOME targets ==>
    (MEM nm targets <=> ?i. MEM i xs /\ fmp_invoke_target i = SOME (SOME nm))
Proof
  Induct >> simp[fmp_collect_invokes_def] >>
  rpt gen_tac >> Cases_on `fmp_invoke_target h` >> simp[] >>
  Cases_on `fmp_collect_invokes xs` >> simp[] >>
  rename1 `fmp_invoke_target h = SOME target` >>
  Cases_on `target` >> simp[] >> strip_tac >>
  gvs[RIGHT_AND_OVER_OR, EXISTS_OR_THM] >> metis_tac[]
QED

Triviality scan_insts_needs_fmp:
  !xs. (fmp_scan_insts xs).fi_needs_fmp <=>
    ?i. MEM i xs /\ fmp_opcode_needs_fmp i.inst_opcode
Proof
  Induct >> simp[fmp_scan_insts_def, fmp_info_bottom_def, fmp_info_join_def] >>
  metis_tac[]
QED

Triviality callee_info_needs_iff:
  (case fmp_callee_info infos i of NONE => F | SOME c => c.fi_needs_fmp) <=>
  ?nm c. fmp_invoke_target i = SOME (SOME nm) /\
    FLOOKUP infos nm = SOME c /\ c.fi_needs_fmp
Proof
  Cases_on `fmp_invoke_target i` >> simp[fmp_callee_info_def] >>
  rename1 `fmp_invoke_target i = SOME opt` >> Cases_on `opt` >> simp[] >>
  Cases_on `FLOOKUP infos x` >> simp[]
QED

Triviality fmp_stage_root_iff_erased_touch:
  fmp_stage_lowered infos ctx runner fn fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE ==>
  (IS_SOME (fmp_stage_root infos ctx fn) <=> fmp_entry_touch_blocks infos (strip_dalloca_restores fn) <> [])
Proof
  strip_tac >>
  qabbrev_tac `efn = strip_dalloca_restores fn` >>
  qabbrev_tac `ectx = strip_ctx_dalloca_restores ctx` >>
  `analyze_fmp_context ectx = SOME infos /\ lookup_function fn.fn_name ctx.ctx_functions = SOME fn` by
    fs[fmp_stage_lowered_def] >>
  `MEM efn ectx.ctx_functions` by
    (simp[Abbr `efn`, Abbr `ectx`, strip_ctx_dalloca_restores_def, MEM_MAP] >>
     metis_tac[lookup_function_MEM]) >>
  `wf_function efn /\ efn.fn_name = fn.fn_name /\ efn.fn_fmp_signature = NONE` by
    simp[Abbr `efn`, fmp_strip_wf_function, strip_dalloca_restores_def] >>
  `all_reachable efn` by
    (qpat_x_assum `all_reachable fn` mp_tac >>
     simp[Abbr `efn`, cfgWfTheory.all_reachable_def, fn_reachable_def,
          fmp_strip_cfg, fmp_strip_entry_label] >>
     simp[strip_dalloca_restores_def, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> gvs[] >> first_x_assum drule >> simp[]) >>
  drule analyze_fmp_context_valid >> simp[fmp_info_valid_def] >> strip_tac >>
  `?targets info. fmp_function_targets ectx efn = SOME targets /\
    FLOOKUP infos fn.fn_name = SOME info /\
    fmp_join_target_info infos targets (fmp_direct_info efn) = SOME info` by metis_tac[] >>
  `fmp_collect_invokes (fn_insts efn) = SOME targets` by
    gvs[fmp_function_targets_def, AllCaseEqs()] >>
  `IS_SOME (fmp_stage_root infos ctx fn) <=> info.fi_needs_fmp` by
    (reverse eq_tac >- metis_tac[fmp_stage_root_exists, optionTheory.IS_SOME_EXISTS] >>
     simp[fmp_stage_root_def] >> Cases_on `info.fi_needs_fmp` >> simp[]) >>
  `!bb. MEM bb efn.fn_blocks ==> MEM bb.bb_label (cfg_analyze efn).cfg_dfs_pre` by
    (rpt strip_tac >> irule current_all_labels_dfs_pre >>
     simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  drule fmp_join_target_info_needs_iff >> simp[] >> disch_then (fn th => once_rewrite_tac[th]) >>
  simp[fmp_direct_info_def, scan_insts_needs_fmp, fmp_entry_touch_blocks_def,
       FILTER_EQ_NIL, EVERY_MEM, EXISTS_MEM, fn_insts_def, fn_insts_blocks_MEM] >>
  `!nm. MEM nm targets <=>
    ?bb i. MEM bb efn.fn_blocks /\ MEM i bb.bb_instructions /\
           fmp_invoke_target i = SOME (SOME nm)` by
    (qpat_assum `fmp_collect_invokes _ = _`
       (mp_then Any mp_tac collect_invokes_target) >>
     simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
  simp[callee_info_needs_iff] >>
  metis_tac[]
QED

Theorem fmp_stage_root_iff_touch:
  fmp_stage_lowered infos ctx runner fn fn' /\
  wf_function fn /\ all_reachable fn /\ fn.fn_fmp_signature = NONE ==>
  (IS_SOME (fmp_stage_root infos ctx fn) <=> fmp_entry_touch_blocks infos fn <> [])
Proof
  strip_tac >> drule_all fmp_stage_root_iff_erased_touch >> disch_then SUBST1_TAC >>
  `wf_function (strip_dalloca_restores fn)` by simp[fmp_strip_wf_function] >>
  `erase_dalloca_restores infos fn = strip_dalloca_restores fn` by
    fs[fmp_stage_lowered_def] >>
  Cases_on `fmp_entry_touch_blocks infos fn` >>
  Cases_on `fmp_entry_touch_blocks infos (strip_dalloca_restores fn)` >>
  simp[]
  >- (`MEM h (fmp_entry_touch_blocks infos (strip_dalloca_restores fn))` by simp[] >>
      fs[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM, strip_dalloca_restores_def, MEM_MAP] >>
      `MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre` by
        (irule current_all_labels_dfs_pre >> simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
      gvs[MEM_FILTER, FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]) >>
  `MEM h (fmp_entry_touch_blocks infos fn)` by simp[] >>
  drule_all fmpStageControlSeedPhiTheory.fmp_control_touch_or_after_use >>
  simp[fmp_entry_after_use_def]
QED

Theorem fmp_stage_has_root_agrees:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\ wf_function fn /\
  all_reachable fn /\ fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE ==>
  IS_SOME (fmp_stage_root infos ctx fn) = IS_SOME (fmp_stage_root infos2 ctx2 fn)
Proof
  metis_tac[fmp_stage_touch_agrees, fmp_stage_root_iff_touch]
QED

Theorem fmp_stage_entry_roots_agree:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\ wf_function fn /\
  all_reachable fn /\ fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE /\
  fn_is_context_entry ctx fn /\ fn_is_context_entry ctx2 fn ==>
  fmp_stage_roots infos ctx fn = fmp_stage_roots infos2 ctx2 fn
Proof
  strip_tac >>
  `fmp_entry_touch_blocks infos (strip_dalloca_restores fn) =
   fmp_entry_touch_blocks infos2 (strip_dalloca_restores fn)` by
    metis_tac[fmp_stage_erased_touch_agrees] >>
  `IS_SOME (fmp_stage_root infos ctx fn) = IS_SOME (fmp_stage_root infos2 ctx2 fn)` by
    metis_tac[fmp_stage_has_root_agrees] >>
  `fmp_stage_root infos ctx fn = fmp_stage_root infos2 ctx2 fn` by
    (qpat_x_assum `IS_SOME _ = IS_SOME _` mp_tac >>
     simp[fmp_stage_root_def] >> rpt (COND_CASES_TAC >> simp[]) >>
     Cases_on `split_fmp_entry fn` >> Cases_on `fn.fn_blocks` >>
     simp[] >> rename1 `split_fmp_entry _ = SOME root` >> Cases_on `root` >> simp[]) >>
  `fmp_entry_root_blocks infos (strip_dalloca_restores fn) =
   fmp_entry_root_blocks infos2 (strip_dalloca_restores fn)` by
    metis_tac[fmp_entry_roots_same_touch] >>
  simp[fmp_stage_roots_def]
QED

Theorem call_decode_decision[local]:
  decode_invoke inst = SOME (nm,ops ++ if p then [Var x] else []) /\
  decode_invoke inst = SOME (nm,ops ++ if q then [Var y] else []) ==>
  (p <=> q)
Proof
  Cases_on `p` >> Cases_on `q` >> simp[] >> strip_tac >> gvs[]
QED

Theorem call_actual_callee_root[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  lookup_function nm C.ctx_functions = SOME callee /\
  callee.fn_fmp_signature = NONE /\ C.ctx_entry <> SOME nm /\
  o1_walk_view rpolicy 3 C' fn observed /\ MEM nm (fn_invoke_targets fn) /\
  lookup_function nm observed.cu_context.ctx_functions = SOME seen /\
  seen.fn_fmp_signature = SOME sig ==>
  ?callee' infos_c ctx_c runner_c.
    lookup_function nm C'.ctx_functions = SOME callee' /\
    fmp_stage_lowered infos_c ctx_c runner_c callee callee' /\
    ~fn_is_context_entry ctx_c callee /\
    (sig.fms_has_fmp_param <=> IS_SOME (fmp_stage_root infos_c ctx_c callee))
Proof
  strip_tac >> drule_all fmp_call_actual_witness >> strip_tac >>
  rename1 `o1_walk_view rpolicy 3 C' callee obs_c` >>
  `callee.fn_name = nm` by metis_tac[lookup_function_name] >>
  `~fn_is_context_entry obs_c.cu_context callee` by
    simp[fn_is_context_entry_def] >>
  drule_all fmp_call_lowered_signature_root >> strip_tac >>
  drule_all fmp_call_walk_signature >> strip_tac >>
  gvs[] >> metis_tac[]
QED

Theorem call_consumes_runner[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  FLOOKUP infos nm = SOME (fmp_info_of_signature sig) /\ sig.fms_has_fmp_param /\
  IS_SOME (fmp_stage_root infos ctx fn) ==>
  fmp_stage_roots infos ctx fn <> [] /\
  ~fmp_stage_before_root infos ctx fn s.vs_current_bb s.vs_inst_idx
Proof
  simp[optionTheory.IS_SOME_EXISTS, active_inst_def] >> strip_tac >>
  rename1 `fmp_stage_root infos ctx fn = SOME p` >> PairCases_on `p` >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule venomExecProofsTheory.MEM_lookup_block >>
     fs[wf_function_def, fn_labels_def]) >>
  Cases_on `fn_is_context_entry ctx fn`
  >- (`MEM s.vs_current_bb (cfg_analyze fn).cfg_dfs_pre` by
        (irule current_all_labels_dfs_pre >>
         simp[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
      `fmp_callee_info infos inst = SOME (fmp_info_of_signature sig)` by
        fs[fmp_callee_info_def, fmp_invoke_target_def, decode_invoke_def, AllCaseEqs()] >>
      `MEM bb (fmp_entry_touch_blocks infos fn)` by
        (simp[fmp_entry_touch_blocks_def, MEM_FILTER, EXISTS_MEM] >>
         qexists_tac `inst` >> simp[fmp_info_of_signature_def] >>
         metis_tac[EL_MEM]) >>
      `fmp_stage_roots infos ctx fn <> [] /\
       fmp_stage_entry_phase infos ctx fn s.vs_current_bb s.vs_inst_idx =
       FmpAfterUse` by (irule fmp_stage_entry_touch_locked >> simp[] >> metis_tac[]) >>
      simp[fmp_stage_before_root_def]) >>
  Cases_on `p0 = s.vs_current_bb` >>
  simp[fmp_stage_before_root_def, fmp_stage_root_at_def, fmp_stage_roots_def,
       alistTheory.ALOOKUP_def] >>
  `p1 <= s.vs_inst_idx` by
    (irule fmp_stage_past_root >>
     qexistsl_tac [`bb`, `ctx`, `fn`, `fn'`, `infos`, `p0`, `runner`] >>
     gvs[]) >>
  decide_tac
QED

Theorem fmp_invoke_frontier_le:
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t /\
  wf_function fn /\ fn_inst_wf fn /\ all_reachable fn /\ wf_function fn' /\
  fn.fn_fmp_signature = NONE /\ active_inst fn inst s /\ active_inst fn' inst' t /\
  inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,ops) /\
  decode_invoke inst' = SOME (nm,ops ++ extra) /\ extra <> [] ==>
  lo <= w2n s.vs_fmp
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn') /\ fn_inst_ids_distinct fn'` by
    fs[wf_function_def] >>
  drule_all call_frame_witness >> strip_tac >>
  `MEM inst (fn_insts fn) /\ MEM inst' (fn_insts fn')` by
    metis_tac[contextActiveInstPropsTheory.active_inst_mem_fn_insts] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        EL s.vs_inst_idx bb.bb_instructions = inst` by
    (fs[active_inst_def] >> metis_tac[venomExecProofsTheory.wf_lookup_block]) >>
  qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ T _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [fmp_frame_rel_def, LET_THM]) >>
  rename1 `fmp_stage_lowered fi fc fr fn fn'` >>
  `(fmp_stage_root fi fc fn = NONE /\ inst' = inst) \/
    ?sp sp'. fmp_lower_inst fi (strip_ctx_dalloca_restores fc) fr sp inst =
      SOME ([inst'],sp')` by metis_tac[call_witness_target] >>
  qpat_assum `fmp_stage_lowered fi fc fr fn fn'`
    (mp_then (Pos hd) (qspecl_then [`ops`,`nm`,`inst'`,`inst`] mp_tac)
       call_witness_decode) >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  `sig.fms_has_fmp_param` by
    (Cases_on `sig.fms_has_fmp_param` >> fs[]) >>
  `IS_SOME (fmp_stage_root fi fc fn)` by fs[] >>
  drule_all call_consumes_runner >> strip_tac >>
  `fmp_is_reclaim_point fi inst` by
    fs[fmp_is_reclaim_point_def, fmp_callee_info_def, fmp_invoke_target_def,
       decode_invoke_def, AllCaseEqs(), fmp_info_of_signature_def] >>
  `pre_fmp_syntax_ok fn` by
    fs[fmp_stage_lowered_def, LET_THM] >>
  Cases_on `fmp_stage_roots fi fc fn` >> gs[] >>
  Cases_on `fn_is_context_entry fc fn` >> gvs[] >>
  drule_all fmp_postpop_frontier >>
  simp[fmpLowerSequenceExecTheory.fmp_frontier_rel_def]
QED

Theorem call_match_witnesses[local]:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp_frame_rel sm fmp0 raw0 eb elo lo T fn fn' PG G tv s t /\
  wf_function fn /\ all_reachable fn /\ wf_function fn' /\ fn.fn_fmp_signature = NONE /\
  active_inst fn inst s /\ active_inst fn' inst' t /\
  MEM inst (fn_insts fn) /\ inst.inst_opcode = INVOKE /\
  decode_invoke inst = SOME (nm,ops) /\
  fmp_stage_lowered infos_a observed.cu_context runner_a fn fn' /\
  o1_walk_view rpolicy 3 C' fn observed /\
  lookup_function nm C.ctx_functions = SOME callee /\
  callee.fn_fmp_signature = NONE /\ C.ctx_entry <> SOME nm ==>
  ?callee' infos_c ctx_c runner_c extra.
    lookup_function nm C'.ctx_functions = SOME callee' /\
    fmp_stage_lowered infos_c ctx_c runner_c callee callee' /\
    ~fn_is_context_entry ctx_c callee /\ inst'.inst_opcode = INVOKE /\
    decode_invoke inst' = SOME (nm,ops ++ extra) /\
    ((extra = [] /\ fmp_stage_root infos_c ctx_c callee = NONE) \/
     (?runner. extra = [Var runner] /\ lookup_var runner t = SOME (n2w lo) /\
       IS_SOME (fmp_stage_root infos_c ctx_c callee)))
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn') /\ fn_inst_ids_distinct fn'` by
    gvs[wf_function_def] >>
  drule_all call_frame_witness >> strip_tac >>
  `MEM inst' (fn_insts fn')` by
    (gvs[active_inst_def, fn_insts_def, MEM_fn_insts_blocks_iff] >>
     metis_tac[EL_MEM]) >>
  `?seen sig. lookup_function nm ctx.ctx_functions = SOME seen /\
    seen.fn_fmp_signature = SOME sig /\
    inst'.inst_opcode = INVOKE /\
    decode_invoke inst' = SOME (nm,ops ++ if sig.fms_has_fmp_param then [Var runner] else []) /\
    (sig.fms_has_fmp_param ==> lookup_var runner t = SOME (n2w lo))` by
    (`(fmp_stage_root infos ctx fn = NONE /\ inst' = inst) \/
      ?sp sp'. fmp_lower_inst infos (strip_ctx_dalloca_restores ctx) runner sp inst = SOME ([inst'],sp')` by
       metis_tac[call_witness_target] >>
     qpat_assum `fmp_stage_lowered infos ctx runner _ _`
       (mp_then (Pos hd) (qspecl_then [`ops`,`nm`,`inst'`,`inst`] mp_tac)
          call_witness_decode) >>
     (impl_tac >- metis_tac[]) >> strip_tac >>
     `sig.fms_has_fmp_param ==> lookup_var runner t = SOME (n2w lo)` by
       (strip_tac >>
        `IS_SOME (fmp_stage_root infos ctx fn)` by metis_tac[] >>
        drule_all call_consumes_runner >> metis_tac[]) >>
     metis_tac[]) >>
  `(fmp_stage_root infos_a observed.cu_context fn = NONE /\ inst' = inst) \/
   ?sp sp'. fmp_lower_inst infos_a (strip_ctx_dalloca_restores observed.cu_context) runner_a sp inst =
     SOME ([inst'],sp')` by
    metis_tac[call_witness_target] >>
  qpat_assum `fmp_stage_lowered infos_a _ _ _ _`
    (mp_then (Pos hd) (qspecl_then [`ops`,`nm`,`inst'`,`inst`] mp_tac)
       call_witness_decode) >>
  (impl_tac >- metis_tac[]) >> strip_tac >>
  rename1 `FLOOKUP infos_a nm = SOME (fmp_info_of_signature sig_a)` >>
  `sig.fms_has_fmp_param = sig_a.fms_has_fmp_param` by
    (irule call_decode_decision >> metis_tac[]) >>
  `MEM nm (fn_invoke_targets fn)` by
    (gvs[venomFnScheduleRunnerTheory.fn_invoke_targets_def,
         fcgDefsTheory.fcg_scan_function_def, mem_get_invoke_targets,
         decode_invoke_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all call_actual_callee_root >> strip_tac >>
  rename1 `lookup_function nm C'.ctx_functions = SOME actual` >>
  qexistsl [`actual`,`infos_c`,`ctx_c`,`runner_c`,
    `if sig.fms_has_fmp_param then [Var runner] else []`] >>
  simp[] >> Cases_on `sig.fms_has_fmp_param` >> gvs[] >>
  metis_tac[optionTheory.IS_SOME_EQ_NOT_NONE]
QED

Theorem fmp_call_match:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn ivk s /\ active_inst fn ivk s /\
  ivk.inst_opcode = INVOKE /\ decode_invoke ivk = SOME (nm,ops) /\
  C.ctx_entry <> SOME nm /\
  lookup_function nm C.ctx_functions = SOME callee /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  active_inst fn' ivk' t ==>
  ?callee' infos_c ctx_c runner_c extra.
    lookup_function nm C'.ctx_functions = SOME callee' /\
    fmp_stage_lowered infos_c ctx_c runner_c callee callee' /\
    ~fn_is_context_entry ctx_c callee /\ ivk'.inst_opcode = INVOKE /\
    decode_invoke ivk' = SOME (nm,ops ++ extra) /\
    wf_function callee /\ first_block_no_phi callee /\
    ((extra = [] /\ fmp_stage_root infos_c ctx_c callee = NONE) \/
     (?runner. extra = [Var runner] /\ lookup_var runner t = SOME (n2w lo) /\
       IS_SOME (fmp_stage_root infos_c ctx_c callee)))
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn /\ all_reachable fn` by gvs[o1_fn_shape_def, make_ssa_input_ok_def] >>
  `lookup_function fn.fn_name C.ctx_functions = SOME fn` by
    (irule venomInstPropsTheory.lookup_function_self >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, ctx_wf_def,
         ctx_distinct_fn_names_def, ctx_fn_names_def]) >>
  drule_all fmp_call_actual_witness >> strip_tac >> fs[] >>
  `wf_function callee /\ first_block_no_phi callee /\
    callee.fn_fmp_signature = NONE` by
    (`MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
     gvs[fmp_stage_ctx_def, o1_ctx_shape_def, o1_fn_shape_def,
         o1_inv_def, o1_static_inv_def, fmp_free_ctx_def, EVERY_MEM] >> metis_tac[]) >>
  `fmp_frame_rel sm fmp0 raw0 (fmp_frame_base raw0 stk)
    (fmp_frame_lo fmp0 ts) lo T fn fn' PG G tn.t_var s t` by
    gvs[fmp_stage_rel_def] >>
  `wf_function fn'` by metis_tac[fmp_call_target_wf] >>
  gvs[] >> drule_all call_match_witnesses >> strip_tac >>
  qexistsl [`callee'`,`infos_c`,`ctx_c`,`runner_c`,`extra`] >> simp[]
QED

Theorem fmp_stage_entry_phase_agrees:
  fmp_stage_lowered infos ctx runner fn fn' /\
  fmp_stage_lowered infos2 ctx2 runner2 fn fn' /\ wf_function fn /\
  all_reachable fn /\ fn_inst_ids_distinct fn' /\ fn.fn_fmp_signature = NONE /\
  fn_is_context_entry ctx fn /\ fn_is_context_entry ctx2 fn ==>
  fmp_stage_entry_phase infos ctx fn lbl idx =
  fmp_stage_entry_phase infos2 ctx2 fn lbl idx
Proof
  strip_tac >>
  `fmp_entry_touch_blocks infos (strip_dalloca_restores fn) =
   fmp_entry_touch_blocks infos2 (strip_dalloca_restores fn)` by
    metis_tac[fmp_stage_erased_touch_agrees] >>
  `fmp_stage_roots infos ctx fn = fmp_stage_roots infos2 ctx2 fn` by
    metis_tac[fmp_stage_entry_roots_agree] >>
  simp[fmp_stage_entry_phase_def, fmp_stage_root_at_def,
       fmp_entry_phase_def, fmp_entry_after_use_def]
QED
