Theory functionInlinerSiteReplayAdvanceCode
Ancestors
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract
  contextCodegenRel contextCodegenRelProps venomWf venomInst venomInstProofs
  functionInlinerDefs functionInlinerWf venomState venomExecSemantics venomExecProofs
  contextRawReachable cfgTransform allocaFrontierBound finite_map list pred_set string

Theorem inl_site_position_wf:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn ==>
  wf_function a.ia_fn /\ INJ f.if_var UNIV UNIV
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  Cases_on `fs` >> fs[inl_site_frame_position_def, INJ_DEF, STRCAT_11] >>
  Cases_on `f.if_fn = site.site_caller` >> fs[]
QED

Theorem inl_site_replay_value_code:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inl_site_frame_position site f fs a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  ~MEM i.inst_opcode [JMP; JNZ; PHI; INVOKE; RET; RETFMP] /\
  ~is_param_opcode i.inst_opcode ==>
  a.ia_inst.inst_opcode = i.inst_opcode /\ inl_operands_mapped f.if_var i a.ia_inst /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (i.inst_opcode = ALLOCA ==> a.ia_inst.inst_id = f.if_alloca_id i.inst_id)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_site_layout_value_inst >> strip_tac >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (drule_all inl_site_position_wf >> simp[wf_function_def]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `j = a.ia_inst` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11] >>
  fs[]
QED

Triviality inl_output_in_vars:
  MEM i (fn_insts fn) /\ MEM v i.inst_outputs ==> MEM v (fn_all_vars fn)
Proof
  simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff,
       fn_all_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> qexists_tac `bb` >> simp[] >> qexists_tac `i` >> simp[]
QED

Triviality inl_eval_phis_dom:
  !instrs s t names.
    eval_phis s instrs = OK t /\ FDOM s.vs_vars SUBSET names /\
    (!i. MEM i instrs ==> set i.inst_outputs SUBSET names) ==>
    FDOM t.vs_vars SUBSET names
Proof
  Induct >> simp[eval_phis_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  simp[update_var_def, INSERT_SUBSET] >>
  metis_tac[eval_one_phi_output_mem, SUBSET_DEF]
QED

Triviality inl_enters_block_dom:
  FDOM s.vs_vars SUBSET set (fn_all_vars fn) /\ enters_block fn s t ==>
  FDOM t.vs_vars SUBSET set (fn_all_vars fn)
Proof
  simp[enters_block_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  irule inl_eval_phis_dom >> qexistsl_tac [`bb.bb_instructions`, `s`] >> simp[SUBSET_DEF] >>
  rpt strip_tac >> irule inl_output_in_vars >> qexists_tac `i` >>
  simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
  metis_tac[lookup_block_MEM]
QED

Triviality inl_continue_terminator_vars:
  is_terminator i.inst_opcode /\ step_inst fuel C i s = OK t /\ ~t.vs_halted ==>
  t.vs_vars = s.vs_vars
Proof
  strip_tac >>
  `i.inst_opcode <> INVOKE` by (strip_tac >> fs[is_terminator_def]) >>
  fs[step_inst_non_invoke] >> drule_all step_inst_base_ok_terminator_jump >>
  strip_tac >> gvs[step_inst_base_opcode_eqs, jump_to_def, AllCaseEqs()]
QED

Theorem inl_raw_reachable_var_domain:
  !vs C fn i s. raw_reachable vs C fn i s ==>
    vs.vs_vars = FEMPTY /\ fn_inst_wf fn ==>
    FDOM s.vs_vars SUBSET set (fn_all_vars fn)
Proof
  ho_match_mp_tac raw_reachable_strongind >> rpt conj_tac >> rpt gen_tac >>
  strip_tac >> strip_tac
  >- (irule inl_enters_block_dom >>
      qexists_tac `vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
      simp[])
  >- (`inst_wf i` by (fs[active_inst_def, fn_inst_wf_def] >> metis_tac[EL_MEM]) >>
      `i.inst_opcode <> PHI` by metis_tac[simplifyCfgMergeSegmentTheory.scfg_step_OK_nonphi] >>
      drule_all step_inst_fdom >> simp[UNION_SUBSET, SUBSET_DEF] >>
      metis_tac[active_inst_mem_fn_insts, inl_output_in_vars, SUBSET_DEF])
  >- (drule_all inl_continue_terminator_vars >>
      metis_tac[inl_enters_block_dom]) >>
  irule inl_enters_block_dom >>
  metis_tac[venomExecPropsTheory.setup_callee_props, EMPTY_SUBSET]
QED

Theorem inl_site_clone_variable_fresh:
  inl_site_layout C C' id ist ist' site /\ inliner_site_fresh C ist /\
  MEM u (fn_all_vars site.site_caller) ==>
  u <> STRCAT site.site_prefix v
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `MEM site.site_caller (reachable_ctx C).ctx_functions /\
   site.site_prefix = inline_prefix ist.is_inline_count` by
    fs[inl_site_layout_def, LET_THM] >>
  strip_tac >>
  `isPREFIX "inl" u` by
    simp[inline_prefix_def, rich_listTheory.IS_PREFIX_APPEND] >>
  qpat_x_assum `inliner_site_fresh C ist`
    (mp_tac o CONJUNCT2 o PURE_REWRITE_RULE [inliner_site_fresh_def]) >>
  pure_rewrite_tac[EVERY_MEM] >>
  disch_then (qspec_then `site.site_caller` mp_tac) >>
  impl_tac >- simp[] >>
  BETA_TAC >> disch_then (qspec_then `u` mp_tac) >>
  pure_rewrite_tac[MEM_APPEND] >>
  impl_tac >- metis_tac[] >>
  strip_tac >> gvs[inline_prefix_overlap]
QED

Theorem inl_site_replay_frame_disjoint:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  inl_site_frame_position site f fs a /\
  (!g. MEM g fs ==> ?i. raw_reachable vs C g.if_fn i g.if_state) ==>
  !g u v. MEM g fs /\ u IN FDOM g.if_state.vs_vars ==>
    g.if_var u <> f.if_var v
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fs` >> fs[inl_site_frame_position_def] >>
  `fn_inst_wf site.site_caller` by
    (`MEM site.site_caller (reachable_ctx C).ctx_functions` by fs[inl_site_layout_def, LET_THM] >>
     fs[inliner_shape_ok_def, LET_THM, o1PassContractTheory.o1_ctx_shape_def,
        o1PassContractTheory.o1_fn_shape_def, EVERY_MEM]) >>
  rpt strip_tac >> gvs[] >>
  drule_all inl_raw_reachable_var_domain >> strip_tac >>
  `MEM (STRCAT site.site_prefix v) (fn_all_vars site.site_caller)` by
    fs[SUBSET_DEF] >>
  drule_all inl_site_clone_variable_fresh >> simp[]
QED

Theorem inl_site_replay_disjoint:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn i s oms om hs h)
    n owner U B HP H f rest a suspended sites dyn ==>
  !g u v. MEM g rest /\ u IN FDOM g.if_state.vs_vars ==>
    g.if_var u <> f.if_var v
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  drule o1LowerDloadOccurrenceTheory.occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_saved_raw >> strip_tac >>
  `!g. MEM g rest ==> ?k. raw_reachable vs C g.if_fn k g.if_state` by
    (Cases_on `rest` >> fs[] >>
     rename1 `case tail of [] => _ | _ => _` >> Cases_on `tail` >>
     gvs[inl_saved_frame_def] >> metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  irule inl_site_replay_frame_disjoint >> metis_tac[]
QED
