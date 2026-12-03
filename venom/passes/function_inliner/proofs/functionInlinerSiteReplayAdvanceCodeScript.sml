Theory functionInlinerSiteReplayAdvanceCode
Ancestors
  functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteInv functionInlinerContract
  functionInlinerSiteLayout stackPlanTypes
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

Theorem inl_site_replay_retained_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE ==>
  a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (drule_all inl_site_position_wf >> simp[wf_function_def]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `active_inst a.ia_fn i a.ia_state` by
    (Cases_on `f.if_fn = site.site_caller` >> fs[inl_site_frame_position_def]
     >- (`ALL_DISTINCT (fn_labels site.site_caller)` by fs[wf_function_def] >>
         drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >> strip_tac >>
         `(f.if_state.vs_current_bb = site.site_block.bb_label ==>
            f.if_state.vs_inst_idx <> site.site_index)` by
           (qpat_assum `inl_site_layout _ _ _ _ _ _`
              (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
            rpt strip_tac >> `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
            `i = call` by metis_tac[optionTheory.SOME_11] >> fs[]) >>
         drule_all inl_site_layout_caller_inst >>
         simp[inl_caller_pc_def, LET_THM] >> strip_tac >>
         irule lookup_instruction_active >>
         fs[inl_caller_pc_def, LET_THM] >> metis_tac[]) >>
     fs[active_inst_def] >> metis_tac[]) >>
  metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_site_replay_cloned_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f (g::gs) a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ ~is_param_opcode i.inst_opcode /\
  i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP ==>
  inline_inst_fields a.ia_inst =
    inline_inst_fields (clone_instruction site.site_prefix (fn_labels site.site_callee) i)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels site.site_callee) /\ ALL_DISTINCT (fn_labels site.site_target)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  qpat_assum `f.if_fn = _` (RULE_ASSUM_TAC o PURE_ONCE_REWRITE_RULE o single) >>
  `?bb. lookup_block f.if_state.vs_current_bb site.site_callee.fn_blocks = SOME bb /\
        get_instruction bb f.if_state.vs_inst_idx = SOME i` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
  pop_assum strip_assume_tac >> drule_all inl_site_layout_clone_inst >> strip_tac >>
  `active_inst site.site_target j a.ia_state` by
    (irule lookup_instruction_active >> metis_tac[]) >>
  `j = a.ia_inst` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11] >>
  fs[]
QED

Triviality inl_active_jump_labels:
  wf_function fn /\ active_inst fn i s /\
  (i.inst_opcode = JMP \/ i.inst_opcode = JNZ) /\ MEM (Label l) i.inst_operands ==>
  MEM l (fn_labels fn)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `is_terminator i.inst_opcode` by metis_tac[is_terminator_def] >>
  drule_all simplifyCfgMergeRunsTheory.scfg_active_terminator_last >> strip_tac >>
  `MEM l (bb_succs bb)` by
    (Cases_on `bb.bb_instructions` >> fs[bb_succs_def, get_successors_def, MEM_MAP, MEM_FILTER] >>
     qexists_tac `SOME l` >> simp[] >> qexists_tac `Label l` >> simp[get_label_def]) >>
  fs[wf_function_def, fn_succs_closed_def] >> metis_tac[]
QED

Theorem inl_site_replay_jump_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f rest a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  (i.inst_opcode = JMP /\ i.inst_operands = [Label l] \/
   i.inst_opcode = JNZ /\ i.inst_operands = [op; Label l; Label r] /\ ~is_label_operand op) ==>
  let lab = if rest = [] then I else STRCAT site.site_prefix in
    a.ia_inst.inst_opcode = i.inst_opcode /\
    a.ia_inst.inst_operands =
      if i.inst_opcode = JMP then [Label (lab l)]
      else [inl_map_operand f.if_var op; Label (lab l); Label (lab r)]
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\
   ~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    fs[is_param_opcode_def] >>
  Cases_on `rest`
  >- (drule_all inl_site_replay_retained_code >> strip_tac >>
      fs[inl_site_frame_position_def, LET_THM] >>
      Cases_on `op` >> gvs[inl_map_operand_def]) >>
  drule_all inl_site_replay_cloned_code >> strip_tac >>
  `MEM l (fn_labels f.if_fn)` by
    (irule inl_active_jump_labels >> simp[] >> qexistsl_tac [`i`, `f.if_state`] >> simp[] >>
     qpat_x_assum `_ \/ _` strip_assume_tac >> simp[]) >>
  qpat_x_assum `(_ /\ _) \/ _` strip_assume_tac
  >- gvs[inl_site_frame_position_def, LET_THM, inline_inst_fields_def,
         clone_instruction_def, clone_operand_def] >>
  `MEM r (fn_labels f.if_fn)` by
    (irule inl_active_jump_labels >> simp[] >> qexistsl_tac [`i`, `f.if_state`] >> simp[]) >>
  Cases_on `op` >>
  gvs[inl_site_frame_position_def, LET_THM, inline_inst_fields_def,
      clone_instruction_def, clone_operand_def, inl_map_operand_def, is_label_operand_def]
QED

Theorem inl_site_replay_jump:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f rest a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  inl_R lo D tn sites dyn clone_ids (f::rest) a.ia_state /\
  (i.inst_opcode = JMP /\ i.inst_operands = [Label l] \/
   i.inst_opcode = JNZ /\ i.inst_operands = [op; Label l; Label r] /\ ~is_label_operand op /\
   ?x. eval_operand op f.if_state = SOME x /\
       eval_operand (inl_map_operand f.if_var op) a.ia_state = SOME x) /\
  step_inst_base i f.if_state = OK post ==>
  ?k. post = jump_to k f.if_state /\ is_terminator a.ia_inst.inst_opcode /\
      step_inst_base a.ia_inst a.ia_state = OK
        (jump_to (if rest = [] then k else STRCAT site.site_prefix k) a.ia_state) /\
      inl_R lo D tn sites dyn clone_ids ((f with if_state := post)::rest)
        (jump_to (if rest = [] then k else STRCAT site.site_prefix k) a.ia_state)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `lab = if rest = [] then I else STRCAT site.site_prefix` >>
  `a.ia_inst.inst_opcode = i.inst_opcode /\ a.ia_inst.inst_operands =
      if i.inst_opcode = JMP then [Label (lab l)]
      else [inl_map_operand f.if_var op; Label (lab l); Label (lab r)]` by
    (qpat_assum `Abbrev (lab = _)` (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     irule (SIMP_RULE (bool_ss) [LET_THM] inl_site_replay_jump_code) >>
     metis_tac[]) >>
  `is_terminator a.ia_inst.inst_opcode` by metis_tac[is_terminator_def] >>
  `?k. post = jump_to k f.if_state /\
       step_inst_base a.ia_inst a.ia_state = OK (jump_to (lab k) a.ia_state) /\
       inl_R lo D tn sites dyn clone_ids ((f with if_state := post)::rest)
         (jump_to (lab k) a.ia_state)` by
    (irule inl_branch_step >> simp[] >>
     qexistsl_tac [`l`, `i`] >> simp[] >>
     qpat_x_assum `(_ /\ _) \/ _` strip_assume_tac >> simp[] >>
     qexistsl_tac [`op`, `inl_map_operand f.if_var op`, `r`, `x`] >> simp[]) >>
  Cases_on `rest` >> fs[Abbr`lab`] >> metis_tac[]
QED
