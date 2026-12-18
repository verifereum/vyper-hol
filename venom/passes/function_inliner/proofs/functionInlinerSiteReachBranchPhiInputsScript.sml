Theory functionInlinerSiteReachBranchPhiInputs
Ancestors
  functionInlinerSiteReachBranch functionInlinerSiteFitVarSupport
  functionInlinerSiteFitDynamic functionInlinerSiteGuard functionInlinerSiteRun
  frameRawProjection frameCfgBoundary frameOriginHistoryCompletedWrites reachableNonhalted
  frameJointTransition o1LowerDloadEntryFetch makeSsaCurrentPhiBatchRuntime
  functionInlinerSiteReachCalls functionInlinerSiteShape
  simplifyCfgAvailability simplifyCfgMergeEntry o1ContractSimplifyCfgSrcFrame
  blockPrefixEquiv functionInlinerWf cfgNormBase venomWfProps dfAnalyzeProofs cfgTransform
  o1PassContract contextRawReachable contextCodegenRelProps venomExecProofs ctxLookupAgreeHelpers
  functionInlinerSiteReachSync functionInlinerSiteRel functionInlinerContract
  functionInlinerSiteLayout functionInlinerDefs contextCodegenRel o1LowerDloadJointRelation
  unitTransformDefs unitShapeDefs o2UnitShapeProps o2FunctionInlinerContract venomInst venomWf venomState venomExecSemantics
  finite_map list rich_list option pair arithmetic string

(* Establish source readiness before any of the destination PHIs write. *)
Triviality source_phi_path:
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable vs C stk PG G tn fn i s /\ wf_function fn /\ fn_inst_wf fn ==>
  ?pb path. lookup_block s.vs_current_bb fn.fn_blocks = SOME pb /\
    scfg_path_defined fn path pb s.vs_inst_idx s
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `?r. fn_entry_state fn r /\ frame_reach C fn r i s` by
    (irule scfg_frame_reachable_entry_root >> simp[EVERY_MEM] >>
     metis_tac[lookup_function_MEM, EVERY_MEM]) >>
  metis_tac[scfg_frame_path_defined]
QED

Triviality source_branch_successor:
  wf_function fn /\ active_inst fn i s /\ is_terminator i.inst_opcode /\
  step_inst_base i s = OK (jump_to l s) /\ ~s.vs_halted ==>
  ?pb sb. lookup_block s.vs_current_bb fn.fn_blocks = SOME pb /\
    lookup_block l fn.fn_blocks = SOME sb /\
    s.vs_inst_idx = PRE (LENGTH pb.bb_instructions) /\
    EL s.vs_inst_idx pb.bb_instructions = i /\ MEM l (bb_succs pb)
Proof
  strip_tac >>
  `~(jump_to l s).vs_halted` by simp[jump_to_def] >>
  drule_all successful_terminator_successor >> simp[jump_to_def] >> strip_tac >>
  fs[active_inst_def] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by
    metis_tac[wf_function_def, bb_well_formed_def] >>
  `bb.bb_instructions <> []` by (Cases_on `bb.bb_instructions` >> fs[]) >>
  `LAST bb.bb_instructions = i` by (simp[LAST_EL] >> metis_tac[]) >>
  `MEM l (bb_succs bb)` by simp[bb_succs_nonempty] >>
  `MEM l (fn_labels fn)` by metis_tac[wf_function_def, fn_succs_closed_def] >>
  fs[fn_labels_def] >> metis_tac[lookup_block_exists]
QED

Triviality source_branch_phi_ready:
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME pb /\
  lookup_block l fn.fn_blocks = SOME sb /\
  MEM l (bb_succs pb) /\ EL s.vs_inst_idx pb.bb_instructions = bi /\
  s.vs_inst_idx < LENGTH pb.bb_instructions /\ is_terminator bi.inst_opcode /\
  scfg_path_defined fn path pb s.vs_inst_idx s /\
  MEM i sb.bb_instructions /\ i.inst_opcode = PHI /\
  resolve_phi s.vs_current_bb i.inst_operands = SOME (Var u) ==>
  IS_SOME (lookup_var u s)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM pb fn.fn_blocks /\ MEM sb fn.fn_blocks /\
   pb.bb_label = s.vs_current_bb /\ sb.bb_label = l` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn_cfg_edge fn s.vs_current_bb l` by metis_tac[fn_cfg_edge_def] >>
  `MEM (s.vs_current_bb,u) (phi_pairs i.inst_operands)` by metis_tac[resolve_phi_pair] >>
  `def_on_all_paths fn pb NONE u` by
    (fs[fn_defs_reach_uses_def] >> metis_tac[]) >>
  `def_on_all_paths fn pb (SOME bi) u` by
    (irule def_on_all_paths_before_terminator >>
     simp[] >> metis_tac[wf_function_def, fn_inst_wf_every_bb, EL_MEM, EVERY_MEM]) >>
  irule scfg_path_use_defined >> metis_tac[]
QED

Theorem inl_reach_source_branch_shape:
  inliner_shape_ok C /\
  frame_reachable vs C stk PG G tn fn i s ==>
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  fn_phis_cover_preds fn /\
  (!bb j. MEM bb fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !l. op = Label l ==> MEM l (fn_labels fn)) j.inst_operands)
Proof
  strip_tac >> drule_all inl_reach_source_shape >> strip_tac >>
  fs[o1_fn_shape_def] >> rpt strip_tac >>
  `MEM j (fn_insts fn)` by metis_tac[venomFnInstsProofsTheory.MEM_fn_insts] >>
  fs[inliner_shape_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]
QED

Triviality inl_reach_source_jump:
  inst_wf i /\ label_positions_ok i /\
  (!v. MEM (Var v) i.inst_operands ==> IS_SOME (lookup_var v s)) /\
  MEM i.inst_opcode [JMP;JNZ] ==>
  ?l. step_inst_base i s = OK (jump_to l s)
Proof
  simp[MEM] >> strip_tac >> gvs[inst_wf_def, label_positions_ok_def,
    step_inst_base_opcode_eqs, LET_THM]
  >- metis_tac[] >>
  rename1 `~is_label_operand selector` >>
  `EVERY (\op. IS_SOME (eval_operand op s)) [selector]` by
    (irule inl_reach_plain_operands >> simp[]) >>
  Cases_on `eval_operand selector s` >> gvs[] >> IF_CASES_TAC >> metis_tac[]
QED

Theorem inl_reach_branch_progress_from_step:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\
  is_terminator i.inst_opcode /\ step_inst_base i s = OK (jump_to l s) ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_then assume_tac scfg_frame_reachable_active >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `~s.vs_halted` by metis_tac[frame_reachable_not_halted] >>
  `i.inst_opcode <> INVOKE` by (Cases_on `i.inst_opcode` >> fs[is_terminator_def]) >>
  drule_all_then strip_assume_tac source_branch_successor >>
  drule_all source_phi_path >>
  disch_then (qx_choosel_then [`from_bb`,`path`] strip_assume_tac) >>
  `from_bb = pb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `from_bb = pb` SUBST_ALL_TAC >>
  `s.vs_inst_idx < LENGTH pb.bb_instructions` by
    (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
     simp[get_instruction_def, AllCaseEqs()]) >>
  `MEM sb fn.fn_blocks /\ sb.bb_label = l` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `fn_cfg_edge fn s.vs_current_bb l` by
    metis_tac[fn_cfg_edge_def, lookup_block_MEM, lookup_block_label] >>
  `?sp. eval_phis (jump_to l s) sb.bb_instructions = OK sp` by
    (irule current_phi_batch_success_all >> rpt strip_tac >>
     rename1 `MEM j sb.bb_instructions` >>
     `inst_wf j` by (fs[fn_inst_wf_def, EVERY_MEM] >> metis_tac[]) >>
     `phi_well_formed j.inst_operands /\ LENGTH j.inst_outputs = 1` by
       (qpat_x_assum `inst_wf j` mp_tac >> simp[inst_wf_def]) >>
     `?v. MEM (s.vs_current_bb,v) (phi_pairs j.inst_operands)` by
       metis_tac[fn_phis_cover_preds_def] >>
     `?selected. resolve_phi s.vs_current_bb j.inst_operands = SOME (Var selected)` by
       metis_tac[phi_pairs_resolve_phi_some, resolve_phi_well_formed] >>
     `IS_SOME (lookup_var selected s)` by
       (mp_tac (Q.INST [`bi` |-> `i`, `i` |-> `j`, `u` |-> `selected`]
           (SPEC_ALL source_branch_phi_ready)) >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
     Cases_on `j.inst_outputs` >> gvs[eval_one_phi_def, eval_operand_def, jump_to_def,
       lookup_var_def, optionTheory.IS_SOME_EXISTS]) >>
  `enters_block fn (jump_to l s) (sp with vs_inst_idx := phi_prefix_length sb.bb_instructions)` by
    (simp[enters_block_def] >> qexists_tac `sb` >> simp[jump_to_def]) >>
  drule_all_then strip_assume_tac ld_wf_enters_block_fetch >>
  `~(jump_to l s).vs_halted` by simp[jump_to_def] >>
  `step_inst 0 C i s = OK (jump_to l s)` by simp[step_inst_non_invoke] >>
  qexists_tac `SOME (OriginBlock 0 (jump_to l s))` >>
  asm_simp_tac bool_ss [joint_transition_block_iff] >>
  qexistsl_tac [`sp with vs_inst_idx := phi_prefix_length sb.bb_instructions`,`inst`] >>
  asm_rewrite_tac[]
QED

Theorem inl_reach_branch_progress_at:
  inliner_shape_ok_at shape C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\
  MEM i.inst_opcode [JMP;JNZ] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  strip_tac >>
  drule_all_then strip_assume_tac inl_reach_source_shape_at >>
  drule_all_then strip_assume_tac inl_reach_source_cursor_at >>
  `inst_shape_ok i` by
    (mp_tac (Q.INST [`inst` |-> `i`] (SPEC_ALL inst_shape_ok_at_regular_opcode)) >>
     fs[MEM]) >>
  `label_positions_ok i` by fs[inst_shape_ok_def] >>
  drule_all_then (qx_choose_then `l` assume_tac) inl_reach_source_jump >>
  `is_terminator i.inst_opcode` by fs[MEM,is_terminator_def] >>
  metis_tac[inl_reach_branch_progress_from_step]
QED

Theorem inl_reach_branch_progress:
  inliner_shape_ok C /\ o1_run_state_ok vs /\
  frame_reachable vs C stk PG G tn fn i s /\
  MEM i.inst_opcode [JMP;JNZ] ==>
  ?ev dst. joint_transition C (JointConfig stk PG G tn fn i s oms om hs h) ev dst
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_reach_branch_progress_at))
QED

(* Unlike the forward clone simulation, this equation also reflects NONE. *)
Triviality clone_phi_selector:
  !ops. phi_well_formed ops /\
    EVERY (\op. !l. op = Label l ==> MEM l labels) ops ==>
    resolve_phi (STRCAT p prev) (MAP (clone_operand p labels) ops) =
      OPTION_MAP (inl_map_operand (STRCAT p)) (resolve_phi prev ops)
Proof
  recInduct phi_well_formed_ind >>
  rw[phi_well_formed_def, resolve_phi_def, clone_operand_def] >>
  gvs[resolve_phi_def, STRCAT_11, inl_map_operand_def]
QED

Triviality successful_phi_prefix:
  !is out. eval_phis t is = OK out /\ MEM j (TAKE (phi_prefix_length is) is) ==>
    ?v x. eval_one_phi t j = SOME (v,x)
Proof
  Induct >> simp[phi_prefix_length_def, eval_phis_def] >>
  rpt gen_tac >> Cases_on `h.inst_opcode = PHI` >> simp[] >>
  Cases_on `eval_one_phi t h` >> simp[] >>
  Cases_on `x` >> simp[AllCaseEqs()] >> metis_tac[]
QED

Triviality prefix_phi_selection:
  !is js. MAP inline_inst_fields js = MAP (inline_inst_fields o edit) is /\
  f.if_state.vs_prev_bb = SOME pred /\ tp.vs_prev_bb = SOME tpred /\
  (!j. MEM j js ==> ?v x. eval_one_phi tp j = SOME (v,x)) /\
  (!i. MEM i is ==> phi_well_formed i.inst_operands /\
    (edit i).inst_outputs = MAP f.if_var i.inst_outputs /\
    resolve_phi tpred (edit i).inst_operands =
      OPTION_MAP (inl_map_operand f.if_var) (resolve_phi pred i.inst_operands) /\
    (!u. resolve_phi pred i.inst_operands = SOME (Var u) ==>
      IS_SOME (lookup_var u f.if_state))) ==>
  LIST_REL (inl_reach_phi_selection f tp) is js
Proof
  Induct >> Cases_on `js` >> simp[] >> rpt gen_tac >> strip_tac >>
  conj_tac >-
    (rename1 `inline_inst_fields j = inline_inst_fields (edit i)` >>
     `?v x. eval_one_phi tp j = SOME (v,x)` by metis_tac[] >>
     fs[eval_one_phi_def, AllCaseEqs(), inline_inst_fields_def] >>
     Cases_on `resolve_phi pred i.inst_operands` >> gvs[] >>
     `?u. x' = Var u` by metis_tac[resolve_phi_well_formed] >>
     gvs[inl_map_operand_def, inl_reach_phi_selection_def] >>
     Cases_on `i.inst_outputs` >> fs[] >> metis_tac[]) >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

Triviality caller_phi_prefix_fields:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_caller.fn_blocks = SOME sb /\
  lookup_block l site.site_target.fn_blocks = SOME tb ==>
  (l = site.site_block.bb_label ==>
   phi_prefix_length sb.bb_instructions <= site.site_index) /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
  MAP (inline_inst_fields o
    (if MEM l (bb_succs site.site_block) then
       subst_label_inst site.site_block.bb_label site.site_return else I))
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
Proof
  strip_tac >>
  fs[inl_site_layout_def, LET_THM] >> conj_tac
  >- (disch_then SUBST_ALL_TAC >>
      `sb = site.site_block` by fs[] >> simp[] >>
      qpat_x_assum `get_instruction _ _ = SOME _` mp_tac >>
      `site.site_index < LENGTH site.site_block.bb_instructions` by decide_tac >>
      simp[get_instruction_def] >> strip_tac >>
      irule phi_prefix_length_non_phi >> fs[]) >>
  `bb_succs <|bb_label := site.site_return;
    bb_instructions := DROP (SUC site.site_index) site.site_block.bb_instructions|> =
   bb_succs site.site_block` by simp[inline_return_succs, ADD1] >>
  `site.site_return = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`
    by simp[] >>
  drule_all inl_site_caller_phi_prefix >>
  disch_then (qx_choose_then `dest` strip_assume_tac) >>
  `dest = tb` by metis_tac[SOME_11] >>
  `sb.bb_label = l` by metis_tac[lookup_block_label] >>
  qpat_x_assum `MAP _ _ = MAP _ _` mp_tac >>
  Cases_on `MEM l (bb_succs site.site_block)` >> simp[MAP_MAP_o]
QED

Triviality clone_phi_prefix_fields:
  inl_site_layout C C' id ist ist' site /\
  lookup_block l site.site_callee.fn_blocks = SOME sb /\
  lookup_block (STRCAT site.site_prefix l) site.site_target.fn_blocks = SOME tb ==>
  MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
  MAP (inline_inst_fields o clone_instruction site.site_prefix (fn_labels site.site_callee))
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
Proof
  strip_tac >>
  `MEM l (fn_labels site.site_callee)` by
    metis_tac[lookup_block_label, lookup_block_MEM, fn_labels_def, MEM_MAP] >>
  `sb.bb_instructions <> []` by
    (fs[inl_site_layout_def, LET_THM] >>
     `bb_well_formed sb` by metis_tac[wf_function_def, lookup_block_MEM] >>
     fs[bb_well_formed_def]) >>
  fs[inl_site_layout_def, LET_THM, get_instruction_def, AllCaseEqs()] >>
  `site.site_return = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter`
    by simp[] >>
  `~MEM (STRCAT site.site_prefix l) (fn_labels site.site_caller) /\
    STRCAT site.site_prefix l <> site.site_return` by metis_tac[] >>
  drule_all inl_site_clone_phi_prefix >>
  disch_then (qx_choose_then `dest` strip_assume_tac) >>
  `dest = tb` by metis_tac[SOME_11] >>
  qpat_x_assum `MAP _ _ = MAP _ _` mp_tac >> simp[]
QED

(* With a retained caller PHI, the destination-wide edit and the
   predecessor-specific relabeling need not both take effect. *)
Triviality caller_phi_selector:
  phi_well_formed i.inst_operands /\ ~MEM (Label ret) i.inst_operands /\
  pred <> ret /\ (pred = split ==> repair) ==>
  ((if repair then subst_label_inst split ret else I) i).inst_outputs = i.inst_outputs /\
  resolve_phi (if pred = split then ret else pred) ((if repair then subst_label_inst split ret else I) i).inst_operands =
    OPTION_MAP (inl_map_operand I) (resolve_phi pred i.inst_operands)
Proof
  strip_tac >> Cases_on `repair` >> simp[subst_label_inst_def, LET_THM] >>
  Cases_on `resolve_phi pred i.inst_operands` >>
  fs[inl_map_operand_id, scfg_resolve_phi_subst]
QED

Triviality branch_phi_prefix:
  fn_inst_wf fn /\ MEM sb fn.fn_blocks /\
  f.if_state.vs_prev_bb = SOME pred /\ tp.vs_prev_bb = SOME tpred /\
  eval_phis tp tb.bb_instructions = OK post /\
  MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
  MAP (inline_inst_fields o edit) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
  (!i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI /\ phi_well_formed i.inst_operands ==>
    (edit i).inst_outputs = MAP f.if_var i.inst_outputs /\
    resolve_phi tpred (edit i).inst_operands =
      OPTION_MAP (inl_map_operand f.if_var) (resolve_phi pred i.inst_operands) /\
    (!u. resolve_phi pred i.inst_operands = SOME (Var u) ==>
      IS_SOME (lookup_var u f.if_state))) ==>
  LIST_REL (inl_reach_phi_selection f tp)
    (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
    (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  irule prefix_phi_selection >> conj_tac >- metis_tac[successful_phi_prefix] >>
  qexistsl [`edit`, `pred`, `tpred`] >> simp[] >> gen_tac >> disch_tac >>
  `MEM i sb.bb_instructions /\ i.inst_opcode = PHI` by
    (conj_tac >- metis_tac[MEM_TAKE] >>
     qpat_x_assum `MEM _ (TAKE _ _)` mp_tac >>
     simp[MEM_EL, LENGTH_TAKE_EQ, phi_prefix_length_le] >>
     strip_tac >> fs[listTheory.EL_TAKE, phi_prefix_length_el_phi]) >>
  `inst_wf i` by metis_tac[EVERY_MEM, fn_inst_wf_every_bb] >>
  `phi_well_formed i.inst_operands` by metis_tac[inst_wf_phi_well_formed] >>
  metis_tac[]
QED

Triviality caller_branch_position:
  inl_site_layout C C' id ist ist' site /\
  inl_caller_pc site.site_block.bb_label site.site_index site.site_return s t /\
  lookup_block s.vs_current_bb site.site_caller.fn_blocks = SOME pb /\
  s.vs_inst_idx = PRE (LENGTH pb.bb_instructions) /\ MEM l (bb_succs pb) ==>
  t.vs_current_bb = (if s.vs_current_bb = site.site_block.bb_label then
                     site.site_return else s.vs_current_bb) /\
  (s.vs_current_bb = site.site_block.bb_label ==> MEM l (bb_succs site.site_block)) /\
  s.vs_current_bb <> site.site_return
Proof
  fs[inl_site_layout_def, LET_THM, inl_caller_pc_def] >> strip_tac >>
  `s.vs_current_bb <> site.site_return` by
    (strip_tac >>
     `MEM s.vs_current_bb (fn_labels site.site_caller)` by
       metis_tac[lookup_block_label, lookup_block_MEM, fn_labels_def, MEM_MAP] >>
     metis_tac[]) >>
  Cases_on `s.vs_current_bb = site.site_block.bb_label`
  >- (`pb = site.site_block` by
        (qpat_x_assum `lookup_block s.vs_current_bb _ = _` mp_tac >> simp[]) >>
      `site.site_index < s.vs_inst_idx` by (simp[] >> decide_tac) >>
      qpat_assum `s.vs_current_bb <> site.site_return` mp_tac >>
      qpat_assum `MEM l (bb_succs pb)` mp_tac >>
      qpat_x_assum `t.vs_current_bb = _` mp_tac >> simp[] >> metis_tac[]) >>
  qpat_assum `s.vs_current_bb <> site.site_return` mp_tac >>
  qpat_x_assum `t.vs_current_bb = _` mp_tac >> simp[] >> metis_tac[]
QED

Triviality aligned_branch_context:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w ==>
  ((!g u v. MEM g w.rw_coframes /\ u IN FDOM g.if_state.vs_vars ==>
       g.if_var u <> w.rw_frame.if_var v) /\
   w.rw_frame.if_fn = s.rc_fn /\ w.rw_frame.if_state = s.rc_state /\
   inl_site_frame_position site w.rw_frame w.rw_coframes w.rw_activation /\
   w.rw_activation.ia_fn = t.rc_fn /\ w.rw_activation.ia_state = t.rc_state /\
   s.rc_state.vs_halted = t.rc_state.vs_halted /\
   active_inst s.rc_fn s.rc_inst s.rc_state /\
   EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
   frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
     s.rc_fn s.rc_inst s.rc_state /\
   wf_function s.rc_fn /\ fn_inst_wf s.rc_fn /\ fn_defs_reach_uses s.rc_fn /\
   (!bb j. MEM bb s.rc_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
     EVERY (\op. !l. op = Label l ==> MEM l (fn_labels s.rc_fn)) j.inst_operands))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `inliner_shape_ok C /\ inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[functionInlinerSiteShapeTheory.inliner_shape_context_functions] >>
  `vs.vs_vars = FEMPTY /\ ~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
  fs[inl_reach_aligned_def, inl_reach_active_def, inl_reach_guarded_def] >>
  drule_all inl_fit_distinct_local_names >> strip_tac >>
  drule guarded_frame_reachable_plain >> strip_tac >>
  drule_all inl_reach_source_branch_shape >> strip_tac >>
  fs[inl_site_boundary_def] >>
  fs[inl_R_def, LET_THM] >> metis_tac[]
QED

Triviality aligned_source_branch:
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable vs C stk PG G tn fn i s /\
  wf_function fn /\ fn_inst_wf fn /\ fn_defs_reach_uses fn /\
  active_inst fn i s /\ ~s.vs_halted /\
  is_terminator i.inst_opcode /\ step_inst 0 C i s = OK (jump_to l s) ==>
  ?pb sb. lookup_block s.vs_current_bb fn.fn_blocks = SOME pb /\
    lookup_block l fn.fn_blocks = SOME sb /\
    s.vs_inst_idx = PRE (LENGTH pb.bb_instructions) /\ MEM l (bb_succs pb) /\
    (!j u. MEM j sb.bb_instructions /\ j.inst_opcode = PHI /\
      resolve_phi s.vs_current_bb j.inst_operands = SOME (Var u) ==>
      IS_SOME (lookup_var u s))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `i.inst_opcode <> INVOKE` by
    (strip_tac >> fs[is_terminator_def]) >>
  drule_all source_phi_path >> strip_tac >>
  `step_inst_base i s = OK (jump_to l s)` by fs[step_inst_non_invoke] >>
  drule_all source_branch_successor >> strip_tac >>
  `pb' = pb` by metis_tac[SOME_11] >>
  pop_assum SUBST_ALL_TAC >> qexistsl [`pb`, `sb`] >> simp[] >>
  `s.vs_inst_idx < LENGTH pb.bb_instructions` by
    (fs[active_inst_def] >> metis_tac[lookup_block_MEM, lookup_block_label, same_label_same_block]) >>
  rpt strip_tac >> irule source_branch_phi_ready >> metis_tac[]
QED

Triviality branch_phi_fields:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME pb /\
  f.if_state.vs_inst_idx = PRE (LENGTH pb.bb_instructions) /\ MEM l (bb_succs pb) /\
  lookup_block l f.if_fn.fn_blocks = SOME sb /\
  lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_fn.fn_blocks = SOME tb /\
  (!i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI ==>
    EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels f.if_fn)) i.inst_operands) ==>
  (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
   phi_prefix_length sb.bb_instructions <= site.site_index) /\
  (?edit.
    MAP inline_inst_fields (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions) =
    MAP (inline_inst_fields o edit) (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions) /\
    !i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI /\ phi_well_formed i.inst_operands ==>
      (edit i).inst_outputs = MAP f.if_var i.inst_outputs /\
      resolve_phi a.ia_state.vs_current_bb (edit i).inst_operands =
      OPTION_MAP (inl_map_operand f.if_var) (resolve_phi f.if_state.vs_current_bb i.inst_operands))
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `fs`
  >- (Cases_on `f.if_fn = site.site_caller`
      >- (fs[inl_site_frame_position_def] >>
          `lookup_block l site.site_target.fn_blocks = SOME tb` by metis_tac[] >>
          drule_all caller_phi_prefix_fields >> strip_tac >>
          drule_all caller_branch_position >> strip_tac >>
          simp[] >>
          qexists `if MEM l (bb_succs site.site_block) then
                     subst_label_inst site.site_block.bb_label site.site_return else I` >>
          simp[] >> rpt gen_tac >> strip_tac >>
          `~MEM (Label site.site_return) i.inst_operands` by
            (strip_tac >>
             `MEM site.site_return (fn_labels site.site_caller)` by
               (qpat_x_assum `!i. MEM i sb.bb_instructions /\ _ ==> _`
                  (qspec_then `i` mp_tac) >> simp[EVERY_MEM]) >>
             fs[inl_site_layout_def, LET_THM]) >>
          drule_all caller_phi_selector >> simp[LET_THM]) >>
      fs[inl_site_frame_position_def] >>
      `tb = sb` by metis_tac[SOME_11] >>
      `inl_map_operand I = I` by simp[inl_map_operand_id] >>
      qexists `I` >> simp[]) >>
  fs[inl_site_frame_position_def, inl_clone_pc_def] >>
  `lookup_block (STRCAT site.site_prefix l) site.site_target.fn_blocks = SOME tb` by metis_tac[] >>
  `lookup_block l site.site_callee.fn_blocks = SOME sb` by metis_tac[] >>
  drule_all clone_phi_prefix_fields >> strip_tac >>
  qexists `clone_instruction site.site_prefix (fn_labels site.site_callee)` >>
  simp[clone_instruction_def] >> rpt gen_tac >> strip_tac >>
  conj_tac >- simp[listTheory.MAP_EQ_f] >>
  irule clone_phi_selector >> metis_tac[]
QED

Theorem inl_reach_jump_phi_inputs:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  active_inst f.if_fn i f.if_state /\
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable vs C stk PG G staint f.if_fn i f.if_state /\
  wf_function f.if_fn /\ fn_inst_wf f.if_fn /\ fn_defs_reach_uses f.if_fn /\
  (!bb j. MEM bb f.if_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !name. op = Label name ==> MEM name (fn_labels f.if_fn)) j.inst_operands) /\
  is_terminator i.inst_opcode /\ ~tp.vs_halted /\
  enters_block a.ia_fn tp target /\
  tp = jump_to ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_state /\
  lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_fn.fn_blocks = SOME tb /\
  step_inst 0 C i f.if_state = OK (jump_to l f.if_state) ==>
  ?sb. lookup_block l f.if_fn.fn_blocks = SOME sb /\
    (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
      phi_prefix_length sb.bb_instructions <= site.site_index) /\
    LIST_REL (inl_reach_phi_selection (f with if_state := jump_to l f.if_state) tp)
      (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
      (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)
Proof
  simp[LET_THM] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `~f.if_state.vs_halted` by metis_tac[frame_reachable_not_halted] >>
  drule_all aligned_source_branch >> strip_tac >>
  `?post. eval_phis tp tb.bb_instructions = OK post` by
    (qpat_x_assum `enters_block _ _ _` mp_tac >>
     qpat_assum `tp = jump_to _ _` (fn th => PURE_REWRITE_TAC[th]) >>
     simp[enters_block_def, jump_to_def] >> metis_tac[]) >>
  `!i. MEM i sb.bb_instructions /\ i.inst_opcode = PHI ==>
       EVERY (\op. !lab. op = Label lab ==> MEM lab (fn_labels f.if_fn)) i.inst_operands` by
    metis_tac[lookup_block_MEM] >>
  drule_all branch_phi_fields >> strip_tac >>
  qexists `sb` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `tp = jump_to _ _` SUBST_ALL_TAC >>
  irule branch_phi_prefix >> conj_tac >- (qexists `post` >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qexistsl [`edit`, `f.if_state.vs_current_bb`, `a.ia_state.vs_current_bb`] >>
      simp[jump_to_def, lookup_var_def] >> metis_tac[lookup_var_def]) >>
  qexists `f.if_fn` >> simp[] >> metis_tac[lookup_block_MEM]
QED

Theorem inl_reach_branch_phi_inputs:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\
  active_inst f.if_fn i f.if_state /\
  EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  frame_reachable vs C stk PG G staint f.if_fn i f.if_state /\
  wf_function f.if_fn /\ fn_inst_wf f.if_fn /\ fn_defs_reach_uses f.if_fn /\
  (!bb j. MEM bb f.if_fn.fn_blocks /\ MEM j bb.bb_instructions /\ j.inst_opcode = PHI ==>
    EVERY (\op. !name. op = Label name ==> MEM name (fn_labels f.if_fn)) j.inst_operands) /\
  MEM i.inst_opcode [JMP; JNZ] /\ ~tp.vs_halted /\
  enters_block a.ia_fn tp target /\
  tp = jump_to ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_state /\
  lookup_block ((if fs = [] then I else STRCAT site.site_prefix) l) a.ia_fn.fn_blocks = SOME tb /\
  step_inst 0 C i f.if_state = OK (jump_to l f.if_state) ==>
  ?sb. lookup_block l f.if_fn.fn_blocks = SOME sb /\
    (fs = [] /\ f.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
      phi_prefix_length sb.bb_instructions <= site.site_index) /\
    LIST_REL (inl_reach_phi_selection (f with if_state := jump_to l f.if_state) tp)
      (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
      (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `is_terminator i.inst_opcode` by fs[MEM, is_terminator_def] >>
  drule_all_then ACCEPT_TAC inl_reach_jump_phi_inputs
QED

Theorem inl_reach_aligned_branch_phi_inputs:
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ o1_run_state_ok vs /\
  inl_reach_aligned vs C C' lo D site s t w /\
  MEM s.rc_inst.inst_opcode [JMP; JNZ] /\ ~tp.vs_halted /\
  enters_block t.rc_fn tp tn ==>
  (!g u v. MEM g w.rw_coframes /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> w.rw_frame.if_var v) /\
  (!l tb. tp = jump_to ((if w.rw_coframes = [] then I else STRCAT site.site_prefix) l) t.rc_state /\
          lookup_block ((if w.rw_coframes = [] then I else STRCAT site.site_prefix) l) t.rc_fn.fn_blocks = SOME tb /\
          step_inst 0 C s.rc_inst s.rc_state = OK (jump_to l s.rc_state) ==>
    ?sb. lookup_block l s.rc_fn.fn_blocks = SOME sb /\
      (w.rw_coframes = [] /\ w.rw_frame.if_fn = site.site_caller /\ l = site.site_block.bb_label ==>
       phi_prefix_length sb.bb_instructions <= site.site_index) /\
      LIST_REL (inl_reach_phi_selection (w.rw_frame with if_state := jump_to l s.rc_state) tp)
        (TAKE (phi_prefix_length sb.bb_instructions) sb.bb_instructions)
        (TAKE (phi_prefix_length tb.bb_instructions) tb.bb_instructions))
Proof
  simp[LET_THM] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all aligned_branch_context >> strip_tac >>
  conj_tac >- simp[] >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`f` |-> `w.rw_frame`, `fs` |-> `w.rw_coframes`,
    `a` |-> `w.rw_activation`, `target` |-> `tn`, `i` |-> `s.rc_inst`,
    `stk` |-> `s.rc_stack`, `PG` |-> `s.rc_params`,
    `G` |-> `s.rc_prov`, `staint` |-> `s.rc_taint`]
    (SPEC_ALL inl_reach_branch_phi_inputs)) >>
  simp[] >> disch_then irule >> metis_tac[]
QED
