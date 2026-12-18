Theory functionInlinerSiteFitCall
Ancestors
  fcgReachableContext
  functionInlinerSiteFitHistory functionInlinerSiteFitBoundary contextActiveInstProps
  functionInlinerSiteFitDynamic functionInlinerSiteFitAllocNext
  functionInlinerSiteRun functionInlinerSiteCall functionInlinerSiteLayout
  functionInlinerSiteShape functionInlinerSiteRel functionInlinerSiteStep
  functionInlinerSiteGuard functionInlinerContract o2FunctionInlinerContract o2UnitShapeDefs o2UnitShapeProps
  functionInlinerDefs functionInlinerSiteInv o1PassContract
  frameRawProjection frameJointTransition frameExecutionPrefix
  o1LowerDloadOccurrence o1LowerDloadJointRelation o1LowerDloadShared
  reachableNonhalted contextCodegenRel contextCodegenRelProps lowerDloadPtrRawReachable
  allocaFrontierBound ctxLookupAgreeHelpers unitShapeDefs unitTransformDefs
  venomExecProofs venomExecSemantics venomState venomInst venomWf
  stackPlanTypes ptrDiscipline list finite_map pred_set

(* With no incoming edge, entering a callee evaluates no PHIs. *)
Theorem inl_fit_call_entry_fields:
  setup_callee fn args s = SOME cs /\ enters_block fn cs s1 ==>
  s1 = cs /\ cs.vs_params = args /\ cs.vs_vars = FEMPTY /\
  cs.vs_fmp = s.vs_fmp /\ cs.vs_labels = s.vs_labels /\
  cs.vs_allocas = FEMPTY /\ cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0 /\
  ?lbl bb. fn_entry_label fn = SOME lbl /\ cs.vs_current_bb = lbl /\
           lookup_block lbl fn.fn_blocks = SOME bb /\
           phi_prefix_length bb.bb_instructions = 0
Proof
  strip_tac >>
  `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  fs[enters_block_def] >> drule_all eval_phis_no_prev >> strip_tac >>
  `s1 = cs` by simp[venom_state_component_equality] >>
  Cases_on `fn.fn_blocks` >>
  gvs[setup_callee_def, fn_entry_label_def, entry_block_def]
QED

Theorem inl_fit_call_args:
  !ops args.
    inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
    (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
    (!op. MEM op ops ==> op_taint (tn with t_var := f.if_tvar) op = {}) /\
    eval_operands ops f.if_state = SOME args ==>
    ?targs. eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME targs /\
      inl_param_values sites dyn (w2n t.vs_fmp) (MAP (op_prov f.if_occ) ops)
        (MAP (op_prov f.if_prov) ops) args targs
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs(), inl_param_values_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `eval_operand op f.if_state = SOME x` >>
  rename1 `eval_operands ops f.if_state = SOME xs` >>
  `?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
       inl_value_agree_bounded sites dyn (w2n t.vs_fmp) (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y` by
    (`f.if_tvar = (tn with t_var := f.if_tvar).t_var` by simp[] >>
     mp_tac (Q.INST [`tn` |-> `tn with t_var := f.if_tvar`]
       (SPEC_ALL inl_eval_mapped_operand_vars_bounded)) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  `?ys. eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME ys /\
        LENGTH xs = LENGTH ys /\
        (!k. k < LENGTH xs ==>
          inl_value_agree_bounded sites dyn (w2n t.vs_fmp)
            (if k < LENGTH ops then op_prov f.if_occ (EL k ops) else NONE)
            (if k < LENGTH ops then op_prov f.if_prov (EL k ops) else NONE)
            {} (EL k xs) (EL k ys))` by
    (first_x_assum (qspec_then `xs` mp_tac) >>
     simp[inl_param_values_def, EL_MAP]) >>
  qexists_tac `y::ys` >> gvs[] >> Cases >> simp[EL_MAP]
QED

(* Syntactic facts at this reachable INVOKE, including its non-opaque,
   untainted user operands. Its code target is not a local block label. *)
Theorem inl_fit_call_syntax_at:
  inliner_shape_ok_at shape C /\ ctx_wf C /\ taint_ok fn tn ci s /\
  occ_frame_reachable vs C stk PG G tn fn ci s n owner U B HP H /\
  active_inst fn ci s /\ ci.inst_opcode = INVOKE /\
  decode_invoke ci = SOME (nm,ops) ==>
  wf_function fn /\ ci.inst_operands = Label nm::ops /\
  ~MEM nm (fn_labels fn) /\
  (!l. ~MEM (Label l) ops) /\
  (!v. MEM (Var v) ops ==> ~retpc_var fn v) /\
  (!op. MEM op ops ==> op_taint tn op = {})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `EVERY wf_function C.ctx_functions` by metis_tac[inliner_shape_context_functions_at] >>
  drule occ_frame_reachable_projection >> strip_tac >>
  drule_all frameRawProjectionTheory.frame_reachable_raw >> strip_tac >>
  drule_all raw_prefix_in_reachable_ctx >> strip_tac >>
  `MEM fn C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
  `MEM ci (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `ci.inst_operands = Label nm::ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `~MEM nm (fn_labels fn)` by metis_tac[inliner_reachable_call_target_external_at] >>
  drule_all inliner_raw_prefix_shape_at >> strip_tac >>
  drule_all inst_shape_ok_at_invoke_args >> strip_tac >>
  simp[] >> rpt conj_tac
  >- (qx_gen_tac `l` >>
      qpat_assum `EVERY (\op. ~is_label_operand op) ops`
        (mp_tac o Q.SPEC `Label l` o SIMP_RULE bool_ss [EVERY_MEM]) >>
      simp[is_label_operand_def])
  >- (rpt strip_tac >>
      `MEM (Var v) ci.inst_operands` by simp[] >>
      drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  rpt strip_tac >>
  `MEM op ci.inst_operands` by simp[] >>
  drule_all taint_ok_invoke_operand >> simp[]
QED

Theorem inl_fit_call_syntax:
  inliner_shape_ok C /\ ctx_wf C /\ taint_ok fn tn ci s /\
  occ_frame_reachable vs C stk PG G tn fn ci s n owner U B HP H /\
  active_inst fn ci s /\ ci.inst_opcode = INVOKE /\
  decode_invoke ci = SOME (nm,ops) ==>
  wf_function fn /\ ci.inst_operands = Label nm::ops /\
  ~MEM nm (fn_labels fn) /\
  (!l. ~MEM (Label l) ops) /\
  (!v. MEM (Var v) ops ==> ~retpc_var fn v) /\
  (!op. MEM op ops ==> op_taint tn op = {})
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_fit_call_syntax_at))
QED

Theorem inl_fit_retained_invoke_inst:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  wf_function f.if_fn /\ active_inst f.if_fn ci f.if_state /\
  ci.inst_opcode = INVOKE /\ ci.inst_operands = Label nm::ops /\
  ~MEM nm (fn_labels f.if_fn) /\ (!l. ~MEM (Label l) ops) /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\ a.ia_inst.inst_opcode = INVOKE /\
  decode_invoke a.ia_inst = SOME (nm, MAP (inl_map_operand f.if_var) ops) /\
  a.ia_inst.inst_outputs = MAP f.if_var ci.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    metis_tac[inl_at_activation_def, execution_prefix_active] >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  Cases_on `fs`
  >- suspend "retained" >>
  suspend "cloned"
QED

Resume inl_fit_retained_invoke_inst[retained]:
  fs[inl_site_frame_position_def] >>
  `inl_map_operand I = I` by simp[inl_map_operand_id] >>
  Cases_on `f.if_fn = site.site_caller`
  >- (fs[] >>
      `ALL_DISTINCT (fn_labels a.ia_fn)` by
        fs[inl_site_layout_def, LET_THM, wf_function_def] >>
      `active_inst a.ia_fn ci a.ia_state` by
        (`ci.inst_opcode <> PHI` by simp[] >>
         drule_all inl_site_layout_caller_inst >>
         simp[LET_THM] >> strip_tac >>
         irule lookup_instruction_active >>
         fs[inl_caller_pc_def, LET_THM] >> metis_tac[]) >>
      `a.ia_inst = ci` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
      gvs[decode_invoke_def]) >>
  fs[] >>
  `active_inst a.ia_fn ci a.ia_state` by
    (irule lookup_instruction_active >> metis_tac[]) >>
  `a.ia_inst = ci` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  fs[decode_invoke_def]
QED

Resume inl_fit_retained_invoke_inst[cloned]:
  fs[inl_site_frame_position_def] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `~is_param_opcode ci.inst_opcode /\ ci.inst_opcode <> RET /\
   ci.inst_opcode <> RETFMP` by simp[is_param_opcode_def] >>
  qpat_assum `f.if_fn = site.site_callee` (RULE_ASSUM_TAC o ONCE_REWRITE_RULE o single) >>
  drule_all inl_site_layout_clone_inst >> strip_tac >>
  rename1 `inline_inst_fields j = _` >>
  `active_inst a.ia_fn j a.ia_state` by
    (irule lookup_instruction_active >>
     fs[inl_clone_pc_def] >> metis_tac[]) >>
  `a.ia_inst = j` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  `MAP (clone_operand site.site_prefix (fn_labels site.site_callee)) ops =
   MAP (inl_map_operand f.if_var) ops` by
    metis_tac[inl_clone_unrenamed_label_operands] >>
  gvs[decode_invoke_def, inline_inst_fields_def, clone_instruction_def, clone_operand_def] >>
  (metisTools.METIS_TAC [])
QED

Finalise inl_fit_retained_invoke_inst

Triviality inl_fit_entry_rebase:
  enters_block fn cs cs /\ active_inst fn j cs /\
  cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0 /\ ts.vs_inst_idx = 0 /\
  ts.vs_current_bb = cs.vs_current_bb ==>
  enters_block fn ts ts /\ active_inst fn j ts
Proof
  strip_tac >> conj_tac
  >- (fs[enters_block_def] >> drule_all eval_phis_no_prev >> strip_tac >>
      qpat_x_assum `cs = _ with vs_inst_idx := _` kall_tac >>
      qpat_x_assum `s_phi = cs` SUBST_ALL_TAC >>
      qexistsl_tac [`bb`, `ts`] >>
      simp[fragExecTheory.eval_phis_no_phi, venom_state_component_equality]) >>
  fs[active_inst_def] >> metis_tac[]
QED

(* Select the target function before setup; a retained call can enter the
   rewritten caller, whose entry label is unchanged but code may differ. *)
Triviality inl_fit_retained_child_fn:
  inl_site_layout C C' id ist ist' site /\
  lookup_function nm C.ctx_functions = SOME fn /\
  fn_entry_label fn = SOME lbl /\ cs.vs_current_bb = lbl /\
  cs.vs_prev_bb = NONE /\ enters_block fn cs cs /\ active_inst fn i cs ==>
  ?tfn j. lookup_function nm C'.ctx_functions = SOME tfn /\
    tfn = (if fn = site.site_caller then site.site_target else fn) /\
    fn_entry_label tfn = SOME lbl /\ enters_block tfn cs cs /\ active_inst tfn j cs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  fs[inl_site_layout_def, LET_THM] >>
  Cases_on `nm = site.site_caller.fn_name`
  >- (`fn = site.site_caller` by metis_tac[optionTheory.SOME_11] >>
      qpat_x_assum `fn = _` SUBST_ALL_TAC >>
      simp[] >>
      `~MEM (return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter)
         (fn_labels site.site_caller)` by metis_tac[] >>
      drule_all inl_site_caller_entry >> simp[]) >>
  `fn <> site.site_caller` by metis_tac[lookup_function_selected_name] >>
  qexists_tac `i` >> simp[]
QED

Theorem inl_fit_retained_child_position_edges:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  a.ia_inst.inst_opcode = INVOKE /\ decode_invoke a.ia_inst = SOME (nm,tops) /\
  eval_operands tops a.ia_state = SOME targs /\
  lookup_function nm C.ctx_functions = SOME fn /\
  setup_callee fn args s = SOME cs /\ enters_block fn cs cs /\ active_inst fn i cs /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  f.if_state = s /\
  g = <| if_fn := fn; if_state := cs; if_owner := n; if_var := I; if_alloca_id := I;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> ==>
  ?b. inl_at_activation vs C' b /\ inl_target_call C' a b /\
    inl_site_frame_position site g [] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site) [g] b.ia_state /\
    inl_available I cs b.ia_state /\ b.ia_state.vs_params = targs /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    enters_block b.ia_fn b.ia_entry b.ia_state /\ b.ia_state = b.ia_entry
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_fit_call_entry_fields >> strip_tac >>
  drule_all inl_fit_retained_child_fn >> strip_tac >>
  `~NULL tfn.fn_blocks` by (Cases_on `tfn.fn_blocks` >> fs[fn_entry_label_def, entry_block_def]) >>
  `setup_callee fn args f.if_state = SOME cs` by simp[] >>
  drule_all inl_retained_invoke_entry >>
  disch_then (qspecl_then [`targs`, `n`, `inl_site_clone_ids site`, `I`] mp_tac) >>
  strip_tac >>
  rename1 `setup_callee tfn targs a.ia_state = SOME ts` >>
  `ts.vs_inst_idx = 0 /\ ts.vs_current_bb = lbl` by
    (Cases_on `tfn.fn_blocks` >>
     gvs[setup_callee_def, fn_entry_label_def, entry_block_def]) >>
  `enters_block tfn ts ts /\ active_inst tfn j ts` by
    metis_tac[inl_fit_entry_rebase] >>
  qpat_x_assum `tfn = _` (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [GSYM th]) >> assume_tac th) >>
  `inl_pending_context vs C' tfn ts` by
    (fs[inl_at_activation_def] >> irule inl_pending_context_call >>
     qexistsl_tac [`targs`, `a.ia_entry`, `a.ia_fn`, `a.ia_inst`, `nm`, `tops`, `a.ia_state`] >> simp[]) >>
  `execution_prefix C' tfn ts j ts` by metis_tac[execution_prefix_entry] >>
  `inl_available I cs ts` by
    (`cs.vs_labels = ts.vs_labels` by fs[inl_R_def, LET_THM] >>
     simp[inl_available_def, lookup_var_def]) >>
  `ts.vs_params = targs /\ ts.vs_fmp = a.ia_state.vs_fmp` by
    (drule_all inl_fit_call_entry_fields >> simp[]) >>
  qexists_tac `<|ia_fn := tfn; ia_entry := ts; ia_inst := j; ia_state := ts|>` >>
  Cases_on `fn = site.site_caller` >>
  gvs[inl_at_activation_def, inl_target_call_def, inl_site_frame_position_def,
      inl_caller_pc_def, LET_THM, inl_R_clear_var_taint] >> metis_tac[]
QED

Triviality inl_fit_retained_child_position:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  a.ia_inst.inst_opcode = INVOKE /\ decode_invoke a.ia_inst = SOME (nm,tops) /\
  eval_operands tops a.ia_state = SOME targs /\
  lookup_function nm C.ctx_functions = SOME fn /\
  setup_callee fn args s = SOME cs /\ enters_block fn cs cs /\ active_inst fn i cs /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  f.if_state = s /\
  g = <| if_fn := fn; if_state := cs; if_owner := n; if_var := I; if_alloca_id := I;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> ==>
  ?b. inl_at_activation vs C' b /\ inl_target_call C' a b /\
    inl_site_frame_position site g [] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site) [g] b.ia_state /\
    inl_available I cs b.ia_state /\ b.ia_state.vs_params = targs /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp
Proof
  strip_tac >> drule_all inl_fit_retained_child_position_edges >> metis_tac[]
QED

Theorem inl_fit_splice_child_position_edges:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [] a /\
  f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label /\
  f.if_state.vs_inst_idx = site.site_index /\ ~a.ia_state.vs_halted /\
  inl_available f.if_var f.if_state a.ia_state /\
  setup_callee site.site_callee args f.if_state = SOME cs /\
  enters_block site.site_callee cs cs /\ active_inst site.site_callee i cs /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
  g = <| if_fn := site.site_callee; if_state := cs; if_owner := n;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> ==>
  ?b. inl_at_activation vs C' b /\ inl_site_frame_position site g [f] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site) [g;f] b.ia_state /\
    inl_available g.if_var cs b.ia_state /\
    inl_available f.if_var f.if_state b.ia_state /\
    b.ia_state.vs_params = a.ia_state.vs_params /\ b.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    a.ia_inst.inst_opcode = JMP /\
    step_inst 0 C' a.ia_inst a.ia_state = OK b.ia_state /\
    enters_block a.ia_fn b.ia_state b.ia_state /\ ~b.ia_state.vs_halted
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_fit_call_entry_fields >> strip_tac >>
  drule inl_site_selected_invoke >> strip_tac >>
  fs[inl_site_layout_def, LET_THM, inl_site_frame_position_def, inl_caller_pc_def,
     inl_at_activation_def] >>
  `MEM lbl (fn_labels site.site_callee)` by
    (simp[fn_labels_def, MEM_MAP] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `bb.bb_instructions <> []` by
    (drule lookup_block_MEM >> fs[wf_function_def, bb_well_formed_def] >> metis_tac[]) >>
  `~MEM (STRCAT site.site_prefix lbl) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix lbl <> site.site_return` by metis_tac[] >>
  `execution_prefix C' site.site_target a.ia_entry a.ia_inst a.ia_state` by metis_tac[] >>
  drule_all inl_site_invoke_entry >>
  disch_then (qspecl_then [`n`, `site.site_alloca`] mp_tac) >> strip_tac >>
  qabbrev_tac `ts = jump_to (STRCAT site.site_prefix lbl) a.ia_state` >>
  `ALL_DISTINCT (fn_labels site.site_caller) /\ ALL_DISTINCT (fn_labels site.site_target)` by
    fs[wf_function_def] >>
  `?b0 jmp. lookup_block site.site_block.bb_label site.site_target.fn_blocks = SOME b0 /\
       get_instruction b0 site.site_index = SOME jmp /\ jmp.inst_opcode = JMP /\
       jmp.inst_operands = [Label (STRCAT site.site_prefix lbl)]` by
    (mp_tac (Q.INST [`entry` |-> `lbl`, `caller` |-> `site.site_caller`,
         `callee` |-> `site.site_callee`, `fn'` |-> `site.site_target`,
         `source` |-> `site.site_block`, `site_id` |-> `id`, `i` |-> `site.site_index`,
         `p` |-> `site.site_prefix`, `r` |-> `site.site_return`]
      (SPEC_ALL inl_site_invoke_fetch)) >>
     impl_tac >- (asm_rewrite_tac[] >> decide_tac) >> simp[]) >>
  `jmp = a.ia_inst` by
    (qpat_assum `execution_prefix C' site.site_target a.ia_entry a.ia_inst a.ia_state`
       (strip_assume_tac o MATCH_MP execution_prefix_active) >>
     drule_all active_inst_block_lookup >> strip_tac >> gvs[]) >>
  qpat_x_assum `jmp = a.ia_inst` SUBST_ALL_TAC >>
  `step_inst 0 C' a.ia_inst a.ia_state = OK ts` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, Abbr `ts`] >>
  `?tb. lookup_block (STRCAT site.site_prefix lbl) site.site_target.fn_blocks = SOME tb /\
        phi_prefix_length tb.bb_instructions = 0` by
    (drule_all inl_site_clone_phi_prefix >> simp[TAKE_EQ_NIL] >>
     strip_tac >> qexists_tac `tb` >> gvs[phi_prefix_length_def]) >>
  `ts.vs_current_bb = STRCAT site.site_prefix lbl /\ ts.vs_inst_idx = 0` by
    simp[Abbr `ts`,jump_to_def] >>
  `eval_phis ts tb.bb_instructions = OK ts` by
    (PURE_ONCE_REWRITE_TAC [simplifyCfgFragmentsTheory.scfg_eval_phis_take_prefix] >>
     simp[eval_phis_def]) >>
  `enters_block site.site_target ts ts` by
    (PURE_REWRITE_TAC [enters_block_def] >> qexistsl_tac [`tb`, `ts`] >>
     PURE_REWRITE_TAC [ASSUME ``ts.vs_current_bb = STRCAT site.site_prefix lbl``,
       ASSUME ``lookup_block (STRCAT site.site_prefix lbl) site.site_target.fn_blocks = SOME tb``,
       ASSUME ``eval_phis ts tb.bb_instructions = OK ts``] >>
     simp[venom_state_component_equality]) >>
  qexists_tac `a with <| ia_inst := first; ia_state := ts |>` >>
  `inl_available g.if_var cs ts /\ inl_available f.if_var f.if_state ts` by
    gvs[inl_available_def, lookup_var_def, jump_to_def, Abbr`ts`] >>
  gvs[inl_at_activation_def, inl_site_frame_position_def, inl_R_clear_var_taint] >>
  simp[Abbr`ts`, jump_to_def]
QED

Triviality inl_fit_splice_child_position:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f [] a /\
  f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label /\
  f.if_state.vs_inst_idx = site.site_index /\ ~a.ia_state.vs_halted /\
  inl_available f.if_var f.if_state a.ia_state /\
  setup_callee site.site_callee args f.if_state = SOME cs /\
  enters_block site.site_callee cs cs /\ active_inst site.site_callee i cs /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
  g = <| if_fn := site.site_callee; if_state := cs; if_owner := n;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> ==>
  ?b. inl_at_activation vs C' b /\ inl_site_frame_position site g [f] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site) [g;f] b.ia_state /\
    inl_available g.if_var cs b.ia_state /\
    inl_available f.if_var f.if_state b.ia_state /\
    b.ia_state.vs_params = a.ia_state.vs_params /\ b.ia_state.vs_fmp = a.ia_state.vs_fmp /\
    b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry
Proof
  strip_tac >> drule_all inl_fit_splice_child_position_edges >> metis_tac[]
QED

Triviality inl_fit_call_retained_save:
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn ci s oms om hs h) n owner U B HP H
    f fs a suspended sites dyn /\ inl_target_call C' a b ==>
  inl_saved_activations vs C' lo D site sites dyn b
    (<|cf_fn := fn; cf_inst := ci; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var |> :: stk)
    (<|of_owner := owner; of_prov := H; of_params := HP |> :: U) ((f,fs,a)::suspended)
Proof
  simp[inl_site_boundary_def, inl_saved_activations_def, inl_saved_frame_def] >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qexistsl_tac [`tn`, `sites`, `dyn`] >> simp[] >>
  Cases_on `fs` >> gvs[] >>
  rename1 `inl_site_frame_position site f (_::rest) a` >>
  Cases_on `rest` >> gvs[] >> metis_tac[]
QED

Theorem inl_fit_call_geometry:
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (owner::MAP (\u. u.of_owner) U) /\
  inl_dynamic_geometry fl dyn s t /\ cs.vs_fmp = s.vs_fmp /\ ts.vs_fmp = t.vs_fmp ==>
  ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo
    (n::MAP (\u. u.of_owner) (<|of_owner := owner; of_prov := H; of_params := HP |> :: U)) /\
  inl_dynamic_geometry fl dyn cs ts
Proof
  simp[ld_joint_geometry_def, inl_dynamic_geometry_def] >> metis_tac[]
QED

(* The successor keeps both maps and pushes the actual source/occurrence
   records. In the splice branch the target activation itself is not pushed. *)
Theorem inl_fit_call_at:
  inliner_checked_reachable vs C stk PG G tn fn ci s /\
  inliner_headroom_at C s /\ ~cut_safe_decode_stop G tn fn s /\
  inl_fit_at vs C C' lo D site (JointConfig stk PG G tn fn ci s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn fn ci s oms om hs h) NONE q' /\
  inl_site_layout C C' id ist ist' site /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  o1_run_state_ok vs ==>
  ?ops callee i cs g fs' b suspended'.
    q' = JointConfig ((<|cf_fn := fn; cf_inst := ci; cf_state := s; cf_params := PG; cf_prov := G;
      cf_tvar := tn.t_var|>)::stk) (MAP (op_prov G) ops) FEMPTY
           (tn with t_var := FEMPTY) callee i cs (om::oms) FEMPTY (h::hs)
           [OriginCallee cs; OriginObserve
             (OriginSnapshot callee (MAP (op_prov G) ops) FEMPTY FEMPTY i cs)] /\
    inl_fit_at vs C C' lo D site q' (SUC n) n ((<|of_owner := owner; of_prov := H; of_params :=
      HP|>)::U) B (MAP (op_prov H) ops)
      FEMPTY g fs' b suspended' sites dyn /\
    ((fs = [] /\ fs' = [f] /\ suspended' = suspended /\ b.ia_fn = a.ia_fn /\
      b.ia_entry = a.ia_entry /\ b.ia_state.vs_params = a.ia_state.vs_params /\
      b.ia_state.vs_fmp = a.ia_state.vs_fmp) \/
     (fs' = [] /\ suspended' = (f,fs,a)::suspended /\ inl_target_call C' a b /\
      a.ia_inst.inst_outputs = MAP f.if_var ci.inst_outputs /\
      ~(fs = [] /\ f.if_fn = site.site_caller /\
        f.if_state.vs_current_bb = site.site_block.bb_label /\
        f.if_state.vs_inst_idx = site.site_index)))
Proof
  PURE_REWRITE_TAC [joint_transition_call_iff, LET_THM] >>
  BETA_TAC >> rpt strip_tac >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  rename1 `setup_callee callee args s = SOME cs` >>
  rename1 `enters_block callee cs s1` >>
  rename1 `active_inst callee i s1` >>
  rename1 `decode_invoke ci = SOME (nm,ops)` >>
  qpat_x_assum `inl_fit_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_fit_at_def]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `inliner_allocation_fits vs C ci s` by simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  drule_all guarded_frame_reachable_call >> strip_tac >>
  drule_all occ_frame_reachable_call >> strip_tac >>
  drule_all (Q.INST_TYPE [`:'a` |-> `:string`] occurrence_annotation_call) >>
  disch_then (qspecl_then [`tn.t_var`, `ops`, `fn`, `ci`] strip_assume_tac) >>
  drule_all inl_fit_call_entry_fields >> strip_tac >>
  qpat_x_assum `s1 = cs` SUBST_ALL_TAC >>
  qabbrev_tac `cf = <|cf_fn := fn; cf_inst := ci; cf_state := s;
                    cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `ofr = <|of_owner := owner; of_prov := H; of_params := HP|>` >>
  qpat_x_assum `q' = JointConfig _ _ _ _ _ _ _ _ _ _ _` SUBST_ALL_TAC >>
  `inliner_shape_ok C /\ ctx_wf C` by
    (qpat_assum `inliner_guarded_site_inv _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [inliner_guarded_site_inv_def] >>
     metis_tac[inliner_shape_ctx_wf]) >>
  `taint_ok fn tn ci s` by
    (drule_all_then (ACCEPT_TAC o CONJUNCT2) inliner_guarded_frame_access) >>
  drule_all inl_fit_call_syntax >> strip_tac >>
  Cases_on `fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index`
  >- suspend "splice" >>
  suspend "retain"
QED

Resume inl_fit_call_at[splice]:
  qpat_x_assum `fs = [] /\ _` strip_assume_tac >>
  `callee = site.site_callee` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_layout_def, LET_THM]) >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `lookup_function site.site_callee.fn_name C.ctx_functions = SOME site.site_callee` by
       metis_tac[inliner_reachable_fn_lookup_self] >>
     gvs[] >> metis_tac[optionTheory.SOME_11, CONS_11]) >>
  qpat_x_assum `callee = _` SUBST_ALL_TAC >>
  `~a.ia_state.vs_halted` by
    (`~vs.vs_halted` by fs[o1_run_state_ok_def, o1_initial_state_ok_def] >>
     qpat_assum `occ_frame_reachable vs C stk PG G tn fn ci s _ _ _ _ _ _`
       (assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     `~s.vs_halted` by metis_tac[frame_reachable_not_halted] >>
     fs[inl_R_def, LET_THM] >> metis_tac[]) >>
  qabbrev_tac `g = <|if_fn := site.site_callee; if_state := cs;
    if_owner := n; if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
    if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|>` >>
  `inl_available f.if_var f.if_state a.ia_state /\
   setup_callee site.site_callee args f.if_state = SOME cs /\
   inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
   inl_site_frame_position site f [] a` by gvs[] >>
  qpat_assum `Abbrev (g = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all inl_fit_splice_child_position >> strip_tac >>
  `ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (n::MAP (\u. u.of_owner) (ofr::U)) /\
   inl_dynamic_geometry (dyn_floor C vs) dyn cs b.ia_state` by
    (qunabbrev_tac `ofr` >> metis_tac[inl_fit_call_geometry]) >>
  qexistsl_tac [`ops`, `site.site_callee`, `i`, `cs`, `g`, `[f]`, `b`, `suspended`] >>
  `inl_saved_activations vs C' lo D site sites dyn b stk U suspended` by
    (irule inl_fit_saved_advance >> qexistsl_tac [`a`, `dyn`, `sites`] >> gvs[]) >>
  `inl_saved_frame f cf ofr` by
    (simp[inl_saved_frame_def, Abbr`cf`, Abbr`ofr`] >> metis_tac[]) >>
  `inl_param_values sites dyn (w2n b.ia_state.vs_fmp) ofr.of_params cf.cf_params
      f.if_state.vs_params b.ia_state.vs_params` by
    simp[Abbr`cf`, Abbr`ofr`] >>
  PURE_REWRITE_TAC [inl_fit_at_def, inl_site_boundary_def] >>
  simp_tac (srw_ss()) [] >>
  `g.if_fn = site.site_callee /\ g.if_state = cs /\ g.if_owner = n /\
   g.if_occ = FEMPTY /\ g.if_prov = FEMPTY /\ g.if_tvar = FEMPTY` by simp[Abbr`g`] >>
  `inl_available g.if_var g.if_state b.ia_state` by metis_tac[] >>
  qpat_x_assum `ld_joint_geometry _ _ _ (n::MAP _ _)` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume inl_fit_call_at[retain]:
  `wf_function f.if_fn /\ active_inst f.if_fn ci f.if_state /\
   ~MEM nm (fn_labels f.if_fn) /\
   (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v)` by simp[] >>
  drule_all inl_fit_retained_invoke_inst >> strip_tac >>
  `inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    (drule inl_R_vars_labels >> simp[]) >>
  `eval_operands ops f.if_state = SOME args` by simp[] >>
  `!op. MEM op ops ==> op_taint (tn with t_var := f.if_tvar) op = {}` by
    (`tn with t_var := f.if_tvar = tn` by simp[taint_component_equality] >> simp[]) >>
  drule_all inl_fit_call_args >> strip_tac >>
  qabbrev_tac `g = <|if_fn := callee; if_state := cs;
    if_owner := n; if_var := I; if_alloca_id := I;
    if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY|>` >>
  qpat_assum `Abbrev (g = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all inl_fit_retained_child_position >> strip_tac >>
  `inl_saved_activations vs C' lo D site sites dyn b (cf::stk) (ofr::U) ((f,fs,a)::suspended)` by
    (simp[Abbr`cf`, Abbr`ofr`] >> metis_tac[inl_fit_call_retained_save]) >>
  `ld_joint_geometry sites (FEMPTY : (num # num) |-> (num # num)) lo (n::MAP (\u. u.of_owner) (ofr::U)) /\
   inl_dynamic_geometry (dyn_floor C vs) dyn cs b.ia_state` by
    (qunabbrev_tac `ofr` >> metis_tac[inl_fit_call_geometry]) >>
  qexistsl_tac [`ops`, `callee`, `i`, `cs`, `g`, `[]`, `b`, `(f,fs,a)::suspended`] >>
  PURE_REWRITE_TAC [inl_fit_at_def, inl_site_boundary_def] >>
  simp_tac (srw_ss()) [] >>
  `g.if_fn = callee /\ g.if_state = cs /\ g.if_owner = n /\
   g.if_occ = FEMPTY /\ g.if_prov = FEMPTY /\ g.if_tvar = FEMPTY` by simp[Abbr`g`] >>
  `inl_available g.if_var g.if_state b.ia_state` by simp[Abbr`g`] >>
  `inl_param_values sites dyn (w2n b.ia_state.vs_fmp) (MAP (op_prov H) ops) (MAP (op_prov G) ops)
    cs.vs_params b.ia_state.vs_params` by metis_tac[] >>
  qpat_x_assum `ld_joint_geometry _ _ _ (n::MAP _ _)` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
    (qpat_x_assum `~(fs = [] /\ _)` mp_tac >> simp_tac (srw_ss()) []))
QED

Finalise inl_fit_call_at
