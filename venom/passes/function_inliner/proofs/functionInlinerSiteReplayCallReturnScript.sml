Theory functionInlinerSiteReplayCallReturn
Ancestors
  functionInlinerSiteRun functionInlinerSiteCall functionInlinerSiteStep
  functionInlinerSiteReplayReturnOperands functionInlinerSiteReplayResume
  functionInlinerSiteReplayReturnBind functionInlinerSiteReplayReturnSource
  functionInlinerSiteReplayResumeMaps ptrDisciplineCallCtx frameRawProjection
  o1LowerDloadShared
  functionInlinerSiteRel functionInlinerSiteInv functionInlinerContract
  functionInlinerDefs functionInlinerSiteLayout o1ScheduleDecompHelpers
  frameJointTransition frameHistoryCfg frameExecutionPrefix o1LowerDloadOccurrence reachableNonhalted
  o1LowerDloadJointRelation allocaFrontierBound ctxLookupAgreeHelpers
  contextCodegenRel contextCodegenRelProps lowerDloadPtrRawReachable
  venomExecSemantics venomExecProofs venomInst venomWf
  unitShapeDefs ptrDiscipline callLayoutDefs simplifyCfgFragments venomState combin finite_map list pred_set functionInlinerSiteReplayCloneEffect

(* With no predecessor there are no executed PHIs in a callee prologue. *)
Triviality inl_replay_setup_entry:
  setup_callee fn args caller = SOME cs /\ enters_block fn cs s ==>
  s = cs /\
  ?bb. lookup_block cs.vs_current_bb fn.fn_blocks = SOME bb /\
       phi_prefix_length bb.bb_instructions = 0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  qpat_x_assum `enters_block _ _ _` mp_tac >>
  simp[enters_block_def] >> strip_tac >>
  drule_all eval_phis_no_prev >> simp[]
QED

Triviality inl_replay_setup_transport:
  setup_callee fn args s = SOME cs /\ enters_block fn cs cs /\
  active_inst fn i cs /\ setup_callee fn targs t = SOME ct ==>
  enters_block fn ct ct /\ active_inst fn i ct
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_setup_entry >> strip_tac >>
  `cs.vs_current_bb = ct.vs_current_bb /\ cs.vs_inst_idx = ct.vs_inst_idx /\
   ct.vs_inst_idx = 0 /\ ct.vs_prev_bb = NONE` by
    gvs[setup_callee_def, AllCaseEqs()] >>
  `lookup_block ct.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  conj_tac >-
    (simp[enters_block_def] >> qexists_tac `ct` >> simp[] >>
     PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >>
     simp[eval_phis_def]) >>
  fs[active_inst_def] >> metis_tac[]
QED

Triviality inl_replay_args:
  inl_vars_agree sites dyn f t /\ f.if_state.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
  (!op. MEM op ops ==> op_taint (entry_taint with t_var := f.if_tvar) op = {}) /\
  eval_operands ops f.if_state = SOME args ==>
  ?targs. eval_operands (MAP (inl_map_operand f.if_var) ops) t = SOME targs /\
    inl_param_values sites dyn (MAP (op_prov f.if_occ) ops)
      (MAP (op_prov f.if_prov) ops) args targs /\ LENGTH args = LENGTH ops
Proof
  qid_spec_tac `args` >> Induct_on `ops` >-
    simp[eval_operands_def, inl_param_values_def] >>
  simp[eval_operands_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  rename1 `eval_operand op f.if_state = SOME x` >>
  `?y. eval_operand (inl_map_operand f.if_var op) t = SOME y /\
    inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op) {} x y` by
    (qsuff_tac `?y. eval_operand (case op of Var v => Var (f.if_var v) | _ => op) t = SOME y /\
       inl_value_agree sites dyn (op_prov f.if_occ op) (op_prov f.if_prov op)
         (op_taint (entry_taint with t_var := f.if_tvar) op) x y`
     >- (Cases_on `op` >> simp[inl_map_operand_def]) >>
     irule inl_eval_operand >> simp[]) >>
  qexists_tac `y::targs` >> simp[inl_param_values_def] >>
  fs[inl_param_values_def] >> Cases >> simp[]
QED

Triviality inl_replay_clone_entry:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ f.if_fn = site.site_caller /\
  f.if_state.vs_current_bb = site.site_block.bb_label /\
  f.if_state.vs_inst_idx = site.site_index /\
  setup_callee site.site_callee args f.if_state = SOME cs /\
  enters_block site.site_callee cs s /\
  inl_at_activation vs C' a /\ ~a.ia_state.vs_halted /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state ==>
  ?b. inl_at_activation vs C' b /\ b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry /\
    inl_site_frame_position site
      <| if_fn := site.site_callee; if_state := s; if_owner := n;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> [f] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site)
      [<| if_fn := site.site_callee; if_state := s; if_owner := n;
          if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
          if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |>; f] b.ia_state /\
    b.ia_state.vs_vars = a.ia_state.vs_vars /\ b.ia_state.vs_labels = a.ia_state.vs_labels /\
    b.ia_state.vs_params = a.ia_state.vs_params /\
    b.ia_state.vs_fmp = a.ia_state.vs_fmp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_setup_entry >> strip_tac >> gvs[] >>
  drule_all setup_enters_block_entry >> strip_tac >>
  fs[inl_site_frame_position_def, inl_at_activation_def, inl_caller_pc_def,
     inl_site_layout_def, LET_THM] >>
  `MEM bb site.site_callee.fn_blocks /\ bb.bb_label = cs.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `bb.bb_instructions <> [] /\ MEM cs.vs_current_bb (fn_labels site.site_callee)` by
    (conj_tac >- fs[wf_function_def, bb_well_formed_def] >>
     fs[fn_labels_def, MEM_MAP] >> metis_tac[]) >>
  `site.site_index < LENGTH site.site_block.bb_instructions /\
   (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  `inl_R lo D (tn with t_var := FEMPTY) sites dyn
     (inl_site_clone_ids site) [f] a.ia_state` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
     strip_tac >> gvs[]) >>
  `~MEM (STRCAT site.site_prefix cs.vs_current_bb) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix cs.vs_current_bb <> site.site_return` by metis_tac[] >>
  `execution_prefix C' site.site_target a.ia_entry a.ia_inst a.ia_state` by metis_tac[] >>
  drule_all (Q.INST [`tn` |-> `tn with t_var := FEMPTY`] (SPEC_ALL inl_site_invoke_entry)) >>
  disch_then (qspecl_then [`n`, `site.site_alloca`] strip_assume_tac) >>
  qexists_tac `a with <| ia_inst := first;
    ia_state := jump_to (STRCAT site.site_prefix cs.vs_current_bb) a.ia_state |>` >>
  gvs[inl_site_frame_position_def, inl_at_activation_def, jump_to_def]
QED

Triviality inl_replay_clone_invoke_operands:
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (name,ops) /\
  label_positions_ok i /\ ~MEM name labs /\
  inline_inst_fields j = inline_inst_fields (clone_instruction p labs i) ==>
  j.inst_opcode = INVOKE /\ decode_invoke j = SOME (name,MAP (inl_map_operand (STRCAT p)) ops) /\
  j.inst_outputs = MAP (STRCAT p) i.inst_outputs
Proof
  simp[inline_inst_fields_def, clone_instruction_def, decode_invoke_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[clone_operand_def, label_positions_ok_def] >>
  irule MAP_CONG >> fs[EVERY_MEM] >> Cases >>
  simp[clone_operand_def,inl_map_operand_def] >>
  strip_tac >> res_tac >> fs[stackPlanTypesTheory.is_label_operand_def]
QED

Triviality inl_replay_plain_fetch:
  inl_site_layout C C' id ist ist' site /\ inl_site_frame_position site f [] a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\ i.inst_opcode <> PHI /\
  (f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label ==>
   f.if_state.vs_inst_idx <> site.site_index) ==>
  active_inst a.ia_fn i a.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  fs[inl_site_frame_position_def] >> Cases_on `f.if_fn = site.site_caller`
  >- (gvs[inl_caller_pc_def, LET_THM] >>
      drule_all inl_site_layout_caller_inst >> simp[LET_THM] >> strip_tac >>
      irule lookup_instruction_active >> metis_tac[]) >>
  gvs[] >> irule lookup_instruction_active >> metis_tac[]
QED

(* Fetch the actual instruction; clone INVOKEs keep the callee name but
   use the clone names for both arguments and destination registers. *)
Triviality inl_replay_retained_fetch:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f fs a /\ wf_function f.if_fn /\
  active_inst f.if_fn i f.if_state /\ i.inst_opcode = INVOKE /\
  decode_invoke i = SOME (name,ops) /\ label_positions_ok i /\
  ~MEM name (fn_labels f.if_fn) /\
  (fs = [] /\ f.if_fn = site.site_caller /\
   f.if_state.vs_current_bb = site.site_block.bb_label ==>
   f.if_state.vs_inst_idx <> site.site_index) ==>
  ?j. active_inst a.ia_fn j a.ia_state /\ j.inst_opcode = INVOKE /\
      decode_invoke j = SOME (name,MAP (inl_map_operand f.if_var) ops) /\
      j.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fs`
  >- (`inl_map_operand I = I` by (simp[FUN_EQ_THM] >> Cases >> simp[inl_map_operand_def]) >>
      `i.inst_opcode <> PHI` by simp[] >>
      fs[] >> drule_all inl_replay_plain_fetch >> strip_tac >>
      qexists_tac `i` >> fs[inl_site_frame_position_def]) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  gvs[inl_site_frame_position_def, inl_clone_pc_def] >>
  `~is_param_opcode i.inst_opcode /\ i.inst_opcode <> RET /\ i.inst_opcode <> RETFMP` by
    simp[is_param_opcode_def] >>
  drule_all inl_site_layout_clone_inst >> strip_tac >>
  qexists_tac `j` >> conj_tac >- (irule lookup_instruction_active >> metis_tac[]) >>
  drule_all inl_replay_clone_invoke_operands >> simp[]
QED

Triviality inl_replay_retained_prologue:
  inl_site_layout C C' id ist ist' site /\
  setup_callee fn args s = SOME cs /\ enters_block fn cs cs /\ active_inst fn i cs /\
  tfn = (if fn = site.site_caller then site.site_target else fn) /\
  setup_callee tfn targs t = SOME ct ==>
  enters_block tfn ct ct /\ ?j. active_inst tfn j ct
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `fn = site.site_caller` >-
    (gvs[inl_site_layout_def, LET_THM] >>
     `fn_entry_label site.site_caller = SOME cs.vs_current_bb` by
       metis_tac[setup_enters_block_entry] >>
     `cs.vs_prev_bb = NONE /\ cs.vs_inst_idx = 0` by gvs[setup_callee_def, AllCaseEqs()] >>
     drule_all (SIMP_RULE bool_ss [] (Q.INST [`entry` |-> `cs`, `lbl` |-> `cs.vs_current_bb`]
       (SPEC_ALL inl_site_caller_entry))) >> strip_tac >>
     `ct.vs_current_bb = cs.vs_current_bb /\ ct.vs_prev_bb = NONE /\ ct.vs_inst_idx = 0` by
       gvs[setup_callee_def, AllCaseEqs(), fn_entry_label_def, entry_block_def] >>
     `?bb. lookup_block ct.vs_current_bb site.site_target.fn_blocks = SOME bb /\
           phi_prefix_length bb.bb_instructions = 0` by
       (qpat_x_assum `enters_block site.site_target cs cs` mp_tac >>
        simp[enters_block_def] >> strip_tac >>
        drule_all eval_phis_no_prev >> simp[]) >>
     conj_tac >-
       (simp[enters_block_def] >> qexists_tac `ct` >> simp[] >>
        PURE_ONCE_REWRITE_TAC [scfg_eval_phis_take_prefix] >> simp[eval_phis_def]) >>
     fs[active_inst_def, setup_callee_def, AllCaseEqs()] >> metis_tac[]) >>
  gvs[] >> drule_all inl_replay_setup_transport >> metis_tac[]
QED

Triviality inl_replay_retained_activation:
  inl_site_layout C C' id ist ist' site /\
  inl_at_activation vs C' a /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) (f::fs) a.ia_state /\
  a.ia_inst.inst_opcode = INVOKE /\
  decode_invoke a.ia_inst = SOME (name,MAP (inl_map_operand f.if_var) ops) /\
  lookup_function name C.ctx_functions = SOME fn /\
  eval_operands ops f.if_state = SOME args /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
  (!op. MEM op ops ==> op_taint (entry_taint with t_var := f.if_tvar) op = {}) /\
  setup_callee fn args f.if_state = SOME cs /\ enters_block fn cs s' /\ active_inst fn i s' ==>
  ?b. inl_target_call C' a b /\ inl_at_activation vs C' b /\
    inl_site_frame_position site
      <| if_fn := fn; if_state := s'; if_owner := n; if_var := I; if_alloca_id := I;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> [] b /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site)
      [<| if_fn := fn; if_state := s'; if_owner := n; if_var := I; if_alloca_id := I;
          if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |>] b.ia_state /\
    inl_param_values sites dyn (MAP (op_prov f.if_occ) ops) (MAP (op_prov f.if_prov) ops)
      s'.vs_params b.ia_state.vs_params /\ b.ia_state.vs_vars = FEMPTY /\
    s'.vs_fmp = f.if_state.vs_fmp /\ b.ia_state.vs_fmp = a.ia_state.vs_fmp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_replay_setup_entry >> strip_tac >> gvs[] >>
  qabbrev_tac `tfn = if fn = site.site_caller then site.site_target else fn` >>
  `lookup_function name C'.ctx_functions = SOME tfn` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [inl_site_layout_def, LET_THM] >>
     disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
     `name = site.site_caller.fn_name <=> fn = site.site_caller` by
       metis_tac[lookup_function_selected_name, optionTheory.SOME_11] >>
     simp[Abbr`tfn`] >> metis_tac[]) >>
  `~NULL tfn.fn_blocks` by
    (`wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
     Cases_on `fn = site.site_caller` >>
     gvs[Abbr`tfn`, wf_function_def, fn_has_entry_def, NULL_EQ, setup_callee_def, AllCaseEqs()]) >>
  `inl_vars_agree sites dyn f a.ia_state /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    fs[inl_R_def, LET_THM] >>
  drule_all inl_replay_args >> strip_tac >>
  drule_all inl_retained_invoke_entry >>
  disch_then (qspecl_then [`targs`, `n`, `inl_site_clone_ids site`, `I`] strip_assume_tac) >>
  `tfn = (if fn = site.site_caller then site.site_target else fn)` by simp[Abbr`tfn`] >>
  drule_all inl_replay_retained_prologue >> strip_tac >>
  `u.vs_current_bb = cs.vs_current_bb /\ u.vs_inst_idx = cs.vs_inst_idx /\
   cs.vs_inst_idx = 0 /\ u.vs_vars = FEMPTY /\ cs.vs_params = args /\ u.vs_params = targs /\
   cs.vs_fmp = f.if_state.vs_fmp /\ u.vs_fmp = a.ia_state.vs_fmp` by
    (Cases_on `fn = site.site_caller` >> gvs[Abbr`tfn`, setup_callee_def, AllCaseEqs()] >>
     `site.site_caller.fn_blocks <> []` by fs[NULL_EQ] >>
     fs[inl_site_layout_def, LET_THM] >> drule_all inline_one_site_first_label >> simp[]) >>
  qpat_assum `inl_at_activation _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_at_activation_def]) >>
  `inl_pending_context vs C' tfn u` by
    (drule_all inl_pending_context_call >> simp_tac bool_ss []) >>
  rename1 `active_inst tfn k u` >>
  `execution_prefix C' tfn u k u` by (irule execution_prefix_entry >> asm_rewrite_tac []) >>
  qexists_tac `<|ia_fn := tfn; ia_entry := u; ia_inst := k; ia_state := u|>` >>
  simp_tac (srw_ss()) [inl_at_activation_def, inl_target_call_def,
    inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
  qpat_x_assum `tfn = _` kall_tac >>
  simp[] >>
  conj_tac >- simp[Abbr`tfn`] >>
  qpat_assum `inl_R _ _ _ _ _ _ [_] _` mp_tac >>
  simp_tac (srw_ss()) [inl_R_def, LET_THM, o1LowerDloadSharedTheory.ld_shared_agree_def] >>
  strip_tac >> gvs[]
QED

Triviality inl_replay_saved_child_update:
  inl_saved_activations vs C lo D site sites dyn a stk U suspended /\
  b.ia_fn = a.ia_fn /\ b.ia_entry = a.ia_entry ==>
  inl_saved_activations vs C lo D site sites dyn b stk U suspended
Proof
  Cases_on `suspended` >> simp[inl_saved_activations_def] >>
  PairCases_on `h` >> simp[inl_saved_activations_def, inl_target_call_def] >> metis_tac[]
QED

(* Eliminating the actual INVOKE doesn't create a target activation. *)
Theorem inl_site_replay_clone_call:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ~vs.vs_halted /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn caller call_i s oms om hs h)
    n owner U B HP H f [] a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn caller call_i s oms om hs h) NONE q' /\
  caller = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label /\
  s.vs_inst_idx = site.site_index ==>
  ?HP' f' a'. inl_site_boundary vs C C' lo D site q' (SUC n) n
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) B HP' FEMPTY
    f' [f] a' suspended sites dyn /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_call_iff]) >>
  `callee = site.site_callee` by
    (qpat_assum `inl_site_layout _ _ _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >>
     disch_then (fn th => MAP_EVERY strip_assume_tac (CONJUNCTS th)) >>
     `ALL_DISTINCT (fn_labels caller)` by fs[wf_function_def] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `call_i = call` by metis_tac[optionTheory.SOME_11] >>
     rename1 `decode_invoke call_i = SOME (name,ops)` >>
     `name = site.site_callee.fn_name` by fs[decode_invoke_def] >>
     `MEM site.site_callee C.ctx_functions` by fs[reachable_ctx_def, MEM_FILTER] >>
     `ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
       fs[inliner_shape_ok_def, LET_THM] >>
     `lookup_function site.site_callee.fn_name C.ctx_functions = SOME site.site_callee` by
       (drule lookup_function_member_iff >> simp[]) >>
     qpat_assum `lookup_function name _ = SOME callee` mp_tac >> gvs[]) >>
  qhdtm_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `~s.vs_halted` by
    (drule occ_frame_reachable_projection >> strip_tac >>
     drule_all frame_reachable_not_halted >> simp[]) >>
  `~a.ia_state.vs_halted` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_R_def, LET_THM] >> strip_tac >> gvs[]) >>
  `?a'. inl_at_activation vs C' a' /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
    inl_site_frame_position site
      <| if_fn := site.site_callee; if_state := s1; if_owner := n;
         if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
         if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |> [f] a' /\
    inl_R lo D (tn with t_var := FEMPTY) sites dyn (inl_site_clone_ids site)
      [<| if_fn := site.site_callee; if_state := s1; if_owner := n;
          if_var := STRCAT site.site_prefix; if_alloca_id := site.site_alloca;
          if_occ := FEMPTY; if_prov := FEMPTY; if_tvar := FEMPTY |>; f] a'.ia_state /\
    a'.ia_state.vs_vars = a.ia_state.vs_vars /\ a'.ia_state.vs_labels = a.ia_state.vs_labels /\
    a'.ia_state.vs_params = a.ia_state.vs_params /\
    a'.ia_state.vs_fmp = a.ia_state.vs_fmp` by
    (gvs[] >> drule_all inl_replay_clone_entry >> simp[]) >>
  `s1.vs_vars = FEMPTY /\ s1.vs_labels = s.vs_labels /\ s1.vs_fmp = s.vs_fmp` by
    (drule_all inl_replay_setup_entry >> simp_tac (srw_ss()) [] >> strip_tac >>
     gvs[setup_callee_def, AllCaseEqs()]) >>
  qmatch_asmsub_abbrev_tac `inl_R _ _ _ _ _ _ [f';f] a'.ia_state` >>
  qexistsl_tac [`MAP (op_prov H) ops`, `f'`, `a'`] >>
  qpat_x_assum `q' = _` SUBST1_TAC >>
  simp[inl_site_boundary_def, Abbr`f'`] >>
  rpt conj_tac
  >- (irule occ_frame_reachable_call >> gvs[] >> metis_tac[])
  >- gvs[inl_available_def, lookup_var_def]
  >- gvs[inl_available_def, lookup_var_def]
  >- (irule inl_joint_geometry_push_owner >> first_assum ACCEPT_TAC)
  >- (gvs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  simp[inl_saved_frame_def] >> irule inl_replay_saved_child_update >>
  qexists_tac `a` >> fs[]
QED

Triviality inl_replay_retained_call_instruction:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  frame_reachable vs C stk PG G tn f.if_fn i f.if_state /\
  MEM callee (reachable_ctx C).ctx_functions /\
  lookup_function nm C.ctx_functions = SOME callee /\
  inl_at_activation vs C' a /\ inl_site_frame_position site f fs a /\
  f.if_tvar = tn.t_var /\ active_inst f.if_fn i f.if_state /\
  i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
  ~(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label /\
    f.if_state.vs_inst_idx = site.site_index) ==>
  ALL_DISTINCT (fn_labels a.ia_fn) /\ a.ia_inst.inst_opcode = INVOKE /\
  decode_invoke a.ia_inst = SOME (nm,MAP (inl_map_operand f.if_var) ops) /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
  (!op. MEM op ops ==> op_taint (entry_taint with t_var := f.if_tvar) op = {})
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `EVERY wf_function C.ctx_functions /\
   ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
    fs[inliner_shape_ok_def, LET_THM] >>
  drule_all frame_reachable_inliner_ctx >> strip_tac >>
  `wf_function f.if_fn` by fs[reachable_ctx_def, MEM_FILTER, EVERY_MEM] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (`wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
     Cases_on `fs` >> gvs[inl_site_frame_position_def, wf_function_def] >>
     Cases_on `f.if_fn = site.site_caller` >> gvs[]) >>
  `lookup_function f.if_fn.fn_name (reachable_ctx C).ctx_functions = SOME f.if_fn` by
    (`MAP (\fn. fn.fn_name) (reachable_ctx C).ctx_functions =
       FILTER (fcg_is_reachable (fcg_analyze C)) (MAP (\fn. fn.fn_name) C.ctx_functions)` by
       simp[reachable_ctx_def, rich_listTheory.FILTER_MAP, combinTheory.o_DEF] >>
     `ALL_DISTINCT (MAP (\fn. fn.fn_name) (reachable_ctx C).ctx_functions)` by
       simp[FILTER_ALL_DISTINCT] >>
     drule lookup_function_member_iff >> simp[]) >>
  drule_all invoke_directly_calls >> strip_tac >>
  `nm <> f.if_fn.fn_name` by
    (qpat_assum `inliner_shape_ok _` mp_tac >>
     simp_tac (srw_ss()) [inliner_shape_ok_def, LET_THM] >>
     strip_tac >> CCONTR_TAC >> gvs[] >> first_x_assum drule >> simp[]) >>
  `~MEM nm (fn_labels f.if_fn)` by
    (`callee.fn_name = nm` by metis_tac[lookup_function_selected_name] >>
     qpat_assum `inliner_shape_ok _` mp_tac >>
     simp_tac (srw_ss()) [inliner_shape_ok_def, LET_THM] >> strip_tac >>
     first_x_assum (qspecl_then [`f.if_fn`, `callee`] mp_tac) >> fs[]) >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  `opaque_use_ok f.if_fn /\ label_positions_ok i` by
    (qpat_assum `inliner_shape_ok _` mp_tac >>
     simp_tac (srw_ss()) [inliner_shape_ok_def, LET_THM, EVERY_MEM] >> strip_tac >>
     qpat_assum `!fn. _ ==> canonical_param_prefix fn /\ _` (qspec_then `f.if_fn` mp_tac) >>
     simp[]) >>
  `(fs = [] /\ f.if_fn = site.site_caller /\
    f.if_state.vs_current_bb = site.site_block.bb_label ==>
    f.if_state.vs_inst_idx <> site.site_index)` by (strip_tac >> strip_tac >> fs[]) >>
  drule_all inl_replay_retained_fetch >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> drule execution_prefix_active >> simp[]) >>
  `j = a.ia_inst` by
    (imp_res_tac active_inst_block_lookup >> metis_tac[optionTheory.SOME_11]) >>
  `i.inst_operands = Label nm::ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `taint_ok f.if_fn tn i f.if_state` by
    (fs[ptr_discipline_def] >> first_x_assum drule >> simp[]) >>
  fs[] >> conj_tac
  >- (rpt strip_tac >> `MEM (Var v) i.inst_operands` by simp[] >>
      drule_all opaque_use_ok_retpc_use >> simp[retpc_use_ok_def]) >>
  rpt strip_tac >> `MEM op i.inst_operands` by simp[] >>
  drule_all taint_ok_invoke_operand >> Cases_on `op` >> simp[op_taint_def]
QED

(* Retained INVOKEs, including those executed inside the clone, suspend
   the entire target activation and start a fresh plain activation. *)
Theorem inl_site_replay_retained_call:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn caller call_i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  joint_transition C (JointConfig stk PG G tn caller call_i s oms om hs h) NONE q' /\
  (fs = [] /\ caller = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label ==>
   s.vs_inst_idx <> site.site_index) ==>
  a.ia_inst.inst_outputs = MAP f.if_var call_i.inst_outputs /\
  (?HP' f' b. inl_site_boundary vs C C' lo D site q' (SUC n) n
    (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) B HP' FEMPTY
    f' [] b ((f,fs,a)::suspended) sites dyn)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_call_iff]) >>
  qhdtm_assum `inl_site_boundary`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
  `EVERY wf_function C.ctx_functions /\ ALL_DISTINCT (MAP (\fn. fn.fn_name) C.ctx_functions)` by
    fs[inliner_shape_ok_def, LET_THM] >>
  `?stk' H' U'. occ_frame_reachable vs C stk' (MAP (op_prov G) ops) FEMPTY
    (tn with t_var := FEMPTY) callee inst s1 (SUC n) n U' B H' FEMPTY /\
    stk' = <|cf_fn := caller; cf_inst := call_i; cf_state := s;
             cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|> :: stk /\
    U' = <|of_owner := owner; of_prov := H; of_params := HP|> :: U /\
    H' = MAP (op_prov H) ops` by
    (simp[] >> irule occ_frame_reachable_call >> gvs[] >> metis_tac[]) >>
  `MEM callee (reachable_ctx C).ctx_functions` by
    (qpat_assum `occ_frame_reachable _ _ _ _ _ _ callee _ _ _ _ _ _ _ _`
       (strip_assume_tac o MATCH_MP occ_frame_reachable_projection) >>
     drule_all frame_reachable_inliner_ctx >> simp[]) >>
  `~(fs = [] /\ f.if_fn = site.site_caller /\
     f.if_state.vs_current_bb = site.site_block.bb_label /\
     f.if_state.vs_inst_idx = site.site_index)` by
    (qpat_assum `fs = [] /\ _ ==> _` mp_tac >> simp[]) >>
  `frame_reachable vs C stk PG G tn f.if_fn call_i f.if_state /\
   active_inst f.if_fn call_i f.if_state` by simp[] >>
  `ALL_DISTINCT (fn_labels a.ia_fn) /\ a.ia_inst.inst_opcode = INVOKE /\
   decode_invoke a.ia_inst = SOME (nm,MAP (inl_map_operand f.if_var) ops) /\
   a.ia_inst.inst_outputs = MAP f.if_var call_i.inst_outputs /\
   (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v) /\
   (!op. MEM op ops ==> op_taint (entry_taint with t_var := f.if_tvar) op = {})` by
    (drule_all inl_replay_retained_call_instruction >> simp[]) >>
  `eval_operands ops f.if_state = SOME args /\ setup_callee callee args f.if_state = SOME cs` by simp[] >>
  drule_all inl_replay_retained_activation >>
  disch_then (qspec_then `n` strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `inl_R _ _ _ _ _ _ [f'] b.ia_state` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`MAP (op_prov H) ops`, `f'`, `b`] >>
  qpat_x_assum `q' = _` SUBST1_TAC >>
  simp[inl_site_boundary_def, Abbr`f'`] >>
  rpt conj_tac
  >- gvs[]
  >- (`s1.vs_vars = FEMPTY` by
        (drule_all inl_replay_setup_entry >> simp_tac (srw_ss()) [] >> strip_tac >>
         gvs[setup_callee_def, AllCaseEqs()]) >>
      simp[inl_available_def, lookup_var_def] >> fs[inl_R_def, LET_THM])
  >- (qpat_assum `inl_param_values _ _ (MAP _ _) _ _ _` mp_tac >>
      qpat_assum `f.if_occ = _` (fn th => PURE_REWRITE_TAC [th]) >>
      qpat_assum `f.if_prov = _` (fn th => PURE_REWRITE_TAC [th]) >> simp[])
  >- (irule inl_joint_geometry_push_owner >> first_assum ACCEPT_TAC)
  >- (gvs[inl_dynamic_geometry_def] >> metis_tac[]) >>
  simp[Once inl_saved_activations_def, inl_saved_frame_def] >>
  qexistsl_tac [`tn`, `sites`, `dyn`] >>
  simp[] >> Cases_on `fs` >> gvs[] >> Cases_on `t` >> gvs[inl_saved_frame_def]
QED

Theorem inl_site_replay_call_with_resume:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\ ~vs.vs_halted /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn caller call_i s oms om hs h)
    n owner U B HP H f fs a suspended sites dyn /\
  inl_replay_resume vs C C' lo D site a fs suspended stk U sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  joint_transition C (JointConfig stk PG G tn caller call_i s oms om hs h) NONE q' ==>
  ?HP' f' fs' a' ss'.
    inl_site_boundary vs C C' lo D site q' (SUC n) n
      (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) B HP' FEMPTY
      f' fs' a' ss' sites dyn /\
    inl_joint_resume vs C C' lo D site q'
      (<|of_owner := owner; of_prov := H; of_params := HP|> :: U) a' fs' ss' sites dyn
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `!id. id IN FDOM sites ==> MEM (FST id) (owner::MAP (\u. u.of_owner) U)` by
    (qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
     fs[ld_joint_erasure_def, occurrence_annotation_ok_def]) >>
  Cases_on `fs = [] /\ caller = site.site_caller /\
            s.vs_current_bb = site.site_block.bb_label /\ s.vs_inst_idx = site.site_index`
  >- (pop_assum strip_assume_tac >> qpat_x_assum `fs = []` SUBST_ALL_TAC >>
      drule_all inl_site_replay_clone_call >> strip_tac >>
      qpat_assum `joint_transition _ _ _ _`
        (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_call_iff]) >>
      drule_all inl_replay_resume_push_flat >> strip_tac >>
      qexistsl_tac [`HP'`, `f'`, `[f]`, `a'`, `suspended`] >>
      gvs[inl_joint_resume_def]) >>
  `(fs = [] /\ caller = site.site_caller /\ s.vs_current_bb = site.site_block.bb_label ==>
    s.vs_inst_idx <> site.site_index)` by (strip_tac >> strip_tac >> fs[]) >>
  drule_all inl_site_replay_retained_call >> strip_tac >>
  qpat_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_call_iff]) >>
  `~(fs = [] /\ f.if_fn = site.site_caller /\
     f.if_state.vs_current_bb = site.site_block.bb_label /\
     f.if_state.vs_inst_idx = site.site_index)` by
    (qpat_assum `inl_site_boundary _ _ _ _ _ _ _ n _ _ _ _ _ f fs a _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >> gvs[]) >>
  drule_all inl_replay_resume_push_retained >> strip_tac >>
  qexistsl_tac [`HP'`, `f'`, `[]`, `b`, `(f,fs,a)::suspended`] >>
  gvs[inl_joint_resume_def]
QED

(* Unlike a clone return, a retained callee executes its own RET. The
   return token merely has to be present in the target state. *)
Theorem inl_replay_retained_ret:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  inl_available f.if_var f.if_state a.ia_state /\
  inl_R lo D tn sites dyn (inl_site_clone_ids site) [f] a.ia_state /\
  i.inst_opcode = RET /\ i.inst_operands = ops ++ [pc] /\
  step_inst_base i f.if_state = IntRet ret f.if_state /\
  (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\
    FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = NONE /\
    op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {}) ==>
  a.ia_inst = i /\ !fuel. step_inst fuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `ALL_DISTINCT (fn_labels f.if_fn)` by fs[wf_function_def] >>
  `ALL_DISTINCT (fn_labels a.ia_fn)` by
    (`wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
     qpat_assum `inl_site_frame_position _ _ _ _` mp_tac >>
     simp_tac (srw_ss()) [inl_site_frame_position_def] >>
     Cases_on `f.if_fn = site.site_caller` >> fs[wf_function_def]) >>
  `(f.if_fn = site.site_caller /\ f.if_state.vs_current_bb = site.site_block.bb_label ==>
    f.if_state.vs_inst_idx <> site.site_index)` by
    (rpt strip_tac >> drule_all active_inst_block_lookup >> strip_tac >>
     `lookup_block site.site_block.bb_label site.site_caller.fn_blocks =
        SOME site.site_block /\
      ?call. get_instruction site.site_block site.site_index = SOME call /\
             call.inst_opcode = INVOKE` by
       (qpat_assum `inl_site_layout _ _ _ _ _ _` mp_tac >>
        simp_tac (srw_ss()) [inl_site_layout_def, LET_THM] >> rpt strip_tac >>
        metis_tac[]) >>
     `bb = site.site_block` by metis_tac[optionTheory.SOME_11] >>
     gvs[]) >>
  `i.inst_opcode <> PHI` by simp[] >>
  drule_all inl_replay_plain_fetch >> strip_tac >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> drule execution_prefix_active >> simp[]) >>
  `a.ia_inst = i` by
    (imp_res_tac active_inst_block_lookup >> metis_tac[optionTheory.SOME_11]) >>
  `IS_SOME (eval_operand pc f.if_state)` by
    (Cases_on `eval_operand pc f.if_state` >> simp[] >>
     qpat_x_assum `step_inst_base _ _ = IntRet _ _` mp_tac >>
     simp[Once step_inst_base_def, venomOperandPropsTheory.eval_operands_append,
          eval_operands_def] >> Cases_on `eval_operands ops f.if_state` >> simp[]) >>
  `f.if_var = I /\ f.if_state.vs_labels = a.ia_state.vs_labels` by
    fs[inl_available_def, inl_site_frame_position_def] >>
  `?token. eval_operand pc a.ia_state = SOME token` by
    (Cases_on `pc` >> fs[eval_operand_def, inl_available_def, optionTheory.IS_SOME_EXISTS]) >>
  `inl_vars_agree sites dyn f a.ia_state` by fs[inl_R_def, LET_THM] >>
  drule_all inl_retained_ret_step >> simp[step_inst_non_invoke]
QED

(* The retained target callee returns to the saved target activation. The
   source and target both restore their call-time parameters and FMPs. *)
Theorem inl_replay_retained_effect:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\ fmp_free_ctx C /\
  inl_site_boundary vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn ri s oms om hs h)
    n owner (u::U) B HP H f [] a ((f0,fs0,a0)::ss0) sites dyn /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state oms0 om0 hs0 h0)
    k u.of_owner U B0 u.of_params u.of_prov f0 fs0 a0 ss0 sites0 dyn0 /\
  sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
  a0.ia_inst.inst_outputs = MAP f0.if_var cf.cf_inst.inst_outputs /\
  ~(fs0 = [] /\ f0.if_fn = site.site_caller /\
    f0.if_state.vs_current_bb = site.site_block.bb_label /\
    f0.if_state.vs_inst_idx = site.site_index) /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  active_inst fn ri s /\ step_inst fuel C ri s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME p ==>
  ?b. inl_at_activation vs C' b /\ b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
      inl_site_frame_position site (f0 with <| if_state := p with vs_inst_idx := SUC
        cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
        if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT
        f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>) fs0 b /\
      inl_R lo D (tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs)))
        sites0 dyn0 (inl_site_clone_ids site) ((f0 with <| if_state := p with vs_inst_idx := SUC
          cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
          if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT
          f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>)::fs0) b.ia_state /\
      EVERY (\g. inl_available g.if_var g.if_state b.ia_state) ((f0 with <| if_state := p with
        vs_inst_idx := SUC cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set
        cf.cf_inst.inst_outputs)); if_prov := DRESTRICT f0.if_prov (COMPL (set
        cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs))
        |>)::fs0) /\
      (f0 with <| if_state := p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx; if_occ := DRESTRICT
        f0.if_occ (COMPL (set cf.cf_inst.inst_outputs)); if_prov := DRESTRICT f0.if_prov (COMPL (set
        cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs))
        |>).if_state.vs_params = f0.if_state.vs_params /\ (f0 with <| if_state := p with vs_inst_idx :=
        SUC cf.cf_state.vs_inst_idx; if_occ := DRESTRICT f0.if_occ (COMPL (set
        cf.cf_inst.inst_outputs)); if_prov := DRESTRICT f0.if_prov (COMPL (set
        cf.cf_inst.inst_outputs)); if_tvar := DRESTRICT f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs))
        |>).if_state.vs_fmp = f0.if_state.vs_fmp /\
      b.ia_state.vs_params = a0.ia_state.vs_params /\ b.ia_state.vs_fmp = a0.ia_state.vs_fmp
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig (cf::_) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `EVERY wf_function C.ctx_functions` by fs[inliner_shape_ok_def, LET_THM] >>
  `occurrence_env_ok (dyn_floor C vs) B (owner::MAP (\u. u.of_owner) (u::U)) H G` by
    fs[occurrence_annotation_ok_def] >>
  drule_all inl_replay_return_operands >> strip_tac >>
  imp_res_tac occ_frame_reachable_projection >>
  `wf_function fn /\ wf_function cf.cf_fn` by
    metis_tac[inl_replay_frame_function] >>
  `wf_function site.site_target` by fs[inl_site_layout_def, LET_THM] >>
  `wf_function a.ia_fn /\ wf_function a0.ia_fn` by
    (Cases_on `f.if_fn = site.site_caller` >>
     Cases_on `f0.if_fn = site.site_caller` >> Cases_on `fs0` >>
     gvs[inl_site_frame_position_def]) >>
  `!fuel. step_inst fuel C' a.ia_inst a.ia_state = IntRet ret a.ia_state` by
    (`active_inst f.if_fn ri f.if_state /\ step_inst_base ri f.if_state = IntRet ret f.if_state /\
      (!v. MEM (Var v) ops ==> ~retpc_var f.if_fn v /\ FLOOKUP f.if_occ v = NONE /\
       FLOOKUP f.if_prov v = NONE /\ op_taint (entry_taint with t_var := f.if_tvar) (Var v) = {})` by simp[] >>
     `wf_function f.if_fn /\ inl_available f.if_var f.if_state a.ia_state` by fs[] >>
     drule_all inl_replay_retained_ret >> simp[]) >>
  `inl_target_call C' a0 a` by gvs[Once inl_saved_activations_def] >>
  `ALL_DISTINCT cf.cf_inst.inst_outputs` by (drule_all inl_replay_saved_invoke_outputs >> simp[]) >>
  `cf.cf_state.vs_call_ctx = s.vs_call_ctx` by
    (drule ptr_reachable_stack_call_ctx >> disch_then (qspec_then `cf` mp_tac) >> simp[]) >>
  `INJ f0.if_var UNIV UNIV /\
   (!g v k. MEM g fs0 /\ MEM v cf.cf_inst.inst_outputs /\ k IN FDOM g.if_state.vs_vars ==>
     g.if_var k <> f0.if_var v)` by
    (`EVERY (\g. ?j. raw_reachable vs C g.if_fn j g.if_state) fs0` by
      (Cases_on `fs0` >> gvs[inl_site_frame_position_def] >>
       rename1 `inl_saved_frame g cf' ofr'` >>
       `raw_reachable vs C cf'.cf_fn cf'.cf_inst cf'.cf_state` by
         (drule_all frame_reachable_saved_raw >> simp[]) >>
       metis_tac[inl_saved_frame_def]) >>
     drule_all inl_replay_retained_write_disjoint >>
     disch_then (qspec_then `cf.cf_inst.inst_outputs` strip_assume_tac) >> simp[]) >>
  qabbrev_tac `tn1 = tn with t_var := DRESTRICT cf.cf_tvar (COMPL (set cf.cf_inst.inst_outputs))` >>
  `inl_site_memory_agree sites0 dyn0 lo tn1.t_mem s.vs_memory a.ia_state.vs_memory` by
    (`inl_site_memory_agree sites dyn lo tn1.t_mem s.vs_memory a.ia_state.vs_memory` by
       (qpat_assum `inl_R _ _ _ _ _ _ [f] _` mp_tac >> gvs[inl_R_def, LET_THM, Abbr`tn1`]) >>
     drule_all inl_replay_memory_submap >> simp[]) >>
  `ld_shared_agree D f0.if_state.vs_call_ctx.cc_address tn1 s a.ia_state /\
   s.vs_returndata = a.ia_state.vs_returndata` by
    gvs[inl_R_def, LET_THM, ld_shared_agree_def, Abbr`tn1`] >>
  `bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state f0.if_state s) = SOME p` by
    fs[adopt_return_fmp_def] >>
  drule_all inl_replay_retained_binding >> disch_then (qx_choose_then `t'` strip_assume_tac) >>
  `bind_outputs a0.ia_inst.inst_outputs ret.iret_values (merge_callee_state a0.ia_state a.ia_state) = SOME t'` by simp[] >>
  `step_inst 0 C' a.ia_inst a.ia_state = IntRet ret a.ia_state` by simp[] >>
  drule_all inl_replay_retained_return_activation >> strip_tac >>
  drule inl_replay_bind_fields >> strip_tac >>
  qabbrev_tac `f1 = f0 with <| if_state := p;
      if_occ := DRESTRICT f0.if_occ (COMPL (set cf.cf_inst.inst_outputs));
      if_prov := DRESTRICT f0.if_prov (COMPL (set cf.cf_inst.inst_outputs));
      if_tvar := DRESTRICT f0.if_tvar (COMPL (set cf.cf_inst.inst_outputs)) |>` >>
  simp[LET_THM] >> qexists_tac `b` >> simp[] >>
  rpt conj_tac
  >- (irule inl_replay_retained_position >> simp[] >> metis_tac[inl_replay_bind_fields])
  >- (qpat_assum `inl_R _ _ _ _ _ _ (f1::fs0) t'`
        (mp_tac o Q.INST [`i` |-> `SUC cf.cf_state.vs_inst_idx`,
                          `j` |-> `SUC a0.ia_state.vs_inst_idx`] o
         MATCH_MP inl_replay_return_bump_rel) >>
      simp[Abbr`tn1`, Abbr`f1`])
  >- (qpat_x_assum `EVERY _ ((f0 with if_state := p)::fs0)` mp_tac >>
      simp[inl_available_def, lookup_var_def, EVERY_MEM])
  >- (qpat_x_assum `EVERY _ ((f0 with if_state := p)::fs0)` mp_tac >>
      simp[inl_available_def, lookup_var_def, EVERY_MEM]) >>
  qpat_assum `bind_outputs _ _ (merge_callee_state f0.if_state _) = SOME p`
    (mp_tac o MATCH_MP inl_replay_bind_fields) >> simp[]
QED

(* Resume the old call-site boundary with the new activation and the exact
   occurrence of the returning instruction. Both return paths use this pop. *)
Theorem inl_replay_pop_boundary:
  inl_site_boundary vs C C' lo D site
    (JointConfig (cf::stk) PG G tn fn ri s oms om hs h)
    n owner (u::U) B HP H f fs a ss sites dyn /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk cf.cf_params cf.cf_prov before cf.cf_fn cf.cf_inst cf.cf_state oms0 om0 hs0 h0)
    k u.of_owner U B0 u.of_params u.of_prov f0 fs0 a0 ss0 sites0 dyn0 /\
  inl_replay_resume vs C C' lo D site a0 fs0 ss0 stk U sites0 dyn0 /\
  sites0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::U))} /\
  before.t_var = cf.cf_tvar /\
  occurrence_annotation_ok (dyn_floor C vs) n owner (u::U) B HP H (cf::stk) PG G s /\
  active_inst fn ri s /\ step_inst fuel C ri s = IntRet ret send /\
  bind_outputs cf.cf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state cf.cf_state send)) = SOME p /\
  active_inst cf.cf_fn next (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
  inl_at_activation vs C' b /\ b.ia_fn = a0.ia_fn /\ b.ia_entry = a0.ia_entry /\
  p.vs_params = cf.cf_state.vs_params /\ b.ia_state.vs_params = a0.ia_state.vs_params /\
  inl_dynamic_geometry (dyn_floor C vs) dyn0 p b.ia_state /\
  keep = COMPL (set cf.cf_inst.inst_outputs) /\
  r = (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
  f1 = (f0 with <| if_state := r; if_occ := DRESTRICT f0.if_occ keep;
         if_prov := DRESTRICT f0.if_prov keep; if_tvar := DRESTRICT f0.if_tvar keep |>) /\
  inl_site_frame_position site f1 fs0 b /\
  inl_R lo D (tn with t_var := DRESTRICT cf.cf_tvar keep) sites0 dyn0
    (inl_site_clone_ids site) (f1::fs0) b.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state b.ia_state) (f1::fs0) ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig stk cf.cf_params (DRESTRICT cf.cf_prov keep)
      (tn with t_var := DRESTRICT cf.cf_tvar keep) cf.cf_fn next r oms' om' hs' h')
    n u.of_owner U (DRESTRICT B {id | FST id <> owner}) u.of_params (DRESTRICT u.of_prov keep)
    f1 fs0 b ss0 sites0 dyn0 /\
  inl_replay_resume vs C C' lo D site b fs0 ss0 stk U sites0 dyn0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  reverse conj_tac
  >- (irule inl_replay_resume_advance >> qexistsl_tac [`a0`, `dyn0`, `sites0`] >>
      asm_rewrite_tac[SUBMAP_REFL]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig (cf::_) _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  drule_all inl_replay_pop_sites >> strip_tac >>
  drule_all inl_replay_pop_static >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [LET_THM]) >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig stk _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
  `occ_frame_reachable vs C stk cf.cf_params (DRESTRICT cf.cf_prov keep)
      (tn with t_var := DRESTRICT cf.cf_tvar keep) cf.cf_fn next r n u.of_owner U
      (DRESTRICT B {id | FST id <> owner}) u.of_params (DRESTRICT u.of_prov keep)` by
    (drule_all occ_frame_reachable_ret >> simp[]) >>
  `sites0 = DRESTRICT sites {id | FST id <> owner}` by metis_tac[] >>
  qpat_x_assum `sites0 = DRESTRICT sites {id | MEM (FST id) _}` kall_tac >>
  qpat_x_assum `DRESTRICT sites {id | FST id <> owner} = _` kall_tac >>
  fs[inl_site_boundary_def, inl_dynamic_geometry_def] >>
  Cases_on `fs0` >> gvs[] >>
  TRY (Cases_on `t` >> gvs[]) >> metis_tac[inl_replay_saved_child_update]
QED

Theorem inl_site_replay_retained_return:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\ fmp_free_ctx C /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn ri s oms om hs h) n owner U B HP H f [] a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a [] ss stk U sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  joint_transition C (JointConfig stk PG G tn fn ri s oms om hs h)
    (SOME (OriginResume fuel fn ri s ret send p)) q' ==>
  ?u Us f1 fs0 b ss0 sites0 dyn0.
    U = u::Us /\ sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
    inl_site_boundary vs C C' lo D site q' n u.of_owner Us
      (DRESTRICT B {id | FST id <> owner}) u.of_params
      (DRESTRICT u.of_prov (COMPL (set (HD stk).cf_inst.inst_outputs))) f1 fs0 b ss0 sites0 dyn0 /\
    inl_joint_resume vs C C' lo D site q' Us b fs0 ss0 sites0 dyn0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_return]) >>
  gvs[] >>
  qpat_x_assum `inl_replay_resume _ _ _ _ _ _ _ _ _ (_::_) _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_replay_resume_def]) >>
  gvs[] >>
  rename1 `active_inst cf.cf_fn next (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` >>
  qabbrev_tac `S0 = DRESTRICT sites {id | FST id = u.of_owner \/ MEM (FST id) (MAP (\u. u.of_owner) Us)}` >>
  `S0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::Us))}` by
    simp[Abbr `S0`] >>
  `S0 SUBMAP sites` by simp[Abbr `S0`, DRESTRICT_SUBMAP] >>
  `~(fs0 = [] /\ f0.if_fn = site.site_caller /\
    f0.if_state.vs_current_bb = site.site_block.bb_label /\
    f0.if_state.vs_inst_idx = site.site_index)` by metis_tac[] >>
  drule_all inl_replay_retained_effect >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [LET_THM]) >>
  `f0.if_state = cf.cf_state /\
    inl_dynamic_geometry (dyn_floor C vs) dyn0 cf.cf_state a0.ia_state` by
    (qpat_assum `inl_site_boundary _ _ _ _ _ _ (JointConfig stk' _ _ _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _ _ _ S0 dyn0`
       (strip_assume_tac o PURE_REWRITE_RULE [inl_site_boundary_def]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `p.vs_params = cf.cf_state.vs_params /\
    inl_dynamic_geometry (dyn_floor C vs) dyn0 p b.ia_state` by
    (qpat_assum `(f0 with <| if_state := _; if_occ := _; if_prov := _; if_tvar := _ |>).if_state.vs_params = _` mp_tac >>
     qpat_assum `(f0 with <| if_state := _; if_occ := _; if_prov := _; if_tvar := _ |>).if_state.vs_fmp = _` mp_tac >>
     qpat_assum `inl_dynamic_geometry _ dyn0 cf.cf_state _` mp_tac >>
     qpat_assum `f0.if_state = cf.cf_state` mp_tac >>
     qpat_assum `b.ia_state.vs_fmp = _` mp_tac >>
     simp_tac (srw_ss()) [inl_dynamic_geometry_def] >> metis_tac[]) >>
  qabbrev_tac `keep = COMPL (set cf.cf_inst.inst_outputs)` >>
  qabbrev_tac `r = p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `f1 = f0 with <| if_state := r; if_occ := DRESTRICT f0.if_occ keep;
         if_prov := DRESTRICT f0.if_prov keep; if_tvar := DRESTRICT f0.if_tvar keep |>` >>
  `keep = COMPL (set cf.cf_inst.inst_outputs) /\ r = (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
   f1 = (f0 with <| if_state := r; if_occ := DRESTRICT f0.if_occ keep;
         if_prov := DRESTRICT f0.if_prov keep; if_tvar := DRESTRICT f0.if_tvar keep |>)` by
    simp[Abbr `keep`, Abbr `r`, Abbr `f1`] >>
  qexistsl_tac [`f1`, `fs0`, `b`, `ss0`, `S0`, `dyn0`] >>
  asm_rewrite_tac[inl_joint_resume_def] >>
  irule inl_replay_pop_boundary >>
  qpat_x_assum `S0 = DRESTRICT sites {id | MEM (FST id) _}`
    (fn th => once_rewrite_tac[GSYM th] >> assume_tac th) >>
  qpat_x_assum `keep = COMPL _` (pure_rewrite_tac o single o GSYM) >>
  qpat_x_assum `r = p with vs_inst_idx := _` (pure_rewrite_tac o single o GSYM) >>
  qpat_x_assum `f1 = f0 with <| if_state := _; if_occ := _; if_prov := _; if_tvar := _ |>`
    (pure_rewrite_tac o single o GSYM) >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (qexistsl_tac [`B'`, `a0`, `before`, `f0`, `h'`, `hs`, `k`, `om'`, `oms`] >>
      qpat_assum `S0 = DRESTRICT sites {id | MEM (FST id) _}` (pure_rewrite_tac o single o GSYM) >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `f1`])) >>
  qexistsl_tac [`G`, `H`, `HP`, `PG`, `a`, `dyn`, `f`, `fn`, `[]`, `fuel`, `h`, `caller_h::hs'`, `om`,
                `caller_om::oms'`, `p`, `ret`, `ri`, `s`, `send`, `sites`, `(f0,fs0,a0)::ss0`] >>
  simp[Abbr `r`]
QED

Theorem inl_site_replay_flat_return:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\ fmp_free_ctx C /\
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn ri s oms om hs h) n owner U B HP H f (g::gs) a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a (g::gs) ss stk U sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  joint_transition C (JointConfig stk PG G tn fn ri s oms om hs h)
    (SOME (OriginResume fuel fn ri s ret send p)) q' ==>
  ?u Us f1 b sites0 dyn0.
    U = u::Us /\ sites0 SUBMAP sites /\ dyn0 SUBMAP dyn /\
    inl_site_boundary vs C C' lo D site q' n u.of_owner Us
      (DRESTRICT B {id | FST id <> owner}) u.of_params
      (DRESTRICT u.of_prov (COMPL (set (HD stk).cf_inst.inst_outputs))) f1 [] b ss sites0 dyn0 /\
    inl_joint_resume vs C C' lo D site q' Us b [] ss sites0 dyn0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `joint_transition _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE [joint_transition_return]) >>
  gvs[] >>
  qpat_x_assum `inl_replay_resume _ _ _ _ _ _ _ _ _ (_::_) _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_replay_resume_def]) >>
  gvs[] >>
  rename1 `active_inst cf.cf_fn next (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` >>
  qabbrev_tac `S0 = DRESTRICT sites {id | FST id = u.of_owner \/ MEM (FST id) (MAP (\u. u.of_owner) Us)}` >>
  `S0 = DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) (u::Us))}` by
    simp[Abbr `S0`] >>
  `S0 SUBMAP sites` by simp[Abbr `S0`, DRESTRICT_SUBMAP] >>
  drule_all inl_replay_clone_effect >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [LET_THM]) >>
  qabbrev_tac `keep = COMPL (set cf.cf_inst.inst_outputs)` >>
  qabbrev_tac `r = p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx` >>
  qabbrev_tac `f1 = f0 with <| if_state := r; if_occ := DRESTRICT f0.if_occ keep;
         if_prov := DRESTRICT f0.if_prov keep; if_tvar := DRESTRICT f0.if_tvar keep |>` >>
  `keep = COMPL (set cf.cf_inst.inst_outputs) /\ r = (p with vs_inst_idx := SUC cf.cf_state.vs_inst_idx) /\
   f1 = (f0 with <| if_state := r; if_occ := DRESTRICT f0.if_occ keep;
         if_prov := DRESTRICT f0.if_prov keep; if_tvar := DRESTRICT f0.if_tvar keep |>)` by
    simp[Abbr `keep`, Abbr `r`, Abbr `f1`] >>
  qexistsl_tac [`f1`, `b`, `S0`, `dyn0`] >>
  asm_rewrite_tac[inl_joint_resume_def] >>
  irule inl_replay_pop_boundary >>
  qpat_x_assum `S0 = DRESTRICT sites {id | MEM (FST id) _}`
    (fn th => once_rewrite_tac[GSYM th] >> assume_tac th) >>
  qpat_x_assum `keep = COMPL _` (pure_rewrite_tac o single o GSYM) >>
  qpat_x_assum `r = p with vs_inst_idx := _` (pure_rewrite_tac o single o GSYM) >>
  qpat_x_assum `f1 = f0 with <| if_state := _; if_occ := _; if_prov := _; if_tvar := _ |>`
    (pure_rewrite_tac o single o GSYM) >>
  `EVERY (\g. inl_available g.if_var g.if_state b.ia_state) [f1]` by
    (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >>
  conj_tac
  >- (qexistsl_tac [`B'`, `a0`, `before`, `f0`, `h'`, `hs`, `k`, `om'`, `oms`] >>
      qpat_assum `S0 = DRESTRICT sites {id | MEM (FST id) _}` (pure_rewrite_tac o single o GSYM) >>
      rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[Abbr `f1`])) >>
  qexistsl_tac [`G`, `H`, `HP`, `PG`, `a`, `dyn`, `f`, `fn`, `[f0]`, `fuel`, `h`, `caller_h::hs'`, `om`,
                `caller_om::oms'`, `p`, `ret`, `ri`, `s`, `send`, `sites`, `ss`] >>
  simp[Abbr `r`]
QED

(* Both internal-control cases continue with the same occurrence witnesses
   as their exact source transition, not a new annotation of a raw state. *)

Theorem inl_site_replay_call_return:
  inl_site_layout C C' id ist ist' site /\ inliner_shape_ok C /\
  inliner_site_fresh C ist /\ vs.vs_vars = FEMPTY /\ vs.vs_allocas = FEMPTY /\ ~vs.vs_halted /\
  mem_inv raw_mem_ok C vs /\ ptr_discipline lo C vs /\ fmp_free_ctx C /\
  inl_site_boundary vs C C' lo D site (JointConfig stk PG G tn fn ri s oms om hs h)
    n owner U B HP H f fs a ss sites dyn /\
  inl_replay_resume vs C C' lo D site a fs ss stk U sites dyn /\
  occurrence_annotation_ok (dyn_floor C vs) n owner U B HP H stk PG G s /\
  joint_transition C (JointConfig stk PG G tn fn ri s oms om hs h) ev q' /\
  (ev = NONE \/ ?fuel nm i t ret send p. ev = SOME (OriginResume fuel nm i t ret send p)) ==>
  ?n' owner' U' B' HP' H' f' fs' b ss' sites' dyn'.
    inl_site_boundary vs C C' lo D site q' n' owner' U' B' HP' H' f' fs' b ss' sites' dyn' /\
    inl_joint_resume vs C C' lo D site q' U' b fs' ss' sites' dyn' /\
    (case q' of JointConfig stk' PG' G' tn' fn' i' s' oms' om' hs' h' =>
      occurrence_annotation_ok (dyn_floor C vs) n' owner' U' B' HP' H' stk' PG' G' s')
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?n' owner' U' B' HP' H' f' fs' b ss' sites' dyn'.
    inl_site_boundary vs C C' lo D site q' n' owner' U' B' HP' H' f' fs' b ss' sites' dyn' /\
    inl_joint_resume vs C C' lo D site q' U' b fs' ss' sites' dyn'` by
    (qpat_x_assum `ev = NONE \/ _` strip_assume_tac
     >- (gvs[] >> drule_all inl_site_replay_call_with_resume >> metis_tac[]) >>
     gvs[] >>
     `nm = fn /\ i = ri /\ t = s` by
       (qpat_x_assum `joint_transition _ _ _ _` mp_tac >> simp[joint_transition_return] >> metis_tac[]) >>
     gvs[] >> Cases_on `fs`
     >- (drule_all inl_site_replay_retained_return >> metis_tac[]) >>
     drule_all inl_site_replay_flat_return >> metis_tac[]) >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
  Cases_on `q'` >> fs[inl_site_boundary_def] >>
  qpat_assum `occ_frame_reachable _ _ _ _ _ _ _ _ _ n' _ _ _ _ _`
    (mp_tac o MATCH_MP occ_frame_reachable_annotation) >>
  simp[]
QED
