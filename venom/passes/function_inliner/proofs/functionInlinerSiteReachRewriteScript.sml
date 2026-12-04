Theory functionInlinerSiteReachRewrite
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep functionInlinerSiteCall
  functionInlinerSiteRun functionInlinerSiteRel functionInlinerSiteGuard functionInlinerContract
  o1LowerDloadOccurrence o1LowerDloadShared unitTransformDefs ptrDiscipline
  contextCodegenRel venomExecSemantics venomInst venomState venomWf
  functionInlinerSiteReplayAdvance o1LowerDloadSourceEntry
  o1ContractSimplifyCfgSrcFrame contextCodegenRelProps frameExecutionPrefix
  lowerDloadPtrRawReachable
  o1LowerDloadJointRelation functionInlinerDefs o1PassContract venomExecProofs
  memLocDefs finite_map pred_set words list rich_list arithmetic
  ptrTaintClean functionInlinerSiteScalarStep runtimeProvenanceSources fnFrameRequestPrefix
  functionInlinerSiteReachScalar functionInlinerSiteReachCallOrigin
  functionInlinerSiteReachParamRoute functionInlinerSiteReachReturnRoute
  functionInlinerSiteFitVarSupport functionInlinerSiteReachCalls
  frameRelocationCleanOperands frameRelocationOpaque venomOperandProps stackPlanGen callLayoutDefs
  functionInlinerSiteReachParamOperands tupleLoadProps[qualified,ignore_grammar] functionInlinerSiteReplayCloneCode functionInlinerSiteReachCloneRetInputs functionInlinerSiteReplayReturnSource functionInlinerSiteReachCloneResume functionInlinerSiteReachCloneLedger

Theorem inl_reach_synthetic_requests[local]:
  (i.inst_opcode = ASSIGN \/ i.inst_opcode = JMP) /\
  step_inst fuel C i s = OK p ==> p.vs_requests = s.vs_requests
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[update_var_def, jump_to_def]
QED

(* None of the synthetic instructions has any memory or request effect.
   In particular, return copies do not need a correspondence between their
   operands and those of the source instruction at the level of observations. *)

Theorem rewrite_param_base[local]:
  i.inst_operands = [Lit idx] /\ i.inst_outputs = [v] /\
  (i.inst_opcode = PARAM /\ w2n idx < LENGTH s.vs_params /\ x = EL (w2n idx) s.vs_params \/
   i.inst_opcode = RETPC_PARAM /\ x = s.vs_return_pc_token) ==>
  step_inst_base i s = OK (update_var v x s) /\ out_taint tn i s = {}
Proof
  strip_tac >> simp[Once step_inst_base_def, out_taint_def, eval_operand_def]
QED

Theorem rewrite_param_effect[local]:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\
  f.if_tvar = tn.t_var /\ i.inst_outputs = [v] /\
  i.inst_operands = [Lit idx] /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [a] /\
  inl_effect_outputs f rest i j /\
  (i.inst_opcode = PARAM /\ w2n idx < LENGTH f.if_state.vs_params /\
    x = EL (w2n idx) f.if_state.vs_params \/
   i.inst_opcode = RETPC_PARAM /\ x = f.if_state.vs_return_pc_token /\
    retpc_var f.if_fn v /\ a = Lit 0w) /\
  (~retpc_var f.if_fn v ==>
    inl_value_agree sites dyn
      (if w2n idx < LENGTH HP then EL (w2n idx) HP else NONE)
      (if w2n idx < LENGTH PG then EL (w2n idx) PG else NONE) {} x y) /\
  eval_operand a t = SOME y /\ step_inst fuel C' j t = OK tp ==>
  ?sp. step_inst 0 C i f.if_state = OK sp /\
    inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i (OK sp) (OK tp) /\
    out_taint tn i f.if_state = {}
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `step_inst_base i f.if_state = OK (update_var v x f.if_state) /\ out_taint tn i f.if_state = {}` by
    (irule rewrite_param_base >> metis_tac[]) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `tp = update_var (f.if_var v) y t` by
    (qpat_x_assum `step_inst _ C' j t = OK tp` mp_tac >>
     simp[step_inst_non_invoke, Once step_inst_base_def]) >>
  `i.inst_opcode <> INVOKE` by
    (qpat_x_assum `i.inst_opcode = PARAM /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >> simp[]) >>
  qexists_tac `update_var v x f.if_state` >>
  simp[step_inst_non_invoke, inl_effect_result_def, LET_THM] >>
  irule (SIMP_RULE (srw_ss()) [LET_THM] inl_R_write_result) >>
  qpat_x_assum `i.inst_opcode = PARAM /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
  gvs[inl_effect_outputs_def, codegenRelTheory.source_memory_write_ranges_def,
      occurrence_out_def, out_prov_def] >> metis_tac[]
QED

(* An execution prefix within the rewritten return block leaves the
   remaining whole-block result unchanged. No uniqueness of execution
   prefixes from the activation entry is needed. *)

Theorem inl_reach_return_copy_exec:
  !k first t.
    inl_reach_copy_steps C k first t /\
    lookup_block first.rc_state.vs_current_bb first.rc_fn.fn_blocks = SOME bb /\
    ALL_DISTINCT (fn_labels first.rc_fn) /\ ~first.rc_state.vs_halted ==>
    t.rc_fn = first.rc_fn /\ t.rc_state.vs_current_bb = first.rc_state.vs_current_bb /\
    ~t.rc_state.vs_halted /\ t.rc_state.vs_inst_idx = first.rc_state.vs_inst_idx + k /\
    exec_block fuel C bb t.rc_state = exec_block fuel C bb first.rc_state
Proof
  Induct >> simp[inl_reach_copy_steps_def] >>
  rpt gen_tac >> strip_tac >>
  `p.rc_fn = first.rc_fn /\ p.rc_state.vs_current_bb = first.rc_state.vs_current_bb /\
   ~p.rc_state.vs_halted /\ p.rc_state.vs_inst_idx = first.rc_state.vs_inst_idx + k /\
   exec_block fuel C bb p.rc_state = exec_block fuel C bb first.rc_state` by metis_tac[] >>
  `get_instruction bb p.rc_state.vs_inst_idx = SOME p.rc_inst` by
    (`lookup_block p.rc_state.vs_current_bb p.rc_fn.fn_blocks = SOME bb` by metis_tac[] >>
     `ALL_DISTINCT (fn_labels p.rc_fn)` by metis_tac[] >>
     `active_inst p.rc_fn p.rc_inst p.rc_state` by fs[inl_reach_active_def] >>
     metis_tac[active_inst_block_lookup, optionTheory.SOME_11]) >>
  `inl_scalar_opcode p.rc_inst.inst_opcode` by simp[inl_scalar_opcode_def] >>
  `step_inst_base p.rc_inst p.rc_state = OK post /\ ~is_terminator p.rc_inst.inst_opcode` by
    metis_tac[inl_scalar_base] >>
  `post.vs_current_bb = p.rc_state.vs_current_bb /\ post.vs_halted = p.rc_state.vs_halted` by
    metis_tac[venomInstProofs1Theory.step_inst_base_preserves_all] >>
  `exec_block fuel C bb p.rc_state = exec_block fuel C bb t.rc_state` by
    (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
     simp[step_inst_non_invoke]) >>
  gvs[ADD_CLAUSES] >> metis_tac[]
QED

(* The final administrative JMP has the exact state returned by the
   whole-block semantics of the original cloned return site. *)

Theorem inl_reach_return_copy_jump:
  inl_reach_copy_steps C k first t /\
  lookup_block first.rc_state.vs_current_bb first.rc_fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (fn_labels first.rc_fn) /\ ~first.rc_state.vs_halted /\
  inl_reach_active t /\ t.rc_inst.inst_opcode = JMP /\
  step_inst fuel C t.rc_inst t.rc_state = OK p /\
  exec_block fuel C bb first.rc_state = OK q ==> p = q
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_return_copy_exec >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  `get_instruction bb t.rc_state.vs_inst_idx = SOME t.rc_inst` by
    (`lookup_block t.rc_state.vs_current_bb t.rc_fn.fn_blocks = SOME bb` by metis_tac[] >>
     `ALL_DISTINCT (fn_labels t.rc_fn)` by metis_tac[] >>
     `active_inst t.rc_fn t.rc_inst t.rc_state` by fs[inl_reach_active_def] >>
     metis_tac[active_inst_block_lookup, optionTheory.SOME_11]) >>
  `p.vs_halted = t.rc_state.vs_halted` by
    (qpat_x_assum `step_inst _ C t.rc_inst t.rc_state = OK p` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
     strip_tac >> gvs[jump_to_def]) >>
  `exec_block fuel C bb t.rc_state = OK p` by
    (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [exec_block_def])) >>
     simp[is_terminator_def]) >>
  metis_tac[exec_result_11]
QED

Theorem inl_reach_synthetic_observe:
  inl_reach_guarded vs C s /\ inl_reach_active s /\ inl_reach_active t /\
  f.if_fn = s.rc_fn /\ f.if_state = s.rc_state /\ f.if_prov = s.rc_prov /\
  f.if_tvar = s.rc_taint.t_var /\
  inl_R lo D s.rc_taint sites dyn clone_ids (f::fs) t.rc_state /\
  inl_reach_shared_taint s.rc_taint t.rc_taint /\
  (t.rc_inst.inst_opcode = ASSIGN \/
   t.rc_inst.inst_opcode = JMP /\ ?l. t.rc_inst.inst_operands = [Label l]) ==>
  guarded_frame_reachable vs C s.rc_stack s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state /\
  active_inst s.rc_fn s.rc_inst s.rc_state /\ active_inst t.rc_fn t.rc_inst t.rc_state /\
  s.rc_state.vs_alloca_next <= t.rc_state.vs_alloca_next /\
  t.rc_taint.t_stor SUBSET s.rc_taint.t_stor /\
  t.rc_taint.t_trans SUBSET s.rc_taint.t_trans /\
  t.rc_taint.t_imm SUBSET s.rc_taint.t_imm /\
  MEM t.rc_inst.inst_opcode [ASSIGN; JMP; PHI] /\
  (!u. MEM (Var u) t.rc_inst.inst_operands ==> t.rc_inst.inst_opcode = ASSIGN) /\
  ~MEM t.rc_inst.inst_opcode [LT; GT; EQ] /\
  mem_write_ops t.rc_inst = NONE /\ mem_read_ops t.rc_inst = NONE /\
  (!fuel post. step_inst fuel C' t.rc_inst t.rc_state = OK post ==>
    post.vs_requests = t.rc_state.vs_requests)
Proof
  simp[inl_reach_active_def, inl_reach_guarded_def, inl_reach_shared_taint_def] >>
  strip_tac >> drule inl_R_alloca_next >>
  simp[mem_write_ops_def, mem_read_ops_def] >>
  metis_tac[inl_reach_synthetic_requests]
QED

Theorem rewrite_entry_layout[local]:
  inl_site_layout C C' id ist ist' site /\
  first_block_no_phi site.site_callee /\
  fn_entry_label site.site_callee = SOME lbl ==>
  (?tb j. lookup_block site.site_block.bb_label site.site_target.fn_blocks = SOME tb /\
    get_instruction tb site.site_index = SOME j /\ j.inst_opcode = JMP /\
    j.inst_operands = [Label (STRCAT site.site_prefix lbl)]) /\
  (?bb. lookup_block (STRCAT site.site_prefix lbl) site.site_target.fn_blocks = SOME bb /\
    phi_prefix_length bb.bb_instructions = 0)
Proof
  simp[inl_site_layout_def, LET_THM] >> strip_tac >>
  `site.site_index < LENGTH site.site_block.bb_instructions /\
   (EL site.site_index site.site_block.bb_instructions).inst_opcode = INVOKE` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  conj_tac
  >- (irule inl_site_invoke_fetch >> simp[] >>
      fs[wf_function_def] >> metis_tac[LESS_IMP_LESS_OR_EQ]) >>
  Cases_on `site.site_callee.fn_blocks` >>
  fs[fn_entry_label_def, entry_block_def] >>
  `MEM h.bb_label (fn_labels site.site_callee)` by simp[fn_labels_def] >>
  `h.bb_instructions <> [] /\ phi_prefix_length h.bb_instructions = 0` by
    (fs[first_block_no_phi_def, wf_function_def, bb_well_formed_def] >>
     Cases_on `h.bb_instructions` >> fs[phi_prefix_length_def]) >>
  `lookup_block h.bb_label site.site_callee.fn_blocks = SOME h` by
    simp[lookup_block_def, FIND_thm] >>
  qpat_assum `!l. MEM l (fn_labels _) ==> _`
    (qspec_then `h.bb_label` (drule_then strip_assume_tac)) >>
  drule_all inl_site_clone_phi_prefix >>
  simp[TAKE_EQ_NIL] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  qexists_tac `tb` >> simp[phi_prefix_length_def]
QED

Theorem rewrite_no_phi_block[local]:
  lookup_block p.vs_current_bb fn.fn_blocks = SOME bb /\
  phi_prefix_length bb.bb_instructions = 0 /\ p.vs_inst_idx = 0 ==>
  (enters_block fn p u <=> u = p) /\
  entry_prov fn p G = G /\ entry_taint_vars fn p tn = tn
Proof
  strip_tac >>
  `eval_phis p bb.bb_instructions = OK p /\
   phis_prov p.vs_prev_bb G bb.bb_instructions = G /\
   phis_taint p.vs_prev_bb tn bb.bb_instructions = tn.t_var` by
    (Cases_on `bb.bb_instructions` >>
     gvs[phi_prefix_length_def, AllCaseEqs(), eval_phis_def, phis_prov_def, phis_taint_def]) >>
  `p with vs_inst_idx := 0 = p` by simp[venom_state_component_equality] >>
  simp[enters_block_def, entry_prov_def, entry_taint_vars_def] >>
  simp[taint_component_equality]
QED

Theorem rewrite_entry_target[local]:
  inl_site_layout C C' id ist ist' site /\
  first_block_no_phi site.site_callee /\
  fn_entry_label site.site_callee = SOME lbl /\
  active_inst site.site_target j t /\
  t.vs_current_bb = site.site_block.bb_label /\ t.vs_inst_idx = site.site_index /\
  step_inst fuel C' j t = OK p /\ enters_block site.site_target p u ==>
  j.inst_opcode = JMP /\ j.inst_operands = [Label (STRCAT site.site_prefix lbl)] /\
  p = jump_to (STRCAT site.site_prefix lbl) t /\ u = p /\
  entry_prov site.site_target p G = G /\ entry_taint_vars site.site_target p tn = tn
Proof
  strip_tac >> drule_all rewrite_entry_layout >> strip_tac >>
  `ALL_DISTINCT (fn_labels site.site_target)` by
    fs[inl_site_layout_def, LET_THM, wf_function_def] >>
  `j.inst_opcode = JMP /\ j.inst_operands = [Label (STRCAT site.site_prefix lbl)]` by
    (drule_all active_inst_block_lookup >> strip_tac >> gvs[]) >>
  `p = jump_to (STRCAT site.site_prefix lbl) t` by
    fs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  `p.vs_inst_idx = 0 /\ p.vs_current_bb = STRCAT site.site_prefix lbl` by
    simp[jump_to_def] >>
  `lookup_block p.vs_current_bb site.site_target.fn_blocks = SOME bb` by simp[] >>
  drule_all rewrite_no_phi_block >> metis_tac[]
QED

Theorem rewrite_push_geometry[local]:
  ld_joint_geometry sites X lo owners ==>
  ld_joint_geometry sites X lo (n::owners)
Proof
  simp[ld_joint_geometry_def] >> metis_tac[]
QED

Theorem rewrite_entry_frame[local]:
  inl_R lo D tn sites dyn clone_ids [f] t /\
  setup_callee fn args f.if_state = SOME src /\ ~t.vs_halted /\
  j.inst_opcode = JMP /\ j.inst_operands = [Label dest] ==>
  let g = <| if_fn := fn; if_state := src; if_owner := owner; if_var := ren;
             if_alloca_id := alloc; if_occ := FEMPTY; if_prov := FEMPTY;
             if_tvar := FEMPTY |> in
  inl_R lo D (tn with t_var := FEMPTY) sites dyn clone_ids [g;f] (jump_to dest t)
Proof
  simp[LET_THM] >> strip_tac >> drule_all inl_invoke_entry >> simp[] >>
  simp[inl_R_def, LET_THM, ld_shared_agree_def] >> metis_tac[]
QED

Definition inl_reach_clone_entry_def:
  inl_reach_clone_entry site s ops i cs =
    s with <|rc_stack :=
      <|cf_fn := s.rc_fn; cf_inst := s.rc_inst; cf_state := s.rc_state;
        cf_params := s.rc_params; cf_prov := s.rc_prov; cf_tvar := s.rc_taint.t_var|>
      :: s.rc_stack;
      rc_params := MAP (op_prov s.rc_prov) ops;
      rc_prov := FEMPTY; rc_taint := s.rc_taint with t_var := FEMPTY;
      rc_fn := site.site_callee; rc_inst := i; rc_state := cs|>
End

Definition inl_reach_clone_entry_witness_def:
  inl_reach_clone_entry_witness site w ops s' t' =
    w with <|rw_next := SUC w.rw_next; rw_owner := w.rw_next;
      rw_occ_stack := <|of_owner := w.rw_owner; of_prov := w.rw_occ;
        of_params := w.rw_occ_params|> :: w.rw_occ_stack;
      rw_occ_params := MAP (op_prov w.rw_occ) ops; rw_occ := FEMPTY;
      rw_frame := <|if_fn := s'.rc_fn; if_state := s'.rc_state;
        if_owner := w.rw_next; if_var := STRCAT site.site_prefix;
        if_alloca_id := site.site_alloca; if_occ := FEMPTY; if_prov := FEMPTY;
        if_tvar := FEMPTY|>;
      rw_coframes := [w.rw_frame];
      rw_activation := (w.rw_activation with <|ia_inst := t'.rc_inst;
                                               ia_state := t'.rc_state|>)|>
End

(* `cs` is the freshly entered source callee (whose entry prefix has no PHIs).
   The target block transition reuses its own call stack and parameter ghosts. *)
Theorem inl_reach_inline_entry:
  inl_site_layout C C' id ist ist' site /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  s.rc_fn = site.site_caller /\ s.rc_state.vs_current_bb = site.site_block.bb_label /\
  s.rc_state.vs_inst_idx = site.site_index /\
  first_block_no_phi site.site_callee /\ fn_entry_label site.site_callee = SOME lbl /\
  s.rc_inst.inst_opcode = INVOKE /\
  decode_invoke s.rc_inst = SOME (nm,ops) /\
  lookup_function nm C.ctx_functions = SOME site.site_callee /\
  eval_operands ops s.rc_state = SOME args /\
  setup_callee site.site_callee args s.rc_state = SOME cs /\
  active_inst site.site_callee si cs /\
  step_inst fuel C' t.rc_inst t.rc_state = OK p /\ ~p.vs_halted /\
  enters_block t.rc_fn p u /\ active_inst t.rc_fn ti u ==>
  let s' = inl_reach_clone_entry site s ops si cs;
      t' = t with <|rc_inst := ti; rc_state := u;
                    rc_prov := entry_prov t.rc_fn p t.rc_prov;
                    rc_taint := entry_taint_vars t.rc_fn p t.rc_taint|> in
  inl_reach_aligned vs C C' lo D site s' t'
    (inl_reach_clone_entry_witness site w ops s' t')
Proof
  simp[LET_THM] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_aligned_def,
      inl_site_boundary_def, inl_reach_active_def, inl_reach_guarded_def]) >>
  `t.rc_fn = site.site_target /\ t.rc_state.vs_current_bb = site.site_block.bb_label /\
   t.rc_state.vs_inst_idx = site.site_index /\ w.rw_frame.if_var = I /\
   w.rw_frame.if_alloca_id = I` by
    gvs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
  `t.rc_inst.inst_opcode = JMP /\
   t.rc_inst.inst_operands = [Label (STRCAT site.site_prefix lbl)] /\
   p = jump_to (STRCAT site.site_prefix lbl) t.rc_state /\ u = p /\
   entry_prov t.rc_fn p t.rc_prov = t.rc_prov /\ entry_taint_vars t.rc_fn p t.rc_taint = t.rc_taint` by
    (asm_rewrite_tac[] >> irule rewrite_entry_target >>
     fs[] >> qexistsl_tac [`C`, `C'`, `fuel`, `id`, `ist`, `ist'`] >> simp[]) >>
  `cs.vs_vars = FEMPTY /\ cs.vs_current_bb = lbl /\ cs.vs_prev_bb = NONE /\
   cs.vs_inst_idx = 0 /\ cs.vs_labels = s.rc_state.vs_labels /\
   cs.vs_fmp = s.rc_state.vs_fmp` by
    gvs[setup_callee_def, fn_entry_label_def, entry_block_def, AllCaseEqs()] >>
  `enters_block site.site_callee cs cs` by
    (drule_all dload_no_phi_entry >> disch_then (qspec_then `cs` mp_tac) >>
     `cs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|> = cs` by
       simp[venom_state_component_equality] >> simp[]) >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  qabbrev_tac `s' = inl_reach_clone_entry site s ops si cs` >>
  qabbrev_tac `t' = t with <|rc_inst := ti; rc_state := u|>` >>
  qabbrev_tac `w' = inl_reach_clone_entry_witness site w ops s' t'` >>
  `inl_reach_guarded vs C s'` by
    (simp[Abbr`s'`, inl_reach_clone_entry_def, inl_reach_guarded_def] >>
     irule guarded_frame_reachable_call >> metis_tac[]) >>
  `inl_at_activation vs C' w'.rw_activation` by
    (fs[inl_at_activation_def] >> simp[Abbr`w'`, Abbr`t'`, inl_reach_clone_entry_witness_def,
      inl_at_activation_def] >> irule execution_prefix_block >> simp[] >>
      qexistsl_tac [`fuel`, `t.rc_inst`, `p`, `t.rc_state`] >>
      simp[is_terminator_def]) >>
  `inl_saved_activations vs C' lo D site w.rw_sites w.rw_dyn
     w'.rw_activation s.rc_stack w.rw_occ_stack w.rw_suspended` by
    (irule inl_saved_activations_advance >> simp[Abbr`w'`, inl_reach_clone_entry_witness_def] >>
     qexistsl_tac [`w.rw_activation`, `w.rw_dyn`, `w.rw_sites`] >> gvs[]) >>
  `inl_dynamic_geometry (dyn_floor C vs) w.rw_dyn cs u` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     PURE_REWRITE_TAC [inl_dynamic_geometry_def] >>
     simp[jump_to_def] >> metis_tac[]) >>
  gvs[Abbr`w'`, Abbr`s'`, Abbr`t'`, inl_reach_aligned_def, inl_site_boundary_def,
      inl_reach_clone_entry_def, inl_reach_clone_entry_witness_def, inl_reach_active_def,
      inl_site_frame_position_def, inl_clone_pc_def, inl_saved_frame_def,
      inl_reach_shared_taint_def, inl_reach_mem_taint_def, inl_reach_frame_ghost_def,
      jump_to_def, inl_available_def, lookup_var_def,
      rewrite_push_geometry] >>
  rpt conj_tac
  >- (irule occ_frame_reachable_call >> simp[] >> metis_tac[])
  >- (qpat_assum `t.rc_state.vs_current_bb = _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      irule (SIMP_RULE (srw_ss()) [LET_THM, jump_to_def] rewrite_entry_frame) >>
      simp[] >> (conj_tac >- (qexists_tac `t.rc_inst` >> simp[])) >>
      qexists_tac `args` >> simp[])
  >- (irule occurrence_annotation_call >> simp[] >> metis_tac[]) >>
  first_assum ACCEPT_TAC
QED

Theorem rewrite_assign_post[local]:
  i.inst_opcode = ASSIGN /\ i.inst_outputs = [v] /\
  step_inst fuel C i s = OK p ==>
  ?op x. i.inst_operands = [op] /\ eval_operand op s = SOME x /\ p = update_var v x s
Proof
  strip_tac >> qpat_x_assum `step_inst _ _ _ _ = _` mp_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]
QED

Theorem rewrite_copy_view_zero[local]:
  inl_reach_copy_view 0 outs g = g
Proof
  simp[inl_reach_copy_view_def, LET_THM, inl_frame_component_equality,
       venom_state_component_equality, DRESTRICT_UNIV]
QED

Theorem rewrite_copy_view_step[local]:
  k < LENGTH outs ==>
  inl_reach_copy_view (SUC k) outs g =
  inl_reach_copy_view 1 [EL k outs] (inl_reach_copy_view k outs g)
Proof
  strip_tac >>
  `set (TAKE (SUC k) outs) = EL k outs INSERT set (TAKE k outs)` by
    (simp[TAKE_SUC] >> SET_TAC[]) >>
  simp[inl_reach_copy_view_def, LET_THM, inl_frame_component_equality,
       venom_state_component_equality, DRESTRICT_DRESTRICT] >>
  `COMPL (set (TAKE k outs)) INTER (COMPL {EL k outs}) =
   COMPL (EL k outs INSERT set (TAKE k outs))` by
    (simp[EXTENSION, IN_COMPL] >> metis_tac[]) >> simp[]
QED

Theorem rewrite_copy_R[local]:
  inl_R lo D tn sites dyn clone_ids [f;g] t /\
  g.if_var = I /\
  (!v. v IN FDOM f.if_state.vs_vars ==> f.if_var v <> out) ==>
  inl_R lo D tn sites dyn clone_ids [f;inl_reach_copy_view 1 [out] g]
    (update_var out x t with vs_inst_idx := k)
Proof
  strip_tac >> qpat_x_assum `inl_R _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_R_def, LET_THM]) >>
  `inl_vars_agree sites dyn f (update_var out x t)` by
    metis_tac[inl_vars_agree_disjoint_write] >>
  `inl_vars_agree sites dyn (inl_reach_copy_view 1 [out] g) (update_var out x t)` by
    (qpat_x_assum `inl_vars_agree _ _ g t` mp_tac >>
     simp[inl_vars_agree_def, inl_reach_copy_view_def, LET_THM, combinTheory.I_THM,
          lookup_var_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE, update_var_def] >>
     rpt strip_tac >> fs[op_taint_def, FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  fs[inl_R_def, LET_THM, inl_reach_copy_view_def, inl_frontier_def,
     inl_paid_allocas_cons, update_var_def, ld_shared_agree_def, inl_vars_agree_def, lookup_var_def,
     combinTheory.I_THM]
  >> (bossLib.gvs [])
QED

Theorem rewrite_copy_ghost[local]:
  inl_reach_frame_ghost sites dyn f G tn.t_var /\
  inl_reach_frame_ghost sites dyn g G tn.t_var /\
  g.if_var = I /\ i.inst_outputs = [out] /\
  (!v. v IN FDOM f.if_state.vs_vars ==> f.if_var v <> out) ==>
  inl_reach_frame_ghost sites dyn f (step_prov PG G i p) (step_taint i t p tn).t_var /\
  inl_reach_frame_ghost sites dyn (inl_reach_copy_view 1 [out] g)
    (step_prov PG G i p) (step_taint i t p tn).t_var
Proof
  simp[inl_reach_frame_ghost_def, inl_reach_copy_view_def, LET_THM,
       FDOM_DRESTRICT, step_prov_def, step_taint_def, op_taint_def] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >>
      `f.if_var v <> out` by metis_tac[] >>
      simp[set_prov_non_output, set_var_taint_lookup] >> metis_tac[]) >>
  simp[combinTheory.I_THM, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >> simp[set_prov_non_output, set_var_taint_lookup] >>
  metis_tac[combinTheory.I_THM]
QED

(* The pre-return source cursor does not move while the target copies a word.
   The restricted caller and the unrestricted callee remain related to the
   new target.  Keep the resulting binding as well, for the return jump. *)
Theorem inl_reach_inline_return_microstep:
  inl_reach_aligned vs C C' lo D site s first w /\
  MEM s.rc_inst.inst_opcode [RET; RETFMP] /\
  w.rw_coframes = [g] /\ s.rc_stack = cf::stk /\
  outs = cf.cf_inst.inst_outputs /\ k < LENGTH outs /\
  view = inl_reach_copy_view k outs g /\ g.if_var = I /\
  inl_reach_copy_steps C' k first t /\
  inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    [w.rw_frame; view] t.rc_state /\
  inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame t.rc_prov t.rc_taint.t_var /\
  inl_reach_frame_ghost w.rw_sites w.rw_dyn view t.rc_prov t.rc_taint.t_var /\
  inl_reach_shared_taint s.rc_taint t.rc_taint /\
  inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\
  inl_reach_active t /\ t.rc_inst.inst_opcode = ASSIGN /\
  t.rc_inst.inst_operands = [a] /\ t.rc_inst.inst_outputs = [EL k outs] /\
  (!v. v IN FDOM w.rw_frame.if_state.vs_vars ==> w.rw_frame.if_var v <> EL k outs) /\
  step_inst fuel C' t.rc_inst t.rc_state = OK p /\
  u = t with <|rc_state := (p with vs_inst_idx := SUC t.rc_state.vs_inst_idx);
               rc_inst := i;
               rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst p;
               rc_taint := step_taint t.rc_inst t.rc_state p t.rc_taint|> /\
  inl_reach_active u ==>
  inl_reach_return_copy vs C C' lo D site u s first w (SUC k) /\
  inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
    [w.rw_frame; inl_reach_copy_view (SUC k) outs g] u.rc_state /\
  inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame u.rc_prov u.rc_taint.t_var /\
  inl_reach_shared_taint s.rc_taint u.rc_taint /\
  inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint u.rc_taint /\
  FLOOKUP u.rc_state.vs_vars (EL k outs) = eval_operand a t.rc_state
Proof
  strip_tac >>
  `inl_reach_copy_steps C' (SUC k) first u` by
    (simp[inl_reach_copy_steps_def] >> qexistsl [`t`,`fuel`,`p`] >> gvs[]) >>
  `inl_reach_copy_view (SUC k) outs g = inl_reach_copy_view 1 [EL k outs] view` by
    metis_tac[rewrite_copy_view_step] >>
  `view.if_var = I` by fs[inl_reach_copy_view_def, LET_THM] >>
  `?x. eval_operand a t.rc_state = SOME x /\ p = update_var (EL k outs) x t.rc_state` by
    (drule_all rewrite_assign_post >> strip_tac >> gvs[] >> metis_tac[]) >>
  `inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
       [w.rw_frame;inl_reach_copy_view (SUC k) outs g] u.rc_state` by
    (simp[] >> qpat_assum `u = _` (SUBST1_TAC) >> simp[] >>
     irule rewrite_copy_R >> gvs[]) >>
  `inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame u.rc_prov u.rc_taint.t_var /\
   inl_reach_frame_ghost w.rw_sites w.rw_dyn (inl_reach_copy_view (SUC k) outs g)
     u.rc_prov u.rc_taint.t_var` by
    (drule_all rewrite_copy_ghost >> simp[]) >>
  `inl_scalar_opcode t.rc_inst.inst_opcode` by simp[inl_scalar_opcode_def] >>
  `step_inst_base t.rc_inst t.rc_state = OK p` by metis_tac[inl_scalar_base] >>
  drule_all inl_scalar_taint_fields >> disch_then (qspec_then `t.rc_taint` strip_assume_tac) >>
  `inl_vars_agree w.rw_sites w.rw_dyn (inl_reach_copy_view (SUC k) outs g) u.rc_state` by
    (qpat_x_assum `inl_R _ _ _ _ _ _ _ u.rc_state` mp_tac >> simp[inl_R_def, LET_THM]) >>
  rpt conj_tac
  >- gvs[inl_reach_return_copy_def]
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- gvs[inl_reach_shared_taint_def]
  >- (gvs[inl_reach_mem_taint_def] >> conj_tac >> first_assum ACCEPT_TAC)
  >> gvs[update_var_def, FLOOKUP_UPDATE]
QED

(* The decoded argument is evaluated in the target, but the source takes its
   value from the call setup. The general nonterminator bridge then applies. *)
Theorem rewrite_param_advance[local]:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes <> [] /\
  wf_function s.rc_fn /\
  s.rc_inst.inst_operands = [Lit idx] /\ s.rc_inst.inst_outputs = [v] /\
  t.rc_inst.inst_opcode = ASSIGN /\ t.rc_inst.inst_operands = [a] /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  (s.rc_inst.inst_opcode = PARAM /\ w2n idx < LENGTH s.rc_state.vs_params /\
    x = EL (w2n idx) s.rc_state.vs_params \/
   s.rc_inst.inst_opcode = RETPC_PARAM /\ x = s.rc_state.vs_return_pc_token /\
    retpc_var s.rc_fn v /\ a = Lit 0w) /\
  (~retpc_var s.rc_fn v ==>
    inl_value_agree w.rw_sites w.rw_dyn
       (if w2n idx < LENGTH w.rw_occ_params then EL (w2n idx) w.rw_occ_params else NONE)
       (if w2n idx < LENGTH s.rc_params then EL (w2n idx) s.rc_params else NONE) {} x y) /\
  (!sp. inl_reach_prov w.rw_sites w.rw_dyn
         (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
         (out_prov s.rc_params s.rc_prov s.rc_inst sp) (op_prov t.rc_prov a)) /\
  op_taint t.rc_taint a = {} /\ eval_operand a t.rc_state = SOME y /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  tp.vs_requests = t.rc_state.vs_requests /\
  ?sp si w'. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (inl_reach_scalar_advance s si sp) (inl_reach_scalar_advance t ti tp) w'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `?sp. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
     inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
       w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp) /\
     out_taint s.rc_taint s.rc_inst s.rc_state = {}` by
    (qpat_assum `w.rw_frame.if_state = s.rc_state` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     irule rewrite_param_effect >> simp[] >>
     qexistsl_tac [`C'`,`a`,`fuel`,`t.rc_inst`,`t.rc_state`,`x`,`y`] >>
     gvs[]) >>
  `sp = update_var v x s.rc_state /\ tp = update_var (w.rw_frame.if_var v) y t.rc_state` by
    (`t.rc_inst.inst_outputs = [w.rw_frame.if_var v]` by fs[inl_effect_outputs_def] >>
     qpat_x_assum `step_inst 0 C s.rc_inst s.rc_state = OK sp` mp_tac >>
     qpat_x_assum `step_inst _ C' t.rc_inst t.rc_state = OK tp` mp_tac >>
     qpat_x_assum `s.rc_inst.inst_opcode = PARAM /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def]) >>
  conj_tac >- simp[update_var_def] >>
  `?si. active_inst s.rc_fn si (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (irule fmpStageRunnerFactsTheory.fmp_active_next >>
     simp[update_var_def] >> qexists_tac `s.rc_inst` >>
     fs[inl_reach_active_def, is_terminator_def]) >>
  `sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp /\
   FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
   FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs` by
    (`t.rc_inst.inst_outputs = [w.rw_frame.if_var v]` by fs[inl_effect_outputs_def] >>
     simp[update_var_def, EXTENSION] >> metis_tac[]) >>
  qpat_x_assum `sp = update_var _ _ _` kall_tac >>
  qpat_x_assum `tp = update_var _ _ _` kall_tac >>
  qexistsl_tac [`sp`, `si`] >> simp[] >>
  irule scalar_advance_aligned >>
  `inl_scalar_opcode s.rc_inst.inst_opcode /\ inl_scalar_opcode t.rc_inst.inst_opcode` by
    fs[inl_scalar_opcode_def] >>
  `step_inst_base s.rc_inst s.rc_state = OK sp /\
   step_inst_base t.rc_inst t.rc_state = OK tp` by
    (qpat_x_assum `step_inst 0 C s.rc_inst s.rc_state = OK sp` mp_tac >>
     qpat_x_assum `step_inst _ C' t.rc_inst t.rc_state = OK tp` mp_tac >>
     qpat_x_assum `s.rc_inst.inst_opcode = PARAM /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     simp[step_inst_non_invoke]) >>
  `(step_taint s.rc_inst s.rc_state sp s.rc_taint).t_mem = s.rc_taint.t_mem /\
   (step_taint s.rc_inst s.rc_state sp s.rc_taint).t_stor = s.rc_taint.t_stor /\
   (step_taint s.rc_inst s.rc_state sp s.rc_taint).t_trans = s.rc_taint.t_trans /\
   (step_taint s.rc_inst s.rc_state sp s.rc_taint).t_imm = s.rc_taint.t_imm` by
    (irule inl_scalar_taint_fields >> simp[]) >>
  `(step_taint t.rc_inst t.rc_state tp t.rc_taint).t_mem = t.rc_taint.t_mem /\
   (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_stor = t.rc_taint.t_stor /\
   (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_trans = t.rc_taint.t_trans /\
   (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_imm = t.rc_taint.t_imm` by
    (irule inl_scalar_taint_fields >> simp[]) >>
  `out_prov t.rc_params t.rc_prov t.rc_inst tp = op_prov t.rc_prov a` by
    (simp[out_prov_def, first_prov_def] >> Cases_on `op_prov t.rc_prov a` >> simp[]) >>
  `out_taint t.rc_taint t.rc_inst t.rc_state = {}` by fs[out_taint_def, op_taint_def, eval_operand_def] >>
  qpat_x_assum `s.rc_inst.inst_opcode = PARAM /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
  fs[inliner_allocation_fits_def, is_terminator_def, inl_reach_shared_taint_def] >>
  rpt conj_tac >>
  FIRST [qexists_tac `fuel` >> simp[] >> NO_TAC,
         qexists_tac `w` >> simp[] >>
         qpat_x_assum `inl_reach_mem_taint lo _ _ s.rc_taint t.rc_taint` mp_tac >>
         pure_rewrite_tac[inl_reach_mem_taint_def] >>
         simp[] >> disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
         rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC]
QED

Theorem inl_reach_inline_param:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes <> [] /\
  MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  t.rc_inst.inst_opcode = ASSIGN /\ tp.vs_requests = t.rc_state.vs_requests /\
  ?sp si w'. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (inl_reach_scalar_advance s si sp) (inl_reach_scalar_advance t ti tp) w'
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_site_fresh C ist /\ EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY` by
    fs[inliner_guarded_site_inv_def, inliner_shape_ok_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `INJ w.rw_frame.if_var UNIV UNIV /\
   (!g u v. MEM g w.rw_coframes /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> w.rw_frame.if_var v)` by
    (fs[inl_reach_aligned_def] >> drule_all inl_fit_distinct_local_names >> simp[]) >>
  `?g. w.rw_coframes = [g]` by
    (Cases_on `w.rw_coframes` >> fs[inl_reach_aligned_def, inl_site_boundary_def,
                                  inl_site_frame_position_def]) >>
  `wf_function site.site_callee /\ MEM site.site_caller (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `?cf stk ofr U. s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\ inl_saved_frame g cf ofr` by
    fs[inl_reach_aligned_def] >>
  `inl_reach_call_origin C (cf::stk) (ofr::U) s.rc_fn s.rc_state.vs_params
       s.rc_params w.rw_occ_params` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def] >> drule inl_reach_occ_call_origin >> simp[]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_call_origin_def]) >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index /\ s.rc_fn = site.site_callee /\
   t.rc_fn = site.site_target /\ inl_clone_pc site.site_prefix s.rc_state t.rc_state /\
   g.if_var = I /\ w.rw_frame.if_var = STRCAT site.site_prefix /\
   active_inst s.rc_fn s.rc_inst s.rc_state /\ active_inst t.rc_fn t.rc_inst t.rc_state /\
   inl_vars_agree w.rw_sites w.rw_dyn g t.rc_state /\
   inl_reach_frame_ghost w.rw_sites w.rw_dyn g t.rc_prov t.rc_taint.t_var` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def,
        inl_saved_frame_def, inl_R_def, LET_THM, inl_reach_active_def] >> gvs[]) >>
  `?ops0 v. cf.cf_inst.inst_opcode = INVOKE /\
     cf.cf_inst.inst_operands = Label site.site_callee.fn_name::ops0 /\
     s.rc_state.vs_inst_idx < dimword (:256) /\
     s.rc_inst.inst_operands = [Lit (n2w s.rc_state.vs_inst_idx)] /\ s.rc_inst.inst_outputs = [v] /\
     (s.rc_inst.inst_opcode = PARAM ==> s.rc_state.vs_inst_idx < LENGTH ops0) /\
     (s.rc_inst.inst_opcode = RETPC_PARAM ==> s.rc_state.vs_inst_idx = LENGTH ops0 /\ retpc_var site.site_callee v) /\
     t.rc_inst.inst_opcode = ASSIGN /\
     t.rc_inst.inst_operands = [EL s.rc_state.vs_inst_idx (ops0 ++ [Lit 0w])] /\
     t.rc_inst.inst_outputs = [STRCAT site.site_prefix v]` by
    (irule inl_reach_param_layout_fetch >> simp[] >>
     rpt conj_tac >> FIRST [qexists_tac `cf.cf_state` >> fs[] >> NO_TAC,
                            qexists_tac `t.rc_state` >> fs[] >> NO_TAC,
                            qexistsl_tac [`C`,`C'`,`D`,`id`,`ist`,`ist'`,`vs`] >> simp[] >> NO_TAC,
                            metis_tac[]]) >>
  `ops0 = ops` by fs[decode_invoke_def] >>
  `inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst` by
    fs[inl_effect_outputs_def] >>
  conj_tac >- simp[] >>
  qabbrev_tac `k = s.rc_state.vs_inst_idx` >>
  `w2n (n2w k : 256 word) = k` by simp[LESS_MOD] >>
  qpat_x_assum `MEM s.rc_inst.inst_opcode _` mp_tac >> simp[] >> strip_tac
  >- (`k < LENGTH ops` by fs[] >>
      `t.rc_inst.inst_operands = [EL k ops]` by fs[EL_APPEND1] >>
      `k < LENGTH s.rc_state.vs_params` by
        (drule tupleLoadPropsTheory.eval_operands_length >> simp[]) >>
      `eval_operand (EL k ops) cf.cf_state = SOME (EL k s.rc_state.vs_params)` by
        (irule tupleLoadPropsTheory.eval_operands_index >> simp[]) >>
      `guarded_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
           s.rc_fn s.rc_inst s.rc_state` by fs[inl_reach_aligned_def, inl_reach_guarded_def] >>
      `~stackPlanTypes$is_label_operand (EL k ops) /\
       (!u. EL k ops = Var u ==> ~retpc_var cf.cf_fn u) /\
       op_taint (entry_taint with t_var := cf.cf_tvar) (EL k ops) = {}` by
        (irule inl_reach_call_arg_clean >> simp[EL_MEM] >>
         qexistsl_tac [`C`,`D`,`s.rc_prov`,`s.rc_params`,`s.rc_fn`,`s.rc_inst`,`ist`,`lo`,
                       `s.rc_state`,`stk`,`s.rc_taint`,`vs`] >> simp[]) >>
      `?y. eval_operand (EL k ops) t.rc_state = SOME y /\
           inl_value_agree w.rw_sites w.rw_dyn
             (op_prov ofr.of_prov (EL k ops)) (op_prov cf.cf_prov (EL k ops)) {} (EL k s.rc_state.vs_params) y /\
           inl_reach_prov w.rw_sites w.rw_dyn (op_prov ofr.of_prov (EL k ops))
             (op_prov cf.cf_prov (EL k ops)) (op_prov t.rc_prov (EL k ops)) /\
           op_taint t.rc_taint (EL k ops) = {}` by
        (qpat_assum `inl_saved_frame g cf ofr` (strip_assume_tac o REWRITE_RULE[inl_saved_frame_def]) >>
         qpat_assum `g.if_occ = ofr.of_prov` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
         qpat_assum `g.if_prov = cf.cf_prov` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
         irule inl_reach_param_operand >> simp[] >>
         rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE metis_tac[])) >>
      irule rewrite_param_advance >> simp[occurrence_out_def, out_prov_def, EL_MAP] >>
      conj_tac >- (qexists_tac `fuel` >> simp[]) >>
      qexists_tac `w` >> simp[EL_MAP]) >>
  `k = LENGTH ops /\ retpc_var s.rc_fn v` by fs[] >>
  `t.rc_inst.inst_operands = [Lit 0w]` by fs[EL_APPEND_EQN] >>
  irule rewrite_param_advance >> simp[occurrence_out_def, out_prov_def, op_prov_def,
                                     op_taint_def, eval_operand_def, inl_reach_prov_def] >>
  conj_tac >- (qexists_tac `fuel` >> simp[]) >>
  qexists_tac `w` >> simp[]
QED

(* Decode the actual clone argument independently of the post-state packing. *)
Theorem rewrite_param_operands[local]:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes <> [] /\
  MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM] ==>
  t.rc_inst.inst_opcode = ASSIGN /\ wf_function s.rc_fn /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  ?idx v a x y.
    s.rc_inst.inst_operands = [Lit idx] /\ s.rc_inst.inst_outputs = [v] /\
    t.rc_inst.inst_operands = [a] /\
    (s.rc_inst.inst_opcode = PARAM /\ w2n idx < LENGTH s.rc_state.vs_params /\
      x = EL (w2n idx) s.rc_state.vs_params \/
     s.rc_inst.inst_opcode = RETPC_PARAM /\ x = s.rc_state.vs_return_pc_token /\
      retpc_var s.rc_fn v /\ a = Lit 0w) /\
    (~retpc_var s.rc_fn v ==>
      inl_value_agree w.rw_sites w.rw_dyn
        (if w2n idx < LENGTH w.rw_occ_params then EL (w2n idx) w.rw_occ_params else NONE)
        (if w2n idx < LENGTH s.rc_params then EL (w2n idx) s.rc_params else NONE) {} x y) /\
    (!sp. inl_reach_prov w.rw_sites w.rw_dyn
      (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
      (out_prov s.rc_params s.rc_prov s.rc_inst sp) (op_prov t.rc_prov a)) /\
    op_taint t.rc_taint a = {} /\ eval_operand a t.rc_state = SOME y
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `inliner_site_fresh C ist /\ EVERY wf_function C.ctx_functions /\ vs.vs_vars = FEMPTY` by
    fs[inliner_guarded_site_inv_def, inliner_shape_ok_def, o1_run_state_ok_def, o1_initial_state_ok_def] >>
  `INJ w.rw_frame.if_var UNIV UNIV /\
   (!g u v. MEM g w.rw_coframes /\ u IN FDOM g.if_state.vs_vars ==> g.if_var u <> w.rw_frame.if_var v)` by
    (fs[inl_reach_aligned_def] >> drule_all inl_fit_distinct_local_names >> simp[]) >>
  `?g. w.rw_coframes = [g]` by
    (Cases_on `w.rw_coframes` >> fs[inl_reach_aligned_def, inl_site_boundary_def,
                                  inl_site_frame_position_def]) >>
  `wf_function site.site_callee /\ MEM site.site_caller (reachable_ctx C).ctx_functions` by
    fs[inl_site_layout_def, LET_THM] >>
  `?cf stk ofr U. s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\ inl_saved_frame g cf ofr` by
    fs[inl_reach_aligned_def] >>
  `inl_reach_call_origin C (cf::stk) (ofr::U) s.rc_fn s.rc_state.vs_params
       s.rc_params w.rw_occ_params` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def] >> drule inl_reach_occ_call_origin >> simp[]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_reach_call_origin_def]) >>
  `cf.cf_fn = site.site_caller /\ cf.cf_state.vs_current_bb = site.site_block.bb_label /\
   cf.cf_state.vs_inst_idx = site.site_index /\ s.rc_fn = site.site_callee /\
   t.rc_fn = site.site_target /\ inl_clone_pc site.site_prefix s.rc_state t.rc_state /\
   g.if_var = I /\ w.rw_frame.if_var = STRCAT site.site_prefix /\
   active_inst s.rc_fn s.rc_inst s.rc_state /\ active_inst t.rc_fn t.rc_inst t.rc_state /\
   inl_vars_agree w.rw_sites w.rw_dyn g t.rc_state /\
   inl_reach_frame_ghost w.rw_sites w.rw_dyn g t.rc_prov t.rc_taint.t_var` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def,
        inl_saved_frame_def, inl_R_def, LET_THM, inl_reach_active_def] >> gvs[]) >>
  `?ops0 v. cf.cf_inst.inst_opcode = INVOKE /\
     cf.cf_inst.inst_operands = Label site.site_callee.fn_name::ops0 /\
     s.rc_state.vs_inst_idx < dimword (:256) /\
     s.rc_inst.inst_operands = [Lit (n2w s.rc_state.vs_inst_idx)] /\ s.rc_inst.inst_outputs = [v] /\
     (s.rc_inst.inst_opcode = PARAM ==> s.rc_state.vs_inst_idx < LENGTH ops0) /\
     (s.rc_inst.inst_opcode = RETPC_PARAM ==> s.rc_state.vs_inst_idx = LENGTH ops0 /\ retpc_var site.site_callee v) /\
     t.rc_inst.inst_opcode = ASSIGN /\
     t.rc_inst.inst_operands = [EL s.rc_state.vs_inst_idx (ops0 ++ [Lit 0w])] /\
     t.rc_inst.inst_outputs = [STRCAT site.site_prefix v]` by
    (irule inl_reach_param_layout_fetch >> simp[] >>
     rpt conj_tac >> FIRST [qexists_tac `cf.cf_state` >> fs[] >> NO_TAC,
                            qexists_tac `t.rc_state` >> fs[] >> NO_TAC,
                            qexistsl_tac [`C`,`C'`,`D`,`id`,`ist`,`ist'`,`vs`] >> simp[] >> NO_TAC,
                            metis_tac[]]) >>
  `ops0 = ops` by fs[decode_invoke_def] >>
  `inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst` by
    fs[inl_effect_outputs_def] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  qabbrev_tac `k = s.rc_state.vs_inst_idx` >>
  `w2n (n2w k : 256 word) = k` by simp[LESS_MOD] >>
  qpat_x_assum `MEM s.rc_inst.inst_opcode _`
    (strip_assume_tac o SIMP_RULE bool_ss [MEM])
  >- (`k < LENGTH ops` by fs[] >>
      `t.rc_inst.inst_operands = [EL k ops]` by fs[EL_APPEND1] >>
      `k < LENGTH s.rc_state.vs_params` by
        (drule tupleLoadPropsTheory.eval_operands_length >> simp[]) >>
      `eval_operand (EL k ops) cf.cf_state = SOME (EL k s.rc_state.vs_params)` by
        (irule tupleLoadPropsTheory.eval_operands_index >> simp[]) >>
      `guarded_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
           s.rc_fn s.rc_inst s.rc_state` by fs[inl_reach_aligned_def, inl_reach_guarded_def] >>
      `~stackPlanTypes$is_label_operand (EL k ops) /\
       (!u. EL k ops = Var u ==> ~retpc_var cf.cf_fn u) /\
       op_taint (entry_taint with t_var := cf.cf_tvar) (EL k ops) = {}` by
        (irule inl_reach_call_arg_clean >> simp[EL_MEM] >>
         qexistsl_tac [`C`,`D`,`s.rc_prov`,`s.rc_params`,`s.rc_fn`,`s.rc_inst`,`ist`,`lo`,
                       `s.rc_state`,`stk`,`s.rc_taint`,`vs`] >> simp[]) >>
      `?y. eval_operand (EL k ops) t.rc_state = SOME y /\
           inl_value_agree w.rw_sites w.rw_dyn
             (op_prov ofr.of_prov (EL k ops)) (op_prov cf.cf_prov (EL k ops)) {} (EL k s.rc_state.vs_params) y /\
           inl_reach_prov w.rw_sites w.rw_dyn (op_prov ofr.of_prov (EL k ops))
             (op_prov cf.cf_prov (EL k ops)) (op_prov t.rc_prov (EL k ops)) /\
           op_taint t.rc_taint (EL k ops) = {}` by
        (qpat_assum `inl_saved_frame g cf ofr` (strip_assume_tac o REWRITE_RULE[inl_saved_frame_def]) >>
         qpat_assum `g.if_occ = ofr.of_prov` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
         qpat_assum `g.if_prov = cf.cf_prov` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
         irule inl_reach_param_operand >> simp[] >>
         rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE metis_tac[])) >>
      qexistsl_tac [`n2w k`, `v`, `EL k ops`, `EL k s.rc_state.vs_params`, `y`] >>
      simp[occurrence_out_def, out_prov_def, EL_MAP]) >>
  `k = LENGTH ops /\ retpc_var s.rc_fn v` by fs[] >>
  `t.rc_inst.inst_operands = [Lit 0w]` by fs[EL_APPEND_EQN] >>
  qexistsl_tac [`n2w k`, `v`, `Lit 0w`, `s.rc_state.vs_return_pc_token`, `0w`] >>
  simp[occurrence_out_def, out_prov_def, op_prov_def,
       op_taint_def, eval_operand_def, inl_reach_prov_def]
QED

(* Select the source update and next fetch paired with the given target
   update and fetch. These are the semantic inputs to scalar_advance_post. *)
Theorem inl_reach_inline_param_post:
  inl_site_layout C C' id ist ist' site /\ o1_run_state_ok vs /\
  inliner_guarded_site_inv D C vs ist /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes <> [] /\
  MEM s.rc_inst.inst_opcode [PARAM;RETPC_PARAM] /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn ti (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  t.rc_inst.inst_opcode = ASSIGN /\ tp.vs_requests = t.rc_state.vs_requests /\
  ?sp si. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    ~is_terminator s.rc_inst.inst_opcode /\ ~is_terminator t.rc_inst.inst_opcode /\
    s.rc_inst.inst_opcode <> INVOKE /\ t.rc_inst.inst_opcode <> INVOKE /\
    s.rc_inst.inst_opcode <> ALLOCA /\ s.rc_inst.inst_opcode <> DALLOCA /\
    inliner_allocation_fits vs C s.rc_inst s.rc_state /\
    (s.rc_inst.inst_opcode = ADD \/ s.rc_inst.inst_opcode = SUB ==>
      !a b. s.rc_inst.inst_operands = [a;b] ==>
             op_prov s.rc_prov a = NONE \/ op_prov s.rc_prov b = NONE) /\
    active_inst s.rc_fn si (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx) /\
    sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp /\
    (s.rc_inst.inst_outputs = [] \/ ?v. s.rc_inst.inst_outputs = [v]) /\
    inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
    FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
    FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs /\
    inl_reach_prov w.rw_sites w.rw_dyn
      (occurrence_out w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
      (out_prov s.rc_params s.rc_prov s.rc_inst sp)
      (out_prov t.rc_params t.rc_prov t.rc_inst tp) /\
    out_taint t.rc_taint t.rc_inst t.rc_state SUBSET out_taint s.rc_taint s.rc_inst s.rc_state /\
    inl_reach_shared_taint (step_taint s.rc_inst s.rc_state sp s.rc_taint)
      (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
    inl_reach_mem_taint lo w.rw_sites w.rw_dyn (step_taint s.rc_inst s.rc_state sp s.rc_taint)
      (step_taint t.rc_inst t.rc_state tp t.rc_taint) /\
    inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
      w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all rewrite_param_operands >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?idx v a x y. _`
    (qx_choose_then `idx` (qx_choose_then `v` (qx_choose_then `a`
      (qx_choose_then `x` (qx_choose_then `y`
        (fn th => MAP_EVERY assume_tac (CONJUNCTS th))))))) >>
  qpat_assum `inl_reach_aligned _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE[inl_reach_aligned_def, inl_site_boundary_def]) >>
  `?sp. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
     inl_effect_result lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site)
       w.rw_frame w.rw_coframes w.rw_occ_params s.rc_params s.rc_inst (OK sp) (OK tp) /\
     out_taint s.rc_taint s.rc_inst s.rc_state = {}` by
    (qpat_assum `w.rw_frame.if_state = s.rc_state` (fn th => PURE_ONCE_REWRITE_TAC[GSYM th]) >>
     irule rewrite_param_effect >> simp[] >>
     qexistsl_tac [`C'`,`a`,`fuel`,`t.rc_inst`,`t.rc_state`,`x`,`y`] >>
     gvs[]) >>
  `sp = update_var v x s.rc_state /\ tp = update_var (w.rw_frame.if_var v) y t.rc_state` by
    (`t.rc_inst.inst_outputs = [w.rw_frame.if_var v]` by fs[inl_effect_outputs_def] >>
     qpat_x_assum `step_inst 0 C s.rc_inst s.rc_state = OK sp` mp_tac >>
     qpat_x_assum `step_inst _ C' t.rc_inst t.rc_state = OK tp` mp_tac >>
     qpat_x_assum `s.rc_inst.inst_opcode = PARAM /\ _ \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def]) >>
  conj_tac >- simp[] >>
  conj_tac >- simp[update_var_def] >>
  `?si. active_inst s.rc_fn si (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (irule fmpStageRunnerFactsTheory.fmp_active_next >>
     simp[update_var_def] >> qexists_tac `s.rc_inst` >>
     fs[inl_reach_active_def, is_terminator_def]) >>
  `sp.vs_fmp = s.rc_state.vs_fmp /\ tp.vs_fmp = t.rc_state.vs_fmp /\
   FDOM sp.vs_vars = FDOM s.rc_state.vs_vars UNION set s.rc_inst.inst_outputs /\
   FDOM tp.vs_vars = FDOM t.rc_state.vs_vars UNION set t.rc_inst.inst_outputs` by
    (`t.rc_inst.inst_outputs = [w.rw_frame.if_var v]` by fs[inl_effect_outputs_def] >>
     simp[update_var_def, EXTENSION] >> metis_tac[]) >>
  qpat_x_assum `sp = update_var _ _ _` kall_tac >>
  qpat_x_assum `tp = update_var _ _ _` kall_tac >>
  `inl_scalar_opcode s.rc_inst.inst_opcode /\ inl_scalar_opcode t.rc_inst.inst_opcode` by
    fs[inl_scalar_opcode_def] >>
  `step_inst_base s.rc_inst s.rc_state = OK sp /\
   step_inst_base t.rc_inst t.rc_state = OK tp` by
    (qpat_x_assum `MEM s.rc_inst.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     fs[step_inst_non_invoke]) >>
  `(step_taint s.rc_inst s.rc_state sp s.rc_taint).t_mem = s.rc_taint.t_mem /\
   (step_taint s.rc_inst s.rc_state sp s.rc_taint).t_stor = s.rc_taint.t_stor /\
   (step_taint s.rc_inst s.rc_state sp s.rc_taint).t_trans = s.rc_taint.t_trans /\
   (step_taint s.rc_inst s.rc_state sp s.rc_taint).t_imm = s.rc_taint.t_imm` by
    (irule inl_scalar_taint_fields >> simp[]) >>
  `(step_taint t.rc_inst t.rc_state tp t.rc_taint).t_mem = t.rc_taint.t_mem /\
   (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_stor = t.rc_taint.t_stor /\
   (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_trans = t.rc_taint.t_trans /\
   (step_taint t.rc_inst t.rc_state tp t.rc_taint).t_imm = t.rc_taint.t_imm` by
    (irule inl_scalar_taint_fields >> simp[]) >>
  `out_prov t.rc_params t.rc_prov t.rc_inst tp = op_prov t.rc_prov a` by
    (simp[out_prov_def, first_prov_def] >> Cases_on `op_prov t.rc_prov a` >> simp[]) >>
  `out_taint t.rc_taint t.rc_inst t.rc_state = {}` by fs[out_taint_def, op_taint_def, eval_operand_def] >>
  qexistsl_tac [`sp`, `si`] >>
  qpat_x_assum `MEM s.rc_inst.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
  fs[inliner_allocation_fits_def, is_terminator_def, inl_reach_shared_taint_def, inl_reach_mem_taint_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem inl_reach_return_copy_clean:
  !k first t.
    inl_reach_copy_steps C k first t /\
    lookup_block first.rc_state.vs_current_bb first.rc_fn.fn_blocks = SOME bb /\
    ALL_DISTINCT (fn_labels first.rc_fn) /\ ~first.rc_state.vs_halted /\
    MEM i.inst_opcode [RET;RETFMP] /\ i.inst_operands = ops ++ [pc] /\
    EVERY (\a. ~is_label_op a) ops /\ LENGTH ops = LENGTH outs /\ k <= LENGTH outs /\
    MAP inline_inst_fields (DROP first.rc_state.vs_inst_idx bb.bb_instructions) =
      MAP inline_inst_fields (FST (rewrite_inline_inst args outs r i n)) /\
    (!a. MEM a ops ==> op_prov first.rc_prov a = NONE /\ op_taint first.rc_taint a = {}) /\
    (!v. MEM (Var v) ops ==> ~MEM v outs) ==>
    t.rc_prov = DRESTRICT first.rc_prov (COMPL (set (TAKE k outs))) /\
    (!v. op_taint t.rc_taint (Var v) =
       if MEM v (TAKE k outs) then {} else op_taint first.rc_taint (Var v)) /\
    t.rc_taint.t_mem = first.rc_taint.t_mem /\ t.rc_taint.t_stor = first.rc_taint.t_stor /\
    t.rc_taint.t_trans = first.rc_taint.t_trans /\ t.rc_taint.t_imm = first.rc_taint.t_imm /\
    t.rc_stack = first.rc_stack /\ t.rc_params = first.rc_params
Proof
  Induct >> simp[inl_reach_copy_steps_def, DRESTRICT_UNIV] >> rpt gen_tac >>
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qpat_x_assum `?p fuel post. _` (qx_choose_then `p` (qx_choose_then `fuel` (qx_choose_then `post`
    (fn th => MAP_EVERY assume_tac (CONJUNCTS th))))) >>
  `k < LENGTH outs` by decide_tac >>
  `k <= LENGTH outs` by decide_tac >>
  first_x_assum (qspecl_then [`first`,`p`] mp_tac) >>
  impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `p.rc_fn = first.rc_fn /\ p.rc_state.vs_current_bb = first.rc_state.vs_current_bb /\
   p.rc_state.vs_inst_idx = first.rc_state.vs_inst_idx + k` by
    (drule_all inl_reach_return_copy_exec >> metis_tac[]) >>
  `get_instruction bb (first.rc_state.vs_inst_idx + k) = SOME p.rc_inst` by
    (`active_inst p.rc_fn p.rc_inst p.rc_state` by fs[inl_reach_active_def] >>
     `ALL_DISTINCT (fn_labels p.rc_fn)` by metis_tac[] >>
     drule_all active_inst_block_lookup >> strip_tac >>
     `lookup_block p.rc_state.vs_current_bb p.rc_fn.fn_blocks = SOME bb` by metis_tac[] >>
     metis_tac[optionTheory.SOME_11]) >>
  `p.rc_inst.inst_operands = [EL k ops] /\ p.rc_inst.inst_outputs = [EL k outs]` by
    (`k <= LENGTH ops` by decide_tac >>
     `MEM i.inst_opcode [RET;RETFMP]` by simp[] >>
     drule_all inl_reach_return_suffix_fetch >> simp[]) >>
  `MEM (EL k ops) ops` by metis_tac[EL_MEM] >>
  `op_prov p.rc_prov (EL k ops) = NONE /\ op_taint p.rc_taint (EL k ops) = {}` by
    (Cases_on `EL k ops` >> fs[op_prov_def, op_taint_def, FLOOKUP_DRESTRICT] >>
     rename1 `MEM (Var v) ops` >>
     `~MEM v (TAKE k outs)` by metis_tac[MEM_TAKE] >>
     gvs[] >> first_x_assum (qspec_then `Var v` mp_tac) >> simp[]) >>
  `out_prov p.rc_params p.rc_prov p.rc_inst post = NONE /\
   out_taint p.rc_taint p.rc_inst p.rc_state = {}` by
    (qpat_x_assum `p.rc_prov = DRESTRICT _ _` kall_tac >>
     Cases_on `eval_operand (EL k ops) p.rc_state` >>
     simp[out_prov_def, first_prov_def, out_taint_def]) >>
  `inl_scalar_opcode p.rc_inst.inst_opcode` by simp[inl_scalar_opcode_def] >>
  `step_inst_base p.rc_inst p.rc_state = OK post` by
    metis_tac[inl_scalar_base] >>
  drule_all inl_scalar_taint_fields >> disch_then (qspec_then `p.rc_taint` strip_assume_tac) >>
  `TAKE (SUC k) outs = TAKE k outs ++ [EL k outs]` by (simp [TAKE_SUC]) >>
  `step_prov p.rc_params p.rc_prov p.rc_inst post =
   DRESTRICT p.rc_prov (COMPL {EL k outs})` by
    (qpat_x_assum `p.rc_prov = DRESTRICT _ _` kall_tac >>
     qpat_x_assum `p.rc_params = _` kall_tac >> simp[step_prov_def, set_prov_def]) >>
  simp[] >> conj_tac >-
    simp[DRESTRICT_DRESTRICT, COMPL_UNION] >>
  gen_tac >>
  qpat_x_assum `!v. op_taint p.rc_taint (Var v) = _` (qspec_then `v` mp_tac) >>
  Cases_on `v = EL k outs` >>
  simp[step_taint_def, op_taint_def, set_var_taint_def, FLOOKUP_UPDATE]
QED

Theorem inl_reach_return_jump_target:
  inl_site_layout C C' id ist ist' site /\ inl_at_activation vs C' a /\
  a.ia_fn = site.site_target /\ a.ia_state = first.rc_state /\
  first.rc_fn = site.site_target /\ t.rc_fn = first.rc_fn /\
  get_instruction site.site_block (SUC site.site_index) = SOME next /\
  lookup_block first.rc_state.vs_current_bb first.rc_fn.fn_blocks = SOME bb /\
  ALL_DISTINCT (fn_labels first.rc_fn) /\ ~first.rc_state.vs_halted /\
  inl_reach_copy_steps C' k first t /\ inl_reach_active t /\
  t.rc_inst.inst_opcode = JMP /\ step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  exec_block fuel C' bb first.rc_state = OK (jump_to site.site_return p) /\
  enters_block t.rc_fn raw post /\ active_inst t.rc_fn ti post ==>
  raw = jump_to site.site_return p /\ post = raw /\ ti = next /\
  inl_at_activation vs C' (a with <|ia_inst := ti; ia_state := post|>) /\
  entry_prov t.rc_fn raw t.rc_prov = t.rc_prov /\
  entry_taint_vars t.rc_fn raw t.rc_taint = t.rc_taint
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `raw = jump_to site.site_return p` by metis_tac[inl_reach_return_copy_jump] >>
  `t.rc_fn = site.site_target` by metis_tac[] >>
  `enters_block site.site_target (jump_to site.site_return p) post` by metis_tac[] >>
  `lookup_block a.ia_state.vs_current_bb site.site_target.fn_blocks = SOME bb` by metis_tac[] >>
  `exec_block fuel C' bb a.ia_state = OK (jump_to site.site_return p)` by metis_tac[] >>
  `post = jump_to site.site_return p /\
   entry_prov site.site_target raw t.rc_prov = t.rc_prov /\
   entry_taint_vars site.site_target raw t.rc_taint = t.rc_taint` by
    (drule_all inl_reach_return_enter_zero >> simp[]) >>
  `inl_at_activation vs C' (a with <|ia_inst := next; ia_state := post|>)` by
    (drule_all inl_replay_clone_continuation >> simp[]) >>
  `active_inst site.site_target next post` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `ti = next` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  gvs[]
QED

Theorem inl_reach_return_jump_prefix:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s first w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk /\ MEM s.rc_inst.inst_opcode [RET;RETFMP] /\
  inl_reach_copy_steps C' k first t /\ k <= LENGTH cf.cf_inst.inst_outputs /\
  inl_reach_active t /\ t.rc_inst.inst_opcode = JMP ==>
  t.rc_inst.inst_operands = [Label site.site_return] /\ t.rc_inst.inst_outputs = [] /\
  k = LENGTH cf.cf_inst.inst_outputs /\
  t.rc_prov = DRESTRICT first.rc_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
  (!v. op_taint t.rc_taint (Var v) =
       if MEM v cf.cf_inst.inst_outputs then {} else op_taint first.rc_taint (Var v)) /\
  t.rc_taint.t_mem = first.rc_taint.t_mem /\ t.rc_taint.t_stor = first.rc_taint.t_stor /\
  t.rc_taint.t_trans = first.rc_taint.t_trans /\ t.rc_taint.t_imm = first.rc_taint.t_imm /\
  t.rc_stack = first.rc_stack /\ t.rc_params = first.rc_params
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_clone_ret_exec >> disch_then (qspec_then `0` strip_assume_tac) >>
  drule_all inl_reach_return_copy_exec >> disch_then (qspec_then `0` strip_assume_tac) >>
  `get_instruction bb (first.rc_state.vs_inst_idx + k) = SOME t.rc_inst` by
    (`active_inst t.rc_fn t.rc_inst t.rc_state` by fs[inl_reach_active_def] >>
     `ALL_DISTINCT (fn_labels t.rc_fn)` by metis_tac[] >>
     drule_all active_inst_block_lookup >> strip_tac >> metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `ren = clone_operand site.site_prefix (fn_labels site.site_callee)` >>
  qabbrev_tac `ci = clone_instruction site.site_prefix (fn_labels site.site_callee) s.rc_inst` >>
  `ci.inst_opcode = RET /\ ci.inst_operands = MAP ren ops ++ [ren pc]` by
    simp[Abbr `ci`, Abbr `ren`, clone_instruction_def] >>
  `MEM ci.inst_opcode [RET;RETFMP]` by simp[] >>
  `EVERY (\a. ~is_label_op a) (MAP ren ops)` by
    (fs[EVERY_MEM, MEM_MAP, Abbr `ren`, PULL_EXISTS] >> Cases >>
     simp[clone_operand_def, is_label_op_def] >> metis_tac[is_label_op_def]) >>
  `k <= LENGTH (MAP ren ops)` by simp[] >>
  `LENGTH (MAP ren ops) = LENGTH cf.cf_inst.inst_outputs` by simp[] >>
  `!v. MEM (Var v) (MAP ren ops) ==> ~MEM v cf.cf_inst.inst_outputs` by metis_tac[] >>
  drule_all inl_reach_return_copy_clean >> strip_tac >>
  drule_all inl_reach_return_suffix_fetch >>
  Cases_on `k = LENGTH cf.cf_inst.inst_outputs` >> fs[] >>
  `k < LENGTH cf.cf_inst.inst_outputs` by decide_tac >> simp[]
QED

Theorem inl_reach_return_jump_edge:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s first w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk /\ w.rw_occ_stack = ofr::U /\
  MEM s.rc_inst.inst_opcode [RET;RETFMP] /\
  inl_reach_copy_steps C' k first t /\ k <= LENGTH cf.cf_inst.inst_outputs /\
  inl_reach_active t /\ t.rc_inst.inst_opcode = JMP /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  enters_block t.rc_fn raw post /\ active_inst t.rc_fn ti post ==>
  ?ret sp tp.
    let q = inl_reach_return_cursor s cf stk ti sp;
        B = DRESTRICT w.rw_births {id | FST id <> w.rw_owner};
        H = DRESTRICT ofr.of_prov (COMPL (set cf.cf_inst.inst_outputs))
    in
    ret.iret_adopt_fmp = NONE /\
    bind_outputs cf.cf_inst.inst_outputs ret.iret_values (merge_callee_state cf.cf_state s.rc_state) = SOME sp /\
    bind_outputs cf.cf_inst.inst_outputs ret.iret_values first.rc_state = SOME tp /\
    inl_reach_active q /\ inl_reach_guarded vs C q /\
    occ_frame_reachable vs C stk q.rc_params q.rc_prov q.rc_taint q.rc_fn q.rc_inst
      q.rc_state w.rw_next ofr.of_owner U B ofr.of_params H /\
    occurrence_annotation_ok (dyn_floor C vs) w.rw_next ofr.of_owner U B ofr.of_params H
      stk q.rc_params q.rc_prov q.rc_state /\
    post = jump_to site.site_return tp /\
    inl_at_activation vs C' (w.rw_activation with <|ia_inst := ti; ia_state := post|>) /\
    entry_prov t.rc_fn raw t.rc_prov = DRESTRICT first.rc_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
    (!v. op_taint (entry_taint_vars t.rc_fn raw t.rc_taint) (Var v) =
       if MEM v cf.cf_inst.inst_outputs then {} else op_taint first.rc_taint (Var v)) /\
    t.rc_taint.t_mem = first.rc_taint.t_mem /\ t.rc_taint.t_stor = first.rc_taint.t_stor /\
    t.rc_taint.t_trans = first.rc_taint.t_trans /\ t.rc_taint.t_imm = first.rc_taint.t_imm /\
    entry_taint_vars t.rc_fn raw t.rc_taint = t.rc_taint /\
    t.rc_fn = site.site_target /\ t.rc_stack = first.rc_stack /\ t.rc_params = first.rc_params
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule_all inl_reach_return_jump_prefix >> strip_tac >>
  drule_all inl_reach_clone_ret_exec >> disch_then (qspec_then `fuel` strip_assume_tac) >>
  drule_all inl_reach_clone_ret_resume_source >> strip_tac >>
  drule_all inl_reach_clone_ret_origin >> strip_tac >>
  `inl_at_activation vs C' w.rw_activation /\ w.rw_activation.ia_fn = site.site_target /\
   w.rw_activation.ia_state = first.rc_state` by
    fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `t.rc_fn = first.rc_fn` by (drule_all inl_reach_return_copy_exec >> metis_tac[]) >>
  drule_all inl_reach_return_jump_target >> strip_tac >>
  map_every qexists_tac [`ret`,`sp`,`tp`] >> gvs[LET_THM] >>
  `occ_frame_reachable vs C (cf::stk) s.rc_params s.rc_prov s.rc_taint
    s.rc_fn s.rc_inst s.rc_state w.rw_next w.rw_owner (ofr::U) w.rw_births w.rw_occ_params w.rw_occ /\
   occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner (ofr::U) w.rw_births
    w.rw_occ_params w.rw_occ (cf::stk) s.rc_params s.rc_prov s.rc_state /\
   inl_reach_active s` by fs[inl_reach_aligned_def, inl_site_boundary_def] >>
  `active_inst cf.cf_fn next (sp with vs_inst_idx := SUC cf.cf_state.vs_inst_idx)` by
    fs[inl_reach_active_def, inl_reach_return_cursor_def, LET_THM] >>
  drule_all inl_reach_return_occurrence >> simp[LET_THM]
QED

Theorem inl_reach_inline_return_jump:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s first w /\
  inl_reach_clone_snapshot vs C C' lo D site s first w (p,z,v) /\
  s.rc_stack = cf::stk /\ inl_reach_copy_steps C' k first t /\
  k <= LENGTH cf.cf_inst.inst_outputs /\ MEM s.rc_inst.inst_opcode [RET;RETFMP] /\
  inl_reach_active t /\ t.rc_inst.inst_opcode = JMP /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  enters_block t.rc_fn raw post /\ active_inst t.rc_fn ti post ==>
  ?sp.
    let q = inl_reach_return_cursor s cf stk ti sp;
        a = w.rw_activation with <|ia_inst := ti; ia_state := post|>;
        u = t with <|rc_state := post; rc_inst := ti;
                     rc_prov := entry_prov t.rc_fn raw t.rc_prov;
                     rc_taint := entry_taint_vars t.rc_fn raw t.rc_taint|>
    in
    inl_reach_aligned vs C C' lo D site q u
      (inl_reach_clone_resumed w v cf.cf_inst.inst_outputs q a)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `w.rw_coframes = [v.rw_frame] /\ w.rw_occ_stack = inl_reach_call_occ v::v.rw_occ_stack` by
    fs[inl_reach_clone_snapshot_def] >>
  `fmp_free_ctx C` by fs[inliner_guarded_site_inv_def] >>
  `ALL_DISTINCT cf.cf_inst.inst_outputs /\ ~first.rc_state.vs_halted` by
    (drule_all inl_reach_clone_ret_exec >> disch_then (qspec_then `fuel` strip_assume_tac) >> simp[]) >>
  drule_all inl_reach_return_jump_edge >> simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  `t.rc_fn = first.rc_fn` by
    (fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >> metis_tac[]) >>
  qabbrev_tac `G = entry_prov t.rc_fn raw t.rc_prov` >>
  qabbrev_tac `tt = entry_taint_vars t.rc_fn raw t.rc_taint` >>
  `G = DRESTRICT first.rc_prov (COMPL (set cf.cf_inst.inst_outputs)) /\
   (!u. op_taint tt (Var u) = if MEM u cf.cf_inst.inst_outputs then {} else op_taint first.rc_taint (Var u)) /\
   tt.t_mem = first.rc_taint.t_mem /\ tt.t_stor = first.rc_taint.t_stor /\
   tt.t_trans = first.rc_taint.t_trans /\ tt.t_imm = first.rc_taint.t_imm` by
    simp[Abbr `G`, Abbr `tt`] >>
  `active_inst first.rc_fn ti post` by metis_tac[] >>
  drule_all inl_reach_clone_resume >> simp_tac (srw_ss()) [LET_THM] >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (fn th => assume_tac th) >>
  qexists_tac `sp` >> simp_tac (srw_ss()) [LET_THM] >>
  `(t with <|rc_state := post; rc_inst := ti; rc_prov := G; rc_taint := tt|>) =
   (first with <|rc_state := post; rc_inst := ti; rc_prov := G; rc_taint := tt|>)` by
    simp[inl_reach_cursor_component_equality] >>
  unabbrev_all_tac >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC[SIMP_RULE (srw_ss()) [] th]) >>
  first_assum ACCEPT_TAC
QED

(* Capture the caller at the actual entry edge; the target does not push a
   frame, so its physical stack and parameter ghosts are still the caller's. *)
Theorem inl_reach_inline_entry_snapshot:
  inl_site_layout C C' id ist ist' site /\
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes = [] /\
  s.rc_fn = site.site_caller /\ s.rc_state.vs_current_bb = site.site_block.bb_label /\
  s.rc_state.vs_inst_idx = site.site_index /\
  first_block_no_phi site.site_callee /\ fn_entry_label site.site_callee = SOME lbl /\
  step_inst fuel C' t.rc_inst t.rc_state = OK raw /\ enters_block t.rc_fn raw post ==>
  let s' = inl_reach_clone_entry site s ops si cs;
      t' = t with <|rc_inst := ti; rc_state := post;
                    rc_prov := entry_prov t.rc_fn raw t.rc_prov;
                    rc_taint := entry_taint_vars t.rc_fn raw t.rc_taint|> in
  inl_reach_clone_snapshot vs C C' lo D site s' t'
    (inl_reach_clone_entry_witness site w ops s' t') (s,t,w)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `active_inst site.site_target t.rc_inst t.rc_state /\ t.rc_fn = site.site_target /\
   t.rc_state.vs_current_bb = site.site_block.bb_label /\ t.rc_state.vs_inst_idx = site.site_index` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def,
        inl_caller_pc_def, inl_reach_active_def, LET_THM] >>
  `post.vs_params = t.rc_state.vs_params` by
    (qpat_assum `t.rc_fn = site.site_target`
       (fn th => rule_assum_tac (ONCE_REWRITE_RULE[th])) >>
     drule_all rewrite_entry_target >> strip_tac >> simp[jump_to_def]) >>
  simp[LET_THM] >> irule inl_reach_clone_snapshot_push >>
  simp[inl_reach_clone_entry_def, inl_reach_clone_entry_witness_def,
       inl_reach_call_frame_def, inl_reach_call_occ_def]
QED
