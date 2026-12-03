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
