Theory functionInlinerSiteReachCopyPrefix
Ancestors
  functionInlinerSiteReachPrefix functionInlinerSiteReachRewrite
  functionInlinerSiteReachSync functionInlinerSiteReachCloneRetInputs
  functionInlinerSiteReachReturnRoute functionInlinerSiteReachCloneRestore
  functionInlinerSiteReachCloneLedger functionInlinerSiteReachCalls
  functionInlinerSiteGuard functionInlinerSiteRun functionInlinerDefs
  functionInlinerSiteLayout venomInst venomWf venomExecSemantics
  venomState finite_map list arithmetic lowerDloadPtrRawReachable functionInlinerSiteRel
  functionInlinerSiteReplayReturnSource functionInlinerContract functionInlinerSiteReachScalar

Theorem inl_reach_return_copy_opcode:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_aligned vs C C' lo D site s first w /\ w.rw_coframes = [g] /\
  s.rc_stack = cf::stk /\ MEM s.rc_inst.inst_opcode [RET;RETFMP] /\
  inl_reach_copy_steps C' k first t /\ k <= LENGTH cf.cf_inst.inst_outputs /\ inl_reach_active t ==>
  if k < LENGTH cf.cf_inst.inst_outputs then
    t.rc_inst.inst_opcode = ASSIGN /\ (?a. t.rc_inst.inst_operands = [a]) /\
    t.rc_inst.inst_outputs = [EL k cf.cf_inst.inst_outputs]
  else t.rc_inst.inst_opcode = JMP /\ t.rc_inst.inst_operands = [Label site.site_return]
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all inl_reach_clone_ret_exec >> disch_then (qspec_then `0` strip_assume_tac) >>
  drule_all inl_reach_return_copy_exec >> disch_then (qspec_then `0` strip_assume_tac) >>
  `get_instruction bb (first.rc_state.vs_inst_idx + k) = SOME t.rc_inst` by
    (`active_inst t.rc_fn t.rc_inst t.rc_state` by fs[inl_reach_active_def] >>
     `ALL_DISTINCT (fn_labels t.rc_fn)` by metis_tac[] >>
     drule_all active_inst_block_lookup >> strip_tac >> metis_tac[optionTheory.SOME_11]) >>
  qabbrev_tac `ren = clone_operand site.site_prefix (fn_labels site.site_callee)` >>
  qabbrev_tac `ci = clone_instruction site.site_prefix (fn_labels site.site_callee) s.rc_inst` >>
  `MEM ci.inst_opcode [RET;RETFMP] /\ ci.inst_operands = MAP ren ops ++ [ren pc]` by
    simp[Abbr `ci`, Abbr `ren`, clone_instruction_def] >>
  `EVERY (\a. ~is_label_op a) (MAP ren ops)` by
    (fs[EVERY_MEM, MEM_MAP, Abbr `ren`, PULL_EXISTS] >> Cases >>
     simp[clone_operand_def, is_label_op_def] >> metis_tac[is_label_op_def]) >>
  `k <= LENGTH (MAP ren ops)` by simp[] >>
  drule_all inl_reach_return_suffix_fetch >> simp[] >>
  Cases_on `k < LENGTH cf.cf_inst.inst_outputs` >> simp[]
QED

Theorem inl_reach_return_copy_begin:
  inl_reach_aligned vs C C' lo D site s t w /\ w.rw_coframes <> [] /\
  MEM s.rc_inst.inst_opcode [RET;RETFMP] ==>
  ?g cf stk. inl_reach_prefix_copies vs C C' lo D site s t w t 0 g cf stk
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  Cases_on `w.rw_coframes` >- fs[] >>
  rename1 `w.rw_coframes = g::gs` >> reverse (Cases_on `gs`)
  >- fs[inl_reach_aligned_def] >>
  `?cf stk. s.rc_stack = cf::stk` by
    fs[inl_reach_aligned_def] >>
  `g.if_var = I /\
   inl_R lo D s.rc_taint w.rw_sites w.rw_dyn (inl_site_clone_ids site) [w.rw_frame;g] t.rc_state /\
   inl_reach_frame_ghost w.rw_sites w.rw_dyn w.rw_frame t.rc_prov t.rc_taint.t_var /\
   inl_reach_frame_ghost w.rw_sites w.rw_dyn g t.rc_prov t.rc_taint.t_var /\
   inl_reach_shared_taint s.rc_taint t.rc_taint /\
   inl_reach_mem_taint lo w.rw_sites w.rw_dyn s.rc_taint t.rc_taint /\ inl_reach_active t` by
    gvs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >>
  `inl_reach_copy_view 0 cf.cf_inst.inst_outputs g = g` by
    simp[inl_reach_copy_view_def, LET_THM, inl_frame_component_equality,
         venom_state_component_equality, DRESTRICT_UNIV] >>
  qexistsl_tac [`g`,`cf`,`stk`] >>
  simp[inl_reach_prefix_copies_def, inl_reach_copy_steps_def]
QED

Theorem inl_reach_copy_steps_stack[local]:
  !k first t. inl_reach_copy_steps C k first t ==> t.rc_stack = first.rc_stack
Proof
  Induct >> simp[inl_reach_copy_steps_def] >> metis_tac[]
QED

Theorem inl_reach_prefix_copy_jump:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_prefix_copies vs C C' lo D site s first w t k g cf stk /\
  inl_reach_live_clone_ledger vs C C' lo D site s first w L A snap /\
  t.rc_inst.inst_opcode = JMP /\ step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  enters_block t.rc_fn raw post /\ active_inst t.rc_fn ti post ==>
  inl_reach_prefix vs C C' lo D site
    (t with <|rc_state := post; rc_inst := ti;
      rc_prov := entry_prov t.rc_fn raw t.rc_prov;
      rc_taint := entry_taint_vars t.rc_fn raw t.rc_taint|>)
Proof
  simp[inl_reach_prefix_copies_def] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule inl_reach_clone_ledger_view >> strip_tac >- fs[] >>
  `MEM s.rc_inst.inst_opcode [RET;RETFMP]` by simp[] >>
  drule_all inl_reach_inline_return_jump >> simp[LET_THM] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `inl_reach_aligned _ _ _ _ _ _ q u r` >>
  drule inl_reach_copy_steps_stack >> strip_tac >>
  `q.rc_stack = p.rc_stack /\ u.rc_stack = z.rc_stack` by
    (fs[Abbr `q`, Abbr `u`, inl_reach_return_cursor_def, LET_THM,
        inl_reach_clone_snapshot_def] >> metis_tac[]) >>
  `inl_reach_live_clone_ledger vs C C' lo D site q u r L A NONE` by
    (simp[Abbr `r`] >> irule inl_reach_clone_ledger_rollback >> metis_tac[]) >>
  simp[inl_reach_prefix_def, inl_reach_prefix_aligned_def] >>
  disj1_tac >> qexistsl_tac [`q`,`r`,`L`,`A`,`NONE`] >> simp[GSYM (markerTheory.Abbrev_def)]
QED

Theorem inl_reach_prefix_copy_next:
  inl_site_layout C C' id ist ist' site /\ inliner_guarded_site_inv D C vs ist /\
  o1_run_state_ok vs /\ inliner_guarded_access lo C vs /\
  inl_reach_prefix_copies vs C C' lo D site s first w t k g cf stk /\
  inl_reach_live_clone_ledger vs C C' lo D site s first w L A snap /\
  ~is_terminator t.rc_inst.inst_opcode /\ step_inst fuel C' t.rc_inst t.rc_state = OK raw /\
  active_inst t.rc_fn ti (raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  inl_reach_prefix vs C C' lo D site (inl_reach_scalar_advance t ti raw)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qhdtm_x_assum `inl_reach_prefix_copies` (strip_assume_tac o REWRITE_RULE[inl_reach_prefix_copies_def]) >>
  drule_all inl_reach_return_copy_opcode >>
  reverse (Cases_on `k < LENGTH cf.cf_inst.inst_outputs`) >> simp[]
  >- (disch_then (assume_tac o CONJUNCT1) >> fs[is_terminator_def]) >>
  strip_tac >>
  `!v. w.rw_frame.if_var v <> EL k cf.cf_inst.inst_outputs` by
    (drule_all inl_reach_clone_ret_origin >> strip_tac >>
     `inliner_site_fresh C ist` by fs[inliner_guarded_site_inv_def] >>
     `w.rw_frame.if_var = STRCAT site.site_prefix` by
       fs[inl_reach_aligned_def, inl_site_boundary_def, inl_site_frame_position_def] >>
     `active_inst site.site_caller cf.cf_inst cf.cf_state` by metis_tac[] >>
     gen_tac >>
     `!x. MEM x cf.cf_inst.inst_outputs ==>
       ~MEM (Var x) (MAP (clone_operand site.site_prefix []) [Var v])` by
       metis_tac[inl_replay_clone_output_disjoint] >>
     first_x_assum (qspec_then `EL k cf.cf_inst.inst_outputs` mp_tac) >>
     simp[clone_operand_def, EL_MEM, EQ_SYM_EQ]) >>
  qabbrev_tac `u = inl_reach_scalar_advance t ti raw` >>
  `inl_reach_active u` by simp[Abbr `u`, inl_reach_scalar_advance_def, inl_reach_active_def] >>
  `u = t with <|rc_state := raw with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
       rc_inst := ti; rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst raw;
       rc_taint := step_taint t.rc_inst t.rc_state raw t.rc_taint|>` by
    simp[Abbr `u`, inl_reach_scalar_advance_def] >>
  `!v. v IN FDOM w.rw_frame.if_state.vs_vars ==> w.rw_frame.if_var v <> EL k cf.cf_inst.inst_outputs` by simp[] >>
  qabbrev_tac `outs = cf.cf_inst.inst_outputs` >>
  qabbrev_tac `view = inl_reach_copy_view k outs g` >>
  `outs = cf.cf_inst.inst_outputs /\ view = inl_reach_copy_view k outs g` by
    simp[Abbr `outs`, Abbr `view`] >>
  drule_all inl_reach_inline_return_microstep >> strip_tac >>
  qpat_x_assum `u = _` kall_tac >> qpat_x_assum `view = _` kall_tac >>
  qhdtm_x_assum `inl_reach_return_copy` (strip_assume_tac o REWRITE_RULE[inl_reach_return_copy_def]) >>
  pure_rewrite_tac[inl_reach_prefix_def] >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`s`,`first`,`w`,`SUC k`,`g`,`cf`,`stk`,`L`,`A`,`snap`] >>
  `g' = g /\ cf' = cf /\ stk' = stk` by metis_tac[CONS_11] >>
  qpat_x_assum `Abbrev (outs = _)` kall_tac >>
  qpat_x_assum `Abbrev (view = _)` kall_tac >>
  qpat_x_assum `outs = _` SUBST_ALL_TAC >>
  ASM_SIMP_TAC (bool_ss ++ numSimps.ARITH_ss) [inl_reach_prefix_copies_def] >>
  qpat_assum `inl_reach_frame_ghost _ _ view' _ _` mp_tac >>
  qpat_assum `view' = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  ASM_SIMP_TAC bool_ss []
QED
