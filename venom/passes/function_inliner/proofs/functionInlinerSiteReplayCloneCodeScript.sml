Theory functionInlinerSiteReplayCloneCode
Ancestors
  functionInlinerSiteRun functionInlinerSiteShape functionInlinerDefs
  functionInlinerSiteLayout lowerDloadPtrRawReachable contextCodegenRel
  frameExecutionPrefix frameFiniteExecution frameInvokeReturn simplifyCfgDefs rich_list list
  venomExecSemantics venomExecProofs venomState venomWf venomInst arithmetic string
  ptrDiscipline

Theorem inl_replay_clone_continuation_edges:
  inl_site_layout C C' id ist ist' site /\ inl_at_activation vs C' a /\
  a.ia_fn = site.site_target /\
  get_instruction site.site_block (SUC site.site_index) = SOME next /\
  lookup_block a.ia_state.vs_current_bb site.site_target.fn_blocks = SOME tb /\
  exec_block fuel C' tb a.ia_state = OK (jump_to site.site_return u) ==>
  enters_block a.ia_fn (jump_to site.site_return u) (jump_to site.site_return u) /\
  inl_at_activation vs C' (a with <| ia_inst := next; ia_state := jump_to site.site_return u |>)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_site_selected_invoke >> strip_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `MEM site.site_block site.site_caller.fn_blocks` by
    (fs[oEL_THM] >> metis_tac[EL_MEM]) >>
  `bb_well_formed site.site_block /\ ALL_DISTINCT (fn_labels site.site_caller) /\
    ALL_DISTINCT (fn_labels site.site_target)` by fs[wf_function_def, EVERY_MEM] >>
  `next.inst_opcode <> PHI` by
    (drule_all inline_invoke_suffix_nonphi >> simp[EVERY_MEM] >>
     disch_then irule >>
     `MEM next (DROP (SUC site.site_index) site.site_block.bb_instructions)` suffices_by simp[] >>
     `0 < LENGTH (DROP (SUC site.site_index) site.site_block.bb_instructions)` by simp[LENGTH_DROP] >>
     drule EL_MEM >> simp[HD_DROP] >> fs[get_instruction_def, AllCaseEqs()]) >>
  `site.site_block.bb_label = site.site_block.bb_label ==> SUC site.site_index <> site.site_index` by simp[] >>
  drule_all inl_site_caller_fetch >> simp[LET_THM] >> strip_tac >>
  `active_inst site.site_target next (jump_to site.site_return u)` by
    (simp[active_inst_def, jump_to_def] >>
     rename1 `get_instruction bb 0 = SOME next` >> qexists_tac `bb` >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM, lookup_block_label]) >>
  `site.site_return = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter` by simp[] >>
  `enters_block site.site_target (jump_to site.site_return u) (jump_to site.site_return u)` by
    (drule_all inl_enter_return_block >> disch_then (qspec_then `u` strip_assume_tac) >>
     first_assum ACCEPT_TAC) >>
  `finite_block C' tb a.ia_state (OK (jump_to site.site_return u))` by
    (simp[finite_block_iff] >> qexists_tac `fuel` >> simp[]) >>
  qpat_assum `inl_at_activation _ _ a`
    (strip_assume_tac o PURE_REWRITE_RULE [inl_at_activation_def]) >>
  `execution_prefix C' site.site_target a.ia_entry a.ia_inst a.ia_state` by metis_tac[] >>
  `execution_prefix C' site.site_target a.ia_entry next (jump_to site.site_return u)` by
    (irule (cj 2 inl_execution_prefix_after_block) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`tb`, `a.ia_inst`, `jump_to site.site_return u`,
                   `OK (jump_to site.site_return u)`, `a.ia_state`] >>
     asm_rewrite_tac[]) >>
  conj_tac >-
    (qpat_x_assum `enters_block site.site_target _ _` mp_tac >> simp[]) >>
  simp_tac (srw_ss()) [inl_at_activation_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  metis_tac[]
QED

Theorem inl_replay_clone_continuation:
  inl_site_layout C C' id ist ist' site /\ inl_at_activation vs C' a /\
  a.ia_fn = site.site_target /\
  get_instruction site.site_block (SUC site.site_index) = SOME next /\
  lookup_block a.ia_state.vs_current_bb site.site_target.fn_blocks = SOME tb /\
  exec_block fuel C' tb a.ia_state = OK (jump_to site.site_return u) ==>
  inl_at_activation vs C' (a with <| ia_inst := next; ia_state := jump_to site.site_return u |>)
Proof
  strip_tac >> drule_all inl_replay_clone_continuation_edges >> simp[]
QED

Theorem inl_replay_clone_ret_fetch:
  inl_site_layout C C' id ist ist' site /\ active_inst site.site_callee ri s /\
  inl_clone_pc site.site_prefix s t /\ get_instruction site.site_block site.site_index = SOME call /\
  ri.inst_opcode = RET ==>
  ?tb. lookup_block t.vs_current_bb site.site_target.fn_blocks = SOME tb /\
    MAP inline_inst_fields (DROP t.vs_inst_idx tb.bb_instructions) =
    MAP inline_inst_fields (FST (rewrite_inline_inst [] call.inst_outputs site.site_return
      (clone_instruction site.site_prefix (fn_labels site.site_callee) ri) 0))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  drule inl_site_selected_invoke >> strip_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
  `call.inst_outputs = (EL site.site_index site.site_block.bb_instructions).inst_outputs` by
    (gvs[get_instruction_def, AllCaseEqs()] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels site.site_callee)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb site.site_callee.fn_blocks /\ bb.bb_label = s.vs_current_bb` by
    metis_tac[lookup_block_MEM, lookup_block_label] >>
  `MEM s.vs_current_bb (fn_labels site.site_callee) /\ bb_well_formed bb` by
    (conj_tac >- (simp[fn_labels_def, MEM_MAP] >> qexists_tac `bb` >> simp[]) >>
     fs[wf_function_def, EVERY_MEM] >> metis_tac[]) >>
  `~MEM (STRCAT site.site_prefix s.vs_current_bb) (fn_labels site.site_caller) /\
    STRCAT site.site_prefix s.vs_current_bb <> site.site_return` by metis_tac[] >>
  `t.vs_current_bb = STRCAT site.site_prefix s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    fs[inl_clone_pc_def] >>
  qpat_assum `t.vs_current_bb = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `t.vs_inst_idx = _` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `call.inst_outputs = _` (fn th => pure_rewrite_tac[th]) >>
  irule inl_site_clone_return_suffix >>
  asm_rewrite_tac[] >> conj_tac
  >- (qexists_tac `bb` >> asm_rewrite_tac[]) >>
  qexistsl_tac [`b`, `site.site_caller`, `ist`, `ist'`, `id`] >> asm_rewrite_tac[] >>
  qpat_assum `~MEM site.site_return _` mp_tac >>
  qpat_assum `~MEM (STRCAT site.site_prefix _) _` mp_tac >> asm_rewrite_tac[]
  >> (gvs [])
QED


Theorem inl_reach_return_enter_zero:
  inl_site_layout C C' id ist ist' site /\
  enters_block site.site_target (jump_to site.site_return p) post ==>
  post = jump_to site.site_return p /\
  entry_prov site.site_target (jump_to site.site_return p) G = G /\
  entry_taint_vars site.site_target (jump_to site.site_return p) tn = tn
Proof
  strip_tac >>
  `?tb. lookup_block site.site_return site.site_target.fn_blocks = SOME tb /\
        enters_block site.site_target (jump_to site.site_return p) (jump_to site.site_return p)` by
    (drule inl_site_selected_invoke >> strip_tac >>qpat_x_assum `inl_site_layout _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE bool_ss [inl_site_layout_def, LET_THM]) >>
     `bb_well_formed site.site_block` by
       (fs[wf_function_def] >> metis_tac[lookup_block_MEM]) >>
     `site.site_return = return_block_label (inline_prefix ist.is_inline_count) ist.is_label_counter` by simp[] >>
     drule_all inl_enter_return_block >> disch_then (qspec_then `p` mp_tac) >> metis_tac[]) >>
  `!q. (jump_to site.site_return q).vs_current_bb = site.site_return` by simp[jump_to_def] >>
  conj_tac >- metis_tac[enters_block_def, optionTheory.SOME_11, exec_result_11] >>
  `phi_prefix_length tb.bb_instructions = 0` by
    (qpat_x_assum `enters_block _ _ post` kall_tac >>
     fs[enters_block_def] >>
     qpat_assum `jump_to site.site_return p = _` (mp_tac o AP_TERM ``venom_state_vs_inst_idx``) >>
     simp_tac (srw_ss()) [jump_to_def] >> metis_tac[optionTheory.SOME_11]) >>
  Cases_on `tb.bb_instructions` >>
  fs[entry_prov_def, entry_taint_vars_def, phi_prefix_length_def, phis_prov_def, phis_taint_def] >>
  Cases_on `h.inst_opcode = PHI` >> fs[]
QED
