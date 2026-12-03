Theory functionInlinerSiteReplayAdvanceParams
Ancestors
  callLayoutDefs functionInlinerDefs functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteReplayAdvanceCode fnFrameBoundaryEntryParams lowerDloadPtrRawReachable
  venomWf venomInst venomExecProofs venomState list rich_list arithmetic

(* Rewrite indices follow the canonical parameter prefix, not a count of
   instructions executed in the current activation. *)
Theorem inl_advance_param_index:
  canonical_param_prefix fn /\ MEM bb fn.fn_blocks /\ get_instruction bb k = SOME i /\
  is_param_opcode i.inst_opcode ==>
  i.inst_operands = [Lit (n2w k)] /\ (?v. i.inst_outputs = [v]) /\
  EVERY (\j. is_param_opcode j.inst_opcode) (TAKE k bb.bb_instructions) /\
  k < LENGTH (get_params (fn_entry_insts fn))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `k < LENGTH bb.bb_instructions /\ i = EL k bb.bb_instructions` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM i bb.bb_instructions` by metis_tac[EL_MEM] >>
  qpat_x_assum `canonical_param_prefix fn`
    (qx_choose_then `entry` (qx_choose_then `rest`
      (qx_choose_then `users` (qx_choose_then `fmp` (qx_choose_then `retpc`
        (qx_choose_then `tail` (fn th => MAP_EVERY assume_tac (CONJUNCTS th)))))))
      o REWRITE_RULE [canonical_param_prefix_iff]) >>
  `bb = entry` by (fs[EVERY_MEM, no_param_insts_def] >> metis_tac[]) >>
  qabbrev_tac `ps = users ++ fmp ++ retpc` >>
  `EVERY (\j. is_param_opcode j.inst_opcode) ps` by
    (simp[EVERY_EL] >> rpt strip_tac >>
     `param_inst_at (0 + n) (EL n ps)` by metis_tac[param_insts_from_el] >>
     fs[param_inst_at_def]) >>
  `entry.bb_instructions = ps ++ tail` by fs[Abbr `ps`, APPEND_ASSOC] >>
  `k < LENGTH ps` by
    (CCONTR_TAC >> `MEM i tail` by
       (fs[EL_APPEND2] >> irule EL_MEM >> fs[LENGTH_APPEND] >> decide_tac) >>
     fs[no_param_insts_def, EVERY_MEM]) >>
  `EL k ps = i` by fs[EL_APPEND1] >>
  `param_inst_at k i` by metis_tac[param_insts_from_el, ADD_CLAUSES] >>
  `get_params (fn_entry_insts fn) = ps` by
    (simp[fn_entry_insts_def, entry_block_def] >> metis_tac[get_params_prefix]) >>
  `TAKE k bb.bb_instructions = TAKE k ps` by
    (asm_rewrite_tac[] >> irule TAKE_APPEND1 >> decide_tac) >>
  fs[param_inst_at_def, LENGTH_EQ_NUM_compute] >> metis_tac[EVERY_TAKE]
QED

Theorem inl_advance_clone_param_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f (g::gs) a /\ inl_at_activation vs C' a /\
  active_inst f.if_fn i f.if_state /\ is_param_opcode i.inst_opcode /\
  canonical_param_prefix f.if_fn /\
  get_instruction site.site_block site.site_index = SOME call /\
  LENGTH (get_params (fn_entry_insts f.if_fn)) <= LENGTH (rotate_invoke_ops call.inst_operands) ==>
  i.inst_operands = [Lit (n2w f.if_state.vs_inst_idx)] /\ (?v. i.inst_outputs = [v]) /\
  a.ia_inst.inst_opcode = ASSIGN /\
  a.ia_inst.inst_operands = [EL f.if_state.vs_inst_idx (rotate_invoke_ops call.inst_operands)] /\
  a.ia_inst.inst_outputs = MAP f.if_var i.inst_outputs
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `wf_function f.if_fn` by fs[inl_site_layout_def, inl_site_frame_position_def, LET_THM] >>
  drule_all inl_site_position_wf >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `MEM bb f.if_fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  drule_all inl_advance_param_index >> strip_tac >>
  `bb.bb_label = f.if_state.vs_current_bb` by metis_tac[lookup_block_label] >>
  `bb_well_formed bb /\ MEM f.if_state.vs_current_bb (fn_labels f.if_fn)` by
    (fs[wf_function_def, fn_labels_def, MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `f.if_state.vs_inst_idx < LENGTH (rotate_invoke_ops call.inst_operands)` by decide_tac >>
  qpat_x_assum `inl_site_layout _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [inl_site_layout_def, LET_THM]) >>
  qpat_x_assum `inl_site_frame_position _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_frame_position_def, inl_clone_pc_def]) >>
  `call.inst_opcode = INVOKE /\ site.site_index < LENGTH site.site_block.bb_instructions /\
   EL site.site_index site.site_block.bb_instructions = call` by
    (conj_tac >- metis_tac[optionTheory.SOME_11] >> fs[get_instruction_def, AllCaseEqs()]) >>
  `~MEM (STRCAT site.site_prefix f.if_state.vs_current_bb) (fn_labels site.site_caller) /\
   STRCAT site.site_prefix f.if_state.vs_current_bb <> site.site_return` by metis_tac[] >>
  `?tb j. lookup_block (STRCAT site.site_prefix f.if_state.vs_current_bb) site.site_target.fn_blocks = SOME tb /\
    get_instruction tb f.if_state.vs_inst_idx = SOME j /\ j.inst_opcode = ASSIGN /\
    j.inst_operands = [EL f.if_state.vs_inst_idx (rotate_invoke_ops call.inst_operands)] /\
    j.inst_outputs = MAP (STRCAT site.site_prefix) i.inst_outputs` by
    (irule inl_site_clone_param >> simp[] >>
     map_every qexists_tac [`b`, `site.site_callee`, `site.site_caller`, `bb`,
       `site.site_index`, `ist`, `ist'`, `id`, `site.site_block`] >>
     qpat_assum `site.site_prefix = _` (rewrite_tac o single o SYM) >>
     qpat_assum `site.site_return = _` (rewrite_tac o single o SYM) >>
     metis_tac[]) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  `j = a.ia_inst` by metis_tac[active_inst_block_lookup, optionTheory.SOME_11] >>
  gvs[]
QED

Theorem inl_advance_retained_param_code:
  inl_site_layout C C' id ist ist' site /\
  inl_site_frame_position site f [] a /\ inl_at_activation vs C' a /\
  wf_function f.if_fn /\ active_inst f.if_fn i f.if_state /\
  is_param_opcode i.inst_opcode ==>
  a.ia_inst = i
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `active_inst a.ia_fn a.ia_inst a.ia_state` by
    (fs[inl_at_activation_def] >> metis_tac[frameExecutionPrefixTheory.execution_prefix_active]) >>
  drule_all inl_site_position_wf >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.if_fn) /\ ALL_DISTINCT (fn_labels a.ia_fn)` by fs[wf_function_def] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE` by
    (qpat_x_assum `is_param_opcode _` mp_tac >> Cases_on `i.inst_opcode` >> simp[is_param_opcode_def]) >>
  `?bb. lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
        get_instruction bb f.if_state.vs_inst_idx = SOME i` by
    metis_tac[active_inst_block_lookup] >>
  `?tb. lookup_block a.ia_state.vs_current_bb a.ia_fn.fn_blocks = SOME tb /\
        get_instruction tb a.ia_state.vs_inst_idx = SOME a.ia_inst` by
    metis_tac[active_inst_block_lookup] >>
  Cases_on `f.if_fn = site.site_caller` >- (
    `~(f.if_state.vs_current_bb = site.site_block.bb_label /\
       f.if_state.vs_inst_idx = site.site_index)` by
      (strip_tac >> fs[inl_site_layout_def, LET_THM] >> metis_tac[optionTheory.SOME_11]) >>
    `(f.if_state.vs_current_bb = site.site_block.bb_label ==> f.if_state.vs_inst_idx <> site.site_index)` by
      metis_tac[] >>
    `lookup_block f.if_state.vs_current_bb site.site_caller.fn_blocks = SOME bb` by (simp[] >> (bossLib.gvs [])) >>
    drule_all inl_site_layout_caller_inst >> simp[LET_THM] >> strip_tac >>
    fs[inl_site_frame_position_def, inl_caller_pc_def, LET_THM] >>
    metis_tac[optionTheory.SOME_11]) >>
  fs[inl_site_frame_position_def] >> metis_tac[optionTheory.SOME_11]
QED
