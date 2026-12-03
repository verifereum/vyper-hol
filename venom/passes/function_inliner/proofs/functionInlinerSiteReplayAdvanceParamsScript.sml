Theory functionInlinerSiteReplayAdvanceParams
Ancestors
  callLayoutDefs functionInlinerDefs functionInlinerSiteRun functionInlinerSiteStep
  functionInlinerSiteReplayAdvanceCode functionInlinerSiteReachParamRoute lowerDloadPtrRawReachable
  unitShapeDefs functionInlinerSiteRel o1LowerDloadOccurrence ptrDiscipline codegenRel
  venomWf venomInst venomExecSemantics venomExecProofs venomState words finite_map list rich_list arithmetic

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
  drule_all inl_reach_param_source_fetch >> strip_tac >>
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

Theorem inl_advance_retained_param_effect:
  inl_R lo D tn sites dyn clone_ids [f] t /\ f.if_tvar = tn.t_var /\
  f.if_var = I /\ inst_wf i /\ MEM i (fn_insts f.if_fn) /\
  (i.inst_opcode = PARAM \/ i.inst_opcode = RETPC_PARAM) /\
  inl_param_values sites dyn HP PG f.if_state.vs_params t.vs_params /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f [] HP PG i
     (OK post) (step_inst_base i t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?k v. i.inst_operands = [Lit k] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> qpat_x_assum `i.inst_opcode = PARAM \/ _` mp_tac >>
     strip_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute, PULL_EXISTS]) >>
  `inl_effect_outputs f [] i i` by simp[inl_effect_outputs_def, pred_setTheory.INJ_DEF] >>
  `(i.inst_opcode = PARAM /\ inl_param_values sites dyn HP PG f.if_state.vs_params t.vs_params \/
    i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v)` by
    metis_tac[retpc_var_def, copy_phi_var_seed, MEM] >>
  metis_tac[inl_retained_param_step]
QED

(* In a cloned activation the target instruction is a single assignment.
   Its argument comes from the saved caller; the updated source relation is
   the same one as for retained PARAM, including for the opaque return PC. *)
Theorem inl_advance_clone_param_effect:
  inl_R lo D tn sites dyn clone_ids (f::rest) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f rest i j /\
  i.inst_operands = [Lit idx] /\ i.inst_outputs = [v] /\
  j.inst_opcode = ASSIGN /\ j.inst_operands = [op] /\ eval_operand op t = SOME y /\
  (i.inst_opcode = PARAM /\ w2n idx < LENGTH f.if_state.vs_params /\
   inl_value_agree sites dyn
     (if w2n idx < LENGTH HP then EL (w2n idx) HP else NONE)
     (if w2n idx < LENGTH PG then EL (w2n idx) PG else NONE)
     {} (EL (w2n idx) f.if_state.vs_params) y \/
   i.inst_opcode = RETPC_PARAM /\ retpc_var f.if_fn v) /\
  step_inst_base i f.if_state = OK post ==>
  inl_effect_result lo D tn sites dyn clone_ids f rest HP PG i
     (OK post) (step_inst_base j t)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `j.inst_outputs = [f.if_var v]` by fs[inl_effect_outputs_def] >>
  `step_inst_base j t = OK (update_var (f.if_var v) y t)` by
    simp[step_inst_base_opcode_eqs] >>
  qabbrev_tac `x = if i.inst_opcode = PARAM then EL (w2n idx) f.if_state.vs_params
                   else f.if_state.vs_return_pc_token` >>
  `post = update_var v x f.if_state /\
   source_memory_write_ranges i f.if_state = [] /\
   ~MEM i.inst_opcode [MSTORE; ISTORE; MCOPY; SSTORE; TSTORE] /\
   (~retpc_var f.if_fn v ==> inl_value_agree sites dyn
       (occurrence_out f.if_owner HP f.if_occ i post) (out_prov PG f.if_prov i post)
       (out_taint tn i f.if_state) x y)` by
    (qpat_x_assum `(i.inst_opcode = PARAM /\ _) \/ _` (DISJ_CASES_THEN strip_assume_tac) >>
     gvs[Abbr `x`, step_inst_base_opcode_eqs, source_memory_write_ranges_def,
         occurrence_out_def, out_prov_def, out_taint_def, eval_operand_def]) >>
  fs[inl_effect_outputs_def] >>
  mp_tac (Q.INST [`s'` |-> `post`] (SPEC_ALL inl_R_write_result)) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
  simp[inl_effect_result_def, LET_THM]
QED
