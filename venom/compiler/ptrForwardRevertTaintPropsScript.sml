Theory ptrForwardRevertTaintProps
Ancestors
  concretizePtrChronologicalHistory frameReachableAssignAlias
  ptrDisciplineEmptyTaint[qualified] contextActiveInstProps[qualified]
  decodeStopReach[qualified] frameHistoryCfg[qualified]
  instIdxIndep[qualified] contextCodegenRelProps[qualified]
  contextCodegenRel ptrDiscipline codegenRel venomState venomInst venomWf
  venomExecProofs venomInstProofs venomInstProofs1 venomExecSemantics
  arithmetic finite_map list rich_list pred_set

Theorem forward_copy_after_phis[local]:
  revert_forward_pair bb i j ==> phi_prefix_length bb.bb_instructions <= i
Proof
  strip_tac >> spose_not_then assume_tac >>
  `i < phi_prefix_length bb.bb_instructions` by decide_tac >>
  drule phi_prefix_length_el_phi >> strip_tac >>
  gvs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()]
QED

Theorem forward_window_step[local]:
  ptr_observation_reachable vs C a /\ ptr_chrono_step C a b /\
  ALL_DISTINCT (fn_labels b.po_fn) /\
  lookup_block b.po_state.vs_current_bb b.po_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\
  i < b.po_state.vs_inst_idx /\ b.po_state.vs_inst_idx <= j ==>
  a.po_fn = b.po_fn /\ a.po_state.vs_current_bb = b.po_state.vs_current_bb /\
  b.po_state.vs_inst_idx = SUC a.po_state.vs_inst_idx /\
  i <= a.po_state.vs_inst_idx /\ a.po_state.vs_inst_idx < j /\
  get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst /\
  ?fuel post. step_inst fuel C a.po_inst a.po_state = OK post /\
    b.po_state = (post with vs_inst_idx := SUC a.po_state.vs_inst_idx) /\
    b.po_taint = step_taint a.po_inst a.po_state post a.po_taint
Proof
  simp[ptr_observation_reachable_def, Once ptr_chrono_step_cases] >>
  strip_tac >> gvs[ptr_observe_def]
  >- (drule_all step_preserves_control_flow >> strip_tac >> gvs[] >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by
        (irule decodeStopReachTheory.active_inst_selected_block >>
         qexists_tac `fn` >> simp[] >> rpt strip_tac >>
         fs[fn_labels_def] >> drule_all MEM_lookup_block >> simp[]) >>
      simp[] >> metis_tac[])
  >- (drule_all frame_alias_entry_index >> strip_tac >>
      drule forward_copy_after_phis >> strip_tac >>
      `F` suffices_by simp[] >> decide_tac)
  >- (drule_all frame_alias_entry_index >> strip_tac >>
      drule forward_copy_after_phis >> strip_tac >>
      `F` suffices_by simp[] >> decide_tac) >>
  drule frameHistoryCfgTheory.return_binding_current_bb >> strip_tac >> gvs[] >>
  drule frame_alias_reachable_invariant >> strip_tac >> gvs[] >>
  `get_instruction bb f.cf_state.vs_inst_idx = SOME f.cf_inst` by
    (irule decodeStopReachTheory.active_inst_selected_block >>
     qexists_tac `f.cf_fn` >> simp[] >> rpt strip_tac >>
     fs[fn_labels_def] >> drule_all MEM_lookup_block >> simp[]) >>
  qpat_x_assum `revert_forward_pair _ _ _` mp_tac >>
  simp[revert_forward_pair_def] >> strip_tac >>
  Cases_on `f.cf_state.vs_inst_idx = i` >- gvs[] >>
  first_x_assum (qspecl_then [`f.cf_state.vs_inst_idx`,`f.cf_inst`] mp_tac) >>
  simp[]
QED

Theorem forward_assign_transport[local]:
  inst.inst_opcode = ASSIGN /\ inst_wf inst /\
  step_inst fuel C inst s = OK post ==>
  (step_taint inst s post tn).t_mem = tn.t_mem /\
  ?out input. inst.inst_outputs = [out] /\ inst.inst_operands = [input] /\
    !op. eval_operand op post = eval_operand (if op = Var out then input else op) s
Proof
  strip_tac >>
  `?out input. inst.inst_outputs = [out] /\ inst.inst_operands = [input]` by
    (qpat_x_assum `inst_wf inst` mp_tac >> simp[inst_wf_def,LENGTH_EQ_NUM_compute] >>
     metis_tac[]) >>
  `?w. post = update_var out w s /\ eval_operand input s = SOME w` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[step_inst_non_invoke,step_inst_base_def,AllCaseEqs()] >> metis_tac[]) >>
  conj_tac
  >- simp[step_taint_def,mem_taint_def,written_taint_def,step_writes_def,
          source_memory_write_ranges_def,range_bytes_def,update_var_def,
          ptrDisciplineEmptyTaintTheory.new_site_bytes_unchanged] >>
  qexistsl [`out`,`input`] >> simp[] >> gen_tac >>
  Cases_on `op` >> simp[eval_operand_def,lookup_var_def,update_var_def,FLOOKUP_UPDATE] >>
  rename1 `Var v` >> Cases_on `v = out` >> gvs[eval_operand_def,lookup_var_def]
QED

Theorem forward_window_range_origin[local]:
  !vs C h a. ptr_chrono_history vs C h a ==>
  EVERY wf_function C.ctx_functions /\
  EVERY (\fn. EVERY inst_wf (fn_insts fn)) C.ctx_functions ==>
  !bb i j.
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\
  i < a.po_state.vs_inst_idx /\ a.po_state.vs_inst_idx <= j ==>
  ?opener.
    MEM opener h /\ opener.po_fn = a.po_fn /\
    opener.po_state.vs_current_bb = a.po_state.vs_current_bb /\
    opener.po_state.vs_inst_idx = i /\
    opener.po_inst.inst_opcode = RETURNDATACOPY /\
    get_instruction bb i = SOME opener.po_inst /\
    (?fuel post. step_inst fuel C opener.po_inst opener.po_state = OK post) /\
    DISJOINT (range_bytes (source_memory_write_ranges opener.po_inst opener.po_state))
      a.po_taint.t_mem /\
    (!op. eval_operand op a.po_state = eval_operand
      (resolve_block_assigns
        (REVERSE (TAKE (a.po_state.vs_inst_idx - SUC i)
          (DROP (SUC i) bb.bb_instructions))) op) opener.po_state)
Proof
  ho_match_mp_tac ptr_chrono_history_strongind >> conj_tac
  >- (rpt strip_tac >> gvs[ptr_observe_def] >>
      drule lookup_function_MEM >> strip_tac >>
      `ALL_DISTINCT (fn_labels fn)` by metis_tac[EVERY_MEM,wf_function_def] >>
      drule_all frame_alias_entry_index >> strip_tac >>
      drule forward_copy_after_phis >> strip_tac >>
      `F` suffices_by simp[] >> decide_tac) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `ptr_chrono_step C before after` >>
  qpat_x_assum `EVERY wf_function _ /\ _ ==> _` mp_tac >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_tac >>
  `ptr_observation_reachable vs C before /\
    ptr_observation_reachable vs C after` by
    metis_tac[ptr_chrono_history_reachable,ptr_chrono_step_reachable,
              ptr_observation_reachable_def] >>
  `MEM after.po_fn C.ctx_functions /\ MEM before.po_fn C.ctx_functions` by
    (fs[ptr_observation_reachable_def] >>
     metis_tac[frame_alias_reachable_invariant]) >>
  `wf_function before.po_fn /\ wf_function after.po_fn` by
    (qpat_assum `EVERY wf_function C.ctx_functions`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `ALL_DISTINCT (fn_labels after.po_fn)` by fs[wf_function_def] >>
  drule_all forward_window_step >> strip_tac >>
  `active_inst before.po_fn before.po_inst before.po_state` by
    (qpat_x_assum `ptr_chrono_step C before after` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[Once ptr_chrono_step_cases] >> rpt strip_tac >> gvs[ptr_observe_def]) >>
  drule contextActiveInstPropsTheory.active_inst_mem_fn_insts >> strip_tac >>
  `inst_wf before.po_inst` by
    (qpat_assum `EVERY (\fn. EVERY inst_wf (fn_insts fn)) C.ctx_functions`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     disch_then (qspec_then `before.po_fn` mp_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `before.po_state.vs_inst_idx = i`
  >- suspend "copy"
  >> suspend "assign"
QED

Resume forward_window_range_origin[copy]:
  `before.po_inst.inst_opcode = RETURNDATACOPY` by fs[revert_forward_pair_def] >>
  `before.po_inst.inst_outputs = [] /\
   ?dst src len. before.po_inst.inst_operands = [dst;src;len]` by
    (qpat_x_assum `inst_wf before.po_inst` mp_tac >>
     simp[inst_wf_def,LENGTH_EQ_NUM_compute] >> metis_tac[]) >>
  `MEM before h` by
    (drule ptr_chrono_history_end >> strip_tac >> metis_tac[LAST_MEM]) >>
  `DISJOINT (range_bytes (source_memory_write_ranges before.po_inst before.po_state))
    (step_taint before.po_inst before.po_state post before.po_taint).t_mem` by
    (simp[step_taint_def,mem_taint_def,written_taint_def,step_writes_def,
          DISJOINT_DEF,EXTENSION] >> metis_tac[]) >>
  `!op. eval_operand op post = eval_operand op before.po_state` by
    (gen_tac >> Cases_on `op` >> simp[eval_operand_def]
     >- (`~is_terminator before.po_inst.inst_opcode` by simp[is_terminator_def] >>
         metis_tac[step_preserves_non_output_vars,MEM]) >>
     metis_tac[step_inst_preserves_labels_always]) >>
  qexists_tac `before` >>
  simp[resolve_block_assigns_def,instIdxIndepTheory.eval_op_inst_idx] >> metis_tac[]
QED

Resume forward_window_range_origin[assign]:
  `i < before.po_state.vs_inst_idx /\ before.po_state.vs_inst_idx <= j` by decide_tac >>
  qpat_x_assum `!bb i j. _ ==> _` (qspecl_then [`bb`,`i`,`j`] mp_tac) >>
  (impl_tac >- gvs[]) >> strip_tac >>
  `before.po_inst.inst_opcode = ASSIGN` by
    (qpat_x_assum `revert_forward_pair _ _ _` mp_tac >>
     simp[revert_forward_pair_def] >> strip_tac >>
     first_x_assum (qspecl_then [`before.po_state.vs_inst_idx`,`before.po_inst`] mp_tac) >>
     simp[]) >>
  `REVERSE (TAKE (after.po_state.vs_inst_idx - SUC i)
      (DROP (SUC i) bb.bb_instructions)) =
    before.po_inst :: REVERSE (TAKE (before.po_state.vs_inst_idx - SUC i)
      (DROP (SUC i) bb.bb_instructions))` by
    (qpat_x_assum `get_instruction bb before.po_state.vs_inst_idx = SOME before.po_inst`
       mp_tac >> simp[get_instruction_def] >> strip_tac >>
     `before.po_state.vs_inst_idx - i =
       SUC (before.po_state.vs_inst_idx - SUC i)` by decide_tac >>
     `before.po_state.vs_inst_idx - SUC i < LENGTH (DROP (SUC i) bb.bb_instructions)` by
       simp[LENGTH_DROP] >>
     qpat_assum `before.po_state.vs_inst_idx - i = _`
       (fn th => once_rewrite_tac[th]) >>
     asm_simp_tac bool_ss [TAKE_SUC_BY_TAKE,REVERSE_SNOC] >>
     `before.po_state.vs_inst_idx - SUC i + SUC i =
       before.po_state.vs_inst_idx` by decide_tac >> simp[EL_DROP]) >>
  drule_all forward_assign_transport >>
  disch_then (qspec_then `before.po_taint` strip_assume_tac) >>
  drule_all contextCodegenRelPropsTheory.resolve_block_assigns_copy_cons >>
  strip_tac >>
  qexists_tac `opener` >> simp[instIdxIndepTheory.eval_op_inst_idx] >>
  qexistsl [`fuel'`,`post'`] >> first_assum ACCEPT_TAC
QED

Finalise forward_window_range_origin[local]

Theorem ptr_history_prefix_alias_eval[local]:
  ptr_observation_reachable vs C a /\ EVERY wf_function C.ctx_functions /\
  MEM bb a.po_fn.fn_blocks /\ bb.bb_label = a.po_state.vs_current_bb /\
  same_after_assigns (REVERSE (TAKE a.po_state.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p a.po_state = eval_operand q a.po_state
Proof
  simp[ptr_observation_reachable_def] >> strip_tac >>
  `EVERY (\f. ALL_DISTINCT (fn_labels f)) C.ctx_functions` by
    fs[EVERY_MEM, wf_function_def] >>
  drule_all frame_reachable_same_after_assigns_eval >> simp[]
QED

Theorem ptr_history_revert_copy_range[local]:
  copy.inst_opcode = RETURNDATACOPY /\ copy.inst_operands = [p;src;sz] /\
  step_inst fuel C copy s = OK post /\
  rev.inst_opcode = REVERT /\ rev.inst_operands = [p';sz'] /\
  eval_operand p' t = eval_operand p s /\ eval_operand sz' t = eval_operand sz s ==>
  source_memory_read_ranges rev t = source_memory_write_ranges copy s
Proof
  strip_tac >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[step_inst_non_invoke,step_inst_base_def,AllCaseEqs()] >> strip_tac >>
  simp[source_memory_read_ranges_def,memory_range_of_operands_def,
       codegenRelTheory.source_memory_write_ranges_def,codegenRelTheory.sized_source_write_range_def]
QED

(* The forwarding's REVERT reads only bytes its RETURNDATACOPY wrote: the copy
   untaints its destination range and the ASSIGNs between them leave memory
   taint alone. *)
Theorem ptr_chrono_forward_revert_range_clean:
  ptr_chrono_history vs C h a /\
  EVERY wf_function C.ctx_functions /\
  EVERY (\fn. EVERY inst_wf (fn_insts fn)) C.ctx_functions /\
  lookup_block a.po_state.vs_current_bb a.po_fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\ a.po_state.vs_inst_idx = j ==>
  DISJOINT (range_bytes (source_memory_read_ranges a.po_inst a.po_state))
    a.po_taint.t_mem
Proof
  strip_tac >>
  `i < j` by fs[revert_forward_pair_def] >>
  drule forward_window_range_origin >>
  disch_then (qspecl_then [`bb`,`i`,`j`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (qx_choose_then `opener` strip_assume_tac) >>
  drule ptr_chrono_history_reachable >> simp[EVERY_MEM] >> strip_tac >>
  `ptr_observation_reachable vs C opener` by simp[] >>
  `MEM a.po_fn C.ctx_functions` by
    (fs[ptr_observation_reachable_def] >> metis_tac[frame_alias_reachable_invariant]) >>
  `wf_function a.po_fn` by
    (qpat_assum `EVERY wf_function C.ctx_functions` (mp_tac o REWRITE_RULE [EVERY_MEM]) >>
     simp[]) >>
  `active_inst a.po_fn a.po_inst a.po_state` by
    (qpat_assum `ptr_observation_reachable vs C a` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     PURE_REWRITE_TAC [ptr_observation_reachable_def] >>
     simp[Once frame_reachable_cases] >> rpt strip_tac >> gvs[]) >>
  `get_instruction bb j = SOME a.po_inst` by
    (`get_instruction bb a.po_state.vs_inst_idx = SOME a.po_inst` suffices_by simp[] >>
     irule decodeStopReachTheory.active_inst_selected_block >>
     qexists_tac `a.po_fn` >> simp[] >> rpt strip_tac >>
     fs[wf_function_def,fn_labels_def] >> drule_all MEM_lookup_block >> simp[]) >>
  `MEM bb opener.po_fn.fn_blocks /\ bb.bb_label = opener.po_state.vs_current_bb` by
    metis_tac[lookup_block_MEM,lookup_block_label] >>
  `!p q. same_after_assigns (REVERSE (TAKE i bb.bb_instructions)) p q ==>
    eval_operand p opener.po_state = eval_operand q opener.po_state` by
    (rpt strip_tac >> irule ptr_history_prefix_alias_eval >>
     conj_tac >- (goal_assum (drule_at Any) >> simp[]) >>
     qexists_tac `bb` >> simp[]) >>
  qpat_x_assum `revert_forward_pair bb i j` mp_tac >> simp[revert_forward_pair_def] >> strip_tac >>
  `eval_operand p' a.po_state = eval_operand p opener.po_state /\
   eval_operand rds' a.po_state = eval_operand rds opener.po_state` by metis_tac[] >>
  `source_memory_read_ranges a.po_inst a.po_state =
   source_memory_write_ranges opener.po_inst opener.po_state` by
    (irule ptr_history_revert_copy_range >> goal_assum (drule_at Any) >> simp[] >>
     qexistsl [`C`,`fuel`,`post`] >> first_assum ACCEPT_TAC) >>
  simp[]
QED
