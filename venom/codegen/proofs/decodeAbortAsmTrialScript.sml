Theory decodeAbortAsmTrial
Ancestors
  decodeAbortDefs venomExecSemantics venomState venomInst venomEffects
  venomWf finite_map pred_set list rich_list arithmetic

Triviality update_var_same_value:
  ?prior. update_var out prior (update_var out value st) = update_var out value st
Proof
  qexists_tac `value` >> simp[update_var_def, FUPDATE_EQ]
QED

Triviality decode_read_output:
  inst_wf inst /\ decode_prefix_opcode inst.inst_opcode /\
  ~operand_only_opcode inst.inst_opcode /\ inst.inst_outputs = [out] /\
  step_inst_base inst st = OK next ==>
  ?value. update_var out value next = next
Proof
  Cases_on `inst.inst_opcode` >>
  simp[operand_only_opcode_def] >>
  simp[decode_prefix_opcode_def, is_terminator_def, is_alloca_op_def,
       is_raw_fmp_opcode_def, is_pseudo_def, write_effects_def, all_effects_def,
       empty_effects_def] >>
  simp[inst_wf_def, step_inst_base_opcode_eqs] >>
  simp[exec_read0_def, exec_read1_def, exec_gas_def, AllCaseEqs()] >>
  strip_tac >> gvs[] >>
  MATCH_ACCEPT_TAC (GEN_ALL update_var_same_value)
QED

Triviality decode_prefix_noninvoke:
  decode_prefix_opcode op ==> op <> INVOKE /\ ~is_terminator op
Proof
  rw[decode_prefix_opcode_def] >> CCONTR_TAC >>
  gvs[write_effects_def, all_effects_def]
QED

Theorem decode_abort_suffix_exec_block:
  !suffix st.
    DROP st.vs_inst_idx bb.bb_instructions = suffix /\
    EVERY inst_wf suffix /\ decode_abort_run suffix st ==>
    ?post. exec_block fuel ctx bb st = Abort Revert_abort post /\
           post.vs_returndata = []
Proof
  Induct >- simp[decode_abort_run_def] >> rpt gen_tac >> strip_tac >>
  `st.vs_inst_idx < LENGTH bb.bb_instructions` by
    (qpat_assum `DROP _ _ = _::_` (mp_tac o AP_TERM ``LENGTH:instruction list -> num``) >>
     simp[LENGTH_DROP] >> decide_tac) >>
  `get_instruction bb st.vs_inst_idx = SOME h /\
   DROP (SUC st.vs_inst_idx) bb.bb_instructions = suffix` by
    (drule DROP_EL_CONS >> fs[get_instruction_def, ADD1]) >>
  simp[Once exec_block_def] >>
  qpat_x_assum `decode_abort_run (h::suffix) st` mp_tac >>
  simp[decode_abort_run_def] >> strip_tac
  >- (gvs[decode_fault_at_def, step_inst_non_invoke, step_inst_base_opcode_eqs] >>
      simp[revert_state_def, set_returndata_def]) >>
  drule decode_prefix_noninvoke >> strip_tac >>
  simp[step_inst_non_invoke] >> first_x_assum irule >> gs[] >>
  Cases_on `h.inst_outputs = [] \/ operand_only_opcode h.inst_opcode` >> gvs[] >>
  drule_all decode_read_output >> strip_tac >> metis_tac[]
QED
