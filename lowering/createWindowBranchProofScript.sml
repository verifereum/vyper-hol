Theory createWindowBranchProof
Ancestors
  createWindowTrial createWindowBranchTrial createWindowBranchCert createWindowBranchSamples
  createWindowStraightTrial createWindowLocalReads venomInst venomState venomExecSemantics
  venomEffects venomExecProofs ptrDiscipline unitMemInv unitTransformDefs codegenRel
  contextCodegenRel stateRelProj exprLoweringProps loweringStateRelDefs compileEnv
  vyperState bodyPtrDefs finite_map pred_set words arithmetic list pair

Definition branch_trial_word_def:
  branch_trial_word p G tn s <=>
    ptr_covers G tn p s 32 /\
    ?a. lookup_var p s = SOME a /\ w2n a + 32 <= s.vs_alloca_next
End

Triviality branch_trial_local_word:
  stmt_state_rel H ctx func cenv cx es s /\ ghost_inv_at D lo d cenv cx es G tn s /\
  lookup_scopes name es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) cap) /\ 32 <= cap ==>
  branch_trial_word p G tn s
Proof
  strip_tac >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  drule_all create_window_local_resources >> strip_tac >>
  simp[branch_trial_word_def, ptr_covers_def] >>
  fs[ptr_covers_def] >> metis_tac[LESS_EQ_TRANS, LESS_EQ_MONO_ADD_EQ]
QED

Triviality branch_trial_sound:
  branch_window_started
    (\G tn fn x w. raw_mem_ok ctx fn x w /\ ptr_state_ok lo G tn fn x w)
    func PG s G0 tn0 ==>
  branch_create_window_ok
    (\G tn fn x w. raw_mem_ok ctx fn x w /\
                   (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
    (\G tn fn w. ~decode_stop G tn fn w) func PG G0 tn0 s
Proof
  drule branch_window_cert_sound >>
  simp[branch_create_window_ok_def] >> metis_tac[]
QED

val opcode_ss =
  [window_successor_def, window_dependent_def, window_write_effects_def,
   inst_uses_def, operand_vars_def, operand_var_def, get_successors_def, get_label_def,
   read_effects_def, write_effects_def, all_effects_def, empty_effects_def,
   is_terminator_def, is_pseudo_def, INSERT_UNION, INSERT_DIFF, DISJOINT_INSERT, IN_DIFF]

val entry_ss =
  [branch_window_inst_def, create_branch_entry_lookup,
   window_eval_phis_def, window_phi_skipped_def, phi_outputs_def,
   phi_prefix_length_def, entry_taint_vars_def, phis_taint_def,
   entry_prov_def, phis_prov_def, DRESTRICT_UNIV, jump_to_def,
   DISJOINT_INSERT, FDOM_DRESTRICT, IN_INTER, IN_COMPL, get_instruction_def]

val exec_ss =
  [step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def,
   lookup_var_def, update_var_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, IN_COMPL]

val ghost_ss =
  [step_prov_def, set_prov_def, out_prov_def, step_taint_def, set_var_taint_def,
   op_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, IN_COMPL,
   lookup_var_def, update_var_def]

val cert_ss = List.tabulate (7, fn i =>
  SIMP_RULE (srw_ss ()) [] (Q.INST [`n` |-> numSyntax.term_of_int i]
    (CONJUNCT2 branch_window_cert_def)))

fun start_cert fuel code =
  irule branch_trial_sound >>
  simp[branch_window_started_def, branch_window_inst_def, create_branch_entry_lookup, code] >>
  qexists_tac (Term [QUOTE (Int.toString fuel)])

fun cursor code = simp (cert_ss @ [code] @ entry_ss @ opcode_ss @ exec_ss)

val word_row =
  irule create_window_covered_word >> simp[ptr_covers_def] >>
  simp (ghost_ss @ [PULL_EXISTS])

val alloca_row =
  irule straight_window_pure_row >>
  simp[source_memory_read_ranges_def, source_memory_write_ranges_def,
       mem_read_ops_def, mem_write_ops_def]

Theorem create_local_compiled_window:
  func.fn_blocks = create_local_blocks /\ s.vs_current_bb = "fn_f" /\
  s.vs_inst_idx = 38 /\ stmt_state_rel H ctx func cenv cx es s /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  !rs. branch_create_window_ok
    (\G tn fn x w. raw_mem_ok ctx fn x w /\
                   (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
    (\G tn fn w. ~decode_stop G tn fn w) func PG G0 tn0 (s with vs_gas_readings := rs)
Proof
  strip_tac >> gen_tac >>
  drule stmt_state_rel_alloca_room >> strip_tac >>
  drule alloca_room_next_lt >> strip_tac >>
  start_cert 5 create_local_code >>
  cursor create_local_code >>
  conj_tac >- alloca_row >>
  Cases_on `FLOOKUP s.vs_allocas 41` >>
  simp (exec_alloca_def :: entry_ss @ exec_ss @ opcode_ss @ cert_ss @ [create_local_code]) >>
  PairCases_on `x` >>
  simp (exec_alloca_def :: entry_ss @ exec_ss @ opcode_ss @ cert_ss @ [create_local_code])
QED

Theorem create_storage_compiled_window:
  func.fn_blocks = create_storage_blocks /\ s.vs_current_bb = "fn_f" /\
  s.vs_inst_idx = 37 /\ stmt_state_rel H ctx func cenv cx es s /\
  ghost_inv_at D lo d cenv cx es G0 tn0 s /\
  lookup_scopes "i" es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars "i" = SOME (PtrVar (Var "%10") cap) /\ 32 <= cap /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  !rs. branch_create_window_ok
    (\G tn fn x w. raw_mem_ok ctx fn x w /\
                   (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
    (\G tn fn w. ~decode_stop G tn fn w) func PG G0 tn0 (s with vs_gas_readings := rs)
Proof
  strip_tac >> gen_tac >>
  drule stmt_state_rel_alloca_room >> strip_tac >>
  drule alloca_room_next_lt >> strip_tac >>
  drule_all branch_trial_local_word >> strip_tac >>
  gvs (branch_trial_word_def :: ptr_covers_def :: ghost_ss) >>
  start_cert 5 create_storage_code >>
  cursor create_storage_code >>
  rpt conj_tac
  >- alloca_row
  >- (Cases_on `FLOOKUP s.vs_allocas 40` >>
      simp (exec_alloca_def :: entry_ss @ exec_ss @ opcode_ss @ cert_ss @ [create_storage_code]) >>
      PairCases_on `x` >>
      simp (exec_alloca_def :: entry_ss @ exec_ss @ opcode_ss @ cert_ss @ [create_storage_code]))
  >- word_row
QED

Theorem create_if_compiled_window:
  func.fn_blocks = create_if_blocks /\ s.vs_current_bb = "fn_f" /\
  s.vs_inst_idx = 37 /\ stmt_state_rel H ctx func cenv cx es s /\
  ghost_inv_at D lo d cenv cx es G0 tn0 s /\
  lookup_scopes "i" es.scopes = SOME i /\ lookup_scopes "j" es.scopes = SOME j /\
  lookup_scopes "flag" es.scopes = SOME flag /\
  FLOOKUP cenv.ce_vars "i" = SOME (PtrVar (Var "%10") cap_i) /\ 32 <= cap_i /\
  FLOOKUP cenv.ce_vars "j" = SOME (PtrVar (Var "%13") cap_j) /\ 32 <= cap_j /\
  FLOOKUP cenv.ce_vars "flag" = SOME (PtrVar (Var "%16") cap_flag) /\ 32 <= cap_flag /\
  w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  !rs. branch_create_window_ok
    (\G tn fn x w. raw_mem_ok ctx fn x w /\
                   (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
    (\G tn fn w. ~decode_stop G tn fn w) func PG G0 tn0 (s with vs_gas_readings := rs)
Proof
  strip_tac >> gen_tac >>
  drule stmt_state_rel_alloca_room >> strip_tac >>
  drule alloca_room_next_lt >> strip_tac >>
  drule_all_then strip_assume_tac (Q.INST [`name` |-> `"i"`] branch_trial_local_word) >>
  drule_all_then strip_assume_tac (Q.INST [`name` |-> `"j"`] branch_trial_local_word) >>
  drule_all_then strip_assume_tac (Q.INST [`name` |-> `"flag"`] branch_trial_local_word) >>
  gvs (branch_trial_word_def :: ptr_covers_def :: ghost_ss) >>
  start_cert 7 create_if_code >>
  cursor create_if_code >>
  conj_tac >- word_row >>
  rpt (COND_CASES_TAC >> cursor create_if_code) >>
  word_row
QED
