Theory decodeAbortFocusTrial
Ancestors
  decodeAbortDefs dftGasOracleDefs o1PassContract venomExecSemantics
  venomState venomInst venomEffects finite_map list

Definition decode_read_trial_fn_def:
  decode_read_trial_fn addr =
    mk_raw_function "entry"
      [<|bb_label := "entry";
         bb_instructions :=
           [mk_inst 0 MLOAD [Lit addr] ["loaded"];
            mk_inst 1 GAS [] ["reading"];
            mk_inst 2 ASSERT [Lit 0w] [];
            mk_inst 3 STOP [] []]|>]
End

Definition decode_read_trial_ctx_def:
  decode_read_trial_ctx addr =
    mk_venom_context [decode_read_trial_fn addr] (SOME "entry")
End

Theorem decode_read_trial_prefix:
  in_decode_abort_prefix (decode_read_trial_fn addr)
    (s with <|vs_current_bb := "entry"; vs_inst_idx := 0|>)
Proof
  Cases_on `s.vs_gas_readings` >>
  simp[in_decode_abort_prefix_def, decode_read_trial_fn_def,
       mk_raw_function_def, lookup_block_def, FIND_thm, decode_abort_run_def,
       decode_fault_at_def, decode_prefix_opcode_def, operand_only_opcode_def,
       mk_inst_def, is_terminator_def, write_effects_def, empty_effects_def,
       is_alloca_op_def,
       is_raw_fmp_opcode_def, is_pseudo_def, step_inst_base_opcode_eqs,
       exec_read1_def, eval_operand_def, exec_gas_def]
QED

val entry_simps =
  [decode_read_trial_ctx_def, decode_read_trial_fn_def, mk_venom_context_def,
   mk_raw_function_def, lookup_block_def, lookup_function_def, FIND_thm,
   fn_entry_label_def, entry_block_def, eval_phis_def, phi_prefix_length_def,
   mk_inst_def];

val instruction_simps =
  [get_instruction_def, step_inst_base_opcode_eqs, exec_read1_def,
   eval_operand_def, is_terminator_def, mk_inst_def];

Triviality trial_native_abort:
  ?post.
    run_context 1 (decode_read_trial_ctx addr)
      (s with vs_gas_readings := reading::rest) = Abort Revert_abort post /\
    lookup_var "reading" post = SOME reading /\ post.vs_returndata = []
Proof
  simp (run_context_def :: run_function_def :: entry_simps) >>
  simp (Once run_blocks_def :: entry_simps) >>
  ntac 3 (simp (Once exec_block_def :: step_inst_non_invoke ::
               exec_gas_def :: instruction_simps)) >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE, revert_state_def,
       set_returndata_def]
QED

Triviality trial_oracle_abort:
  ?post.
    ev_context orc 1 (decode_read_trial_ctx addr) s = Abort Revert_abort post /\
    lookup_var "reading" post = SOME (orc ([],1,1))
Proof
  simp (ev_context_def :: ev_function_def :: entry_simps) >>
  simp (Once ev_blocks_def :: entry_simps) >>
  ntac 3 (simp (Once ev_block_def :: Once ev_step_def ::
               ev_gas_def :: instruction_simps)) >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE, revert_state_def,
       set_returndata_def]
QED

Triviality gas_variant_lookup:
  gas_variant s t ==> lookup_var name s = lookup_var name t
Proof
  simp[gas_variant_def] >> disch_then SUBST1_TAC >> simp[lookup_var_def]
QED

Theorem decode_read_trial_no_shared_oracle:
  reading7 <> reading8 ==>
  ~(?orc.
    (!fuel. gas_res_rel
      (run_context fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading7] ++ [0w]))
      (ev_context orc fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading8]))) /\
    (!fuel. gas_res_rel
      (run_context fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading8]))
      (ev_context orc fuel (decode_read_trial_ctx addr)
        (s with vs_gas_readings := [reading8]))))
Proof
  strip_tac >> CCONTR_TAC >> gvs[] >>
  qpat_x_assum `!fuel. gas_res_rel _ _` (qspec_then `1` assume_tac) >>
  qpat_x_assum `!fuel. gas_res_rel _ _` (qspec_then `1` assume_tac) >>
  qspecl_then [`addr`, `s`, `reading7`, `[0w]`] strip_assume_tac
    (Q.GENL [`addr`, `s`, `reading`, `rest`] trial_native_abort) >>
  qspecl_then [`addr`, `s`, `reading8`, `[]`] strip_assume_tac
    (Q.GENL [`addr`, `s`, `reading`, `rest`] trial_native_abort) >>
  qspecl_then [`addr`, `s with vs_gas_readings := [reading8]`, `orc`]
    strip_assume_tac (Q.GENL [`addr`, `s`, `orc`] trial_oracle_abort) >>
  fs[gas_res_rel_def] >> metis_tac[gas_variant_lookup, optionTheory.SOME_11]
QED
