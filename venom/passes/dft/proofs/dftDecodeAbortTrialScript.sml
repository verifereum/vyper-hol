Theory dftDecodeAbortTrial
Ancestors
  decodeAbortDefs dftDefs dftScheduleOrder dftTopoSort dftWf
  finite_map list rich_list venomEffects venomExecSemantics venomInst
  venomState venomWf words
Libs
  stepInstBaseLib

Definition dft_sstore_witness_def:
  dft_sstore_witness = <| bb_label := "w";
    bb_instructions :=
      [mk_inst 0 MLOAD [Var "p"] ["x"];
       mk_inst 1 SSTORE [Lit 0w; Var "x"] [];
       mk_inst 2 LT [Var "x"; Var "n"] ["ok"];
       mk_inst 3 ASSERT [Var "ok"] [];
       mk_inst 4 STOP [] []] |>
End

Definition dft_gas_witness_def:
  dft_gas_witness = <| bb_label := "w";
    bb_instructions :=
      [mk_inst 0 GAS [] ["g"];
       mk_inst 1 MLOAD [Var "p"] ["x"];
       mk_inst 2 LT [Var "x"; Var "g"] ["ok"];
       mk_inst 3 ASSERT [Var "ok"] [];
       mk_inst 4 STOP [] []] |>
End

Triviality witness_opcodes:
  decode_prefix_opcode MLOAD /\ decode_prefix_opcode SSTORE /\
  decode_prefix_opcode LT /\ decode_prefix_opcode ASSERT /\
  ~decode_prefix_opcode STOP /\
  ~operand_only_opcode MLOAD /\ operand_only_opcode LT
Proof
  EVAL_TAC
QED

Triviality clamp_suffix:
  decode_abort_run
    [mk_inst 2 LT [Var "x"; Var "n"] ["ok"];
     mk_inst 3 ASSERT [Var "ok"] []; mk_inst 4 STOP [] []] s <=>
  ?x n. lookup_var "x" s = SOME x /\ lookup_var "n" s = SOME n /\
        w2n n <= w2n x
Proof
  Cases_on `lookup_var "x" s` >> Cases_on `lookup_var "n" s` >>
  simp[decode_abort_run_def, decode_fault_at_def, witness_opcodes,
       mk_inst_def, stepInstBaseLib.simp_opcode_clause ``LT``,
       stepInstBaseLib.simp_opcode_clause ``ASSERT``,
       exec_pure2_def, eval_operand_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, bool_to_word_def] >>
  gvs[lookup_var_def] >>
  rename1 `bool_to_word (w2n a < w2n b) = 0w` >>
  Cases_on `w2n a < w2n b` >> simp[bool_to_word_def] >> decide_tac
QED

Triviality clamp_after_load:
  decode_abort_run
    [mk_inst 1 SSTORE [Lit 0w; Var "x"] [];
     mk_inst 2 LT [Var "x"; Var "n"] ["ok"];
     mk_inst 3 ASSERT [Var "ok"] []; mk_inst 4 STOP [] []] s <=>
  ~s.vs_call_ctx.cc_static /\
  ?x n. lookup_var "x" s = SOME x /\ lookup_var "n" s = SOME n /\
        w2n n <= w2n x
Proof
  Cases_on `lookup_var "x" s` >> Cases_on `s.vs_call_ctx.cc_static` >>
  simp[Once decode_abort_run_def, decode_fault_at_def, witness_opcodes,
       mk_inst_def, stepInstBaseLib.simp_opcode_clause ``SSTORE``,
       eval_operands_def, eval_operand_def, exec_write2_def] >>
  simp[GSYM mk_inst_def, clamp_suffix, lookup_var_def, sstore_def] >>
  gvs[lookup_var_def]
QED

Triviality sstore_witness_run:
  decode_abort_run dft_sstore_witness.bb_instructions s <=>
  IS_SOME (lookup_var "p" s) /\ ~s.vs_call_ctx.cc_static /\
  !x:bytes32. ?n. lookup_var "n" s = SOME n /\ w2n n <= w2n x
Proof
  Cases_on `lookup_var "p" s` >>
  simp[dft_sstore_witness_def, Once decode_abort_run_def, decode_fault_at_def,
       witness_opcodes, mk_inst_def, stepInstBaseLib.simp_opcode_clause ``MLOAD``,
       eval_operand_def, exec_read1_def] >>
  simp[GSYM mk_inst_def, clamp_after_load, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, optionTheory.IS_SOME_EXISTS, FORALL_AND_THM]
QED

Theorem dft_block_decode_abort_clamp:
  (!s. lookup_var "n" s = SOME 0w /\ IS_SOME (lookup_var "p" s) /\
       ~s.vs_call_ctx.cc_static ==>
       decode_abort_run dft_sstore_witness.bb_instructions s) /\
  (!s. lookup_var "n" s = SOME (-1w) /\ lookup_var "p" s <> NONE ==>
       ~decode_abort_run dft_sstore_witness.bb_instructions s)
Proof
  simp[sstore_witness_run] >> rpt strip_tac >>
  disj2_tac >> qexists_tac `0w` >> simp[arithmeticTheory.LESS_EQ_0]
QED
