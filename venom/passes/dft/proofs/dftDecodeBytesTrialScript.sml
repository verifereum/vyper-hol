Theory dftDecodeBytesTrial
Ancestors
  decodeAbortDefs dftDefs list venomExecSemantics venomInst venomState
  finite_map words
Libs
  stepInstBaseLib

Definition dft_decode_read_block_def:
  dft_decode_read_block read = <| bb_label := "entry";
    bb_instructions :=
      [mk_inst 0 ALLOCA [Lit 32w] ["q"];
       read;
       mk_inst 2 ADD [Var "q"; Lit 32w] ["a"];
       mk_inst 3 MLOAD [Var "a"] ["x"];
       mk_inst 4 EQ [Var "x"; Var "x"] ["t"];
       mk_inst 5 AND [Var "t"; Var "g"] ["ok"];
       mk_inst 6 ASSERT [Var "ok"] [];
       mk_inst 7 STOP [] []] |>
End

val decode_read_orders =
  EVAL ``MAP (\read. MAP inst_id
    (dft_block [] (dft_decode_read_block read)).bb_instructions)
    [mk_inst 1 GAS [] ["g"]; mk_inst 1 CALLER [] ["g"];
     mk_inst 1 SLOAD [Lit k] ["g"]; mk_inst 1 MLOAD [Var "q"] ["g"]]``;
val _ = print ("DFT decode read orders: " ^
               Parse.thm_to_string decode_read_orders ^ "\n");

Definition dft_decode_read_scheduled_def:
  dft_decode_read_scheduled read = <| bb_label := "entry";
    bb_instructions :=
      [mk_inst 0 ALLOCA [Lit 32w] ["q"];
       mk_inst 2 ADD [Var "q"; Lit 32w] ["a"];
       mk_inst 3 MLOAD [Var "a"] ["x"];
       mk_inst 4 EQ [Var "x"; Var "x"] ["t"];
       read;
       mk_inst 5 AND [Var "g"; Var "t"] ["ok"];
       mk_inst 6 ASSERT [Var "ok"] [];
       mk_inst 7 STOP [] []] |>
End

Theorem dft_decode_moved_read_schedule:
  dft_block [] (dft_decode_read_block (mk_inst 1 GAS [] ["g"])) =
    dft_decode_read_scheduled (mk_inst 1 GAS [] ["g"]) /\
  dft_block [] (dft_decode_read_block (mk_inst 1 CALLER [] ["g"])) =
    dft_decode_read_scheduled (mk_inst 1 CALLER [] ["g"]) /\
  (!k. dft_block [] (dft_decode_read_block (mk_inst 1 SLOAD [Lit k] ["g"])) =
    dft_decode_read_scheduled (mk_inst 1 SLOAD [Lit k] ["g"]))
Proof
  EVAL_TAC >> simp[]
QED

Theorem dft_decode_site_read_schedule:
  dft_block [] (dft_decode_read_block (mk_inst 1 MLOAD [Var "q"] ["g"])) =
    dft_decode_read_block (mk_inst 1 MLOAD [Var "q"] ["g"])
Proof
  EVAL_TAC
QED

(* The first n successful nonterminating steps of exec_block. *)
Definition dft_decode_read_prefix_def:
  (dft_decode_read_prefix 0 bb s = SOME s) /\
  (dft_decode_read_prefix (SUC n) bb s =
    case get_instruction bb s.vs_inst_idx of
      NONE => NONE
    | SOME i =>
        if is_terminator i.inst_opcode \/ i.inst_opcode = INVOKE then NONE
        else
          case step_inst_base i s of
            OK next =>
              dft_decode_read_prefix n bb (next with vs_inst_idx := SUC s.vs_inst_idx)
          | _ => NONE)
End

Definition dft_decode_read_preserved_def:
  dft_decode_read_preserved n read P fn s <=>
    !s1.
      s.vs_inst_idx = 0 /\
      dft_decode_read_prefix 3 (dft_decode_read_block read) s = SOME s1 /\
      decode_abort_off P (fn with fn_blocks := [dft_decode_read_block read]) s1 ==>
      ?t1.
        dft_decode_read_prefix n (dft_block [] (dft_decode_read_block read)) s = SOME t1 /\
        decode_abort_off P
          (fn with fn_blocks := [dft_block [] (dft_decode_read_block read)]) t1
End

Triviality decode_read_prefix_opcodes:
  decode_prefix_opcode MLOAD /\ decode_prefix_opcode EQ /\
  decode_prefix_opcode GAS /\ decode_prefix_opcode CALLER /\
  decode_prefix_opcode SLOAD /\ decode_prefix_opcode AND /\
  decode_prefix_opcode ASSERT /\ ~decode_prefix_opcode STOP /\
  ~is_terminator ALLOCA /\ ~is_terminator GAS /\ ~is_terminator CALLER /\
  ~is_terminator SLOAD /\ ~is_terminator ADD
Proof
  EVAL_TAC
QED

val decode_read_simps =
  map stepInstBaseLib.simp_opcode_clause
    [``ALLOCA``, ``ADD``, ``MLOAD``, ``EQ``, ``AND``, ``ASSERT``, ``GAS``, ``CALLER``, ``SLOAD``] @
  [decode_read_prefix_opcodes, mk_inst_def, decode_fault_at_def,
   exec_read0_def, exec_read1_def, exec_pure2_def, bool_to_word_def,
   eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE];

Theorem dft_decode_moved_reads:
  !read P fn s.
    (read = mk_inst 1 GAS [] ["g"] \/ read = mk_inst 1 CALLER [] ["g"] \/
     (?k. read = mk_inst 1 SLOAD [Lit k] ["g"])) ==>
    dft_decode_read_preserved 2 read P fn s
Proof
  rpt strip_tac >>
  simp[dft_decode_read_preserved_def, dft_decode_moved_read_schedule] >>
  gen_tac >> strip_tac >>
  Cases_on `step_inst_base (mk_inst 0 ALLOCA [Lit 32w] ["q"]) s` >>
  gvs[dft_decode_read_block_def, dft_decode_read_scheduled_def,
      numLib.SUC_RULE dft_decode_read_prefix_def, get_instruction_def,
      mk_inst_def, decode_read_prefix_opcodes] >>
  rename1 `step_inst_base _ s = OK allocated` >>
  Cases_on `FLOOKUP allocated.vs_vars "q"` >>
  Cases_on `allocated.vs_gas_readings` >>
  gvs ([exec_gas_def, sload_def, contract_storage_def] @
       decode_read_simps) >>
  gvs[decode_abort_off_def, lookup_block_def, FIND_thm, DROP_compute] >>
  gvs (decode_abort_run_def :: exec_gas_def :: decode_read_simps) >>
  gvs[sload_def, contract_storage_def, WORD_AND_COMM] >>
  first_assum ACCEPT_TAC
QED

Theorem dft_decode_site_read:
  !P fn s.
    dft_decode_read_preserved 3 (mk_inst 1 MLOAD [Var "q"] ["g"]) P fn s
Proof
  simp[dft_decode_read_preserved_def, dft_decode_site_read_schedule] >>
  metis_tac[]
QED
