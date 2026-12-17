Theory dftCreateHaltSingleUsePrograms
Ancestors
  dftCreateHaltBlockProbe dftDefs venomInst venomExecSemantics venomState words list
Libs
  wordsLib

Definition single_use_a_def:
  single_use_a =
    [mk_inst 6 ASSIGN [Lit 0w] ["1"];
     mk_inst 7 ASSIGN [Lit 0w] ["2"];
     mk_inst 8 ASSIGN [Lit 0w] ["3"];
     mk_inst 0 CREATE [Var "3"; Var "2"; Var "1"] ["created"];
     mk_inst 9 ASSIGN [Lit 64w] ["4"];
     mk_inst 1 MLOAD [Var "4"] ["word"];
     mk_inst 10 ASSIGN [Lit 0w] ["5"];
     mk_inst 2 MUL [Var "word"; Var "5"] ["zero"];
     mk_inst 3 ASSERT [Var "zero"] [];
     mk_inst 11 ASSIGN [Lit 0w] ["6"];
     mk_inst 12 ASSIGN [Lit 0w] ["7"];
     mk_inst 13 ASSIGN [Lit 0w] ["8"];
     mk_inst 4 CREATE [Var "8"; Var "7"; Var "6"] ["last"];
     mk_inst 5 STOP [] []]
End

Definition single_use_b_def:
  single_use_b =
    [mk_inst 7 ASSIGN [Lit 0w] ["1"];
     mk_inst 8 ASSIGN [Lit 0w] ["2"];
     mk_inst 9 ASSIGN [Lit 0w] ["3"];
     mk_inst 0 CREATE [Var "3"; Var "2"; Var "1"] ["created"];
     mk_inst 10 ASSIGN [Var "created"] ["4"];
     mk_inst 1 ASSERT [Var "4"] [];
     mk_inst 11 ASSIGN [Lit 64w] ["5"];
     mk_inst 2 MLOAD [Var "5"] ["word"];
     mk_inst 12 ASSIGN [Var "created"] ["6"];
     mk_inst 3 MUL [Var "word"; Var "6"] ["product"];
     mk_inst 13 ASSIGN [Lit 0w] ["7"];
     mk_inst 4 MUL [Var "product"; Var "7"] ["zero"];
     mk_inst 5 ASSERT [Var "zero"] [];
     mk_inst 6 STOP [] []]
End

Definition single_use_c_def:
  single_use_c =
    [mk_inst 6 ASSIGN [Lit 0w] ["1"];
     mk_inst 7 ASSIGN [Lit 0w] ["2"];
     mk_inst 8 ASSIGN [Lit 0w] ["3"];
     mk_inst 0 CREATE [Var "3"; Var "2"; Var "1"] ["created"];
     mk_inst 9 ASSIGN [Lit 64w] ["4"];
     mk_inst 1 MLOAD [Var "4"] ["word"];
     mk_inst 10 ASSIGN [Lit 0w] ["5"];
     mk_inst 2 MUL [Var "word"; Var "5"] ["zero"];
     mk_inst 3 ASSERT [Var "zero"] [];
     mk_inst 4 ASSIGN [Var "created"] ["last"];
     mk_inst 5 STOP [] []]
End

Definition single_use_d_def:
  single_use_d =
    [mk_inst 9 ASSIGN [Lit 0w] ["1"];
     mk_inst 10 ASSIGN [Lit 0w] ["2"];
     mk_inst 11 ASSIGN [Lit 0w] ["3"];
     mk_inst 0 CREATE [Var "3"; Var "2"; Var "1"] ["created"];
     mk_inst 12 ASSIGN [Lit 64w] ["4"];
     mk_inst 1 MLOAD [Var "4"] ["plain"];
     mk_inst 13 ASSIGN [Lit 1w] ["5"];
     mk_inst 2 OR [Var "plain"; Var "5"] ["nonzero"];
     mk_inst 3 ASSERT [Var "nonzero"] [];
     mk_inst 14 ASSIGN [Lit 32w] ["6"];
     mk_inst 4 MLOAD [Var "6"] ["word"];
     mk_inst 15 ASSIGN [Lit 0w] ["7"];
     mk_inst 5 MUL [Var "word"; Var "7"] ["zero"];
     mk_inst 6 ASSERT [Var "zero"] [];
     mk_inst 16 ASSIGN [Lit 0w] ["8"];
     mk_inst 17 ASSIGN [Lit 0w] ["9"];
     mk_inst 18 ASSIGN [Lit 0w] ["10"];
     mk_inst 7 CREATE [Var "10"; Var "9"; Var "8"] ["last"];
     mk_inst 8 STOP [] []]
End

Definition single_use_window_def:
  single_use_window =
    [mk_inst 10 ASSIGN [Lit 64w] ["1"];
     mk_inst 0 MLOAD [Var "1"] ["k"];
     mk_inst 11 ASSIGN [Lit 0w] ["2"];
     mk_inst 12 ASSIGN [Var "k"] ["3"];
     mk_inst 1 MUL [Var "3"; Var "2"] ["k0"];
     mk_inst 2 ASSERT [Var "k0"] [];
     mk_inst 13 ASSIGN [Lit 0w] ["4"];
     mk_inst 14 ASSIGN [Lit 0w] ["5"];
     mk_inst 15 ASSIGN [Lit 0w] ["6"];
     mk_inst 3 CREATE [Var "6"; Var "5"; Var "4"] ["created"];
     mk_inst 16 ASSIGN [Lit 32w] ["7"];
     mk_inst 4 MLOAD [Var "7"] ["m"];
     mk_inst 17 ASSIGN [Lit 1w] ["8"];
     mk_inst 18 ASSIGN [Var "m"] ["9"];
     mk_inst 5 OR [Var "9"; Var "8"] ["nonzero"];
     mk_inst 6 ASSERT [Var "nonzero"] [];
     mk_inst 19 ASSIGN [Var "k"] ["10"];
     mk_inst 20 ASSIGN [Var "m"] ["11"];
     mk_inst 7 ADD [Var "11"; Var "10"] ["mixed"];
     mk_inst 8 ASSERT [Var "mixed"] [];
     mk_inst 9 STOP [] []]
End

Definition single_use_hoisted_def:
  single_use_hoisted =
    [mk_inst 11 ASSIGN [Lit 64w] ["1"];
     mk_inst 0 MLOAD [Var "1"] ["k"];
     mk_inst 12 ASSIGN [Lit 0w] ["2"];
     mk_inst 13 ASSIGN [Var "k"] ["3"];
     mk_inst 1 MUL [Var "3"; Var "2"] ["k0"];
     mk_inst 2 ASSERT [Var "k0"] [];
     mk_inst 14 ASSIGN [Lit 0w] ["4"];
     mk_inst 15 ASSIGN [Lit 0w] ["5"];
     mk_inst 16 ASSIGN [Lit 0w] ["6"];
     mk_inst 3 CREATE [Var "6"; Var "5"; Var "4"] ["created"];
     mk_inst 17 ASSIGN [Lit 32w] ["7"];
     mk_inst 4 MLOAD [Var "7"] ["m"];
     mk_inst 18 ASSIGN [Lit 1w] ["8"];
     mk_inst 19 ASSIGN [Var "m"] ["9"];
     mk_inst 5 OR [Var "9"; Var "8"] ["nonzero"];
     mk_inst 6 ASSERT [Var "nonzero"] [];
     mk_inst 20 ASSIGN [Var "k"] ["10"];
     mk_inst 21 ASSIGN [Var "m"] ["11"];
     mk_inst 7 ADD [Var "11"; Var "10"] ["mixed"];
     mk_inst 8 ASSERT [Var "mixed"] [];
     mk_inst 22 ASSIGN [Lit 0w] ["12"];
     mk_inst 23 ASSIGN [Lit 0w] ["13"];
     mk_inst 24 ASSIGN [Lit 0w] ["14"];
     mk_inst 9 CREATE [Var "14"; Var "13"; Var "12"] ["last"];
     mk_inst 10 STOP [] []]
End

Theorem single_use_a_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn single_use_a)).fn_blocks).bb_instructions =
    [9; 1; 10; 2; 3; 6; 7; 8; 0; 11; 12; 13; 4; 5]
Proof
  EVAL_TAC
QED

Theorem single_use_b_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn single_use_b)).fn_blocks).bb_instructions =
    [7; 8; 9; 0; 10; 1; 12; 11; 2; 3; 13; 4; 5; 6]
Proof
  EVAL_TAC
QED

Theorem single_use_c_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn single_use_c)).fn_blocks).bb_instructions =
    [9; 1; 10; 2; 3; 6; 7; 8; 0; 4; 5]
Proof
  EVAL_TAC
QED

Theorem single_use_d_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn single_use_d)).fn_blocks).bb_instructions =
    [12; 1; 13; 2; 3; 14; 4; 15; 5; 6; 9; 10; 11; 0; 16; 17; 18; 7; 8]
Proof
  EVAL_TAC
QED

Theorem single_use_window_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn single_use_window)).fn_blocks).bb_instructions =
    [10; 0; 12; 11; 1; 2; 13; 14; 15; 3; 16; 4; 18; 17; 5; 6; 19; 20; 7; 8; 9]
Proof
  EVAL_TAC
QED

Theorem single_use_hoisted_order:
  MAP (\i. i.inst_id) (HD (dft_fn (probe_fn single_use_hoisted)).fn_blocks).bb_instructions =
    [11; 0; 13; 12; 1; 2; 17; 4; 19; 18; 5; 6; 20; 21; 7; 8; 14; 15; 16; 3; 22; 23; 24; 9; 10]
Proof
  EVAL_TAC
QED

fun block_end fn_tm =
  ``case run_block 1 (probe_ctx ^fn_tm) (HD (^fn_tm).fn_blocks) (probe_initial F) of
      Abort why state => SOME (why, state.vs_inst_idx)
    | OK _ => NONE
    | Halt _ => NONE
    | IntRet _ _ => NONE
    | Error _ => NONE``;

fun block_ends input (source, scheduled) =
  mk_conj
    (mk_eq (block_end ``probe_fn ^input``, source),
     mk_eq (block_end ``dft_fn (probe_fn ^input)``, scheduled));

val or_one = wordsLib.WORD_DECIDE ``!(w:256 word). w || 1w <> 0w``;

val end_tac =
  conj_tac >> EVAL_TAC >>
  simp[WORD_MULT_CLAUSES, WORD_OR_CLAUSES, dimword_def, or_one] >> EVAL_TAC;

Theorem single_use_a_ends:
  ^(block_ends ``single_use_a``
    (``SOME (ExHalt_abort, 3:num)``, ``SOME (Revert_abort, 4:num)``))
Proof
  end_tac
QED

Theorem single_use_b_ends:
  ^(block_ends ``single_use_b``
    (``SOME (ExHalt_abort, 3:num)``, ``SOME (ExHalt_abort, 3:num)``))
Proof
  end_tac
QED

Theorem single_use_c_ends:
  ^(block_ends ``single_use_c``
    (``SOME (ExHalt_abort, 3:num)``, ``SOME (Revert_abort, 4:num)``))
Proof
  end_tac
QED

Theorem single_use_d_ends:
  ^(block_ends ``single_use_d``
    (``SOME (ExHalt_abort, 3:num)``, ``SOME (Revert_abort, 9:num)``))
Proof
  end_tac
QED

Theorem single_use_window_ends:
  ^(block_ends ``single_use_window``
    (``SOME (Revert_abort, 5:num)``, ``SOME (Revert_abort, 5:num)``))
Proof
  end_tac
QED

Theorem single_use_hoisted_ends:
  ^(block_ends ``single_use_hoisted``
    (``SOME (Revert_abort, 5:num)``, ``SOME (Revert_abort, 5:num)``))
Proof
  end_tac
QED
