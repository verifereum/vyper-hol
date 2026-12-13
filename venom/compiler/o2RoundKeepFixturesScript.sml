Theory o2RoundKeepFixtures
Ancestors
  ptrDiscipline venomState venomInst

Definition kp_prefix_read_fn_def:
  kp_prefix_read_fn src = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 MLOAD [Lit 0w] ["m"]] ++
       (if src then [mk_inst 1 ADD [Lit 0w; Lit 0w] ["dead"]] else []) ++
       [mk_inst 2 AND [Var "m"; Lit 0w] ["z"];
        mk_inst 3 ASSERT [Var "z"] [];
        mk_inst 4 STOP [] []]|>]
End

Definition kp_prefix_read_context_def:
  kp_prefix_read_context src =
    mk_venom_context [kp_prefix_read_fn src] (SOME "entry")
End

Definition kp_dead_read_fn_def:
  kp_dead_read_fn src = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       (if src then [mk_inst 0 MLOAD [Lit 0w] ["dead"]] else []) ++
       [mk_inst 1 ASSERT [Lit 0w] [];
        mk_inst 2 STOP [] []]|>]
End

Definition kp_dead_read_context_def:
  kp_dead_read_context src =
    mk_venom_context [kp_dead_read_fn src] (SOME "entry")
End

Definition ae_window_fn_def:
  ae_window_fn = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 CALLDATALOAD [Lit 4w] ["x"];
        mk_inst 1 ASSIGN [Var "x"] ["y"];
        mk_inst 2 MLOAD [Var "y"] ["m"];
        mk_inst 3 LT [Var "m"; Var "x"] ["z"];
        mk_inst 4 ASSERT [Var "z"] [];
        mk_inst 5 STOP [] []]|>]
End

Definition ae_window_xblock_entry_fn_def:
  ae_window_xblock_entry_fn = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 CALLDATALOAD [Lit 4w] ["x"];
        mk_inst 1 ASSIGN [Var "x"] ["y"];
        mk_inst 2 JMP [Label "b"] []]|>;
     <|bb_label := "b"; bb_instructions :=
       [mk_inst 3 MLOAD [Var "y"] ["m"];
        mk_inst 4 LT [Var "m"; Var "y"] ["z"];
        mk_inst 5 ASSERT [Var "z"] [];
        mk_inst 6 STOP [] []]|>]
End

Definition ae_window_xblock_fn_def:
  ae_window_xblock_fn = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 CALLDATALOAD [Lit 4w] ["x"]; mk_inst 1 JMP [Label "a"] []]|>;
     <|bb_label := "a"; bb_instructions :=
       [mk_inst 2 ASSIGN [Var "x"] ["y"]; mk_inst 3 JMP [Label "b"] []]|>;
     <|bb_label := "b"; bb_instructions :=
       [mk_inst 4 MLOAD [Var "y"] ["m"]; mk_inst 5 LT [Var "m"; Var "y"] ["z"];
        mk_inst 6 ASSERT [Var "z"] []; mk_inst 7 STOP [] []]|>]
End
