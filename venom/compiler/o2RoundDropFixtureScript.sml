Theory o2RoundDropFixture
Ancestors
  ptrDiscipline venomState venomInst finite_map list

Definition rf_fn_def:
  rf_fn src = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [mk_inst 0 ALLOCA [Lit 0w] ["p"]] ++
       (if src then [mk_inst 1 ALLOCA [Lit 32w] ["dead"]] else []) ++
       [mk_inst 2 ALLOCA [Lit 32w] ["q"];
        mk_inst 3 CALLDATACOPY [Var "q"; Lit 0w; Lit 32w] [];
        mk_inst 4 RETURNDATACOPY [Var "p"; Lit 0w; Lit 32w] [];
        mk_inst 5 REVERT [Var "p"; Lit 32w] []]|>]
End

Definition rf_context_def:
  rf_context src = mk_venom_context [rf_fn src] (SOME "entry")
End

Definition rf_start_def:
  rf_start = init_venom_state "entry" with
    <|vs_labels := FEMPTY |+ ("code_end", 0w);
      vs_returndata := REPLICATE 32 1w|>
End
