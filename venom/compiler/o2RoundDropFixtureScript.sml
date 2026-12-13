Theory o2RoundDropFixture
Ancestors
  ptrDiscipline venomExecSemantics venomState venomInst finite_map list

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

Definition rf_instruction_def:
  rf_instruction src k = EL k (HD (rf_fn src).fn_blocks).bb_instructions
End

Definition rf_state_def:
  (rf_state src 0 = rf_start) /\
  (rf_state src (SUC k) =
    case step_inst_base (rf_instruction src k) (rf_state src k) of
      OK s => s with vs_inst_idx := SUC k)
End

Definition rf_prov_at_def:
  (rf_prov_at src 0 = FEMPTY) /\
  (rf_prov_at src (SUC k) =
    step_prov [] (rf_prov_at src k) (rf_instruction src k) (rf_state src (SUC k)))
End

Definition rf_taint_at_def:
  (rf_taint_at src 0 = entry_taint) /\
  (rf_taint_at src (SUC k) =
    step_taint (rf_instruction src k) (rf_state src k)
      (rf_state src (SUC k)) (rf_taint_at src k))
End

Definition rf_fn'_def:
  rf_fn' = rf_fn F
End

Definition rf_revert_def:
  rf_revert = rf_instruction F 4
End

Definition rf_at_revert_def:
  rf_at_revert = rf_state F 4
End

Definition rf_prov_def:
  rf_prov = rf_prov_at F 4
End

Definition rf_taint_def:
  rf_taint = rf_taint_at F 4
End
