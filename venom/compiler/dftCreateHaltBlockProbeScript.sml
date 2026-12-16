Theory dftCreateHaltBlockProbe
Ancestors
  dftDefs dftRunRel dftGasOracleDefs venomExecSemantics venomInst venomState
  finite_map words list
Libs
  wordsLib

Definition probe_bb_def:
  probe_bb insts = <|bb_label := "entry"; bb_instructions := insts|>
End

Definition probe_fn_def:
  probe_fn insts = mk_raw_function "entry" [probe_bb insts]
End

Definition probe_ctx_def:
  probe_ctx fn = mk_venom_context [fn] (SOME "entry")
End

Definition probe_initial_def:
  probe_initial static = init_venom_state "entry" with
    <|vs_initial_fmp := 128w; vs_fmp := 128w; vs_call_entry_fmp := 128w;
      vs_labels := FEMPTY |+ ("code_end", 0w);
      vs_call_ctx updated_by (\cc. cc with cc_static := static);
      vs_outcomes := []|>
End

val create_args = ``[Lit 0w; Lit 0w; Lit 0w]``;

Definition probe_a_def:
  probe_a =
    [mk_inst 0 CREATE ^create_args ["created"];
     mk_inst 1 MLOAD [Lit 64w] ["word"];
     mk_inst 2 MUL [Var "word"; Lit 0w] ["zero"];
     mk_inst 3 ASSERT [Var "zero"] [];
     mk_inst 4 CREATE ^create_args ["last"];
     mk_inst 5 STOP [] []]
End

Definition probe_b_def:
  probe_b =
    [mk_inst 0 CREATE ^create_args ["created"];
     mk_inst 1 ASSERT [Var "created"] [];
     mk_inst 2 MLOAD [Lit 64w] ["word"];
     mk_inst 3 MUL [Var "word"; Var "created"] ["product"];
     mk_inst 4 MUL [Var "product"; Lit 0w] ["zero"];
     mk_inst 5 ASSERT [Var "zero"] [];
     mk_inst 6 STOP [] []]
End

Definition probe_c_def:
  probe_c =
    [mk_inst 0 CREATE ^create_args ["created"];
     mk_inst 1 MLOAD [Lit 64w] ["word"];
     mk_inst 2 MUL [Var "word"; Lit 0w] ["zero"];
     mk_inst 3 ASSERT [Var "zero"] [];
     mk_inst 4 ASSIGN [Var "created"] ["last"];
     mk_inst 5 STOP [] []]
End

Definition probe_d_def:
  probe_d =
    [mk_inst 0 CREATE ^create_args ["created"];
     mk_inst 1 MLOAD [Lit 64w] ["plain"];
     mk_inst 2 OR [Var "plain"; Lit 1w] ["nonzero"];
     mk_inst 3 ASSERT [Var "nonzero"] [];
     mk_inst 4 MLOAD [Lit 32w] ["word"];
     mk_inst 5 MUL [Var "word"; Lit 0w] ["zero"];
     mk_inst 6 ASSERT [Var "zero"] [];
     mk_inst 7 CREATE ^create_args ["last"];
     mk_inst 8 STOP [] []]
End

Definition probe_static_def:
  probe_static =
    [mk_inst 0 CREATE ^create_args ["created"];
     mk_inst 1 MLOAD [Lit 64w] ["word"];
     mk_inst 2 CREATE [Var "created"; Lit 0w; Var "word"] ["last"];
     mk_inst 3 STOP [] []]
End

val probe_inputs =
  [``probe_a``, ``probe_b``, ``probe_c``, ``probe_d``, ``probe_static``];

val probe_schedules = save_thm ("probe_schedules", LIST_CONJ
  (map (fn input => EVAL ``dft_fn (probe_fn ^input)``) probe_inputs));

val probe_orders = save_thm ("probe_orders", LIST_CONJ
  (map (fn input =>
    (REWRITE_CONV [probe_schedules] THENC EVAL)
      ``MAP (\i. i.inst_id) (HD (dft_fn (probe_fn ^input)).fn_blocks).bb_instructions``)
    probe_inputs));
