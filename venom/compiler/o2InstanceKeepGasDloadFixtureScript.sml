Theory o2InstanceKeepGasDloadFixture
Ancestors
  ptrDiscipline venomState venomInst words

(* Fixture for the guarded O1 invariant transport for keep: entry reads GAS
   into x and DLOADs at offset x; helper's dead ADD to its own x makes
   RemoveUnused eliminate the name x context-wide.  The two start states
   differ only in the GAS reading. *)

Definition gas_dload_gas_def:
  gas_dload_gas = mk_inst 0 GAS [] ["x"]
End

Definition gas_dload_read_def:
  gas_dload_read = mk_inst 1 DLOAD [Var "x"] ["y"]
End

Definition gas_dload_assert_def:
  gas_dload_assert = mk_inst 2 ASSERT [Var "y"] []
End

Definition gas_dload_entry_def:
  gas_dload_entry = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       [gas_dload_gas; gas_dload_read; gas_dload_assert; mk_inst 3 STOP [] []]|>]
End

Definition gas_dload_helper_def:
  gas_dload_helper src = mk_raw_function "helper"
    [<|bb_label := "helper"; bb_instructions :=
       (if src then [mk_inst 4 ADD [Lit 0w; Lit 0w] ["x"]] else []) ++
       [mk_inst 5 STOP [] []]|>]
End

Definition gas_dload_context_def:
  gas_dload_context src = mk_venom_context
    [gas_dload_entry; gas_dload_helper src] (SOME "entry")
End

Definition gas_dload_start_def:
  gas_dload_start (w:bytes32) = init_venom_state "entry" with
    <|vs_code := [0w]; vs_labels := FEMPTY |+ ("code_end", 1w); vs_gas_readings := [w]|>
End

(* The state at the DLOAD after the GAS step. *)
Definition gas_dload_cut_def:
  gas_dload_cut (w:bytes32) =
    update_var "x" w (gas_dload_start w with vs_gas_readings := []) with vs_inst_idx := 1
End

Definition gas_dload_max_def:
  gas_dload_max = (UINT_MAXw : bytes32)
End
