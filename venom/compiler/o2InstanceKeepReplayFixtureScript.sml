Theory o2InstanceKeepReplayFixture
Ancestors
  ptrDiscipline venomState venomInst

(* Fixture for the chain-oracle replay for keep: the source block
   ADD -> dead; ASSERT 0; STOP, whose ADD RemoveUnused deletes. *)

Definition keep_replay_add_def:
  keep_replay_add = mk_inst 0 ADD [Lit 0w; Lit 0w] ["dead"]
End

Definition keep_replay_assert_def:
  keep_replay_assert = mk_inst 1 ASSERT [Lit 0w] []
End

Definition keep_replay_fn_def:
  keep_replay_fn src = mk_raw_function "entry"
    [<|bb_label := "entry"; bb_instructions :=
       (if src then [keep_replay_add] else []) ++
       [keep_replay_assert; mk_inst 2 STOP [] []]|>]
End

Definition keep_replay_context_def:
  keep_replay_context src = mk_venom_context [keep_replay_fn src] (SOME "entry")
End

Definition keep_replay_start_def:
  keep_replay_start gas = init_venom_state "entry" with
    <|vs_labels := FEMPTY |+ ("code_end", 0w); vs_gas_readings := gas|>
End

Definition keep_replay_guard_def:
  keep_replay_guard G tn fn (i:instruction) s <=> ~decode_stop G tn fn s
End

Definition keep_replay_dead_def:
  keep_replay_dead = <|d_stor := \_ _. {}; d_trans := \_ _. {};
                       d_imm := \_. {}; d_ret := \_. {}|>
End
