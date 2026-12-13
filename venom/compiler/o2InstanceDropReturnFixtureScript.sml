Theory o2InstanceDropReturnFixture
Ancestors
  o2TransportDropStutterTrial venomState venomInst

(* Fixture for the general drop return case: the deleted-ALLOCA fixture of
   o2TransportDropStutterTrial (caller INVOKE; ALLOCA; STOP in the source,
   INVOKE; STOP in the target, callee RET) with a target saved frame whose
   state is the real one but whose function is not in the target context. *)

Definition drop_ret_bogus_caller_def:
  drop_ret_bogus_caller = mk_raw_function "bogus"
    [<|bb_label := "entry"; bb_instructions := [trial_stop; trial_stop]|>]
End

Definition drop_ret_bogus_saved_def:
  drop_ret_bogus_saved = trial_saved F with cf_fn := drop_ret_bogus_caller
End
