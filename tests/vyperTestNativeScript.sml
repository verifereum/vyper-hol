Theory vyperTestNative
Ancestors
  vyperCheckpointIndex vyperTestRunner
Libs
  cv_transLib

Definition run_trace_native_def:
  run_trace_native = run_trace_step
End
val () = cv_auto_trans
  (REWRITE_RULE [GSYM run_trace_native_def, GSYM compare_state_checkpoint_native_with_storage_eq]
    run_trace_step_def);

Definition run_test_loop_native_def:
  run_test_loop_native = run_test_loop
End
val (loop_ind, _) = valOf (DefnBase.lookup_indn ``run_test_loop``);
val () = DefnBase.register_indn
  (REWRITE_RULE [GSYM run_trace_native_def] loop_ind,
   [{Thy = "vyperTestNative", Name = "run_test_loop_native"}]);
val () = cv_auto_trans
  (REWRITE_RULE [GSYM run_test_loop_native_def, GSYM run_trace_native_def]
    run_test_loop_def);

Definition run_test_native_def:
  run_test_native = run_test_with_storage
End
val () = cv_auto_trans
  (REWRITE_RULE [GSYM run_test_native_def, GSYM run_test_loop_native_def]
    run_test_with_storage_def);
