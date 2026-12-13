Theory o2TransportDropRound
Ancestors
o2TransportDrop o2RoundDropFixture o2InstanceDropReturn o2InstanceDropReturnFixture
  o2TransportDropStutterTrial o2RemoveUnusedDropRelation o2FramePullbackTrial
  unitShapeDefs venomWf venomInst venomState list

val () = computeLib.temp_set_EVAL_skip boolSyntax.conditional (SOME 1);
Theorem trial_context_opaque_use:
  EVERY opaque_use_ok (trial_context T).ctx_functions
Proof
  simp[opaque_use_ok_def, trial_context_def, mk_venom_context_def,
       trial_caller_def, trial_callee_def, mk_raw_function_def, fn_insts_def,
       fn_insts_blocks_def, trial_invoke_def, trial_alloca_def, trial_stop_def,
       trial_return_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED

Theorem rf_context_drop:
  (rf_context F).ctx_entry = (rf_context T).ctx_entry /\
  LIST_REL unused_alloca_drop (rf_context T).ctx_functions (rf_context F).ctx_functions
Proof
  simp[rf_context_def, mk_venom_context_def, unused_alloca_drop_def] >>
  qexists_tac `\i. i.inst_id = 1` >>
  simp[rf_fn_def, mk_raw_function_def, mk_inst_def] >> rpt strip_tac >> gvs[]
QED
