Theory createHaltWindowResults
Ancestors
  dftRunRel ptrDiscipline e2eDefs exprSimDefs vyperCreate vyperCallOutcome
  venomExecSemantics venomState vyperState

Theorem window_dft_revert_result:
  (dft_res_rel (Abort ExHalt_abort s) (Abort Revert_abort t) /\
   dead_result_rel D (Abort ExHalt_abort s) (Abort Revert_abort t)) = T
Proof
  simp[dft_res_rel_def, dead_result_rel_def]
QED

Theorem window_create_size_runtime_revert:
  (external_call_result_rel H tops ret tx
     (INR (Error (RuntimeError "create initcode too large")),am,rqs)
     (Abort Revert_abort post) /\
   expr_exit (INR (Error (RuntimeError "create initcode too large")))
     (Abort Revert_abort post)) = T
Proof
  simp[external_call_result_rel_def, expr_exit_def]
QED

Theorem window_create_size_source:
  dest_create_args kind has_salt vs = SOME ops /\
  create_arg_ctor_types kind has_salt arg_tys = SOME ctor_tys /\
  build_create_code (get_tenv cx) kind ops st.accounts ctor_tys blueprint_size = SOME info /\
  info.cc_source_ok /\ ~info.cc_size_ok ==>
  eval_create cx kind has_salt rof arg_tys vs blueprint_size st =
    (INR (Error (RuntimeError "create initcode too large")),st)
Proof
  strip_tac >>
  simp[eval_create_def, bind_def, get_accounts_def, lift_option_type_def,
       ignore_bind_def, check_def, assert_def, return_def, raise_def]
QED

Theorem window_create_exhausted_runtime_revert:
  st.outcomes = SOME [] ==>
  (create_oracle_result salt value code rof st =
     (INR (Error (RuntimeError "take_create_outcome")),st) /\
   external_call_result_rel H tops ret tx
     (INR (Error (RuntimeError "take_create_outcome")),am,rqs)
     (Abort Revert_abort post) /\
   expr_exit (INR (Error (RuntimeError "take_create_outcome")))
     (Abort Revert_abort post)) = T
Proof
  strip_tac >>
  simp[create_oracle_result_def, take_create_outcome_exhausted,
       external_call_result_rel_def, expr_exit_def]
QED
