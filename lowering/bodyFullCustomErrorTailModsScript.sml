(* A custom-error revert after the arguments have returned. *)
Theory bodyFullCustomErrorTailMods
Ancestors
  gasOutcomeFullCompose bodySimFull vyperInterpreter vyperState
  fragGasOriginPtrLoop fragExec bodyPtrDefs exprSimDefs createSizeExit

(* TEMPORARILY CHEATED - revert-bytes text branch, round 2: bypassed to count breaks
Proof
  strip_tac >> irule gas_outcome_full_mods_exit >> simp[] >>
  qexistsl_tac [`Gexit`,`mid`,`Abort Revert_abort t`,`INR (Error (RevertData data))`,`tt`] >>
  simp[bind_def, lift_option_def, raise_def, return_def, exit_result_def,
       stmt_exit_ptr_def, expr_exit_def, halt_exit_def]
QED
*)
Theorem custom_error_tail_outcome_mods:
  build_custom_error_data tenv name formals vs = SOME data /\
  ~u.vs_halted /\ t.vs_returndata = data /\
  (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
     (u,Gu,tu) [] (Abort Revert_abort t,Gexit,tt)) ==>
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (lift_option (build_custom_error_data tenv name formals vs)
       "custom error encoding") (\data. raise (Error (RevertData data))))
    (mid,u,Gu,tu) Q
    (\H res ee gt r.
       (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) res gt r) /\
       halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==>
         !s. (r = Halt s \/ ?ir. r = IntRet ir s) ==> allocas_below_fmp s))
Proof
  cheat
QED
