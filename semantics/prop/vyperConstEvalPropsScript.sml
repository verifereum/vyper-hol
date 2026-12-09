(* The frontend's compile-time constant values (vyperConstEval) agree with
   the interpreter. *)
Theory vyperConstEvalProps
Ancestors
  vyperConstEval vyperPinFold vyperEvalPureExpr vyperContext vyperState
  vyperValue vyperAST vyperValueOperation

(* The builtins either folder admits read neither the context nor the
   accounts once their argument types are base types. *)
Theorem evaluate_builtin_closed:
  (closed_builtin b \/ pin_foldable_builtin b) /\
  EVERY (\t. ?bt. t = BaseT bt) tys ==>
  evaluate_builtin cx acc (BaseT bt) b tys vs =
  evaluate_builtin empty_evaluation_context empty_accounts (BaseT bt) b tys vs
Proof
  Cases_on `b` >> rw[closed_builtin_def, pin_foldable_builtin_def]
  >~ [`evaluate_builtin _ _ _ (Acc a) _ _ = _`]
  >- (Cases_on `a` >>
      gvs[pin_foldable_builtin_def, evaluate_builtin_def, evaluate_account_op_def]) >>
  simp[evaluate_builtin_def, evaluate_type_def] >>
  Cases_on `tys` >> gvs[] >> Cases_on `t` >> gvs[] >>
  Cases_on `t'` >> gvs[evaluate_type_def]
QED

val closed_builtin_context_free =
  cj 1 (REWRITE_RULE [GSYM AND_IMP_INTRO, DISJ_IMP_THM]
          evaluate_builtin_closed);

Theorem eval_constant_pure:
  (!e v. eval_constant e = SOME v ==>
     (?bt. expr_type e = BaseT bt) /\
     !cx st. eval_pure_expr cx st e = SOME (Value v)) /\
  (!es vs. eval_constants es = SOME vs ==>
     EVERY (\t. ?bt. t = BaseT bt) (MAP expr_type es) /\
     !cx st. eval_pure_exprs cx st es = SOME vs)
Proof
  ho_match_mp_tac eval_constant_ind >>
  rw[eval_constant_def, AllCaseEqs()] >>
  gvs[expr_type_def, eval_pure_expr_def, evaluate_literal_def,
      read_result_def, return_def, evaluate_type_builtin_def,
      type_builtin_args_length_ok_def, closed_builtin_def] >>
  `b <> Len /\ ~precompile_builtin b /\
   code_slice_source b es = NONE` by
    (Cases_on `b` >> gvs[closed_builtin_def]) >>
  Cases_on `is_self_codesize b es`
  >- (Cases_on `b` >> TRY (Cases_on `a`) >>
      gvs[closed_builtin_def, is_self_codesize_def])
  >- (drule_all closed_builtin_context_free >> simp[])
QED

Theorem eval_constant_sound_mutual[local]:
  (!e v cx st. eval_constant e = SOME v ==>
     eval_expr cx e st = (INL (Value v), st)) /\
  (!es vs cx st. eval_constants es = SOME vs ==>
     eval_exprs cx es st = (INL vs, st))
Proof
  ho_match_mp_tac eval_constant_ind >>
  rw[eval_constant_def, AllCaseEqs()] >>
  simp[Once vyperInterpreterTheory.evaluate_def] >>
  gvs[bind_def, ignore_bind_def, return_def, read_result_def,
      type_check_def, assert_def, lift_sum_def,
      evaluate_type_builtin_def, type_builtin_args_length_ok_def,
      closed_builtin_def] >>
  simp[Once vyperInterpreterTheory.evaluate_def, return_def] >>
  `b <> Len /\ b <> Env MsgGas /\
   ~precompile_builtin b /\ code_slice_source b es = NONE` by
    (Cases_on `b` >> gvs[closed_builtin_def]) >>
  drule (cj 2 eval_constant_pure) >> strip_tac >>
  drule_all closed_builtin_context_free >> strip_tac >>
  Cases_on `is_self_codesize b es`
  >- (Cases_on `b` >> TRY (Cases_on `a`) >>
      gvs[closed_builtin_def, is_self_codesize_def])
  >- (simp[get_accounts_def, bind_def, return_def, ignore_bind_def,
           vyperInterpreterTheory.precompile_call_success_def])
QED

(* A computed value is what the interpreter returns in any context and state,
   leaving the state unchanged. *)
Theorem eval_constant_sound:
  eval_constant e = SOME v ==>
  eval_expr cx e st = (INL (Value v), st)
Proof
  metis_tac[cj 1 eval_constant_sound_mutual]
QED
