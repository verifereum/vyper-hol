(* Syntactic traversals over ALL statement/target forms, including unsupported
   syntax. Reuses TASK_020 expression traversals; no evaluator/type checker.
   TOP-LEVEL: supported_stmt_expr_exists, supported_stmts_expr_exists,
   supported_assignment_exists, supported_assignments_exists,
   supported_iterator_exists, supported_assert_exists, supported_raise_exists;
   supported_stmt_bindings, supported_stmts_bindings (locals or loop variables);
   supported_internal_stmt_shape, supported_internal_stmts_shape;
   supported_type_namespace, supported_types_namespace, expr_nonmain_type_root. *)
Theory supportedStmtTraverse
Ancestors
  supportedExprTraverse supportedTypes supportedDecls vyperTypeCallGraph
  vyperAST list pair

(* The global main-module rule also covers identifiers in type annotations.
   This is ONLY a namespace traversal, not value/storage type admission. *)
Definition supported_type_namespace_def:
  supported_type_namespace (BaseT bt) = T /\
  supported_type_namespace NoneT = T /\
  supported_type_namespace (StructT id) = supported_main_nsid id /\
  supported_type_namespace (FlagT id) = supported_main_nsid id /\
  supported_type_namespace (ArrayT elem bd) = supported_type_namespace elem /\
  supported_type_namespace (TupleT ts) = supported_types_namespace ts /\
  supported_types_namespace [] = T /\
  supported_types_namespace (ty::ts) =
    (supported_type_namespace ty /\ supported_types_namespace ts)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL ty => type_size ty | INR ts => list_size type_size ts)` >>
  simp[type_size_def, list_size_def]
End

Definition expr_nonmain_type_root_def:
  expr_nonmain_type_root e <=>
    ~supported_type_namespace (expr_type e) \/
    case e of
      TypeBuiltin ty blt target es => ~supported_type_namespace target
    | _ => F
End

Definition supported_assignment_exists_def:
  supported_assignment_exists p (BaseTarget target) =
    supported_target_exists p target /\
  supported_assignment_exists p (TupleTarget targets) =
    supported_assignments_exists p targets /\
  supported_assignments_exists p [] = F /\
  supported_assignments_exists p (target::targets) =
    (supported_assignment_exists p target \/
     supported_assignments_exists p targets)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL (_,t) => assignment_target_size t
  | INR (_,ts) => list_size assignment_target_size ts)` >>
  simp[assignment_target_size_def, list_size_def]
End

Definition supported_iterator_exists_def:
  supported_iterator_exists p (Array e) = supported_expr_exists p e /\
  supported_iterator_exists p (Range a b) =
    (supported_expr_exists p a \/ supported_expr_exists p b)
End

Definition supported_assert_exists_def:
  supported_assert_exists p AssertBare = F /\
  supported_assert_exists p AssertUnreachable = F /\
  supported_assert_exists p (AssertReason e) = supported_expr_exists p e /\
  supported_assert_exists p (AssertCustomError err) =
    EXISTS (supported_expr_exists p) (custom_error_exprs err)
End

Definition supported_raise_exists_def:
  supported_raise_exists p RaiseBare = F /\
  supported_raise_exists p RaiseUnreachable = F /\
  supported_raise_exists p (RaiseReason e) = supported_expr_exists p e /\
  supported_raise_exists p (RaiseCustomError err) =
    EXISTS (supported_expr_exists p) (custom_error_exprs err)
End

Definition supported_stmt_expr_exists_def:
  supported_stmt_expr_exists p Pass = F /\
  supported_stmt_expr_exists p Break = F /\
  supported_stmt_expr_exists p Continue = F /\
  supported_stmt_expr_exists p (Expr e) = supported_expr_exists p e /\
  supported_stmt_expr_exists p (Return opt) = supported_opt_exists p opt /\
  supported_stmt_expr_exists p (AnnAssign name ty e) = supported_expr_exists p e /\
  supported_stmt_expr_exists p (Assign target e) =
    (supported_assignment_exists p target \/ supported_expr_exists p e) /\
  supported_stmt_expr_exists p (AugAssign ty target op e) =
    (supported_target_exists p target \/ supported_expr_exists p e) /\
  supported_stmt_expr_exists p (Append target e) =
    (supported_target_exists p target \/ supported_expr_exists p e) /\
  supported_stmt_expr_exists p (Extend target e) =
    (supported_target_exists p target \/ supported_expr_exists p e) /\
  supported_stmt_expr_exists p (Log id es) = supported_exprs_exists p es /\
  supported_stmt_expr_exists p (Assert c reason) =
    (supported_expr_exists p c \/ supported_assert_exists p reason) /\
  supported_stmt_expr_exists p (Raise reason) = supported_raise_exists p reason /\
  supported_stmt_expr_exists p (If c yes no) =
    (supported_expr_exists p c \/ supported_stmts_expr_exists p yes \/
     supported_stmts_expr_exists p no) /\
  supported_stmt_expr_exists p (For name ty iter bound body) =
    (supported_iterator_exists p iter \/ supported_stmts_expr_exists p body) /\
  supported_stmts_expr_exists p [] = F /\
  supported_stmts_expr_exists p (s::ss) =
    (supported_stmt_expr_exists p s \/ supported_stmts_expr_exists p ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL (_,s) => stmt_size s | INR (_,ss) => list_size stmt_size ss)` >>
  simp[stmt_size_def, list_size_def]
End

(* Safety facts used by the body simulations independently of the gate. *)
Definition body_stmt_safe_def:
  body_stmt_safe tops s <=>
    ~supported_stmt_expr_exists expr_evm_run_root s /\
    EVERY (\c. FST c = NONE ==>
               IS_SOME (supported_function_decl tops c Internal))
      (int_calls_stmt s)
End

Definition body_stmts_safe_def:
  body_stmts_safe tops ss <=> EVERY (body_stmt_safe tops) ss
End

Theorem body_stmts_safe_iff:
  body_stmts_safe tops ss <=>
    ~supported_stmts_expr_exists expr_evm_run_root ss /\
    EVERY (\c. FST c = NONE ==>
               IS_SOME (supported_function_decl tops c Internal))
      (int_calls_stmts ss)
Proof
  Induct_on `ss` >>
  gvs[body_stmts_safe_def, body_stmt_safe_def,
      supported_stmt_expr_exists_def, int_calls_stmt_def] >>
  metis_tac[]
QED

Theorem body_stmt_safe_log_args:
  body_stmt_safe tops (Log id es) <=>
  EVERY (\e. body_stmt_safe tops (Expr e)) es
Proof
  Induct_on `es` >>
  fs[body_stmt_safe_def, supported_stmt_expr_exists_def,
       supported_expr_exists_def, int_calls_stmt_def, int_calls_expr_def,
       EVERY_APPEND, EVERY_CONJ] >> metis_tac[]
QED

Theorem body_stmt_safe_for_body:
  body_stmt_safe tops (For id typ it n stmts) ==>
  body_stmts_safe tops stmts
Proof
  Induct_on `stmts` >>
  gvs[body_stmts_safe_def, body_stmt_safe_def,
      supported_stmt_expr_exists_def, int_calls_stmt_def] >>
  metis_tac[]
QED

(* keep duplicates, all branches and nesting, and their declared types;
   locals=T collects AnnAssign, locals=F collects For. *)
Definition supported_stmt_bindings_def:
  supported_stmt_bindings locals (AnnAssign name ty e) =
    (if locals then [(name,ty)] else []) /\
  supported_stmt_bindings locals (For name ty iter bound body) =
    (if locals then [] else [(name,ty)]) ++
      supported_stmts_bindings locals body /\
  supported_stmt_bindings locals (If c yes no) =
    supported_stmts_bindings locals yes ++ supported_stmts_bindings locals no /\
  supported_stmt_bindings locals Pass = [] /\
  supported_stmt_bindings locals Break = [] /\
  supported_stmt_bindings locals Continue = [] /\
  supported_stmt_bindings locals (Expr e) = [] /\
  supported_stmt_bindings locals (Return opt) = [] /\
  supported_stmt_bindings locals (Assign target e) = [] /\
  supported_stmt_bindings locals (AugAssign ty target op e) = [] /\
  supported_stmt_bindings locals (Append target e) = [] /\
  supported_stmt_bindings locals (Extend target e) = [] /\
  supported_stmt_bindings locals (Log id es) = [] /\
  supported_stmt_bindings locals (Assert c reason) = [] /\
  supported_stmt_bindings locals (Raise reason) = [] /\
  supported_stmts_bindings locals [] = [] /\
  supported_stmts_bindings locals (s::ss) =
    supported_stmt_bindings locals s ++ supported_stmts_bindings locals ss
Termination
  WF_REL_TAC `measure (\x. case x of
    INL (_,s) => stmt_size s | INR (_,ss) => list_size stmt_size ss)` >>
  simp[stmt_size_def, list_size_def]
End

Definition supported_internal_stmt_shape_def:
  supported_internal_stmt_shape (AnnAssign name ty e) = F /\
  supported_internal_stmt_shape (For name ty iter bound body) = F /\
  supported_internal_stmt_shape (If c yes no) =
    (supported_internal_stmts_shape yes /\ supported_internal_stmts_shape no) /\
  supported_internal_stmt_shape Pass = T /\
  supported_internal_stmt_shape Break = T /\
  supported_internal_stmt_shape Continue = T /\
  supported_internal_stmt_shape (Expr e) = T /\
  supported_internal_stmt_shape (Return opt) = T /\
  supported_internal_stmt_shape (Assign target e) = T /\
  supported_internal_stmt_shape (AugAssign ty target op e) = T /\
  supported_internal_stmt_shape (Append target e) = T /\
  supported_internal_stmt_shape (Extend target e) = T /\
  supported_internal_stmt_shape (Log id es) = T /\
  supported_internal_stmt_shape (Assert c reason) = T /\
  supported_internal_stmt_shape (Raise reason) = T /\
  supported_internal_stmts_shape [] = T /\
  supported_internal_stmts_shape (s::ss) =
    (supported_internal_stmt_shape s /\ supported_internal_stmts_shape ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL s => stmt_size s | INR ss => list_size stmt_size ss)` >>
  simp[stmt_size_def, list_size_def]
End

(* Exact structural restriction, including declarations in either If arm. *)
Theorem supported_internal_shape_bindings:
  (!s. supported_internal_stmt_shape s <=>
       supported_stmt_bindings T s = [] /\ supported_stmt_bindings F s = []) /\
  (!ss. supported_internal_stmts_shape ss <=>
        supported_stmts_bindings T ss = [] /\ supported_stmts_bindings F ss = [])
Proof
  ho_match_mp_tac supported_internal_stmt_shape_ind >>
  simp[supported_internal_stmt_shape_def, supported_stmt_bindings_def] >>
  metis_tac[]
QED

Theorem supported_stmts_expr_exists_list:
  supported_stmts_expr_exists p ss <=> EXISTS (supported_stmt_expr_exists p) ss
Proof
  Induct_on `ss` >> simp[supported_stmt_expr_exists_def]
QED

Theorem supported_stmts_bindings_append:
  supported_stmts_bindings locals (xs ++ ys) =
    supported_stmts_bindings locals xs ++ supported_stmts_bindings locals ys
Proof
  Induct_on `xs` >> simp[supported_stmt_bindings_def]
QED

Theorem supported_internal_stmts_shape_list:
  supported_internal_stmts_shape ss <=> EVERY supported_internal_stmt_shape ss
Proof
  Induct_on `ss` >> simp[supported_internal_stmt_shape_def]
QED

Theorem supported_assignment_exists_disj:
  (!p t q. supported_assignment_exists (\x. p x \/ q x) t =
    (supported_assignment_exists p t \/ supported_assignment_exists q t)) /\
  (!p ts q. supported_assignments_exists (\x. p x \/ q x) ts =
    (supported_assignments_exists p ts \/ supported_assignments_exists q ts))
Proof
  ho_match_mp_tac supported_assignment_exists_ind >>
  simp[supported_assignment_exists_def, supported_expr_exists_disj] >> metis_tac[]
QED

Theorem supported_iterator_exists_disj:
  !p it q. supported_iterator_exists (\x. p x \/ q x) it =
    (supported_iterator_exists p it \/ supported_iterator_exists q it)
Proof
  Cases_on `it` >> simp[supported_iterator_exists_def,
    supported_expr_exists_disj] >> metis_tac[]
QED

Theorem supported_assert_exists_disj:
  !p r q. supported_assert_exists (\x. p x \/ q x) r =
    (supported_assert_exists p r \/ supported_assert_exists q r)
Proof
  Cases_on `r` >> simp[supported_assert_exists_def,
    supported_expr_exists_disj, EXISTS_MEM] >> metis_tac[]
QED

Theorem supported_raise_exists_disj:
  !p r q. supported_raise_exists (\x. p x \/ q x) r =
    (supported_raise_exists p r \/ supported_raise_exists q r)
Proof
  Cases_on `r` >> simp[supported_raise_exists_def,
    supported_expr_exists_disj, EXISTS_MEM] >> metis_tac[]
QED

Theorem supported_stmt_expr_exists_disj:
  (!p s q. supported_stmt_expr_exists (\x. p x \/ q x) s =
    (supported_stmt_expr_exists p s \/ supported_stmt_expr_exists q s)) /\
  (!p ss q. supported_stmts_expr_exists (\x. p x \/ q x) ss =
    (supported_stmts_expr_exists p ss \/ supported_stmts_expr_exists q ss))
Proof
  ho_match_mp_tac supported_stmt_expr_exists_ind >>
  simp[supported_stmt_expr_exists_def, supported_expr_exists_disj,
       supported_assignment_exists_disj, supported_iterator_exists_disj,
       supported_assert_exists_disj, supported_raise_exists_disj] >> metis_tac[]
QED

Theorem no_halt_root_no_evm_run:
  (!e. ~supported_expr_exists expr_halt_root e ==>
       ~supported_expr_exists expr_evm_run_root e) /\
  (!es. ~supported_exprs_exists expr_halt_root es ==>
        ~supported_exprs_exists expr_evm_run_root es) /\
  (!t. ~supported_target_exists expr_halt_root t ==>
       ~supported_target_exists expr_evm_run_root t) /\
  (!g. ~supported_assignment_exists expr_halt_root g ==>
       ~supported_assignment_exists expr_evm_run_root g) /\
  (!it. ~supported_iterator_exists expr_halt_root it ==>
        ~supported_iterator_exists expr_evm_run_root it) /\
  (!r. ~supported_assert_exists expr_halt_root r ==>
       ~supported_assert_exists expr_evm_run_root r) /\
  (!r. ~supported_raise_exists expr_halt_root r ==>
       ~supported_raise_exists expr_evm_run_root r) /\
  (!s. ~supported_stmt_expr_exists expr_halt_root s ==>
       ~supported_stmt_expr_exists expr_evm_run_root s) /\
  (!ss. ~supported_stmts_expr_exists expr_halt_root ss ==>
        ~supported_stmts_expr_exists expr_evm_run_root ss)
Proof
  `expr_halt_root = (\x. expr_halt_root x \/ expr_evm_run_root x)` by
    simp[FUN_EQ_THM, expr_evm_run_root_def] >>
  pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[supported_expr_exists_disj,
       supported_assignment_exists_disj, supported_iterator_exists_disj,
       supported_assert_exists_disj, supported_raise_exists_disj,
       supported_stmt_expr_exists_disj]
QED
