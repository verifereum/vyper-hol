(* Statement whitelist with ordered assignment targets. Types/names are syntactic
   bindings, not source typing. Effects use supported_expr's existing root forms.
   TOP-LEVEL: supported_stmt, supported_stmts; supported_iterator,
   supported_assignment, supported_target, supported_append_target,
   supported_assert_reason, supported_raise_reason, supported_log. *)
Theory supportedStmts
Ancestors
  vyperTypeContract vyperEventArgCompat vyperExprEffects
  supportedStmtTraverse supportedExprs supportedExprForms supportedExprTraverse
  supportedTypes supportedDecls supportedTargets vyperTypeSystem exprLowering vyperAST list alist integer

Definition supported_local_word_def:
  supported_local_word bindings name <=>
    case ALOOKUP bindings name of SOME ty => supported_word_type ty | NONE => F
End

Definition supported_scalar_target_def:
  supported_scalar_target tops id <=>
    FST id <> NONE \/
    case supported_variable_decl tops id of
      SOME (vis, Storage, ty, SOME slot) => supported_storage_type tops ty
    | SOME (vis, Transient, ty, SOME slot) => supported_storage_type tops ty
    | _ => F
End

Definition supported_storage_field_write_def:
  supported_storage_field_write tops id fname <=>
    FST id <> NONE \/
    case supported_storage_fields tops id of
      SOME fields => MEM fname (MAP FST fields)
    | NONE => F
End

Definition supported_target_def:
  supported_target tops bindings target <=>
    case target of
      (* Binding types are not consulted (sibling-scope redeclaration). *)
      NameTarget name => IS_SOME (ALOOKUP bindings name)
    | TopLevelNameTarget id =>
        supported_scalar_target tops id \/
        IS_SOME (supported_immutable_type tops id)
    | _ => IS_SOME (supported_target_info tops bindings target)
End

(* Tuple lowering loads all RHS elements, then resolves and stores each flat
   target in order. Its INVALID branch for nested TupleTargets remains outside
   the supported compiler domain. *)
Definition supported_assignment_def:
  supported_assignment tops bindings target e <=>
    supported_expr tops e /\
    case target of
      BaseTarget bt => supported_target tops bindings bt
    | TupleTarget targets =>
        EVERY (\g. case g of
          BaseTarget bt => supported_target tops bindings bt
        | TupleTarget _ => F) targets
End

Definition supported_aug_target_def:
  supported_aug_target tops bindings target <=>
    IS_SOME (supported_target_info tops bindings target)
End

Definition supported_append_target_def:
  supported_append_target tops (TopLevelNameTarget id) =
    supported_storage_dynamic_array tops id /\
  supported_append_target tops (NameTarget name) = T /\
  supported_append_target tops (SubscriptTarget target key) =
    EVERY (supported_pure_expr tops) (target_indices (SubscriptTarget target key)) /\
  supported_append_target tops (AttributeTarget target fname) =
    EVERY (supported_pure_expr tops) (target_indices target)
End

Definition supported_string_reason_def:
  supported_string_reason tops (Literal _ (StringL text)) = T /\
  supported_string_reason tops e =
    (supported_pure_expr tops e /\
     case expr_type e of BaseT (StringT _) => T | _ => F)
End

Definition supported_custom_error_def:
  supported_custom_error tops (CustomError id positional kwargs) <=>
    FST id <> NONE \/
    custom_error_resolved [(NONE,tops)] (CustomError id positional kwargs)
End

Definition supported_assert_reason_def:
  supported_assert_reason tops AssertBare = T /\
  supported_assert_reason tops AssertUnreachable = T /\
  supported_assert_reason tops (AssertReason e) = supported_string_reason tops e /\
  supported_assert_reason tops (AssertCustomError err) =
    (supported_custom_error tops err /\
     EVERY (supported_pure_expr tops) (custom_error_exprs err))
End

Definition supported_raise_reason_def:
  supported_raise_reason tops RaiseBare = T /\
  supported_raise_reason tops RaiseUnreachable = T /\
  supported_raise_reason tops (RaiseReason e) = supported_string_reason tops e /\
  supported_raise_reason tops (RaiseCustomError err) =
    (supported_custom_error tops err /\
     EVERY (supported_pure_expr tops) (custom_error_exprs err))
End

(* Exact argument types select the original Log proofs. *)
Definition supported_log_exact_def:
  supported_log_exact tops id es <=>
    supported_pure_exprs tops es /\
    case supported_event_fields tops id of
      SOME fields => MAP expr_type es = MAP (SND o FST) fields
    | NONE => F
End

Definition supported_log_def:
  supported_log tops id es <=>
    supported_pure_exprs tops es /\
    (FST id <> NONE \/
     case supported_event_fields tops id of
      SOME fields => LIST_REL (\e ((_,fty),_). event_arg_compatible fty (expr_type e)) es fields
    | NONE => F)
End

(* Literal ranges have exactly Num(b-a), including zero. Other ranges need
   a positive AST loop bound and must also satisfy the literal range rule
   if constant substitution makes both endpoints integer literals.
   For arrays, arg_type_fits must hold from the source element type to the
   declared loop variable type. A local fixed array must have length equal
   to the AST loop bound. For other arrays the source bound may be smaller
   than or equal to the AST loop bound.
   - A storage or transient array is read like the compiled loop reads it:
     the length once at entry and element i from its slot in iteration i
     (#1268).
   - A ternary of same-layout arms lowers to a pointer into one arm, so a
     ternary over locals aliases a local the body may write (#1254).
   - An internal call's declared return type is the annotated type: a
     narrower one would lay out the result buffer with another stride (#767).
   Source typing (including nonliteral endpoint types) remains separate. *)
Definition supported_iterator_def:
  supported_iterator tops ty (Range a b) n =
    (case (a,b) of
       (Literal _ (IntL start), Literal _ (IntL range_end)) =>
         supported_integer_type ty /\ start <= range_end /\ n = Num (range_end - start)
     | _ => supported_pure_expr tops a /\ supported_pure_expr tops b /\ 0 < n /\
            (* Lowering sees the constant-substituted endpoints. *)
            (case (subst_consts_expr (module_consts_env tops []) a,
                   subst_consts_expr (module_consts_env tops []) b) of
               (Literal _ (IntL start), Literal _ (IntL range_end)) =>
                 supported_integer_type ty /\ start <= range_end /\
                 n = Num (range_end - start)
             | _ => T)) /\
  supported_iterator tops ty (Array e) n =
    (case e of
       Name (ArrayT elem (Fixed m)) name => arg_type_fits elem ty /\ n = m
     | Name (ArrayT elem (Dynamic c)) name => arg_type_fits elem ty /\ c <= n
     | Name _ _ => F
     | TopLevelName (ArrayT elem bd) nid =>
         arg_type_fits elem ty /\ bound_length bd <= n /\
         (FST nid <> NONE \/ IS_SOME (supported_immutable_type tops nid) \/
          supported_storage_value tops nid (ArrayT elem bd) \/
          supported_constant_type tops nid = SOME (ArrayT elem bd))
     | TopLevelName _ _ => F
     | _ => supported_expr tops e /\
            (case e of
               Call t (IntCall abstract fid) _ _ =>
                 FST fid <> NONE \/
                 (case supported_function_decl tops fid Internal of
                    SOME (_,_,_,_,_,ret,_) => ret = t
                  | NONE => F)
             | _ => T) /\
            (case expr_type e of
               ArrayT elem bd => arg_type_fits elem ty /\ bound_length bd <= n
             | _ => F))
End

Definition supported_stmt_def:
  supported_stmt tops bindings Pass = T /\
  supported_stmt tops bindings Break = T /\
  supported_stmt tops bindings Continue = T /\
  supported_stmt tops bindings (Expr e) = supported_expr tops e /\
  supported_stmt tops bindings (Return NONE) = T /\
  supported_stmt tops bindings (Return (SOME e)) = supported_expr tops e /\
  supported_stmt tops bindings (AnnAssign name ty e) =
    (supported_place_type tops ty /\ supported_expr tops e) /\
  supported_stmt tops bindings (Assign target e) =
    supported_assignment tops bindings target e /\
  supported_stmt tops bindings (AugAssign ty target op e) =
    ((supported_target tops bindings target \/ supported_aug_target tops bindings target) /\
     supported_expr tops e /\
     supported_binop op ty (expr_type e) F (supported_nonnegative_literal e)) /\
  supported_stmt tops bindings (Append target e) =
    (supported_append_target tops target /\ supported_pure_expr tops e) /\
  supported_stmt tops bindings (Extend target e) =
    (supported_append_target tops target /\ supported_pure_expr tops e /\
     case expr_type e of ArrayT _ (Dynamic _) => T | _ => F) /\
  supported_stmt tops bindings (If c yes no) =
    (supported_pure_expr tops c /\ supported_stmts tops bindings yes /\
     supported_stmts tops bindings no) /\
  supported_stmt tops bindings (Assert c reason) =
    (supported_pure_expr tops c /\ supported_assert_reason tops reason) /\
  supported_stmt tops bindings (Raise reason) = supported_raise_reason tops reason /\
  supported_stmt tops bindings (Log id es) = supported_log tops id es /\
  supported_stmt tops bindings (For name ty iter n loop_body) =
    (supported_iterator tops ty iter n /\
     supported_stmts tops bindings loop_body) /\
  supported_stmts tops bindings [] = T /\
  supported_stmts tops bindings (s::ss) =
    (supported_stmt tops bindings s /\ supported_stmts tops bindings ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    INL (_,_,s) => stmt_size s | INR (_,_,ss) => list_size stmt_size ss)` >>
  simp[stmt_size_def, list_size_def]
End

(* ===== Consumer contracts ===== *)

Theorem supported_stmts_list:
  supported_stmts tops bindings ss <=> EVERY (supported_stmt tops bindings) ss
Proof
  Induct_on `ss` >> simp[supported_stmt_def]
QED

Theorem supported_literal_range_contract:
  supported_iterator tops ty
    (Range (Literal a_ty (IntL a)) (Literal b_ty (IntL b))) n <=>
  supported_integer_type ty /\ a <= b /\ n = Num (b - a)
Proof
  simp[supported_iterator_def]
QED

Theorem supported_array_iteration_contract:
  supported_iterator tops ty (Array (Name (ArrayT elem (Fixed m)) xs)) n <=>
    arg_type_fits elem ty /\ n = m
Proof
  simp[supported_iterator_def]
QED


Theorem supported_loop_body_contract:
  supported_stmt tops bindings (For name ty iter n loop_body) ==>
    supported_stmts tops bindings loop_body
Proof
  simp[supported_stmt_def]
QED

Theorem supported_augassign_contract:
  supported_stmt tops bindings (AugAssign ty target op e) ==>
    supported_expr tops e
Proof
  Cases_on `op` >> simp[supported_stmt_def, supported_binop_def]
QED
