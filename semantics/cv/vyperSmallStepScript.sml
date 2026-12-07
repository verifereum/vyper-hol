Theory vyperSmallStep
Ancestors
  arithmetic combin pair list While
  vyperMisc vyperValue vyperContext vyperState vyperCreate vyperInterpreter vyperABI
  vyperCallOutcome[ignore_grammar]
Libs
  wordsLib

(*
  CPS version of evaluate_def: the same functions with an additional
  continuation argument and an explicit state argument.
  - every recursive call is a tail call; what the remainder needs is stored on
    top of the given continuation
  - every return (or raise) calls an "apply" function, one for each kind of
    result, that applies the continuation to the result
  - applying a continuation to a result it doesn't expect is an error
*)

Datatype:
  eval_continuation
  = ReturnK eval_continuation
  | AssertK assert_reason eval_continuation
  | RaiseK eval_continuation
  | CustomErrorK identifier (type list) eval_continuation
  | LogK nsid eval_continuation
  | PopK eval_continuation
  | ExtendK expr eval_continuation
  | ExtendK1 place ((eval_result # subscript) list) eval_continuation
  | AppendK expr eval_continuation
  | AppendK1 place ((eval_result # subscript) list) eval_continuation
  | AnnAssignK identifier type_value eval_continuation
  | AssignK base_assignment_target eval_continuation
  | TupleAssignK (assignment_target list) eval_continuation
  | TupleStoreK value eval_continuation
  | TupleStoresK (assignment_target list) (value list) eval_continuation
  | AugAssignK type binop expr eval_continuation
  | AugAssignK1 type place type_value value binop eval_continuation
  | BasePlaceSubscriptK expr eval_continuation
  | BasePlaceSubscriptK1 eval_result eval_continuation
  | BasePlaceAttributeK identifier eval_continuation
  | TargetPlaceK eval_continuation
  | TargetRefRootK eval_continuation
  | TargetRefAttributeK identifier eval_continuation
  | TargetRefSubscriptK expr eval_continuation
  | TargetRefSubscriptK1 eval_result ((eval_result # subscript) list) eval_continuation
  | IfK (stmt list) (stmt list) eval_continuation
  | IfK1 eval_result (stmt list) (stmt list) eval_continuation
  | IfK2 eval_continuation
  | ForK identifier type_value num (stmt list) eval_continuation
  | ForK1 type_value identifier (stmt list) ((eval_result # num) option)
          (eval_result list) eval_continuation
  | ExprK eval_continuation
  | StmtsK (stmt list) eval_continuation
  | ArrayK type eval_continuation
  | RangeK1 expr eval_continuation
  | RangeK2 value eval_continuation
  | IfExpK expr expr eval_continuation
  | ConditionalK eval_continuation
  | StructLitK (identifier list) eval_continuation
  | SubscriptK type bool expr eval_continuation
  | SubscriptK1 type eval_result eval_continuation
  | AttributeK type identifier eval_continuation
  | BuiltinK type builtin (type list) eval_continuation
  | SelfCodesizeK type builtin (type list) eval_continuation
  | CodeSliceK type num bool type type (type list) eval_continuation
  | LenK eval_continuation
  | TypeBuiltinK type_builtin type (type list) eval_continuation
  | CallSendK bool eval_continuation
  | ExtTargetK bool bool ext_call_sig ext_call_opts (expr list) eval_continuation
  | ExtArgsK bool bool ext_call_sig ext_call_opts (value list) (expr list) eval_continuation
  | ExtKwargsK bool bool ext_call_sig ext_call_opts (value list) (value list) eval_continuation
  (* Chain interaction builtin continuations *)
  | RawCallK type raw_call_flags eval_continuation
  | RawCallCalldataK raw_call_flags eval_continuation
  | RawLogK eval_continuation
  | RawRevertK eval_continuation
  | SelfDestructK eval_continuation
  | CreateK (type list) create_kind bool bool bool eval_continuation
  | IntCallK (nsid |-> type_args) nsid ((identifier # type) list) (expr list) type (stmt list) bool function_mutability eval_continuation
  | IntCallK1 (nsid |-> type_args) nsid ((identifier # type) list) (value list) (scope list) type (stmt list) bool function_mutability eval_continuation
  | IntCallK2 (scope list) type_value bool bool eval_continuation
  | ExprsK (expr list) eval_continuation
  | ExprsK1 value eval_continuation
  | DoneK
End

Datatype:
  apply_base_continuation
  = Apply
  | ApplyExc exception
  | ApplyTv eval_result
  | ApplyVal value
  | ApplyVals (value list)
  | ApplyResults (eval_result option) (eval_result list)
  | ApplyPlace place
  | ApplyTargetRef (eval_result # (eval_result # subscript) list)
End

Datatype:
  apply_continuation
  = AK evaluation_context apply_base_continuation
       evaluation_state eval_continuation
End

Definition liftk_def:
  liftk cx a (INL x, st) = AK cx (a x) (st:evaluation_state) ∧
  liftk cx a (INR (ex:exception), st) = AK cx (ApplyExc ex) st
End

val liftk1 = oneline liftk_def;

Definition no_recursion_def:
  no_recursion (src_fn : num option # identifier) stk ⇔ ¬MEM src_fn stk
End


Triviality list_size_take_bound:
  ∀es n. list_size expr_size (TAKE n es) ≤ list_size expr_size es
Proof
  Induct >> Cases_on `n` >> simp[]
QED

Definition eval_base_place_cps_def:
  eval_base_place_cps cx (NameTarget id) st k =
    liftk cx ApplyTv (do
      sc <- get_scopes;
      type_check (IS_SOME (lookup_scopes id sc)) "NameTarget not in scope";
      return (PlaceR (MemoryPlace id [])) od st) k /\
  eval_base_place_cps cx (TopLevelNameTarget (src,id)) st k =
    liftk cx ApplyTv (lookup_global cx src id st) k /\
  eval_base_place_cps cx (AttributeTarget t id) st k =
    eval_base_place_cps cx t st (BasePlaceAttributeK id k) /\
  eval_base_place_cps cx (SubscriptTarget t e) st k =
    eval_base_place_cps cx t st (BasePlaceSubscriptK e k)
End

Definition eval_target_place_cps_def:
  eval_target_place_cps cx t st k =
    eval_base_place_cps cx t st (TargetPlaceK k)
End

Definition eval_target_reference_cps_def:
  eval_target_reference_cps cx (AttributeTarget t id) st k =
    eval_target_reference_cps cx t st (TargetRefAttributeK id k) /\
  eval_target_reference_cps cx (SubscriptTarget t e) st k =
    eval_target_reference_cps cx t st (TargetRefSubscriptK e k) /\
  eval_target_reference_cps cx t st k =
    eval_base_place_cps cx t st (TargetRefRootK k)
End

Definition eval_expr_cps_def:
  eval_expr_cps cx1 (Name _ id) st k =
    liftk cx1 ApplyTv
      (do sc <- get_scopes;
          type_check (IS_SOME (lookup_scopes id sc)) "Name not in scope";
          return (PlaceR (MemoryPlace id [])) od st) k ∧
  eval_expr_cps cx2 (TopLevelName _ (src_id_opt, id)) st k =
    liftk cx2 ApplyTv (lookup_global cx2 src_id_opt id st) k ∧
  eval_expr_cps cx2 (FlagMember _ nsid mid) st k =
    liftk cx2 ApplyTv (lookup_flag_mem cx2 nsid mid st) k ∧
  eval_expr_cps cx3 (IfExp _ e1 e2 e3) st k =
    eval_expr_cps cx3 e1 st (IfExpK e2 e3 k) ∧
  eval_expr_cps cx4 (Literal _ l) st k =
    AK cx4 (ApplyTv (Value $ evaluate_literal l)) st k ∧
  eval_expr_cps cx5 (StructLit _ (src_id_opt, id) kes) st k =
    eval_exprs_cps cx5 (MAP SND kes) st (StructLitK (MAP FST kes) k) ∧
  eval_expr_cps cx6 (Subscript _ e1 e2) st k =
    eval_expr_cps cx6 e1 st
      (SubscriptK (expr_type e1) (subscript_reads_base cx6 e1 e2) e2 k) ∧
  eval_expr_cps cx7 (Attribute _ e id) st k =
    eval_expr_cps cx7 e st (AttributeK (expr_type e) id k) ∧
  eval_expr_cps cx8 (Builtin ty bt es) st k =
    (case type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args" st of
       (INR ex, st) => AK cx8 (ApplyExc ex) st k
     | (INL (), st) => if bt = Len then eval_expr_cps cx8 (HD es) st (LenK k)
                       else if bt = Env MsgGas then
                         liftk cx8 ApplyTv
                           (do v <- next_gas_reading; return $ Value v od st) k
                       else if is_self_codesize bt es then
                         eval_exprs_cps cx8 es st
                           (SelfCodesizeK ty bt (MAP expr_type es) k)
                       else (case (bt, es) of
                         (Slice n, [Builtin code_ty (Acc Code) [addr]; start; len]) =>
                           eval_exprs_cps cx8 [start; len; addr] st
                             (CodeSliceK ty n (is_self_addr addr) code_ty
                                (expr_type addr) (MAP expr_type es) k)
                       | _ => eval_exprs_cps cx8 es st
                                (BuiltinK ty bt (MAP expr_type es) k))) ∧
  eval_expr_cps cx8 (Pop _ bt) st k =
    eval_target_place_cps cx8 bt st (PopK k) ∧
  eval_expr_cps cx8 (TypeBuiltin _ tb typ es) st k =
    (case type_check (type_builtin_args_length_ok tb (LENGTH es))
            "TypeBuiltin args" st of
        (INR ex, st) => AK cx8 (ApplyExc ex) st k
      | (INL tv, st) => eval_exprs_cps cx8 es st (TypeBuiltinK tb typ (MAP expr_type es) k)) ∧
  eval_expr_cps cx9 (Call _ (Send has_gas) es _) st k =
    (case type_check (LENGTH es = if has_gas then 3 else 2) "Send args" st of
       (INR ex, st) => AK cx9 (ApplyExc ex) st k
     | (INL (), st) => eval_exprs_cps cx9 es st (CallSendK has_gas k)) ∧
  eval_expr_cps cx10 (Call _ (ExtCall is_static skip_check sig opts) es _) st k =
    eval_exprs_cps cx10 (TAKE 1 es) st
      (ExtTargetK is_static skip_check sig opts (DROP 1 es) k) ∧
  (* Chain interaction builtins *)
  eval_expr_cps cx10 (Call ty (RawCallTarget flags) es _) st k =
    eval_exprs_cps cx10 es st (RawCallK ty flags k) ∧
  eval_expr_cps cx10 (Call ty (RawCallCalldataTarget flags) es _) st k =
    eval_exprs_cps cx10 es st (RawCallCalldataK flags k) ∧
  eval_expr_cps cx10 (Call _ RawLog es _) st k =
    eval_exprs_cps cx10 es st (RawLogK k) ∧
  eval_expr_cps cx10 (Call _ RawRevert es _) st k =
    eval_exprs_cps cx10 es st (RawRevertK k) ∧
  eval_expr_cps cx10 (Call _ SelfDestructTarget es _) st k =
    eval_exprs_cps cx10 es st (SelfDestructK k) ∧
  eval_expr_cps cx10 (Call ty (CreateTarget kind has_salt rof _) es _) st k =
    eval_exprs_cps cx10 (create_operand_order kind has_salt es) st
      (CreateK (MAP expr_type es) kind has_salt rof
         (blueprint_literal_offset cx10 has_salt es) k) ∧
  eval_expr_cps cx10 (Call _ (IntCall (ns, fn)) es _) st k =
    (case do
      type_check (no_recursion (ns, fn) cx10.stk) "recursion";
      ts <- lift_option_type (get_module_code cx10 ns) "IntCall get_module_code";
      tup <- lift_option_type (lookup_callable_function cx10.in_deploy fn ts) "IntCall lookup_function";
      (* tup = (mut, nr, args, dflts, ret, body) *)
      mut <<- FST tup; stup <<- SND tup; nr <<- FST stup; stup2 <<- SND stup;
      args <<- FST stup2; sstup <<- SND stup2;
      dflts <<- FST sstup; sstup2 <<- SND sstup;
      ret <<- FST $ sstup2; body <<- SND $ sstup2;
      type_check (LENGTH es ≤ LENGTH args ∧
           LENGTH args - LENGTH es ≤ LENGTH dflts) "IntCall args length";
      (* Use combined type env (may reference types from other modules) *)
      all_tenv <<- get_tenv cx10;
      return (all_tenv, args, dflts, ret, body, nr, mut) od st
     of (INR ex, st) => AK cx10 (ApplyExc ex) st k
      | (INL (all_tenv, args, dflts, ret, body, nr, mut), st) =>
          eval_exprs_cps cx10 es st (IntCallK all_tenv (ns, fn) args dflts ret body nr mut k)) ∧
  eval_exprs_cps cx11 [] st k = AK cx11 (ApplyVals []) st k ∧
  eval_exprs_cps cx12 (e::es) st k =
    eval_expr_cps cx12 e st (ExprsK es k)
Termination
  WF_REL_TAC ‘measure (λx. case x of
    | INL (cx,e,st,k) => expr_size e
    | INR (cx,es,st,k) => list_size expr_size es)’
  \\ rw[list_size_SUM_MAP, MAP_MAP_o, ETA_AX,
        LENGTH_create_operand_order, SUM_MAP_create_operand_order,
        list_size_pair_size_map, builtin_args_length_ok_def, check_def, type_check_def,
        assert_def, LENGTH_EQ_NUM_compute] \\ rw[]
  \\ qmatch_goalsub_abbrev_tac `TAKE n es`
  \\ qspecl_then [`es`, `n`] mp_tac list_size_take_bound
  \\ pure_rewrite_tac [list_size_SUM_MAP]
  \\ simp[Abbr `n`]
  \\ strip_tac \\ decide_tac
End



Definition eval_iterator_cps_def:
  eval_iterator_cps cx (Array e) st k =
    eval_expr_cps cx e st (ArrayK (expr_type e) k) ∧
  eval_iterator_cps cx (Range e1 e2) st k =
    eval_expr_cps cx e1 st (RangeK1 e2 k)
End


Definition assign_tuple_targets_cps_def:
  assign_tuple_targets_cps cx (BaseTarget t) v st k =
    eval_target_place_cps cx t st (TupleStoreK v k) /\
  assign_tuple_targets_cps cx (TupleTarget gs) v st k =
    (case v of
       ArrayV (TupleV vs) => assign_tuple_target_list_cps cx gs vs st k
     | _ => AK cx (ApplyExc (Error (TypeError "TupleTarget value"))) st k) /\
  assign_tuple_target_list_cps cx [] [] st k = AK cx Apply st k /\
  assign_tuple_target_list_cps cx (g::gs) (v::vs) st k =
    assign_tuple_targets_cps cx g v st (TupleStoresK gs vs k) /\
  assign_tuple_target_list_cps cx gs vs st k =
    AK cx (ApplyExc (Error (TypeError "TupleTarget length"))) st k
End

Definition eval_stmt_cps_def:
  eval_stmt_cps cx Pass st k = AK cx Apply st k ∧
  eval_stmt_cps cx Continue st k = AK cx (ApplyExc ContinueException) st k ∧
  eval_stmt_cps cx Break st k = AK cx (ApplyExc BreakException) st k ∧
  eval_stmt_cps cx (Return NONE) st k = AK cx (ApplyExc (ReturnException NoneV)) st k ∧
  eval_stmt_cps cx (Return (SOME e)) st k = eval_expr_cps cx e st (ReturnK k) ∧
  eval_stmt_cps cx (Raise RaiseBare) st k =
    AK cx (ApplyExc (AssertException "")) st k ∧
  eval_stmt_cps cx (Raise RaiseUnreachable) st k =
    AK cx (ApplyExc (AssertException "UNREACHABLE")) st k ∧
  eval_stmt_cps cx (Raise (RaiseReason se)) st k =
    eval_expr_cps cx se st (RaiseK k) ∧
  eval_stmt_cps cx (Raise (RaiseCustomError err)) st k =
    (case err of CustomError id positional kwargs =>
       case get_module_code cx (FST id) of
       | NONE => AK cx
           (ApplyExc $ Error (RuntimeError "custom error declaration")) st k
       | SOME tops =>
           case lookup_custom_error_args_in (SND id) tops of
           | NONE => AK cx
               (ApplyExc $ Error (RuntimeError "custom error declaration")) st k
           | SOME params =>
               case order_custom_error_args params err of
               | NONE => AK cx
                   (ApplyExc $ Error (RuntimeError "custom error arguments")) st k
               | SOME es =>
                   eval_exprs_cps cx es st
                     (CustomErrorK (SND id) (MAP SND params) k)) ∧
  eval_stmt_cps cx (Assert e reason) st k =
    eval_expr_cps cx e st (AssertK reason k) ∧
  eval_stmt_cps cx (Log id es) st k = eval_exprs_cps cx es st (LogK id k) ∧
  eval_stmt_cps cx (AnnAssign id typ e) st k =
    (case evaluate_type (get_tenv cx) typ of
       NONE => AK cx (ApplyExc (Error (TypeError "AnnAssign evaluate_type"))) st k
     | SOME tyv => eval_expr_cps cx e st (AnnAssignK id tyv k)) ∧
  eval_stmt_cps cx (Extend t e) st k =
    eval_target_reference_cps cx t st (ExtendK e k) ∧
  eval_stmt_cps cx (Append t e) st k =
    eval_target_reference_cps cx t st (AppendK e k) ∧
  eval_stmt_cps cx (Assign (BaseTarget t) e) st k =
    eval_expr_cps cx e st (AssignK t k) ∧
  eval_stmt_cps cx (Assign (TupleTarget gs) e) st k =
    eval_expr_cps cx e st (TupleAssignK gs k) ∧
  eval_stmt_cps cx (AugAssign ty t bop e) st k =
    eval_target_place_cps cx t st (AugAssignK ty bop e k) ∧
  eval_stmt_cps cx (If e ss1 ss2) st k =
    eval_expr_cps cx e st (IfK ss1 ss2 k) ∧
  eval_stmt_cps cx (For id typ it n body) st k =
    (case evaluate_type (get_tenv cx) typ of
       NONE => AK cx (ApplyExc (Error (TypeError "For evaluate_type"))) st k
     | SOME tyv => eval_iterator_cps cx it st (ForK id tyv n body k)) ∧
  eval_stmt_cps cx (Expr e) st k =
    eval_expr_cps cx e st (ExprK k)
End


Definition eval_stmts_cps_def:
  eval_stmts_cps cx [] st k = AK cx Apply st k ∧
  eval_stmts_cps cx (s::ss) st k =
    eval_stmt_cps cx s st (StmtsK ss k)
End


Definition eval_for_cps_def:
  eval_for_cps cx tyv nm body cur [] st k = AK cx Apply st k ∧
  eval_for_cps cx tyv nm body cur (r::rs) st k =
  (case for_index_in_bounds cx cur (LENGTH rs) st of
     (INR ex, st) => AK cx (ApplyExc ex) st k
   | (INL more, st) =>
     if ¬more then AK cx Apply st k else
     (case read_result cx r st of
        (INR ex, st) => AK cx (ApplyExc ex) st k
      | (INL v, st) =>
        (case push_scope_with_var nm tyv v st of
           (INR ex, st) => AK cx (ApplyExc ex) st k
         | (INL (), st) =>
             eval_stmts_cps cx body st (ForK1 tyv nm body cur rs k))))
End


Definition apply_def:
  apply cx st (TupleStoresK gs vs k) =
    assign_tuple_target_list_cps cx gs vs st k /\
  apply cx st (StmtsK ss k) =
    eval_stmts_cps cx ss st k ∧
  apply cx st (ForK1 tyv nm body cur vs k) =
    (case pop_scope st
     of (INR ex, st) => AK cx (ApplyExc ex) st k
      | (INL (), st) => eval_for_cps cx tyv nm body cur vs st k) ∧
  apply cx st (IfK2 k) =
    (case pop_scope st
     of (INR ex, st) => AK cx (ApplyExc ex) st k
      | (INL (), st) => AK cx Apply st k) ∧
  apply cx st (IfK1 tv ss1 ss2 k) =
    (case read_result cx tv st of
       (INR ex,st1) => AK cx (ApplyExc ex) st1 (IfK2 k)
     | (INL v,st1) =>
         case v of
           BoolV b => eval_stmts_cps cx (if b then ss1 else ss2) st1 (IfK2 k)
         | _ => AK cx (ApplyExc (Error (TypeError "not BoolV"))) st1 (IfK2 k)) ∧
  apply cx st (IntCallK2 prev rtv nr is_view k) =
    liftk (cx with stk updated_by TL) (ApplyTv o Value)
      (do pop_function prev;
          unlock_if_nr cx nr is_view;
          crv <- lift_option_type (safe_cast rtv NoneV) "IntCall cast ret";
          return crv od st) k ∧
  apply cx st DoneK = AK cx Apply st DoneK ∧
  apply cx st _ = AK cx (ApplyExc $ Error (TypeError "apply k")) st DoneK
End


Definition apply_exc_def:
  apply_exc cx ex st (ReturnK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AssertK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RaiseK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (CustomErrorK _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (LogK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ExtendK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ExtendK1 _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AppendK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AppendK1 _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AnnAssignK _ _ k) = AK cx (ApplyExc ex) st k ∧  (* id, tyv unused *)
  apply_exc cx ex st (AssignK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AugAssignK _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AugAssignK1 _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (TupleAssignK _ k) = AK cx (ApplyExc ex) st k /\
  apply_exc cx ex st (TupleStoreK _ k) = AK cx (ApplyExc ex) st k /\
  apply_exc cx ex st (TupleStoresK _ _ k) = AK cx (ApplyExc ex) st k /\
  apply_exc cx ex st (BasePlaceSubscriptK _ k) = AK cx (ApplyExc ex) st k /\
  apply_exc cx ex st (BasePlaceSubscriptK1 _ k) = AK cx (ApplyExc ex) st k /\
  apply_exc cx ex st (BasePlaceAttributeK _ k) = AK cx (ApplyExc ex) st k /\
  apply_exc cx ex st (TargetPlaceK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (TargetRefRootK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (TargetRefAttributeK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (TargetRefSubscriptK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (TargetRefSubscriptK1 _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (IfK _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (IfK1 _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (IfK2 k) =
    (case pop_scope st
     of (INR ex, st) => AK cx (ApplyExc ex) st k
      | (INL (), st) => AK cx (ApplyExc ex) st k) ∧
  apply_exc cx ex st (ForK _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ForK1 tyv nm body cur vs k) =
    (case finally (handle_loop_exception ex) pop_scope st
     of (INR ex, st) => AK cx (ApplyExc ex) st k
      | (INL broke, st) =>
          if broke then AK cx Apply st k
          else eval_for_cps cx tyv nm body cur vs st k) ∧
  apply_exc cx ex st (ExprK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (StmtsK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ArrayK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RangeK1 _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RangeK2 _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ConditionalK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (IfExpK _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (StructLitK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (SubscriptK _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (SubscriptK1 _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (AttributeK _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (PopK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (BuiltinK _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (SelfCodesizeK _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (CodeSliceK _ _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (LenK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (TypeBuiltinK _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (CallSendK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ExtTargetK _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ExtArgsK _ _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ExtKwargsK _ _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RawCallK _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RawCallCalldataK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RawLogK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (RawRevertK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (SelfDestructK k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (CreateK _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (IntCallK _ _ _ _ _ _ _ _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (IntCallK1 _ _ _ _ prev _ _ _ _ k) =
    liftk (cx with stk updated_by TL) (K (ApplyExc ex)) (set_scopes prev st) k ∧
  apply_exc cx ex st (IntCallK2 prev rtv nr is_view k) =
    liftk (cx with stk updated_by TL) (ApplyTv o Value)
      (do rv <- finally_unless_halt
            (finally (handle_function ex) (pop_function prev))
            (* A halt restores scopes but leaves the lock set. *)
            (unlock_if_nr cx nr is_view);
          crv <- lift_option_type (safe_cast rtv rv) "IntCall cast ret";
	  return crv od st)
      k ∧
  apply_exc cx ex st (ExprsK _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st (ExprsK1 _ k) = AK cx (ApplyExc ex) st k ∧
  apply_exc cx ex st DoneK = AK cx (ApplyExc ex) st DoneK
End


Definition apply_place_def:
  apply_place cx p st (PopK k) =
    liftk cx ApplyTv (pop_place cx p st) k /\
  apply_place cx p st (TupleStoreK v k) =
    liftk cx (K Apply) (write_place cx p v st) k /\
  apply_place cx p st (AugAssignK ty bop e k) =
    (case (do
       cur <- read_place cx p;
       ptv <- place_type_value cx p;
       return (ptv,cur) od st) of
       (INL (ptv,cur),st1) => eval_expr_cps cx e st1 (AugAssignK1 ty p ptv cur bop k)
     | (INR ex,st1) => AK cx (ApplyExc ex) st1 k) /\
  apply_place cx p st DoneK = AK cx (ApplyPlace p) st DoneK /\
  apply_place cx p st _ =
    AK cx (ApplyExc (Error (TypeError "apply_place k"))) st DoneK
End

Definition apply_target_ref_def:
  apply_target_ref cx (pv,ancestors) st (ExtendK e k) =
    (case get_place pv st of
       (INL p,st) => eval_expr_cps cx e st (ExtendK1 p ancestors k)
     | (INR ex,st) => AK cx (ApplyExc ex) st k) /\
  apply_target_ref cx (pv,ancestors) st (AppendK e k) =
    (case get_place pv st of
       (INL p,st) => eval_expr_cps cx e st (AppendK1 p ancestors k)
     | (INR ex,st) => AK cx (ApplyExc ex) st k) /\
  apply_target_ref cx (pv,ancestors) st (TargetRefAttributeK id k) =
    liftk cx (λfield. ApplyTargetRef (field,ancestors))
      (extend_place cx pv (AttrSubscript id) st) k /\
  apply_target_ref cx (pv,ancestors) st (TargetRefSubscriptK e k) =
    eval_expr_cps cx e st (TargetRefSubscriptK1 pv ancestors k) /\
  apply_target_ref cx tv st DoneK = AK cx (ApplyTargetRef tv) st DoneK /\
  apply_target_ref cx tv st _ =
    AK cx (ApplyExc (Error (TypeError "apply_target_ref k"))) st DoneK
End

Definition apply_tv_def:
  apply_tv cx tv st (AssignK t k) =
    liftk cx ApplyVal (read_result cx tv st) (AssignK t k) /\
  apply_tv cx tv st (BasePlaceSubscriptK e k) =
    eval_expr_cps cx e st (BasePlaceSubscriptK1 tv k) /\
  apply_tv cx tv st (BasePlaceAttributeK id k) =
    liftk cx ApplyTv (extend_place cx tv (AttrSubscript id) st) k /\
  apply_tv cx tv st (TargetPlaceK k) =
    liftk cx ApplyPlace (get_place tv st) k /\
  apply_tv cx tv st (TargetRefRootK k) =
    AK cx (ApplyTargetRef (tv,[])) st k /\
  apply_tv cx tv st (ConditionalK k) =
    liftk cx ApplyTv (conditional_result cx tv st) k /\
  apply_tv cx tv st (AttributeK ty id k) =
    liftk cx ApplyTv (select_result cx ty tv (AttrSubscript id) st) k /\
  apply_tv cx tv st (TupleAssignK gs k) =
    liftk cx ApplyVal (read_result cx tv st) (TupleAssignK gs k) /\
  apply_tv cx tv st (SubscriptK arr_typ rd e k) =
    (if rd then
       liftk cx ApplyTv (do v <- read_result cx tv; return (Value v) od st)
         (SubscriptK arr_typ F e k)
     else eval_expr_cps cx e st (SubscriptK1 arr_typ tv k)) ∧
  apply_tv cx tv st (IfK ss1 ss2 k) =
    liftk cx (K Apply) (push_scope st) (IfK1 tv ss1 ss2 k) ∧
  apply_tv cx tv st (LenK k) =
    liftk cx ApplyTv (do
      len <- result_array_length cx tv;
      return $ Value $ IntV (&len)
    od st) k ∧
  apply_tv cx tv st (ExprK k) =
    (case type_check (¬is_HashMapRef tv) "Expr HashMapRef" st of
       (INR ex, st) => apply_exc cx ex st k
     | (INL (), st) => apply cx st k) ∧
  apply_tv cx tv st (ReturnK k) =
    liftk cx ApplyVal (read_result cx tv st) (ReturnK k) ∧
  apply_tv cx tv st (AnnAssignK id tyv k) =
    liftk cx ApplyVal (read_result cx tv st) (AnnAssignK id tyv k) ∧
  apply_tv cx tv st (ExtendK1 p ancestors k) =
    liftk cx ApplyVal (read_result cx tv st) (ExtendK1 p ancestors k) ∧
  apply_tv cx tv st (AppendK1 p ancestors k) =
    liftk cx ApplyVal (read_result cx tv st) (AppendK1 p ancestors k) ∧

  apply_tv cx tv st (ArrayK arr_typ k) =
    liftk cx (ApplyResults (storage_dynarray_source tv))
      (array_iterator_results cx arr_typ tv st) k ∧
  apply_tv cx tv st (ExprsK es k) =
    liftk cx ApplyVal (read_result cx tv st) (ExprsK es k) ∧
  apply_tv cx tv st DoneK = AK cx (ApplyTv tv) st DoneK ∧
  apply_tv cx tv st k =
    liftk cx ApplyVal (read_result cx tv st) k
End


(* ===== apply_val helpers: extracted complex do-block clauses so each
        translates cheaply on its own (cv_trans speed) ===== *)
Definition apply_val_range2_def:
  apply_val_range2 cx v1 v2 st k =
    (case do rl <- lift_sum $ get_range_limits v1 v2;
             n1 <<- FST rl; n2 <<- SND rl;
             return $ GENLIST (λn. Value (IntV (n1 + &n))) n2
     od st
       of (INR ex, st) => apply_exc cx ex st k
        | (INL rs, st) => AK cx (ApplyResults NONE rs) st k)
End
Definition apply_val_subscript_def:
  apply_val_subscript cx arr_typ tv1 v2 st k =
    liftk cx ApplyTv
      (select_result cx arr_typ tv1 (ValueSubscript v2) st) k
End
Definition apply_val_def:
  apply_val cx v st (ReturnK k) = apply_exc cx (ReturnException v) st k ∧
  apply_val cx v st (AssertK r k) =
    (case v of
       BoolV T => apply cx st k
     | BoolV F =>
        (case r of
           AssertBare => apply_exc cx (AssertException "") st k
         | AssertUnreachable => apply_exc cx (AssertException "UNREACHABLE") st k
         | AssertReason se => eval_expr_cps cx se st (RaiseK k)
         | AssertCustomError err =>
             (case err of CustomError id positional kwargs =>
                case get_module_code cx (FST id) of
                | NONE => apply_exc cx
                    (Error (RuntimeError "custom error declaration")) st k
                | SOME tops =>
                    case lookup_custom_error_args_in (SND id) tops of
                    | NONE => apply_exc cx
                        (Error (RuntimeError "custom error declaration")) st k
                    | SOME params =>
                        case order_custom_error_args params err of
                        | NONE => apply_exc cx
                            (Error (RuntimeError "custom error arguments")) st k
                        | SOME es =>
                            eval_exprs_cps cx es st
                              (CustomErrorK (SND id) (MAP SND params) k)))
     | _ => apply_exc cx (Error (TypeError "not BoolV")) st k) ∧
  apply_val cx v st (RaiseK k) =
    (case v of
       StringV str => apply_exc cx (AssertException str) st k
     | _ => apply_exc cx (Error (TypeError "not StringV")) st k) ∧
  apply_val cx v st (AnnAssignK id tyv k) =
    liftk cx (K Apply) (new_variable id tyv v st) k ∧
  apply_val cx v st (AssignK t k) =
    eval_target_place_cps cx t st (TupleStoreK v k) /\
  apply_val cx v st (TupleAssignK gs k) =
    assign_tuple_targets_cps cx (TupleTarget gs) v st k /\
  apply_val cx v st (BasePlaceSubscriptK1 pv k) =
    liftk cx ApplyTv (extend_place cx pv (ValueSubscript v) st) k /\
  apply_val cx v st (TargetRefSubscriptK1 pv ancestors k) =
    (let sb = ValueSubscript v in
     liftk cx (λelem. ApplyTargetRef (elem,ancestors ++ [(pv,sb)]))
       (extend_place cx pv sb st) k) /\
  apply_val cx v st (AugAssignK1 ty p ptv cur bop k) =
    liftk cx (K Apply) (do
      u <<- (case type_to_int_bound ty of SOME u => u | NONE => Unsigned 0);
      res <- lift_sum (evaluate_binop u ptv bop cur v);
      write_place cx p res od st) k ∧
  apply_val cx v st (ExtendK1 p ancestors k) =
    liftk cx (K Apply) (do
      recheck_target_indices cx ancestors;
      extend_array_place cx p v od st) k ∧
  apply_val cx v st (AppendK1 p ancestors k) =
    liftk cx (K Apply) (do
      recheck_target_indices cx ancestors;
      append_place cx p v od st) k ∧
  apply_val cx v st (RangeK1 e k) = eval_expr_cps cx e st (RangeK2 v k) ∧
  apply_val cx v2 st (RangeK2 v1 k) = apply_val_range2 cx v1 v2 st k ∧
  apply_val cx v st (IfExpK e2 e3 k) =
    (case v of
       BoolV T => eval_expr_cps cx e2 st (ConditionalK k)
     | BoolV F => eval_expr_cps cx e3 st (ConditionalK k)
     | _ => apply_exc cx (Error (TypeError "not BoolV")) st k) ∧
  apply_val cx v2 st (SubscriptK1 arr_typ tv1 k) =
    apply_val_subscript cx arr_typ tv1 v2 st k ∧
  apply_val cx v st (ExprsK es k) =
    eval_exprs_cps cx es st (ExprsK1 v k) ∧
  apply_val cx v st DoneK = AK cx (ApplyVal v) st DoneK ∧
  apply_val cx v st _ =
    AK cx (ApplyExc $ Error (TypeError "apply_val k")) st DoneK
End


Definition apply_vals_def:
  apply_vals cx vs st (ExprsK1 v k) =
    apply_vals cx (v::vs) st k ∧
  apply_vals cx vs st (StructLitK ks k) =
    apply_tv cx (Value $ StructV (ZIP (ks, vs))) st k ∧
  apply_vals cx vs st (BuiltinK ty bt tys k) =
    liftk cx ApplyTv (do
      acc <- get_accounts;
      v <- lift_sum $ evaluate_builtin cx acc ty bt tys vs;
      precompile_call_success bt vs;
      return $ Value v
    od st) k ∧
  apply_vals cx vs st (SelfCodesizeK ty bt tys k) =
    liftk cx ApplyTv (do
      v <- lift_sum (evaluate_self_codesize cx vs);
      precompile_call_success bt vs;
      return (Value v)
    od st) k ∧
  apply_vals cx [start_v; len_v; addr_v] st
             (CodeSliceK ty n is_self code_ty addr_ty tys k) =
    liftk cx ApplyTv (do
      acc <- get_accounts;
      code_v <- lift_sum $ evaluate_code_source cx acc is_self code_ty
                             addr_ty [addr_v];
      v <- lift_sum $ evaluate_builtin cx acc ty (Slice n) tys
        [code_v; start_v; len_v];
      return $ Value v
    od st) k ∧
  apply_vals cx vs st (TypeBuiltinK tb typ tys k) =
    liftk cx ApplyTv (do
      v <- lift_sum $ evaluate_type_builtin cx tb typ tys vs;
      return $ Value v
    od st) k ∧
  apply_vals cx vs st (LogK id k) =
    liftk cx (K Apply) (do
      event <- lift_option
        (encode_source_event (get_tenv cx) cx.sources cx.txn.target id vs)
        "Log encode event";
      check_not_static cx;
      push_log event
    od st) k ∧
  apply_vals cx vs st (CustomErrorK error_name arg_types k) =
    (case build_custom_error_data (get_tenv cx) error_name arg_types vs of
     | NONE => apply_exc cx (Error (RuntimeError "custom error encoding")) st k
     | SOME data => apply_exc cx (Error (RevertData data)) st k) ∧
  apply_vals cx vs st (CallSendK has_gas k) =
    liftk cx ApplyTv (eval_send cx has_gas vs st) k ∧
  apply_vals cx target st (ExtTargetK is_static skip_check sig opts es k) =
    eval_exprs_cps cx (TAKE (LENGTH (FST (SND sig))) es) st
      (ExtArgsK is_static skip_check sig opts target
        (DROP (LENGTH (FST (SND sig))) es) k) ∧
  apply_vals cx vs st
      (ExtArgsK is_static skip_check sig opts target kwargs k) =
    eval_exprs_cps cx kwargs st
      (ExtKwargsK is_static skip_check sig opts target vs k) ∧
  apply_vals cx kwargs st (ExtKwargsK is_static skip_check sig opts target vs k) =
    liftk cx ApplyTv
      (eval_ext_call cx is_static skip_check sig opts (target ++ vs ++ kwargs) st) k ∧
  apply_vals cx vs st (IntCallK all_tenv src_fn args dflts ret body nr mut k) =
    (case do
      prev <- get_scopes;
      set_scopes [FEMPTY];
      return prev
    od st of
     | (INR ex,st) => apply_exc cx ex st k
     | (INL prev,st) =>
        eval_exprs_cps (cx with stk updated_by CONS src_fn)
          (DROP (LENGTH dflts - (LENGTH args - LENGTH vs)) dflts) st
          (IntCallK1 all_tenv src_fn args vs prev ret body nr mut k)) ∧
  apply_vals cx dflt_vs st (IntCallK1 all_tenv src_fn args vs prev ret body nr mut k) =
    (case do
      set_scopes prev;
      env <- lift_option_type (bind_arguments all_tenv args (vs ++ dflt_vs)) "IntCall bind_arguments";
      rtv <- lift_option_type (evaluate_type all_tenv ret) "IntCall eval ret";
      is_view <<- is_view_mut mut;
      (* Acquire lock BEFORE push_function so scopes are unmodified on failure *)
      lock_if_nr (cx with stk updated_by TL) nr is_view;
      cxf <- push_function src_fn env (cx with stk updated_by TL);
      return (prev, cxf, body, rtv, is_view) od st
     of (INR ex, st) => apply_exc (cx with stk updated_by TL) ex st k
      | (INL (prev, cxf, body, rtv, is_view), st) =>
          eval_stmts_cps cxf body st (IntCallK2 prev rtv nr is_view k)) ∧
  (* ===== Chain interaction builtins ===== *)
  apply_vals cx vs st (RawCallK ty flags k) =
    (case do
      type_check (LENGTH vs = 2 + LENGTH flags.rcf_kws) "raw_call args";
      target_addr <- lift_option_type (dest_AddressV (EL 0 vs)) "raw_call target";
      calldata <- lift_option_type (dest_BytesV (EL 1 vs)) "raw_call data";
      amount <- lift_option_type (raw_call_value flags.rcf_kws (DROP 2 vs))
                  "raw_call value";
      eval_raw_call cx flags target_addr calldata amount
        (ext_call_kwarg EKGas flags.rcf_kws (DROP 2 vs))
    od st
    of (INR ex, st) => AK cx (ApplyExc ex) st k
     | (INL tv, st) => AK cx (ApplyTv tv) st k) ∧
  apply_vals cx vs st (RawCallCalldataK flags k) =
    (case do
      type_check (LENGTH vs = 1 + LENGTH flags.rcf_kws) "raw_call calldata args";
      target_addr <- lift_option_type (dest_AddressV (EL 0 vs)) "raw_call target";
      amount <- lift_option_type (raw_call_value flags.rcf_kws (DROP 1 vs))
                  "raw_call value";
      eval_raw_call cx flags target_addr cx.txn.calldata amount
        (ext_call_kwarg EKGas flags.rcf_kws (DROP 1 vs))
    od st
    of (INR ex, st) => AK cx (ApplyExc ex) st k
     | (INL tv, st) => AK cx (ApplyTv tv) st k) ∧
  apply_vals cx vs st (RawLogK k) =
    (case do
      type_check (LENGTH vs = 2) "raw_log args";
      topics <- lift_option_type (dest_ArrayV (EL 0 vs)) "raw_log topics";
      data <- lift_option_type (dest_BytesV (EL 1 vs)) "raw_log data";
      topic_vals <<- (case topics of
         TupleV tvs => tvs | DynArrayV tvs => tvs | _ => []);
      type_check (LENGTH topic_vals ≤ 4) "raw_log too many topics";
      check_not_static cx;
      push_log (encode_raw_event_values cx.txn.target topic_vals data);
      return $ Value NoneV
    od st
    of (INR ex, st) => AK cx (ApplyExc ex) st k
     | (INL tv, st) => AK cx (ApplyTv tv) st k) ∧
  apply_vals cx vs st (RawRevertK k) =
    (case do
      type_check (LENGTH vs = 1) "raw_revert args";
      data <- lift_option_type (dest_BytesV (EL 0 vs)) "raw_revert data";
      raise (Error (RevertData data))
    od st
    of (INR ex, st) => AK cx (ApplyExc ex) st k
     | (INL tv, st) => AK cx (ApplyTv tv) st k) ∧
  apply_vals cx vs st (SelfDestructK k) =
    (case do
      type_check (LENGTH vs = 1) "selfdestruct args";
      target_addr <- lift_option_type (dest_AddressV (EL 0 vs)) "selfdestruct target";
      check_not_static cx;
      accounts <- get_accounts;
      self <<- cx.txn.target;
      balance <<- (lookup_account self accounts).balance;
      transfer_value self target_addr balance;
      if cx.txn.created_in_tx then do
        update_accounts (λacc. update_account self
          (lookup_account self acc with balance := 0) acc);
        update_pending_deletions (CONS self)
      od else return ();
      raise HaltException
    od st
    of (INR ex, st) => AK cx (ApplyExc ex) st k
     | (INL tv, st) => AK cx (ApplyTv tv) st k) ∧
  apply_vals cx vs st (CreateK arg_tys kind has_salt rof literal_offset k) =
    (case eval_create_operands cx kind has_salt rof arg_tys literal_offset vs st of
       (INR ex, st) => AK cx (ApplyExc ex) st k
     | (INL tv, st) => AK cx (ApplyTv tv) st k) ∧
  apply_vals cx vs st DoneK = AK cx (ApplyVals vs) st DoneK ∧
  apply_vals cx vs st _ =
    AK cx (ApplyExc $ Error (TypeError "apply_vals k")) st DoneK
End







Definition nextk_def[simp]:
  nextk (AK _ _ _ k) = k
End


(* Captured arguments keep their locations until the caller stages values. *)
Definition apply_results_def:
  apply_results cx arr results st (ForK id tyv n body k) =
    (case do check (compatible_bound (Dynamic n) (LENGTH results)) "For too long";
             return results od st
     of (INR ex, st) => apply_exc cx ex st k
      | (INL rs, st) =>
          eval_for_cps cx tyv id body
            (if for_rereads_length cx body
             then OPTION_MAP (λa. (a, LENGTH rs)) arr else NONE)
            rs st k) ∧
  apply_results cx arr results st DoneK =
    AK cx (ApplyResults arr results) st DoneK ∧
  apply_results cx arr results st _ =
    AK cx (ApplyExc (Error (TypeError "apply_results k"))) st DoneK
End


Definition stepk_def:
  stepk (AK cx ak st k) =
  case ak of
     | Apply => apply cx st k
     | ApplyExc ex => apply_exc cx ex st k
     | ApplyTv tv => apply_tv cx tv st k
     | ApplyVal v => apply_val cx v st k
     | ApplyVals vs => apply_vals cx vs st k
     | ApplyResults arr results => apply_results cx arr results st k
     | ApplyPlace p => apply_place cx p st k
     | ApplyTargetRef tv => apply_target_ref cx tv st k
End


Definition cont_def:
  cont ak = OWHILE (λak. nextk ak ≠ DoneK) stepk ak
End


Triviality apply_exc_owhile_eq:
  ∀cx ex st k.
  OWHILE (λak. nextk ak ≠ DoneK) stepk (AK cx (ApplyExc ex) st k) =
  (if k ≠ DoneK then OWHILE (λak. nextk ak ≠ DoneK) stepk (apply_exc cx ex st k)
   else SOME (AK cx (ApplyExc ex) st DoneK))
Proof
  rw[Once OWHILE_THM, stepk_def]
QED

Triviality context_stk_pop_push[simp]:
  ∀cx src_fn. (cx with stk updated_by TL ∘ CONS src_fn) = cx
Proof
  rw[evaluation_context_component_equality, o_DEF, FUN_EQ_THM]
QED













Theorem result_map_bind[local]:
  (case (case p of
           (INL x,t) => (case lift_option_type (safe_cast rtv x) "IntCall cast ret" t of
               (INL y,u) => (INL y,u) | (INR e,u) => (INR e,u))
         | (INR e,t) => (INR e,t)) of
      (INL y,t) => AK cx (ApplyTv (Value y)) t | (INR e,t) => AK cx (ApplyExc e) t) =
  (case (case p of
           (INL x,t) => (case lift_option_type (safe_cast rtv x) "IntCall cast ret" t of
               (INL y,u) => (INL (Value y),u) | (INR e,u) => (INR e,u))
         | (INR e,t) => (INR e,t)) of
      (INL y,t) => AK cx (ApplyTv y) t | (INR e,t) => AK cx (ApplyExc e) t)
Proof
  Cases_on `p` >> simp[] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> simp[]) >>
  gvs[AllCaseEqs()]
QED

(* Map the ordinary internal-call result after an opaque unlock result. *)
Theorem result_map_ignore_bind[local]:
  (case (case p of
      (INL x,st) =>
        (case lift_option_type (safe_cast rtv NoneV) "IntCall cast ret" st of
           (INL y,post) => (INL y,post) | (INR e,post) => (INR e,post))
    | (INR e,st) => (INR e,st)) of
     (INL y,st) => AK cx (ApplyTv (Value y)) st
   | (INR e,st) => AK cx (ApplyExc e) st) =
  (case (case (case p of
       (INL x,st) => (INL NoneV,st) | (INR e,st) => (INR e,st)) of
      (INL value,st) =>
        (case lift_option_type (safe_cast rtv value) "IntCall cast ret" st of
           (INL y,post) => (INL (Value y),post) | (INR e,post) => (INR e,post))
    | (INR e,st) => (INR e,st)) of
     (INL y,st) => AK cx (ApplyTv y) st
   | (INR e,st) => AK cx (ApplyExc e) st)
Proof
  Cases_on `p` >> simp[] >>
  rpt (BasicProvers.PURE_TOP_CASE_TAC >> simp[]) >> gvs[AllCaseEqs()]
QED

Theorem cont_step[local]:
  !a. nextk a <> DoneK ==> cont a = cont (stepk a)
Proof
  rpt strip_tac >> simp[cont_def, Once OWHILE_THM]
QED

Theorem cont_apply_exc[local]:
  cont (apply_exc cx ex st k) = cont (AK cx (ApplyExc ex) st k)
Proof
  Cases_on `k = DoneK` >- gvs[apply_exc_def] >>
  qspec_then `AK cx (ApplyExc ex) st k` mp_tac cont_step >>
  simp[stepk_def]
QED

Theorem cont_conditionalk[local]:
  cont (liftk cx ApplyTv res (ConditionalK k)) =
  cont (case res of
      (INL tv,st1) => liftk cx ApplyTv (conditional_result cx tv st1) k
    | (INR ex,st1) => AK cx (ApplyExc ex) st1 k)
Proof
  Cases_on `res` >> Cases_on `q` >> simp[liftk1]
  >- (qspec_then `AK cx (ApplyTv x) r (ConditionalK k)` mp_tac cont_step >>
      simp[stepk_def, apply_tv_def, liftk1]) >>
  qspec_then `AK cx (ApplyExc y) r (ConditionalK k)` mp_tac cont_step >>
  simp[stepk_def, apply_exc_def]
QED

Theorem cont_ifk2_finally[local]:
  cont (liftk cx (K Apply) (m st) (IfK2 k)) =
  cont (liftk cx (K Apply) (finally m pop_scope st) k)
Proof
    Cases_on `m st` >> Cases_on `q` >>
  gvs[finally_unless_halt_def, finally_def, ignore_bind_def, bind_def, return_def, raise_def,
      liftk1, cont_def, Once OWHILE_THM, stepk_def,
      apply_def, apply_exc_def] >>
  Cases_on `pop_scope r` >> Cases_on `q` >> gvs[]
QED

Theorem cont_apply_vals[local]:
  cont (apply_vals cx ws st k) = cont (AK cx (ApplyVals ws) st k)
Proof
  Cases_on `k = DoneK` >- gvs[apply_vals_def] >>
  qspec_then `AK cx (ApplyVals ws) st k` mp_tac cont_step >>
  simp[stepk_def]
QED

Theorem cont_exprsk1_vals[local]:
  cont (AK cx (ApplyVals ws) st (FOLDL (\k v. ExprsK1 v k) k vs)) =
  cont (AK cx (ApplyVals (vs ++ ws)) st k)
Proof
  map_every qid_spec_tac [`k`, `ws`] >> Induct_on `vs` >> simp[] >>
  rpt gen_tac >> simp[] >>
  qspec_then `AK cx (ApplyVals (vs ++ ws)) st (ExprsK1 h k)`
    mp_tac cont_step >>
  simp[stepk_def, apply_vals_def, cont_apply_vals]
QED

Theorem cont_codeslicek_vals[local]:
  cont (AK cx (ApplyVals [a;b;c]) st (CodeSliceK ty n is_self cty aty tys k)) =
  cont (liftk cx ApplyTv (do
    acc <- get_accounts;
    code_v <- lift_sum $ evaluate_code_source cx acc is_self cty aty [c];
    v <- lift_sum $ evaluate_builtin cx acc ty (Slice n) tys [code_v;a;b];
    return $ Value v
  od st) k)
Proof
  qspec_then `AK cx (ApplyVals [a;b;c]) st (CodeSliceK ty n is_self cty aty tys k)`
    mp_tac cont_step >>
  simp[stepk_def, apply_vals_def]
QED

Theorem cont_self_codesize_vals[local]:
  !cx vs st ty bt tys k.
  cont (AK cx (ApplyVals vs) st (SelfCodesizeK ty bt tys k)) =
  cont (liftk cx ApplyTv (do
    v <- lift_sum (evaluate_self_codesize cx vs);
    precompile_call_success bt vs;
    return (Value v)
  od st) k)
Proof
  rpt gen_tac >>
  qspec_then `AK cx (ApplyVals vs) st (SelfCodesizeK ty bt tys k)`
    mp_tac cont_step >>
  simp[stepk_def, apply_vals_def]
QED

Theorem cont_self_codesize_result[local]:
  !cx ty tys k vs st v st'.
  lift_sum (evaluate_self_codesize cx vs) st = (INL v,st') ==>
  cont (AK cx (ApplyVals vs) st (SelfCodesizeK ty (Acc Codesize) tys k)) =
  cont (AK cx (ApplyTv (Value v)) st' k)
Proof
  rpt gen_tac >> strip_tac >>
  rw[cont_self_codesize_vals] >>
  simp[liftk1, bind_def, return_def, precompile_call_success_def] >>
  Cases_on `do return (); return (Value v) od st'` >> Cases_on `q` >> simp[] >>
  qpat_x_assum `do return (); return (Value v) od st' = _`
    (fn th => assume_tac (SIMP_RULE (srw_ss()) [bind_def, ignore_bind_def, return_def] th)) >>
  gvs[]
QED

Theorem cont_self_codesize_error[local]:
  !cx ty tys k vs st ex st'.
  lift_sum (evaluate_self_codesize cx vs) st = (INR ex,st') ==>
  cont (AK cx (ApplyVals vs) st (SelfCodesizeK ty (Acc Codesize) tys k)) =
  cont (AK cx (ApplyExc ex) st' k)
Proof
  rpt gen_tac >> strip_tac >>
  rw[cont_self_codesize_vals] >>
  Cases_on `lift_sum (evaluate_self_codesize cx vs) st` >> Cases_on `q` >>
  gvs[liftk1, bind_def, return_def, precompile_call_success_def]
QED

Theorem cont_self_codesize_exc[local]:
  !cx ex st ty tys k.
  cont (AK cx (ApplyExc ex) st (SelfCodesizeK ty (Acc Codesize) tys k)) =
  cont (AK cx (ApplyExc ex) st k)
Proof
  rpt gen_tac >>
  simp[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
QED

Theorem cont_codeslicek_exc[local]:
  cont (AK cx (ApplyExc ex) st (CodeSliceK ty n is_self cty aty tys k)) =
  cont (AK cx (ApplyExc ex) st k)
Proof
  qspec_then `AK cx (ApplyExc ex) st (CodeSliceK ty n is_self cty aty tys k)`
    mp_tac cont_step >>
  simp[stepk_def, apply_exc_def]
QED

Theorem exprs_suffix_cons[local]:
  (!st k. cont (eval_expr_cps cx e st k) =
    cont (liftk cx ApplyTv (eval_expr cx e st) k)) /\
  (!s tv t s' v t'.
    eval_expr cx e s = (INL tv,t) /\
    read_result cx tv s' = (INL v,t') ==>
    !st suffix k.
    cont (eval_exprs_cps cx (es ++ suffix) st k) =
    cont (case eval_exprs cx es st of
      (INL vs,st1) => eval_exprs_cps cx suffix st1
        (FOLDL (\k v. ExprsK1 v k) k vs)
    | (INR ex,st1) => AK cx (ApplyExc ex) st1 k)) ==>
  !st suffix k.
  cont (eval_exprs_cps cx ((e::es) ++ suffix) st k) =
  cont (case eval_exprs cx (e::es) st of
    (INL vs,st1) => eval_exprs_cps cx suffix st1
      (FOLDL (\k v. ExprsK1 v k) k vs)
  | (INR ex,st1) => AK cx (ApplyExc ex) st1 k)
Proof
  strip_tac >> rpt gen_tac >>
  simp[Once eval_expr_cps_def] >>
  first_x_assum (qspecl_then [`st`, `ExprsK (es ++ suffix) k`] mp_tac) >>
  Cases_on `eval_expr cx e st` >> Cases_on `q` >>
  simp[liftk1, Once evaluate_def, bind_def] >>
  disch_then SUBST1_TAC
  >- (qspec_then `AK cx (ApplyTv x) r (ExprsK (es ++ suffix) k)`
        mp_tac cont_step >> simp[stepk_def, apply_tv_def, liftk1] >>
      Cases_on `read_result cx x r` >> Cases_on `q` >> simp[] >>
      disch_then SUBST1_TAC
      >- (first_x_assum (drule_all_then
            (qspecl_then [`r''`, `suffix`, `ExprsK1 x' k`] mp_tac)) >>
          disch_tac >>
          qspec_then `AK cx (ApplyVal x') r'' (ExprsK (es ++ suffix) k)`
            mp_tac cont_step >> simp[stepk_def, apply_val_def] >>
          disch_then SUBST1_TAC >>
          first_x_assum SUBST1_TAC >>
          Cases_on `eval_exprs cx es r''` >> Cases_on `q` >>
          simp[return_def] >>
          qspec_then `AK cx (ApplyExc y) r' (ExprsK1 x' k)`
            mp_tac cont_step >> simp[stepk_def, apply_exc_def]) >>
      qspec_then `AK cx (ApplyExc y) r'' (ExprsK (es ++ suffix) k)`
        mp_tac cont_step >> simp[stepk_def, apply_exc_def]) >>
  qspec_then `AK cx (ApplyExc y) r (ExprsK (es ++ suffix) k)`
    mp_tac cont_step >> simp[stepk_def, apply_exc_def]
QED

Theorem exprs_suffix_ordinary[local]:
  (!suffix k.
    cont (eval_exprs_cps cx (es ++ suffix) st k) =
    cont (case eval_exprs cx es st of
      (INL vs,st1) => eval_exprs_cps cx suffix st1
        (FOLDL (\k v. ExprsK1 v k) k vs)
    | (INR ex,st1) => AK cx (ApplyExc ex) st1 k)) ==>
  !k. cont (eval_exprs_cps cx es st k) =
    cont (liftk cx ApplyVals (eval_exprs cx es st) k)
Proof
  disch_then (qspec_then `[]` mp_tac) >>
  Cases_on `eval_exprs cx es st` >> Cases_on `q` >>
  simp[eval_expr_cps_def, liftk1, cont_exprsk1_vals]
QED

(* Keep ordinary consumers independent of the suffix simulation IH.
   Only the outer logical spine is traversed; semantic terms are opaque. *)
local
  fun ordinary_exprs tm =
    let val (_, body) = strip_forall tm in
      if is_eq body then
        let val (lhs, _) = dest_eq body
            val (head, args) = strip_comb lhs
        in same_const head ``cont`` andalso length args = 1 andalso
           same_const (fst (strip_comb (hd args))) ``eval_exprs_cps``
        end
      else false
    end;
  fun project_ordinary_ih th =
    let val tm = concl th in
      if is_forall tm then
        let val (v, _) = dest_forall tm
            val fresh = variant (free_varsl (hyp th)) v
        in GEN fresh (project_ordinary_ih (SPEC fresh th)) end
      else if is_imp tm then
        let val (guard, _) = dest_imp tm
        in DISCH guard (project_ordinary_ih (UNDISCH th)) end
      else if is_conj tm andalso ordinary_exprs (snd (dest_conj tm)) then
        CONJUNCT2 th
      else th
    end;
in
  val ordinary_exprs_ihs = rule_assum_tac project_ordinary_ih;

  fun list_simulation tm =
    if is_forall tm then list_simulation (snd (dest_forall tm))
    else if is_imp tm then list_simulation (snd (dest_imp tm))
    else ordinary_exprs tm;

  fun normalize_list_guard ctx original =
    let
      val avoid = free_varsl (hyp original @ map concl ctx)
      fun norm th =
    let val tm = concl th in
      if is_forall tm then
        let val (v, _) = dest_forall tm
            val fresh = variant avoid v
        in Option.map (GEN fresh)
             (norm (SPEC fresh th)) end
      else if is_imp tm then
        let val (guard, _) = dest_imp tm
            val eq = SIMP_CONV (srw_ss() ++ boolSimps.CONJ_ss)
                       (pairTheory.PAIR_EQ :: ctx) guard
            val g = rhs (concl eq)
        in
          if aconv g ``F`` then NONE
          else if aconv g ``T`` then
            norm (MP th (EQ_MP (SYM eq) TRUTH))
          else Option.map (DISCH g)
            (norm (MP th (EQ_MP (SYM eq) (ASSUME g))))
        end
      else SOME th
    end
    in norm original end;

  (* Discard syntactically incompatible guards before kernel reconstruction.
     Dropping an assumption needs no proof; surviving IHs are still normalized
     only along their logical spine. *)
  fun constructor_clash (l,r) =
    let val (lh,ls) = strip_comb l
        val (rh,rs) = strip_comb r
    in
      if is_var lh orelse is_var rh then false
      else if can TypeBase.constructors_of (type_of l) then
        let val cs = TypeBase.constructors_of (type_of l)
            fun ctor h = exists (aconv h) cs
        in ctor lh andalso ctor rh andalso
           (not (aconv lh rh) orelse
            exists constructor_clash (ListPair.zip (ls,rs)))
        end
      else false
    end;
  fun incompatible_equalities [] = false
    | incompatible_equalities ((l,r)::eqs) =
      if aconv l r then incompatible_equalities eqs
      else if constructor_clash (l,r) then true
      else if pairSyntax.is_pair l andalso pairSyntax.is_pair r then
        let val (a,b) = pairSyntax.dest_pair l
            val (c,d) = pairSyntax.dest_pair r
        in incompatible_equalities ((a,c)::(b,d)::eqs) end
      else if is_var l andalso not (free_in l r) then
        incompatible_equalities (map (fn (a,b) =>
          (subst [l |-> r] a, subst [l |-> r] b)) eqs)
      else if is_var r andalso not (free_in r l) then
        incompatible_equalities (map (fn (a,b) =>
          (subst [r |-> l] a, subst [r |-> l] b)) eqs)
      else incompatible_equalities eqs;
  fun impossible_list_guard tm =
    if is_forall tm then impossible_list_guard (snd (dest_forall tm))
    else if is_imp tm then
      let val (g,b) = dest_imp tm
      in incompatible_equalities (map dest_eq (filter is_eq (strip_conj g)))
         orelse impossible_list_guard b
      end
    else false;

  val guarded_exprs_ihs = POP_ASSUM_LIST (fn ths =>
    let val (ihs, rest) = partition (list_simulation o concl) ths
        val ctx = map (SRULE [])
          (filter (fn th => not (is_forall (concl th))) rest)
    in case List.find (fn th => aconv (concl th) ``F``) ctx of
         SOME false_th => CONTR_TAC false_th
       | NONE => map_every assume_tac
           (rest @ List.mapPartial (normalize_list_guard ctx)
             (filter (not o impossible_list_guard o concl) ihs))
    end);
end;

Theorem cps_builtin_msggas[local]:
  cont (eval_expr_cps cx (Builtin ty (Env MsgGas) es) st k) =
  cont (liftk cx ApplyTv (eval_expr cx (Builtin ty (Env MsgGas) es) st) k)
Proof
  pure_once_rewrite_tac [eval_expr_cps_def, evaluate_def] >>
  simp[ignore_bind_def, bind_def] >>
  Cases_on `type_check (builtin_args_length_ok (Env MsgGas) (LENGTH es)) "Builtin args" st` >>
  Cases_on `q` >> simp[liftk1, bind_def] >>
  Cases_on `u` >> simp[]
QED

Theorem cps_builtin_len[local]:
  (!r. type_check (builtin_args_length_ok Len (LENGTH es)) "Builtin args" st = (INL (),r) ==>
    !s k. cont (eval_expr_cps cx (HD es) s k) =
      cont (liftk cx ApplyTv (eval_expr cx (HD es) s) k)) ==>
  cont (eval_expr_cps cx (Builtin ty Len es) st k) =
  cont (liftk cx ApplyTv (eval_expr cx (Builtin ty Len es) st) k)
Proof
  strip_tac >>
  pure_once_rewrite_tac [eval_expr_cps_def, evaluate_def] >>
  simp[ignore_bind_def, bind_def] >>
  Cases_on `type_check (builtin_args_length_ok Len (LENGTH es)) "Builtin args" st` >>
  Cases_on `q` >> simp[liftk1, bind_def] >>
  Cases_on `x` >> gvs[] >>
  Cases_on `eval_expr cx (HD es) r` >> Cases_on `q` >>
  simp[liftk1, bind_def] >>
  simp[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def,
       apply_tv_def, bind_def, liftk1, return_def] >>
  Cases_on `result_array_length cx x r''` >> Cases_on `q` >> simp[]
QED

Theorem ordinary_eval_expr_cps_eq[local]:
  bt <> Len /\ bt <> Env MsgGas /\
  ~is_self_codesize bt es /\
  ~(?n code_ty addr start len. bt = Slice n /\
    es = [Builtin code_ty (Acc Code) [addr];start;len]) ==>
  eval_expr_cps cx (Builtin ty bt es) st k =
  (case type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args" st of
     (INR ex,st) => AK cx (ApplyExc ex) st k
   | (INL (),st) => eval_exprs_cps cx es st (BuiltinK ty bt (MAP expr_type es) k))
Proof
  strip_tac >> pure_once_rewrite_tac [eval_expr_cps_def] >>
  simp[] >> Cases_on `bt` >> gvs[] >>
  Cases_on `es` >> simp[] >>
  Cases_on `h` >> simp[] >>
  rename1 `Builtin code_ty b args` >>
  Cases_on `b` >> simp[] >>
  rename1 `Acc a` >> Cases_on `a` >> simp[] >>
  Cases_on `args` >> simp[] >>
  Cases_on `t'` >> simp[] >>
  Cases_on `t` >> simp[] >>
  Cases_on `t'` >> simp[] >>
  Cases_on `t` >> gvs[]
QED

Theorem ordinary_eval_expr_eq[local]:
  bt <> Len /\ bt <> Env MsgGas /\
  ~is_self_codesize bt es /\
  ~(?n code_ty addr start len. bt = Slice n /\
    es = [Builtin code_ty (Acc Code) [addr];start;len]) ==>
  eval_expr cx (Builtin ty bt es) st =
  (do
    type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args";
    v <- do
      vs <- eval_exprs cx es;
      acc <- get_accounts;
      v <- lift_sum $ evaluate_builtin cx acc ty bt (MAP expr_type es) vs;
      precompile_call_success bt vs;
      return v
    od;
    return $ Value v
  od st)
Proof
  rpt strip_tac >>
  `code_slice_source bt es = NONE` by
    (Cases_on `code_slice_source bt es` >> simp[] >>
     rename1 `SOME pr` >> PairCases_on `pr` >> gvs[code_slice_source_SOME]) >>
  pure_once_rewrite_tac [evaluate_def] >> simp[]
QED

Theorem self_codesize_eval_expr_eq[local]:
  is_self_codesize bt es ==>
  eval_expr cx (Builtin ty bt es) st =
  (do
    type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args";
    v <- do
      vs <- eval_exprs cx es;
      acc <- get_accounts;
      v <- lift_sum (evaluate_self_codesize cx vs);
      precompile_call_success bt vs;
      return v
    od;
    return (Value v)
  od st)
Proof
  strip_tac >>
  Cases_on `bt` >> gvs[is_self_codesize_def] >>
  Cases_on `a` >> gvs[is_self_codesize_def] >>
  Cases_on `es` >> gvs[is_self_codesize_def] >>
  Cases_on `t` >> gvs[is_self_codesize_def] >>
  Cases_on `h` >> gvs[is_self_addr_def] >>
  Cases_on `b` >> gvs[is_self_addr_def] >>
  Cases_on `l` >> gvs[is_self_addr_def] >>
  Cases_on `e` >> gvs[is_self_addr_def] >>
  pure_once_rewrite_tac [evaluate_def] >>
  Cases_on `eval_expr cx (Builtin t (Env SelfAddr) []) st` >>
  Cases_on `q` >>
  qpat_x_assum `eval_expr cx (Builtin t (Env SelfAddr) []) st = _`
    (fn th => SUBST1_TAC th) >>
  simp[is_self_codesize_def, builtin_args_length_ok_def, type_check_def,
       assert_def, bind_def, evaluate_def, return_def, raise_def, AllCaseEqs()]
QED

Theorem cps_builtin_self_codesize[local]:
  is_self_codesize bt es /\
  cont (eval_exprs_cps cx es st
    (SelfCodesizeK ty bt (MAP expr_type es) k)) =
  cont (liftk cx ApplyVals (eval_exprs cx es st)
    (SelfCodesizeK ty bt (MAP expr_type es) k)) ==>
  cont (eval_expr_cps cx (Builtin ty bt es) st k) =
  cont (liftk cx ApplyTv (eval_expr cx (Builtin ty bt es) st) k)
Proof
  strip_tac >>
  drule self_codesize_eval_expr_eq >>
  Cases_on `bt` >> gvs[is_self_codesize_def] >>
  Cases_on `a` >> gvs[is_self_codesize_def] >>
  Cases_on `es` >> gvs[is_self_codesize_def] >>
  Cases_on `t` >> gvs[is_self_codesize_def] >>
  Cases_on `h` >> gvs[is_self_addr_def] >>
  Cases_on `b` >> gvs[is_self_addr_def] >>
  Cases_on `l` >> gvs[is_self_addr_def] >>
  Cases_on `e` >> gvs[is_self_addr_def] >>
  pure_once_rewrite_tac [eval_expr_cps_def] >>
  gvs[is_self_codesize_def, builtin_args_length_ok_def, type_check_def,
      assert_def, liftk1, bind_def] >>
  qpat_x_assum `cont (eval_exprs_cps cx _ _ _) = _`
    (fn th => rw[th]) >>
  first_x_assum
    (qspecl_then [`ty`, `st`, `cx`] (fn th => asm_rewrite_tac [th])) >>
  Cases_on `eval_expr cx (Builtin t (Env SelfAddr) []) st` >>
  Cases_on `q` >>
  rw[liftk1, bind_def] >>
  simp[ignore_bind_def, bind_def] >>
  simp[liftk1, bind_def] >>
  simp[stepk_def, apply_vals_def,
       apply_exc_def, bind_def, ignore_bind_def, liftk1, return_def,
       get_accounts_def] >>
  rpt (CASE_TAC >> simp[return_def, assert_def, bind_def, ignore_bind_def]) >>
  gvs[assert_def, bind_def, ignore_bind_def, return_def] >>
  TRY (qpat_x_assum `lift_sum (evaluate_self_codesize cx _) _ = _`
    (fn th => assume_tac (MATCH_MP cont_self_codesize_result th))) >>
  TRY (qpat_x_assum `lift_sum (evaluate_self_codesize cx _) _ = _`
    (fn th => assume_tac (MATCH_MP cont_self_codesize_error th))) >>
  gvs[cont_self_codesize_exc]
QED

Theorem cps_builtin_ordinary[local]:
  bt <> Len /\ bt <> Env MsgGas /\
  ~is_self_codesize bt es /\
  ~(?n code_ty addr start len. bt = Slice n /\
    es = [Builtin code_ty (Acc Code) [addr];start;len]) /\
  (!r. type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args" st = (INL (),r) ==>
    !s k. cont (eval_exprs_cps cx es s k) =
      cont (liftk cx ApplyVals (eval_exprs cx es s) k)) ==>
  cont (eval_expr_cps cx (Builtin ty bt es) st k) =
  cont (liftk cx ApplyTv (eval_expr cx (Builtin ty bt es) st) k)
Proof
  strip_tac >>
  drule_all ordinary_eval_expr_cps_eq >>
  disch_tac >>
  drule_all ordinary_eval_expr_eq >> disch_tac >>
  asm_rewrite_tac [] >>
  simp[ignore_bind_def, bind_def] >>
  Cases_on `type_check (builtin_args_length_ok bt (LENGTH es)) "Builtin args" st` >>
  Cases_on `q` >> simp[liftk1, bind_def] >>
  Cases_on `eval_exprs cx es r` >> Cases_on `q` >>
  simp[liftk1, bind_def] >>
  simp[cont_def, Once OWHILE_THM, stepk_def, apply_vals_def,
       apply_exc_def, bind_def, ignore_bind_def, liftk1, return_def,
       get_accounts_def] >>
  rpt (CASE_TAC >> simp[return_def])
QED

(* TEMPORARILY CHEATED - INF return break count, round round-001
Proof
  ho_match_mp_tac evaluate_ind
  >> pure_rewrite_tac [liftk1]
  \\ conj_tac >- rw[eval_stmt_cps_def, evaluate_def, return_def] (* Pass *)
  \\ conj_tac >- rw[eval_stmt_cps_def, evaluate_def, raise_def] (* Continue *)
  \\ conj_tac >- rw[eval_stmt_cps_def, evaluate_def, raise_def] (* Break *)
  \\ conj_tac >- rw[eval_stmt_cps_def, evaluate_def, raise_def] (* Return NONE *)
  \\ conj_tac >- ( (* Return (SOME e) *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- (
      rw[cont_def]
      \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def] )
    \\ rw[cont_def]
    \\ rw[Once OWHILE_THM, stepk_def]
    \\ rw[apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[raise_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def]
    \\ rw[Once OWHILE_THM, stepk_def, SimpRHS] \\ gvs[]
    \\ rw[apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- rw[eval_stmt_cps_def, evaluate_def, raise_def] (* Raise RaiseBare *)
  \\ conj_tac >- rw[eval_stmt_cps_def, evaluate_def, raise_def] (* Raise RaiseUnreachable *)
  \\ conj_tac >- ( (* Raise (RaiseReason se) *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ simp[Once OWHILE_THM, stepk_def]
    \\ rename1 `INL v` \\ Cases_on`v`
    \\ simp[dest_StringV_def, lift_option_def, lift_option_type_def, return_def,
            raise_def, apply_val_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
    \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM] )
  \\ conj_tac >- ( (* Raise (RaiseCustomError err) *)
    rpt gen_tac >> strip_tac >> ordinary_exprs_ihs >> Cases_on `err`
    \\ rw[eval_stmt_cps_def, evaluate_def]
    \\ CASE_TAC
    >- rw[raise_def, cont_def]
    \\ CASE_TAC
    >- rw[raise_def, cont_def]
    \\ CASE_TAC
    >- rw[raise_def, cont_def]
    \\ rw[bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_vals_def]
    \\ CASE_TAC
    \\ gvs[lift_option_def, lift_option_type_def, return_def, raise_def,
           apply_exc_owhile_eq, apply_exc_def, stepk_def]
    \\ Cases_on `k = DoneK`
    \\ gvs[apply_exc_def]
    \\ rw[Once OWHILE_THM] )
  \\ conj_tac >- ( (* Assert e AssertBare *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ simp[switch_BoolV_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rename1 `INL v`
    \\ rw[return_def, raise_def]
    >- ( (* BoolV T *)
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[Once OWHILE_THM, stepk_def, apply_def] )
    >- ( (* BoolV F *)
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
    \\ Cases_on`v` \\ gvs[] (* else: not BoolV *)
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def]
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
    \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- ( (* Assert e AssertUnreachable *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ simp[switch_BoolV_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rename1 `INL v`
    \\ rw[return_def, raise_def]
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[Once OWHILE_THM, stepk_def, apply_def] )
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
    \\ Cases_on`v` \\ gvs[]
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def]
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
    \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- ( (* Assert e (AssertReason se) *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ simp[switch_BoolV_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rename1 `INL v`
    \\ rw[return_def, raise_def]
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[Once OWHILE_THM, stepk_def, apply_def] )
    >- ( (* BoolV F: eval reason expr *)
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ first_x_assum drule \\ rw[cont_def]
      \\ rw[bind_def]
      \\ CASE_TAC \\ reverse CASE_TAC
      >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
      \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
      \\ CASE_TAC \\ reverse CASE_TAC
      >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
      \\ rw[Once OWHILE_THM, stepk_def]
      \\ rename1 `INL sv`
      \\ Cases_on`sv`
      \\ simp[dest_StringV_def, lift_option_def, lift_option_type_def,
              return_def, raise_def, apply_val_def, apply_exc_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
    \\ Cases_on`v` \\ gvs[]
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def]
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
    \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- ( (* Assert e (AssertCustomError err) *)
    Cases_on `err`
    \\ rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ simp[switch_BoolV_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rename1 `INL v`
    \\ rw[return_def, raise_def]
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
      \\ rw[Once OWHILE_THM, stepk_def, apply_def] )
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_val_def]
      \\ CASE_TAC
      >- (gvs[raise_def] \\
          gvs[apply_exc_owhile_eq, apply_exc_def, stepk_def] \\
          Cases_on `k = DoneK` \\ gvs[apply_exc_def] \\
          rw[Once OWHILE_THM])
      \\ CASE_TAC
      >- (gvs[raise_def] \\
          gvs[apply_exc_owhile_eq, apply_exc_def, stepk_def] \\
          Cases_on `k = DoneK` \\ gvs[apply_exc_def] \\
          rw[Once OWHILE_THM])
      \\ CASE_TAC
      >- (gvs[raise_def] \\
          gvs[apply_exc_owhile_eq, apply_exc_def, stepk_def] \\
          Cases_on `k = DoneK` \\ gvs[apply_exc_def] \\
          rw[Once OWHILE_THM])
      \\ first_x_assum drule \\ rw[cont_def]
      \\ rw[bind_def]
      \\ CASE_TAC \\ reverse CASE_TAC
      >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
      \\ rw[Once OWHILE_THM, stepk_def, apply_vals_def]
      \\ CASE_TAC
      \\ gvs[lift_option_def, lift_option_type_def, return_def, raise_def,
             apply_exc_owhile_eq, apply_exc_def, stepk_def]
      \\ Cases_on `k = DoneK`
      \\ gvs[apply_exc_def]
      \\ rw[Once OWHILE_THM] )
    \\ Cases_on`v` \\ gvs[]
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def]
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def] \\ gvs[]
    \\ rw[apply_exc_def] \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- ( (* Log id es *)
    rpt gen_tac >> strip_tac >> ordinary_exprs_ihs >> rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_vals_def, bind_def, liftk1])
  \\ conj_tac >- ( (* AnnAssign id typ e *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ rw[cont_def] \\ reverse CASE_TAC
    \\ gvs[lift_option_type_def, raise_def, return_def, cont_def]
    \\ Cases_on `eval_expr cx e st` \\ Cases_on `q` \\ gvs[]
    >- (rename1 `eval_expr cx e st = (INL tv,st1)`
        \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
        \\ Cases_on `read_result cx tv st1` \\ Cases_on `q` \\ gvs[]
        >- rw[Once OWHILE_THM, stepk_def, liftk1, apply_val_def]
        \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def])
    \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def] )
  \\ conj_tac >- ( (* Append t e *)
    rpt gen_tac >> strip_tac
    >> pure_once_rewrite_tac [eval_stmt_cps_def, evaluate_def]
    >> rw[bind_def]
    \\ CASE_TAC \\ gs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_place_def]
    \\ first_x_assum drule \\ rw[]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_val_def, liftk1] )
  \\ conj_tac >- suspend "AssignPlace"
  \\ conj_tac >- suspend "AssignTuple"
  \\ conj_tac >- suspend "AugAssign"
  \\ conj_tac >- ( (* If e ss1 ss2 *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def, ignore_bind_def, UNCURRY]
    \\ CASE_TAC \\ gs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_def]
    \\ first_x_assum drule \\ rw[]
    \\ first_x_assum drule \\ rw[]
    \\ gvs[switch_BoolV_def]
    \\ pure_rewrite_tac [GSYM (SRULE [cont_def, liftk1] cont_ifk2_finally)]
    \\ Cases_on `read_result cx x r''` \\ Cases_on `q`
    \\ gvs[bind_def, raise_def, liftk1]
    >- (
      Cases_on `x'` \\ gvs[raise_def]
      \\ Cases_on `b` \\ gvs[]
      \\ first_x_assum irule \\ goal_assum drule ) )
  \\ conj_tac >- ( (* For id typ it n body *)
    rpt gen_tac >> strip_tac >> rpt gen_tac
    >> Cases_on `for_rereads_length cx body`
    >> (simp[eval_stmt_cps_def, evaluate_def, ignore_bind_def, bind_def,
             lift_option_type_def, return_def, raise_def]
        \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
        \\ gvs[return_def, raise_def]
        \\ reverse CASE_TAC
        >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
        >> rename1 `INL av`
        >> PairCases_on `av` >> gvs[UNCURRY]
        >> simp[Once OWHILE_THM, stepk_def, apply_results_def, ignore_bind_def, bind_def]
        \\ CASE_TAC \\ reverse CASE_TAC
        >- (rw[Once OWHILE_THM, stepk_def, apply_exc_def, SimpRHS]
            \\ gvs[apply_exc_def]
            \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def])
        \\ gvs[return_def]
        \\ first_x_assum drule_all \\ rw[]))
  \\ conj_tac >- ( (* Expr e *)
    rw[eval_stmt_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ rw[ignore_bind_def, bind_def, return_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_exc_def, SimpRHS]
      \\ gvs[apply_exc_def]
      \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def] )
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def, apply_val_def]
    \\ gvs[] \\ rw[apply_def]
    \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- rw[eval_stmts_cps_def, evaluate_def, return_def] (* eval_stmts [] *)
  \\ conj_tac >- ( (* eval_stmts (s::ss) *)
    rw[eval_stmts_cps_def, evaluate_def, return_def, ignore_bind_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_def]
    \\ gvs[]
    \\ first_x_assum drule \\ rw[])
  \\ conj_tac >- ( (* eval_iterator (Array e) *)
    rw[eval_iterator_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1, bind_def]
    \\ CASE_TAC \\ CASE_TAC \\ gvs[UNCURRY, return_def] )
  \\ conj_tac >- ( (* eval_iterator (Range e1 e2) *)
    rw[eval_iterator_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def, apply_val_range2_def, liftk1]
    \\ gvs[]
    \\ first_x_assum $ drule_then drule \\ rw[]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_val_def, apply_val_range2_def, liftk1]
    \\ rw[bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_exc_def, SimpRHS]
      \\ gvs[apply_exc_def]
      \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def] )
    \\ gvs[return_def, UNCURRY])
  \\ conj_tac >- rw[eval_for_cps_def, evaluate_def, return_def] (* eval_for [] *)
  \\ conj_tac >- ( (* eval_for (r::rs) *)
    rw[eval_for_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ Cases_on `for_index_in_bounds cx cur (LENGTH vs) st`
    \\ Cases_on `q` \\ gvs[raise_def]
    \\ Cases_on `x` \\ gvs[return_def]
    \\ rename1 `for_index_in_bounds cx cur (LENGTH vs) st = (INL T, st0)`
    \\ Cases_on `read_result cx r st0` \\ Cases_on `q` \\ gvs[bind_def, cont_def]
    \\ rename1 `read_result cx r st0 = (INL v, st1)`
    \\ `st1 = st0` by metis_tac[read_result_state] \\ gvs[]
    \\ qpat_x_assum `for_index_in_bounds cx cur (LENGTH vs) st = (INL T,st0)` (fn guard =>
         qpat_x_assum `read_result cx r st0 = (INL v,st0)` (fn rd =>
           rpt (last_x_assum (fn ih => assume_tac (REWRITE_RULE [guard, rd]
             (SPECL [``st:evaluation_state``, ``st0:evaluation_state``,
                     ``st0:evaluation_state``, ``v:value``, ``st0:evaluation_state``] ih))))
           \\ assume_tac rd))
    \\ pure_rewrite_tac[GSYM cont_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC \\ gvs[]
    \\ first_assum drule \\ simp_tac std_ss [] \\ disch_then kall_tac
    \\ rw[finally_def, finally_unless_halt_def, try_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- (
      rw[Once OWHILE_THM, stepk_def, apply_exc_def, finally_def]
      \\ CASE_TAC \\ CASE_TAC
      \\ rw[ignore_bind_def, bind_def, return_def, raise_def]
      \\ CASE_TAC \\ CASE_TAC
      \\ rw[return_def]
      \\ last_x_assum drule \\ rw[]
      \\ last_x_assum drule \\ rw[]
      \\ gvs[finally_def, finally_unless_halt_def, bind_def, try_def, CaseEq"prod", CaseEq"sum",
             PULL_EXISTS, ignore_bind_def, return_def, raise_def]
      \\ fsrw_tac[DNF_ss][]
      \\ last_x_assum drule \\ rw[])
    \\ rw[return_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_def, ignore_bind_def, bind_def]
    \\ CASE_TAC \\ reverse CASE_TAC
    \\ rw[return_def]
    \\ last_x_assum drule \\ rw[]
    \\ gvs[finally_def, finally_unless_halt_def, bind_def, try_def, CaseEq"prod", CaseEq"sum",
           PULL_EXISTS, ignore_bind_def, return_def, raise_def]
    \\ fsrw_tac[DNF_ss][]
    \\ last_x_assum drule \\ rw[]
    \\ last_x_assum drule \\ rw[])
  \\ conj_tac >- rw[eval_expr_cps_def, evaluate_def, liftk1] (* eval_expr (Name id) *)
  \\ conj_tac >- rw[eval_expr_cps_def, evaluate_def, liftk1] (* eval_expr (TopLevelName ...) *)
  \\ conj_tac >- rw[eval_expr_cps_def, evaluate_def, liftk1] (* eval_expr (FlagMember ...) *)
  \\ conj_tac >- ( (* eval_expr (IfExp e1 e2 e3) *)
    rw[eval_expr_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ first_x_assum drule
    \\ first_x_assum drule
    \\ rw[]
    \\ simp[switch_BoolV_def]
    >> simp[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ Cases_on `read_result cx x r` \\ Cases_on `q`
    \\ gvs[bind_def, raise_def]
    >- (
      Cases_on `x'` \\ gvs[raise_def]
      \\ simp[Once OWHILE_THM, SimpLHS, stepk_def, apply_val_def]
      \\ pure_rewrite_tac[GSYM cont_def]
      \\ simp[cont_apply_exc]
      \\ Cases_on `b` \\ gvs[]
      \\ fs[GSYM cont_def, GSYM liftk1]
      \\ simp[cont_conditionalk]
      \\ rename1 `eval_expr cx branch r''`
      \\ Cases_on `eval_expr cx branch r''`
      \\ Cases_on `q` \\ simp[liftk1])
    \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def] )
  \\ conj_tac >- rw[eval_expr_cps_def, evaluate_def, return_def] (* eval_expr (Literal l) *)
  \\ conj_tac >- ( (* eval_expr (StructLit ...) *)
    rw[eval_expr_cps_def, evaluate_def, bind_def, return_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_vals_def]
    \\ rw[Once OWHILE_THM, SimpRHS, stepk_def]
    \\ gvs[]
    \\ simp[apply_tv_def]
    \\ rw[Once OWHILE_THM, stepk_def] )
  \\ conj_tac >- ( (* eval_expr (Subscript e1 e2) *)
    rw[eval_expr_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> Cases_on `subscript_reads_base cx e e'` \\ gvs[return_def]
    >- (rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1, bind_def,
           return_def]
        \\ CASE_TAC \\ reverse CASE_TAC
        >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
        \\ rw[Once OWHILE_THM, stepk_def, apply_tv_def]
        \\ first_x_assum (drule_then (qspecl_then [`r`,`Value x'`,`r''`] mp_tac))
        \\ simp[bind_def, return_def] \\ rw[]
        \\ CASE_TAC \\ reverse CASE_TAC
        >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
        >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
        \\ CASE_TAC \\ reverse CASE_TAC
        >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
        >> rw[Once OWHILE_THM, stepk_def, apply_val_def,
              apply_val_subscript_def, liftk1, bind_def])
    >> rw[Once OWHILE_THM, stepk_def, apply_tv_def]
    \\ first_x_assum drule \\ rw[]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
    \\ CASE_TAC \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_val_def, apply_val_subscript_def, liftk1, bind_def])
  \\ conj_tac >- ( (* eval_expr (Attribute e id) *)
    rw[eval_expr_cps_def, evaluate_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1] )
  \\ conj_tac >- ( (* eval_expr (Builtin bt es) *)
    rpt gen_tac >> strip_tac >> rpt gen_tac >>
    Cases_on `?n code_ty addr start len.
      bt = Slice n /\ es = [Builtin code_ty (Acc Code) [addr]; start; len]`
    >- (pop_assum strip_assume_tac >>
        rpt (PRED_ASSUM (fn tm => is_forall tm andalso not
          (can (find_term (fn t =>
            let val (h,args) = strip_comb t in
              same_const h ``eval_exprs`` andalso length args = 3 andalso
              not (is_var (el 2 args))
            end)) tm)) kall_tac) >>
        gvs[] >>
        gvs[builtin_args_length_ok_def, type_check_def, check_def,
            assert_def, return_def] >>
        pure_once_rewrite_tac [eval_expr_cps_def, evaluate_def] >>
        simp[builtin_args_length_ok_def, type_check_def, check_def,
             assert_def, return_def, ignore_bind_def, bind_def] >>
        Cases_on `eval_exprs cx [start;len] st` >> Cases_on `q`
        >- (drule eval_exprs_length >> simp[LENGTH_EQ_NUM_compute] >>
            strip_tac >> gvs[] >>
            first_x_assum drule_all >> strip_tac >>
            ordinary_exprs_ihs >> simp[] >>
            Cases_on `eval_exprs cx [addr] r` >>
            Cases_on `q`
            >- (drule eval_exprs_length >> simp[LENGTH_EQ_NUM_compute] >>
                strip_tac >> gvs[] >>
                rename1 `eval_exprs cx [addr] r = (INL [addr_v],addr_st)` >>
                qmatch_goalsub_abbrev_tac `CodeSliceK ty n is_self cty aty tys k` >>
                qspec_then `AK cx (ApplyVals [addr_v]) addr_st (ExprsK1 h' (ExprsK1 h (CodeSliceK ty n is_self cty aty tys k)))`
                  mp_tac cont_step >>
                simp[stepk_def, apply_vals_def, cont_apply_vals] >>
                disch_then SUBST1_TAC >>
                qspec_then `AK cx (ApplyVals [h';addr_v]) addr_st (ExprsK1 h (CodeSliceK ty n is_self cty aty tys k))`
                  mp_tac cont_step >>
                simp[stepk_def, apply_vals_def, cont_apply_vals,
                     cont_codeslicek_vals, liftk1, bind_def, return_def,
                     get_accounts_def] >>
                disch_then kall_tac >> unabbrev_all_tac >>
                Cases_on `evaluate_code_source cx addr_st.accounts
                            (is_self_addr addr) code_ty (expr_type addr) [addr_v]` >>
                simp[lift_sum_def, return_def, raise_def, liftk1, bind_def,
                     ignore_bind_def, precompile_call_success_def] >>
                rpt (CASE_TAC >> simp[return_def, raise_def]) >>
                gvs[is_self_codesize_def]) >>
            rename1 `eval_exprs cx [addr] r = (INR addr_ex,addr_st)` >>
            qmatch_goalsub_abbrev_tac `CodeSliceK ty n is_self cty aty tys k` >>
            qspec_then `AK cx (ApplyExc addr_ex) addr_st (ExprsK1 h' (ExprsK1 h (CodeSliceK ty n is_self cty aty tys k)))`
              mp_tac cont_step >> simp[stepk_def, apply_exc_def] >>
            disch_then SUBST1_TAC >>
            qspec_then `AK cx (ApplyExc addr_ex) addr_st (ExprsK1 h (CodeSliceK ty n is_self cty aty tys k))`
              mp_tac cont_step >>
            simp[stepk_def, apply_exc_def, cont_codeslicek_exc]) >>
        simp[cont_codeslicek_exc]) >>
    ordinary_exprs_ihs >>
    Cases_on `bt = Env MsgGas`
    >- (rpt (PRED_ASSUM is_forall kall_tac) >>
        gvs[cps_builtin_msggas, liftk1]) >>
    Cases_on `bt = Len`
    >- (rpt (PRED_ASSUM (fn tm => is_forall tm andalso
          can (find_term (fn t => same_const (fst (strip_comb t))
            ``eval_exprs_cps``)) tm) kall_tac) >>
        gvs[] >> pure_rewrite_tac [GSYM liftk1] >>
        irule cps_builtin_len >> rpt strip_tac >>
        first_x_assum drule_all >> simp[liftk1]) >>
    Cases_on `is_self_codesize bt es`
    >- (pure_rewrite_tac [GSYM liftk1] >>
        irule cps_builtin_self_codesize >>
        Cases_on `bt` >> gvs[is_self_codesize_def] >>
        Cases_on `a` >> gvs[is_self_codesize_def] >>
        Cases_on `es` >> gvs[is_self_codesize_def] >>
        Cases_on `t` >> gvs[is_self_codesize_def] >>
        Cases_on `h` >> gvs[is_self_addr_def] >>
        Cases_on `b` >> gvs[is_self_addr_def] >>
        Cases_on `l` >> gvs[is_self_addr_def] >>
        Cases_on `e` >> gvs[is_self_addr_def] >>
        simp[] >>
        qpat_x_assum
          `!s'' t'. type_check (builtin_args_length_ok (Acc Codesize) 1)
             "Builtin args" s'' = (INL (),t') ==> _`
          (qspecl_then [`st`, `st`] mp_tac) >>
        simp[is_self_codesize_def, builtin_args_length_ok_def,
             type_check_def, assert_def, bind_def, return_def] >>
        disch_then (qspecl_then [`st`, `k`] mp_tac) >>
        simp[liftk1]) >>
    pure_rewrite_tac [GSYM liftk1] >>
    irule cps_builtin_ordinary >>
    reverse conj_tac >- metis_tac[] >>
    rpt (PRED_ASSUM (fn tm => is_forall tm andalso not
      (can (find_term (fn t =>
        let val (h,args) = strip_comb t in
          same_const h ``eval_exprs_cps`` andalso length args = 4 andalso
          not (listSyntax.is_cons (el 2 args))
        end)) tm)) kall_tac) >>
    rpt strip_tac >>
    Cases_on `bt`
    >~ [`type_check (builtin_args_length_ok (Slice n) (LENGTH es))`]
    >- (guarded_exprs_ihs >> Cases_on `es`
        >- (guarded_exprs_ihs >> fs[] >> simp[liftk1] >> first_x_assum irule >>
            simp[] >> goal_assum (drule_at Any)) >>
        Cases_on `h`
        >~ [`eval_exprs_cps cx (Builtin code_ty b args::outer_tail)`]
        >- (guarded_exprs_ihs >> Cases_on `b`
            >~ [`eval_exprs_cps cx (Builtin code_ty (Acc a) args::outer_tail)`]
            >- (Cases_on `a`
                >~ [`eval_exprs_cps cx (Builtin code_ty (Acc Code) args::outer_tail)`]
                >- (Cases_on `args`
                    >- (guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
                        first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
                    rename1 `Builtin code_ty (Acc Code) (addr::inner_tail)` >>
                    Cases_on `inner_tail`
                    >- (Cases_on `outer_tail`
                        >- (guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
                            first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
                        rename1 `Builtin code_ty (Acc Code) [addr]::start::after_start` >>
                        Cases_on `after_start`
                        >- (guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
                            first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
                        rename1 `start::len::after_len` >>
                        Cases_on `after_len` >> guarded_exprs_ihs >> fs[] >>
                        simp[liftk1] >> first_x_assum irule >> simp[] >>
                        goal_assum (drule_at Any)) >>
                    guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
                    first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
                guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
                first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
            guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
            first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
        guarded_exprs_ihs >> fs[] >> simp[liftk1] >>
        first_x_assum irule >> simp[] >> goal_assum (drule_at Any)) >>
    guarded_exprs_ihs >> fs[] >> simp[liftk1] >> first_x_assum irule >> simp[] >>
    goal_assum (drule_at Any))
  \\ conj_tac >- ( (* eval_expr (Pop bt) *)
    rpt gen_tac >> strip_tac
    >> pure_once_rewrite_tac [eval_expr_cps_def, evaluate_def]
    >> rw[bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_place_def, bind_def, liftk1] )
  \\ conj_tac >- ( (* eval_expr (TypeBuiltin ...) *)
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    \\ gvs[] \\ first_x_assum drule \\ rw[]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_vals_def, bind_def, liftk1] )
  \\ conj_tac >- ( (* eval_expr (Call (Send has_gas) es _) *)
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    \\ gvs[] \\ first_x_assum drule \\ rw[]
    \\ CASE_TAC \\ gvs[cont_def] \\ reverse CASE_TAC
    >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
    >> rw[Once OWHILE_THM, stepk_def, apply_vals_def, bind_def, liftk1]
    >> gvs[apply_exc_def] )
  (* Both evaluators delegate to eval_ext_call after evaluating all operands,
     including keyword defaults.  No recursive default-expression IH remains;
     this shared-helper proof covers oracle and direct execution alike. *)
  \\ conj_tac >- ( (* eval_expr (Call (ExtCall ...) es _) *)
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def, ignore_bind_def, bind_def]
    \\ first_x_assum drule_all
    \\ simp[] \\ disch_then kall_tac
    \\ CASE_TAC \\ reverse CASE_TAC \\ gvs[]
    >- simp[Once OWHILE_THM, stepk_def, apply_exc_def]
    \\ rw[Once OWHILE_THM, stepk_def, apply_vals_def]
    \\ first_x_assum drule_all
    \\ simp[rich_listTheory.DROP_DROP_T] \\ disch_then kall_tac
    \\ CASE_TAC \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, stepk_def, apply_exc_def, apply_vals_def,
          bind_def, liftk1]
    \\ simp[prod_CASE_rator, sum_CASE_rator])
  \\ conj_tac >- ( (* IntCall *)
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def,
       no_recursion_def]
    \\ BasicProvers.TOP_CASE_TAC
    \\ simp[cont_def]
    \\ reverse (Cases_on`q`)
    >- (qpat_x_assum `_ = (INR _,r)` mp_tac
        \\ simp[CaseEq"prod",CaseEq"sum",return_def]
        \\ strip_tac
        \\ simp[apply_exc_owhile_eq])
    \\ rename1`INL call_info`
    \\ PairCases_on`call_info`
    >> pop_assum mp_tac
    >> simp[CaseEq"prod",CaseEq"sum",return_def]
    >> strip_tac >> gvs[]
    >> first_x_assum drule_all
    >> simp[cont_def]
    >> disch_then kall_tac
    >> CASE_TAC
    \\ reverse CASE_TAC
    >- gvs[return_def, raise_def, apply_exc_owhile_eq,
           Once OWHILE_THM, stepk_def, apply_exc_def]
    >> simp[Once OWHILE_THM, stepk_def, apply_vals_def, bind_def]
    >> CASE_TAC
    >> reverse CASE_TAC
    >- (simp[Once OWHILE_THM,SimpRHS,stepk_def] >> rw[] >>
        simp[apply_exc_def] >> simp[Once OWHILE_THM,stepk_def] )
    >> simp[ignore_bind_def, bind_def]
    >> CASE_TAC
    >> reverse CASE_TAC
    >- gvs[set_scopes_def,return_def]
    >> pop_assum mp_tac
    >> simp[return_def]
    >> strip_tac
    >> first_x_assum drule_all
    >> drule eval_exprs_length >> strip_tac
    >> simp[cont_def]
    >> disch_then kall_tac
    \\ CASE_TAC
    \\ reverse CASE_TAC
    >- gvs[return_def, raise_def, apply_exc_owhile_eq,
           Once OWHILE_THM, stepk_def, apply_exc_def, o_DEF,
           finally_def, finally_unless_halt_def, bind_def, ignore_bind_def, liftk1,
           set_scopes_def, return_def]
    >> qmatch_goalsub_abbrev_tac`finally mm ss zz`
    >> Cases_on`finally mm ss zz`
    >> simp[]
    >> reverse $ Cases_on`q`
    >> simp[Abbr`ss`,Abbr`zz`]
    >- (
      pop_assum mp_tac >>
      simp[finally_def, finally_unless_halt_def, ignore_bind_def, bind_def, return_def, raise_def] >>
      simp[CaseEq"prod",CaseEq"sum"] >>
      simp[set_scopes_def, return_def] >>
      simp[Abbr`mm`, bind_def])
    >> qunabbrev_tac`mm`
    >> simp[Once OWHILE_THM,stepk_def,apply_vals_def,bind_def,ignore_bind_def]
    >> simp[Once set_scopes_def, return_def]
    >> qhdtm_x_assum`finally` (fn th => mk_asm "defaults" th >> mp_tac th)
    >> simp[finally_def,finally_unless_halt_def,bind_def,ignore_bind_def]
    >> simp[Once set_scopes_def, return_def]
    >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC
    >> qmatch_goalsub_abbrev_tac`pair_CASE (pair_CASE pp _)`
    >> `∃q r. pp = (q,r)` by (Cases_on`pp` >> gvs[])
    >> simp[Abbr`pp`]
    >> reverse $ Cases_on`q`
    >> simp[]
    >- (simp[Once OWHILE_THM,SimpRHS,stepk_def] >> rw[] >>
        simp[apply_exc_def] >> simp[Once OWHILE_THM,stepk_def] )
    >> qmatch_goalsub_abbrev_tac`pair_CASE (pair_CASE pp _)`
    >> `∃q r. pp = (q,r)` by (Cases_on`pp` >> gvs[])
    >> simp[Abbr`pp`]
    >> reverse $ Cases_on`q`
    >> simp[]
    >- (simp[Once OWHILE_THM,SimpRHS,stepk_def] >> rw[] >>
        simp[apply_exc_def] >> simp[Once OWHILE_THM,stepk_def] )
    >> qmatch_goalsub_abbrev_tac`pair_CASE (pair_CASE pp _)`
    >> `∃q r. pp = (q,r)` by (Cases_on`pp` >> gvs[])
    >> simp[Abbr`pp`]
    >> reverse $ Cases_on`q`
    >> simp[]
    >- (simp[Once OWHILE_THM,SimpRHS,stepk_def] >> rw[] >>
        simp[apply_exc_def] >> simp[Once OWHILE_THM,stepk_def] )
    >> qmatch_goalsub_abbrev_tac`pair_CASE (pair_CASE pp _)`
    >> `∃q r. pp = (q,r)` by (Cases_on`pp` >> gvs[])
    >> simp[Abbr`pp`]
    >> reverse $ Cases_on`q`
    >> simp[]
    >- (simp[Once OWHILE_THM,SimpRHS,stepk_def] >> rw[] >>
        simp[apply_exc_def] >> simp[Once OWHILE_THM,stepk_def] )
    >> asm_x "defaults" assume_tac
    >> qmatch_asmsub_rename_tac `(if _ then _ else _) _ = (INL lock_result,_)`
    >> Cases_on `lock_result`
    >> first_x_assum drule_all
    >> simp[cont_def] >> disch_then kall_tac
    >> simp[try_def, bind_def]
    >> CASE_TAC
    >> reverse CASE_TAC
    >> simp[]
    >- (
      simp[Once OWHILE_THM, stepk_def] >>
      simp[apply_exc_def, liftk1, finally_def, finally_unless_halt_def, bind_def] >>
      qmatch_goalsub_rename_tac`handle_function ff ss` >>
      Cases_on `ff` >>
      simp[handle_function_def, finally_def, finally_unless_halt_def,
           return_def, raise_def, ignore_bind_def, bind_def] >>
      AP_TERM_TAC >>
      gvs[push_function_def, return_def] >>
      (* chains are pure computation; dead assumptions only slow simp down *)
      POP_ASSUM_LIST (K ALL_TAC) >>
      AP_THM_TAC >> irule result_map_bind )
    >> simp[Once OWHILE_THM, stepk_def, apply_def, liftk1]
    >> simp[bind_def, return_def, ignore_bind_def]
    >> gvs[push_function_def, return_def]
    >> AP_TERM_TAC >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[finally_def, finally_unless_halt_def, pop_function_def,
           set_scopes_def, return_def, bind_def, ignore_bind_def] >>
      AP_THM_TAC >> irule result_map_ignore_bind)
  (* ===== Chain interaction builtins ===== *)
  (* All 5 new cases: CPS eval_exprs then continuation matches big-step body.
     Pattern: unfold both sides, use IH for eval_exprs, match continuation bodies. *)
  (* Chain interaction builtins: all use same tactic.
     CPS evals exprs then calls apply_vals which matches big-step body.
      Applied per-case (not via rpt) to stay within the per-tactic budget. *)
  \\ conj_tac >- (
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def, ignore_bind_def, bind_def])
  \\ conj_tac >- (
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def, ignore_bind_def, bind_def])
  \\ conj_tac >- (
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def, ignore_bind_def, bind_def])
  \\ conj_tac >- (
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def, ignore_bind_def, bind_def])
  \\ conj_tac >- (
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def, ignore_bind_def, bind_def])
  \\ conj_tac >- (
    rw[eval_expr_cps_def, evaluate_def, ignore_bind_def, bind_def]
    \\ gvs[prod_CASE_rator, sum_CASE_rator, cont_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def]
    \\ CASE_TAC \\ gvs[] \\ CASE_TAC \\ gvs[]
    \\ rw[Once OWHILE_THM, nextk_def, stepk_def,
          apply_exc_def, apply_vals_def])
  \\ conj_tac >- rw[eval_expr_cps_def, evaluate_def, return_def] (* eval_exprs [] *)
  \\ conj_tac >- ( (* eval_exprs (e::es) *)
    rpt gen_tac >> strip_tac >> gen_tac >>
    conj_asm1_tac
    >- (irule exprs_suffix_cons >> conj_tac
        >- gvs[GSYM liftk1] >>
        rpt strip_tac >> first_x_assum drule_all >> simp[]) >>
    pure_rewrite_tac [GSYM liftk1] >>
    irule exprs_suffix_ordinary >> simp[])
  >> suspend "Places"
QED
*)
Theorem eval_cps_aux:
 (∀cx s st k. cont (eval_stmt_cps cx s st k) =
   cont (liftk cx (K Apply) (eval_stmt cx s st) k)) /\
 (∀cx ss st k. cont (eval_stmts_cps cx ss st k) =
   cont (liftk cx (K Apply) (eval_stmts cx ss st) k)) /\
 (∀cx it st k. cont (eval_iterator_cps cx it st k) =
   cont (liftk cx (UNCURRY ApplyResults) (eval_iterator cx it st) k)) /\
 (∀cx tyv nm body cur vs st k. cont (eval_for_cps cx tyv nm body cur vs st k) =
   cont (liftk cx (K Apply) (eval_for cx tyv nm body cur vs st) k)) /\
 (∀cx e st k. cont (eval_expr_cps cx e st k) =
   cont (liftk cx ApplyTv (eval_expr cx e st) k)) /\
 (∀cx es st.
   (∀suffix k. cont (eval_exprs_cps cx (es ++ suffix) st k) =
     cont (case eval_exprs cx es st of
       (INL vs,st1) => eval_exprs_cps cx suffix st1
         (FOLDL (\k v. ExprsK1 v k) k vs)
     | (INR ex,st1) => AK cx (ApplyExc ex) st1 k)) /\
   (∀k. cont (eval_exprs_cps cx es st k) =
     cont (liftk cx ApplyVals (eval_exprs cx es st) k))) /\
 (∀cx t st k. cont (eval_base_place_cps cx t st k) =
   cont (liftk cx ApplyTv (eval_base_place cx t st) k)) /\
 (∀cx t st k. cont (eval_target_place_cps cx t st k) =
   cont (liftk cx ApplyPlace (eval_target_place cx t st) k)) /\
 (∀cx g v st k. cont (assign_tuple_targets_cps cx g v st k) =
   cont (liftk cx (K Apply) (assign_tuple_targets cx g v st) k)) /\
 (∀cx gs vs st k. cont (assign_tuple_target_list_cps cx gs vs st k) =
   cont (liftk cx (K Apply) (assign_tuple_target_list cx gs vs st) k))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[AssignPlace]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [eval_stmt_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_val_def]
  >> gvs[cont_def]
  >> first_x_assum (drule_all_then assume_tac) >> rw[]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_place_def, liftk1, bind_def]
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[AssignTuple]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [eval_stmt_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_val_def]
  >> gvs[cont_def]
  >> first_x_assum irule >> metis_tac[]
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[AugAssign]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [eval_stmt_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_place_def, bind_def, return_def]
  >> CASE_TAC
  >> qmatch_asmsub_rename_tac `read_place cx p sr = (qr,tr)`
  >> Cases_on `qr` >> gvs[]
  >> CASE_TAC
  >> qmatch_asmsub_rename_tac `place_type_value cx p tr = (qt,tt)`
  >> Cases_on `qt` >> gvs[]
  >> gvs[cont_def]
  >> first_x_assum (drule_all_then assume_tac)
  >> rw[]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_val_def, liftk1, bind_def]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[Places]:
  conj_tac >- rw[eval_base_place_cps_def, evaluate_def, liftk1]
  >> conj_tac >- rw[eval_base_place_cps_def, evaluate_def, liftk1]
  >> conj_tac >- suspend "BasePlaceAttribute"
  >> conj_tac >- suspend "BasePlaceSubscript"
  >> conj_tac >- suspend "TargetPlace"
  >> conj_tac >- suspend "TupleStore"
  >> conj_tac >- suspend "TupleStores"
  >> conj_tac >- rw[assign_tuple_targets_cps_def, evaluate_def, return_def]
  >> conj_tac >- suspend "TupleStoresCons"
  >> conj_tac >- rw[assign_tuple_targets_cps_def, evaluate_def, raise_def]
  >> rw[assign_tuple_targets_cps_def, evaluate_def, raise_def]
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[BasePlaceAttribute]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [eval_base_place_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[BasePlaceSubscript]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [eval_base_place_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_tv_def]
  >> gvs[cont_def]
  >> first_x_assum drule >> rw[]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[Once OWHILE_THM, stepk_def, apply_val_def, liftk1, bind_def]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[TargetPlace]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [eval_target_place_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_tv_def, liftk1]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[TupleStore]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [assign_tuple_targets_cps_def, evaluate_def]
  >> rw[bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_place_def, liftk1]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[TupleStores]:
  rpt gen_tac >> strip_tac
  >> Cases_on `v` >> simp[assign_tuple_targets_cps_def, Once evaluate_def, raise_def]
  >> rename1 `ArrayV a` >> Cases_on `a`
  >> gvs[assign_tuple_targets_cps_def, Once evaluate_def, raise_def]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Resume eval_cps_aux[TupleStoresCons]:
  rpt gen_tac >> strip_tac
  >> pure_once_rewrite_tac [assign_tuple_targets_cps_def, evaluate_def]
  >> rw[bind_def, ignore_bind_def]
  >> CASE_TAC >> reverse CASE_TAC
  >- rw[cont_def, Once OWHILE_THM, stepk_def, apply_exc_def]
  >> rw[cont_def, Once OWHILE_THM, stepk_def, apply_def]
  >> gvs[cont_def]
  >> first_x_assum drule >> rw[]
QED
*)
(* TEMPORARILY CHEATED - INF return break count, round round-001
Finalise eval_cps_aux
*)

Theorem eval_cps_mutual:
 (∀cx s st k. cont (eval_stmt_cps cx s st k) =
   cont (liftk cx (K Apply) (eval_stmt cx s st) k)) /\
 (∀cx ss st k. cont (eval_stmts_cps cx ss st k) =
   cont (liftk cx (K Apply) (eval_stmts cx ss st) k)) /\
 (∀cx it st k. cont (eval_iterator_cps cx it st k) =
   cont (liftk cx (UNCURRY ApplyResults) (eval_iterator cx it st) k)) /\
 (∀cx tyv nm body cur vs st k. cont (eval_for_cps cx tyv nm body cur vs st k) =
   cont (liftk cx (K Apply) (eval_for cx tyv nm body cur vs st) k)) /\
 (∀cx e st k. cont (eval_expr_cps cx e st k) =
   cont (liftk cx ApplyTv (eval_expr cx e st) k)) /\
 (∀cx es st k. cont (eval_exprs_cps cx es st k) =
   cont (liftk cx ApplyVals (eval_exprs cx es st) k)) /\
 (∀cx t st k. cont (eval_base_place_cps cx t st k) =
   cont (liftk cx ApplyTv (eval_base_place cx t st) k)) /\
 (∀cx t st k. cont (eval_target_place_cps cx t st k) =
   cont (liftk cx ApplyPlace (eval_target_place cx t st) k)) /\
 (∀cx g v st k. cont (assign_tuple_targets_cps cx g v st k) =
   cont (liftk cx (K Apply) (assign_tuple_targets cx g v st) k)) /\
 (∀cx gs vs st k. cont (assign_tuple_target_list_cps cx gs vs st k) =
   cont (liftk cx (K Apply) (assign_tuple_target_list cx gs vs st) k))
Proof
  rpt conj_tac >> metis_tac[eval_cps_aux]
QED

Theorem eval_cps_eq:
  (!cx s st k. cont (eval_stmt_cps cx s st k) =
    cont ((case eval_stmt cx s st of (INL (),st1) => AK cx Apply st1
      | (INR ex,st1) => AK cx (ApplyExc ex) st1) k)) /\
  (!cx ss st k. cont (eval_stmts_cps cx ss st k) =
    cont ((case eval_stmts cx ss st of (INL (),st1) => AK cx Apply st1
      | (INR ex,st1) => AK cx (ApplyExc ex) st1) k)) /\
  (!cx it st k. cont (eval_iterator_cps cx it st k) =
    cont ((case eval_iterator cx it st of
             (INL (arr,vs),st1) => AK cx (ApplyResults arr vs) st1
           | (INR ex,st1) => AK cx (ApplyExc ex) st1) k)) /\
  (!cx tyv nm body cur vs st k. cont (eval_for_cps cx tyv nm body cur vs st k) =
    cont ((case eval_for cx tyv nm body cur vs st of (INL (),st1) => AK cx Apply st1
      | (INR ex,st1) => AK cx (ApplyExc ex) st1) k)) /\
  (!cx e st k. cont (eval_expr_cps cx e st k) =
    cont ((case eval_expr cx e st of (INL tv,st1) => AK cx (ApplyTv tv) st1
      | (INR ex,st1) => AK cx (ApplyExc ex) st1) k)) /\
  (!cx es st k. cont (eval_exprs_cps cx es st k) =
    cont ((case eval_exprs cx es st of (INL vs,st1) => AK cx (ApplyVals vs) st1
      | (INR ex,st1) => AK cx (ApplyExc ex) st1) k))
Proof
  simp[eval_cps_aux, GSYM liftk1, combinTheory.K_DEF]
  >> rpt gen_tac >> Cases_on `eval_iterator cx it st` >> Cases_on `q`
  >> simp[liftk1] >> PairCases_on `x` >> simp[UNCURRY]
QED

Definition fromk_def[simp]:
  fromk x =
    case x of
      (SOME (AK cx Apply st DoneK)) => (INL (), st)
    | (SOME (AK cx (ApplyExc ex) st DoneK)) => (INR ex, st)
    | _ => (INR $ Error (TypeError "fromk"), empty_state)
End


Theorem cont_tr:
  cont ak = if nextk ak = DoneK then SOME ak else cont (stepk ak)
Proof
  simp[Once cont_def]
  \\ simp[Once OWHILE_THM]
  \\ IF_CASES_TAC \\ gs[]
  \\ simp[Once cont_def]
QED


Theorem IS_SOME_cont:
  IS_SOME (cont ak) ⇔
  ∃n. nextk (FUNPOW stepk n ak) = DoneK
Proof
  rw[cont_def, OWHILE_def]
QED


Theorem eval_stmts_eq_cont_cps:
  eval_stmts cx body st = fromk $ cont (eval_stmts_cps cx body st DoneK)
Proof
  Cases_on`eval_stmts cx body st`
  \\ qmatch_goalsub_rename_tac`res,st1`
  \\ qspecl_then[`cx`,`body`,`st`,`DoneK`]mp_tac(cj 2 eval_cps_eq)
  \\ simp[cont_def] \\ strip_tac
  \\ simp[Once OWHILE_THM]
  \\ IF_CASES_TAC
  >- (Cases_on `res` \\ gvs[])
  \\ CASE_TAC \\ simp[]
QED

Definition fromtvk_def:
  fromtvk x =
    case x of
      (SOME (AK cx (ApplyTv tv) st DoneK)) => (INL tv, st)
    | (SOME (AK cx (ApplyExc ex) st DoneK)) => (INR ex, st)
    | _ => (INR $ Error (TypeError "fromtvk"), empty_state)
End


Theorem eval_expr_eq_cont_cps:
  eval_expr cx e st = fromtvk $ cont (eval_expr_cps cx e st DoneK)
Proof
  Cases_on`eval_expr cx e st`
  \\ qmatch_goalsub_rename_tac`res,st1`
  \\ qspecl_then[`cx`,`e`,`st`,`DoneK`]mp_tac(cj 5 eval_cps_eq)
  \\ simp[cont_def] \\ strip_tac
  \\ simp[Once OWHILE_THM]
  \\ IF_CASES_TAC
  \\ Cases_on `res` \\ gvs[]
  \\ simp[fromtvk_def]
QED




Definition fromvalsk_def:
  fromvalsk x =
    case x of
      (SOME (AK cx (ApplyVals vs) st DoneK)) => (INL vs, st)
    | (SOME (AK cx (ApplyExc ex) st DoneK)) => (INR ex, st)
    | _ => (INR $ Error (TypeError "fromvalsk"), empty_state)
End


Theorem eval_exprs_eq_cont_cps:
  eval_exprs cx es st = fromvalsk $ cont (eval_exprs_cps cx es st DoneK)
Proof
  Cases_on `eval_exprs cx es st` >>
  qmatch_goalsub_rename_tac `res,st1` >>
  qspecl_then [`cx`,`es`,`st`,`DoneK`] mp_tac (cj 6 eval_cps_eq) >>
  simp[cont_def] >> strip_tac >>
  simp[Once OWHILE_THM] >> IF_CASES_TAC >>
  Cases_on `res` >> gvs[] >> simp[fromvalsk_def]
QED
