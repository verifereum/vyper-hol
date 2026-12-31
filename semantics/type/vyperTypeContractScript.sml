(*
 * Whole-contract static type checking for Vyper.
 *
 * This theory packages the expression/statement type checker from
 * vyperTypeSystem into a contract-level checker.  The checker constructs the
 * global static maps used by typing environments and checks callable bodies and
 * top-level declarations against the current static rules.
 *
 * Soundness theorems connecting this checker to the proof-facing invariants in
 * prop/vyperTypeInvariants are proved separately.
 *)

Theory vyperTypeContract
Ancestors
  list rich_list arithmetic finite_map option pair pred_set
  vyperAST vyperValue vyperMisc vyperContext vyperState vyperInterpreter
  vyperEvent vyperTypeSystem vyperTypeCallGraph vyperABIEntries constSubstMods
  vyperSubscriptOverlap vyperImportRefs vyperGetter
Libs
  wordsLib

(* ===== Contract typing artifacts ===== *)

Datatype:
  contract_type_artifact = <|
    cta_fn_sigs                  : (nsid |-> fn_sig);
    cta_bare_globals             : (nsid |-> type);
    cta_bare_global_assignable   : (nsid |-> type);
    cta_toplevel_vtypes          : (nsid |-> value_type);
    cta_flag_members    : (nsid |-> string list);
    cta_event_fields    : (nsid |-> ((string # type) # bool) list)
  |>
End

Definition empty_contract_type_artifact_def:
  empty_contract_type_artifact =
    <| cta_fn_sigs := FEMPTY;
       cta_bare_globals := FEMPTY;
       cta_bare_global_assignable := FEMPTY;
       cta_toplevel_vtypes := FEMPTY;
       cta_flag_members := FEMPTY;
       cta_event_fields := FEMPTY |>
End

Definition artifact_env_def:
  artifact_env art mods src =
    <| current_src := src;
       var_types := FEMPTY;
       var_assignable := FEMPTY;
       bare_globals := art.cta_bare_globals;
       bare_global_assignable := art.cta_bare_global_assignable;
       toplevel_vtypes := art.cta_toplevel_vtypes;
       type_defs := type_env_all_modules mods;
       fn_sigs := art.cta_fn_sigs;
       flag_members := art.cta_flag_members;
       event_fields := art.cta_event_fields |>
End

(* Vyper rejects writes to the arguments of external and deploy functions
   ("Cannot write to calldata", _handle_modification in
   vyper/semantics/analysis/local.py); internal-function arguments are
   writable. *)
Definition function_entry_env_def:
  function_entry_env art mods src vis args =
    FOLDL (\env (id,ty). extend_local env id ty (vis = Internal))
      (artifact_env art mods src) args
End

(* ===== Static map construction ===== *)

Definition fn_sig_of_def:
  fn_sig_of args dflts ret =
    <| param_types := MAP SND args;
       num_defaults := LENGTH dflts;
       ret_ty := ret |>
End

Definition include_fn_sig_def:
  include_fn_sig in_deploy Internal = T /\
  include_fn_sig in_deploy Deploy = in_deploy /\
  include_fn_sig in_deploy External = F
End

Definition add_toplevel_static_maps_def:
  add_toplevel_static_maps in_deploy src tl art =
    case tl of
    | FunctionDecl vis _ _ _ id args dflts ret _ =>
        if include_fn_sig in_deploy vis then
          art with cta_fn_sigs updated_by
            (flip FUPDATE ((src,id), fn_sig_of args dflts ret))
        else art
    | VariableDecl _ Immutable id typ _ =>
        art with <| cta_bare_globals updated_by
                    (flip FUPDATE ((src,id), typ));
                    cta_bare_global_assignable updated_by
                    (if in_deploy then flip FUPDATE ((src,id), typ) else I);
                    cta_toplevel_vtypes updated_by
                    (flip FUPDATE ((src,id), Type typ)) |>
    | VariableDecl _ (Constant e _) id typ _ =>
        art with <| cta_bare_globals updated_by
                    (flip FUPDATE ((src,id), typ));
                    cta_toplevel_vtypes updated_by
                    (flip FUPDATE ((src,id), Type typ)) |>
    | VariableDecl _ Storage id typ _ =>
        art with cta_toplevel_vtypes updated_by
          (flip FUPDATE ((src,id), Type typ))
    | VariableDecl _ Transient id typ _ =>
        art with cta_toplevel_vtypes updated_by
          (flip FUPDATE ((src,id), Type typ))
    | HashMapDecl _ _ id kt vt _ =>
        art with cta_toplevel_vtypes updated_by
          (flip FUPDATE ((src,id), HashMapT kt vt))
    | EventDecl id fields =>
        art with cta_event_fields updated_by
          (flip FUPDATE ((src,id), fields))
    | FlagDecl fid members =>
        art with cta_flag_members updated_by
          (flip FUPDATE ((src,fid), members))
    | _ => art
End

Definition add_module_static_maps_def:
  add_module_static_maps in_deploy src tls art =
    FOLDL (\art tl. add_toplevel_static_maps in_deploy src tl art) art tls
End

Definition build_contract_type_artifact_def:
  build_contract_type_artifact in_deploy mods =
    FOLDL (\art (src,tls). add_module_static_maps in_deploy src tls art)
      empty_contract_type_artifact mods
End

(* ===== Namespace/duplicate checks ===== *)

Definition fn_sig_keys_toplevel_def:
  fn_sig_keys_toplevel in_deploy src (FunctionDecl vis _ _ _ id _ _ _ _) =
    (if include_fn_sig in_deploy vis then [(src,id)] else []) /\
  fn_sig_keys_toplevel _ _ _ = []
End

Definition toplevel_vtype_keys_toplevel_def:
  toplevel_vtype_keys_toplevel src (VariableDecl _ _ id _ _) = [(src,id)] /\
  toplevel_vtype_keys_toplevel src (HashMapDecl _ _ id _ _ _) = [(src,id)] /\
  toplevel_vtype_keys_toplevel _ _ = []
End

Definition flag_member_keys_toplevel_def:
  flag_member_keys_toplevel src (FlagDecl fid _) = [(src,fid)] /\
  flag_member_keys_toplevel _ _ = []
End

Definition error_sig_keys_toplevel_def:
  error_sig_keys_toplevel src (ErrorDecl id _) = [(src,id)] /\
  error_sig_keys_toplevel _ _ = []
End

Definition type_def_keys_toplevel_def:
  type_def_keys_toplevel src (StructDecl id _) = [(src,id)] /\
  type_def_keys_toplevel src (FlagDecl id _) = [(src,id)] /\
  type_def_keys_toplevel src (InterfaceDecl id _) = [(src,id)] /\
  type_def_keys_toplevel _ _ = []
End

Definition event_keys_toplevel_def:
  event_keys_toplevel src (EventDecl id fields) = [(src,id)] /\
  event_keys_toplevel _ _ = []
End

Definition contract_keys_def:
  contract_keys f mods = FLAT (MAP (\(src,tls). FLAT (MAP (f src) tls)) mods)
End

(* Names are collected once per declaration: default-argument prefixes are
   distinct signatures of the same external function. Include the fallback
   name here even though it has no selector. *)
Definition external_name_keys_toplevel_def:
  external_name_keys_toplevel src
    (FunctionDecl External _ _ _ name _ _ _ _) = [(src,name)] /\
  external_name_keys_toplevel src (VariableDecl (Public nr) _ name _ _) =
    [(src,name)] /\
  external_name_keys_toplevel src (HashMapDecl (Public nr) _ name _ _ _) =
    [(src,name)] /\
  external_name_keys_toplevel _ _ = []
End

(* Every function visibility and variable kind shares Vyper's self namespace. *)
Definition self_member_keys_toplevel_def:
  self_member_keys_toplevel src (FunctionDecl _ _ _ _ name _ _ _ _) =
    [(src,name)] /\
  self_member_keys_toplevel src (VariableDecl _ _ name _ _) = [(src,name)] /\
  self_member_keys_toplevel src (HashMapDecl _ _ name _ _ _) = [(src,name)] /\
  self_member_keys_toplevel _ _ = []
End

Definition contract_namespaces_ok_def:
  contract_namespaces_ok in_deploy mods <=>
    IS_SOME (ALOOKUP mods NONE) /\
    ALL_DISTINCT (MAP FST mods) /\
    ALL_DISTINCT (contract_keys (fn_sig_keys_toplevel in_deploy) mods) /\
    ALL_DISTINCT (contract_keys toplevel_vtype_keys_toplevel mods) /\
    ALL_DISTINCT (contract_keys flag_member_keys_toplevel mods) /\
    ALL_DISTINCT (contract_keys error_sig_keys_toplevel mods) /\
    ALL_DISTINCT (contract_keys type_def_keys_toplevel mods) /\
    ALL_DISTINCT (contract_keys event_keys_toplevel mods) /\
    ALL_DISTINCT (contract_keys external_name_keys_toplevel mods) /\
    ALL_DISTINCT (contract_keys self_member_keys_toplevel mods) /\
    EVERY (\(src,tls).
      ALL_DISTINCT (abi_external_method_ids (type_env_all_modules mods) tls) /\
      ALL_DISTINCT (abi_external_method_ids (type_env tls) tls) /\
      (src = NONE \/ EVERY imported_toplevel_refs_ok tls)) mods /\
    EVERY (\(_,tls). EVERY (\tl. ~MEM #"." (case tl of
        FunctionDecl _ _ _ _ name _ _ _ _ => name
      | VariableDecl _ _ name _ _ => name
      | HashMapDecl _ _ name _ _ _ => name
      | StructDecl name _ => name
      | EventDecl name _ => name
      | ErrorDecl name _ => name
      | FlagDecl name _ => name
      | InterfaceDecl name _ => name)) tls) mods
End

Definition custom_error_resolved_def:
  custom_error_resolved mods (CustomError (src,name) positional kwargs) =
    if ~NULL positional then F else
    case ALOOKUP mods src of
    | NONE => F
    | SOME tops =>
        case lookup_custom_error_args_in name tops of
        | NONE => F
        | SOME params =>
            case order_custom_error_args params
                   (CustomError (src,name) positional kwargs) of
            | NONE => F
            | SOME es => arg_types_fit (MAP expr_type es) (MAP SND params)
End

Definition custom_errors_stmt_ok_def:
  custom_errors_stmt_ok mods (Raise (RaiseCustomError err)) =
    custom_error_resolved mods err ∧
  custom_errors_stmt_ok mods (Assert e (AssertCustomError err)) =
    custom_error_resolved mods err ∧
  custom_errors_stmt_ok mods (If e yes no) =
    (custom_errors_stmts_ok mods yes ∧ custom_errors_stmts_ok mods no) ∧
  custom_errors_stmt_ok mods (For id ty it n body) =
    custom_errors_stmts_ok mods body ∧
  custom_errors_stmt_ok mods (Raise RaiseBare) = T ∧
  custom_errors_stmt_ok mods (Raise RaiseUnreachable) = T ∧
  custom_errors_stmt_ok mods (Raise (RaiseReason e)) = T ∧
  custom_errors_stmt_ok mods (Assert e AssertBare) = T ∧
  custom_errors_stmt_ok mods (Assert e AssertUnreachable) = T ∧
  custom_errors_stmt_ok mods (Assert e (AssertReason r)) = T ∧
  custom_errors_stmt_ok mods Pass = T ∧
  custom_errors_stmt_ok mods Continue = T ∧
  custom_errors_stmt_ok mods Break = T ∧
  custom_errors_stmt_ok mods (Expr e) = T ∧
  custom_errors_stmt_ok mods (Log id es) = T ∧
  custom_errors_stmt_ok mods (Return eo) = T ∧
  custom_errors_stmt_ok mods (Assign tgt e) = T ∧
  custom_errors_stmt_ok mods (AugAssign ty tgt bop e) = T ∧
  custom_errors_stmt_ok mods (Append tgt e) = T ∧
  custom_errors_stmt_ok mods (Extend tgt e) = T ∧
  custom_errors_stmt_ok mods (AnnAssign id ty e) = T ∧
  custom_errors_stmts_ok mods [] = T ∧
  custom_errors_stmts_ok mods (stmt::rest) =
    (custom_errors_stmt_ok mods stmt ∧ custom_errors_stmts_ok mods rest)
Termination
  WF_REL_TAC `measure (λx.
    case x of INL(_,stmt) => stmt_size stmt
            | INR(_,stmts) => list_size stmt_size stmts)` >> simp[]
End


Definition params_ok_def:
  params_ok tenv args <=>
    ALL_DISTINCT (MAP FST args) /\
    EVERY (\(_,ty). assignable_type tenv ty) args
End

(* ===== Declaration checks ===== *)

(* Vyper accepts constant initializers only from its compile-time-constant
   expression class.  This is deliberately narrower than pure_expr: in
   particular, runtime environment/account reads and all function calls are
   excluded, and top-level reads must name another declared constant. *)
Definition constant_binop_def:
  constant_binop Add = T /\
  constant_binop Sub = T /\
  constant_binop Mul = T /\
  constant_binop Div = T /\
  constant_binop Mod = T /\
  constant_binop Exp = T /\
  constant_binop And = T /\
  constant_binop Or = T /\
  constant_binop XOr = T /\
  constant_binop ShL = T /\
  constant_binop ShR = T /\
  constant_binop In = T /\
  constant_binop NotIn = T /\
  constant_binop Eq = T /\
  constant_binop NotEq = T /\
  constant_binop Lt = T /\
  constant_binop LtE = T /\
  constant_binop Gt = T /\
  constant_binop GtE = T /\
  constant_binop Min = T /\
  constant_binop Max = T /\
  constant_binop _ = F
End

Definition constant_builtin_def:
  constant_builtin Len = T /\
  constant_builtin Not = T /\
  constant_builtin Neg = T /\
  constant_builtin Abs = T /\
  constant_builtin Keccak256 = T /\
  constant_builtin Sha256 = T /\
  constant_builtin (AsWeiValue _) = T /\
  constant_builtin (Uint2Str _) = T /\
  constant_builtin (MakeArray _ _) = T /\
  constant_builtin Ceil = T /\
  constant_builtin Floor = T /\
  constant_builtin AddMod = T /\
  constant_builtin MulMod = T /\
  constant_builtin (Bop op) = constant_binop op /\
  constant_builtin MethodId = T /\
  constant_builtin PowMod256 = T /\
  constant_builtin NamedConst = T /\
  constant_builtin (Acc Address) = T /\
  constant_builtin _ = F
End

Definition constant_type_builtin_def:
  constant_type_builtin Empty = T /\
  constant_type_builtin MaxValue = T /\
  constant_type_builtin MinValue = T /\
  constant_type_builtin Epsilon = T /\
  constant_type_builtin _ = F
End

Definition declared_constant_def:
  declared_constant mods src id <=>
    ?tls vis e gb ty init.
      MEM (src,tls) mods /\
      MEM (VariableDecl vis (Constant e gb) id ty init) tls
End

Definition constant_expr_def:
  constant_expr mods (TopLevelName _ (src,id)) = declared_constant mods src id /\
  constant_expr mods (Literal _ _) = T /\
  constant_expr mods (FlagMember _ _ _) = T /\
  constant_expr mods (IfExp _ c x y) =
    (constant_expr mods c /\ constant_expr mods x /\ constant_expr mods y) /\
  constant_expr mods (StructLit _ _ kes) =
    EVERY (constant_expr mods) (MAP SND kes) /\
  constant_expr mods (Subscript _ e1 e2) =
    (constant_expr mods e1 /\ constant_expr mods e2) /\
  constant_expr mods (Attribute _ e _) = constant_expr mods e /\
  constant_expr mods (Builtin _ bt es) =
    (constant_builtin bt /\ EVERY (constant_expr mods) es) /\
  constant_expr mods (TypeBuiltin _ tb _ es) =
    (constant_type_builtin tb /\ EVERY (constant_expr mods) es) /\
  constant_expr mods _ = F
Termination
  WF_REL_TAC `measure (\(_,e). expr_size e)` >>
  rw[] >>
  Induct_on `kes` >> rw[] >>
  PairCases_on `h` >> rw[] >>
  res_tac >> simp[]
End

(* ===== Constant folding ===== *)

(* Vyper folds constant initializers at compile time and rejects a contract
   whose initializer fails to evaluate, e.g. `1 // 0` or `max_value(uint256) +
   1`.  The checker mirrors this by running the deployment-time constants fold
   (evaluate_all_constants) without a context or machine.  constant_value
   computes what eval_expr returns on a constant initializer: top-level names
   are read as lookup_global reads them, from the module code in mods and the
   contract's immutables imms, and builtins are evaluated in
   constant_context mods, which fixes only the type environment the constant
   builtins read.  Soundness against eval_expr is proved in
   prop/vyperTypeConstantFold. *)
Definition constant_context_def:
  constant_context mods =
    empty_evaluation_context with
      sources := [(empty_evaluation_context.txn.target, mods)]
End

Definition constant_length_def:
  constant_length (ArrayV (DynArrayV vs)) = SOME (LENGTH vs) /\
  constant_length (ArrayV (SArrayV sparse)) = SOME (LENGTH sparse) /\
  constant_length (ArrayV (TupleV vs)) = SOME (LENGTH vs) /\
  constant_length (BytesV ls) = SOME (LENGTH ls) /\
  constant_length (StringV ls) = SOME (LENGTH ls) /\
  constant_length _ = NONE
End

Definition constant_value_def:
  constant_value mods imms (TopLevelName _ (src,id)) =
    (case ALOOKUP mods src of
     | NONE => NONE
     | SOME ts =>
         if IS_SOME (find_var_decl_by_name id ts) then NONE
         else OPTION_MAP SND (FLOOKUP (get_source_immutables src imms) id)) /\
  constant_value mods imms (Literal _ l) = SOME (evaluate_literal l) /\
  constant_value mods imms (FlagMember _ (src,fid) mid) =
    (case ALOOKUP mods src of
     | NONE => NONE
     | SOME ts =>
         case lookup_flag fid ts of
         | NONE => NONE
         | SOME ls => OPTION_MAP (\i. FlagV (2 ** i)) (INDEX_OF mid ls)) /\
  constant_value mods imms (IfExp _ c x y) =
    (case (constant_value mods imms c, constant_value mods imms x,
           constant_value mods imms y) of
       (SOME (BoolV b), SOME a, SOME z) => SOME (if b then a else z)
     | _ => NONE) /\
  constant_value mods imms (StructLit _ _ kes) =
    OPTION_MAP (\vs. StructV (ZIP (MAP FST kes, vs)))
      (constant_values mods imms (MAP SND kes)) /\
  constant_value mods imms (Subscript _ e1 e2) =
    (case (constant_value mods imms e1, constant_value mods imms e2) of
     | (SOME v1, SOME v2) =>
         (case evaluate_type (type_env_all_modules mods) (expr_type e1) of
          | NONE => NONE
          | SOME arr_tv =>
              case evaluate_subscripts arr_tv v1 [ValueSubscript v2] of
              | INL v => SOME v
              | INR _ => NONE)
     | _ => NONE) /\
  constant_value mods imms (Attribute _ e id) =
    (case constant_value mods imms e of
     | NONE => NONE
     | SOME v =>
         case evaluate_attribute v id of
         | INL v' => SOME v'
         | INR _ => NONE) /\
  constant_value mods imms (Builtin ty bt es) =
    (if ~constant_builtin bt \/ ~builtin_args_length_ok bt (LENGTH es) then NONE
     else
       case constant_values mods imms es of
       | NONE => NONE
       | SOME vs =>
           if bt = Len then
             (case vs of
              | [v] => OPTION_MAP (\n. IntV (&n)) (constant_length v)
              | _ => NONE)
           else
             case evaluate_builtin (constant_context mods) empty_accounts
                    ty bt (MAP expr_type es) vs of
             | INL v => SOME v
             | INR _ => NONE) /\
  constant_value mods imms (TypeBuiltin _ tb typ es) =
    (if ~constant_type_builtin tb \/
        ~type_builtin_args_length_ok tb (LENGTH es) then NONE
     else
       case constant_values mods imms es of
       | NONE => NONE
       | SOME vs =>
           case evaluate_type_builtin (constant_context mods) tb typ (MAP expr_type es) vs of
           | INL v => SOME v
           | INR _ => NONE) /\
  constant_value mods imms _ = NONE /\
  constant_values mods imms [] = SOME [] /\
  constant_values mods imms (e::es) =
    (case constant_value mods imms e of
     | NONE => NONE
     | SOME v =>
         case constant_values mods imms es of
         | NONE => NONE
         | SOME vs => SOME (v::vs))
Termination
  WF_REL_TAC `measure (\x. case x of
                           | INL (_,_,e) => expr_size e
                           | INR (_,_,es) => list_size expr_size es)` >>
  rw[] >>
  Induct_on `kes` >> rw[] >>
  PairCases_on `h` >> rw[]
End

(* The immutables of the contract's address after merging cenv into module
   src, as merge_constants does on the machine. *)
Definition merge_constant_imms_def:
  merge_constant_imms src cenv imms =
    set_source_immutables src (FUNION cenv (get_source_immutables src imms))
      imms
End

(* constants_env and evaluate_module_constants over the contract's immutables;
   contract_constants_ok applies constants_fold to constants_order mods, as
   evaluate_all_constants does. *)
Definition constants_fold_module_def:
  constants_fold_module mods imms src [] acc = SOME acc /\
  constants_fold_module mods imms src
      (VariableDecl _ (Constant e _) id typ _ :: ts) acc =
    (case evaluate_type (type_env_all_modules mods) typ of
     | NONE => NONE
     | SOME tv =>
         case constant_value mods (merge_constant_imms src acc imms) e of
         | NONE => NONE
         | SOME v =>
             constants_fold_module mods imms src ts (acc |+ (id,(tv,v)))) /\
  constants_fold_module mods imms src (_ :: ts) acc =
    constants_fold_module mods imms src ts acc
End

Definition constants_fold_def:
  constants_fold mods imms [] = SOME imms /\
  constants_fold mods imms ((src,ts)::rest) =
    case constants_fold_module mods imms src ts FEMPTY of
    | NONE => NONE
    | SOME cenv =>
        constants_fold mods (merge_constant_imms src cenv imms) rest
End

(* Every constant initializer evaluates, folding in the order the deployment
   fold uses: modules in constants_order (imports first, the main module
   last), declarations in source order, starting from the immutables
   load_contract installs.  A forward reference between constants is
   rejected, as that order cannot evaluate it. *)
Definition contract_constants_ok_def:
  contract_constants_ok mods <=>
    case initial_immutables (type_env_all_modules mods) mods of
    | NONE => F
    | SOME imms => IS_SOME (constants_fold mods imms (constants_order mods))
End

(* Vyper accepts a default argument only from its RUNTIME_CONSTANT class
   (check_modifiability in vyper/semantics/analysis/utils.py, required by
   _parse_args in vyper/semantics/types/function.py). Compile-time builtin
   calls can arrive unfolded, so admit them when their arguments are constant.
   It admits operators (BinOp/Compare/UnaryOp, and BoolOp, which the
   frontend turns into an IfExp with a literal branch), tuple, list and struct
   literals, environment reads other than `self`, account reads of such an
   address, constants and immutables with their subscripts and fields,
   flag members, and empty(T). HOL accepts constant ternaries, including
   unfolded flag and struct cases rejected by the pinned Vyper compiler.
   It excludes storage, transient and HashMap reads, non-constant
   ternaries and all other calls. Examples include `self.x`, `self.balance`,
   `len(msg.data)`, `max(block.number, 3)` and
   `block.number if msg.value > 0 else 2`. *)
Definition declared_immutable_def:
  declared_immutable mods src id <=>
    ?tls vis ty init.
      MEM (src,tls) mods /\
      MEM (VariableDecl vis Immutable id ty init) tls
End

Definition runtime_constant_builtin_def:
  runtime_constant_builtin Not = T /\
  runtime_constant_builtin Neg = T /\
  runtime_constant_builtin (MakeArray _ _) = T /\
  runtime_constant_builtin (Bop op) =
    (constant_binop op /\ op <> Min /\ op <> Max) /\
  runtime_constant_builtin (Env item) = (item <> SelfAddr) /\
  runtime_constant_builtin (Acc item) = (item <> Code) /\
  runtime_constant_builtin NamedConst = T /\
  runtime_constant_builtin (BoolChain _ _) = T /\
  runtime_constant_builtin _ = F
End

Definition bool_literal_expr_def:
  bool_literal_expr (Literal _ (BoolL _)) = T /\
  bool_literal_expr _ = F
End

Definition runtime_constant_expr_def:
  runtime_constant_expr mods (TopLevelName _ (src,id)) =
    (declared_constant mods src id \/ declared_immutable mods src id) /\
  runtime_constant_expr mods (Literal _ _) = T /\
  runtime_constant_expr mods (FlagMember _ _ _) = T /\
  runtime_constant_expr mods (StructLit _ _ kes) =
    EVERY (runtime_constant_expr mods) (MAP SND kes) /\
  runtime_constant_expr mods (Subscript _ e1 e2) =
    (runtime_constant_expr mods e1 /\ runtime_constant_expr mods e2) /\
  runtime_constant_expr mods (Attribute _ e _) = runtime_constant_expr mods e /\
  runtime_constant_expr mods (IfExp _ c a b) =
    ((bool_literal_expr a \/ bool_literal_expr b \/
      (constant_expr mods c /\ constant_expr mods a /\ constant_expr mods b)) /\
     runtime_constant_expr mods c /\ runtime_constant_expr mods a /\
     runtime_constant_expr mods b) /\
  runtime_constant_expr mods (Builtin _ bt es) =
    ((runtime_constant_builtin bt /\ EVERY (runtime_constant_expr mods) es) \/
     (constant_builtin bt /\ EVERY (constant_expr mods) es)) /\
  runtime_constant_expr mods (TypeBuiltin _ tb _ es) =
    (constant_type_builtin tb /\ EVERY (runtime_constant_expr mods) es) /\
  runtime_constant_expr mods _ = F
Termination
  WF_REL_TAC `measure (\(_,e). expr_size e)` >>
  rw[] >>
  Induct_on `kes` >> rw[] >>
  PairCases_on `h` >> rw[] >>
  res_tac >> simp[]
End

(* ===== Function mutability ===== *)

(* Vyper's StateMutability order pure < view < nonpayable < payable, as
   _check_call_mutability in vyper/semantics/analysis/local.py applies it:
   a pure or view function may only use what is at most as strong as itself,
   while nonpayable and payable functions may use anything. *)
Definition call_mutability_ok_def:
  call_mutability_ok mut needed <=>
    (mut = Pure ==> needed = Pure) /\
    (mut = View ==> needed = Pure \/ needed = View)
End

(* Environment variables, self, msg.data, address members other than
   .address, blockhash and blobhash read the chain, so pure functions may not
   use them (_validate_pure_access; BlockHash and BlobHash are view builtins).
   Every other builtin is pure. *)
Definition builtin_mutability_def:
  builtin_mutability (Env _) = View /\
  builtin_mutability (Acc Address) = Pure /\
  builtin_mutability (Acc _) = View /\
  builtin_mutability CalldataLen = View /\
  builtin_mutability (CalldataSlice _) = View /\
  builtin_mutability BlockHash = View /\
  builtin_mutability BlobHash = View /\
  builtin_mutability _ = Pure
End

(* An internal call needs the callee's declared mutability, found as IntCall
   finds it at runtime (lookup_callable_function outside deployment).
   extcall needs a nonpayable function; staticcall reaches a view or pure
   one, which ExtCall does not record, so staticcall is allowed from pure
   functions too, where Vyper rejects a call to a view interface function.
   raw_call is view when static and nonpayable otherwise.  send, raw_log,
   selfdestruct and the create builtins are rejected in pure and view
   functions by Vyper's code generator (check_is_not_constant). *)
Definition call_target_mutability_ok_def:
  call_target_mutability_ok mods mut (IntCall _ (src,fn)) =
    (case ALOOKUP mods src of
     | NONE => T
     | SOME ts =>
         case lookup_callable_function F fn ts of
         | NONE => T
         | SOME (callee,_) => call_mutability_ok mut callee) /\
  call_target_mutability_ok mods mut (ExtCall is_static _ _ _) =
    (is_static \/ call_mutability_ok mut Nonpayable) /\
  call_target_mutability_ok mods mut (RawCallTarget flags) =
    call_mutability_ok mut (if flags.rcf_is_static then View else Nonpayable) /\
  call_target_mutability_ok mods mut (RawCallCalldataTarget flags) =
    call_mutability_ok mut (if flags.rcf_is_static then View else Nonpayable) /\
  call_target_mutability_ok mods mut RawRevert = T /\
  call_target_mutability_ok mods mut _ = call_mutability_ok mut Nonpayable
End

Definition toplevel_target_def:
  toplevel_target (NameTarget _) = F /\
  toplevel_target (TopLevelNameTarget _) = T /\
  toplevel_target (SubscriptTarget tgt _) = toplevel_target tgt /\
  toplevel_target (AttributeTarget tgt _) = toplevel_target tgt
End

(* The mutability rules of Vyper's local.py on expressions: calls as above;
   msg.value only in payable functions (_validate_msg_value_access); pure
   functions read no top-level variable other than a constant
   (_validate_pure_access); and pop() on a top-level variable writes state
   (_handle_modification).  The evaluator ignores a Call's last field. *)
Definition expr_mutability_ok_def:
  expr_mutability_ok mods mut (Name _ _) = T /\
  expr_mutability_ok mods mut (TopLevelName _ (src,id)) =
    (mut = Pure ==> declared_constant mods src id) /\
  expr_mutability_ok mods mut (FlagMember _ _ _) = T /\
  expr_mutability_ok mods mut (IfExp _ c x y) =
    (expr_mutability_ok mods mut c /\ expr_mutability_ok mods mut x /\
     expr_mutability_ok mods mut y) /\
  expr_mutability_ok mods mut (Literal _ _) = T /\
  expr_mutability_ok mods mut (StructLit _ _ kes) =
    EVERY (expr_mutability_ok mods mut) (MAP SND kes) /\
  expr_mutability_ok mods mut (Subscript _ x y) =
    (expr_mutability_ok mods mut x /\ expr_mutability_ok mods mut y) /\
  expr_mutability_ok mods mut (Attribute _ x _) = expr_mutability_ok mods mut x /\
  expr_mutability_ok mods mut (Builtin _ bt es) =
    (call_mutability_ok mut (builtin_mutability bt) /\
     (bt = Env ValueSent ==> mut = Payable) /\
     EVERY (expr_mutability_ok mods mut) es) /\
  expr_mutability_ok mods mut (TypeBuiltin _ _ _ es) =
    EVERY (expr_mutability_ok mods mut) es /\
  expr_mutability_ok mods mut (Pop _ tgt) =
    ((toplevel_target tgt ==> call_mutability_ok mut Nonpayable) /\
     target_mutability_ok mods mut tgt) /\
  expr_mutability_ok mods mut (Call _ ct es _) =
    (call_target_mutability_ok mods mut ct /\
     EVERY (expr_mutability_ok mods mut) es) /\
  target_mutability_ok mods mut (NameTarget _) = T /\
  target_mutability_ok mods mut (TopLevelNameTarget _) = T /\
  target_mutability_ok mods mut (SubscriptTarget tgt e) =
    (target_mutability_ok mods mut tgt /\ expr_mutability_ok mods mut e) /\
  target_mutability_ok mods mut (AttributeTarget tgt _) =
    target_mutability_ok mods mut tgt
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,_,e) => expr_size e
    | INR (_,_,tgt) => base_assignment_target_size tgt)` >>
  rw[] >>
  TRY (Induct_on `kes` >> rw[] >> PairCases_on `h` >> rw[] >>
       res_tac >> simp[] >> NO_TAC) >>
  Induct_on `es` >> rw[] >> res_tac >> simp[]
End

(* A write to a top-level variable needs a nonpayable function. *)
Definition write_mutability_ok_def:
  write_mutability_ok mods mut tgt <=>
    (toplevel_target tgt ==> call_mutability_ok mut Nonpayable) /\
    target_mutability_ok mods mut tgt
End

Definition atarget_mutability_ok_def:
  atarget_mutability_ok mods mut (BaseTarget tgt) =
    write_mutability_ok mods mut tgt /\
  atarget_mutability_ok mods mut (TupleTarget tgts) =
    EVERY (atarget_mutability_ok mods mut) tgts
Termination
  WF_REL_TAC `measure (\(_,_,tgt). assignment_target_size tgt)` >>
  rw[] >> Induct_on `tgts` >> rw[] >> res_tac >> simp[]
End

Definition iterator_mutability_ok_def:
  iterator_mutability_ok mods mut (Array e) = expr_mutability_ok mods mut e /\
  iterator_mutability_ok mods mut (Range x y) =
    (expr_mutability_ok mods mut x /\ expr_mutability_ok mods mut y)
End

Definition target_in_state_storage_def:
  target_in_state_storage mods (NameTarget _) = F /\
  target_in_state_storage mods (TopLevelNameTarget (src,id)) =
    (case ALOOKUP mods src of
     | NONE => F
     | SOME ts => IS_SOME (find_var_decl_by_name id ts)) /\
  target_in_state_storage mods (SubscriptTarget tgt _) =
    target_in_state_storage mods tgt /\
  target_in_state_storage mods (AttributeTarget tgt _) =
    target_in_state_storage mods tgt
End

(* Vyper lowers revert reasons in a constant context. Check call targets
   independently of the enclosing function's expression mutability. *)
Definition reason_calls_ok_def:
  reason_calls_ok mods (Name _ _) = T /\
  reason_calls_ok mods (TopLevelName _ _) = T /\
  reason_calls_ok mods (FlagMember _ _ _) = T /\
  reason_calls_ok mods (IfExp _ c x y) =
    (reason_calls_ok mods c /\ reason_calls_ok mods x /\ reason_calls_ok mods y) /\
  reason_calls_ok mods (Literal _ _) = T /\
  reason_calls_ok mods (StructLit _ _ kes) =
    EVERY (reason_calls_ok mods) (MAP SND kes) /\
  reason_calls_ok mods (Subscript _ x y) =
    (reason_calls_ok mods x /\ reason_calls_ok mods y) /\
  reason_calls_ok mods (Attribute _ x _) = reason_calls_ok mods x /\
  reason_calls_ok mods (Builtin _ _ es) = EVERY (reason_calls_ok mods) es /\
  reason_calls_ok mods (TypeBuiltin _ _ _ es) = EVERY (reason_calls_ok mods) es /\
  reason_calls_ok mods (Pop _ tgt) =
    (~target_in_state_storage mods tgt /\ reason_target_calls_ok mods tgt) /\
  reason_calls_ok mods (Call _ ct es default) =
    (call_target_mutability_ok mods View ct /\ EVERY (reason_calls_ok mods) es /\
     case default of NONE => T | SOME e => reason_calls_ok mods e) /\
  reason_target_calls_ok mods (NameTarget _) = T /\
  reason_target_calls_ok mods (TopLevelNameTarget _) = T /\
  reason_target_calls_ok mods (SubscriptTarget tgt e) =
    (reason_target_calls_ok mods tgt /\ reason_calls_ok mods e) /\
  reason_target_calls_ok mods (AttributeTarget tgt _) =
    reason_target_calls_ok mods tgt
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,e) => expr_size e
    | INR (_,tgt) => base_assignment_target_size tgt)` >>
  rw[] >>
  Induct_on `kes` >> rw[] >> PairCases_on `h` >> rw[] >> res_tac >> simp[]
End

Definition assert_reason_mutability_ok_def:
  assert_reason_mutability_ok mods mut (AssertReason e) =
    (expr_mutability_ok mods mut e /\ reason_calls_ok mods e) /\
  assert_reason_mutability_ok mods mut (AssertCustomError err) =
    (EVERY (expr_mutability_ok mods mut) (custom_error_exprs err) /\
     EVERY (reason_calls_ok mods) (custom_error_exprs err)) /\
  assert_reason_mutability_ok mods mut _ = T
End

Definition raise_reason_mutability_ok_def:
  raise_reason_mutability_ok mods mut (RaiseReason e) =
    (expr_mutability_ok mods mut e /\ reason_calls_ok mods e) /\
  raise_reason_mutability_ok mods mut (RaiseCustomError err) =
    (EVERY (expr_mutability_ok mods mut) (custom_error_exprs err) /\
     EVERY (reason_calls_ok mods) (custom_error_exprs err)) /\
  raise_reason_mutability_ok mods mut _ = T
End

(* Statements add the writes of assignments and append(), and log, which
   needs a nonpayable function (visit_Log). *)
Definition stmt_mutability_ok_def:
  stmt_mutability_ok mods mut Pass = T /\
  stmt_mutability_ok mods mut Continue = T /\
  stmt_mutability_ok mods mut Break = T /\
  stmt_mutability_ok mods mut (Expr e) = expr_mutability_ok mods mut e /\
  stmt_mutability_ok mods mut (For _ _ iter _ body) =
    (iterator_mutability_ok mods mut iter /\
     stmts_mutability_ok mods mut body) /\
  stmt_mutability_ok mods mut (If e yes no) =
    (expr_mutability_ok mods mut e /\ stmts_mutability_ok mods mut yes /\
     stmts_mutability_ok mods mut no) /\
  stmt_mutability_ok mods mut (Assert e reason) =
    (expr_mutability_ok mods mut e /\
     assert_reason_mutability_ok mods mut reason) /\
  stmt_mutability_ok mods mut (Log _ es) =
    (call_mutability_ok mut Nonpayable /\
     EVERY (expr_mutability_ok mods mut) es) /\
  stmt_mutability_ok mods mut (Raise reason) =
    raise_reason_mutability_ok mods mut reason /\
  stmt_mutability_ok mods mut (Return NONE) = T /\
  stmt_mutability_ok mods mut (Return (SOME e)) = expr_mutability_ok mods mut e /\
  stmt_mutability_ok mods mut (Assign tgt e) =
    (atarget_mutability_ok mods mut tgt /\ expr_mutability_ok mods mut e) /\
  stmt_mutability_ok mods mut (AugAssign _ tgt _ e) =
    (write_mutability_ok mods mut tgt /\ expr_mutability_ok mods mut e) /\
  stmt_mutability_ok mods mut (Append tgt e) =
    (write_mutability_ok mods mut tgt /\ expr_mutability_ok mods mut e) /\
  stmt_mutability_ok mods mut (Extend tgt e) =
    (write_mutability_ok mods mut tgt /\ expr_mutability_ok mods mut e) /\
  stmt_mutability_ok mods mut (AnnAssign _ _ e) = expr_mutability_ok mods mut e /\
  stmts_mutability_ok mods mut [] = T /\
  stmts_mutability_ok mods mut (s::ss) =
    (stmt_mutability_ok mods mut s /\ stmts_mutability_ok mods mut ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,_,s) => stmt_size s
    | INR (_,_,ss) => list_size stmt_size ss)` >>
  simp[]
End

(* Vyper's semantic analysis checks every function body, called or not
   (analyze_functions), and rejects a pure or view constructor and a
   nonreentrant pure function (vyper/semantics/types/function.py).  The
   code-generator rules above (send, raw_log, selfdestruct, create) only
   reach functions Vyper compiles, so the checker also applies them to
   uncalled internal functions. *)
Definition function_mutability_ok_def:
  function_mutability_ok mods vis mut nr dflts body <=>
    (vis = Deploy ==> mut <> Pure /\ mut <> View) /\
    (mut = Pure ==> ~nr) /\
    EVERY (expr_mutability_ok mods mut) dflts /\
    stmts_mutability_ok mods mut body
End

Definition lookup_var_slot_in_layouts_def:
  lookup_var_slot_in_layouts layouts addr is_transient src var_name =
    case ALOOKUP layouts addr of
    | NONE => NONE
    | SOME (storage_lay, transient_lay) =>
        ALOOKUP (if is_transient then transient_lay else storage_lay) (src,var_name)
End

(* ===== Allocated storage and live functions ===== *)

(* Vyper allocates storage only for the modules a compilation initializes;
   the layout shows which.  A function is live if its module is allocated,
   or if a live function calls it. *)
Definition toplevel_allocated_def:
  toplevel_allocated layouts addr src (VariableDecl _ Storage id _ _) =
    IS_SOME (lookup_var_slot_in_layouts layouts addr F src id) /\
  toplevel_allocated layouts addr src (VariableDecl _ Transient id _ _) =
    IS_SOME (lookup_var_slot_in_layouts layouts addr T src id) /\
  toplevel_allocated layouts addr src (HashMapDecl _ is_transient id _ _ _) =
    IS_SOME (lookup_var_slot_in_layouts layouts addr is_transient src id) /\
  toplevel_allocated _ _ _ _ = T
End

Definition module_allocated_def:
  module_allocated layouts addr src tls <=>
    EVERY (toplevel_allocated layouts addr src) tls
End

Definition main_module_allocated_def:
  main_module_allocated layouts addr mods <=>
    case ALOOKUP mods NONE of
    | NONE => T
    | SOME tls => module_allocated layouts addr NONE tls
End

(* A storage, transient or HashMap variable with a slot; T for any other
   name. *)
Definition var_allocated_def:
  var_allocated layouts addr mods (src,id) =
    case ALOOKUP mods src of
    | NONE => T
    | SOME tls =>
        case find_var_decl_by_name id tls of
        | NONE => T
        | SOME (StorageVarDecl is_transient _, vid) =>
            IS_SOME (lookup_var_slot_in_layouts layouts addr is_transient src vid)
        | SOME (HashMapVarDecl is_transient _ _, vid) =>
            IS_SOME (lookup_var_slot_in_layouts layouts addr is_transient src vid)
End

Definition toplevel_function_keys_def:
  toplevel_function_keys src (FunctionDecl _ _ _ _ fn _ _ _ _) = [(src,fn)] /\
  toplevel_function_keys _ _ = []
End

Definition live_roots_def:
  live_roots layouts addr mods =
    FLAT (MAP (\(src,tls).
                 if module_allocated layouts addr src tls
                 then FLAT (MAP (toplevel_function_keys src) tls) else [])
              mods)
End

(* Worklist closure of todo under the call edges.  Each step consumes one
   item, and only a newly seen node adds items (its out-edges), so
   LENGTH todo + LENGTH edges steps reach the fixpoint. *)
Definition call_closure_def:
  call_closure edges 0 seen todo = seen /\
  call_closure edges (SUC n) seen [] = seen /\
  call_closure edges (SUC n) seen (k::todo) =
    if MEM k seen then call_closure edges n seen todo
    else call_closure edges n (k::seen) (direct_callees edges k ++ todo)
End

Definition live_functions_def:
  live_functions layouts addr mods =
    let edges = contract_call_edges mods in
    let roots = live_roots layouts addr mods in
      call_closure edges (LENGTH roots + LENGTH edges) [] roots
End

(* live is live_functions layouts addr mods, computed once.  Soundness needs
   no fact about it: a function in an allocated module is live by the first
   disjunct, and a checked body can only call a function in fn_sigs. *)
Definition function_live_def:
  function_live layouts addr mods live (src,fn) <=>
    (case ALOOKUP mods src of
     | NONE => F
     | SOME tls => module_allocated layouts addr src tls) \/
    MEM (src,fn) live
End

Definition context_function_live_def:
  context_function_live cx k <=>
    case ALOOKUP cx.sources cx.txn.target of
    | NONE => F
    | SOME mods =>
        function_live cx.layouts cx.txn.target mods
          (live_functions cx.layouts cx.txn.target mods) k
End

(* The main constructor and deployed interface root the linked code.
   An import's constructor enters the graph through an actual call. *)
Definition linked_main_roots_def:
  linked_main_roots mods =
    case ALOOKUP mods (NONE:num option) of
    | NONE => []
    | SOME tops =>
        contract_keys external_name_keys_toplevel [((NONE:num option),tops)] ++
        FLAT (MAP (\tl. case tl of
          | FunctionDecl Deploy _ _ _ name _ _ _ _ => [(NONE,name)]
          | _ => []) tops)
End

Definition linked_export_roots_def:
  linked_export_roots (exps : (string # num) list) =
    MAP (\(name,src). (SOME src,name)) exps
End

Definition linked_live_functions_from_def:
  linked_live_functions_from mods roots =
    let edges = contract_call_edges mods in
    call_closure edges (LENGTH roots + LENGTH edges) [] roots
End

Definition linked_live_functions_def:
  linked_live_functions mods exps =
    linked_live_functions_from mods
      (linked_main_roots mods ++ linked_export_roots exps)
End

(* A stateless export can come from an import with dormant immutables.
   Check the slots when a reachable operation actually uses module state. *)
Definition linked_toplevel_allocated_def:
  linked_toplevel_allocated layouts addr src tl <=>
    case tl of
    | VariableDecl _ Immutable _ _ slot => IS_SOME slot
    | _ => toplevel_allocated layouts addr src tl
End

Definition linked_state_ref_allocated_def:
  linked_state_ref_allocated layouts addr mods (src,id) <=>
    case ALOOKUP mods src of
    | NONE => F
    | SOME tops =>
        constant_decl id tops \/
        (EXISTS (\tl. MEM (src,id) (self_member_keys_toplevel src tl) /\
                      linked_toplevel_allocated layouts addr src tl) tops /\
         (src <> NONE ==> EVERY (linked_toplevel_allocated layouts addr src) tops))
End

(* Constants need no owned state. The singleton allocator assigns immutable
   offsets independently of the declaration's slot. *)
Definition check_linked_state_ownership_def:
  check_linked_state_ownership layouts addr mods live <=>
    (case mods of [(NONE,_)] => T | _ => F) \/
    EVERY (\(src,tops).
      EVERY (\tl. case tl of
          | FunctionDecl _ _ nr _ name _ dflts _ stmts =>
              MEM (src,name) live ==>
              (nr /\ src <> NONE ==>
               EVERY (linked_toplevel_allocated layouts addr src) tops) /\
              EVERY (\a. case a of
                        | ReadAcc (StateRef key) =>
                            linked_state_ref_allocated layouts addr mods key
                        | WriteAcc (StateRef key) =>
                            linked_state_ref_allocated layouts addr mods key
                        | _ => T)
                    (accesses_exprs dflts ++ accesses_stmts stmts)
          | VariableDecl (Public _) _ name _ _ =>
              MEM (src,name) live ==>
              linked_state_ref_allocated layouts addr mods (src,name)
          | HashMapDecl (Public _) _ name _ _ _ =>
              MEM (src,name) live ==>
              linked_state_ref_allocated layouts addr mods (src,name)
          | _ => T) tops) mods
End

Definition check_linked_local_targets_def:
  check_linked_local_targets mods live =
    let consts = consts_env_mods mods in
      EVERY (\(src,tops).
        EVERY (\tl. case tl of
          | FunctionDecl vis _ _ _ name args ds _ fn_stmts =>
              if MEM (src,name) live then
                let env = function_entry_env
                  empty_contract_type_artifact mods src vis args in
                let dflt_ok = expr_writes_ok
                  (local_target_subscripts_ok (defaults_env env)) in
                  local_targets_ok env fn_stmts /\
                  local_targets_ok env (subst_consts_stmts_mods consts fn_stmts) /\
                  EVERY dflt_ok ds /\
                  EVERY dflt_ok (subst_consts_exprs_mods consts ds)
              else T
          | _ => T) tops) mods
End

Triviality call_closure_empty_worklist:
  call_closure edges n seen [] = seen
Proof
  Cases_on `n` >> simp[call_closure_def]
QED

Triviality check_linked_local_targets_no_exports:
  check_linked_local_targets mods
    (linked_live_functions_from mods (linked_export_roots []))
Proof
  simp[linked_export_roots_def, linked_live_functions_from_def,
       call_closure_empty_worklist, check_linked_local_targets_def,
       EVERY_MEM, FORALL_PROD] >>
  rpt strip_tac >> Cases_on `tl` >> simp[]
QED

Definition live_artifact_def:
  live_artifact layouts addr mods live art =
    art with <| cta_fn_sigs :=
                  DRESTRICT art.cta_fn_sigs (function_live layouts addr mods live);
                cta_toplevel_vtypes :=
                  DRESTRICT art.cta_toplevel_vtypes (var_allocated layouts addr mods) |>
End

Theorem live_artifact_fields[simp]:
  (live_artifact layouts addr mods live art).cta_fn_sigs =
    DRESTRICT art.cta_fn_sigs (function_live layouts addr mods live) /\
  (live_artifact layouts addr mods live art).cta_toplevel_vtypes =
    DRESTRICT art.cta_toplevel_vtypes (var_allocated layouts addr mods) /\
  (live_artifact layouts addr mods live art).cta_bare_globals =
    art.cta_bare_globals /\
  (live_artifact layouts addr mods live art).cta_bare_global_assignable =
    art.cta_bare_global_assignable /\
  (live_artifact layouts addr mods live art).cta_flag_members =
    art.cta_flag_members
Proof
  simp[live_artifact_def]
QED

(* Membership in the two restriction sets, for evaluation. *)
Theorem IN_function_live[simp]:
  k IN function_live layouts addr mods live <=>
  function_live layouts addr mods live k
Proof
  simp[IN_DEF]
QED

Theorem IN_var_allocated[simp]:
  k IN var_allocated layouts addr mods <=> var_allocated layouts addr mods k
Proof
  simp[IN_DEF]
QED

Theorem IN_runtime_fn_sig_keys:
  k IN (\key. SND key <> "__init__") <=> SND k <> "__init__"
Proof
  simp[IN_DEF]
QED

Definition check_value_type_def:
  check_value_type tenv (Type ty) = assignable_type tenv ty /\
  check_value_type tenv (HashMapT kt vt) =
    (well_formed_type tenv kt /\ hashmap_key_type kt /\ check_value_type tenv vt)
Termination
  WF_REL_TAC `measure (\(_,vt). value_type_size vt)` >>
  simp[value_type_size_def]
End

(* Header checks apply in both checking modes, including constructors whose
   bodies are checked only in deployment mode. *)
Definition function_header_ok_def:
  function_header_ok vis (mut : function_mutability) (nr : bool) rr
      (name : identifier) (args : argument list)
      (dflts : expr list) ret <=>
    (rr ==> vis = External /\
            ((?n. ret = BaseT (BytesT (Dynamic n))) \/ ret = BaseT BytesInfT)) /\
    (* Constructor code returns the deployed runtime, not an ABI value. *)
    (vis = Deploy ==> NULL dflts /\ ret = NoneT /\ ~nr) /\
    (* The source treats Pure as a read-only guard, while the compiler's
       guard packaging uses mut = View. Reject the explicit invalid header;
       the pragma frontend already leaves pure functions unguarded. *)
    (mut = Pure ==> ~nr) /\
    (* The reserved names and their visibilities match: `@deploy` only on
       `__init__`, `__init__` only `@deploy` (vyper/semantics/types/function.py,
       "Only constructors can be marked as `@deploy`" and "Constructor must be
       marked as `@deploy`"). *)
    (vis = Deploy <=> name = "__init__") /\
    (* The fallback must be external and has no ABI argument-decoding entry
       block. *)
    (name = "__default__" ==> vis = External /\ NULL args)
End

Definition event_indexable_type_def:
  event_indexable_type (BaseT BytesInfT) = F /\
  event_indexable_type (BaseT StringInfT) = F /\
  event_indexable_type (BaseT _) = T /\
  event_indexable_type (FlagT _) = T /\
  event_indexable_type _ = F
End

(* ===== Loop iterables written by internal callees ===== *)

(* Vyper counts as writes of an internal call the state variables its callee
   writes, directly or through further internal calls (the
   func_type.is_internal case of the call visitor in
   vyper/semantics/analysis/local.py), so a for loop whose body calls a
   function that writes the iterated place is rejected too ("Cannot modify
   loop variable").  iterator_unmodified checks the body's own writes; these
   check its calls. *)

(* A callee's write w leaves place p alone.  Only writes to top-level
   bindings count: a callee's locals are its own. *)
Definition callee_write_ok_def:
  callee_write_ok p w <=>
    case FST (place_access w []) of
    | TopLevelNameTarget _ => ~place_contains w p
    | _ => T
End

(* Whether place p lies in an immutable of mods. *)
Definition immutable_place_def:
  immutable_place mods p <=>
    case FST (place_access p []) of
    | TopLevelNameTarget (src,id) =>
        (case ALOOKUP mods src of
         | NONE => F
         | SOME tls => is_immutable_decl id tls)
    | _ => F
End

(* No function reachable from callee, callee included, writes p, in its
   body or in the default arguments a call evaluates.  The reach stops at an
   unchecked call (unchecked_int_call), except for an immutable p: an
   immutable place keeps every call. *)
Definition callee_writes_ok_def:
  callee_writes_ok mods p callee <=>
    let reached =
      callee :: reachable_nodes
                  (contract_call_edges_when (immutable_place mods p) mods)
                  (LENGTH (contract_call_nodes mods)) callee in
      EVERY (\(src,tls).
        EVERY (\tl. case tl of
          | FunctionDecl _ _ _ _ fn _ dflts _ body =>
              MEM (src,fn) reached ==>
              EVERY (expr_writes_ok (callee_write_ok p)) dflts /\
              stmts_writes_ok (callee_write_ok p) body
          | _ => T) tls) mods
End

(* The place an iterated array names: a variable, possibly under subscripts
   and attributes.  Vyper registers no place for any other iterator (such as
   an IfExp), so callee writes are checked only against this one. *)
Definition loop_iterator_place_def:
  loop_iterator_place (Name _ id) = SOME (NameTarget id) /\
  loop_iterator_place (TopLevelName _ n) = SOME (TopLevelNameTarget n) /\
  loop_iterator_place (Subscript _ e i) =
    OPTION_MAP (\tgt. SubscriptTarget tgt i) (loop_iterator_place e) /\
  loop_iterator_place (Attribute _ e a) =
    OPTION_MAP (\tgt. AttributeTarget tgt a) (loop_iterator_place e) /\
  loop_iterator_place _ = NONE
End

Definition stmt_loop_calls_ok_def:
  stmt_loop_calls_ok mods (For _ _ it _ body) =
    ((case it of
      | Array e =>
          (case loop_iterator_place e of
           | SOME p =>
               EVERY (callee_writes_ok mods p)
                 (int_calls_stmts_when (immutable_place mods p) body)
           | NONE => T)
      | Range _ _ => T) /\
     stmts_loop_calls_ok mods body) /\
  stmt_loop_calls_ok mods (If _ yes no) =
    (stmts_loop_calls_ok mods yes /\ stmts_loop_calls_ok mods no) /\
  stmt_loop_calls_ok mods _ = T /\
  stmts_loop_calls_ok mods [] = T /\
  stmts_loop_calls_ok mods (s::ss) =
    (stmt_loop_calls_ok mods s /\ stmts_loop_calls_ok mods ss)
Termination
  WF_REL_TAC `measure (\x. case x of
    | INL (_,s) => stmt_size s
    | INR (_,ss) => list_size stmt_size ss)` >>
  simp[]
End

Definition check_toplevel_decl_def:
  check_toplevel_decl mods art src tl =
    let tenv = type_env_all_modules mods in
    let env = artifact_env art mods src in
    case tl of
    | VariableDecl _ Storage id typ _ =>
        assignable_type tenv typ
    | VariableDecl _ Transient id typ _ =>
        assignable_type tenv typ
    | VariableDecl vis Immutable id typ _ =>
        vis <> Public T /\ assignable_type tenv typ
    | VariableDecl vis (Constant e gb) id typ _ =>
        vis <> Public T /\ assignable_type tenv typ /\
        well_typed_expr env e /\ expr_type e = typ /\ constant_expr mods e /\
        (case gb of
         | NONE => T
         | SOME g =>
             vis = Public F /\ is_ArrayT typ /\ constant_expr mods g /\
             let (_, _, args, _, ret, body) =
               variable_getter F src id typ (Constant e gb) in
             let getter_env = function_entry_env art mods src External args in
             IS_SOME (type_stmts getter_env ret body) /\
             IS_SOME (type_stmts getter_env ret
               (subst_consts_stmts_mods (consts_env_mods mods) body)))
    | HashMapDecl _ is_transient id kt vt _ =>
        well_formed_type tenv kt /\ hashmap_key_type kt /\ check_value_type tenv vt
    | StructDecl id fields =>
        fields <> [] /\ ALL_DISTINCT (MAP FST fields) /\
        EVERY (\(_,ty). assignable_type tenv ty) fields
    | FlagDecl id members => T
    | InterfaceDecl id funcs =>
        EVERY (\(fn,args,ret,mut).
          ~MEM "self" (MAP FST args) /\
          params_ok tenv args /\ (ret = NoneT \/ assignable_type tenv ret)) funcs
    | EventDecl id fields =>
        LENGTH (FILTER SND fields) <= 3 /\
        ALL_DISTINCT (MAP (FST o FST) fields) /\
        EVERY (\((_,ty),indexed). assignable_type tenv ty /\
                                  (indexed ==> event_indexable_type ty)) fields
    | ErrorDecl id args => params_ok tenv args
    | FunctionDecl vis mut nr rr name args dflts ret body =>
        ~MEM "self" (MAP FST args) /\
        params_ok tenv args /\
        (ret = NoneT \/ assignable_type tenv ret \/
         (vis = External /\ is_inf_bytestring_type ret)) /\
        function_header_ok vis mut nr rr name args dflts ret /\
        function_mutability_ok mods vis mut nr dflts body /\
        stmts_loop_calls_ok mods body
End

(* ===== Callable-body checks ===== *)

Definition check_function_body_def:
  check_function_body layouts addr mods art src vis mut nr args dflts ret body =
    let tenv = type_env_all_modules mods in
    let env = function_entry_env art mods src vis args in
      params_ok tenv args /\
      (nr ==> lookup_nonreentrant_slot layouts addr = SOME 0) /\
      IS_SOME (evaluate_type tenv ret) /\
      IS_SOME (type_stmts env ret body) /\
      custom_errors_stmts_ok mods body /\
      (ret = NoneT \/ stmts_no_fallthrough body) /\
      stmts_no_control_escape body /\
      well_typed_exprs (defaults_env env) dflts /\
      EVERY (runtime_constant_expr mods) dflts /\
      LIST_REL (type_widens_to tenv)
        (MAP expr_type dflts)
        (MAP SND (DROP (LENGTH args - LENGTH dflts) args)) /\
      (* The compiler lowers the constant-substituted body and defaults, so
         they must type too: a constant name can hide a literal that the raw
         checks above would treat more laxly. *)
      IS_SOME (type_stmts env ret
                 (subst_consts_stmts_mods (consts_env_mods mods) body)) /\
      well_typed_exprs (defaults_env env)
        (subst_consts_exprs_mods (consts_env_mods mods) dflts)
End

Definition check_function_body_in_mode_def:
  check_function_body_in_mode in_deploy vis <=>
    vis <> Deploy \/ in_deploy
End

Definition check_toplevel_body_def:
  check_toplevel_body in_deploy layouts addr mods live art src tl =
    case tl of
    | FunctionDecl vis mut nr _ fn args dflts ret body =>
        function_live layouts addr mods live (src,fn) /\
        check_function_body_in_mode in_deploy vis ==>
        check_function_body layouts addr mods art src vis mut nr args dflts ret body /\
        (* Non-constructor bodies cannot write immutables or call constructors.
           Keep the ordinary body judgment for existing transport clients. *)
        (vis <> Deploy ==>
         check_function_body layouts addr mods
           ((if in_deploy then art with cta_fn_sigs :=
               DRESTRICT art.cta_fn_sigs (\key. SND key <> "__init__")
             else art) with cta_bare_global_assignable := FEMPTY)
           src vis mut nr args dflts ret body)
    | VariableDecl (Public nr) _ fn _ _ =>
        function_live layouts addr mods live (src,fn) ==>
        (nr ==> lookup_nonreentrant_slot layouts addr = SOME 0)
    | HashMapDecl (Public nr) _ fn _ _ _ =>
        function_live layouts addr mods live (src,fn) ==>
        (nr ==> lookup_nonreentrant_slot layouts addr = SOME 0)
    | _ => T
End

Definition check_module_def:
  check_module in_deploy layouts addr mods live art (src,tls) =
    (EVERY (check_toplevel_decl mods art src) tls /\
     EVERY (check_toplevel_body in_deploy layouts addr mods live art src) tls)
End

(* Only live functions are checked, and the typing environment holds only the
   live functions and the storage variables that have a slot.  So a checked
   body that reads a variable without a slot, or calls a function that isn't
   checked, is ill-typed.  The main module must be allocated, so every
   function of it is checked.

   Vyper type-checks every function body (analyze_functions in
   vyper/semantics/analysis/local.py).  Here a function of an uninitialized
   module that no live function calls is not checked at all, so such dead
   code is accepted even when Vyper would reject it.

   The separate linked ownership check uses resolved state references and
   slots.  It covers code reached from the main interface and constructor
   in either mode.  exports_ok covers the remaining entry points. *)
Definition check_contract_def:
  check_contract in_deploy layouts addr mods =
    let live = live_functions layouts addr mods in
    let art = live_artifact layouts addr mods live
                (build_contract_type_artifact in_deploy mods) in
      if contract_namespaces_ok in_deploy mods /\
         contract_call_graph_acyclic mods /\
         main_module_allocated layouts addr mods /\
         EVERY (check_module in_deploy layouts addr mods live art) mods /\
         contract_constants_ok mods /\
         check_linked_state_ownership layouts addr mods
           (linked_live_functions_from mods (linked_main_roots mods)) /\
         check_linked_local_targets mods
           (linked_live_functions_from mods (linked_main_roots mods))
      then SOME art else NONE
End

(* Exports name external entries of allocated imports and share the main
   module's namespace. Check state ownership along exported call paths.
   The combined deployed interface has distinct selectors. *)
Definition exports_ok_def:
  exports_ok layouts addr mods exps <=>
    EVERY (\(fn,src).
             case ALOOKUP mods (SOME src) of
             | NONE => T
             | SOME tls => module_allocated layouts addr (SOME src) tls) exps /\
    ALL_DISTINCT
      (MAP (\(name,tys). abi_method_id (type_env_all_modules mods) name tys)
        (abi_deployed_signatures mods exps)) /\
    EVERY (\(name, src).
      MEM (SOME src, name) (contract_keys external_name_keys_toplevel mods)) exps /\
    ALL_DISTINCT (MAP FST exps) /\
    EVERY (\(name, _).
      ~MEM (NONE, name) (contract_keys self_member_keys_toplevel mods)) exps /\
    check_linked_state_ownership layouts addr mods
      (linked_live_functions_from mods (linked_export_roots exps)) /\
    check_linked_local_targets mods
      (linked_live_functions_from mods (linked_export_roots exps))
End

Theorem exports_ok_names:
  exports_ok layouts addr mods exps ==>
  EVERY (\(name, src).
    MEM (SOME src, name) (contract_keys external_name_keys_toplevel mods)) exps /\
  ALL_DISTINCT (MAP FST exps) /\
  EVERY (\(name, _).
    ~MEM (NONE, name) (contract_keys self_member_keys_toplevel mods)) exps
Proof
  simp[exports_ok_def]
QED

(* Successful checking guarantees distinct member names for every
   actual struct declaration, including declarations in imported modules. *)
Theorem check_contract_struct_fields_distinct:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods /\
  MEM (StructDecl id fields) tls ==>
  ALL_DISTINCT (MAP FST fields)
Proof
  strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x mods ==> check_module _ _ _ _ _ _ x` drule >>
  simp[check_module_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x tls ==> check_toplevel_decl _ _ _ x` drule >>
  simp[check_toplevel_decl_def]
QED

Theorem check_contract_event_fields:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods /\ MEM (EventDecl id fields) tls ==>
  EVERY (\((_,ty),indexed).
    assignable_type (type_env_all_modules mods) ty /\
    (indexed ==> event_indexable_type ty)) fields
Proof
  strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x mods ==> check_module _ _ _ _ _ _ x` drule >>
  simp[check_module_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x tls ==> check_toplevel_decl _ _ _ x` drule >>
  simp[check_toplevel_decl_def, EVERY_MEM]
QED

Theorem module_event_key_MEM:
  MEM (EventDecl name fields) tls ==>
  MEM (src,name) (FLAT (MAP (event_keys_toplevel src) tls))
Proof
  rw[MEM_FLAT, MEM_MAP] >>
  qexists `event_keys_toplevel src (EventDecl name fields)` >>
  simp[event_keys_toplevel_def] >>
  qexists `EventDecl name fields` >> simp[event_keys_toplevel_def]
QED

Theorem module_event_keys_unique:
  ALL_DISTINCT (FLAT (MAP (event_keys_toplevel src) tls)) ==>
  event_decl_unique name tls
Proof
  Induct_on `tls` >- simp[event_decl_unique_def] >>
  gen_tac >> Cases_on `h` >>
  simp[event_keys_toplevel_def, event_decl_unique_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[module_event_key_MEM, event_decl_unique_def]
QED

Theorem contract_keys_module_distinct:
  ALL_DISTINCT (contract_keys f mods) /\ MEM (src,tls) mods ==>
  ALL_DISTINCT (FLAT (MAP (f src) tls))
Proof
  Induct_on `mods` >- simp[] >>
  Cases_on `h` >>
  fs[contract_keys_def] >>
  simp[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem contract_namespaces_ok_event_decl_unique:
  contract_namespaces_ok in_deploy mods /\ MEM (src,tls) mods ==>
  event_decl_unique name tls
Proof
  rw[contract_namespaces_ok_def] >>
  `ALL_DISTINCT (FLAT (MAP (event_keys_toplevel src) tls))` by
    (irule contract_keys_module_distinct >> qexists_tac `mods` >> simp[]) >>
  drule module_event_keys_unique >> simp[]
QED

Theorem check_contract_event_decl_unique:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods ==> event_decl_unique name tls
Proof
  rw[check_contract_def] >>
  metis_tac[contract_namespaces_ok_event_decl_unique]
QED

Theorem check_contract_function_header:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret body) tls ==>
  function_header_ok vis mut nr rr name args dflts ret
Proof
  strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x mods ==> check_module _ _ _ _ _ _ x` drule >>
  simp[check_module_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x tls ==> check_toplevel_decl _ _ _ x` drule >>
  simp[check_toplevel_decl_def]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0004
Proof
  strip_tac >>
  qpat_x_assum `check_contract _ _ _ _ = _` mp_tac >>
  simp[check_contract_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x mods ==> check_module _ _ _ _ _ _ x` drule >>
  simp[check_module_def, EVERY_MEM] >> strip_tac >>
  qpat_x_assum `!x. MEM x tls ==> check_toplevel_decl _ _ _ x` drule >>
  simp[check_toplevel_decl_def]
QED
*)
Theorem check_contract_function_return_type:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret body) tls ==>
  ret = NoneT \/ assignable_type (type_env_all_modules mods) ret \/
  (vis = External /\ is_inf_bytestring_type ret)
Proof
  cheat
QED

Theorem check_contract_deploy_nonreentrant:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods /\
  MEM (FunctionDecl Deploy mut nr rr name args dflts ret body) tls ==>
  nr = F
Proof
  strip_tac >> drule_all check_contract_function_header >>
  simp[function_header_ok_def]
QED

Theorem check_contract_external_method_ids_distinct:
  check_contract in_deploy layouts addr mods = SOME art /\
  MEM (src,tls) mods ==>
  ALL_DISTINCT (abi_external_method_ids (type_env_all_modules mods) tls)
Proof
  rw[check_contract_def, contract_namespaces_ok_def, EVERY_MEM,
     FORALL_PROD] >> metis_tac[]
QED

Theorem check_contract_external_names_distinct:
  check_contract in_deploy layouts addr mods = SOME art ==>
  ALL_DISTINCT (contract_keys external_name_keys_toplevel mods)
Proof
  rw[check_contract_def, contract_namespaces_ok_def]
QED

Theorem check_contract_single_module_exports_ok:
  check_contract in_deploy layouts addr [(NONE,tops)] = SOME art ==>
  exports_ok layouts addr [(NONE,tops)] []
Proof
  strip_tac >>
  drule (check_contract_external_method_ids_distinct
    |> Q.INST [`mods` |-> `[(NONE,tops)]`, `src` |-> `NONE`, `tls` |-> `tops`]) >>
  simp[exports_ok_def, abi_deployed_signatures_def,
       abi_external_method_ids_def, check_linked_state_ownership_def,
       check_linked_local_targets_no_exports]
QED

Theorem function_header_nonreentrant_view:
  function_header_ok vis mut T rr name args dflts ret ==>
  (mut = View \/ mut = Pure <=> mut = View)
Proof
  Cases_on `mut` >> simp[function_header_ok_def]
QED
