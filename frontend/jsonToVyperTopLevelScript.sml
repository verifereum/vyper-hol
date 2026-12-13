Theory jsonToVyperTopLevel
Ancestors
  integer alist jsonAST vyperAST jsonToVyperType jsonToVyperExpr vyperTypeSystem
Libs
  intLib

Definition translate_visibility_def:
  translate_visibility decs =
    if MEM "external" decs then External
    else if MEM "deploy" decs then Deploy
    else Internal
End


Definition translate_mutability_def:
  translate_mutability decs =
    if MEM "pure" decs then Pure
    else if MEM "view" decs then View
    else if MEM "payable" decs then Payable
    else Nonpayable
End


Definition translate_arg_def:
  translate_arg nominal_index all_import_maps ctx (JArg name ty ann) =
    (name, canonical_decl_type nominal_index all_import_maps ctx ty ann)
End

Definition translate_interface_func_def:
  translate_interface_func nominal_index all_import_maps ctx
      (JInterfaceFunc name args ret_ty decs) =
    (name,
     MAP (translate_arg nominal_index all_import_maps ctx) args,
     elaborate_annotation nominal_index all_import_maps ctx ret_ty,
     translate_mutability decs) : interface_func
End

Definition translate_args_with_types_def:
  translate_args_with_types nominal_index all_import_maps ctx args tys =
    case (args, tys) of
      ([], []) => []
    | (JArg name _ ann :: args', ty :: tys') =>
        (name, canonical_decl_type nominal_index all_import_maps ctx ty ann) ::
        translate_args_with_types nominal_index all_import_maps ctx args' tys'
    | _ => MAP (translate_arg nominal_index all_import_maps ctx) args
End

Definition translate_value_type_def:
  (translate_value_type ctx (JVT_Type ty) = Type (translate_type ctx ty)) ∧
  (translate_value_type ctx (JVT_HashMap key_ty val_ty) =
    HashMapT (translate_type ctx key_ty) (translate_value_type ctx val_ty))
Termination
  WF_REL_TAC `measure (json_value_type_size o SND)` >> simp[]
End

Definition getter_base_type_def:
  getter_base_type (JE_Name _ _ _ ty) = ty /\
  getter_base_type (JE_Attribute _ _ _ _ _ _ ty) = ty /\
  getter_base_type (JE_Subscript _ _ ty) = ty /\
  getter_base_type (JE_List _ ty) = ty /\
  getter_base_type (JE_IfExp _ _ _ ty) = ty /\
  getter_base_type (JE_Call _ _ _ ty _) = ty /\
  getter_base_type _ = JT_None
End

Definition getter_base_bottom_leaf_def:
  getter_base_bottom_leaf (JT_StaticArray ty _) = getter_base_bottom_leaf ty /\
  getter_base_bottom_leaf (JT_DynArray ty _) = getter_base_bottom_leaf ty /\
  getter_base_bottom_leaf ty = (ty = JT_Named NONE "Never")
End

Definition fold_constant_initializer_def:
  fold_constant_initializer ctx ty e raw fallback =
    let candidate = origin_retype ty (origin_fold_value raw) in
    if IS_SOME (resolved_origin_expr T ctx e candidate) /\
       pin_literal_tree candidate /\ expr_type candidate = ty
    then candidate else fallback
End

Definition translate_getter_base_def:
  translate_getter_base ctx NONE = NONE /\
  translate_getter_base ctx (SOME gb) =
    let exported_ty = getter_base_type gb in
    if getter_base_bottom_leaf exported_ty then NONE
    else
      let base_ty = translate_type (expr_type_ctx ctx) exported_ty in
      let raw = translate_expr_with_policy T ctx gb in
      SOME (fold_constant_initializer ctx base_ty gb raw raw)
End

Definition translate_var_mutability_def:
  translate_var_mutability ctx declared_ty is_immutable is_transient is_constant
      const_val getter_base =
    if is_immutable then Immutable
    else if is_transient then Transient
    else if is_constant then
      (case const_val of
         SOME e => Constant (fold_constant_initializer ctx declared_ty e
           (translate_expr_with_policy T ctx e) (translate_expr ctx e))
           (translate_getter_base ctx getter_base)
       | NONE => Storage)
    else Storage
End

Definition translate_default_def:
  translate_default ctx e =
    let original = translate_expr ctx e in
    case original of
    | TopLevelName ty _ =>
        if is_ArrayT ty \/ is_TupleT ty then
          let folded = translate_expr_with_policy T ctx e in
          if pin_literal_tree folded /\ expr_type folded <> ty /\
             arg_type_fits ty (expr_type folded)
          then folded else original
        else original
    | _ => original
End

Definition translate_defaults_def:
  translate_defaults ctx [] = [] /\
  translate_defaults ctx (e::es) =
    translate_default ctx e :: translate_defaults ctx es
End

(* Vyper's #pragma nonreentrancy makes external functions nonreentrant by
   default, except pure ones (vyper/semantics/types/function.py). *)
Definition effective_decorators_def:
  effective_decorators nr_default decs =
    if nr_default ∧ MEM "external" decs ∧ ¬MEM "pure" decs ∧
       ¬MEM "nonreentrant" decs ∧ ¬MEM "reentrant" decs
    then decs ++ ["nonreentrant"]
    else decs
End

(* The default guard applies to external functions that can read state.
   An explicit decorator is retained for the header checker to validate. *)
Theorem effective_decorators_pure:
  MEM "pure" decs ==> effective_decorators nr_default decs = decs
Proof
  simp[effective_decorators_def]
QED

Theorem effective_decorators_nonreentrant:
  MEM "nonreentrant" (effective_decorators nr_default decs) <=>
  MEM "nonreentrant" decs ∨
  (nr_default ∧ MEM "external" decs ∧ ¬MEM "pure" decs ∧
   ¬MEM "reentrant" decs)
Proof
  Cases_on `MEM "nonreentrant" decs` >> rw[effective_decorators_def] >> gvs[]
QED

Definition translate_toplevel_def:
  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default
      (JTL_FunctionDef name decs override_aliases args defaults
        (JFuncType arg_tys ret_ty) ret_ann body) =
    if MEM "abstract" decs then NONE else
    let decs = effective_decorators nr_default decs in
    let args' = translate_args_with_types nominal_index all_import_maps expr_ctx args arg_tys in
    let body_ctx = expr_with_local_types expr_ctx args' in
    SOME (FunctionDecl
      (translate_visibility decs)
      (translate_mutability decs)
      (MEM "nonreentrant" decs)
      (MEM "raw_return" decs)
      name
      args'
      (translate_defaults body_ctx defaults)
      (canonical_decl_type nominal_index all_import_maps expr_ctx ret_ty ret_ann)
      (translate_stmts nominal_index all_import_maps body_ctx body))) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_VariableDecl name ty ann_ty is_public is_immutable is_transient is_reentrant const_val getter_base) =
    let declared_ty = canonical_decl_type nominal_index all_import_maps expr_ctx ty ann_ty in
    SOME (VariableDecl
      (if is_public then Public (nr_default /\ ~is_reentrant /\
        ~is_immutable /\ const_val = NONE) else Private)
      (translate_var_mutability expr_ctx declared_ty is_immutable is_transient
        (case const_val of SOME _ => T | NONE => F) const_val getter_base)
      name declared_ty NONE)) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_HashMapDecl name key_ty val_ty is_public is_transient is_reentrant) =
    SOME (HashMapDecl
      (if is_public then Public (nr_default /\ ~is_reentrant) else Private)
      is_transient
      name
      (translate_type type_ctx key_ty)
      (translate_value_type type_ctx val_ty)
      NONE)) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_EventDef name args) =
    SOME (EventDecl name (MAP (λ(a,idx).
      (translate_arg nominal_index all_import_maps expr_ctx a, idx)) args))) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default
      (JTL_ErrorDef name args) =
    SOME (ErrorDecl name
      (MAP (translate_arg nominal_index all_import_maps expr_ctx) args))) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_StructDef name args) =
    SOME (StructDecl name
      (MAP (translate_arg nominal_index all_import_maps expr_ctx) args))) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_FlagDef name members) =
    SOME (FlagDecl name members)) /\

  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_InterfaceDef name funcs) =
    SOME (InterfaceDecl name
      (MAP (translate_interface_func nominal_index all_import_maps expr_ctx) funcs))) /\

  (* Module declarations are compiled away - the imported content is already inlined *)
  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_Import _) = NONE) /\
  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_ExportsDecl _) = NONE) /\
  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_InitializesDecl _) = NONE) /\
  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_UsesDecl _) = NONE) /\
  (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default (JTL_ImplementsDecl _) = NONE)
End


(* ===== Exports Extraction ===== *)

(* Build alias -> source_id map from import info list *)
