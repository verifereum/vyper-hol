Theory jsonToVyper
Ancestors
  integer alist rich_list jsonAST vyperAST jsonToVyperType jsonToVyperTopLevel
  jsonNominalSources jsonToVyperExpr vyperContext finite_map
Libs
  intLib

(* Extract import infos from a toplevel (returns list since JTL_Import has list) *)
Definition get_import_infos_def:
  get_import_infos (JTL_Import infos) = infos ∧
  get_import_infos _ = []
End

(* Collect all import infos from toplevels *)
Definition collect_imports_def:
  collect_imports [] = [] ∧
  collect_imports (t::ts) = get_import_infos t ++ collect_imports ts
End

(* Extract source_ids that a module depends on from its body *)
Definition get_module_deps_def:
  get_module_deps body =
    MAP (λinfo. case info of JImportInfo _ src_id _ _ => src_id) (collect_imports body)
End

(* JSON ABI imports have a source ID in import metadata but no module AST. *)
Definition max_import_source_id_def:
  max_import_source_id body = FOLDL MAX 0 (MAP Num (get_module_deps body))
End

(* Vyper assigns the shared source ID -2 to builtin modules.  Canonicalize
   colliding source IDs by matching the exact resolved paths emitted on import
   metadata and imported module ASTs.  One module reached along several import
   paths is listed once per path under one source ID and one resolved path;
   that is not a collision, and the module keeps its source ID. *)
Definition max_nonnegative_source_id_def:
  max_nonnegative_source_id [] = 0 ∧
  max_nonnegative_source_id
      (JImportedModule (src_id : int) _ _ _ body :: rest) =
    MAX (MAX (Num src_id) (max_import_source_id body))
      (max_nonnegative_source_id rest)
End

Definition source_id_shared_def:
  source_id_shared src_id resolved_path [] = F ∧
  source_id_shared src_id resolved_path
      (JImportedModule sid _ other_path _ _ :: rest) =
    ((src_id = sid ∧ resolved_path ≠ other_path) ∨
     source_id_shared src_id resolved_path rest)
End

Definition build_module_identity_map_aux_def:
  build_module_identity_map_aux all_imports next [] = [] ∧
  build_module_identity_map_aux all_imports (next : num)
      (JImportedModule (src_id : int) _ resolved_path _ _ :: rest) =
    let canonical_id : int =
      if source_id_shared src_id resolved_path all_imports then &next
      else src_id in
    (resolved_path,canonical_id) ::
      build_module_identity_map_aux all_imports (next + 1) rest
End

Definition build_module_identity_map_def:
  build_module_identity_map (main_src_id : int) body imports =
    let max_src_id = MAX (Num main_src_id) (max_import_source_id body) in
    build_module_identity_map_aux imports
      (MAX max_src_id (max_nonnegative_source_id imports) + 1) imports
End

Definition lookup_module_identity_def:
  lookup_module_identity resolved_path [] = NONE ∧
  lookup_module_identity resolved_path ((path,src_id)::rest) =
    if resolved_path = path then SOME src_id
    else lookup_module_identity resolved_path rest
End

Definition canonicalize_import_infos_def:
  canonicalize_import_infos identities [] = [] ∧
  canonicalize_import_infos identities
      (JImportInfo alias src_id qualified_name resolved_path :: rest) =
    let canonical_id =
      case lookup_module_identity resolved_path identities of
      | SOME sid => sid
      | NONE => src_id in
    JImportInfo alias canonical_id qualified_name resolved_path ::
      canonicalize_import_infos identities rest
End

Definition canonicalize_import_toplevels_def:
  canonicalize_import_toplevels identities [] = [] ∧
  canonicalize_import_toplevels identities (JTL_Import infos :: rest) =
    JTL_Import (canonicalize_import_infos identities infos) ::
      canonicalize_import_toplevels identities rest ∧
  canonicalize_import_toplevels identities (top :: rest) =
    top :: canonicalize_import_toplevels identities rest
End

Definition canonicalize_imported_modules_def:
  canonicalize_imported_modules identities [] = [] ∧
  canonicalize_imported_modules identities
      (JImportedModule src_id path resolved_path nr_default body :: rest) =
    let canonical_id =
      case lookup_module_identity resolved_path identities of
      | SOME sid => sid
      | NONE => src_id in
    JImportedModule canonical_id path resolved_path nr_default
      (canonicalize_import_toplevels identities body) ::
    canonicalize_imported_modules identities rest
End

(* Drop a repeated listing of one module: same resolved path, nonreentrancy
   default and body, whatever relative path reached it.  Differing listings of
   one resolved path are kept, so that later source normalization reports the
   conflict instead of choosing a definition. *)
Definition same_imported_module_def:
  same_imported_module
      (JImportedModule src_id _ resolved_path nr_default body)
      (JImportedModule src_id' _ resolved_path' nr_default' body') =
    (src_id = src_id' ∧ resolved_path = resolved_path' ∧
     nr_default = nr_default' ∧ body = body')
End

Definition remove_repeated_imports_def:
  remove_repeated_imports seen [] = [] ∧
  remove_repeated_imports seen (imp :: rest) =
    if EXISTS (same_imported_module imp) seen
    then remove_repeated_imports seen rest
    else imp :: remove_repeated_imports (imp :: seen) rest
End

Definition canonicalize_annotated_ast_imports_def:
  canonicalize_annotated_ast_imports
      (JAnnotatedAST (JModule main_src_id nr_default body) raw_imports) =
    let imports = remove_repeated_imports [] raw_imports in
    let identities = build_module_identity_map main_src_id body imports in
    JAnnotatedAST
      (JModule main_src_id nr_default
        (canonicalize_import_toplevels identities body))
      (canonicalize_imported_modules identities imports)
End

Definition collect_consts_and_immutables_def:
  collect_consts_and_immutables [] = [] ∧
  collect_consts_and_immutables (t :: rest) =
    (case t of
       JTL_VariableDecl name _ _ _ T _ _ _ _ => name :: collect_consts_and_immutables rest
     | JTL_VariableDecl name _ _ _ _ _ _ (SOME _) _ => name :: collect_consts_and_immutables rest
     | _ => collect_consts_and_immutables rest)
End


(* Names of constants/immutables are translated as top-level names. *)
Definition build_import_map_def:
  build_import_map [] = [] ∧
  build_import_map (JImportInfo alias src_id _ _ :: rest) =
    (alias, source_id_to_module_id src_id) :: build_import_map rest
End


(* Check if imports are topologically sorted (dependencies come before dependents).
   seen: list of source_ids already processed
   Returns T if sorted, F otherwise. *)
Definition imports_topsorted_def:
  imports_topsorted seen [] = T ∧
  imports_topsorted seen (JImportedModule src_id _ _ _ body :: rest) =
    let deps = get_module_deps body in
    if EVERY (λd. MEM d seen) deps
    then imports_topsorted (src_id :: seen) rest
    else F
End

(* ===== Storage Layout Key Transformation ===== *)
(* Transform storage layout keys from (module_path_opt, var_name) to
   (source_id_opt, var_name).  Uses the translation's layout import map to
   convert an alias or dotted alias path to a source_id. *)

(* Transform a single storage layout key.
   (NONE, "counter") -> SOME (NONE, "counter")  -- main module
   (SOME "lib1", "counter") -> SOME (SOME 0, "counter")  -- if import_map has ("lib1", 0)
   An alias path the map doesn't know gives NONE: the entry is dropped, so
   the variable has no slot, rather than taking a main-module key. *)
Definition transform_layout_key_def:
  transform_layout_key import_map (alias_opt, var_name) =
    case alias_opt of
    | NONE => SOME (NONE, var_name)  (* Main module variable *)
    | SOME alias =>
        case ALOOKUP import_map alias of
        | NONE => NONE
        | SOME src_id => SOME (SOME src_id, var_name)
End


(* Transform all keys in a storage layout *)
Definition transform_storage_layout_def:
  transform_storage_layout import_map [] = [] ∧
  transform_storage_layout import_map ((key, slot) :: rest) =
    let rest' = transform_storage_layout import_map rest in
    case transform_layout_key import_map key of
    | SOME key' => (key', slot) :: rest'
    | NONE => rest'
End

(* Extract semantic storage and transient-storage layouts from the compiler
   layout, transforming optional import aliases into source IDs. *)
Definition extract_storage_layout_def:
  extract_storage_layout import_map
      (jsl : json_storage_layout) :
      (((num option # string) # num) list) #
      (((num option # string) # num) list) =
    (transform_storage_layout import_map
       (MAP (λ(key, info). (key, info.slot)) jsl.storage),
     transform_storage_layout import_map
       (MAP (λ(key, info). (key, info.slot)) jsl.transient))
End


(* Check if a function decl is external *)
Definition is_external_function_def:
  is_external_function (JTL_FunctionDef _ decs _ _ _ _ _ _) = MEM "external" decs ∧
  is_external_function _ = F
End

(* Get function name from a function decl *)
Definition get_function_name_def:
  get_function_name (JTL_FunctionDef name _ _ _ _ _ _ _) = SOME name ∧
  get_function_name _ = NONE
End

(* Get name of a public variable or hashmap (generates an external getter) *)
Definition get_public_var_name_def:
  get_public_var_name (JTL_VariableDecl name _ _ T _ _ _ _ _) = SOME name ∧
  get_public_var_name (JTL_HashMapDecl name _ _ T _ _) = SOME name ∧
  get_public_var_name _ = NONE
End

(* A .vyi function may omit the external decorator. *)
Definition get_external_fn_names_def:
  get_external_fn_names is_interface [] = [] ∧
  get_external_fn_names is_interface (t::ts) =
    if is_interface ∨ is_external_function t then
      case get_function_name t of
        SOME name => name :: get_external_fn_names is_interface ts
      | NONE => get_external_fn_names is_interface ts
    else get_external_fn_names is_interface ts
End

Definition get_public_getter_names_def:
  get_public_getter_names [] = [] ∧
  get_public_getter_names (t::ts) =
    if is_external_function t then get_public_getter_names ts
    else
      case get_public_var_name t of
        SOME name => name :: get_public_getter_names ts
      | NONE => get_public_getter_names ts
End

(* A module's own exposed functions in the compiler's order: its external
   functions, then its public getters, each in declaration order. *)
Definition get_external_func_names_def:
  get_external_func_names is_interface ts =
    get_external_fn_names is_interface ts ++ get_public_getter_names ts
End

(* Find module body by raw source_id in imports list *)
Definition find_module_body_def:
  find_module_body src_id [] = [] ∧
  find_module_body src_id (JImportedModule sid _ _ _ body :: rest) =
    if src_id = sid then body else find_module_body src_id rest
End

(* Find module body by offset source_id (num) in imports list *)
Definition find_module_body_nsid_def:
  find_module_body_nsid nsid [] = [] ∧
  find_module_body_nsid nsid (JImportedModule sid _ _ _ body :: rest) =
    if nsid = source_id_to_module_id sid then body
    else find_module_body_nsid nsid rest
End

(* Get export annotation from a toplevel if it's an ExportsDecl *)
Definition get_export_annotation_def:
  get_export_annotation (JTL_ExportsDecl ann) = SOME ann ∧
  get_export_annotation _ = NONE
End

(* ===== Exports Extraction with Transitive Support =====

   When main has `exports: lib2.__interface__`, we need lib2's full exports,
   which includes lib2's external functions PLUS anything lib2 re-exports.

   Design: Build an exports_map by processing imports in topological order.
   When we see `lib.__interface__`, we look up lib's exports in the map.

   The imports list must be topologically sorted (leaf modules first, modules
   depending on them later). This is validated by imports_topsorted in
   translate_annotated_ast, which returns NONE if the ordering is invalid.
*)

(* Build a map from source_id to import_map for all imported modules *)
Definition build_all_import_maps_def:
  build_all_import_maps [] = [] ∧
  build_all_import_maps (JImportedModule src_id _ _ _ body :: rest) =
    let nsid = source_id_to_module_id src_id in
    (nsid, build_import_map (collect_imports body)) ::
    build_all_import_maps rest
End

(* Get function names from an inline interface definition *)
Definition get_interface_func_names_def:
  get_interface_func_names [] = [] ∧
  get_interface_func_names (JInterfaceFunc name _ _ _ :: rest) =
    name :: get_interface_func_names rest
End

(* Collect inline interface definitions into a compact name -> function-name map. *)
Definition collect_inline_interfaces_def:
  collect_inline_interfaces [] = [] ∧
  collect_inline_interfaces (JTL_InterfaceDef iname funcs :: ts) =
    (iname, get_interface_func_names funcs) :: collect_inline_interfaces ts ∧
  collect_inline_interfaces (_ :: ts) = collect_inline_interfaces ts
End

Definition build_all_inline_interface_maps_def:
  build_all_inline_interface_maps [] = [] ∧
  build_all_inline_interface_maps (JImportedModule src_id _ _ _ body :: rest) =
    let nsid = source_id_to_module_id src_id in
    (nsid, collect_inline_interfaces body) :: build_all_inline_interface_maps rest
End

Definition lookup_inline_interface_def:
  lookup_inline_interface all_inline_maps src_id name =
    case ALOOKUP all_inline_maps src_id of
    | SOME imap => ALOOKUP imap name
    | NONE => NONE
End

(* Look up interface function names for a named export.
   Checks two sources:
   1. Inline JTL_InterfaceDef in the module's toplevels
   2. Imported interface module (whose exported function names define the interface)
   Returns SOME (list of function names) if found, NONE otherwise. *)
Definition find_interface_functions_def:
  find_interface_functions exports_map all_import_maps src_id func_name =
    (* First check if func_name is an imported interface module *)
    case ALOOKUP all_import_maps src_id of
    | NONE => NONE
    | SOME module_import_map =>
        case ALOOKUP module_import_map func_name of
        | SOME iface_src_id =>
            (* func_name is an imported module; its exported function names
               are the interface's function declarations *)
            (case ALOOKUP exports_map iface_src_id of
             | SOME iface_exps => SOME (MAP FST iface_exps)
             | NONE => NONE)
        | NONE => NONE
End

(* Resolve interface members through the exporting module's re-exports too. *)
Definition expand_interface_members_def:
  expand_interface_members exps [] = SOME [] ∧
  expand_interface_members exps (name::names) =
    let rest = expand_interface_members exps names in
    case (ALOOKUP exps name, rest) of
    | (SOME src_id, SOME more) => SOME ((name, src_id)::more)
    | _ => NONE
End

(* Expand a single export expression using only compact indexes.
   exports_map: already-computed source_id -> exported (name, defining source_id)
   all_import_maps: source_id -> alias map
   all_inline_maps: source_id -> inline interface map
   import_map: alias map for the current module *)
Definition expand_single_export_def:
  expand_single_export exports_map all_import_maps all_inline_maps import_map
    (JE_Attribute obj func_name _ _ _ _ _) =
    (case resolve_module_expr all_import_maps import_map obj of
     | NONE => NONE
     | SOME src_id =>
         case ALOOKUP exports_map src_id of
         | NONE => NONE
         | SOME exps =>
             if func_name = "__interface__" then
               (if NULL exps then NONE else SOME exps)
             else
               case ALOOKUP exps func_name of
               | SOME final_src_id => SOME [(func_name, final_src_id)]
               | NONE =>
                   let iface =
                     case find_interface_functions exports_map all_import_maps src_id func_name of
                     | NONE => lookup_inline_interface all_inline_maps src_id func_name
                     | SOME names => SOME names in
                   case iface of
                   | SOME (name::names) =>
                       expand_interface_members exps (name::names)
                   | _ => NONE) ∧
  expand_single_export _ _ _ _ _ = NONE
End

Definition expand_tuple_exports_def:
  expand_tuple_exports exports_map all_import_maps all_inline_maps import_map [] = SOME [] ∧
  expand_tuple_exports exports_map all_import_maps all_inline_maps import_map (e::es) =
    let rest = expand_tuple_exports exports_map all_import_maps all_inline_maps import_map es in
    case (expand_single_export exports_map all_import_maps all_inline_maps import_map e, rest) of
    | (SOME exps, SOME more) => SOME (exps ++ more)
    | _ => NONE
End

Definition expand_export_annotation_def:
  expand_export_annotation exports_map all_import_maps all_inline_maps import_map (JE_Tuple (e::es) _) =
    expand_tuple_exports exports_map all_import_maps all_inline_maps import_map (e::es) ∧
  expand_export_annotation exports_map all_import_maps all_inline_maps import_map (JE_Attribute obj attr tc btn btc sid ty) =
    expand_single_export exports_map all_import_maps all_inline_maps import_map (JE_Attribute obj attr tc btn btc sid ty) ∧
  expand_export_annotation _ _ _ _ _ = NONE
End

Definition collect_export_annotations_def:
  collect_export_annotations [] = [] ∧
  collect_export_annotations (JTL_ExportsDecl ann :: ts) = ann :: collect_export_annotations ts ∧
  collect_export_annotations (_ :: ts) = collect_export_annotations ts
End

Definition expand_export_annotations_def:
  expand_export_annotations exports_map all_import_maps all_inline_maps import_map [] = SOME [] ∧
  expand_export_annotations exports_map all_import_maps all_inline_maps import_map (ann::anns) =
    let rest = expand_export_annotations exports_map all_import_maps all_inline_maps import_map anns in
    case (expand_export_annotation exports_map all_import_maps all_inline_maps import_map ann, rest) of
    | (SOME exps, SOME more) => SOME (exps ++ more)
    | _ => NONE
End

Definition module_compact_index_def:
  module_compact_index nsid is_interface body =
    (nsid,
     build_import_map (collect_imports body),
     get_external_func_names is_interface body,
     collect_inline_interfaces body,
     collect_export_annotations body)
End

Definition is_interface_path_def:
  is_interface_path path =
    (is_prefix (REVERSE ".vyi") (REVERSE path) ∨
     is_prefix (REVERSE ".json") (REVERSE path))
End

Definition build_import_compact_indexes_def:
  build_import_compact_indexes [] = [] ∧
  build_import_compact_indexes (JImportedModule src_id path _ _ body :: rest) =
    module_compact_index (source_id_to_module_id src_id) (is_interface_path path) body ::
    build_import_compact_indexes rest
End

Definition compact_index_import_map_def:
  compact_index_import_map (src_id, import_map, ext_names, inline_map, export_anns) = import_map
End

Definition compact_index_export_anns_def:
  compact_index_export_anns (src_id, import_map, ext_names, inline_map, export_anns) = export_anns
End

Definition build_import_maps_from_indexes_def:
  build_import_maps_from_indexes [] = [] ∧
  build_import_maps_from_indexes ((src_id, import_map, ext_names, inline_map, export_anns)::rest) =
    (src_id, import_map) :: build_import_maps_from_indexes rest
End

Definition build_inline_maps_from_indexes_def:
  build_inline_maps_from_indexes [] = [] ∧
  build_inline_maps_from_indexes ((src_id, import_map, ext_names, inline_map, export_anns)::rest) =
    (src_id, inline_map) :: build_inline_maps_from_indexes rest
End

Definition compute_index_exports_def:
  compute_index_exports exports_map all_import_maps all_inline_maps
    (src_id, import_map, ext_names, inline_map, export_anns) =
    case expand_export_annotations exports_map all_import_maps all_inline_maps import_map export_anns of
    | NONE => NONE
    | SOME reexports => SOME (reexports ++ MAP (λn. (n, src_id)) ext_names)
End

Definition build_exports_map_from_indexes_def:
  build_exports_map_from_indexes all_import_maps all_inline_maps acc [] = SOME acc ∧
  build_exports_map_from_indexes all_import_maps all_inline_maps acc (idx::rest) =
    let src_id = FST idx in
    case compute_index_exports acc all_import_maps all_inline_maps idx of
    | NONE => NONE
    | SOME exps =>
        build_exports_map_from_indexes all_import_maps all_inline_maps ((src_id, exps) :: acc) rest
End

Definition extract_exports_with_indexes_def:
  extract_exports_with_indexes all_import_maps all_inline_maps exports_map main_index =
    expand_export_annotations exports_map all_import_maps all_inline_maps
      (compact_index_import_map main_index)
      (compact_index_export_anns main_index)
End

(* ===== Module Translation ===== *)

(* Build exact nominal identities directly from syntax declarations. *)
Definition collect_nominal_decls_def:
  collect_nominal_decls nsid [] = [] ∧
  collect_nominal_decls nsid (JTL_StructDef name _ :: rest) =
    ((nsid, name), StructKind) :: collect_nominal_decls nsid rest ∧
  collect_nominal_decls nsid (JTL_FlagDef name _ :: rest) =
    ((nsid, name), FlagKind) :: collect_nominal_decls nsid rest ∧
  collect_nominal_decls nsid (JTL_InterfaceDef name _ :: rest) =
    ((nsid, name), InterfaceKind) :: collect_nominal_decls nsid rest ∧
  collect_nominal_decls nsid (_ :: rest) = collect_nominal_decls nsid rest
End

Definition collect_imported_nominal_decls_def:
  collect_imported_nominal_decls [] = [] ∧
  collect_imported_nominal_decls
      (JImportedModule src_id _ _ _ body :: rest) =
    collect_nominal_decls (SOME (source_id_to_module_id src_id)) body ++
    collect_imported_nominal_decls rest
End

Definition interface_path_name_def:
  interface_path_name path =
    let extension_length = if is_prefix (REVERSE ".json") (REVERSE path)
                           then 5 else 4 in
    let without_ext = TAKE (LENGTH path - extension_length) path in
    REVERSE (PREFIX (λc. c ≠ #"/") (REVERSE without_ext))
End

(* Builtin imports may share a source ID, so retain the interface basename as
   well as its source instead of classifying every import from that source. *)
Definition collect_interface_refs_def:
  collect_interface_refs [] = [] ∧
  collect_interface_refs (JImportedModule src_id path _ _ _ :: rest) =
    if is_interface_path path
    then (source_id_to_module_id src_id, interface_path_name path) ::
      collect_interface_refs rest
    else collect_interface_refs rest
End

Definition qualified_interface_name_def:
  qualified_interface_name name qualified_name =
    (qualified_name = name ∨
     is_prefix (REVERSE ("." ++ name)) (REVERSE qualified_name))
End

Definition is_interface_import_def:
  is_interface_import interface_refs src_id qualified_name =
    EXISTS (λ(src,name).
      src = source_id_to_module_id src_id ∧
      qualified_interface_name name qualified_name) interface_refs
End

Definition collect_interface_alias_infos_def:
  collect_interface_alias_infos interface_refs nsid [] = [] ∧
  collect_interface_alias_infos interface_refs nsid
      (JImportInfo alias src_id qualified_name path :: rest) =
    if is_interface_import interface_refs src_id qualified_name ∨
       is_prefix (REVERSE ".json") (REVERSE path)
    then ((nsid, alias), InterfaceKind) ::
      collect_interface_alias_infos interface_refs nsid rest
    else collect_interface_alias_infos interface_refs nsid rest
End

Definition collect_interface_aliases_def:
  collect_interface_aliases interface_refs nsid [] = [] ∧
  collect_interface_aliases interface_refs nsid (JTL_Import infos :: rest) =
    collect_interface_alias_infos interface_refs nsid infos ++
    collect_interface_aliases interface_refs nsid rest ∧
  collect_interface_aliases interface_refs nsid (_ :: rest) =
    collect_interface_aliases interface_refs nsid rest
End

Definition collect_imported_interface_aliases_def:
  collect_imported_interface_aliases interface_refs [] = [] ∧
  collect_imported_interface_aliases interface_refs
      (JImportedModule src_id _ _ _ body :: rest) =
    collect_interface_aliases interface_refs
      (SOME (source_id_to_module_id src_id)) body ++
    collect_imported_interface_aliases interface_refs rest
End

Definition build_nominal_index_def:
  build_nominal_index toplevels imports =
    let interface_refs = collect_interface_refs imports in
    collect_nominal_decls NONE toplevels ++
    collect_imported_nominal_decls imports ++
    collect_interface_aliases interface_refs NONE toplevels ++
    collect_imported_interface_aliases interface_refs imports
End

(* Validate syntax-derived declaration types against every compiler type claim
   before constructing canonical declarations. *)
(* The expression context of a module body. *)
Definition module_expr_ctx_def:
  module_expr_ctx tenv all_import_maps main_src_id nsid body toplevel_types
      override_map constants =
    (main_src_id, nsid, build_import_map (collect_imports body),
     collect_consts_and_immutables body, [], toplevel_types, override_map,
     constants, all_import_maps,
     ([] : ((num option # string) # (expr # json_expr)) list), tenv)
End

(* Retired scalar-only producer: module_constants, imported_constants,
   evaluated_constants and annotated_constants do not supply production
   decoding. Use evaluated_origin_constants and scalar_origin_constants below
   to preserve source origins, declaration types and closed array trees.
   This older API records only Literals; other initializers stay names. *)
Definition module_constants_def:
  module_constants ctx [] = expr_constants ctx ∧
  module_constants ctx (JTL_VariableDecl name _ _ _ _ _ _ (SOME init) _ :: rest) =
    (if IS_SOME (ALOOKUP (expr_constants ctx) (expr_current_nsid ctx, name))
     then module_constants ctx rest else
     let e = translate_expr ctx init in
     let constants =
       case origin_fold_value e of
       | Literal ty l => ((expr_current_nsid ctx, name), l) :: expr_constants ctx
       | _ => expr_constants ctx in
     module_constants (expr_with_constants ctx constants) rest) ∧
  module_constants ctx (_ :: rest) = module_constants ctx rest
End

Definition imported_constants_def:
  imported_constants all_import_maps main_src_id constants [] = constants ∧
  imported_constants all_import_maps main_src_id constants
      (JImportedModule src_id _ _ _ body :: rest) =
    imported_constants all_import_maps main_src_id
      (module_constants
        (module_expr_ctx FEMPTY all_import_maps main_src_id (SOME (source_id_to_module_id src_id))
          body [] [] constants) body)
      rest
End

(* A constant may refer to constants declared after it, so passes over every
   module repeat until one evaluates nothing new; each pass that does not stop
   evaluates at least one more of the n declarations. *)
Definition evaluated_constants_def:
  evaluated_constants (n : num) all_import_maps main_src_id toplevels imports constants =
    let constants' =
      module_constants
        (module_expr_ctx FEMPTY all_import_maps main_src_id NONE toplevels [] []
          (imported_constants all_import_maps main_src_id constants imports)) toplevels in
    if n = 0 ∨ LENGTH constants' = LENGTH constants then constants'
    else evaluated_constants (n - 1) all_import_maps main_src_id toplevels imports constants'
End

Definition annotated_constants_def:
  annotated_constants all_import_maps main_src_id toplevels imports =
    evaluated_constants
      (LENGTH toplevels +
       SUM (MAP (λm. case m of JImportedModule _ _ _ _ body => LENGTH body)
              imports))
      all_import_maps main_src_id toplevels imports []
End

Definition scalar_origin_constants_def:
  scalar_origin_constants [] = [] /\
  scalar_origin_constants ((key,(Literal ty l,origin))::rest) =
    (key,l) :: scalar_origin_constants rest /\
  scalar_origin_constants (_::rest) = scalar_origin_constants rest
End

(* A constant initialised by another constant that is no literal tree takes
   that constant's value; literal trees are translated and resolved to their
   origin as written.  A literal tree is stored with its resolved origin,
   any other value with its initializer. *)
Definition module_origin_constants_def:
  module_origin_constants ctx [] = expr_origins ctx /\
  module_origin_constants ctx
      (JTL_VariableDecl name jt ann pub imm trans flag (SOME init) _::rest) =
    (let ctx = expr_with_constants ctx
       (scalar_origin_constants (expr_origins ctx)) in
     if imm \/ trans \/
        IS_SOME (ALOOKUP (expr_origins ctx) (expr_current_nsid ctx,name)) then
       module_origin_constants ctx rest
     else
       let declared_ty = translate_type (expr_type_ctx ctx) jt in
       let value = origin_retype declared_ty
         (case lookup_origin_entry ctx init of
          | SOME (v, _) =>
              if pin_literal_tree (expr_tenv ctx) F v then
                origin_fold_value (translate_expr_with_policy T ctx init)
              else v
          | NONE => origin_fold_value (translate_expr_with_policy T ctx init)) in
       let source =
         if ~pin_literal_tree (expr_tenv ctx) T value \/ expr_type value <> declared_ty then NONE
         else if pin_literal_tree (expr_tenv ctx) F value then resolved_origin_expr T ctx init value
         else SOME init in
       let origins =
         case source of
         | SOME origin =>
             ((expr_current_nsid ctx,name),(value,origin)) :: expr_origins ctx
         | NONE => expr_origins ctx in
       module_origin_constants (expr_with_origins ctx origins) rest) /\
  module_origin_constants ctx (_::rest) = module_origin_constants ctx rest
End

Definition imported_origin_constants_def:
  imported_origin_constants tenv im main origins [] = origins /\
  imported_origin_constants tenv im main origins
    (JImportedModule sid _ _ _ body::rest) =
    imported_origin_constants tenv im main
      (module_origin_constants
        (expr_with_origins
          (module_expr_ctx tenv im main (SOME (source_id_to_module_id sid))
            body [] [] (scalar_origin_constants origins)) origins) body) rest
End

Definition evaluated_origin_constants_def:
  evaluated_origin_constants tenv (fuel:num) im main tops imports origins =
    let origins' = module_origin_constants
      (expr_with_origins (module_expr_ctx tenv im main NONE tops [] [] (scalar_origin_constants origins))
        (imported_origin_constants tenv im main origins imports)) tops in
    if fuel = 0 \/ LENGTH origins' = LENGTH origins then origins'
    else evaluated_origin_constants tenv (fuel-1) im main tops imports origins'
End


(* Nominal field declarations can themselves refer to scalar constants. *)
Definition folding_module_types_def:
  folding_module_types nominal_index im main nsid body origins =
    let ctx = expr_with_origins
      (module_expr_ctx FEMPTY im main nsid body [] []
        (scalar_origin_constants origins)) origins in
    (nsid, FLAT (MAP (\top. case top of
      | JTL_StructDef name args =>
          [StructDecl name (MAP (translate_arg nominal_index im ctx) args)]
      | JTL_FlagDef name members => [FlagDecl name members]
      | _ => []) body))
End

Definition folding_inputs_def:
  folding_inputs nominal_index im main tops imports =
    let fuel = LENGTH tops + SUM (MAP
      (\m. case m of JImportedModule _ _ _ _ body => LENGTH body) imports) in
    let initial = evaluated_origin_constants FEMPTY fuel im main tops imports [] in
    let tenv = type_env_all_modules
      (folding_module_types nominal_index im main NONE tops initial ::
       MAP (\m. case m of JImportedModule sid _ _ _ body =>
         folding_module_types nominal_index im main (SOME (source_id_to_module_id sid)) body initial)
       imports) in
    (tenv, if FEMPTY = tenv then initial
           else evaluated_origin_constants tenv fuel im main tops imports [])
End

(* The checker also uses kernel EVAL on annotated ASTs. Reduce the concrete
   declaration maps and the struct lookup's removal of the current type. *)
val () = computeLib.add_persistent_funs [
  "finite_map.FUNION_FEMPTY_1",
  "finite_map.FUNION_FUPDATE_1",
  "finite_map.NOT_EQ_FEMPTY_FUPDATE",
  "finite_map.DRESTRICT_FEMPTY",
  "finite_map.DRESTRICT_FUPDATE",
  "pred_set.IN_COMPL"
];

Definition arg_type_valid_def:
  arg_type_valid nominal_index all_import_maps ctx (JArg _ inferred ann) =
    declaration_type_valid nominal_index all_import_maps ctx inferred ann
End

Definition stmt_decl_types_valid_def:
  stmt_decl_types_valid nominal_index all_import_maps ctx [] = T ∧
  stmt_decl_types_valid nominal_index all_import_maps ctx
      (JS_AnnAssign _ inferred ann _ :: rest) =
    (declaration_type_valid nominal_index all_import_maps ctx inferred ann ∧
     stmt_decl_types_valid nominal_index all_import_maps ctx rest) ∧
  stmt_decl_types_valid nominal_index all_import_maps ctx
      (JS_For _ inferred ann iter body :: rest) =
    (declaration_type_valid nominal_index all_import_maps ctx inferred ann ∧
     iter_bound_resolved ctx iter ∧
     stmt_decl_types_valid nominal_index all_import_maps ctx body ∧
     stmt_decl_types_valid nominal_index all_import_maps ctx rest) ∧
  stmt_decl_types_valid nominal_index all_import_maps ctx
      (JS_If _ body orelse :: rest) =
    (stmt_decl_types_valid nominal_index all_import_maps ctx body ∧
     stmt_decl_types_valid nominal_index all_import_maps ctx orelse ∧
     stmt_decl_types_valid nominal_index all_import_maps ctx rest) ∧
  stmt_decl_types_valid nominal_index all_import_maps ctx (_ :: rest) =
    stmt_decl_types_valid nominal_index all_import_maps ctx rest
Termination
  WF_REL_TAC `measure (λ(_,_,_,stmts). list_size json_stmt_size stmts)` >> simp[]
End

Definition interface_func_types_valid_def:
  interface_func_types_valid nominal_index all_import_maps ctx
      (JInterfaceFunc _ args ret_ann _) =
    (EVERY (λarg. case arg of JArg name _ _ => name ≠ "self") args ∧
     EVERY (arg_type_valid nominal_index all_import_maps ctx) args ∧
     annotation_resolved nominal_index all_import_maps ctx ret_ann)
End

Definition function_arg_types_valid_def:
  function_arg_types_valid nominal_index all_import_maps ctx [] [] = T ∧
  function_arg_types_valid nominal_index all_import_maps ctx
      (JArg name inferred ann :: args) (func_inferred :: tys) =
    (name ≠ "self" ∧
     declaration_type_valid nominal_index all_import_maps ctx inferred ann ∧
     inferred_type_consistent (expr_type_ctx ctx)
       (canonical_decl_type nominal_index all_import_maps ctx inferred ann)
       func_inferred ∧
     function_arg_types_valid nominal_index all_import_maps ctx args tys) ∧
  function_arg_types_valid nominal_index all_import_maps ctx _ _ = F
End

Definition toplevel_decl_types_valid_def:
  (toplevel_decl_types_valid nominal_index all_import_maps ctx
      (JTL_FunctionDef _ _ _ args _ (JFuncType arg_tys ret_ty) ret_ann body) =
    (function_arg_types_valid nominal_index all_import_maps ctx args arg_tys ∧
     annotation_resolved nominal_index all_import_maps ctx ret_ann ∧
     (ret_ann = JTA_None ∨ inferred_type_consistent (expr_type_ctx ctx)
       (elaborate_annotation nominal_index all_import_maps ctx ret_ann)
       ret_ty) ∧
     stmt_decl_types_valid nominal_index all_import_maps ctx body)) ∧
  (toplevel_decl_types_valid nominal_index all_import_maps ctx
      (JTL_VariableDecl _ inferred ann _ _ _ _ _ _) =
    declaration_type_valid nominal_index all_import_maps ctx inferred ann) ∧
  (toplevel_decl_types_valid nominal_index all_import_maps ctx
      (JTL_EventDef _ fields) =
    EVERY (λ(arg,_). arg_type_valid nominal_index all_import_maps ctx arg)
      fields) ∧
  (toplevel_decl_types_valid nominal_index all_import_maps ctx
      (JTL_StructDef _ fields) =
    EVERY (arg_type_valid nominal_index all_import_maps ctx) fields) ∧
  (toplevel_decl_types_valid nominal_index all_import_maps ctx
      (JTL_ErrorDef _ fields) =
    EVERY (arg_type_valid nominal_index all_import_maps ctx) fields) ∧
  (toplevel_decl_types_valid nominal_index all_import_maps ctx
      (JTL_InterfaceDef _ funcs) =
    EVERY (interface_func_types_valid nominal_index all_import_maps ctx)
      funcs) ∧
  (toplevel_decl_types_valid nominal_index all_import_maps ctx _ = T)
End

Definition module_decl_types_valid_def:
  module_decl_types_valid nominal_index all_import_maps ctx body =
    EVERY (toplevel_decl_types_valid nominal_index all_import_maps ctx) body
End

Definition imported_decl_types_valid_def:
  imported_decl_types_valid tenv nominal_index all_import_maps constants origins main_src_id [] = T ∧
  imported_decl_types_valid tenv nominal_index all_import_maps constants origins main_src_id
      (JImportedModule src_id _ _ _ body :: rest) =
    (let ctx = expr_with_origins (module_expr_ctx tenv all_import_maps main_src_id
                 (SOME (source_id_to_module_id src_id)) body [] [] (scalar_origin_constants origins)) origins in
     module_decl_types_valid nominal_index all_import_maps ctx body ∧
     imported_decl_types_valid tenv nominal_index all_import_maps constants origins main_src_id rest)
End

Definition all_decl_types_valid_def:
  all_decl_types_valid tenv nominal_index all_import_maps constants origins main_src_id
      toplevels imports =
    (let ctx = expr_with_origins (module_expr_ctx tenv all_import_maps main_src_id NONE toplevels [] [] constants) origins in
     module_decl_types_valid nominal_index all_import_maps ctx toplevels ∧
     imported_decl_types_valid tenv nominal_index all_import_maps constants origins main_src_id imports)
End

(* Canonical top-level value types are computed before expression bodies.
   A struct's field types are recorded alongside, keyed by the
   struct_field_key "S.f", which no variable name can take. *)
Definition collect_toplevel_types_def:
  collect_toplevel_types nominal_index all_import_maps ctx [] = [] ∧
  collect_toplevel_types nominal_index all_import_maps ctx
      (JTL_VariableDecl name inferred ann _ _ _ _ _ _ :: rest) =
    (((expr_current_nsid ctx, name),
       canonical_decl_type nominal_index all_import_maps ctx inferred ann) ::
     collect_toplevel_types nominal_index all_import_maps ctx rest) ∧
  collect_toplevel_types nominal_index all_import_maps ctx
      (JTL_StructDef sname fields :: rest) =
    MAP (λ(fname, ty). ((expr_current_nsid ctx, struct_field_key sname fname), ty))
      (MAP (translate_arg nominal_index all_import_maps ctx) fields) ++
    collect_toplevel_types nominal_index all_import_maps ctx rest ∧
  collect_toplevel_types nominal_index all_import_maps ctx (_ :: rest) =
    collect_toplevel_types nominal_index all_import_maps ctx rest
End

Definition collect_imported_toplevel_types_def:
  collect_imported_toplevel_types tenv nominal_index all_import_maps constants origins main_src_id [] = [] ∧
  collect_imported_toplevel_types tenv nominal_index all_import_maps constants origins main_src_id
      (JImportedModule src_id _ _ _ body :: rest) =
    let ctx = expr_with_origins (module_expr_ctx tenv all_import_maps main_src_id
                (SOME (source_id_to_module_id src_id)) body [] [] (scalar_origin_constants origins)) origins in
    collect_toplevel_types nominal_index all_import_maps ctx body ++
    collect_imported_toplevel_types tenv nominal_index all_import_maps constants origins main_src_id rest
End

Definition build_all_toplevel_types_def:
  build_all_toplevel_types tenv nominal_index all_import_maps constants origins main_src_id
      toplevels imports =
    let ctx = expr_with_origins (module_expr_ctx tenv all_import_maps main_src_id NONE toplevels [] [] constants) origins in
    collect_toplevel_types nominal_index all_import_maps ctx toplevels ++
    collect_imported_toplevel_types tenv nominal_index all_import_maps constants origins main_src_id imports
End

Definition filter_some_def:
  (filter_some [] = []) /\
  (filter_some (NONE :: rest) = filter_some rest) /\
  (filter_some (SOME x :: rest) = x :: filter_some rest)
End

(* ===== Abstract override linking ===== *)

(* Override decorators name modules in the current module's import namespace.
   Preserve an explicit abstract-call -> overriding-function map; calls are
   resolved transitively by jsonToVyperExpr before executable AST construction. *)
Definition override_entries_for_aliases_def:
  override_entries_for_aliases current_nsid import_map name [] = [] ∧
  override_entries_for_aliases current_nsid import_map name (alias::aliases) =
    (case ALOOKUP import_map alias of
     | SOME target_nsid =>
         (((SOME target_nsid,name),(current_nsid,name)) ::
          override_entries_for_aliases current_nsid import_map name aliases)
     | NONE =>
         override_entries_for_aliases current_nsid import_map name aliases)
End

Definition collect_module_overrides_def:
  collect_module_overrides current_nsid import_map [] = [] ∧
  collect_module_overrides current_nsid import_map
      (JTL_FunctionDef name _ override_aliases _ _ _ _ _ :: rest) =
    override_entries_for_aliases current_nsid import_map name override_aliases ++
    collect_module_overrides current_nsid import_map rest ∧
  collect_module_overrides current_nsid import_map (_::rest) =
    collect_module_overrides current_nsid import_map rest
End

Definition collect_imported_overrides_def:
  collect_imported_overrides [] = [] ∧
  collect_imported_overrides
      (JImportedModule src_id _ _ _ body :: rest) =
    let nsid = source_id_to_module_id src_id in
    collect_module_overrides (SOME nsid)
      (build_import_map (collect_imports body)) body ++
    collect_imported_overrides rest
End

Definition build_override_map_def:
  build_override_map toplevels imports =
    collect_module_overrides NONE
      (build_import_map (collect_imports toplevels)) toplevels ++
    collect_imported_overrides imports
End

Definition json_type_supertype_def:
  (json_type_supertype (JT_String n) (JT_String m) = (m ≤ n)) ∧
  (json_type_supertype (JT_Bytes n) (JT_Bytes m) = (m ≤ n)) ∧
  (json_type_supertype (JT_DynArray ty n) (JT_DynArray ty' m) =
    (m ≤ n ∧ json_type_supertype ty ty')) ∧
  (json_type_supertype (JT_StaticArray ty n) (JT_StaticArray ty' m) =
    (n = m ∧ json_type_supertype ty ty')) ∧
  (json_type_supertype (JT_Tuple tys) (JT_Tuple tys') =
    json_types_supertype tys tys') ∧
  (json_type_supertype ty ty' = (ty = ty')) ∧
  (json_types_supertype [] [] = T) ∧
  (json_types_supertype (ty::tys) (ty'::tys') =
    (json_type_supertype ty ty' ∧ json_types_supertype tys tys')) ∧
  (json_types_supertype _ _ = F)
Termination
  WF_REL_TAC `measure (λx. case x of
    | INL (ty,_) => json_type_size ty
    | INR (tys,_) => list_size json_type_size tys)` >> simp[]
End

Definition attach_param_defaults_def:
  attach_param_defaults args defaults =
    ZIP (args,
      REPLICATE (LENGTH args - LENGTH defaults) NONE ++ MAP SOME defaults)
End

Definition json_function_params_def:
  json_function_params [] [] = [] ∧
  json_function_params
      ((JArg name _ _)::args) ((ty,default_opt)::rest) =
    (name,ty,default_opt) :: json_function_params args rest ∧
  json_function_params _ _ = []
End

Definition default_override_ok_def:
  default_override_ok NONE _ = T ∧
  default_override_ok (SOME _) NONE = F ∧
  default_override_ok (SOME JE_Ellipsis) (SOME _) = T ∧
  default_override_ok (SOME abstract) (SOME override) =
    (abstract = override)
End

Definition override_params_ok_def:
  override_params_ok [] overrides =
    EVERY (λ(_,_,default_opt). IS_SOME default_opt) overrides ∧
  override_params_ok (_::_) [] = F ∧
  override_params_ok
      ((abstract_name,abstract_ty,abstract_default)::abstracts)
      ((override_name,override_ty,override_default)::overrides) =
    (abstract_name = override_name ∧
     json_type_supertype override_ty abstract_ty ∧
     default_override_ok abstract_default override_default ∧
     override_params_ok abstracts overrides)
End

Definition mutability_rank_def:
  mutability_rank decs =
    if MEM "pure" decs then 0
    else if MEM "view" decs then 1
    else if MEM "payable" decs then 3
    else 2
End

Definition override_function_compatible_def:
  override_function_compatible
      (JTL_FunctionDef override_name override_decs _ override_args
        override_defaults (JFuncType override_arg_tys override_ret) _ _)
      (JTL_FunctionDef abstract_name abstract_decs _ abstract_args
        abstract_defaults (JFuncType abstract_arg_tys abstract_ret) _ _) =
    (override_name = abstract_name ∧
     MEM "abstract" abstract_decs ∧
     ¬MEM "external" override_decs ∧ ¬MEM "deploy" override_decs ∧
     LENGTH override_defaults ≤ LENGTH override_args ∧
     LENGTH abstract_defaults ≤ LENGTH abstract_args ∧
     LENGTH override_args = LENGTH override_arg_tys ∧
     LENGTH abstract_args = LENGTH abstract_arg_tys ∧
     override_params_ok
       (json_function_params abstract_args
         (attach_param_defaults abstract_arg_tys abstract_defaults))
       (json_function_params override_args
         (attach_param_defaults override_arg_tys override_defaults)) ∧
     json_type_supertype abstract_ret override_ret ∧
     mutability_rank override_decs ≤ mutability_rank abstract_decs ∧
     (MEM "nonreentrant" override_decs =
      MEM "nonreentrant" abstract_decs)) ∧
  override_function_compatible _ _ = F
End

(* Defaults are compared as source syntax, with names resolved by declaration. *)
Definition canonical_default_aux_def:
  canonical_default_aux 0 imports nsid local_names e = e ∧
  canonical_default_aux (SUC fuel) imports nsid local_names e =
    let recur = canonical_default_aux fuel imports nsid local_names in
    case e of
    | JE_Name name tc src ty =>
        (if name = "self" then
           JE_Name "" (SOME "module") (JExplicitSource nsid) JT_None
         else case ALOOKUP imports name of
         | SOME sid =>
             JE_Name "" (SOME "module") (JExplicitSource (&sid)) JT_None
         | NONE =>
             JE_Name name NONE
               (if MEM name local_names then JExplicitSource nsid
                else JMissingSource) JT_None)
    | JE_Attribute obj name tc btn btc src ty =>
        JE_Attribute (recur obj) name NONE NONE NONE JMissingSource JT_None
    | JE_Subscript obj idx _ => JE_Subscript (recur obj) (recur idx) JT_None
    | JE_NamedExpr lhs rhs => JE_NamedExpr (recur lhs) (recur rhs)
    | JE_BinOp lhs op rhs _ => JE_BinOp (recur lhs) op (recur rhs) JT_None
    | JE_Compare lhs op rhs => JE_Compare (recur lhs) op (recur rhs)
    | JE_BoolOp op es => JE_BoolOp op (MAP recur es)
    | JE_UnaryOp op arg _ => JE_UnaryOp op (recur arg) JT_None
    | JE_IfExp test yes no _ =>
        JE_IfExp (recur test) (recur yes) (recur no) JT_None
    | JE_Tuple es _ => JE_Tuple (MAP recur es) JT_None
    | JE_List es _ => JE_List (MAP recur es) JT_None
    | JE_Call func args kws _ _ =>
        JE_Call (recur func) (MAP recur args)
          (MAP (λkw. case kw of JKeyword k v => JKeyword k (recur v)) kws)
          JT_None JMissingSource
    | JE_ExtCall name src tys ret target args kws =>
        JE_ExtCall name src tys ret (recur target) (MAP recur args)
          (MAP (λkw. case kw of JKeyword k v => JKeyword k (recur v)) kws)
    | JE_StaticCall name src tys ret target args kws =>
        JE_StaticCall name src tys ret (recur target) (MAP recur args)
          (MAP (λkw. case kw of JKeyword k v => JKeyword k (recur v)) kws)
    | JE_Int n _ => JE_Int n JT_None
    | JE_Decimal s => JE_Decimal (origin_int_string (decimal_string_to_int s) ++ "e-10")
    | JE_Str _ s => JE_Str 0 s
    | JE_Bytes _ s => JE_Bytes 0 s
    | JE_HexBytes _ s => JE_HexBytes 0 s
    | JE_Hex n _ => JE_Hex n JT_None
    | _ => e
End

Definition canonical_default_def:
  canonical_default imports nsid local_names e =
    canonical_default_aux (json_expr_size e + 1) imports nsid local_names e
End

Definition canonical_override_function_def:
  canonical_override_function nsid body
      (JTL_FunctionDef name decs aliases args defaults ty ann stmts) =
    (let local_names = collect_consts_and_immutables body ++
      MAP (λ((_, name), _). name) (collect_nominal_decls (NONE : num option) body) in
    JTL_FunctionDef name decs aliases args
      (MAP (canonical_default
        (build_import_map (collect_imports body)) nsid local_names) defaults) ty ann stmts) ∧
  canonical_override_function _ _ top = top
End

Definition collect_function_entries_def:
  collect_function_entries current_nsid [] = [] ∧
  collect_function_entries current_nsid (top::rest) =
    (current_nsid,top) :: collect_function_entries current_nsid rest
End

Definition collect_imported_function_entries_def:
  collect_imported_function_entries [] = [] ∧
  collect_imported_function_entries
      (JImportedModule src_id _ _ _ body::rest) =
    collect_function_entries (SOME (source_id_to_module_id src_id)) body ++
    collect_imported_function_entries rest
End

Definition function_entry_key_def:
  function_entry_key
      (src,JTL_FunctionDef name _ _ _ _ _ _ _) = (src,name) ∧
  function_entry_key (src,_) = (src,"")
End

Definition lookup_function_entry_def:
  lookup_function_entry key [] = NONE ∧
  lookup_function_entry key (entry::rest) =
    if function_entry_key entry = key then SOME (SND entry)
    else lookup_function_entry key rest
End

Definition is_abstract_entry_def:
  is_abstract_entry
      (_,JTL_FunctionDef _ decs _ _ _ _ _ _) = MEM "abstract" decs ∧
  is_abstract_entry _ = F
End

Definition key_count_def:
  key_count key [] = 0 ∧
  key_count key ((source,_)::rest) =
    (if source = key then 1 else 0) + key_count key rest
End

Definition override_links_valid_def:
  override_links_valid entries override_map =
    (EVERY (λ(target,source).
       case (lookup_function_entry target entries,
             lookup_function_entry source entries) of
       | (SOME abstract,SOME override) =>
           override_function_compatible override abstract
       | _ => F) override_map ∧
     EVERY (λentry.
       ¬is_abstract_entry entry ∨
       key_count (function_entry_key entry) override_map = 1) entries)
End

Definition override_alias_count_def:
  override_alias_count [] = 0 ∧
  override_alias_count
      (JTL_FunctionDef _ _ aliases _ _ _ _ _::rest) =
    LENGTH aliases + override_alias_count rest ∧
  override_alias_count (_::rest) = override_alias_count rest
End

Definition imported_override_alias_count_def:
  imported_override_alias_count [] = 0 ∧
  imported_override_alias_count
      (JImportedModule _ _ _ _ body::rest) =
    override_alias_count body + imported_override_alias_count rest
End

Definition abstract_overrides_valid_def:
  abstract_overrides_valid toplevels imports override_map =
    let entries =
      MAP (λ(nsid,top).
        let body =
          case nsid of
          | NONE => toplevels
          | SOME sid =>
              FLAT (MAP (λimp. case imp of JImportedModule src _ _ _ body =>
                if source_id_to_module_id src = sid then body else []) imports) in
        (nsid, canonical_override_function
          (case nsid of NONE => -1 | SOME sid => &sid) body top))
        (collect_function_entries NONE toplevels ++
         collect_imported_function_entries imports) in
    LENGTH override_map =
      override_alias_count toplevels + imported_override_alias_count imports ∧
    override_links_valid entries override_map
End



Definition initialized_alias_def:
  initialized_alias alias
      (JTL_InitializesDecl (JE_Name name _ _ _)) = (alias = name) ∧
  initialized_alias alias
      (JTL_InitializesDecl
        (JE_Subscript (JE_Name name _ _ _) _ _)) = (alias = name) ∧
  initialized_alias alias _ = F
End

Definition module_override_declarations_valid_def:
  module_override_declarations_valid body =
    EVERY (λtop.
      case top of
      | JTL_FunctionDef _ decs aliases _ _ _ _ _ =>
          ((MEM "abstract" decs ⇒
              ¬MEM "external" decs ∧ ¬MEM "deploy" decs) ∧
           EVERY (λalias. EXISTS (initialized_alias alias) body) aliases)
      | _ => T) body
End

Definition imported_override_declarations_valid_def:
  imported_override_declarations_valid [] = T ∧
  imported_override_declarations_valid
      (JImportedModule _ _ _ _ body::rest) =
    (module_override_declarations_valid body ∧
     imported_override_declarations_valid rest)
End

(* ===== Constant declaration order =====
   Vyper folds a module's constants in dependency order, so a constant may
   refer to one declared after it; the checker and deployment fold them in
   declaration order. Constants are emitted in dependency order, in the
   positions constants already take, so no other declaration moves. *)

Definition json_expr_names_def:
  (json_expr_names (JE_Name id _ _ _) = [id]) ∧
  (json_expr_names (JE_Attribute e _ _ _ _ _ _) = json_expr_names e) ∧
  (json_expr_names (JE_Subscript e idx _) =
    json_expr_names e ++ json_expr_names idx) ∧
  (json_expr_names (JE_NamedExpr lhs rhs) =
    json_expr_names lhs ++ json_expr_names rhs) ∧
  (json_expr_names (JE_BinOp l _ r _) = json_expr_names l ++ json_expr_names r) ∧
  (json_expr_names (JE_Compare l _ r) = json_expr_names l ++ json_expr_names r) ∧
  (json_expr_names (JE_BoolOp _ es) = json_exprs_names es) ∧
  (json_expr_names (JE_UnaryOp _ e _) = json_expr_names e) ∧
  (json_expr_names (JE_IfExp test yes no _) =
    json_expr_names test ++ json_expr_names yes ++ json_expr_names no) ∧
  (json_expr_names (JE_Tuple es _) = json_exprs_names es) ∧
  (json_expr_names (JE_List es _) = json_exprs_names es) ∧
  (json_expr_names (JE_Call func args kws _ _) =
    json_expr_names func ++ json_exprs_names args ++ json_keywords_names kws) ∧
  (json_expr_names (JE_ExtCall _ _ _ _ target args kws) =
    json_expr_names target ++ json_exprs_names args ++ json_keywords_names kws) ∧
  (json_expr_names (JE_StaticCall _ _ _ _ target args kws) =
    json_expr_names target ++ json_exprs_names args ++ json_keywords_names kws) ∧
  (json_expr_names _ = []) ∧
  (json_exprs_names [] = []) ∧
  (json_exprs_names (e :: es) = json_expr_names e ++ json_exprs_names es) ∧
  (json_keywords_names [] = []) ∧
  (json_keywords_names (JKeyword _ e :: kws) =
    json_expr_names e ++ json_keywords_names kws)
End

Definition is_constant_decl_def:
  is_constant_decl (JTL_VariableDecl _ _ _ _ _ _ _ (SOME _) _) = T ∧
  is_constant_decl _ = F
End

Definition constant_decls_def:
  constant_decls [] = [] ∧
  constant_decls (t :: ts) =
    if is_constant_decl t then t :: constant_decls ts else constant_decls ts
End

Definition constant_decl_name_def:
  constant_decl_name (JTL_VariableDecl name _ _ _ _ _ _ _ _) = name ∧
  constant_decl_name _ = ""
End

Definition constant_decl_names_def:
  constant_decl_names [] = [] ∧
  constant_decl_names (t :: ts) = constant_decl_name t :: constant_decl_names ts
End

Definition constant_decl_deps_def:
  constant_decl_deps (JTL_VariableDecl _ _ _ _ _ _ _ (SOME init) _) =
    json_expr_names init ∧
  constant_decl_deps _ = []
End

(* Every name the initializer reads that is one of the module's constants
   has been emitted. *)
Definition names_ready_def:
  names_ready consts emitted [] = T ∧
  names_ready consts emitted ((n:string) :: ns) =
    ((¬MEM n consts ∨ MEM n emitted) ∧ names_ready consts emitted ns)
End

Definition ready_constants_def:
  ready_constants consts emitted [] = ([], []) ∧
  ready_constants consts emitted (t :: ts) =
    let (ready, waiting) = ready_constants consts emitted ts in
    if names_ready consts emitted (constant_decl_deps t)
    then (t :: ready, waiting) else (ready, t :: waiting)
End

(* Each round emits every constant whose references are emitted; a round
   that emits nothing (a cycle, which Vyper rejects) keeps source order. *)
Definition sort_constants_def:
  sort_constants 0 consts emitted pending = pending ∧
  sort_constants (SUC fuel) consts emitted pending =
    let (ready, waiting) = ready_constants consts emitted pending in
    if ready = [] then pending
    else ready ++ sort_constants fuel consts
           (emitted ++ constant_decl_names ready) waiting
End

Definition refill_constants_def:
  refill_constants [] cs = [] ∧
  refill_constants (t :: ts) cs =
    if is_constant_decl t then
      (case cs of
       | c :: cs' => c :: refill_constants ts cs'
       | [] => t :: refill_constants ts [])
    else t :: refill_constants ts cs
End

Definition order_module_constants_def:
  order_module_constants tops =
    let consts = constant_decls tops in
    refill_constants tops
      (sort_constants (LENGTH consts) (constant_decl_names consts) [] consts)
End

Definition translate_module_def:
  translate_module tenv nominal_index all_import_maps all_toplevel_types override_map
      constants origins (JModule main_src_id nr_default toplevels) =
    let expr_ctx = expr_with_origins (module_expr_ctx tenv all_import_maps main_src_id NONE toplevels
                     all_toplevel_types override_map constants) origins in
    let type_ctx = expr_type_ctx expr_ctx in
    filter_some
      (MAP (translate_toplevel nominal_index all_import_maps expr_ctx type_ctx nr_default)
        (order_module_constants toplevels))
End

Definition is_function_toplevel_def:
  is_function_toplevel (JTL_FunctionDef _ _ _ _ _ _ _ _) = T ∧
  is_function_toplevel _ = F
End

(* FunctionAnalyzer annotates every local declaration target it visits.
   Signatures are present even when pinned Vyper never analyzes the body. *)
Definition has_untyped_local_decl_def:
  has_untyped_local_decl [] = F ∧
  has_untyped_local_decl (JS_AnnAssign _ ty _ _ :: rest) =
    (ty = JT_None ∨ has_untyped_local_decl rest) ∧
  has_untyped_local_decl (JS_For _ ty _ _ body :: rest) =
    (ty = JT_None ∨ has_untyped_local_decl body ∨
     has_untyped_local_decl rest) ∧
  has_untyped_local_decl (JS_If _ body orelse :: rest) =
    (has_untyped_local_decl body ∨ has_untyped_local_decl orelse ∨
     has_untyped_local_decl rest) ∧
  has_untyped_local_decl (_ :: rest) = has_untyped_local_decl rest
Termination
  WF_REL_TAC `measure (list_size json_stmt_size)` >> simp[]
End

Definition skip_imported_toplevel_def:
  skip_imported_toplevel declaration_only stdlib_math top =
    ((declaration_only ∧ is_function_toplevel top) ∨
     (stdlib_math ∧
       case top of
       | JTL_FunctionDef _ decs _ _ _ _ _ body =>
           translate_visibility decs = Internal ∧ has_untyped_local_decl body
       | _ => F))
End

(* Imported interfaces contribute declarations and nominal identities, but their
   ellipsis-bodied function stubs are not executable module implementations.
   Both functions of math.vy, the pin's only executable builtin module, have
   local declarations. Match its path because builtin source IDs can be
   rewritten when a unit imports several builtins. *)
Definition translate_imported_module_def:
  translate_imported_module tenv nominal_index all_import_maps all_toplevel_types
      override_map constants origins main_src_id
      (JImportedModule src_id path _ nr_default body) =
    let nsid = source_id_to_module_id src_id in
    let expr_ctx = expr_with_origins (module_expr_ctx tenv all_import_maps main_src_id (SOME nsid) body
                     all_toplevel_types override_map constants) origins in
    let type_ctx = expr_type_ctx expr_ctx in
    let declaration_only = is_interface_path path in
    let stdlib_math = is_prefix (REVERSE "/vyper/builtins/stdlib/math.vy")
      (REVERSE ("/" ++ path)) in
    (SOME nsid, filter_some
      (MAP (λtop.
        if skip_imported_toplevel declaration_only stdlib_math top then NONE
        else translate_toplevel nominal_index all_import_maps expr_ctx type_ctx
          nr_default top) (order_module_constants body)))
End

Definition translate_imported_modules_def:
  translate_imported_modules tenv nominal_index all_import_maps all_toplevel_types
      override_map constants origins main_src_id [] = [] ∧
  translate_imported_modules tenv nominal_index all_import_maps all_toplevel_types
      override_map constants origins main_src_id (imp::imports) =
    translate_imported_module tenv nominal_index all_import_maps all_toplevel_types
      override_map constants origins main_src_id imp ::
    translate_imported_modules tenv nominal_index all_import_maps all_toplevel_types
      override_map constants origins main_src_id imports
End

(* ===== Annotate Storage Slots ===== *)

(* Look up a variable's slot from the storage layout.
   Keys are (module_alias_opt, var_name). For main module, alias = NONE. *)
Definition lookup_slot_def:
  lookup_slot (layout : json_storage_layout)
              (alias : string option) (name : string) =
    case ALOOKUP layout.storage (alias, name) of
      SOME info => SOME info.slot
    | NONE =>
        case ALOOKUP layout.transient (alias, name) of
          SOME info => SOME info.slot
        | NONE => NONE
End

(* Annotate a toplevel list with storage/transient slots from the layout.
   Only VariableDecl (Storage/Transient) and HashMapDecl get slots.
   Invariant: SOME slot <=> variable is Storage or Transient. *)
Definition annotate_slots_def:
  annotate_slots layout alias ([] : toplevel list) = ([] : toplevel list) ∧
  annotate_slots layout alias (VariableDecl vis mut name ty _ :: rest) =
    VariableDecl vis mut name ty (lookup_slot layout alias name) ::
    annotate_slots layout alias rest ∧
  annotate_slots layout alias (HashMapDecl vis is_trans name kt vt _ :: rest) =
    HashMapDecl vis is_trans name kt vt (lookup_slot layout alias name) ::
    annotate_slots layout alias rest ∧
  annotate_slots layout alias (top :: rest) =
    top :: annotate_slots layout alias rest
End

(* The compiler's storage layout nests a module's variables under the alias
   its initializing module gives it (`initializes:`), so a layout key names a
   module by its dotted alias path from the main module: `token.ownable` is
   the module `token` initializes as `ownable`.  An `initializes:` target is
   an alias chain (`initializes: token.ownable` initializes the module
   `token` imports as `ownable`), keyed by its last alias and resolved one
   alias at a time through each module's import map.  Modules are
   initialized at most once and imports are acyclic, so a path visits each
   imported module at most once. *)
Definition initialized_chain_def:
  initialized_chain (JE_Name name _ _ _) = SOME [name] ∧
  initialized_chain (JE_Attribute value attr _ _ _ _ _) =
    OPTION_MAP (λchain. chain ++ [attr]) (initialized_chain value) ∧
  initialized_chain _ = NONE
End

Definition initializes_target_def:
  initializes_target (JE_Subscript target _ _) = target ∧
  initializes_target target = target
End

Definition initialized_chains_def:
  initialized_chains [] = [] ∧
  initialized_chains (JTL_InitializesDecl target :: rest) =
    (case initialized_chain (initializes_target target) of
     | SOME alias => alias :: initialized_chains rest
     | NONE => initialized_chains rest) ∧
  initialized_chains (_ :: rest) = initialized_chains rest
End

Definition resolve_module_chain_def:
  resolve_module_chain all_import_maps import_map [] = NONE ∧
  resolve_module_chain all_import_maps import_map [alias] =
    ALOOKUP import_map alias ∧
  resolve_module_chain all_import_maps import_map (alias :: rest) =
    case ALOOKUP import_map alias of
    | NONE => NONE
    | SOME nsid =>
        resolve_module_chain all_import_maps
          (case ALOOKUP all_import_maps nsid of
           | SOME child_map => child_map
           | NONE => []) rest
End

Theorem resolve_module_chain_nonempty:
  resolve_module_chain all_import_maps import_map aliases = SOME nsid ==>
  aliases <> []
Proof
  Cases_on `aliases` >> simp[resolve_module_chain_def]
QED

Definition initialized_module_paths_def:
  initialized_module_paths 0 all_import_maps imports import_map body prefix =
    [] ∧
  initialized_module_paths (SUC fuel) all_import_maps imports import_map body
      prefix =
    FLAT (MAP (λchain.
      case resolve_module_chain all_import_maps import_map chain of
      | NONE => []
      | SOME nsid =>
          let path = prefix ++ LAST chain in
          (path, nsid) ::
          initialized_module_paths fuel all_import_maps imports
            (case ALOOKUP all_import_maps nsid of
             | SOME child_map => child_map
             | NONE => [])
            (find_module_body_nsid nsid imports) (path ++ "."))
      (initialized_chains body))
End

(* Every initialized module's alias path, then the main module's aliases.
   Vyper keys a layout by the initialized module's own alias
   (data_positions.py, generate_layout_export), so `initializes: lib1.lib2`
   gives key "lib2" even beside the main module's `import lib3 as lib2`. *)
Definition layout_import_map_def:
  layout_import_map all_import_maps imports import_map toplevels =
    initialized_module_paths (LENGTH imports + 1) all_import_maps imports
      import_map toplevels "" ++
    import_map
End

(* Translate annotated AST, returning:
   - sources: (source_id, toplevels) alist
   - exports: func_name -> source_id
   - import_map: alias or layout module path -> source_id (for storage layout
     key transformation)
   Returns NONE on invalid imports, exports, declarations, or overrides. *)
Definition initializable_decl_def:
  initializable_decl nr_default (JTL_VariableDecl _ _ _ _ _ _ _ value _) =
    IS_NONE value ∧
  initializable_decl nr_default (JTL_HashMapDecl _ _ _ _ _ _) = T ∧
  initializable_decl nr_default (JTL_FunctionDef name decs _ _ _ _ _ _) =
    (name = "__init__" ∨ MEM "abstract" decs ∨
     MEM "nonreentrant" (effective_decorators nr_default decs)) ∧
  initializable_decl nr_default (JTL_InitializesDecl _) = T ∧
  initializable_decl nr_default (JTL_UsesDecl _) = T ∧
  initializable_decl nr_default _ = F
End

Definition initializer_declarations_valid_def:
  initializer_declarations_valid all_import_maps imports import_map body =
    EVERY (λchain.
      case resolve_module_chain all_import_maps import_map chain of
      | NONE => F
      | SOME nsid =>
          EXISTS (λm. case m of JImportedModule sid _ _ nr body =>
            source_id_to_module_id sid = nsid ∧
            EXISTS (initializable_decl nr) body) imports)
      (initialized_chains body)
End

Definition translate_annotated_ast_canonical_def:
  translate_annotated_ast_canonical
      (JAnnotatedAST (JModule main_src_id nr_default toplevels) imports) =
    if ¬imports_topsorted [] imports then NONE else
    let main = JModule main_src_id nr_default toplevels in
    let import_indexes = build_import_compact_indexes imports in
    let all_import_maps = build_import_maps_from_indexes import_indexes in
    let all_inline_maps = build_inline_maps_from_indexes import_indexes in
    let main_index = module_compact_index 0 F toplevels in
    let import_map = compact_index_import_map main_index in
    case build_exports_map_from_indexes all_import_maps all_inline_maps [] import_indexes of
    | NONE => NONE
    | SOME exports_map =>
    case extract_exports_with_indexes all_import_maps all_inline_maps exports_map main_index of
    | NONE => NONE
    | SOME exports =>
    let nominal_index = build_nominal_index toplevels imports in
    let override_map = build_override_map toplevels imports in
    let (tenv,origins) = folding_inputs nominal_index all_import_maps main_src_id
      toplevels imports in
    let constants = scalar_origin_constants origins in
    if ¬all_decl_types_valid tenv nominal_index all_import_maps constants origins main_src_id
        toplevels imports ∨
       ¬abstract_overrides_valid toplevels imports override_map ∨
       ¬module_override_declarations_valid toplevels ∨
       ¬imported_override_declarations_valid imports ∨
       ¬initializer_declarations_valid all_import_maps imports import_map toplevels ∨
       ¬EVERY (λm. case m of JImportedModule sid _ _ _ body =>
         case ALOOKUP all_import_maps (source_id_to_module_id sid) of
         | NONE => NULL (initialized_chains body)
         | SOME imap => initializer_declarations_valid all_import_maps imports imap body)
         imports
    then NONE else
    let all_toplevel_types = build_all_toplevel_types tenv nominal_index
      all_import_maps constants origins main_src_id toplevels imports in
    let sources =
      (NONE, translate_module tenv nominal_index all_import_maps all_toplevel_types
        override_map constants origins main) ::
      translate_imported_modules tenv nominal_index all_import_maps
        all_toplevel_types override_map constants origins main_src_id imports in
    SOME (sources, exports,
          layout_import_map all_import_maps imports import_map toplevels)
End

Definition translate_annotated_ast_def:
  translate_annotated_ast ast =
    translate_annotated_ast_canonical
      (resolve_nominal_sources (canonicalize_annotated_ast_imports ast))
End

(* Annotate all sources with storage slots from json_storage_layout.
   Main module (NONE key) uses alias = NONE.
   Imported modules use their alias from import_map (reversed). *)
Definition annotate_sources_slots_def:
  annotate_sources_slots layout [] = [] ∧
  annotate_sources_slots layout ((src_id, tops) :: rest) =
    (* For main module src_id = NONE, alias = NONE.
       For imported modules, alias matching is by variable name
       (the layout keys use the original alias, not source_id). *)
    (src_id, annotate_slots layout NONE tops) ::
    annotate_sources_slots layout rest
End

(* Annotate one module's toplevels from layouts keyed by (source id, name):
   a storage or transient variable gets its slot, an immutable its offset in
   the immutable section (code_layout). *)
Definition annotate_slots_mods_def:
  annotate_slots_mods slots imms src ([] : toplevel list) = ([] : toplevel list) ∧
  annotate_slots_mods slots imms src (VariableDecl vis mut name ty _ :: rest) =
    VariableDecl vis mut name ty
      (if mut = Immutable then ALOOKUP imms (src, name)
       else ALOOKUP slots (src, name)) ::
    annotate_slots_mods slots imms src rest ∧
  annotate_slots_mods slots imms src
      (HashMapDecl vis is_trans name kt vt _ :: rest) =
    HashMapDecl vis is_trans name kt vt (ALOOKUP slots (src, name)) ::
    annotate_slots_mods slots imms src rest ∧
  annotate_slots_mods slots imms src (top :: rest) =
    top :: annotate_slots_mods slots imms src rest
End

(* Annotate every module of a linked unit.  The layout nests an initialized
   module's entries under its alias path; layout_import_map (from
   translate_annotated_ast) maps that path to the module's source id.  A
   module only `uses:`-ed has no entries, so its variables get none. *)
Definition annotate_sources_slots_mods_def:
  annotate_sources_slots_mods (layout : json_storage_layout) lmap sources =
    let (st, tr) = extract_storage_layout lmap layout in
    let imms = transform_storage_layout lmap
                 (MAP (λ(key, info). (key, info.offset)) layout.code) in
    MAP (λ(src, tops). (src, annotate_slots_mods (st ++ tr) imms src tops))
      sources
End
