(*
 * Initial-context consistency for checked contracts.
 *
 * This theory turns the static maps produced by check_contract into the
 * env/context consistency facts and transfer helpers needed by checked function
 * body soundness.
 *)

Theory vyperTypeContractContext
Ancestors
  list rich_list arithmetic finite_map alist option pair
  vyperAST vyperValue vyperMisc vyperContext vyperState vyperInterpreter
  vyperTypeSystem vyperTypeContract vyperTypeInvariants vyperTypeValues vyperTypeBindArguments
  vyperTypeStmtSoundness vyperTypeInitialState vyperPureExpr vyperEvalPreservesScopes vyperEvalExprPreservesScopesDom
  vyperEvalPreservesImmutablesDom vyperScopePreservation vyperStatePreservation
  vyperLookupStorage vyperTypeContractStaticMaps
Libs
  wordsLib

val _ = Parse.hide "body";

(* ===== Env-context bridge for initial contexts ===== *)

Theorem check_contract_env_context_consistent_initial_NONE:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr ==>
  env_context_consistent (artifact_env art mods NONE)
    (initial_evaluation_context sources layouts tx NONE)
Proof
  rw[env_context_consistent_def, artifact_env_def]
  >- simp[get_tenv_def, initial_evaluation_context_def]
  >- simp[current_module_def, initial_evaluation_context_def]
  >- (irule check_contract_fn_sigs_consistent_initial >> simp[])
  >- (irule check_contract_fn_sigs_live_initial >> metis_tac[])
  >- (irule check_contract_fn_sigs_declared_complete_initial >> simp[])
  >- (irule check_contract_toplevel_vtypes_complete_initial >> simp[])
  >- (irule check_contract_bare_globals_complete_initial >> simp[])
  >- (irule check_contract_bare_global_assignable_complete_initial >> simp[])
  >- (irule check_contract_flag_members_complete_initial >> simp[])
  >- (dxrule check_contract_bare_globals_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`,`src`,`id`,`ty`] mp_tac) >>
      simp[get_module_code_def, initial_evaluation_context_def])
  >- (dxrule check_contract_bare_global_assignable_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`,`src`,`id`,`ty`] mp_tac) >>
      simp[get_module_code_def, initial_evaluation_context_def])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_def, lookup_var_slot_from_layout_def,
           get_tenv_def, initial_evaluation_context_def] >> strip_tac >> metis_tac[])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_def, lookup_var_slot_from_layout_def,
           get_tenv_def, initial_evaluation_context_def] >> strip_tac >> metis_tac[])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_def, lookup_var_slot_from_layout_def,
           get_tenv_def, initial_evaluation_context_def] >> strip_tac >> metis_tac[])
  >- (dxrule check_contract_flag_members_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src`,`fid`,`ls`] mp_tac) >>
      simp[get_module_code_def, get_tenv_def, initial_evaluation_context_def])
QED

Theorem fn_sigs_consistent_stk[local]:
  !sigs cx stk.
    fn_sigs_consistent sigs (cx with stk := stk) <=> fn_sigs_consistent sigs cx
Proof
  simp[fn_sigs_consistent_def, get_module_code_stk]
QED

Theorem fn_sigs_declared_complete_stk[local]:
  !sigs cx stk.
    fn_sigs_declared_complete sigs (cx with stk := stk) <=>
    fn_sigs_declared_complete sigs cx
Proof
  simp[fn_sigs_declared_complete_def, get_module_code_stk]
QED

Theorem toplevel_vtypes_complete_stk[local]:
  !m cx stk.
    toplevel_vtypes_complete m (cx with stk := stk) <=>
    toplevel_vtypes_complete m cx
Proof
  simp[toplevel_vtypes_complete_def, get_module_code_stk]
QED

Theorem bare_globals_complete_stk[local]:
  !m cx stk.
    bare_globals_complete m (cx with stk := stk) <=> bare_globals_complete m cx
Proof
  simp[bare_globals_complete_def, get_module_code_stk]
QED

Theorem bare_global_assignable_complete_stk[local]:
  !m cx stk.
    bare_global_assignable_complete m (cx with stk := stk) <=>
    bare_global_assignable_complete m cx
Proof
  simp[bare_global_assignable_complete_def, get_module_code_stk]
QED

Theorem flag_members_complete_stk[local]:
  !m cx stk.
    flag_members_complete m (cx with stk := stk) <=> flag_members_complete m cx
Proof
  simp[flag_members_complete_def, get_module_code_stk]
QED

Theorem check_contract_env_context_consistent_initial_src:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr ==>
  env_context_consistent (artifact_env art mods src)
    (initial_evaluation_context sources layouts tx src)
Proof
  rw[env_context_consistent_def, artifact_env_def]
  >- simp[get_tenv_def, initial_evaluation_context_def]
  >- simp[current_module_def, initial_evaluation_context_def]
  >- (irule check_contract_fn_sigs_consistent_initial >> simp[])
  >- (irule check_contract_fn_sigs_live_initial >> metis_tac[])
  >- (irule check_contract_fn_sigs_declared_complete_initial >> simp[])
  >- (irule check_contract_toplevel_vtypes_complete_initial >> simp[])
  >- (irule check_contract_bare_globals_complete_initial >> simp[])
  >- (irule check_contract_bare_global_assignable_complete_initial >> simp[])
  >- (irule check_contract_flag_members_complete_initial >> simp[])
  >- (dxrule check_contract_bare_globals_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src'`,`id`,`ty`] mp_tac) >>
      simp[get_module_code_def, initial_evaluation_context_def])
  >- (dxrule check_contract_bare_global_assignable_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src'`,`id`,`ty`] mp_tac) >>
      simp[get_module_code_def, initial_evaluation_context_def])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_def, initial_evaluation_context_def,
           lookup_var_slot_from_layout_def, get_tenv_def] >>
      strip_tac >> metis_tac[])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_tenv_def, initial_evaluation_context_def,
           get_module_code_def, lookup_var_slot_from_layout_def] >>
      strip_tac >> metis_tac[])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_def, initial_evaluation_context_def,
           lookup_var_slot_from_layout_def] >>
      strip_tac >> metis_tac[])
  >- (dxrule check_contract_flag_members_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src'`,`fid`,`ls`] mp_tac) >>
      simp[get_tenv_def, initial_evaluation_context_def, get_module_code_def])
QED

Theorem check_contract_env_context_consistent_initial_with_current_src:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr ==>
  env_context_consistent (artifact_env art mods src)
    ((initial_evaluation_context sources layouts tx src) with stk := [(src, fn)])
Proof
  rw[env_context_consistent_def, artifact_env_def]
  >- simp[get_tenv_stk, get_tenv_def, initial_evaluation_context_def]
  >- simp[current_module_def]
  >- (simp[fn_sigs_consistent_stk] >>
      irule check_contract_fn_sigs_consistent_initial >> simp[])
  >- (simp[] >> irule check_contract_fn_sigs_live_initial >> metis_tac[])
  >- (simp[fn_sigs_declared_complete_stk] >>
      irule check_contract_fn_sigs_declared_complete_initial >> simp[])
  >- (simp[toplevel_vtypes_complete_stk] >>
      irule check_contract_toplevel_vtypes_complete_initial >> simp[])
  >- (simp[bare_globals_complete_stk] >>
      irule check_contract_bare_globals_complete_initial >> simp[])
  >- (simp[bare_global_assignable_complete_stk] >>
      irule check_contract_bare_global_assignable_complete_initial >> simp[])
  >- (simp[flag_members_complete_stk] >>
      irule check_contract_flag_members_complete_initial >> simp[])
  >- (dxrule check_contract_bare_globals_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src'`,`id`,`ty`] mp_tac) >>
      simp[get_module_code_stk, get_module_code_def, initial_evaluation_context_def])
  >- (dxrule check_contract_bare_global_assignable_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src'`,`id`,`ty`] mp_tac) >>
      simp[get_module_code_stk, get_module_code_def, initial_evaluation_context_def])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_stk, get_module_code_def, initial_evaluation_context_def,
           lookup_var_slot_from_layout_stk, lookup_var_slot_from_layout_def,
           get_tenv_stk, get_tenv_def] >> strip_tac >> metis_tac[])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_tenv_stk, get_tenv_def, initial_evaluation_context_def,
           get_module_code_stk, get_module_code_def,
           lookup_var_slot_from_layout_stk, lookup_var_slot_from_layout_def] >>
      strip_tac >> metis_tac[])
  >- (dxrule check_contract_toplevel_vtypes_consistent_initial >>
      simp[] >> disch_then (qspecl_then [`tx`,`sources`] mp_tac) >>
      simp[get_module_code_stk, get_module_code_def, initial_evaluation_context_def,
           lookup_var_slot_from_layout_stk, lookup_var_slot_from_layout_def] >>
      strip_tac >> metis_tac[])
  >- (dxrule check_contract_flag_members_consistent_initial >>
      simp[] >> strip_tac >>
      first_x_assum (qspecl_then [`tx`,`sources`,`src'`,`fid`,`ls`] mp_tac) >>
      simp[get_tenv_stk, get_tenv_def, initial_evaluation_context_def,
           get_module_code_stk, get_module_code_def])
QED

(* ===== Static-map transfer helpers ===== *)

Theorem var_allocated_slot_VariableDecl:
  contract_namespaces_ok F mods /\ ALOOKUP mods (src : num option) = SOME ts /\
  MEM (VariableDecl vis mut id ty init) ts /\
  var_allocated layouts addr mods (src,id) ==>
  (mut = Storage ==> IS_SOME (lookup_var_slot_in_layouts layouts addr F src id)) /\
  (mut = Transient ==> IS_SOME (lookup_var_slot_in_layouts layouts addr T src id))
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) ts))` by
    metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys, ALOOKUP_MEM] >>
  rw[] >>
  imp_res_tac find_var_decl_by_name_SOME_storage_var_Storage >>
  imp_res_tac find_var_decl_by_name_SOME_storage_var_Transient >>
  gvs[var_allocated_def]
QED

Theorem var_allocated_slot_HashMapDecl:
  contract_namespaces_ok F mods /\ ALOOKUP mods (src : num option) = SOME ts /\
  MEM (HashMapDecl vis is_transient id kt vt init) ts /\
  var_allocated layouts addr mods (src,id) ==>
  IS_SOME (lookup_var_slot_in_layouts layouts addr is_transient src id)
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) ts))` by
    metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys, ALOOKUP_MEM] >>
  drule_all find_var_decl_by_name_SOME_hashmap >> strip_tac >>
  gvs[var_allocated_def]
QED

Theorem check_contract_toplevel_body_MEM[local]:
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  MEM tl ts ==>
  check_toplevel_body in_deploy layouts addr mods
    (live_functions layouts addr mods) art src tl
Proof
  rw[check_contract_def] >> gvs[EVERY_MEM] >>
  `MEM (src,ts) mods` by metis_tac[ALOOKUP_MEM] >>
  first_x_assum drule >>
  simp[check_module_def, EVERY_MEM]
QED

Theorem module_allocated_function_live:
  ALOOKUP mods src = SOME ts /\ module_allocated layouts addr src ts ==>
  function_live layouts addr mods live (src,fn)
Proof
  simp[function_live_def]
QED

Theorem check_contract_public_variable_lock_slot:
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  module_allocated layouts addr src ts /\
  MEM (VariableDecl (Public nr) mut fn ty slot) ts /\ nr ==>
  lookup_nonreentrant_slot layouts addr = SOME 0
Proof
  strip_tac >>
  drule_all check_contract_toplevel_body_MEM >>
  simp[check_toplevel_body_def] >>
  metis_tac[module_allocated_function_live]
QED

Theorem check_contract_public_hashmap_lock_slot:
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  module_allocated layouts addr src ts /\
  MEM (HashMapDecl (Public nr) tr fn kt vt slot) ts /\ nr ==>
  lookup_nonreentrant_slot layouts addr = SOME 0
Proof
  strip_tac >>
  drule_all check_contract_toplevel_body_MEM >>
  simp[check_toplevel_body_def] >>
  metis_tac[module_allocated_function_live]
QED

Theorem check_contract_main_module_allocated:
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods NONE = SOME ts ==>
  module_allocated layouts addr NONE ts
Proof
  rw[check_contract_def, main_module_allocated_def] >> gvs[]
QED

Theorem check_contract_function_body_MEM:
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  MEM (FunctionDecl vis mut nr raw fn args dflts ret body) ts /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,fn) /\
  check_function_body_in_mode in_deploy vis ==>
  check_function_body layouts addr mods art src vis mut nr args dflts ret body
Proof
  rw[] >>
  drule_all check_contract_toplevel_body_MEM >>
  simp[check_toplevel_body_def]
QED

(* An entry point of an allocated module: the main module, or a module whose
   functions are exported. *)
Theorem check_contract_runtime_function_body_MEM:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  module_allocated layouts addr src ts /\
  MEM (FunctionDecl vis mut nr raw fn args dflts ret body) ts /\
  vis <> Deploy ==>
  check_function_body layouts addr mods art src vis mut nr args dflts ret body
Proof
  metis_tac[check_contract_function_body_MEM, module_allocated_function_live,
            check_function_body_in_mode_def]
QED

Theorem check_contract_live_deploy_function_body_MEM:
  check_contract T layouts addr mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  MEM (FunctionDecl vis mut nr raw fn args dflts ret body) ts /\
  function_live layouts addr mods (live_functions layouts addr mods) (src,fn) ==>
  check_function_body layouts addr mods art src vis mut nr args dflts ret body
Proof
  metis_tac[check_contract_function_body_MEM, check_function_body_in_mode_def]
QED

Theorem check_contract_deploy_function_body_MEM:
  check_contract T layouts addr mods = SOME art /\
  ALOOKUP mods NONE = SOME ts /\
  MEM (FunctionDecl vis mut nr raw fn args dflts ret body) ts ==>
  check_function_body layouts addr mods art NONE vis mut nr args dflts ret body
Proof
  metis_tac[check_contract_function_body_MEM, module_allocated_function_live,
            check_contract_main_module_allocated, check_function_body_in_mode_def]
QED

Theorem FOLDL_extend_local_args_not_mem[local]:
  !args (base : typing_env) n.
    ~MEM n (MAP FST args) ==>
    FLOOKUP (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).var_types n =
      FLOOKUP base.var_types n /\
    FLOOKUP (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).var_assignable n =
      FLOOKUP base.var_assignable n
Proof
  Induct >- rw[] >>
  gen_tac >> PairCases_on `h` >> rw[extend_local_def] >>
  qpat_x_assum `!base n. _` (qspecl_then [`extend_local base' (h0) h1 asg`,`n`] mp_tac) >>
  simp[extend_local_def, FLOOKUP_UPDATE]
QED

Theorem FOLDL_extend_local_args_formal_lookup:
  !args (base : typing_env) id typ.
    ALL_DISTINCT (MAP FST args) /\
    MEM (id,typ) args ==>
    FLOOKUP (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).var_types
      (id) = SOME typ /\
    FLOOKUP (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).var_assignable
      (id) = SOME asg
Proof
  Induct >- rw[] >>
  gen_tac >> PairCases_on `h` >> rw[] >> gvs[extend_local_def, FLOOKUP_UPDATE] >-
    (qspecl_then [`args`,`extend_local base' (h0) h1 asg`,`h0`]
       mp_tac FOLDL_extend_local_args_not_mem >>
     simp[extend_local_def, FLOOKUP_UPDATE] >>
     strip_tac >> gvs[]) >-
    (qspecl_then [`args`,`extend_local base' (h0) h1 asg`,`h0`]
       mp_tac FOLDL_extend_local_args_not_mem >>
     simp[extend_local_def, FLOOKUP_UPDATE] >>
     strip_tac >> gvs[]) >>
  qpat_x_assum `!base id typ. _`
    (qspecl_then [`extend_local base' (h0) h1 asg`,`id`,`typ`] mp_tac) >>
  simp[extend_local_def]
QED

Theorem FOLDL_extend_local_args_var_types_range:
  !args (base : typing_env) n ty.
    ALL_DISTINCT (MAP FST args) /\
    FLOOKUP (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).var_types n = SOME ty ==>
    FLOOKUP base.var_types n = SOME ty \/
    ?id. MEM (id,ty) args /\ n = id
Proof
  Induct >- rw[] >>
  gen_tac >> PairCases_on `h` >> rw[] >> gvs[extend_local_def] >>
  last_x_assum drule >>
  simp[extend_local_def, FLOOKUP_UPDATE] >>
  strip_tac >> gvs[] >>
  Cases_on `h0 = n` >> gvs[] >>
  metis_tac[]
QED

Theorem FOLDL_extend_local_args_var_assignable_range:
  !args (base : typing_env) n b.
    ALL_DISTINCT (MAP FST args) /\
    FLOOKUP (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).var_assignable n = SOME b ==>
    FLOOKUP base.var_assignable n = SOME b \/
    ?id typ. MEM (id,typ) args /\ n = id /\ b = asg
Proof
  Induct >- rw[] >>
  gen_tac >> PairCases_on `h` >> rw[] >> gvs[extend_local_def] >>
  last_x_assum drule >>
  simp[extend_local_def, FLOOKUP_UPDATE] >>
  strip_tac >> gvs[] >>
  Cases_on `h0 = n` >> gvs[] >>
  metis_tac[]
QED

Theorem FOLDL_extend_local_args_static:
  !args (base : typing_env).
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).current_src = base.current_src /\
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).bare_globals = base.bare_globals /\
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).bare_global_assignable = base.bare_global_assignable /\
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).toplevel_vtypes = base.toplevel_vtypes /\
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).type_defs = base.type_defs /\
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).fn_sigs = base.fn_sigs /\
    (FOLDL (\env (id,ty). extend_local env (id) ty asg) base args).flag_members = base.flag_members /\
    (FOLDL (\env (id,ty). extend_local env id ty asg) base args).event_fields = base.event_fields
Proof
  Induct >> simp[] >>
  gen_tac >> PairCases_on `h` >>
  simp[extend_local_def]
QED

Theorem artifact_fn_sigs_lookup_transfer_initial:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr /\
  fn_sigs_declared_complete fn_sigs
    (initial_evaluation_context sources layouts tx src) /\
  FLOOKUP (function_entry_env art mods entry_src vis args).fn_sigs k = SOME sig ==>
  FLOOKUP fn_sigs k = SOME sig
Proof
  PairCases_on `k` >> strip_tac >>
  `~(initial_evaluation_context sources layouts tx src).in_deploy` by
    simp[initial_evaluation_context_def] >>
  drule fn_sigs_declared_complete_nondeploy >> strip_tac >>
  `fn_sigs_complete fn_sigs
     (initial_evaluation_context sources layouts tx src)` by metis_tac[] >>
  gvs[function_entry_env_def, artifact_env_def, check_contract_def,
      FOLDL_extend_local_args_static, FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_sound >> rw[] >>
  Cases_on `sig` >>
  gvs[fn_sigs_complete_def, get_module_code_def, initial_evaluation_context_def,
      context_function_live_def] >>
  first_x_assum drule_all >> simp[fn_sig_component_equality]
QED

Theorem artifact_fn_sigs_lookup_transfer_mode:
  check_contract in_deploy layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr /\
  fn_sigs_declared_complete fn_sigs
    (initial_evaluation_context sources layouts tx src with in_deploy := in_deploy) /\
  FLOOKUP (function_entry_env art mods entry_src vis args).fn_sigs k = SOME sig ==>
  FLOOKUP fn_sigs k = SOME sig
Proof
  PairCases_on `k` >> strip_tac >>
  gvs[function_entry_env_def, artifact_env_def, check_contract_def,
      FOLDL_extend_local_args_static, FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_declared_sound >>
  strip_tac >> Cases_on `sig` >>
  gvs[fn_sigs_declared_complete_def, get_module_code_def,
      initial_evaluation_context_def, context_function_live_def] >>
  Cases_on `in_deploy` >> Cases_on `vis` >>
  gvs[include_fn_sig_def] >>
  first_assum (qspecl_then [`k0`, `k1`, `ts`] mp_tac) >>
  simp[fn_sig_component_equality] >> strip_tac
  >- (last_assum (qspecl_then [`Internal`, `raw`] mp_tac) >>
      simp[fn_sig_component_equality])
  >- (last_assum (qspecl_then [`Deploy`, `raw`] mp_tac) >>
      simp[fn_sig_component_equality])
  >- (last_assum (qspec_then `raw` mp_tac) >>
      simp[fn_sig_component_equality])
QED

Theorem artifact_bare_globals_lookup_transfer_initial:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr /\
  bare_globals_complete bare_globals (initial_evaluation_context sources layouts tx src) /\
  FLOOKUP (function_entry_env art mods entry_src vis args).bare_globals k = SOME ty ==>
  FLOOKUP bare_globals k = SOME ty
Proof
  PairCases_on `k` >>
  rw[function_entry_env_def, artifact_env_def, check_contract_def, FOLDL_extend_local_args_static] >> gvs[] >>
  drule_all build_contract_type_artifact_bare_globals_sound >> rw[] >>
  gvs[bare_globals_complete_def, get_module_code_def, initial_evaluation_context_def] >>
  metis_tac[]
QED

Theorem artifact_bare_global_assignable_lookup_transfer_initial:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr /\
  FLOOKUP (function_entry_env art mods entry_src vis args).bare_global_assignable k = SOME ty ==>
  FLOOKUP bare_global_assignable k = SOME ty
Proof
  rw[function_entry_env_def, artifact_env_def, FOLDL_extend_local_args_static] >>
  drule check_contract_runtime_assignable >> strip_tac >> gvs[]
QED

Theorem artifact_bare_global_assignable_lookup_transfer_deploy:
  check_contract T layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\ tx.target = addr /\
  bare_global_assignable_complete m
    (initial_evaluation_context sources layouts tx src with in_deploy := T) /\
  FLOOKUP art.cta_bare_global_assignable k = SOME ty ==>
  FLOOKUP m k = SOME ty
Proof
  PairCases_on `k` >> strip_tac >>
  drule check_contract_artifact_fields >> strip_tac >>
  gvs[] >>
  drule_all build_contract_type_artifact_bare_global_assignable_sound >>
  strip_tac >>
  gvs[bare_global_assignable_complete_def, get_module_code_def,
      initial_evaluation_context_def] >>
  metis_tac[]
QED

Theorem is_immutable_decl_MEM_Immutable_exists:
  !n ts. is_immutable_decl n ts ==>
  ?vis ty init. MEM (VariableDecl vis Immutable n ty init) ts
Proof
  Induct_on `ts` >> rw[is_immutable_decl_def] >>
  Cases_on `h` >> gvs[is_immutable_decl_def] >>
  Cases_on `v0` >> gvs[is_immutable_decl_def] >>
  metis_tac[]
QED

Theorem artifact_bare_global_assignable_NONE_transfer_deploy:
  check_contract T layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\ tx.target = addr /\
  (!s id ty. FLOOKUP m (s,id) = SOME ty ==>
    ?ts. get_module_code
      (initial_evaluation_context sources layouts tx src with in_deploy := T) s = SOME ts /\
      is_immutable_decl id ts) /\
  FLOOKUP art.cta_bare_global_assignable k = NONE ==>
  FLOOKUP m k = NONE
Proof
  PairCases_on `k` >> strip_tac >>
  drule_all check_contract_bare_global_assignable_complete_deploy >>
  disch_then (qspec_then `src` assume_tac) >>
  Cases_on `FLOOKUP m (k0,k1)` >- simp[] >>
  first_x_assum drule >> strip_tac >>
  drule is_immutable_decl_MEM_Immutable_exists >> strip_tac >>
  gvs[bare_global_assignable_complete_def] >>
  metis_tac[optionTheory.NOT_SOME_NONE]
QED

Theorem artifact_toplevel_vtypes_lookup_transfer_context:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  toplevel_vtypes_complete toplevel_vtypes cx /\
  FLOOKUP (function_entry_env art mods entry_src vis args).toplevel_vtypes k = SOME vt ==>
  FLOOKUP toplevel_vtypes k = SOME vt
Proof
  PairCases_on `k` >>
  rw[function_entry_env_def, artifact_env_def, FOLDL_extend_local_args_static] >>
  qpat_assum `check_contract cx.in_deploy _ _ _ = _`
    (strip_assume_tac o MATCH_MP check_contract_nonsig_maps) >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_toplevel_vtypes_sound >> rw[] >>
  gvs[toplevel_vtypes_complete_def, lookup_var_slot_from_layout_def, lookup_var_slot_in_layouts_def] >>
  gvs[get_module_code_def] >>
  metis_tac[REWRITE_RULE [lookup_var_slot_in_layouts_def] var_allocated_slot_VariableDecl,
            REWRITE_RULE [lookup_var_slot_in_layouts_def] var_allocated_slot_HashMapDecl]
QED

Theorem artifact_toplevel_vtypes_lookup_transfer_initial:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr /\
  toplevel_vtypes_complete toplevel_vtypes (initial_evaluation_context sources layouts tx src) /\
  FLOOKUP (function_entry_env art mods entry_src vis args).toplevel_vtypes k = SOME vt ==>
  FLOOKUP toplevel_vtypes k = SOME vt
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`cx` |-> `initial_evaluation_context sources layouts tx src`]
    artifact_toplevel_vtypes_lookup_transfer_context) >>
  simp[initial_evaluation_context_def] >>
  fs[initial_evaluation_context_def]
QED

Theorem check_contract_namespaces_ok:
  check_contract in_deploy layouts addr mods = SOME art ==>
  contract_namespaces_ok in_deploy mods
Proof
  metis_tac[check_contract_artifact_fields]
QED

Theorem module_allocated_VariableDecl_slots:
  module_allocated layouts addr src ts /\
  MEM (VariableDecl vis mut id ty init) ts ==>
  (mut = Storage ==> IS_SOME (lookup_var_slot_in_layouts layouts addr F src id)) /\
  (mut = Transient ==> IS_SOME (lookup_var_slot_in_layouts layouts addr T src id))
Proof
  rw[module_allocated_def, EVERY_MEM] >> first_x_assum drule >>
  simp[toplevel_allocated_def]
QED

Theorem module_allocated_HashMapDecl_slot:
  module_allocated layouts addr src ts /\
  MEM (HashMapDecl vis is_transient id kt vt init) ts ==>
  IS_SOME (lookup_var_slot_in_layouts layouts addr is_transient src id)
Proof
  rw[module_allocated_def, EVERY_MEM] >> first_x_assum drule >>
  simp[toplevel_allocated_def]
QED

Theorem check_contract_toplevel_vtype_VariableDecl:
  check_contract F (layouts:(address # (storage_layout # storage_layout)) list)
    (addr:address) mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  MEM (VariableDecl vis mut id ty init) ts /\
  (mut = Storage ==> IS_SOME (lookup_var_slot_in_layouts layouts addr F src id)) /\
  (mut = Transient ==> IS_SOME (lookup_var_slot_in_layouts layouts addr T src id)) ==>
  FLOOKUP art.cta_toplevel_vtypes (src,id) = SOME (Type ty)
Proof
  strip_tac >>
  `toplevel_vtypes_complete art.cta_toplevel_vtypes
     (initial_evaluation_context [(addr,mods)] layouts
       (empty_call_txn with target := addr) src)` by
    (irule check_contract_toplevel_vtypes_complete_initial >> simp[]) >>
  gvs[toplevel_vtypes_complete_def, lookup_var_slot_from_layout_initial] >>
  qpat_x_assum `!src ts vis mut id ty init. _`
    (qspecl_then [`src`,`ts`,`vis`,`mut`,`id`,`ty`,`init`] irule) >>
  simp[get_module_code_def, initial_evaluation_context_def] >>
  metis_tac[]
QED

Theorem check_contract_toplevel_vtype_HashMapDecl:
  check_contract F (layouts:(address # (storage_layout # storage_layout)) list)
    (addr:address) mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  MEM (HashMapDecl vis is_transient id kt vt init) ts /\
  IS_SOME (lookup_var_slot_in_layouts layouts addr is_transient src id) ==>
  FLOOKUP art.cta_toplevel_vtypes (src,id) = SOME (HashMapT kt vt)
Proof
  strip_tac >>
  `toplevel_vtypes_complete art.cta_toplevel_vtypes
     (initial_evaluation_context [(addr,mods)] layouts
       (empty_call_txn with target := addr) src)` by
    (irule check_contract_toplevel_vtypes_complete_initial >> simp[]) >>
  gvs[toplevel_vtypes_complete_def, lookup_var_slot_from_layout_initial] >>
  qpat_x_assum `!src ts vis is_transient id kt vt init. _`
    (qspecl_then [`src`,`ts`,`vis`,`is_transient`,`id`,`kt`,`vt`,`init`] irule) >>
  simp[get_module_code_def, initial_evaluation_context_def] >>
  metis_tac[]
QED

Theorem check_contract_toplevel_vtype_bare_decl:
  check_contract F (layouts:(address # (storage_layout # storage_layout)) list)
    (addr:address) mods = SOME art /\
  ALOOKUP mods src = SOME ts /\
  MEM (VariableDecl vis mut id ty init) ts /\
  (mut = Immutable \/ ?e gb. mut = Constant e gb) ==>
  FLOOKUP art.cta_toplevel_vtypes (src,id) = SOME (Type ty)
Proof
  rw[] >>
  drule check_contract_toplevel_vtype_VariableDecl >>
  disch_then drule >> disch_then drule >> simp[]
QED

Theorem check_contract_bare_global_toplevel_vtype:
  check_contract F (layouts:(address # (storage_layout # storage_layout)) list)
    (addr:address) mods = SOME art /\
  FLOOKUP art.cta_bare_globals k = SOME ty ==>
  FLOOKUP art.cta_toplevel_vtypes k = SOME (Type ty)
Proof
  PairCases_on `k` >> strip_tac >>
  drule check_contract_artifact_fields >> strip_tac >>
  `FLOOKUP (build_contract_type_artifact F mods).cta_bare_globals (k0,k1) =
     SOME ty` by metis_tac[] >>
  drule_all build_contract_type_artifact_bare_globals_sound >> strip_tac >>
  gvs[] >>
  drule check_contract_toplevel_vtype_bare_decl >>
  disch_then drule >> disch_then drule >> simp[]
QED

(* Outside deployment no global is assignable. *)
Theorem artifact_bare_global_assignable_NONE_transfer_initial:
  bare_global_assignable_complete bare_global_assignable
    (initial_evaluation_context sources layouts tx cx_src) ==>
  FLOOKUP bare_global_assignable (src,id) = NONE
Proof
  simp[bare_global_assignable_complete_def, initial_evaluation_context_def]
QED

Theorem artifact_flag_members_lookup_transfer_context:
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP cx.sources cx.txn.target = SOME mods /\
  flag_members_complete flag_members cx /\
  FLOOKUP (function_entry_env art mods entry_src vis args).flag_members k = SOME members ==>
  FLOOKUP flag_members k = SOME members
Proof
  PairCases_on `k` >>
  rw[function_entry_env_def, artifact_env_def, FOLDL_extend_local_args_static] >>
  qpat_assum `check_contract cx.in_deploy _ _ _ = _`
    (strip_assume_tac o MATCH_MP check_contract_nonsig_maps) >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  gvs[] >>
  drule_all build_contract_type_artifact_flag_members_sound >> rw[] >>
  gvs[flag_members_complete_def, get_module_code_def] >>
  metis_tac[lookup_flag_MEM_FlagDecl, contract_namespaces_ok_module_flag_member_keys, ALOOKUP_MEM]
QED

Theorem artifact_flag_members_lookup_transfer_initial:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\
  tx.target = addr /\
  flag_members_complete flag_members (initial_evaluation_context sources layouts tx src) /\
  FLOOKUP (function_entry_env art mods entry_src vis args).flag_members k = SOME members ==>
  FLOOKUP flag_members k = SOME members
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`cx` |-> `initial_evaluation_context sources layouts tx src`]
    artifact_flag_members_lookup_transfer_context) >>
  simp[initial_evaluation_context_def] >>
  fs[initial_evaluation_context_def]
QED

Theorem artifact_toplevel_non_bare_globals_NONE_transfer_initial:
  check_contract F layouts addr mods = SOME art /\
  ALOOKUP sources addr = SOME mods /\ tx.target = addr /\
  (!src' id ty. FLOOKUP bare_globals (src',id) = SOME ty ==>
     ?ts. get_module_code (initial_evaluation_context sources layouts tx cx_src) src' = SOME ts /\
          FLOOKUP toplevel_vtypes (src',id) = SOME (Type ty) /\
          is_bare_global_decl id ts /\
          find_var_decl_by_name id ts = NONE /\ ty <> NoneT) /\
  FLOOKUP (function_entry_env art mods entry_src vis args).toplevel_vtypes (src,id) = SOME vt /\
  FLOOKUP (function_entry_env art mods entry_src vis args).bare_globals (src,id) = NONE ==>
  FLOOKUP bare_globals (src,id) = NONE
Proof
  rw[function_entry_env_def, artifact_env_def, FOLDL_extend_local_args_static] >>
  Cases_on `FLOOKUP bare_globals (src,id)` >> simp[] >>
  rename1 `FLOOKUP bare_globals (src,id) = SOME bare_ty` >>
  first_x_assum drule >>
  simp[get_module_code_def, initial_evaluation_context_def] >>
  strip_tac >> gvs[] >>
  gvs[check_contract_def, FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_toplevel_vtypes_sound >>
  strip_tac >> gvs[] >-
   (Cases_on `mut` >> gvs[] >-
     (rw[] >>
      `FLOOKUP (build_contract_type_artifact F mods).cta_bare_globals
         (src,id) = SOME ty` by
        (irule build_contract_type_artifact_bare_globals_complete >> simp[] >> metis_tac[]) >>
      gvs[]) >-
     (rw[] >>
      `FLOOKUP (build_contract_type_artifact F mods).cta_bare_globals
         (src,id) = SOME ty` by
        (irule build_contract_type_artifact_bare_globals_complete >> simp[] >> metis_tac[]) >>
      gvs[]) >-
     (rw[] >>
      `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) ts))` by
        metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys, ALOOKUP_MEM] >>
      `find_var_decl_by_name id ts =
         SOME (StorageVarDecl T ty,id)` by
        metis_tac[find_var_decl_by_name_SOME_storage_var_Transient] >>
      gvs[]) >>
     rw[] >>
     `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) ts))` by
        metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys, ALOOKUP_MEM] >>
     `find_var_decl_by_name id ts =
        SOME (StorageVarDecl F ty,id)` by
       metis_tac[find_var_decl_by_name_SOME_storage_var_Storage] >>
     gvs[]) >>
  rw[] >>
  `ALL_DISTINCT (FLAT (MAP (toplevel_vtype_keys_toplevel src) ts))` by
     metis_tac[contract_namespaces_ok_module_toplevel_vtype_keys, ALOOKUP_MEM] >>
  `find_var_decl_by_name id ts =
     SOME (HashMapVarDecl is_transient kt vty,id)` by
    metis_tac[find_var_decl_by_name_SOME_hashmap] >>
  gvs[]
QED

Theorem static_maps_pop_guard_transfer[local]:
  type_place_target env1 tgt = SOME vt /\
  (!k v. FLOOKUP env1.toplevel_vtypes k = SOME v /\
           FLOOKUP env1.bare_global_assignable k = NONE ==>
           FLOOKUP env2.bare_global_assignable k = NONE) /\
  (case tgt of TopLevelNameTarget nsid =>
     IS_NONE (FLOOKUP env1.bare_global_assignable nsid) | _ => T) ==>
  (case tgt of TopLevelNameTarget nsid =>
     IS_NONE (FLOOKUP env2.bare_global_assignable nsid) | _ => T)
Proof
  Cases_on `tgt` >> simp[] >>
  rename1 `TopLevelNameTarget nsid` >> PairCases_on `nsid` >>
  rw[IS_NONE_EQ_NONE] >>
  gvs[well_typed_expr_def, AllCaseEqs()] >>
  metis_tac[]
QED

Theorem well_typed_static_maps_transfer:
  (!env1 e. well_typed_expr env1 e ==> !env2.
    env2.current_src = env1.current_src /\
    env2.type_defs = env1.type_defs /\
    env2.var_types = env1.var_types /\
    env2.var_assignable = env1.var_assignable /\
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==> FLOOKUP env2.fn_sigs k = SOME sig) /\
    (!k ty. FLOOKUP env1.bare_globals k = SOME ty ==> FLOOKUP env2.bare_globals k = SOME ty) /\
    (!k ty. FLOOKUP env1.bare_global_assignable k = SOME ty ==> FLOOKUP env2.bare_global_assignable k = SOME ty) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_global_assignable k = NONE ==> FLOOKUP env2.bare_global_assignable k = NONE) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==> FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k members. FLOOKUP env1.flag_members k = SOME members ==> FLOOKUP env2.flag_members k = SOME members) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_globals k = NONE ==> FLOOKUP env2.bare_globals k = NONE) ==>
    well_typed_expr env2 e) /\
  (!env1 e vt. type_place_expr env1 e = SOME vt ==> !env2.
    env2.current_src = env1.current_src /\
    env2.type_defs = env1.type_defs /\
    env2.var_types = env1.var_types /\
    env2.var_assignable = env1.var_assignable /\
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==> FLOOKUP env2.fn_sigs k = SOME sig) /\
    (!k ty. FLOOKUP env1.bare_globals k = SOME ty ==> FLOOKUP env2.bare_globals k = SOME ty) /\
    (!k ty. FLOOKUP env1.bare_global_assignable k = SOME ty ==> FLOOKUP env2.bare_global_assignable k = SOME ty) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_global_assignable k = NONE ==> FLOOKUP env2.bare_global_assignable k = NONE) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==> FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k members. FLOOKUP env1.flag_members k = SOME members ==> FLOOKUP env2.flag_members k = SOME members) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_globals k = NONE ==> FLOOKUP env2.bare_globals k = NONE) ==>
    type_place_expr env2 e = SOME vt) /\
  (!env1 tgt vt. type_place_target env1 tgt = SOME vt ==> !env2.
    env2.current_src = env1.current_src /\
    env2.type_defs = env1.type_defs /\
    env2.var_types = env1.var_types /\
    env2.var_assignable = env1.var_assignable /\
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==> FLOOKUP env2.fn_sigs k = SOME sig) /\
    (!k ty. FLOOKUP env1.bare_globals k = SOME ty ==> FLOOKUP env2.bare_globals k = SOME ty) /\
    (!k ty. FLOOKUP env1.bare_global_assignable k = SOME ty ==> FLOOKUP env2.bare_global_assignable k = SOME ty) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_global_assignable k = NONE ==> FLOOKUP env2.bare_global_assignable k = NONE) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==> FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k members. FLOOKUP env1.flag_members k = SOME members ==> FLOOKUP env2.flag_members k = SOME members) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_globals k = NONE ==> FLOOKUP env2.bare_globals k = NONE) ==>
    type_place_target env2 tgt = SOME vt) /\
  (!env1 es. well_typed_exprs env1 es ==> !env2.
    env2.current_src = env1.current_src /\
    env2.type_defs = env1.type_defs /\
    env2.var_types = env1.var_types /\
    env2.var_assignable = env1.var_assignable /\
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==> FLOOKUP env2.fn_sigs k = SOME sig) /\
    (!k ty. FLOOKUP env1.bare_globals k = SOME ty ==> FLOOKUP env2.bare_globals k = SOME ty) /\
    (!k ty. FLOOKUP env1.bare_global_assignable k = SOME ty ==> FLOOKUP env2.bare_global_assignable k = SOME ty) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_global_assignable k = NONE ==> FLOOKUP env2.bare_global_assignable k = NONE) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==> FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k members. FLOOKUP env1.flag_members k = SOME members ==> FLOOKUP env2.flag_members k = SOME members) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_globals k = NONE ==> FLOOKUP env2.bare_globals k = NONE) ==>
    well_typed_exprs env2 es) /\
  (!env1 opt. well_typed_opt env1 opt ==> !env2.
    env2.current_src = env1.current_src /\
    env2.type_defs = env1.type_defs /\
    env2.var_types = env1.var_types /\
    env2.var_assignable = env1.var_assignable /\
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==> FLOOKUP env2.fn_sigs k = SOME sig) /\
    (!k ty. FLOOKUP env1.bare_globals k = SOME ty ==> FLOOKUP env2.bare_globals k = SOME ty) /\
    (!k ty. FLOOKUP env1.bare_global_assignable k = SOME ty ==> FLOOKUP env2.bare_global_assignable k = SOME ty) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_global_assignable k = NONE ==> FLOOKUP env2.bare_global_assignable k = NONE) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==> FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k members. FLOOKUP env1.flag_members k = SOME members ==> FLOOKUP env2.flag_members k = SOME members) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_globals k = NONE ==> FLOOKUP env2.bare_globals k = NONE) ==>
    well_typed_opt env2 opt) /\
  (!env1 kes. well_typed_named_exprs env1 kes ==> !env2.
    env2.current_src = env1.current_src /\
    env2.type_defs = env1.type_defs /\
    env2.var_types = env1.var_types /\
    env2.var_assignable = env1.var_assignable /\
    (!k sig. FLOOKUP env1.fn_sigs k = SOME sig ==> FLOOKUP env2.fn_sigs k = SOME sig) /\
    (!k ty. FLOOKUP env1.bare_globals k = SOME ty ==> FLOOKUP env2.bare_globals k = SOME ty) /\
    (!k ty. FLOOKUP env1.bare_global_assignable k = SOME ty ==> FLOOKUP env2.bare_global_assignable k = SOME ty) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_global_assignable k = NONE ==> FLOOKUP env2.bare_global_assignable k = NONE) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt ==> FLOOKUP env2.toplevel_vtypes k = SOME vt) /\
    (!k members. FLOOKUP env1.flag_members k = SOME members ==> FLOOKUP env2.flag_members k = SOME members) /\
    (!k vt. FLOOKUP env1.toplevel_vtypes k = SOME vt /\ FLOOKUP env1.bare_globals k = NONE ==> FLOOKUP env2.bare_globals k = NONE) ==>
    well_typed_named_exprs env2 kes)
Proof
  ho_match_mp_tac well_typed_expr_ind >>
  rpt strip_tac
  >~ [`well_typed_expr env2 (Pop ty tgt)`]
  >- (fs[well_typed_expr_def] >>
      qexists_tac `n` >>
      conj_tac >- (first_x_assum irule >> simp[]) >>
      simp[] >>
      irule (SRULE [IS_NONE_EQ_NONE] static_maps_pop_guard_transfer) >>
      qexistsl_tac [`env1`, `Type (ArrayT ty (Dynamic n))`] >>
      simp[]) >>
  rpt (pop_assum mp_tac) >>
  rw[well_typed_expr_def, AllCaseEqs()] >>
  gvs[] >>
  metis_tac[subscript_base_type_exact_transfer]
QED
