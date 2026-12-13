Theory vyperTypeContractModes
Ancestors
  list pair finite_map pred_set
  vyperAST vyperTypeSystem vyperTypeContract vyperTypeContractStaticMaps

Triviality add_toplevel_static_maps_runtime_fn_sigs:
  check_toplevel_decl mods art src tl /\
  runtime.cta_fn_sigs =
    DRESTRICT dep.cta_fn_sigs (\key. SND key <> "__init__") ==>
  (add_toplevel_static_maps F src tl runtime).cta_fn_sigs =
    DRESTRICT (add_toplevel_static_maps T src tl dep).cta_fn_sigs
      (\key. SND key <> "__init__")
Proof
  Cases_on `tl` >>
  TRY (rename1 `VariableDecl _ mut _ _ _` >> Cases_on `mut`) >>
  simp[add_toplevel_static_maps_def] >>
  rename1 `FunctionDecl vis _ _ _ name _ _ _ _` >>
  Cases_on `vis` >>
  simp[check_toplevel_decl_def, function_header_ok_def, include_fn_sig_def,
       IN_runtime_fn_sig_keys] >>
  metis_tac[]
QED

Triviality add_module_static_maps_runtime_fn_sigs:
  !tls dep runtime.
    EVERY (check_toplevel_decl mods art src) tls /\
    runtime.cta_fn_sigs =
      DRESTRICT dep.cta_fn_sigs (\key. SND key <> "__init__") ==>
    (add_module_static_maps F src tls runtime).cta_fn_sigs =
      DRESTRICT (add_module_static_maps T src tls dep).cta_fn_sigs
        (\key. SND key <> "__init__")
Proof
  Induct >> simp[add_module_static_maps_def] >>
  rpt strip_tac >> simp[GSYM add_module_static_maps_def] >>
  first_x_assum irule >> simp[] >>
  metis_tac[add_toplevel_static_maps_runtime_fn_sigs]
QED

Triviality fold_static_maps_runtime_fn_sigs:
  !units dep runtime.
    EVERY (\(src,tls). EVERY (check_toplevel_decl mods art src) tls) units /\
    runtime.cta_fn_sigs =
      DRESTRICT dep.cta_fn_sigs (\key. SND key <> "__init__") ==>
    (FOLDL (\a (src,tls). add_module_static_maps F src tls a) runtime units).
      cta_fn_sigs =
    DRESTRICT
      (FOLDL (\a (src,tls). add_module_static_maps T src tls a) dep units).
        cta_fn_sigs (\key. SND key <> "__init__")
Proof
  Induct >- simp[] >>
  Cases >> simp[] >> rpt strip_tac >>
  first_x_assum irule >> simp[] >>
  metis_tac[add_module_static_maps_runtime_fn_sigs]
QED

Triviality live_artifact_runtime_projection:
  EVERY (check_module T layouts addr mods live art) mods ==>
  live_artifact layouts addr mods live (build_contract_type_artifact F mods) =
    (live_artifact layouts addr mods live (build_contract_type_artifact T mods))
      with <| cta_fn_sigs :=
                DRESTRICT
                  (live_artifact layouts addr mods live
                    (build_contract_type_artifact T mods)).cta_fn_sigs
                  (\key. SND key <> "__init__");
              cta_bare_global_assignable := FEMPTY |>
Proof
  strip_tac >>
  `EVERY (\(src,tls). EVERY (check_toplevel_decl mods art src) tls) mods` by
    (gvs[EVERY_MEM, FORALL_PROD, check_module_def] >> metis_tac[]) >>
  `(build_contract_type_artifact F mods).cta_fn_sigs =
    DRESTRICT (build_contract_type_artifact T mods).cta_fn_sigs
      (\key. SND key <> "__init__")` by
    (simp[build_contract_type_artifact_def] >>
     drule (Q.SPECL [`mods`, `empty_contract_type_artifact`,
                      `empty_contract_type_artifact`]
                     fold_static_maps_runtime_fn_sigs) >>
     impl_tac >- simp[empty_contract_type_artifact_def] >> simp[]) >>
  simp[contract_type_artifact_component_equality, live_artifact_def,
       build_contract_type_artifact_runtime_assignable,
       build_contract_type_artifact_nonsig_mode_irrelevant,
       INTER_COMM]
QED

Triviality well_typed_exprs_cong_on:
  !es. (!e. MEM e es ==> (well_typed_expr env e <=> well_typed_expr env' e)) ==>
    (well_typed_exprs env es <=> well_typed_exprs env' es)
Proof
  Induct >> simp[well_typed_expr_def]
QED

Triviality well_typed_named_exprs_cong_on:
  !kes. (!e. MEM e (MAP SND kes) ==>
    (well_typed_expr env e <=> well_typed_expr env' e)) ==>
    (well_typed_named_exprs env kes <=> well_typed_named_exprs env' kes)
Proof
  Induct >- simp[well_typed_expr_def] >>
  Cases >> simp[well_typed_expr_def]
QED

(* Constant expressions only read these typing environment fields. *)
Triviality constant_expr_typing_frame:
  env.type_defs = env'.type_defs /\
  env.toplevel_vtypes = env'.toplevel_vtypes /\
  env.bare_globals = env'.bare_globals /\
  env.flag_members = env'.flag_members ==>
  !mods e. constant_expr mods e ==>
    (well_typed_expr env e <=> well_typed_expr env' e) /\
    type_place_expr env e = type_place_expr env' e /\
    subscript_base_type_exact env e /\ subscript_base_type_exact env' e
Proof
  strip_tac >> recInduct constant_expr_ind >> rpt conj_tac >> rpt gen_tac >>
  simp[constant_expr_def, well_typed_expr_def, subscript_base_type_exact_def]
  >~ [`well_typed_named_exprs`] >-
    (rpt strip_tac >> cong_tac (SOME 1) >>
     irule well_typed_named_exprs_cong_on >> gvs[EVERY_MEM] >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >>
  cong_tac (SOME 1) >> irule well_typed_exprs_cong_on >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

(* A constant initializer cannot call a function or write an immutable. *)
Triviality well_typed_constant_expr_runtime_artifact:
  !mods e. constant_expr mods e ==>
    (well_typed_expr (artifact_env art mods src) e <=>
     well_typed_expr (artifact_env
       (art with <| cta_fn_sigs := sigs; cta_bare_global_assignable := FEMPTY |>)
       mods src) e) /\
    type_place_expr (artifact_env art mods src) e =
    type_place_expr (artifact_env
      (art with <| cta_fn_sigs := sigs; cta_bare_global_assignable := FEMPTY |>)
      mods src) e
Proof
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`env` |-> `artifact_env art mods src`,
    `env'` |-> `artifact_env
      (art with <| cta_fn_sigs := sigs; cta_bare_global_assignable := FEMPTY |>)
      mods src`] constant_expr_typing_frame) >>
  simp[artifact_env_def] >> disch_then (qspecl_then [`mods`, `e`] mp_tac) >> simp[]
QED

Triviality fold_const_builtin_constant_iff:
  constant_expr mods (fold_const_builtin ty bi es) <=>
  constant_builtin bi /\ EVERY (constant_expr mods) es
Proof
  Cases_on `bi` >>
  simp[constSubstTheory.fold_const_builtin_def, constant_expr_def, SF ETA_ss] >>
  Cases_on `es` >> simp[constant_expr_def, SF ETA_ss] >>
  Cases_on `t` >> simp[constant_expr_def, SF ETA_ss] >>
  Cases_on `h` >> simp[constant_expr_def, SF ETA_ss] >>
  rename1 `Literal _ lit` >> Cases_on `lit` >>
  simp[constant_expr_def, constant_builtin_def, SF ETA_ss]
QED

Triviality fold_const_expr_constant_iff:
  (!e. constant_expr mods (fold_const_expr e) <=> constant_expr mods e) /\
  (!es. EVERY (constant_expr mods) (fold_const_exprs es) <=>
        EVERY (constant_expr mods) es) /\
  (!fs. EVERY (constant_expr mods) (MAP SND (fold_const_fields fs)) <=>
        EVERY (constant_expr mods) (MAP SND fs))
Proof
  `(!e. constant_expr mods (fold_const_expr e) <=> constant_expr mods e) /\
   (!t : base_assignment_target. T) /\
   (!es. EVERY (constant_expr mods) (fold_const_exprs es) <=>
         EVERY (constant_expr mods) es) /\
   (!opt : expr option. T) /\
   (!fs. EVERY (constant_expr mods) (MAP SND (fold_const_fields fs)) <=>
         EVERY (constant_expr mods) (MAP SND fs))` suffices_by simp[] >>
  ho_match_mp_tac constSubstTheory.fold_const_expr_ind >>
  simp[constSubstTheory.fold_const_expr_def, constant_expr_def,
       fold_const_builtin_constant_iff] >>
  rpt gen_tac >> PairCases_on `ns` >> simp[constant_expr_def]
QED

Triviality fold_subst_constants:
  !env e. EVERY (constant_expr mods o SND) env /\ constant_expr mods e ==>
    constant_expr mods (fold_const_expr (subst_consts_expr_mods env e))
Proof
  `(!env e. EVERY (constant_expr mods o SND) env /\ constant_expr mods e ==>
      constant_expr mods (subst_consts_expr_mods env e)) /\
   (!env : (nsid # expr) list. !t : base_assignment_target. T) /\
   (!env es. EVERY (constant_expr mods o SND) env /\ EVERY (constant_expr mods) es ==>
      EVERY (constant_expr mods) (subst_consts_exprs_mods env es)) /\
   (!env : (nsid # expr) list. !opt : expr option. T) /\
   (!env fs. EVERY (constant_expr mods o SND) env /\
      EVERY (constant_expr mods) (MAP SND fs) ==>
      EVERY (constant_expr mods) (MAP SND (subst_consts_fields_mods env fs)))`
    suffices_by simp[fold_const_expr_constant_iff] >>
  ho_match_mp_tac constSubstModsTheory.subst_consts_expr_mods_ind >>
  simp[constSubstModsTheory.subst_consts_expr_mods_def, constant_expr_def] >>
  rpt strip_tac >> fs[] >>
  Cases_on `ALOOKUP env (ns,id)` >> simp[constant_expr_def] >>
  drule alistTheory.ALOOKUP_MEM >> gvs[EVERY_MEM] >> metis_tac[SND]
QED

(* Accumulated replacements retain any initializer invariant that is
   closed under substitution followed by folding. *)
Triviality module_const_substitutions_preserve:
  (!acc e. EVERY (P o SND) acc /\ P e ==>
     P (fold_const_expr (subst_consts_expr_mods acc e))) ==>
  !src tops acc.
    (!vis e gb id ty slot. MEM (VariableDecl vis (Constant e gb) id ty slot) tops ==>
       P e) /\ EVERY (P o SND) acc ==>
    EVERY (P o SND) (module_consts_env_mods src tops acc)
Proof
  strip_tac >> ho_match_mp_tac constSubstModsTheory.module_consts_env_mods_ind >>
  simp[constSubstModsTheory.module_consts_env_mods_def, EVERY_APPEND] >>
  rpt strip_tac >>
  qpat_x_assum `_ ==> EVERY _ (module_consts_env_mods _ _ _)` irule >>
  simp[] >> metis_tac[]
QED

Triviality const_substitutions_preserve:
  (!acc e. EVERY (P o SND) acc /\ P e ==>
     P (fold_const_expr (subst_consts_expr_mods acc e))) ==>
  !ordered acc.
    (!src tops vis e gb id ty slot. MEM (src,tops) ordered /\
       MEM (VariableDecl vis (Constant e gb) id ty slot) tops ==>
       P e) /\ EVERY (P o SND) acc ==>
    EVERY (P o SND) (consts_env_mods_acc ordered acc)
Proof
  strip_tac >> Induct >> simp[constSubstModsTheory.consts_env_mods_acc_def] >>
  Cases >> rw[constSubstModsTheory.consts_env_mods_acc_def] >>
  first_x_assum irule >> conj_tac >- metis_tac[] >>
  irule module_const_substitutions_preserve >> metis_tac[]
QED

Triviality entry_env_projection:
  function_entry_env
    (art with <|cta_fn_sigs := sigs; cta_bare_global_assignable := FEMPTY|>)
    mods src vis args =
  function_entry_env art mods src vis args with
    <|bare_global_assignable := FEMPTY; fn_sigs := sigs|>
Proof
  `!xs env. FOLDL (\e (id,ty). extend_local e id ty (vis = Internal))
        (env with <|bare_global_assignable := FEMPTY; fn_sigs := sigs|>) xs =
      FOLDL (\e (id,ty). extend_local e id ty (vis = Internal)) env xs with
        <|bare_global_assignable := FEMPTY; fn_sigs := sigs|>` by
    (Induct >- simp[] >> Cases >> simp[] >> rpt gen_tac >>
     `!e id ty. extend_local (e with <|bare_global_assignable := FEMPTY;
           fn_sigs := sigs|>) id ty (vis = Internal) =
        extend_local e id ty (vis = Internal) with
          <|bare_global_assignable := FEMPTY; fn_sigs := sigs|>` by
       simp[extend_local_def, typing_env_component_equality] >>
     simp[]) >>
  pure_rewrite_tac[function_entry_env_def] >>
  first_x_assum (pure_once_rewrite_tac o single o GSYM) >> simp[artifact_env_def]
QED

Triviality getter_subscript_typing_frame:
  env.var_types = env'.var_types /\ env.type_defs = env'.type_defs /\
  (well_typed_expr env e <=> well_typed_expr env' e) /\
  type_place_expr env e = type_place_expr env' e /\
  subscript_base_type_exact env e /\ subscript_base_type_exact env' e ==>
  (well_typed_expr env (Subscript ann e (Name ty id)) <=>
   well_typed_expr env' (Subscript ann e (Name ty id))) /\
  type_place_expr env (Subscript ann e (Name ty id)) =
  type_place_expr env' (Subscript ann e (Name ty id)) /\
  subscript_base_type_exact env (Subscript ann e (Name ty id)) /\
  subscript_base_type_exact env' (Subscript ann e (Name ty id))
Proof
  strip_tac >> simp[well_typed_expr_def, subscript_base_type_exact_def]
QED

(* Substitution leaves the indices in place. The annotations of the
   substituted spine are those of the raw spine, even if a replacement
   at its base has a different annotation. *)
Triviality getter_subscripts_typing_frame:
  !args e.
    env.var_types = env'.var_types /\ env.type_defs = env'.type_defs /\
    (!g. g = e \/ g = subst_consts_expr_mods E e ==>
       (well_typed_expr env g <=> well_typed_expr env' g) /\
       type_place_expr env g = type_place_expr env' g /\
       subscript_base_type_exact env g /\ subscript_base_type_exact env' g) ==>
    !g. g = apply_getter_subscripts e args \/
        g = subst_consts_expr_mods E (apply_getter_subscripts e args) ==>
       (well_typed_expr env g <=> well_typed_expr env' g) /\
       type_place_expr env g = type_place_expr env' g /\
       subscript_base_type_exact env g /\ subscript_base_type_exact env' g
Proof
  Induct >- (simp[vyperGetterTheory.apply_getter_subscripts_def] >> metis_tac[]) >>
  Cases >> pure_rewrite_tac[vyperGetterTheory.apply_getter_subscripts_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `Subscript (ArrayT_type (expr_type e)) e (Name ty id)` >>
  qpat_x_assum `!e. _ ==> !g. _`
    (qspec_then `Subscript (ArrayT_type (expr_type e)) e (Name ty id)` mp_tac) >>
  impl_tac >-
    (simp[constSubstModsTheory.subst_consts_expr_mods_def] >>
     gen_tac >> disch_then (strip_assume_tac) >> gvs[] >>
     irule getter_subscript_typing_frame >> metis_tac[]) >>
  simp[]
QED

Triviality constant_getter_return_projection:
  constant_expr mods e /\ EVERY (constant_expr mods o SND) E ==>
  !g. g = apply_getter_subscripts e args \/
      g = subst_consts_expr_mods E (apply_getter_subscripts e args) ==>
    (IS_SOME (type_stmts (function_entry_env art mods src External args)
       ret [Return (SOME g)]) <=>
     IS_SOME (type_stmts
       (function_entry_env
          (art with <|cta_fn_sigs := sigs; cta_bare_global_assignable := FEMPTY|>)
          mods src External args)
       ret [Return (SOME g)]))
Proof
  strip_tac >> simp[entry_env_projection] >>
  qabbrev_tac `env = function_entry_env art mods src External args` >>
  `constant_expr mods (subst_consts_expr_mods E e)` by
    metis_tac[fold_subst_constants, cj 1 fold_const_expr_constant_iff] >>
  mp_tac (Q.INST [`env'` |-> `env with <|bare_global_assignable := FEMPTY;
                                        fn_sigs := sigs|>`]
    (Q.SPECL [`args`,`e`] getter_subscripts_typing_frame)) >>
  simp[] >> impl_tac
  >- (gen_tac >> strip_tac >> gvs[] >>
      mp_tac (Q.INST [`env'` |-> `env with <|bare_global_assignable := FEMPTY;
                                            fn_sigs := sigs|>`]
        constant_expr_typing_frame) >> simp[] >> metis_tac[]) >>
  disch_tac >> gen_tac >> disch_tac >>
  first_x_assum (qspec_then `g` mp_tac) >> simp[] >>
  strip_tac >> simp[type_stmt_def] >> IF_CASES_TAC >> simp[]
QED

Triviality check_toplevel_decl_runtime_artifact:
  (!src' tops vis e gb id ty slot. MEM (src',tops) mods /\
     MEM (VariableDecl vis (Constant e gb) id ty slot) tops ==>
     constant_expr mods e) /\
  check_toplevel_decl mods art src tl ==>
  check_toplevel_decl mods
    (art with <| cta_fn_sigs := sigs; cta_bare_global_assignable := FEMPTY |>)
    src tl
Proof
  Cases_on `tl` >>
  TRY (rename1 `VariableDecl _ mut _ _ _` >> Cases_on `mut`) >>
  simp[check_toplevel_decl_def] >>
  rename1 `variable_getter F src id ty (Constant e gb)` >>
  strip_tac >> conj_tac >- metis_tac[well_typed_constant_expr_runtime_artifact] >>
  Cases_on `gb` >> gvs[] >>
  rename1 `constant_expr mods g` >>
  gvs[vyperGetterTheory.variable_getter_def, vyperGetterTheory.getter_def] >>
  Cases_on `build_getter (TopLevelName (expr_type e) (src,id)) (BaseT (UintT 256))
              (Type (ArrayT_type (expr_type e))) 0` >>
  Cases_on `r` >> gvs[constSubstModsTheory.subst_consts_stmt_mods_def,
                     constSubstModsTheory.subst_consts_expr_mods_def] >>
  `EVERY (constant_expr mods o SND) (consts_env_mods mods)` by
    (simp[constSubstModsTheory.consts_env_mods_def,
          vyperInterpreterTheory.consts_env_modules_order_eq] >>
     irule (Q.INST [`P` |-> `constant_expr mods`] const_substitutions_preserve) >>
     simp[vyperInterpreterTheory.MEM_constants_order, fold_subst_constants] >>
     first_assum ACCEPT_TAC) >>
  rename1 `build_getter _ _ _ _ = (args,ret,exp)` >>
  mp_tac (Q.INST [`e` |-> `g`, `E` |-> `consts_env_mods mods`]
    constant_getter_return_projection) >>
  simp[] >> metis_tac[]
QED

Triviality check_module_deploy_implies_runtime:
  art' = (art with <|
    cta_fn_sigs := DRESTRICT art.cta_fn_sigs (\key. SND key <> "__init__");
    cta_bare_global_assignable := FEMPTY |>) /\
  (!src' tops vis e gb id ty slot. MEM (src',tops) mods /\
     MEM (VariableDecl vis (Constant e gb) id ty slot) tops ==>
     constant_expr mods e) /\
  check_module T layouts addr mods live art unit ==>
  check_module F layouts addr mods live art' unit
Proof
  Cases_on `unit` >> simp[check_module_def] >> strip_tac >> conj_tac
  >- (gvs[EVERY_MEM] >> metis_tac[check_toplevel_decl_runtime_artifact]) >>
  gvs[EVERY_MEM] >> rpt strip_tac >>
  first_x_assum drule >> rename1 `check_toplevel_body T _ _ _ _ _ _ tl ==> _` >>
  Cases_on `tl` >>
  simp[check_toplevel_body_def, check_function_body_in_mode_def] >>
  metis_tac[]
QED

Theorem check_contract_deploy_implies_runtime:
  check_contract T layouts addr mods = SOME deploy_art ==>
  ?runtime_art. check_contract F layouts addr mods = SOME runtime_art
Proof
  simp[check_contract_def, AllCaseEqs(), LET_THM] >> strip_tac >>
  drule contract_namespaces_ok_deploy_implies_runtime >> strip_tac >>
  drule live_artifact_runtime_projection >> strip_tac >>
  `!src tops vis e gb id ty slot. MEM (src,tops) mods /\
      MEM (VariableDecl vis (Constant e gb) id ty slot) tops ==>
      constant_expr mods e` by
    (rpt strip_tac >>
     qpat_assum `EVERY (check_module T _ _ _ _ _) mods`
       (drule o REWRITE_RULE[EVERY_MEM]) >>
     pure_rewrite_tac[check_module_def] >>
     disch_then (drule o REWRITE_RULE[EVERY_MEM] o CONJUNCT1) >>
     simp[check_toplevel_decl_def]) >>
  simp[] >> simp[EVERY_MEM] >> rpt strip_tac >>
  irule check_module_deploy_implies_runtime >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `live_artifact layouts addr mods (live_functions layouts addr mods)
    (build_contract_type_artifact T mods)` >>
  gvs[EVERY_MEM]
QED
