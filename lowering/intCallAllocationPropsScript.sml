Theory intCallAllocationProps
Ancestors
  bodyFullShadowInternalRun bodyInvSplit compileUnit compileEnv constSubstMods
  bodyIntCallImportedAllocSelection vyperTypeContract vyperAST venomInst list

Theorem selected_classified_allocs[local]:
  contract_inv mods exps ctx caller cx /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,subst_consts_fn_mods (consts_env_mods mods)
    (mut,nr,raw,name,args,dflts,ret,ss))
    (if cx.in_deploy then ints ++ imp_ctors else ints) /\
  lookup_function
    (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name)) (MAP SND args) cx.in_deploy)
    ctx.ctx_functions = SOME callee ==>
  fn_allocs_ok_unit mods (src,subst_consts_fn_mods (consts_env_mods mods)
    (mut,nr,raw,name,args,dflts,ret,ss))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`f` |-> `subst_consts_fn_mods (consts_env_mods mods)
      (mut,nr,raw,name,args,dflts,ret,ss)`, `tys` |-> `MAP SND (args : (string # type) list)`,
      `cenv` |-> `caller`, `cf` |-> `ctor`, `ctors` |-> `imp_ctors`]
    selected_classified_internal_run) >>
  simp[fn_decl_name_def, subst_consts_fn_mods_def]
QED

Theorem selected_decl_allocs:
  contract_inv mods exps ctx caller cx /\
  check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art /\
  ALOOKUP mods src = SOME tops /\
  (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
  MEM (FunctionDecl vis mut nr raw name args dflts ret ss) tops /\
  lookup_function
    (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,name)))
      (nsid_to_string (src,name)) (MAP SND args) cx.in_deploy)
    ctx.ctx_functions = SOME callee ==>
  fn_allocs_ok_unit mods (src,subst_consts_fn_mods (consts_env_mods mods)
    (mut,nr,raw,name,args,dflts,ret,ss))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors)` >>
  `MEM (src,subst_consts_fn_mods (consts_env_mods mods)
      (mut,nr,raw,name,args,dflts,ret,ss))
      (if cx.in_deploy then ints ++ imp_ctors else ints)` by
    (qpat_assum `vis = Internal \/ _` strip_assume_tac
     >- (qpat_x_assum `vis = Internal` SUBST_ALL_TAC >>
         drule_all_then (qspec_then `exps` mp_tac) classified_unit_internal_member >>
         Cases_on `cx.in_deploy` >> simp[MEM_APPEND]) >>
     qpat_x_assum `vis = Deploy` SUBST_ALL_TAC >>
     drule_all_then (qspec_then `exps` mp_tac) checked_imported_ctor_classified >>
     simp[MEM_APPEND]) >>
  drule_all_then ACCEPT_TAC selected_classified_allocs
QED
