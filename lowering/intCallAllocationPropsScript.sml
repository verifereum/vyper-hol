Theory intCallAllocationProps
Ancestors
  bodyFullShadowInternalRun bodyInvSplit compileUnit compileEnv constSubstMods
  bodyIntCallImportedAllocSelection vyperTypeContract vyperAST venomInst list

Theorem contract_inv_internal_allocs:
  contract_inv mods exps ctx caller cx /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  MEM (src,f) ints /\
  lookup_function
    (internal_fn_label
      (build_func_ids_mods 0 mods (nsid_to_string (src,fn_decl_name f)))
      (nsid_to_string (src,fn_decl_name f)) tys cx.in_deploy)
    ctx.ctx_functions = SOME callee ==>
  fn_allocs_ok_unit mods (src,f)
Proof
  strip_tac >>
  `MEM (src,f) (if cx.in_deploy then ints ++ imp_ctors else ints)` by
    (Cases_on `cx.in_deploy` >> simp[MEM_APPEND]) >>
  drule_all selected_classified_internal_run >> simp[]
QED

Theorem selected_classified_allocs:
  contract_inv mods exps ctx caller cx /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,imp_ctors) /\
  (MEM (src,f) ints \/ (cx.in_deploy /\ MEM (src,f) imp_ctors)) /\
  lookup_function
    (internal_fn_label
      (build_func_ids_mods 0 mods (nsid_to_string (src,fn_decl_name f)))
      (nsid_to_string (src,fn_decl_name f)) tys cx.in_deploy)
    ctx.ctx_functions = SOME callee ==>
  fn_allocs_ok_unit mods (src,f)
Proof
  strip_tac
  >- drule_all_then ACCEPT_TAC contract_inv_internal_allocs >>
  `MEM (src,f) (if cx.in_deploy then ints ++ imp_ctors else ints)` by
    simp[MEM_APPEND] >>
  drule_all selected_classified_internal_run >> simp[]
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
  qabbrev_tac `f = subst_consts_fn_mods (consts_env_mods mods)
    (mut,nr,raw,name,args,dflts,ret,ss)` >>
  Q.SUBGOAL_THEN `MEM (src,f) ints \/ (cx.in_deploy /\ MEM (src,f) imp_ctors)`
    assume_tac
  >- (qpat_assum `vis = Internal \/ _` strip_assume_tac
     >- (qpat_x_assum `vis = Internal` SUBST_ALL_TAC >>
         drule_all_then (qspec_then `exps` mp_tac) classified_unit_internal_member >>
         simp[Abbr `f`]) >>
     qpat_x_assum `vis = Deploy` SUBST_ALL_TAC >>
     drule_all_then (qspec_then `exps` mp_tac) checked_imported_ctor_classified >>
     simp[Abbr `f`]) >>
  `fn_decl_name f = name` by simp[Abbr `f`, fn_decl_name_def, subst_consts_fn_mods_def] >>
  `lookup_function
    (internal_fn_label (build_func_ids_mods 0 mods (nsid_to_string (src,fn_decl_name f)))
      (nsid_to_string (src,fn_decl_name f)) (MAP SND args) cx.in_deploy)
    ctx.ctx_functions = SOME callee` by
    (qpat_assum `fn_decl_name f = name` (fn th => PURE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  drule_all_then ACCEPT_TAC selected_classified_allocs
QED
