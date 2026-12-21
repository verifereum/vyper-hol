Theory bodyFullToplevelVV
Ancestors
  bodyFullToplevelVVStorage bodyFullToplevelVVImmutable bodyFullToplevelCtorSource
  exprSimTopLevelProps vyperTypeGlobalLookupSoundness bodySimFull
  exprSimHypsDefs exprSimSource exprSimHyps exprSimDefs
  bodyInvSplit[qualified] exprBodyPreProps

Theorem toplevel_name_vv_full:
  !DF lo d PG tops ctx shadow_ctx func shadow_func cenv cx env ty ann nsid es.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    expr_body_pre_mods mods cenv cx env (TopLevelName ann nsid) es ==>
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (TopLevelName ann nsid) es
Proof
  rpt gen_tac >> PairCases_on `nsid` >> strip_tac >>
  Cases_on `get_module_code cx nsid0`
  >- (simp[expr_vv_sim_full_def] >>
      metis_tac[missing_module_not_gas_admissible]) >>
  rename1 `get_module_code cx nsid0 = SOME ts` >>
  Cases_on `find_var_decl_by_name nsid1 ts`
  >- (irule toplevel_immutable_vv_full_from_contract >>
      conj_tac
      >- (qexists `ts` >> simp[]) >>
      qexistsl [`env`, `exps`, `mods`, `tops`] >> simp[] >>
      rpt gen_tac >> strip_tac >>
      gvs[] >> metis_tac[INST_TYPE [alpha |-> ``:256``] toplevel_ctor_source_contract]) >>
  PairCases_on `x` >> Cases_on `x0` >>
  drule expr_body_pre_mods_inv >> strip_tac >>
  drule expr_body_pre_mods_well_typed >> strip_tac
  >~ [`find_var_decl_by_name _ _ = SOME (StorageVarDecl _ _,_)`]
  >- (irule toplevel_storage_vv_full >> metis_tac[]) >>
  qpat_x_assum `expr_sim_inv_mods _ _ _ _ _` mp_tac >>
  simp[expr_sim_inv_mods_def] >> strip_tac >>
  metis_tac[TopLevelName_Type_HashMapVarDecl_impossible]
QED
