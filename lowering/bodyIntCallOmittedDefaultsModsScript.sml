Theory bodyIntCallOmittedDefaultsMods
Ancestors
  bodyIntCallArgMetadataMods bodyFullPreds bodyInvSplit compileUnit compileEnv exprLowering
  vyperTypeEvalProofs vyperTypeContract vyperTypeContractStaticMaps
  linkedNsidProps venomFnInstsProofs loweringShapeProps constSubstMods list pair alist

Theorem default_selected_row_unique[local]:
  contract_namespaces_ok F mods /\ ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  MEM (owner,decls) mods /\ MEM (FunctionDecl Internal m n raw f a ds r b) decls /\
  nsid_to_string (owner,f) = nsid_to_string (src,name) ==>
  FunctionDecl Internal m n raw f a ds r b = FunctionDecl vis mut nr rr name args dflts ret ss
Proof
  strip_tac >>
  `MEM (src,tops) mods` by (drule ALOOKUP_MEM >> simp[]) >>
  `!s ts v m n raw f a ds r b. MEM (s,ts) mods /\
    MEM (FunctionDecl v m n raw f a ds r b) ts ==> ~MEM #"." f` by
    (qpat_assum `contract_namespaces_ok _ _` (strip_assume_tac o REWRITE_RULE [contract_namespaces_ok_def]) >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `EVERY (\(_,tls). EVERY _ tls) mods`
       (mp_tac o REWRITE_RULE [EVERY_MEM, FORALL_PROD]) >>
     disch_then (qspec_then `(s,ts)` mp_tac) >>
     simp[] >> disch_then drule >> simp[]) >>
  `(owner,f) = (src,name)` by (irule nsid_to_string_dot_free_injective >> simp[] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP FST mods)` by fs[contract_namespaces_ok_def] >>
  `owner = src /\ f = name` by fs[] >>
  qpat_x_assum `owner = src` SUBST_ALL_TAC >> qpat_x_assum `f = name` SUBST_ALL_TAC >>
  `ALOOKUP mods src = SOME decls` by (irule ALOOKUP_ALL_DISTINCT_MEM >> simp[]) >>
  `decls = tops` by fs[] >> qpat_x_assum `decls = tops` SUBST_ALL_TAC >>
  `ALL_DISTINCT (FLAT (MAP (self_member_keys_toplevel src) tops))` by
    (irule vyperTypeContractTheory.contract_keys_module_distinct >> qexists_tac `mods` >>
     fs[contract_namespaces_ok_def]) >>
  qpat_assum `ALL_DISTINCT (FLAT (MAP _ tops))`
    (mp_then Any mp_tac all_distinct_flat_map_unique) >>
  disch_then (qspecl_then [`FunctionDecl Internal m n raw name a ds r b`,
    `FunctionDecl vis mut nr rr name args dflts ret ss`,`(src,name)`] mp_tac) >>
  simp[self_member_keys_toplevel_def]
QED

Theorem default_source_row[local]:
  !mods src mut nr rr name args dflts ret ss.
    MEM (src,mut,nr,rr,name,args,dflts,ret,ss) (unit_internal_fns mods) <=>
    ?tops. MEM (src,tops) mods /\ MEM (FunctionDecl Internal mut nr rr name args dflts ret ss) tops
Proof
  Induct >- simp[unit_internal_fns_def] >>
  qx_gen_tac `h` >> PairCases_on `h` >>
  simp[unit_internal_fns_def] >> pairarg_tac >> gvs[] >>
  simp[MEM_MAP, EXISTS_PROD] >>
  qspec_then `h1` mp_tac classify_fold_internal >> simp[] >> metis_tac[]
QED

Theorem default_selected_table[local]:
  contract_namespaces_ok F mods /\ ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops ==>
  ALOOKUP (build_func_defaults_mods mods) (nsid_to_string (src,name)) =
    if vis = Internal then SOME (subst_consts_exprs_mods (consts_env_mods mods) dflts) else NONE
Proof
  strip_tac >> qabbrev_tac `key = nsid_to_string (src,name)` >>
  `!ds. MEM (key,ds) (build_func_defaults_mods mods) ==>
    vis = Internal /\ ds = subst_consts_exprs_mods (consts_env_mods mods) dflts` by
    (simp[build_func_defaults_mods_def,MEM_MAP,EXISTS_PROD,fn_decl_name_def,
          subst_consts_fn_mods_def,default_source_row] >>
     rpt gen_tac >> strip_tac >> qunabbrev_tac `key` >>
     qpat_x_assum `nsid_to_string (src,name) = _` (assume_tac o SYM) >>
     drule_all_then mp_tac default_selected_row_unique >> simp[]) >>
  Cases_on `ALOOKUP (build_func_defaults_mods mods) key`
  >- (spose_not_then assume_tac >> fs[] >>
      `MEM (key,subst_consts_exprs_mods (consts_env_mods mods) dflts)
        (build_func_defaults_mods mods)` by
        (simp[build_func_defaults_mods_def,MEM_MAP] >>
         qexists_tac `(src,mut,nr,rr,name,args,dflts,ret,ss)` >>
         simp[Abbr `key`,fn_decl_name_def,subst_consts_fn_mods_def,default_source_row] >>
         qexists_tac `tops` >> simp[] >> drule ALOOKUP_MEM >> simp[]) >>
      fs[ALOOKUP_NONE,MEM_MAP] >> metis_tac[FST]) >>
  drule ALOOKUP_MEM >> strip_tac >> first_x_assum drule >> simp[]
QED

Theorem default_selected_omitted:
  contract_inv mods exps ctx ce cx /\ body_const_cells_agree mods cx env mid /\
  ALOOKUP mods src = SOME tops /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) tops /\
  (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
  call_evaluation_safe cx (int_calls_expr (Call ann (IntCall abstract (src,name)) es dflt)) ==>
  omitted_defaults ce (nsid_to_string (src,name)) (LENGTH es) =
  DROP (LENGTH dflts - (LENGTH args - LENGTH es))
    (subst_consts_exprs_mods (consts_env_mods mods) dflts)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?art. check_contract cx.in_deploy cx.layouts cx.txn.target mods = SOME art` by
    (qpat_assum `body_const_cells_agree _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE [body_const_cells_agree_def]) >>
     goal_assum (drule_at Any)) >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  drule_all_then assume_tac default_selected_table >>
  drule_all_then (strip_assume_tac o SIMP_RULE std_ss [LET_THM]) selected_arg_metadata_mods >>
  drule_then assume_tac intcall_call_evaluation_safe_target_not_mem >>
  `ALOOKUP ce.ce_func_defaults (nsid_to_string (src,name)) =
    ALOOKUP (build_func_defaults_mods mods) (nsid_to_string (src,name))` by
    (fs[contract_inv_def] >> first_x_assum irule >> simp[]) >>
  Cases_on `vis = Internal`
  >- (`!xs. LENGTH (subst_consts_exprs_mods (consts_env_mods mods) xs) = LENGTH xs` by
       (Induct >> simp[subst_consts_expr_mods_def]) >>
      simp[omitted_defaults_def]) >>
  `vis = Deploy` by fs[] >> gvs[] >>
  drule_all check_contract_toplevel_decl_MEM_checked >>
  Cases_on `dflts` >> simp[omitted_defaults_def,check_toplevel_decl_def,function_header_ok_def,
                         subst_consts_expr_mods_def]
QED

