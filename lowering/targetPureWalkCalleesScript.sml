(* Syntax and lookup facts for supported nonmutating internal callees. *)
Theory targetPureWalkCallees
Ancestors
  bodyIntCallSource bodyExprPreFacts supportedNames compileVyper loweringShapeProps
  vyperReadOnlySyntax vyperTypeCallGraph supportedStmtTraverse supportedExprTraverse
  supportedProgram supportedExprs exprLowering compileEnv vyperTypeContract list
  exprOracleStorageInterfaces bodyStorageCases vyperInterpreter
  bodyInvSplit bodyInvCodeProps bodyCallSupport vyperContext vyperTypeContractStaticMaps
  compileUnit[qualified]
  vyperTypeContractContext whitelistCheckerDecls vyperTypeSystem
  linkedNsidProps venomFnInstsProofs[qualified] finite_map alist pair option

val _ = Parse.hide "body";

Theorem target_walk_mutability_lookup[local]:
  !tops mut nr rr name args dflts ret body.
    ALL_DISTINCT (supported_function_names tops) /\
    MEM (FunctionDecl Internal mut nr rr name args dflts ret body) tops ==>
    build_func_mutability tops name = mut
Proof
  Induct_on `tops` >- simp[] >>
  Cases_on `h` >>
  simp[supported_function_names_def, build_func_mutability_def] >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac (iffRL MEM_supported_function_names) >>
  rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem target_walk_callee_mutability:
  cenv.ce_func_mutability = build_func_mutability (cx_tops cx) /\
  supported_program (cx_tops cx) /\
  IS_SOME (supported_function_decl (cx_tops cx) (NONE,name) Internal) /\
  ~call_can_mutate cenv (IntCall abstract (NONE,name)) /\
  lookup_callable_function cx.in_deploy name (cx_tops cx) =
    SOME (mut,nr,args,dflts,ret,body) ==>
  mut = View \/ mut = Pure
Proof
  strip_tac >> drule_all supported_internal_callable >> strip_tac >>
  `ALL_DISTINCT (supported_function_names (cx_tops cx))` by
    metis_tac[supported_program_def, supported_declaration_names_unique] >>
  drule_all target_walk_mutability_lookup >> strip_tac >>
  Cases_on `mut` >> gvs[call_can_mutate_def, nsid_to_string_def]
QED

Theorem target_walk_read_only_syntax:
  (!vis mut nr rr fn args dflts ret body.
     MEM (FunctionDecl vis mut nr rr fn args dflts ret body) tops ==>
     function_mutability_ok [(NONE,tops)] vis mut nr dflts body) /\
  supported_program tops /\
  IS_SOME (supported_function_decl tops (NONE,name) Internal) /\
  lookup_callable_function in_deploy name tops =
    SOME (mut,nr,args,dflts,ret,body) /\
  (mut = View \/ mut = Pure) ==>
  EVERY (expr_mutability_ok [(NONE,tops)] View) dflts /\
  stmts_mutability_ok [(NONE,tops)] View body /\
  EVERY (\c. FST c = NONE ==>
             IS_SOME (supported_function_decl tops c Internal)) (int_calls_exprs dflts) /\
  EVERY (\c. FST c = NONE ==>
             IS_SOME (supported_function_decl tops c Internal)) (int_calls_stmts body)
Proof
  strip_tac >> drule_all supported_internal_callable >> strip_tac >>
  `function_mutability_ok [(NONE,tops)] Internal mut nr dflts body` by
    metis_tac[] >>
  (conj_tac
  >- (gvs[function_mutability_ok_def, EVERY_MEM] >>
      metis_tac[expr_target_mutability_view]) >>
  conj_tac
  >- (gvs[function_mutability_ok_def] >> metis_tac[stmt_mutability_view]) >>
  conj_tac >- metis_tac[supported_pure_main_calls |> cj 2] >>
  gvs[supported_function_body_def, body_stmts_safe_iff])
QED

Theorem target_walk_callee_syntax:
  cenv.ce_func_mutability = build_func_mutability (cx_tops cx) /\
  (!vis mut nr rr fn args dflts ret body.
     MEM (FunctionDecl vis mut nr rr fn args dflts ret body) (cx_tops cx) ==>
     function_mutability_ok [(NONE,cx_tops cx)] vis mut nr dflts body) /\
  supported_program (cx_tops cx) /\
  IS_SOME (supported_function_decl (cx_tops cx) (NONE,name) Internal) /\
  ~call_can_mutate cenv (IntCall abstract (NONE,name)) /\
  lookup_callable_function cx.in_deploy name (cx_tops cx) =
    SOME (mut,nr,args,dflts,ret,body) /\
  int_calls_exprs dflts = [] /\ int_calls_stmts body = [] ==>
  EVERY (expr_mutability_ok [(NONE,cx_tops cx)] View) dflts /\
  int_calls_exprs dflts = [] /\ (mut = View \/ mut = Pure) /\
  stmts_mutability_ok [(NONE,cx_tops cx)] View body /\
  int_calls_stmts body = []
Proof
  strip_tac >> drule_all target_walk_callee_mutability >> disch_then assume_tac >>
  drule_all target_walk_read_only_syntax >> simp[]
QED

Theorem target_walk_supported_call_context:
  (!vis mut nr rr fn args dflts ret body.
     MEM (FunctionDecl vis mut nr rr fn args dflts ret body) tops ==>
     function_mutability_ok [(NONE,tops)] vis mut nr dflts body) /\
  supported_program tops /\ module_code NONE = SOME tops /\
  (!src. module_code (SOME src) = NONE) ==>
  !src fn ts. (src = NONE ==>
     IS_SOME (supported_function_decl tops (src,fn) Internal)) /\
     module_code src = SOME ts ==>
    ALOOKUP [(NONE,tops)] src = SOME ts /\
    lookup_callable_function in_deploy fn ts = lookup_callable_function F fn ts /\
    (!mut nr args dflts ret body.
       lookup_callable_function in_deploy fn ts = SOME (mut,nr,args,dflts,ret,body) /\
       (mut = View \/ mut = Pure) ==>
       EVERY (expr_mutability_ok [(NONE,tops)] View) dflts /\
       stmts_mutability_ok [(NONE,tops)] View body /\
       EVERY (\c. FST c = NONE ==>
                  IS_SOME (supported_function_decl tops c Internal)) (int_calls_exprs dflts) /\
       EVERY (\c. FST c = NONE ==>
                  IS_SOME (supported_function_decl tops c Internal)) (int_calls_stmts body))
Proof
  strip_tac >> rpt gen_tac >> Cases_on `src` >> simp[] >> strip_tac >> gvs[] >>
  conj_tac
  >- (Cases_on `supported_function_decl tops (NONE,fn) Internal` >>
      gvs[] >> PairCases_on `x` >>
      imp_res_tac supported_internal_lookup >> simp[lookup_callable_function_def]) >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN assume_tac) >>
  drule_all target_walk_read_only_syntax >> simp[]
QED

Theorem target_walk_mutability_src_result[local]:
  !ts src k rest_map.
    build_func_mutability_src src ts rest_map k = rest_map k \/
    ?vis mut nr rr fn args dflts ret body.
      vis <> External /\ k = nsid_to_string (src,fn) /\
      MEM (FunctionDecl vis mut nr rr fn args dflts ret body) ts /\
      build_func_mutability_src src ts rest_map k = mut
Proof
  Induct >> simp[compileUnitTheory.build_func_mutability_src_def] >>
  Cases >> simp[compileUnitTheory.build_func_mutability_src_def] >> rpt gen_tac >>
  rpt (COND_CASES_TAC >> simp[]) >> metis_tac[]
QED

Theorem target_walk_mutability_mods_result[local]:
  !mods k. build_func_mutability_mods mods k <> Nonpayable ==>
    ?src ts vis nr rr fn args dflts ret body.
      vis <> External /\ k = nsid_to_string (src,fn) /\ MEM (src,ts) mods /\
      MEM (FunctionDecl vis (build_func_mutability_mods mods k)
             nr rr fn args dflts ret body) ts
Proof
  Induct >> simp[compileUnitTheory.build_func_mutability_mods_def] >> PairCases >>
  simp[compileUnitTheory.build_func_mutability_mods_def] >> rpt strip_tac >>
  qspecl_then [`h1`, `h0`, `k`, `build_func_mutability_mods mods`] mp_tac
    target_walk_mutability_src_result >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Theorem target_walk_same_function_key[local]:
  contract_namespaces_ok F mods /\
  MEM (src,ts) mods /\ MEM (FunctionDecl vis mut nr rr fn args dflts ret body) ts /\
  MEM (sid,us) mods /\ MEM (FunctionDecl v m n r nm as' ds rt ss) us /\
  nsid_to_string (src,fn) = nsid_to_string (sid,nm) ==>
  mut = m
Proof
  strip_tac >> fs[contract_namespaces_ok_def] >>
  `!s nm. (?ls v m n r a d rt b. MEM (s,ls) mods /\
       MEM (FunctionDecl v m n r nm a d rt b) ls) ==> ~MEM #"." nm` by
    (fs[EVERY_MEM, FORALL_PROD] >> rpt strip_tac >> res_tac >> gvs[]) >>
  `(src,fn) = (sid,nm)` by (irule nsid_to_string_dot_free_injective >> simp[] >> metis_tac[]) >>
  gvs[] >>
  `ts = us` by (imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> fs[]) >>
  qpat_x_assum `ts = us` SUBST_ALL_TAC >>
  `ALL_DISTINCT (FLAT (MAP (self_member_keys_toplevel sid) us))` by
    (irule contract_keys_module_distinct >> goal_assum (drule_at Any) >> simp[]) >>
  mp_tac (ISPECL [``us:toplevel list``, ``self_member_keys_toplevel (sid:num option)``,
    ``FunctionDecl vis mut nr rr fn args dflts ret body``,
    ``FunctionDecl v m n r fn as' ds rt ss``, ``(sid:num option,fn:identifier)``]
    venomFnInstsProofsTheory.all_distinct_flat_map_unique) >>
  simp[self_member_keys_toplevel_def]
QED

Theorem target_walk_decl_mutability_mods[local]:
  contract_namespaces_ok F mods /\
  MEM (src,ts) mods /\ MEM (FunctionDecl vis mut nr rr fn args dflts ret body) ts /\
  cenv.ce_func_mutability = build_func_mutability_mods mods /\
  ~call_can_mutate cenv (IntCall abstract (src,fn)) ==>
  mut = View \/ mut = Pure
Proof
  simp[call_can_mutate_def] >> strip_tac >> gvs[] >>
  drule target_walk_mutability_mods_result >> strip_tac >>
  `mut = build_func_mutability_mods mods (nsid_to_string (src,fn))` by
    metis_tac[target_walk_same_function_key] >>
  Cases_on `mut` >> gvs[]
QED

Theorem target_walk_callee_lookup_mods:
  contract_inv mods exps ctx cenv cx /\
  check_contract F cx.layouts cx.txn.target mods = SOME art /\
  source_body_call_supported cx (src,name) /\
  ~call_can_mutate cenv (IntCall abstract (src,name)) ==>
  ?ts mut nr args dflts ret ss.
    get_module_code cx src = SOME ts /\ ALOOKUP mods src = SOME ts /\
    lookup_callable_function cx.in_deploy name ts = SOME (mut,nr,args,dflts,ret,ss) /\
    lookup_callable_function F name ts = SOME (mut,nr,args,dflts,ret,ss) /\
    (mut = View \/ mut = Pure)
Proof
  strip_tac >> drule contract_inv_module_codes >> strip_tac >>
  `cenv.ce_func_mutability = build_func_mutability_mods mods` by
    fs[contract_inv_def, cenv_module_pins_mods_def] >>
  drule_then assume_tac check_contract_runtime_namespaces >>
  qpat_x_assum `source_body_call_supported cx (src,name)` mp_tac >>
  simp[source_body_call_supported_def] >>
  disch_then (qx_choose_then `ts` (MAP_EVERY assume_tac o CONJUNCTS)) >>
  `ALOOKUP mods src = SOME ts` by metis_tac[] >>
  `?vis mut nr rr args dflts ret ss.
    (vis = Internal \/ vis = Deploy) /\
    MEM (FunctionDecl vis mut nr rr name args dflts ret ss) ts /\
    lookup_callable_function cx.in_deploy name ts = SOME (mut,nr,args,dflts,ret,ss)` by
    (Cases_on `src`
     >- (fs[supported_linked_callee_def] >>
         qpat_x_assum `IS_SOME (supported_function_decl _ _ Internal)` mp_tac >>
         simp[IS_SOME_EXISTS] >> disch_then (qx_choose_then `decl` assume_tac) >>
         PairCases_on `decl` >> drule supported_internal_lookup >> strip_tac >>
         drule lookup_function_Internal_SOME_MEM >> strip_tac >>
         qexists_tac `Internal` >> simp[lookup_callable_function_def] >> metis_tac[]) >>
     fs[] >> Cases_on `vis` >> gvs[include_fn_sig_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  drule_then assume_tac ALOOKUP_MEM >>
  `mut = View \/ mut = Pure` by metis_tac[target_walk_decl_mutability_mods] >>
  `vis = Internal` by
    (drule_all checked_function_mutability >>
     simp[function_mutability_ok_def] >> metis_tac[]) >>
  `ALL_DISTINCT (FLAT (MAP (fn_sig_keys_toplevel F src) ts))` by
    (irule contract_namespaces_ok_module_fn_sig_keys >> metis_tac[]) >>
  qpat_x_assum `vis = Internal` SUBST_ALL_TAC >>
  drule_all lookup_function_Internal_MEM >> strip_tac >>
  qexistsl_tac [`ts`,`mut`,`nr`,`args`,`dflts`,`ret`,`ss`] >> simp[]
QED

(* Runtime signatures select an Internal declaration even during deployment.
   The same artifact checks the defaults and bodies of all its callees. *)
Theorem target_walk_checked_callee_context_mods:
  check_contract F layouts addr mods = SOME art ==>
  !src fn ts in_deploy.
    (src,fn) IN FDOM art.cta_fn_sigs /\ ALOOKUP mods src = SOME ts ==>
    lookup_callable_function in_deploy fn ts = lookup_callable_function F fn ts /\
    (!mut nr args dflts ret ss.
      lookup_callable_function in_deploy fn ts = SOME (mut,nr,args,dflts,ret,ss) /\
      (mut = View \/ mut = Pure) ==>
      EVERY (expr_mutability_ok mods View) dflts /\ stmts_mutability_ok mods View ss /\
      EVERY (\c. c IN FDOM art.cta_fn_sigs) (int_calls_exprs dflts) /\
      EVERY (\c. c IN FDOM art.cta_fn_sigs) (int_calls_stmts ss))
Proof
  strip_tac >> drule check_contract_artifact_fields >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  `?sg. FLOOKUP art.cta_fn_sigs (src,fn) = SOME sg` by simp[FLOOKUP_DEF] >>
  pop_assum strip_assume_tac >> gvs[FLOOKUP_DRESTRICT_SOME] >>
  drule_all build_contract_type_artifact_fn_sigs_sound >> strip_tac >> gvs[] >>
  `lookup_callable_function in_deploy fn ts =
      SOME (fm,nr,params,dflts,sg.ret_ty,body)` by
    gvs[lookup_callable_function_def, AllCaseEqs()] >>
  drule lookup_callable_function_F_SOME_MEM >> strip_tac >>
  `check_function_body layouts addr mods art src Internal fm nr params dflts sg.ret_ty body` by
    (irule check_contract_function_body_MEM >>
     simp[check_function_body_in_mode_def] >> metis_tac[]) >>
  `(fm = Pure \/ fm = View) ==>
    EVERY (expr_mutability_ok mods View) dflts /\ stmts_mutability_ok mods View body` by
    (disch_tac >> drule_all_then ACCEPT_TAC checked_internal_read_only) >>
  qpat_x_assum `check_function_body _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [check_function_body_def, LET_THM, IS_SOME_EXISTS]) >>
  qpat_assum `well_typed_exprs _ dflts`
    (mp_tac o MATCH_MP (cj 4 well_typed_int_calls_fn_sigs)) >>
  qpat_assum `type_stmts _ _ body = SOME _`
    (mp_tac o MATCH_MP (cj 2 type_stmt_int_calls_fn_sigs)) >>
  simp[defaults_env_def, function_entry_env_fn_sigs] >>
  Cases_on `fm` >> simp[]
QED
