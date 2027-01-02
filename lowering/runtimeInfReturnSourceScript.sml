(* Relate classified unbounded return bodies to the checked source declarations. *)
Theory runtimeInfReturnSource
Ancestors
  fallbackClassification runtimePeakMemoryStmt compileUnit compileVyper compileEnv exprLowering
  vyperAST vyperCalldata vyperTypeContract vyperTypeContractContext
  vyperTypeContractStaticMaps vyperTypeSystem vyperTypeEnvExtension
  constSubstMods defaultDispatchModsGetter externalReturnSupport
  packagedInternalLiveness loweringShapeProps bodyIntCallArgMetadataMods
  exprSimHyps alist list pair option finite_map

val _ = Parse.hide "tops";

Theorem classified_inf_return_body_origin:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,ics) /\
  (MEM (src,(mut,nr,rr,name,args,ds,ret,ss)) exts \/
   fb = SOME (src,(mut,nr,rr,name,args,ds,ret,ss))) /\
  is_inf_bytestring_type ret ==>
  ?tops defaults body.
    ALOOKUP mods src = SOME tops /\ module_allocated layouts addr src tops /\
    MEM (FunctionDecl External mut nr rr name args defaults ret body) tops /\
    ss = subst_consts_stmts_mods (consts_env_mods mods) body
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!tops. ALOOKUP mods src = SOME tops /\ (src = NONE \/ ?key n. src = SOME n /\ MEM (key,n) exps) ==>
     module_allocated layouts addr src tops` by
    (rpt strip_tac >- metis_tac[check_contract_main_module_allocated] >>
     gvs[exports_ok_def, EVERY_MEM, FORALL_PROD] >> res_tac >> gvs[]) >>
  Q.SUBGOAL_THEN `?raw. subst_consts_fn_mods (consts_env_mods mods) raw =
           (mut,nr,rr,name,args,ds,ret,ss) /\
      (MEM (src,raw) (exported_fns mods exps) \/
       (src = NONE /\ (MEM raw (FST (FOLDR classify_function ([],[],NONE,NONE) (main_module mods))) \/
         MEM raw (public_getters (main_module mods)) \/
         FST (SND (SND (FOLDR classify_function ([],[],NONE,NONE) (main_module mods)))) = SOME raw)) \/
       exported_fallback mods exps = SOME (src,raw))`
    (qx_choose_then `raw` (CONJUNCTS_THEN2 assume_tac assume_tac))
  >- (qpat_x_assum `classify_functions_unit _ _ = _` mp_tac >>
     Cases_on `FOLDR classify_function ([],[],NONE,NONE) (main_module mods)` >>
     rename1 `FOLDR classify_function _ _ = rows` >> PairCases_on `rows` >>
     simp[classify_functions_unit_def, LET_THM] >> Cases_on `rows2` >>
     Cases_on `exported_fallback mods exps` >>
     simp[AllCaseEqs(), Excl "MAP_APPEND"] >> strip_tac >>
     gvs[MEM_MAP, MEM_APPEND, Excl "EXISTS_PROD"] >>
     TRY (rename1 `MEM entry (exported_fns _ _)` >> Cases_on `entry` >> gvs[]) >>
     TRY (rename1 `exported_fallback mods exps = SOME entry` >> Cases_on `entry` >> gvs[]) >>
     (fn (asl,g) =>
        let val (_,rhs) = dest_eq (fst (dest_conj (snd (dest_exists g))))
            fun substituted t = same_const ``subst_consts_fn_mods`` (fst (strip_comb t))
            val source = if substituted rhs then rhs else
              lhs (first (fn t => is_eq t andalso substituted (lhs t) andalso
                                   aconv (rand t) rhs) asl)
        in EXISTS_TAC (rand source) (asl,g) end) >> simp[]) >>
  PairCases_on `raw` >> qpat_x_assum `subst_consts_fn_mods _ _ = _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss()) [subst_consts_fn_mods_def]) >>
  `?tops. ALOOKUP mods src = SOME tops /\ module_allocated layouts addr src tops /\
    (MEM (FunctionDecl External raw0 raw1 raw2 raw3 raw4 raw5 raw6 raw7) tops \/
     ?tl. MEM tl tops /\ public_getter_src src tl = SOME (raw0,raw1,raw2,raw3,raw4,raw5,raw6,raw7))`
  suffices_by
    (qpat_x_assum `MEM _ (exported_fns _ _) \/ _` kall_tac >> strip_tac
     >- (qpat_assum `ALOOKUP mods _ = SOME _` (EXISTS_TAC o rand o rhs o concl) >>
         qexistsl_tac [`raw5`,`raw7`] >> gvs[]) >>
     gvs[tagged_getter_source_tuple] >> drule_all return_checked_getter_type >>
     rename1 `is_inf_bytestring_type rtype` >> Cases_on `rtype` >> gvs[] >> Cases_on `b` >>
     gvs[check_value_type_def, assignable_type_def]) >>
  qpat_x_assum `MEM _ (exported_fns _ _) \/ _` strip_assume_tac
  >~ [`MEM (src,_) (exported_fns mods exps)`]
  >- (`!exports. MEM (src,(raw0,raw1,raw2,raw3,raw4,raw5,raw6,raw7)) (exported_fns mods exports) ==>
        ?n tops. ALOOKUP mods (SOME n) = SOME tops /\ MEM (raw3,n) exports /\
          MEM (src,(raw0,raw1,raw2,raw3,raw4,raw5,raw6,raw7)) (exported_fn (SOME n) tops raw3)` by
        (Induct >> simp[exported_fns_def] >> gen_tac >> PairCases_on `h` >>
         simp[exported_fns_def] >> Cases_on `ALOOKUP mods (SOME h1)` >>
         gvs[MEM_APPEND] >> metis_tac[exported_fn_origin]) >>
      metis_tac[exported_fn_origin])
  >~ [`exported_fallback mods exps = SOME _`]
  >- (drule exported_fallback_slot >> strip_tac >>
      drule classify_fold_fallback_mem >> strip_tac >>
      metis_tac[]) >>
  Cases_on `ALOOKUP mods NONE` >> gvs[main_module_def, MEM_public_getters] >>
  TRY (rename1 `public_getter top = SOME _` >> disj2_tac >> qexists_tac `top` >>
       Cases_on `top` >> gvs[public_getter_def, public_getter_src_def] >>
       Cases_on `v` >> gvs[public_getter_def, public_getter_src_def] >> NO_TAC) >>
  disj1_tac >> FIRST [drule classify_fold_external_source, drule classify_fold_fallback_mem] >> simp[]
QED

Theorem return_stmts_satisfy_checked[local]:
  (!env ret s out. type_stmt env ret s = SOME out ==>
    return_stmts_satisfy (\e. ?site_env. site_env.type_defs = env.type_defs /\
      site_env.fn_sigs = env.fn_sigs /\ well_typed_expr site_env e /\
      return_type_widens_to env.type_defs (expr_type e) ret) [s]) /\
  (!env ret ss out. type_stmts env ret ss = SOME out ==>
    return_stmts_satisfy (\e. ?site_env. site_env.type_defs = env.type_defs /\
      site_env.fn_sigs = env.fn_sigs /\ well_typed_expr site_env e /\
      return_type_widens_to env.type_defs (expr_type e) ret) ss)
Proof
  ho_match_mp_tac type_stmt_ind >>
  rw[type_stmt_def, return_stmts_satisfy_def, AllCaseEqs(), IS_SOME_EXISTS, extend_local_def] >>
  imp_res_tac type_stmt_preserve_nonlocal_fields >> gvs[return_stmts_satisfy_def] >>
  metis_tac[]
QED

Theorem classified_inf_return_lowered_types:
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  classify_functions_unit mods exps = (exts,ints,fb,ctor,ics) /\
  (MEM (src,(mut,nr,rr,name,args,ds,ret,ss)) exts \/
   fb = SOME (src,(mut,nr,rr,name,args,ds,ret,ss))) /\
  is_inf_bytestring_type ret /\
  ce.ce_func_return_type = build_func_return_type_mods mods ==>
  return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all classified_inf_return_body_origin >> strip_tac >>
  qpat_x_assum `MEM _ exts \/ fb = SOME _` kall_tac >>
  drule_all (SIMP_RULE (srw_ss()) []
    (Q.INST [`vis` |-> `External`] check_contract_runtime_function_body_MEM)) >>
  simp[check_function_body_def, IS_SOME_EXISTS] >> strip_tac >> fs[] >>
  drule (cj 2 return_stmts_satisfy_checked) >>
  simp[function_entry_env_def, FOLDL_extend_local_args_static, artifact_env_def] >>
  disch_tac >>
  `!P ss. (!e. P e ==> is_bytestring_type (lowered_value_type ce e)) /\
     return_stmts_satisfy P ss ==>
     return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss` by
    (ho_match_mp_tac return_stmts_satisfy_ind >> rw[return_stmts_satisfy_def] >>
     Cases_on `s` >> gvs[] >> TRY (CASE_TAC >> gvs[]) >>
     metis_tac[]) >>
  first_x_assum irule >> goal_assum (drule_at Any) >> simp[] >> rpt strip_tac >>
  `is_bytestring_type (expr_type e)` by
    (Cases_on `ret` >> gvs[] >> Cases_on `b` >>
     gvs[return_type_widens_to_def, is_bytestring_type_def]) >>
  Cases_on `?t abstract key actuals d. e = Call t (IntCall abstract key) actuals d`
  >- (gvs[] >> PairCases_on `key` >>
      gvs[well_typed_expr_def, expr_type_def, lowered_value_type_def] >>
      drule check_contract_artifact_fields >> strip_tac >> gvs[FLOOKUP_DRESTRICT_SOME] >>
      drule_all build_contract_type_artifact_fn_sigs_sound >> strip_tac >>
      drule lookup_callable_function_F_SOME_MEM >> strip_tac >>
      drule_all (SIMP_RULE (srw_ss()) [] (Q.INST [`vis` |-> `Internal`] selected_function_tables)) >>
      strip_tac >> gvs[type_widens_to_def] >> metis_tac[arg_type_fits_bytestring_source]) >>
  irule lowered_value_type_bytestring >> simp[] >> rpt strip_tac >> gvs[]
QED
