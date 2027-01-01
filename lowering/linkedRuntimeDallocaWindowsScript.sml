(* Linear and grouped lowering use the same window for all function
   bodies. Grouped lowering also compiles omitted defaults. *)
Theory linkedRuntimeDallocaWindows
Ancestors
  runtimePeakMemoryStmtAll runtimePeakMemoryExprAll runtimePeakMemoryExpr
  runtimePeakMemoryPackage runtimePeakMemoryRuntime runtimePeakMemoryCode
  compileUnit compileVyper moduleLowering vyperCompiler stmtLowering
  compileEnv venomInst list pair option defaultDispatchModsRun vyperTypeContract
  packagedInternalLiveness defaultDispatchModsFallback externalReturnSupport
  vyperTypeContractContext constSubstMods defaultDispatchModsGetter vyperTypeSystem
  loweringShapeProps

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

Theorem linked_runtime_stmt_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !ce ty ss st. ce.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_stmts ce NoLoop ty ss st))
Proof
  strip_tac >> drule_all dalloca_windows_compile_stmt_targets_all >> strip_tac >>
  rpt strip_tac >>
  first_x_assum (qspecl_then [`ce`,`NoLoop`,`ty`,`ss`,`st`] mp_tac) >>
  simp[peak_stmt_targets_def]
QED

Theorem linked_runtime_expr_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !ce ty e st. compile_state_ok st ==>
    peak_target_region_step window {} {} st (SND (compile_expr ce ty e st))
Proof
  strip_tac >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (simp[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
  rpt strip_tac >> Cases_on `compile_expr ce ty e st` >> simp[] >>
  metis_tac[runtimePeakMemoryStmtTheory.peak_compile_expr_from_windows]
QED

Theorem linked_compile_env_exit[local]:
  (build_compile_env_unit mods src vis mut name args rt ss tr).ce_ctor_exit_label = NONE
Proof
  simp[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on `vis = Internal` >> simp[]
QED

Theorem linked_runtime_external_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_external_function_body ce args nr key tr vw ss rt st)))
    (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  simp[combinTheory.o_DEF, package_external_fn_unit_def, set_external_package_target_def] >>
  rpt strip_tac >> irule runtime_region_external_body >>
  Cases_on `f7 = NoneT` >>
  simp[update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem linked_internal_package_regions:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st)))
    (MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys mode ilen) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  simp[combinTheory.o_DEF, package_internal_fn_unit_def, set_internal_package_target_def] >>
  rpt strip_tac >> irule packaged_region_internal_body >>
  simp[update_cenv_nonreentrant_def, linked_compile_env_exit]
QED

Theorem linked_runtime_fallback_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  case set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) of
    NONE => T
  | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> peak_target_region_step window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  Cases_on `fb` >> simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  PairCases_on `x` >> simp[package_fallback_fn_unit_def, set_fallback_package_target_def] >>
  rpt strip_tac >> irule runtime_region_fallback_body >>
  Cases_on `x7 = NoneT` >>
  simp[update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem linked_runtime_group_regions[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_target_region_step window {} {} st (SND (compile_expr common.ec_env ct e st))))
    (MAP (package_external_group_unit mods target tr keys) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`window` |-> `window`] linked_runtime_expr_regions) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  Cases_on `NULL f6` >> Cases_on `f7 = NoneT` >>
  simp[package_external_group_unit_def, package_external_fn_unit_def,
       set_external_package_target_def, update_cenv_nonreentrant_def,
       update_cenv_ret_abi_def, linked_compile_env_exit]
QED

Theorem lower_vyper_runtime_unit_dalloca_windows_mods:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  strip_tac >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >>
  strip_tac >> gen_tac >> disch_tac
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
    (irule runtime_grouped_package_region_windows >>
     goal_assum (drule_at (Pat `run_grouped_lowering _ _ _ _ _ = SOME _`)) >>
     goal_assum (drule_at (Pat `MEM _ _`)) >>
     simp[EVERY_MAP, groupedInternalLabelsTheory.package_external_group_unit_labels,
          runtime_linked_internal_descriptor_labels] >>
     drule_all linked_runtime_group_regions >> strip_tac >>
     mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`, `linked_fs` |-> `q`]
       runtime_group_unit_package_rows) >>
     strip_tac >> qexists_tac `rows` >> fs[EVERY_MAP] >>
     conj_tac
     >- (irule (SIMP_RULE (srw_ss()) [EVERY_MAP] linked_internal_package_regions) >> simp[]) >>
     irule linked_runtime_fallback_regions >> simp[]) >>
  irule runtime_ordinary_package_region_windows >>
  goal_assum (drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  goal_assum (drule_at (Pat `MEM _ _`)) >>
  simp[linked_runtime_selector_labels, runtime_linked_internal_descriptor_labels] >>
  metis_tac[linked_runtime_external_regions, linked_internal_package_regions,
            linked_runtime_fallback_regions]
QED

(* Scratch-only candidate for the ordinary INF return allocation window. *)
Theorem lower_vyper_runtime_unit_dalloca_windows_mods_inf_return:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  cheat
QED
