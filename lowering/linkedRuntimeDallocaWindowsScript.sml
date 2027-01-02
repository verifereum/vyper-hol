(* Linear and grouped lowering use the same window for all function
   bodies. Grouped lowering also compiles omitted defaults. *)
Theory linkedRuntimeDallocaWindows
Ancestors
  runtimeInfReturnSource[ignore_grammar]
  runtimePeakMemoryStmtAll runtimePeakMemoryExprAll runtimePeakMemoryExpr
  runtimePeakMemoryPackage runtimePeakMemoryRuntime runtimePeakMemoryCode
  compileUnit compileVyper moduleLowering vyperCompiler stmtLowering
  compileEnv venomInst list pair option defaultDispatchModsRun vyperTypeContract
  packagedInternalLiveness defaultDispatchModsFallback externalReturnSupport
  vyperTypeContractContext constSubstMods defaultDispatchModsGetter vyperTypeSystem
  loweringShapeProps

Theorem linked_runtime_stmt_regions_with_runs[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !ce ty ss st. ce.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
    peak_region_with_extend_runs window {} {} st (SND (compile_stmts ce NoLoop ty ss st))
Proof
  strip_tac >> drule_all dalloca_windows_compile_stmt_targets_with_runs >> strip_tac >>
  rpt gen_tac >> disch_then (fn h => map_every assume_tac (CONJUNCTS h)) >>
  first_x_assum (qspecl_then [`ce`,`NoLoop`,`ty`,`ss`,`st`] mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  simp[peak_stmt_targets_def]
QED

Theorem linked_runtime_expr_regions_with_runs[local]:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  !ce ty e st. compile_state_ok st ==>
    peak_region_with_extend_runs window {} {} st (SND (compile_expr ce ty e st))
Proof
  strip_tac >>
  `!ce ty e. preserves_dalloca_windows window (compile_expr ce ty e)` by
    (simp[dalloca_windows_result_state] >>
     mp_tac dalloca_windows_compile_expr_all_mutual >> simp[]) >>
  rpt gen_tac >> disch_tac >> Cases_on `compile_expr ce ty e st` >>
  simp_tac bool_ss [pairTheory.SND] >>
  `preserves_dalloca_windows window (compile_expr ce ty e)` by simp[] >>
  drule_all runtimePeakMemoryStmtTheory.peak_compile_expr_from_windows_with_runs >>
  simp[]
QED

Theorem linked_compile_env_exit[local]:
  (build_compile_env_unit mods src vis mut name args rt ss tr).ce_ctor_exit_label = NONE
Proof
  simp[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY] >>
  Cases_on `vis = Internal` >> simp[]
QED

(* A checked external body returns only source bytestrings where its
   declared return type is unbounded. *)
Theorem linked_checked_return_guard[local]:
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    classify_functions_unit mods exps = (exts,ints,fallback,ctor,ics) /\ (MEM (src,(mut,nr,rr,name,args,ds,ret,ss)) exts \/ fallback = SOME (src,(mut,nr,rr,name,args,ds,ret,ss))))) /\
  ce.ce_func_return_type = build_func_return_type_mods mods /\
  (is_inf_bytestring_type ty ==> ty = ret) ==>
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type ty /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k)))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  Cases_on `!chunk k. window chunk k` >- asm_rewrite_tac [] >>
  DISJ2_TAC >> disch_then strip_assume_tac >>
  `ret = ty` by metis_tac[] >> qpat_x_assum `ret = ty` SUBST_ALL_TAC >>
  qpat_x_assum `_ \/ _` mp_tac >> asm_rewrite_tac [] >>
  disch_then (map_every assume_tac o CONJUNCTS) >> asm_rewrite_tac [] >>
  irule classified_inf_return_lowered_types >> asm_rewrite_tac [] >> metis_tac[]
QED

val linked_package_rws = [package_external_fn_unit_def, set_external_package_target_def,
  package_fallback_fn_unit_def, set_fallback_package_target_def,
  update_cenv_nonreentrant_def, update_cenv_ret_abi_def, linked_compile_env_exit];

Theorem linked_external_package_guard:
  set_external_package_target target (package_external_fn_unit mods tr keys f) =
    (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) /\
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    classify_functions_unit mods exps = (exts,ints,fallback,ctor,ics) /\ MEM f exts)) ==>
  ce.ce_ctor_exit_label = NONE /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case rt of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k)))
Proof
  PairCases_on `f` >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `ce.ce_ctor_exit_label = NONE /\ f8 = ss /\
   ce.ce_func_return_type = build_func_return_type_mods mods /\
   (is_inf_bytestring_type (case rt of SOME t => t | NONE => BaseT BoolT) ==> (case rt of SOME t => t | NONE => BaseT BoolT) = f7)` by
    (qpat_x_assum `set_external_package_target _ _ = _` mp_tac >> Cases_on `f7 = NoneT` >>
     simp linked_package_rws >> strip_tac >>
     gvs[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `f8 = ss` SUBST_ALL_TAC >>
  match_mp_tac (Q.INST [`src` |-> `f0`, `mut` |-> `f1`, `nr` |-> `f2`, `rr` |-> `f3`,
    `name` |-> `f4`, `args` |-> `f5`, `ds` |-> `f6`, `ret` |-> `f7`] linked_checked_return_guard) >>
  asm_rewrite_tac [] >> metis_tac[]
QED

Theorem linked_fallback_package_guard:
  set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) =
    SOME (ce,pay,nr,key,trans,view,ss,rt) /\
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    classify_functions_unit mods exps = (exts,ints,fallback,ctor,ics) /\ fb = fallback)) ==>
  ce.ce_ctor_exit_label = NONE /\
  ((!chunk k. window chunk k) \/
   ((is_inf_bytestring_type (case rt of SOME t => t | NONE => BaseT BoolT) /\
     ~ce.ce_raw_return /\
     (case ce.ce_return_pc of
        SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
    return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
    (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k)))
Proof
  Cases_on `fb` >- simp linked_package_rws >>
  PairCases_on `x` >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `ce.ce_ctor_exit_label = NONE /\ x8 = ss /\
   ce.ce_func_return_type = build_func_return_type_mods mods /\
   (is_inf_bytestring_type (case rt of SOME t => t | NONE => BaseT BoolT) ==> (case rt of SOME t => t | NONE => BaseT BoolT) = x7)` by
    (qpat_x_assum `set_fallback_package_target _ _ = _` mp_tac >> Cases_on `x7 = NoneT` >>
     simp linked_package_rws >> strip_tac >>
     gvs[build_compile_env_unit_def, pairTheory.ELIM_UNCURRY]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `x8 = ss` SUBST_ALL_TAC >>
  match_mp_tac (Q.INST [`src` |-> `x0`, `mut` |-> `x1`, `nr` |-> `x2`, `rr` |-> `x3`,
    `name` |-> `x4`, `args` |-> `x5`, `ds` |-> `x6`, `ret` |-> `x7`] linked_checked_return_guard) >>
  asm_rewrite_tac [] >> metis_tac[]
QED

Theorem linked_group_package:
  (package_external_group_unit mods target tr keys f = ExternalSingle sel pkg ==>
   set_external_package_target target (package_external_fn_unit mods tr keys f) = pkg) /\
  (package_external_group_unit mods target tr keys f = ExternalDefaults c entries specs off ==>
   ?lbl args cds.
     set_external_package_target target (package_external_fn_unit mods tr keys f) =
       (lbl,c.ec_env,args,cds,c.ec_payable,c.ec_nonreentrant,c.ec_nkey,c.ec_transient,
        c.ec_view,c.ec_body,c.ec_return))
Proof
  PairCases_on `f` >> Cases_on `NULL f6` >> simp[package_external_group_unit_def] >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[]
QED

fun linked_package_guard_tac guard =
  first_assum (fn h => mp_tac (PART_MATCH (lhand o lhand) guard (concl h))) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> metis_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS);

fun linked_reduce_tac rws =
  CONV_TAC (TOP_DEPTH_CONV (FIRST_CONV (BETA_CONV :: map REWR_CONV (List.concat (map CONJUNCTS rws)))));

val linked_region_tac =
  disch_then (assume_tac o SIMP_RULE bool_ss [EVERY_MEM]) >>
  simp_tac bool_ss [EVERY_MEM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
  first_assum ACCEPT_TAC;

fun linked_body_tac stmts =
  qx_genl_tac [`body_env`, `body_ty`, `body_start`] >>
  disch_then (fn h => map_every assume_tac (CONJUNCTS h)) >>
  first_x_assum (qspecl_then [`body_env`, `body_ty`, stmts, `body_start`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> linked_region_tac;

Theorem linked_runtime_external_regions_with_runs:
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    classify_functions_unit mods exps = (exts,ints,fallback,ctor,ics) /\ EVERY (\f. MEM f exts) fs)) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\(k,ce,args,cds,pay,nr,key,tr,vw,ss,rt).
    !st. compile_state_ok st ==> peak_region_with_extend_runs window {} {} st
      (SND (compile_external_function_body ce args nr key tr vw ss rt st)))
    (MAP (set_external_package_target target o package_external_fn_unit mods tr keys) fs)
Proof
  disch_then (CONJUNCTS_THEN2 (assume_tac o SIMP_RULE bool_ss [EVERY_MEM]) strip_assume_tac) >>
  mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions_with_runs) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp_tac bool_ss [EVERY_MAP, EVERY_MEM, combinTheory.o_THM] >> qx_gen_tac `f` >> strip_tac >>
  qabbrev_tac `p = set_external_package_target target (package_external_fn_unit mods tr keys f)` >>
  PairCases_on `p` >>
  qpat_x_assum `Abbrev _` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  linked_package_guard_tac linked_external_package_guard >>
  mp_tac (Q.INST [`ce` |-> `p1`, `args` |-> `p2`, `nr` |-> `p5`, `key` |-> `p6`, `tr` |-> `p7`,
      `view` |-> `p8`, `fbody` |-> `p9`, `ret` |-> `p10`] runtime_region_external_body_with_runs) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      linked_body_tac `p9`) >>
  linked_region_tac
QED

Theorem linked_internal_package_regions_with_runs:
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\(k,ce,ps,buf,nr,key,tr,vw,ctor,im,ss,rt).
    !st. compile_state_ok st ==> peak_region_with_extend_runs window {} {} st
      (SND (compile_internal_function ce ps buf nr key tr vw ctor im ss rt st)))
    (MAP (set_internal_package_target target o package_internal_fn_unit mods tr keys mode ilen) fs)
Proof
  strip_tac >> mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions_with_runs) >>
  asm_rewrite_tac[] >> strip_tac >>
  simp[EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> PairCases_on `f` >>
  simp[combinTheory.o_DEF, package_internal_fn_unit_def, set_internal_package_target_def] >>
  strip_tac >> gen_tac >> disch_tac >>
  qmatch_goalsub_abbrev_tac `compile_internal_function env ps buf nr key tr view mode im f8 ret st` >>
  mp_tac (Q.INST [`ce` |-> `env`, `params` |-> `ps`, `buf` |-> `buf`,
      `nr` |-> `nr`, `key` |-> `key`, `tr` |-> `tr`, `view` |-> `view`,
      `ctor_mode` |-> `mode`, `ilen` |-> `im`, `fbody` |-> `f8`, `ret` |-> `ret`,
      `window` |-> `window`] packaged_region_internal_body_with_runs) >>
  (impl_tac >-
    (`env.ce_ctor_exit_label = NONE` by
       simp[Abbr `env`, update_cenv_nonreentrant_def, linked_compile_env_exit] >>
     asm_rewrite_tac[] >> linked_body_tac `f8`)) >>
  disch_then (qspec_then `st` mp_tac) >> simp[EVERY_MEM] >>
  strip_tac >> first_assum ACCEPT_TAC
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
  strip_tac >> mp_tac linked_internal_package_regions_with_runs >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]
QED

Theorem linked_runtime_fallback_regions_with_runs:
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    classify_functions_unit mods exps = (exts,ints,fallback,ctor,ics) /\ fb = fallback)) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  case set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb) of
    NONE => T
  | SOME (ce,pay,nr,key,tr,vw,ss,rt) =>
    !st. compile_state_ok st ==> peak_region_with_extend_runs window {} {} st
      (SND (compile_fallback_body ce pay nr key tr vw ss rt st))
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions_with_runs) >>
  asm_rewrite_tac[] >> strip_tac >>
  Cases_on `set_fallback_package_target target (package_fallback_fn_unit mods tr keys fb)` >>
  simp_tac bool_ss [optionTheory.option_case_def] >> PairCases_on `x` >>
  linked_package_guard_tac linked_fallback_package_guard >>
  mp_tac (Q.INST [`ce` |-> `x0`, `pay` |-> `x1`, `nr` |-> `x2`, `key` |-> `x3`, `tr` |-> `x4`,
      `view` |-> `x5`, `fbody` |-> `x6`, `ret` |-> `x7`] runtime_region_fallback_body_with_runs) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >> qx_genl_tac [`body_ty`, `body_start`] >>
      disch_then (fn h => map_every assume_tac (CONJUNCTS h)) >>
      first_x_assum (qspecl_then [`x0`, `body_ty`, `x6`, `body_start`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> linked_region_tac) >>
  simp_tac bool_ss [TypeBase.case_def_of ``:'a # 'b``]
QED

Theorem linked_runtime_group_regions_with_runs:
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps /\
    classify_functions_unit mods exps = (exts,ints,fallback,ctor,ics) /\ EVERY (\f. MEM f exts) fs)) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) ==>
  EVERY (\g. case g of
    ExternalSingle sel (k,ce,args,cds,pay,nr,key,trans,view,ss,rt) =>
      ce.ce_ctor_exit_label = NONE /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type (case rt of
              SOME t => t | NONE => BaseT BoolT) /\
         ~ce.ce_raw_return /\
         (case ce.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type ce e)) ss /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
      (!env ty st. env.ce_func_defaults = ce.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. window chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) ss /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
        peak_region_with_extend_runs window {} {} st (SND (compile_stmts env NoLoop ty ss st)))
  | ExternalDefaults common entries specs offset =>
      common.ec_env.ce_ctor_exit_label = NONE /\
      ((!chunk k. window chunk k) \/
       ((is_inf_bytestring_type (case common.ec_return of
              SOME t => t | NONE => BaseT BoolT) /\
         ~common.ec_env.ce_raw_return /\
         (case common.ec_env.ce_return_pc of
            SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
        return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type common.ec_env e)) common.ec_body /\
        (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) /\
      (!env ty st. env.ce_func_defaults = common.ec_env.ce_func_defaults /\
        env.ce_ctor_exit_label = NONE /\ compile_state_ok st /\
        ((!chunk k. window chunk k) \/
         ((is_inf_bytestring_type ty /\
           ~env.ce_raw_return /\
           (case env.ce_return_pc of
              SOME (MemLoc _ _) => F | SOME (PtrVar _ _) => F | _ => T)) ==>
          return_stmts_satisfy (\e. is_bytestring_type (lowered_value_type env e)) common.ec_body /\
          (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k))) ==>
        peak_region_with_extend_runs window {} {} st (SND (compile_stmts env NoLoop ty common.ec_body st))) /\
      (!e ct st. MEM e (MAP (\(_,_,d). d) specs) /\ compile_state_ok st ==>
        peak_region_with_extend_runs window {} {} st (SND (compile_expr common.ec_env ct e st))))
    (MAP (package_external_group_unit mods target tr keys) fs)
Proof
  disch_then (CONJUNCTS_THEN2 (assume_tac o SIMP_RULE bool_ss [EVERY_MEM]) strip_assume_tac) >>
  mp_tac (Q.INST [`window` |-> `window`] linked_runtime_stmt_regions_with_runs) >>
  asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`window` |-> `window`] linked_runtime_expr_regions_with_runs) >>
  asm_rewrite_tac[] >> strip_tac >>
  linked_reduce_tac [EVERY_MAP, EVERY_MEM] >> qx_gen_tac `f` >> strip_tac >>
  Cases_on `package_external_group_unit mods target tr keys f` >>
  linked_reduce_tac [TypeBase.case_def_of ``:external_group``]
  >- (rename1 `_ = ExternalSingle _ pkg` >> PairCases_on `pkg` >>
      drule (cj 1 linked_group_package) >> disch_then assume_tac >>
      linked_package_guard_tac linked_external_package_guard >>
      linked_reduce_tac [TypeBase.case_def_of ``:'a # 'b``] >>
      conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
      linked_body_tac `pkg9`) >>
  rename1 `_ = ExternalDefaults common entries specs offset` >>
  drule (cj 2 linked_group_package) >> strip_tac >>
  linked_package_guard_tac linked_external_package_guard >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- linked_body_tac `common.ec_body` >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`common.ec_env`, `ct`, `e`, `st`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> linked_region_tac
QED

val linked_classified = Q.INST [`exts` |-> `q`, `ints` |-> `r0`, `fallback` |-> `r1`,
  `ctor` |-> `r2`, `ics` |-> `r3`];

val linked_alternative_tac =
  conj_tac >- (rpt (qpat_x_assum `(!chunk k. _) \/ _` strip_assume_tac) >> asm_simp_tac bool_ss [EVERY_MEM]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC;

val linked_accept_tac =
  disch_then (assume_tac o SIMP_RULE (srw_ss()) [EVERY_MAP, EVERY_MEM]) >>
  simp_tac (srw_ss()) [EVERY_MAP, EVERY_MEM] >> first_assum ACCEPT_TAC;

val linked_fallback_regions_tac =
  mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
    `keys` |-> `K global_nonreentrant_slot`, `fb` |-> `r1`]
    (linked_classified linked_runtime_fallback_regions_with_runs)) >>
  impl_tac >- linked_alternative_tac >> linked_accept_tac;

Theorem lower_vyper_runtime_unit_dalloca_windows_mods_with_runs:
  ((!chunk k. window chunk k) \/
   ((!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
    check_contract F layouts addr mods = SOME art /\
    exports_ok layouts addr mods exps)) /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    if track then function_dalloca_windows_with_extend_runs window fn
    else function_dalloca_windows window fn
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qpat_x_assum `lower_vyper_runtime_unit_mods _ _ _ = _` mp_tac >>
  Cases_on `classify_functions_unit mods exps` >> PairCases_on `r` >>
  simp[lower_vyper_runtime_unit_mods_def, AllCaseEqs()] >>
  strip_tac >> gen_tac >> disch_tac >>
  `function_dalloca_windows_with_extend_runs window fn` suffices_by
    (simp_tac bool_ss [] >> Cases_on `track` >> simp[]) >>
  simp_tac bool_ss []
  >~ [`run_grouped_lowering _ _ _ _ _ = SOME _`] >-
    (irule (SIMP_RULE bool_ss [] (Q.INST [`track` |-> `T`] runtime_grouped_package_region_windows)) >>
     goal_assum (drule_at (Pat `run_grouped_lowering _ _ _ _ _ = SOME _`)) >>
     goal_assum (drule_at (Pat `MEM _ _`)) >>
     simp[EVERY_MAP, groupedInternalLabelsTheory.package_external_group_unit_labels,
          runtime_linked_internal_descriptor_labels] >>
     mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
       `keys` |-> `K global_nonreentrant_slot`, `linked_fs` |-> `q`]
       runtime_group_unit_package_rows) >>
     strip_tac >> qexists_tac `rows` >> fs[EVERY_MAP] >>
     (rpt conj_tac
     >- (mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
          `keys` |-> `K global_nonreentrant_slot`, `fs` |-> `q`, `window` |-> `window`]
          (linked_classified linked_runtime_group_regions_with_runs)) >>
         impl_tac >- linked_alternative_tac >>
         simp[EVERY_MAP, EVERY_MEM] >> strip_tac >> gen_tac >> disch_tac >>
         first_x_assum drule >>
         Cases_on `package_external_group_unit mods rp.rpol_target T
           (K global_nonreentrant_slot) x` >> simp[IMP_CONJ_THM, FORALL_AND_THM] >> strip_tac >> simp[])
     >- (irule (SIMP_RULE (srw_ss()) [EVERY_MAP] linked_internal_package_regions_with_runs) >> simp[]) >>
     linked_fallback_regions_tac)) >>
  irule (SIMP_RULE bool_ss [] (Q.INST [`track` |-> `T`] runtime_ordinary_package_region_windows)) >>
  goal_assum (drule_at (Pat `run_lowering _ _ _ _ _ _ _ _ _ _ = SOME _`)) >>
  goal_assum (drule_at (Pat `MEM _ _`)) >>
  simp[EVERY_MAP, linked_runtime_selector_labels, runtime_linked_internal_descriptor_labels] >>
  rpt conj_tac >>
  FIRST [
    mp_tac (Q.INST [`target` |-> `rp.rpol_target`, `tr` |-> `T`,
      `keys` |-> `K global_nonreentrant_slot`, `fs` |-> `q`]
      (linked_classified linked_runtime_external_regions_with_runs)) >>
      impl_tac >- linked_alternative_tac >> linked_accept_tac,
    irule (SIMP_RULE (srw_ss()) [EVERY_MAP] linked_internal_package_regions_with_runs) >>
      simp[EVERY_MEM] >> NO_TAC,
    linked_fallback_regions_tac]
QED

Theorem lower_vyper_runtime_unit_dalloca_windows_mods:
  (!chunk k. inf_return_dalloca_chunk chunk k ==> window chunk k) /\
  check_contract F layouts addr mods = SOME art /\
  exports_ok layouts addr mods exps /\
  (!chunk. raw_call_dalloca_chunk chunk 1 ==> window chunk 1) /\
  (!chunk. create_copy_dalloca_chunk chunk 5 ==> window chunk 5) /\
  (!chunk. create_blueprint_dalloca_chunk chunk 1 ==> window chunk 1) /\
  lower_vyper_runtime_unit_mods mods exps rp = SOME unit ==>
  !fn. MEM fn unit.cu_context.ctx_functions ==>
    function_dalloca_windows window fn
Proof
  strip_tac >>
  mp_tac (SIMP_RULE bool_ss [] (Q.INST [`track` |-> `F`]
    lower_vyper_runtime_unit_dalloca_windows_mods_with_runs)) >>
  asm_rewrite_tac []
QED
