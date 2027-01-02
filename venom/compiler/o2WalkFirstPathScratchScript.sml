(*
 * Scratch: the walk caller at equal contexts across the forwarding pair,
 * o2_walk_src_inv_from_lowering_context_eq, with every text it rests on.
 * The texts stood in o2WalkSrcInv, which keeps the rest and cites this
 * theory; they are verbatim.  A quotation both theories read is written in
 * both.
 *)
Theory o2WalkFirstPathScratch
Ancestors
  o2ReachablePtr[qualified] o2SimplifyCfgPtr[qualified]
  o2LoweredWordKindScratch o2LoweredGeneratorsScratch
  loweringWriteRoot[qualified] o2LoweredWalkInput[qualified] o2LoweredWalkShape[qualified]
  loweringInvokeIndex[qualified]
  loweringShapeProps[qualified] packagedInternalLiveness[qualified] defaultDispatchModsGetter[qualified]
  vyperReadOnlySyntax[qualified] publicGetterProps[qualified] constSubstCorrect[qualified] compileUnitPackageShape
  loweringShapeSource loweringShapeDefs compileVyper constSubstMods[qualified]
  linkedRawUnitShape[qualified] unitLabelMapEmpty[qualified]
  contextRawReachable[qualified] fcgCorrectnessProof[qualified] functionInlinerSiteShape[qualified]
  frameCfgBoundary[qualified] allocaFrontierBound[qualified] frameActivationSeparation[qualified]
  ctorDeployMemoryFrontier[qualified] allocaFrontierRoom[qualified] ctxLookupAgree[qualified]
  fcgPruning[qualified] functionInlinerOrigin[qualified] contextCodegenRel[qualified]
  unitShapeDefs[qualified] firstRepeatPhi[qualified] functionInlinerPtrCheck[qualified]
  functionInlinerWriteParams[qualified] firstRepeatNonassignOutputs[qualified]
  allocaBudgetProps[qualified] o1PassLift[qualified,ignore_grammar] o1CodeEndCfgRounds
  o1CodeEndCfgCollapse simplifyCfgControl simplifyCfgSimTools
  simplifyCfgShapeCore simplifyCfgStaticInterface simplifyCfgDefs[qualified,ignore_grammar]
  simplifyCfgLabelProps[qualified,ignore_grammar] o1SimplifyCfgStageUpto[qualified,ignore_grammar]
  o2DallocaRootIsolationDefs
  o2PtrRowBase o2PtrRow taintAgreeReadWindow o2PtrRunDriver o2FunctionInlinerContract
  functionInlinerContract o2PassContract o1PassContract o1ContractSimplifyCfg
  ptrDiscipline unitMemInv unitTransformDefs lowerDloadDefs staticLayoutDefs
  vyperCompiler compileUnit linkedUnitMemory vyperTypeContract venomCompilerWf
  venomPipelineRunner venomPipelineRunnerProps fcgDefs venomWf venomInst
  o1PipelineCompose o1ComposeSupport ctorDeployShapeMods runtimeUnitShapeMods
  irSupply o1ContractSimplifyCfgSrcStatic ricfWordKindTrial functionInlinerSiteInv
  callLayoutDefs simplifyCfgPhiProps list readonlyMemoryArgsSound readonlyMemoryArgsDefs
  finite_map pred_set alist indexedLists rich_list While venomFnInstsProofs
  invokeCopyFwdCommonDefs invokeCopyFwdTransport readonlyMemoryArgsOrigin dfgAnalysisProps
  internalReturnCopyFwdPlan internalReturnCopyFwdDefs memLocDefs firstRepeatPhi
  internalReturnCopyFwdProofs internalReturnCopyFwdSim passSharedDefs o1FnScheduleDecompHelpers
  readonlyInvokeCopyFwdPlan readonlyInvokeCopyFwdDefs dfgCorrectnessProof
  pointerClosure pointerConfinedDefs basePtrDefs mmDfgProofs venomInstIdsProps
  readonlyInvokeCopyFwdReadonlyPositions
  functionInlinerScopedGuard functionInlinerRestoreContract
  functionInlinerScopedPassFold functionInlinerSitePtr functionInlinerScopedCountDefs
  functionInlinerSiteRun functionInlinerRestoreDiscipline dretDesugarDefs functionInlinerOutputPrune
  o1SafeUpto[qualified,ignore_grammar] exprSimHypsDefs[qualified,ignore_grammar]
  memSafeRun[qualified,ignore_grammar]
  loweringBudgetAccountCodes[qualified,ignore_grammar]
  loweringBudgetDallocaWindows[qualified,ignore_grammar]
  runtimePeakMemoryCode[qualified,ignore_grammar]
  dallocaCreateGeometry[qualified,ignore_grammar]

val lowering_succeeds = ``
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME unit``

(* The pointer-parameter map the lowering's own check uses
   (lowering_context_fn_ptr_ok). *)
val lowered_pmap = ``\nm. set (ctx_ptr_param_list (unit : compilation_unit).cu_context nm)``

(* The fixed region below the allocas: the immutables at deploy, none at
   runtime. *)
val lowered_lo = ``if deploy then imm_len_mods mods else 0``

val lowering_premises = ``
  ^lowering_succeeds /\
  check_contract deploy layouts addr mods = SOME art /\ unit_wf unit``

(* The run facts the O1 tops hand the pipeline for the lowered unit
   (call_focus_callback_inputs at runtime, linked_correct_exit_memory_goal
   at deploy), from lower_vyper_unit_run_facts_mods below. *)
val lowered_run_facts = ``
  raw_unit_memory_ok unit.cu_context vs /\
  ptr_discipline F ^lowered_lo unit.cu_context vs /\
  taint_within F D unit.cu_context vs /\
  mem_inv dload_offset_ok unit.cu_context vs /\
  mem_inv dload_headroom_ok unit.cu_context vs``

(* The sixth run fact of the lowered unit, from
   lower_vyper_unit_run_facts_mods (o2WalkSrcInv).  o2_lowered_chain does not
   ask it; o2_pre_inline_dload_in_section carries it to the inliner's input. *)
val lowered_in_section = ``
  mem_inv (\ctx fn inst s. memSafeRun$inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
    unit.cu_context vs``

(* The room of the inliner's output C over the start state.  The first line is
   o2_fmp_room_check o2_dynamic_fmp_reserve
     (unit_alloca_budget (reachable_ctx C)) C
   (o2CompileEntry, not on this head) with both definitions unfolded. *)
fun output_room C = ``
  case global_reserved_end (^C).ctx_global_reserved 0 of
    NONE => F
  | SOME reserved =>
      reserved + unit_alloca_budget (functionInlinerContract$reachable_ctx ^C) +
        32 * ctx_dload_count ^C + (2 ** 64 * 2 ** 64 + 2 ** 128) < 2 ** 254 /\
      vs.vs_alloca_next <= reserved /\
      reserved + unit_alloca_budget (functionInlinerContract$reachable_ctx ^C) +
        32 * ctx_dload_count ^C <= w2n vs.vs_initial_fmp``

(* The start-state bounds of the peak-memory texts. *)
val start_bounds = ``
  w2n vs.vs_initial_fmp + 2 ** 64 * 2 ** 64 < 2 ** 254 /\
  LENGTH vs.vs_call_ctx.cc_calldata < 2 ** 64 /\
  LENGTH vs.vs_outcomes < 2 ** 64 /\
  loweringBudgetAccountCodes$account_code_lengths_ok vs.vs_accounts /\
  exprSimHypsDefs$outcomes_accounts_typed (SOME vs.vs_outcomes)``

(* The run conjuncts of src_inv_of at fixed region lo. *)
fun run_conj C = ``
  mem_inv raw_mem_ok ^C vs /\ ptr_run_ok F lo ^C vs /\ taint_within F D ^C vs /\
  mem_inv dload_offset_ok ^C vs /\ mem_inv dload_headroom_ok ^C vs``

fun every_both pred C = ``
  EVERY (\fn. ^pred P fn /\ ^pred P (reachable_fn fn)) (^C).ctx_functions``

(* The check's pointer row and the equality line on the same map P. *)
fun ptr_eq_row C = ``
  ^(every_both ``fn_ptr_ok`` C) /\ ^(every_both ``no_ptr_eq`` C)``

fun fn_ptr_ok_carry C C' = ``
  !P. ^(every_both ``fn_ptr_ok`` C) ==> ^(every_both ``fn_ptr_ok`` C')``

(* What the chain carries between stages, at one map P. *)
fun chain C = ``o1_src_inv D ^C vs /\ ^(ptr_eq_row C)``

(* Each function's reachable part, the form SimplifyCFG's output agrees with. *)
fun reach_fns C = ``functionInlinerContract$reachable_ctx ^C with ctx_functions updated_by MAP reachable_fn``

(* The write set the pointer judgment is carried at: the write-reaching
   positions of the lowered functions' reachable parts, within the lowered
   map.  SimplifyCFG's output keeps exactly those parts, so the pair's input
   analysis is read against the same code. *)
val lowered_w =
  ``\nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
             ^(reach_fns ``unit.cu_context``) nm) INTER ^lowered_pmap nm``

(* The O2 entry's instruction-count test, o2_unit_inst_count_check, per
   function: every function, not only reachable ones.  One antecedent for the
   PARAM order fact and the inliner guard's entry-length part. *)
fun inst_count_bound C = ``
  !fn. MEM fn (^C).ctx_functions ==> LENGTH (fn_insts fn) < dimword (:256)``

val pair_stage = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]``

(* ===== Lowered unit ===== *)

(* Landed route: ptr_ok_check_sound over lowering_context_ok
   (lower_vyper_*_unit_raw_shape_mods), as in deploy_raw_entry_context_facts. *)
Theorem o2_lowered_fn_ptr_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^lowering_premises /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    fn_ptr_ok ^lowered_pmap fn
Proof
  rpt gen_tac >> strip_tac >>
  `lowering_context_ok unit.cu_context` by
    (Cases_on `deploy` >> gvs[]
     >- (drule linkedRawUnitShapeTheory.lower_vyper_deploy_unit_raw_shape_mods >> simp[]) >>
     drule linkedRawUnitShapeTheory.lower_vyper_runtime_unit_raw_shape_mods >> simp[]) >>
  `ptr_ok_check unit.cu_context` by fs[lowering_context_ok_def] >>
  drule ptrOkCheckTheory.ptr_ok_check_sound >>
  simp[EVERY_MEM] >> disch_then drule >> gvs[]
QED

(* Typed as in lowering_premises: exports_ok alone leaves the layouts
   polymorphic. *)
fun premise_var tm nm =
  first (fn v => fst (dest_var v) = nm) (free_vars tm)

(* lowering_premises at the address type, which the typing of the getters
   under the word-kind row needs.  Readers: that row and its citers. *)
val address_premises =
  inst [type_of (premise_var lowering_premises "addr") |-> ``:address``]
    lowering_premises

val checked_exports =
  ``exports_ok ^(premise_var address_premises "layouts") addr mods
      ^(premise_var address_premises "exps")``

(* ===== The equality line ===== *)

(* The runtime and the deploy lowering both test it and answer NONE without
   it.  Reader: public_getters_typed (o2LoweredWordKindScratch), whose premise it is. *)
Theorem lower_vyper_unit_mods_no_neg_exp:
  !deploy mods exps rp runtime_bc unit.
    ^lowering_succeeds ==>
    EVERY (no_neg_exp_expr o SND) (consts_env_mods mods)
Proof
  rpt gen_tac >> Cases_on `classify_functions_unit mods exps` >>
  rename1 `classify_functions_unit _ _ = classified` >>
  PairCases_on `classified` >> Cases_on `deploy` >>
  simp[lower_vyper_runtime_unit_mods_def, lower_vyper_deploy_unit_mods_def,
       AllCaseEqs(), combinTheory.o_DEF]
QED


val _ = Parse.hide "body";

val env_ok = ``
  (!id t. FLOOKUP env.var_types id = SOME t ==>
     well_formed_type env.type_defs t) /\
  (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
     cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
  (!fid ds d. fid IN FDOM env.fn_sigs /\
     ALOOKUP cenv.ce_func_defaults (nsid_to_string fid) = SOME ds /\
     MEM d ds ==>
     ?denv. denv.fn_sigs = env.fn_sigs /\
       (!id t. FLOOKUP denv.var_types id = SOME t ==>
          well_formed_type denv.type_defs t) /\
       well_typed_expr denv d)``
fun env_ok_at ce = subst [``cenv : compile_env`` |-> ce] env_ok
fun body_typed ce ret body = ``
  acyclic_struct_metadata (^ce).ce_struct_fields /\
  ?env rt. IS_SOME (type_stmts env rt ^body) /\
     (rt = (case ^ret of SOME t => t | NONE => BaseT BoolT) \/ rt = NoneT) /\
     ^(env_ok_at ce)``

val cenv = ``cenv : compile_env``
val ret = ``ret : type option``
val body = ``body : stmt list``

fun default_typed ce = ``
  ?env. well_typed_expr env (e : expr) /\ ^(env_ok_at ce)``

val external_typed = ``
  \(lbl:string, cenv:compile_env,
    pos_args:(string # bool # bool # num # abi_dec_info) list, min_cds:num,
    pay:bool, nr:bool, nkey:num, ut:bool, iv:bool, body:stmt list,
    ret:type option). ^(body_typed cenv ret body)``

val internal_typed = ``
  \(lbl:string, cenv:compile_env, params:(string # bool) list, rb:bool,
    nr:bool, nkey:num, ut:bool, iv:bool, ctor:bool, imm:num, body:stmt list,
    ret:type option). ^(body_typed cenv ret body)``

val fallback_typed = ``
  \(cenv:compile_env, pay:bool, nr:bool, nkey:num, ut:bool, iv:bool,
    body:stmt list, ret:type option). ^(body_typed cenv ret body)``

val group_typed = ``
  \g. case g of
        ExternalSingle sel package => ^external_typed package
      | ExternalDefaults common entries specs offset =>
          ^(body_typed ``common.ec_env`` ``common.ec_return`` ``common.ec_body``) /\
          EVERY (\(name:string,ty:type,e). ^(default_typed ``common.ec_env``)) specs``

val internals_ok = ``
  EVERY (internal_fn_shape_mode_ok F) internal_fns /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
  EVERY ^internal_typed internal_fns``
val classified = ``classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)``

(* Typed as the classification has them; the packagers alone are
   polymorphic. *)
fun classified_var nm =
  first (fn v => fst (dest_var v) = nm) (free_vars classified)
val exts = classified_var "exts"
val ints = classified_var "ints"
val fb = classified_var "fb"

val nkeys = ``K global_nonreentrant_slot : string -> num``

val runtime_externals = ``
  MAP (set_external_package_target rp.rpol_target o
       package_external_fn_unit mods T ^nkeys) ^exts``

val runtime_groups = ``
  MAP (package_external_group_unit mods rp.rpol_target T ^nkeys) ^exts``

val runtime_internals = ``
  MAP (set_internal_package_target rp.rpol_target o
       package_internal_fn_unit mods T ^nkeys F 0)
    (order_internals_unit
       (runtime_internal_order_unit (exported_runtime_fns mods exps)
          (main_module mods) ^ints) ^ints)``

val runtime_fallback = ``
  set_fallback_package_target rp.rpol_target
    (package_fallback_fn_unit mods T ^nkeys ^fb)``

val immutables = ``
  compute_immutables_len_unit
    (get_struct_fields (make_struct_fields_map_mods mods)) mods``

Triviality packaged_env_word_kind:
  !deploy layouts addr mods art cenv env.
    check_contract deploy layouts addr mods = SOME art /\
    cenv.ce_func_defaults = build_func_defaults_mods mods /\
    cenv.ce_func_return_type = build_func_return_type_mods mods /\
    env.fn_sigs = art.cta_fn_sigs /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) ==> ^env_ok
Proof
  rpt strip_tac >> gvs[]
  >- metis_tac[]
  >- (drule_all declared_func_return_type >> simp[]) >>
  drule live_callee_defaults_typed >> disch_then (qspecl_then [`cenv`,`fid`,`ds`,`d`] mp_tac) >> fs[] >> metis_tac[]
QED

Triviality classified_fn_typed:
  !deploy mods exps rp runtime_bc unit layouts addr art exts ints fb cf ctors
   src mut nr rr name args dflts ret body.
    ^address_premises /\ ^checked_exports /\ ^classified /\
    MEM (src,mut,nr,rr,name,args,dflts,ret,body)
      (if deploy then
         order_internals_unit (deploy_internal_order_unit cf (ints ++ ctors))
           (ints ++ ctors) ++
         (case cf of NONE => [] | SOME g => [(NONE,g)])
       else exts ++
         order_internals_unit
           (runtime_internal_order_unit (exported_runtime_fns mods exps)
              (main_module mods) ints) ints ++
         (case fb of NONE => [] | SOME p => [p])) ==>
    (?env env'. env.fn_sigs = art.cta_fn_sigs /\
       (!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t) /\
       type_stmts env ret body = SOME env') /\
    (!e. MEM e dflts ==> ?env. well_typed_expr env e /\
       env.fn_sigs = art.cta_fn_sigs /\
       !id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t)
Proof
  rpt gen_tac >> strip_tac >>
  drule lower_vyper_unit_mods_no_neg_exp >> disch_tac >>
  Cases_on `deploy` >> RULE_ASSUM_TAC (REWRITE_RULE [boolTheory.COND_CLAUSES])
  >- (drule_all (REWRITE_RULE [boolTheory.COND_CLAUSES]
        (Q.INST [`mode` |-> `T`] packagedInternalLivenessTheory.checked_unit_body_origins_by_mode)) >>
      fs[] >> strip_tac >> drule_all live_declared_body_typed >> strip_tac >>
      gvs[constSubstModsTheory.subst_consts_fn_mods_def] >>
      metis_tac[constSubstCorrectTheory.frame_well_typed_exprs_member]) >>
  qsuff_tac `MEM (src,mut,nr,rr,name,args,dflts,ret,body) (order_internals_unit (runtime_internal_order_unit (exported_runtime_fns mods exps) (main_module mods) ints) ints ++ (exts ++ (case fb of NONE => [] | SOME p => [p])))`
  >- (disch_tac >> drule_all (REWRITE_RULE [boolTheory.COND_CLAUSES]
      (Q.INST [`mode` |-> `F`] packagedInternalLivenessTheory.checked_unit_body_origins_by_mode)) >>
  strip_tac
  >- (rename1 `subst_consts_fn_mods _ gt` >> PairCases_on `gt` >>
      drule_all public_getters_typed >> strip_tac >>
      fs[defaultDispatchModsGetterTheory.tagged_getter_source_tuple] >>
      drule vyperReadOnlySyntaxTheory.external_getter_defaults >>
      disch_tac >> gvs[constSubstModsTheory.subst_consts_fn_mods_def,
          constSubstModsTheory.subst_consts_expr_mods_def] >> metis_tac[]) >>
  drule_all live_declared_body_typed >> strip_tac >>
  gvs[constSubstModsTheory.subst_consts_fn_mods_def] >>
  metis_tac[constSubstCorrectTheory.frame_well_typed_exprs_member]) >> fs[MEM_APPEND] >> metis_tac[]
QED


Triviality typed_package_body:
  !deploy layouts addr mods art cenv env env' rt body ret.
    check_contract deploy layouts addr mods = SOME art /\
    acyclic_struct_metadata cenv.ce_struct_fields /\
    cenv.ce_func_defaults = build_func_defaults_mods mods /\
    cenv.ce_func_return_type = build_func_return_type_mods mods /\
    env.fn_sigs = art.cta_fn_sigs /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    type_stmts env rt body = SOME env' /\
    ret = (if rt = NoneT then NONE else SOME rt) ==>
    ^(body_typed cenv ret body)
Proof
  rpt gen_tac >> strip_tac >> conj_tac >- first_assum ACCEPT_TAC >> qexistsl [`env`,`rt`] >>
  drule_all packaged_env_word_kind >> Cases_on `rt = NoneT` >> simp[] >> metis_tac[]
QED

val [ext_body,int_body,fb_body,ctor_body,group_body] = CONJUNCTS packaged_body_return
val [ext_ret,int_ret,fb_ret,ctor_ret,group_ret] = CONJUNCTS packaged_func_return_type


fun pkg_fact th args =
  qspecl_then ([`rp.rpol_target`,`mods`,`T`,`^nkeys`] @ args) strip_assume_tac th
val entry_args = [`src`,`mut`,`nr`,`rr`,`name`,`args`,`dflts`,`ret`,`body`]
fun typed_body_tac mode =
  qspecl_then [mode,`layouts`,`addr`,`mods`,`art`,`cenv`,`env`,`env'`,`ret`,`body`,`if ret = NoneT then NONE else SOME ret`] mp_tac (INST_TYPE [alpha |-> ``:address``] typed_package_body) >>
  impl_tac >- (rpt conj_tac >> asm_rewrite_tac[] >>
    irule (INST_TYPE [alpha |-> ``:address``] lowered_compile_env_struct_metadata_acyclic) >> metis_tac[]) >>
  simp[pairTheory.FORALL_PROD,CONJ_ASSOC]

(* The generator step, the one induction left: over the packaged function
   lists (compile_external_fn_bodies, compile_internal_fn_bodies), the
   dispatcher and the deploy wrapper, each a compile run from the initial
   state sealed into a function.  It takes the coverage (o2_lowered_bodies_live
   with check_toplevel_body and public_getters_typed) for the typing
   antecedent, live_callee_defaults_typed for env_ok,
   lowered_compile_env_struct_metadata_acyclic for the typed-store
   hypothesis, and the local statements above. *)
Theorem o2_lowered_fn_word_kind:
  !deploy mods exps rp runtime_bc unit layouts addr art f.
    ^address_premises /\ ^checked_exports /\
    MEM f unit.cu_context.ctx_functions ==>
    ?WK. word_kind_closed (^lowered_pmap f.fn_name) (fn_insts f) WK /\
         !i u w. MEM i (fn_insts f) /\ i.inst_opcode = EQ /\
                 i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `classify_functions_unit mods exps` >>
  PairCases_on `r` >>
  rename1 `classify_functions_unit mods exps = (exts,ints,fb,cf,ctors)` >>
  qspecl_then [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,`addr`,`art`,
    `exts`,`ints`,`fb`,`cf`,`ctors`] mp_tac classified_fn_typed >> simp[] >> disch_tac >>
  `!ctor imm fs. (!src g. MEM (src,g) fs ==> MEM (src,g)
     (if deploy then order_internals_unit (deploy_internal_order_unit cf (ints ++ ctors))
      (ints ++ ctors) ++ (case cf of NONE => [] | SOME g => [(NONE,g)])
      else exts ++ order_internals_unit (runtime_internal_order_unit
       (exported_runtime_fns mods exps) (main_module mods) ints) ints ++
       (case fb of NONE => [] | SOME p => [p]))) ==>
     ^(subst [``internal_fns: (string # compile_env # (string # bool) list # bool # bool # num # bool # bool # bool # num # stmt list # type option) list`` |-> ``MAP (set_internal_package_target rp.rpol_target o package_internal_fn_unit mods T ^nkeys ctor imm) (fs: (num option # function_mutability # bool # bool # string # (string # type) list # expr list # type # stmt list) list)``] internals_ok)` by
    (rpt gen_tac >> disch_tac >> REWRITE_TAC[CONJ_ASSOC] >> conj_tac
     >- (qmatch_goalsub_abbrev_tac `EVERY _ ips` >>
         qpat_assum `Abbrev (ips = _)` (assume_tac o REWRITE_RULE[markerTheory.Abbrev_def]) >>
         dxrule (Q.INST [`static` |-> `F`] package_internal_fn_unit_shape) >>
         impl_tac >- simp[EVERY_MEM,pairTheory.FORALL_PROD,expr_shape_root_mode_dynamic,dynamic_raw_expr_shape,dynamic_raw_stmt_shape] >> disch_then ACCEPT_TAC) >>
     simp[EVERY_MAP,EVERY_MEM,pairTheory.FORALL_PROD] >> rpt gen_tac >> rename1 `MEM (src,mut,nr,rr,name,args,dflts,ret,body) fs` >> disch_tac >> first_assum (qspecl_then entry_args mp_tac) >>
     impl_tac >- metis_tac[] >> strip_tac >> pkg_fact int_body ([`ctor`,`imm`] @ entry_args) >>
     pkg_fact int_ret [`ctor`,`imm`,`(src,mut,nr,rr,name,args,dflts,ret,body)`] >> REWRITE_TAC[combinTheory.o_THM] >> qpat_x_assum `set_internal_package_target _ _ = _` (fn th => REWRITE_TAC[th] >> RULE_ASSUM_TAC (REWRITE_RULE[th])) >> simp[] >> typed_body_tac `deploy`) >>
  Cases_on `deploy` >> fs[]
  >- (drule_all lowered_deploy_generator >> strip_tac >>
      fs[install_immutable_reservation_functions] >>
      drule compile_generate_deploy_word_kind_eq >>
      impl_tac
      >- (first_assum (qspecl_then [`T`,`^immutables`,`order_internals_unit
            (deploy_internal_order_unit cf (ints ++ ctors)) (ints ++ ctors)`] mp_tac) >>
          Cases_on `cf` >> simp[] >> strip_tac >> PairCases_on `x` >>
          rename1 `classify_functions_unit mods exps =
            (exts,ints,fb,SOME (mut,nr1,rr,name,args,dflts,rt,stmts),ctors)` >>
          drule_all checked_constructor_return_type >> strip_tac >>
          fs[] >> drule_all (last (CONJUNCTS packaged_shape_ok)) >> strip_tac >>
          pkg_fact ctor_body [`mut`,`nr1`,`rr`,`name`,`args`,`dflts`,`NoneT`,`stmts`] >>
          pkg_fact ctor_ret [`(mut,nr1,rr,name,args,dflts,NoneT,stmts)`] >>
          gvs[] >> qpat_assum `!src mut nr rr name args ds rt b. _`
            (qspecl_then [`NONE`,`mut`,`nr`,`rr`,`name`,`args`,`dflts`,`NoneT`,`body`] mp_tac) >>
          disch_then (strip_assume_tac o REWRITE_RULE [boolTheory.OR_CLAUSES]) >> simp[] >>
          conj_tac >- (irule (INST_TYPE [alpha |-> ``:address``] lowered_compile_env_struct_metadata_acyclic) >> first_assum (irule_at Any)) >>
          qexists_tac `env` >> drule_all packaged_env_word_kind >> simp[pairTheory.FORALL_PROD,CONJ_ASSOC] >> metis_tac[]) >>
      strip_tac >> drule_all extract_context_word_kind_eq >> disch_then (qspec_then `^lowered_pmap f.fn_name` mp_tac) >> metis_tac[]) >>
  drule_all lowered_runtime_generator >> strip_tac >>
  `^(subst [``internal_fns: (string # compile_env # (string # bool) list # bool # bool # num # bool # bool # bool # num # stmt list # type option) list`` |-> runtime_internals] internals_ok)` by
    (first_assum (qspecl_then [`F`,`0`,`order_internals_unit (runtime_internal_order_unit
       (exported_runtime_fns mods exps) (main_module mods) ints) ints`] mp_tac) >> simp[]) >>
  `OPTION_ALL ^fallback_typed ^runtime_fallback` by
    (Cases_on `fb` >- simp[package_fallback_fn_unit_def,set_fallback_package_target_def] >>
     PairCases_on `x` >> rename1 `classify_functions_unit mods exps = (exts,ints,SOME (src,mut,nr,rr,name,args,dflts,ret,body),cf,ctors)` >> fs[] >>
     first_assum (qspecl_then entry_args mp_tac) >>
     impl_tac >- simp[] >> strip_tac >> pkg_fact fb_body entry_args >>
     drule fb_ret >> simp[] >> disch_tac >> typed_body_tac `F`) >>
  `EVERY ^external_typed ^runtime_externals` by
    (simp[EVERY_MAP,EVERY_MEM,pairTheory.FORALL_PROD] >> rpt gen_tac >>
     rename1 `MEM (src,mut,nr,rr,name,args,dflts,ret,body) exts` >>
     disch_tac >> first_assum (qspecl_then entry_args mp_tac) >>
     impl_tac >- simp[] >> strip_tac >> pkg_fact ext_body entry_args >>
     pkg_fact ext_ret [`(src,mut,nr,rr,name,args,dflts,ret,body)`] >>
     qpat_x_assum `set_external_package_target _ _ = _`
       (fn th => RULE_ASSUM_TAC (REWRITE_RULE[th]) >> REWRITE_TAC[th]) >>
     simp[] >> typed_body_tac `F`) >>
  `EVERY ^group_typed ^runtime_groups` by
    (simp[EVERY_MAP,EVERY_MEM,pairTheory.FORALL_PROD] >> rpt gen_tac >>
     rename1 `MEM (src,mut,nr,rr,name,args,dflts,ret,body) exts` >>
     disch_tac >> first_assum (qspecl_then entry_args mp_tac) >>
     impl_tac >- simp[] >> strip_tac >> pkg_fact group_body entry_args >>
     Cases_on `NULL dflts` >> fs[]
     >- (qpat_x_assum `EVERY _ (MAP _ exts)` mp_tac >>
         simp[EVERY_MAP,EVERY_MEM,pairTheory.FORALL_PROD] >>
         disch_then (qspecl_then entry_args mp_tac) >> simp[]) >>
     drule group_ret >> disch_tac >> conj_tac
     >- (qspecl_then [`F`,`layouts`,`addr`,`mods`,`art`,`common.ec_env`,`env`,`env'`,
           `ret`,`body`,`if ret = NoneT then NONE else SOME ret`] mp_tac (INST_TYPE [alpha |-> ``:address``] typed_package_body) >>
         impl_tac >- (rpt conj_tac >> asm_rewrite_tac[] >>
           irule (INST_TYPE [alpha |-> ``:address``] lowered_compile_env_struct_metadata_acyclic) >> first_assum (irule_at Any)) >> simp[pairTheory.FORALL_PROD,CONJ_ASSOC]) >>
     simp[EVERY_MEM,pairTheory.FORALL_PROD] >> rpt strip_tac >>
     first_assum (drule_then assume_tac) >> qpat_x_assum `!e. MEM e dflts ==> _` (drule_then strip_assume_tac) >>
     drule_all_then strip_assume_tac packaged_env_word_kind >> qexists_tac `env''` >> gvs[pairTheory.FORALL_PROD] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> IF_CASES_TAC >> simp[] >> disch_tac >>
  MAP_FIRST drule [compile_generate_grouped_runtime_word_kind_eq,compile_generate_runtime_word_kind_eq] >>
  (impl_tac >- simp[EVERY_MAP,packaged_shape_ok,loweringShapePropsTheory.build_selectors_fn_labels] >>
   strip_tac >> qexists_tac `WK` >> drule extract_context_word_kind_eq >> disch_then (qspec_then `WK` mp_tac) >>
   disch_then (qspecl_then [`f`,`^lowered_pmap f.fn_name`] mp_tac) >> simp[] >> metis_tac[])
QED
(* reachable_fn keeps opcodes, outputs and the name and drops only PHI
   operands (reachable_inst_fields). *)
Theorem reachable_fn_word_kind:
  !Q f WK.
    word_kind_closed Q (fn_insts f) WK /\
    (!i u w. MEM i (fn_insts f) /\ i.inst_opcode = EQ /\
             i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK) ==>
    (reachable_fn f).fn_name = f.fn_name /\
    word_kind_closed Q (fn_insts (reachable_fn f)) WK /\
    !i u w. MEM i (fn_insts (reachable_fn f)) /\ i.inst_opcode = EQ /\
            i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  rpt gen_tac >> strip_tac >>
  conj_tac >- simp[unitShapeDefsTheory.reachable_fn_def] >>
  reverse conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `i.inst_opcode <> PHI` by simp[] >>
      drule_all unitShapeDefsTheory.reachable_fn_insts_nonphi >> metis_tac[]) >>
  fs[word_kind_closed_def] >> rpt gen_tac >> strip_tac >>
  drule unitShapeDefsTheory.reachable_fn_insts_mem >> strip_tac >>
  rename1 `inst = reachable_inst f lbl orig` >>
  gvs[unitShapeDefsTheory.reachable_inst_fields] >>
  qpat_x_assum `!j x. MEM j (fn_insts f) /\ MEM x j.inst_outputs /\ _ ==> _`
    (qspecl_then [`orig`,`v`] mp_tac) >> simp[] >>
  Cases_on `orig.inst_opcode = PHI` >>
  fs[unitShapeDefsTheory.reachable_inst_fields] >>
  metis_tac[unitShapeDefsTheory.reachable_inst_fields]
QED

(* Kernel to fn_pv: a word-kind set closed over a function's instructions at
   its pointer-parameter set misses every pointer root and is closed under
   the ops pointer_derived_vars follows (pointer_derived_vars_induction,
   FINITE_ptr_roots). *)
Theorem closed_word_group_not_fn_pv:
  !P fn WK v.
    word_kind_closed (P fn.fn_name) (fn_insts fn) WK /\ v IN WK ==>
    v NOTIN fn_pv P fn
Proof
  rpt gen_tac >> strip_tac >>
  `!w. w IN fn_pv P fn ==> w NOTIN WK` suffices_by metis_tac[] >>
  simp[fn_pv_def] >>
  match_mp_tac (BETA_RULE (Q.INST [`X` |-> `\w. w NOTIN WK`]
    lowerDloadPtrClosureTheory.pointer_derived_vars_induction)) >>
  simp[lowerDloadPtrStaticTheory.FINITE_ptr_roots] >>
  fs[word_kind_closed_def] >>
  reverse conj_tac >- metis_tac[] >>
  simp[ptr_roots_def, pointerConfinedDefsTheory.alloca_roots_def] >>
  metis_tac[basePtrConvergenceOrbitTheory.inst_output_member]
QED

Theorem o2_lowered_word_kind:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^address_premises /\ ^checked_exports /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    ?WK. word_kind_closed (^lowered_pmap fn.fn_name) (fn_insts fn) WK /\
         !i u w. MEM i (fn_insts fn) /\ i.inst_opcode = EQ /\
                 i.inst_operands = [Var u; Var w] ==> u IN WK \/ w IN WK
Proof
  rpt gen_tac >> strip_tac >> drule_all o2_lowered_fn_word_kind >> strip_tac >>
  gvs[] >> drule_all reachable_fn_word_kind >> metis_tac[]
QED

Theorem o2_lowered_no_ptr_eq:
  !deploy mods exps rp runtime_bc unit layouts addr art f fn.
    ^address_premises /\ ^checked_exports /\
    MEM f unit.cu_context.ctx_functions /\ (fn = f \/ fn = reachable_fn f) ==>
    no_ptr_eq ^lowered_pmap fn
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP o2_lowered_word_kind) >>
  drule (ISPEC lowered_pmap closed_word_group_not_fn_pv) >>
  PURE_REWRITE_TAC [no_ptr_eq_def] >> metis_tac[]
QED

(* Reserved intervals and fixed region: lower_vyper_*_unit_global_reserved_mods.
   EOM: lower_vyper_*_unit_raw_shape_mods.  FMP-free: source_fmp_free over
   raw_shape_mods' unit_fmp_unsealed.  Defs reach uses, no PHI: the
   walk-input supplier's lowered facts. *)
Theorem o2_lowered_src_code:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_premises ==>
    reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
    fixed_region_reserved ^lowered_lo unit.cu_context /\
    EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
    fmp_free_ctx unit.cu_context /\
    EVERY (\fn. fn_defs_reach_uses fn /\
                EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      unit.cu_context.ctx_functions
Proof
  rpt gen_tac >> strip_tac >>
  `reserved_intervals_wf unit.cu_context.ctx_global_reserved /\
   fixed_region_reserved ^lowered_lo unit.cu_context` by
    (Cases_on `deploy` >> gvs[]
     >- (drule linkedRawUnitShapeTheory.lower_vyper_deploy_unit_global_reserved_mods >>
         strip_tac >>
         `imm_len_mods mods < 0x6000` by
           (qpat_x_assum `lower_vyper_deploy_unit_mods _ _ _ _ = _` mp_tac >>
            pure_rewrite_tac[lower_vyper_deploy_unit_mods_def, LET_THM,
                             immSectionDeadTheory.imm_len_mods_def] >>
            BETA_TAC >> pairarg_tac >> PURE_ASM_REWRITE_TAC[] >>
            CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >>
            IF_CASES_TAC >> fs[]) >>
         Cases_on `imm_len_mods mods = 0` >>
         fs[fixed_region_reserved_def, reserved_intervals_wf_def, reserved_interval_wf_def,
            wordsTheory.dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
     drule linkedRawUnitShapeTheory.lower_vyper_runtime_unit_global_reserved_mods >>
     simp[fixed_region_reserved_def, reserved_intervals_wf_def]) >>
  `o1_source_unit_ok unit /\ unit_entry_no_params unit` by
    (Cases_on `deploy` >> gvs[]
     >- drule_all_then ACCEPT_TAC checked_lower_vyper_deploy_unit_source_shape_mods >>
     drule_all_then ACCEPT_TAC lower_vyper_runtime_unit_source_unit_ok_mods) >>
  `unit_defs_reach_uses unit /\ EVERY (\fn. fn.fn_eom = NONE) unit.cu_context.ctx_functions /\
   unit_fmp_unsealed unit` by
    (Cases_on `deploy` >> gvs[]
     >- (drule linkedRawUnitShapeTheory.lower_vyper_deploy_unit_raw_shape_mods >> simp[]) >>
     drule linkedRawUnitShapeTheory.lower_vyper_runtime_unit_raw_shape_mods >> simp[]) >>
  drule_all source_fmp_free >> strip_tac >>
  fs[unit_defs_reach_uses_def, EVERY_CONJ] >>
  fs[unitShapeDefsTheory.o1_source_unit_ok_def, EVERY_MEM] >>
  rpt strip_tac >>
  qpat_x_assum `!fn. _ ==> !inst. _ ==> raw_opcode_ok _ \/ _` drule >>
  disch_then drule >> simp[unitShapeDefsTheory.raw_opcode_ok_def]
QED

(* ===== The pieces of o2_lowered_inline_ptr_ok ===== *)

(* Rests on the emitters taking every output fresh but those of the ASSIGNs to
   a merge variable or a loop counter.  It gives inline_ptr_ok's first
   conjunct too, a PARAM having one output. *)
Theorem o2_lowered_nonassign_outputs_single_def:
  !deploy mods exps rp runtime_bc unit layouts addr art fn.
    ^lowering_premises /\
    MEM fn (^(reach_fns ``unit.cu_context``)).ctx_functions ==>
    fn_nonassign_outputs_single_def fn
Proof
  rpt gen_tac >> simp[functionInlinerContractTheory.reachable_ctx_def,MEM_MAP,MEM_FILTER,PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> rename1 `MEM f unit.cu_context.ctx_functions` >>
  `fn_nonassign_outputs_single_def f` by
    (rewrite_tac[firstRepeatNonassignOutputsTheory.fn_nonassign_outputs_single_def_filter] >>
     Cases_on `deploy` >> gvs[]
     >- (drule (BETA_RULE loweringOutputFreshnessTheory.lowering_deploy_unique_nonassign_outputs) >>
         metis_tac[]) >>
     drule (BETA_RULE loweringOutputFreshnessTheory.lowering_runtime_unique_nonassign_outputs) >>
     metis_tac[]) >>
  rewrite_tac[firstRepeatPhiTheory.fn_nonassign_outputs_single_def_def] >> rpt strip_tac >>
  `MEM inst (fn_insts (reachable_fn f))` by metis_tac[MEM_fn_insts] >>
  drule_then strip_assume_tac unitShapeDefsTheory.reachable_fn_insts_mem >>
  `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f)) <= 1` by
    (fs[firstRepeatNonassignOutputsTheory.fn_nonassign_outputs_single_def_filter,
        unitShapeDefsTheory.reachable_inst_fields] >> res_tac >> simp[]) >>
  irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts f))` >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  simp[unitShapeDefsTheory.reachable_fn_def,fn_insts_def] >>
  qspec_tac (`f.fn_blocks`,`bbs`) >> Induct >> simp[fn_insts_blocks_def] >>
  Cases_on `fn_reachable f h.bb_label` >>
  simp[fn_insts_blocks_def,FILTER_APPEND_DISTRIB,rich_listTheory.FILTER_MAP,
    combinTheory.o_DEF,unitShapeDefsTheory.reachable_inst_fields] >> decide_tac
QED

(* lowered_w before its meet with lowered_pmap. *)
val lowered_write_rounds =
  ``\nm. set (ctx_write_params_with (ctx_ptr_param_list unit.cu_context)
             ^(reach_fns ``unit.cu_context``) nm)``

(* ctx_write_params_with_closed at the lowered functions' reachable parts and
   the unit's own map: rank from lowered_inline_rank, distinct names from
   o2_lowered_walk_input. *)
Theorem o2_lowered_cut_param_reach:
  !deploy mods exps rp runtime_bc unit layouts addr art fn inst.
    ^lowering_premises /\
    MEM fn (^(reach_fns ``unit.cu_context``)).ctx_functions /\
    MEM inst (fn_insts fn) ==>
    (!ops. mem_write_ops inst = SOME ops ==>
       inline_param_reach_ok ^lowered_pmap ^lowered_write_rounds fn ops.iao_ofst) /\
    !nm args k.
      inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
      k < LENGTH args /\ k IN ^lowered_write_rounds nm ==>
      inline_param_reach_ok ^lowered_pmap ^lowered_write_rounds fn (EL k args)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2LoweredWalkInputTheory.lowered_inline_rank >> strip_tac >>
  drule_all o2LoweredWalkFactsTheory.o2_lowered_walk_input >> strip_tac >>
  qabbrev_tac `C = functionInlinerContract$reachable_ctx unit.cu_context` >>
  `ctx_wf C` by
    (simp[Abbr `C`] >> irule functionInlinerSiteShapeTheory.reachable_ctx_wf_of_ctx_wf >>
     fs[o2WalkInputInvariantTheory.walk_input_invariant_def]) >>
  `ctx_distinct_fn_names (C with ctx_functions := MAP reachable_fn C.ctx_functions)` by
    fs[ctx_wf_def, ctx_distinct_fn_names_def, ctx_fn_names_def, MAP_MAP_o,
       combinTheory.o_DEF, unitShapeDefsTheory.reachable_fn_def] >>
  `!caller callee. fn_directly_calls
      (C with ctx_functions := MAP reachable_fn C.ctx_functions) caller callee ==>
      fn_directly_calls C caller callee` by
    (simp[fn_directly_calls_def] >> rpt strip_tac >>
     rename1 `lookup_function caller (MAP reachable_fn C.ctx_functions) = SOME f` >>
     `MEM f (MAP reachable_fn C.ctx_functions)` by metis_tac[lookup_function_MEM] >>
     fs[MEM_MAP] >> rename1 `MEM g C.ctx_functions` >>
     `g.fn_name = caller` by
       (drule fmpAnalysisPropsTheory.lookup_function_name >>
        simp[unitShapeDefsTheory.reachable_fn_def]) >>
     `lookup_function caller C.ctx_functions = SOME g` by
       metis_tac[functionInlinerSiteShapeTheory.ctx_wf_lookup_function_self] >>
     rename1 `MEM j (fn_insts f)` >>
     `?lbl i. MEM i (fn_insts g) /\ j = reachable_inst g lbl i` by
       metis_tac[unitShapeDefsTheory.reachable_fn_insts_mem] >>
     `i.inst_opcode = INVOKE` by metis_tac[unitShapeDefsTheory.reachable_inst_fields] >>
     `j = i` by fs[unitShapeDefsTheory.reachable_inst_fields] >>
     qexistsl_tac [`g`, `i`, `rest`] >> fs[]) >>
  `(C with ctx_functions updated_by MAP reachable_fn) =
   (C with ctx_functions := MAP reachable_fn C.ctx_functions)` by
    simp[venom_context_component_equality] >>
  mp_tac (Q.SPECL [`ctx_ptr_param_list unit.cu_context`,
    `C with ctx_functions := MAP reachable_fn C.ctx_functions`, `rank`, `fn`, `inst`]
     functionInlinerWriteParamsTheory.ctx_write_params_with_closed) >>
  simp[] >> impl_tac >- (fs[] >> metis_tac[]) >> asm_simp_tac std_ss []
QED

(* The write-reaching positions are closed.  Rests on no emitter: on an acyclic
   call graph write_params_step is at its fixed point after one round per
   function. *)
Theorem o2_lowered_param_reach:
  !deploy mods exps rp runtime_bc unit layouts addr art fn inst.
    ^lowering_premises /\
    MEM fn (^(reach_fns ``unit.cu_context``)).ctx_functions /\
    MEM inst (fn_insts fn) ==>
    (!ops. mem_write_ops inst = SOME ops ==>
       inline_param_reach_ok ^lowered_pmap ^lowered_w fn ops.iao_ofst) /\
    !nm args k.
      inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (nm,args) /\
      k < LENGTH args /\ k IN ^lowered_w nm ==>
      inline_param_reach_ok ^lowered_pmap ^lowered_w fn (EL k args)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all o2_lowered_cut_param_reach >> strip_tac >>
  `!op. inline_param_reach_ok ^lowered_pmap ^lowered_write_rounds fn op ==>
        inline_param_reach_ok ^lowered_pmap ^lowered_w fn op` by
    (Cases >> simp[functionInlinerPtrCheckTheory.inline_param_reach_ok_def,
                   IN_INTER] >> metis_tac[]) >>
  conj_tac >> rpt strip_tac >> fs[IN_INTER] >> metis_tac[]
QED

(* ===== Position 1: SimplifyCFG ===== *)

(* The equality line's carry, over the shape; used at ShapeO1.
   simplify_cfg_reachable_pv_obs_agree gives the pointer variables' agreement
   under o2_ptr_ok only. *)
Theorem simplify_cfg_stage_no_ptr_eq:
  !rp view C C' shape P.
    ctx_pass_stage rp (CFP_Simple VP_SimplifyCFG) view C C' /\
    o1_ctx_shape_at shape C /\ EVERY simplify_cfg_fn_ok C.ctx_functions /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      C.ctx_functions /\
    ^(every_both ``no_ptr_eq`` ``C:venom_context``) /\
    ^(every_both ``fn_ptr_ok`` ``C:venom_context``) ==>
    ^(every_both ``no_ptr_eq`` ``C':venom_context``)
Proof
  rpt gen_tac >> strip_tac >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  asm_rewrite_tac[] >> simp[EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM f C.ctx_functions` >>
  `wf_function f` by
    (Cases_on `shape` >> fs[o1_ctx_shape_at_def, o1_ctx_shape_def,
       o1_fn_shape_at_def, o1_fn_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `no_ptr_eq P (simplify_cfg_fn f)` by
    (irule o2SimplifyCfgPtrTheory.simplify_cfg_no_ptr_eq >> fs[EVERY_MEM] >> metis_tac[]) >>
  metis_tac[o2ReachablePtrTheory.no_ptr_eq_reachable]
QED

(* The kept non-terminators are those of the reachable part
   (simplify_cfg_fn_data_insts, at the O1 static shape) and the pointer graph
   is that part's (simplify_cfg_reachable_pointer_graph, under ssa_weak); here
   at ShapeO2 before SSA. *)
Theorem o2_simplify_cfg_inline_ptr_ok:
  !rp u sp u' sp' P W.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u sp =
      SOME (u',sp') /\
    o1_ctx_shape_at ShapeO2 u.cu_context /\
    EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
      u.cu_context.ctx_functions /\
    inline_ptr_ok P W ^(reach_fns ``u.cu_context``) ==>
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx u'.cu_context)
Proof
  cheat
QED

(* Count lemma, SimplifyCFG: as the landed simplify_cfg_fn_dload_count_le,
   over every instruction id instead of the DLOADs'. *)
Theorem simplify_cfg_fn_inst_count_le:
  !f. wf_function f ==>
      LENGTH (fn_insts (simplify_cfg_fn f)) <= LENGTH (fn_insts f)
Proof
  rpt strip_tac >>
  `wf_function (simplify_cfg_fn f)` by
    (irule simplifyCfgCorrectnessTheory.simplify_cfg_preserves_wf_function >> simp[]) >>
  qabbrev_tac `ids = MAP (\i. i.inst_id) (fn_insts (simplify_cfg_fn f))` >>
  qabbrev_tac `orig = MAP (\i. i.inst_id) (fn_insts f)` >>
  `ALL_DISTINCT ids` by
    (simp[Abbr `ids`] >>
     irule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
     fs[wf_function_def]) >>
  `set ids SUBSET set orig` by
    (simp[Abbr `ids`, Abbr `orig`, pred_setTheory.SUBSET_DEF,
          simplifyCfgDefsTheory.simplify_cfg_fn_def] >>
     metis_tac[simplifyCfgInvariantTheory.simplify_cfg_fn_with_labels_ids]) >>
  `CARD (set ids) <= CARD (set orig)` by
    (irule pred_setTheory.CARD_SUBSET >> simp[]) >>
  `CARD (set ids) = LENGTH ids` by simp[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  `CARD (set orig) <= LENGTH orig` by simp[CARD_LIST_TO_SET] >>
  fs[Abbr `ids`, Abbr `orig`] >> decide_tac
QED

(* ===== Stage inputs ===== *)

Triviality lowered_param_outputs:
  !xs. (!i. MEM i xs /\ i.inst_opcode = PARAM ==>
         LENGTH i.inst_outputs = 1 /\
         !v. MEM v i.inst_outputs ==>
           LENGTH (FILTER (\j. MEM v j.inst_outputs) xs) <= 1) ==>
    ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs)
      (FILTER (\i. i.inst_opcode = PARAM) xs)))
Proof
  Induct >> simp[] >> gen_tac >> disch_tac >>
  qpat_x_assum `_ ==> ALL_DISTINCT _` mp_tac >> impl_tac
  >- (rpt gen_tac >> strip_tac >> first_x_assum (qspec_then `i` mp_tac) >>
      simp[] >> strip_tac >> gen_tac >> strip_tac >> first_x_assum (qspec_then `v` mp_tac) >>
      rw[] >> decide_tac) >>
  Cases_on `h.inst_opcode = PARAM` >> simp[] >>
  first_assum (qspec_then `h` mp_tac) >> simp[LENGTH_EQ_1] >>
  strip_tac >> gvs[] >> rw[] >>
  qpat_x_assum `!i. _` (qspec_then `h` mp_tac) >> simp[] >>
  rewrite_tac[arithmeticTheory.ONE, arithmeticTheory.LESS_EQ_MONO, arithmeticTheory.LESS_EQ_0, LENGTH_NIL] >>
  fs[FILTER_EQ_NIL, EVERY_MEM, MEM_FLAT, MEM_MAP, MEM_FILTER] >>
  metis_tac[]
QED

(* The inliner's pointer judgment at the lowered unit, at the lowered map and
   its own write-reaching positions, on each function's reachable part
   (SimplifyCFG's output agrees with that part).  The per-k INVOKE statement
   and the write-address lemma of the inliner judgment's package.
   The module-list write-root and INVOKE argument texts supply the single roots;
   reachable_pv_obs_agree transports the INVOKE pointer membership. *)
Theorem o2_lowered_inline_ptr_ok:
  !deploy mods exps rp runtime_bc unit layouts addr art.
    ^lowering_premises /\ exports_ok layouts addr mods exps ==>
    inline_ptr_ok ^lowered_pmap ^lowered_w ^(reach_fns ``unit.cu_context``)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all (cj 5 o2LoweredWalkShapeTheory.o2_lowered_walk_shapes) >> drule_all o2_lowered_src_code >>
  simp[o1_ctx_shape_at_def, EVERY_MEM] >> rpt strip_tac >>
  simp[functionInlinerPtrCheckTheory.inline_ptr_ok_def, EVERY_MEM] >>
  gen_tac >> disch_tac >>
  `MEM func (^(reach_fns ``unit.cu_context``)).ctx_functions` by simp[] >>
  drule_all o2_lowered_nonassign_outputs_single_def >> strip_tac >>
  qpat_x_assum `MEM _ (_.ctx_functions)` mp_tac >>
  simp[functionInlinerContractTheory.reachable_ctx_def, MEM_MAP, MEM_FILTER,
       PULL_EXISTS] >> rpt gen_tac >> strip_tac >> gvs[] >>
  rename1 `MEM f unit.cu_context.ctx_functions` >>
  `fn_inst_wf f` by metis_tac[o1_fn_shape_at_def] >>
  `!i. MEM i (fn_insts (reachable_fn f)) ==> i.inst_opcode <> PHI /\ inst_wf i` by
    (gen_tac >> disch_tac >> drule unitShapeDefsTheory.reachable_fn_insts_mem >> strip_tac >>
     `i'.inst_opcode <> PHI` by metis_tac[] >>
     fs[unitShapeDefsTheory.reachable_inst_fields, fn_inst_wf_def, fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  conj_tac
  >- (irule lowered_param_outputs >> rpt gen_tac >> strip_tac >>
      conj_tac >- (
        qpat_x_assum `!j. MEM j _ ==> _ /\ inst_wf j` drule >> simp[inst_wf_compute, inst_wf_exec_def]) >>
      fs[firstRepeatPhiTheory.fn_nonassign_outputs_single_def_def] >>
      qpat_x_assum `MEM i (fn_insts _)` mp_tac >>
      fs[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> strip_tac >> gen_tac >> strip_tac >> first_x_assum (qspecl_then [`bb`,`i`,`v`] mp_tac) >> simp[]) >>
  `fn_ptr_ok ^lowered_pmap (reachable_fn f)` by
    (irule o2_lowered_fn_ptr_ok >> metis_tac[]) >>
  `MEM (reachable_fn f) (^(reach_fns ``unit.cu_context``)).ctx_functions` by
    (simp[functionInlinerContractTheory.reachable_ctx_def, MEM_MAP, MEM_FILTER] >>
     metis_tac[]) >>
  gen_tac >> disch_tac >>
  drule_all o2_lowered_param_reach >> strip_tac >>
  fs[fn_ptr_ok_def] >>
  conj_tac
  >- (Cases_on `mem_write_ops inst` >> simp_tac (srw_ss()) [] >> rename1 `_ = SOME ops` >>
      conj_tac >- (
        `MEM inst (fn_insts f)` by metis_tac[unitShapeDefsTheory.reachable_fn_insts_nonphi] >>
        `lowering_context_ok unit.cu_context` by metis_tac[o2LoweredWalkInputTheory.lowered_unit_context_ok] >>
        `inline_ptr_single_root ^lowered_pmap f ops.iao_ofst` by (
          Cases_on `deploy` >> fs[]
          >- (drule_all loweringWriteRootTheory.deploy_unit_mods_write_roots >> simp[EVERY_MEM] >> metis_tac[])
          >- (drule_all loweringWriteRootTheory.runtime_unit_mods_write_roots >> simp[EVERY_MEM] >> metis_tac[])) >>
        `!r. r IN ptr_roots ^lowered_pmap (reachable_fn f) ==> r IN ptr_roots ^lowered_pmap f` by
          metis_tac[functionInlinerSiteShapeTheory.reachable_ptr_root_subsets,SUBSET_DEF] >>
        `!r v. v IN pointer_derived_vars (reachable_fn f) {r} ==> v IN pointer_derived_vars f {r}` by
          (rpt gen_tac >> mp_tac (Q.INST [`fn` |-> `f`,`roots` |-> `{r}`,`roots'` |-> `{r}`] functionInlinerSiteShapeTheory.reachable_pointer_derived_subset) >> simp[SUBSET_DEF] >> disch_then (qspec_then `v` ACCEPT_TAC)) >>
        Cases_on `ops.iao_ofst` >> fs[functionInlinerPtrCheckTheory.inline_ptr_single_root_def] >> metis_tac[]) >>
      qpat_x_assum `!x. SOME _ = SOME x ==> _` (qspec_then `ops` mp_tac) >> simp[] >> fs[functionInlinerContractTheory.reachable_ctx_def]) >>
  strip_tac >>
  `?nm args. decode_invoke inst = SOME (nm,args) /\
     !k v. k < LENGTH args /\ EL k args = Var v /\ v IN fn_pv ^lowered_pmap (reachable_fn f) ==>
           k IN ^lowered_pmap nm` by
    (qpat_x_assum `!i. MEM i _ ==> _ \/ _` drule >> simp[ptr_use_ok_def] >> metis_tac[]) >>
  simp[] >> gen_tac >> disch_tac >>
  `MEM inst (fn_insts f) /\ lowering_context_ok unit.cu_context` by
    metis_tac[unitShapeDefsTheory.reachable_fn_insts_nonphi,o2LoweredWalkInputTheory.lowered_unit_context_ok] >>
  drule_all (BETA_RULE loweringInvokeIndexTheory.lower_vyper_unit_invoke_argument_pointer_properties) >> strip_tac >>
  `fn_ptr_ok ^lowered_pmap f` by (irule o2_lowered_fn_ptr_ok >> metis_tac[]) >>
  drule fn_ptr_ok_ptr_defs_ok >> strip_tac >> fs[fn_ptr_ok_def] >>
  drule_all o2LoweredWalkShapeTheory.o2_lowered_walk_shapes >> strip_tac >>
  drule_all o1_source_unit_label_refs_no_phi >> strip_tac >>
  `wf_function f /\ fn_defs_reach_uses f /\ first_block_no_phi f` by
    fs[unit_wf_def,venom_wf_def,unit_defs_reach_uses_def,unit_first_block_no_phi_def,EVERY_MEM] >>
  `fn_phis_cover_preds f` by
    (fs[fn_phis_cover_preds_def,unitShapeDefsTheory.o1_source_unit_ok_def,EVERY_MEM,unitShapeDefsTheory.raw_opcode_ok_def] >> metis_tac[unitShapeDefsTheory.MEM_fn_insts_blocks,fn_insts_def]) >>
  `!v. EL k args = Var v ==> (v IN fn_pv ^lowered_pmap (reachable_fn f) <=> v IN fn_pv ^lowered_pmap f)` by
    (rpt strip_tac >> irule o2ReachablePtrTheory.reachable_pv_obs_agree >> simp[IN_DEF] >>
     irule (cj 1 fn_obs_rules) >> qexists_tac `inst` >> fs[venomExecSemanticsTheory.decode_invoke_def,AllCaseEqs()] >> metis_tac[MEM,EL_MEM]) >>
  conj_tac >- metis_tac[] >> strip_tac >> conj_tac
  >- (`!r. r IN ptr_roots ^lowered_pmap (reachable_fn f) ==> r IN ptr_roots ^lowered_pmap f` by
        metis_tac[functionInlinerSiteShapeTheory.reachable_ptr_root_subsets,SUBSET_DEF] >>
      `!r v. v IN pointer_derived_vars (reachable_fn f) {r} ==> v IN pointer_derived_vars f {r}` by
        (rpt gen_tac >> mp_tac (Q.INST [`fn` |-> `f`,`roots` |-> `{r}`,`roots'` |-> `{r}`] functionInlinerSiteShapeTheory.reachable_pointer_derived_subset) >> simp[SUBSET_DEF] >> disch_then (qspec_then `v` ACCEPT_TAC)) >>
      Cases_on `EL k args` >> fs[functionInlinerPtrCheckTheory.inline_ptr_single_root_def] >> metis_tac[]) >>
  qpat_x_assum `!k. _ ==> inline_param_reach_ok _ _ _ _` (qspec_then `k` mp_tac) >>
  fs[functionInlinerContractTheory.reachable_ctx_def]
QED

(* ===== The fold ===== *)

Theorem o1_src_inv_parts:
  o1_src_inv D C vs <=>
    reserved_intervals_wf C.ctx_global_reserved /\
    EVERY (\fn. fn.fn_eom = NONE) C.ctx_functions /\
    (?P. ^(every_both ``fn_ptr_ok`` ``C:venom_context``)) /\
    fmp_free_ctx C /\
    ?lo. fixed_region_reserved lo C /\ ^(run_conj ``C:venom_context``)
Proof
  simp[o1_src_inv_of_fn_ptr_ok, src_inv_of_def, ptr_discipline_of_run_ok] >>
  metis_tac[]
QED

val lowered_row =
  subst [``P : string -> num set`` |-> lowered_pmap] (ptr_eq_row ``unit.cu_context``)

Theorem o2_lowered_chain:
  ^address_premises /\ ^checked_exports /\ ^lowered_run_facts ==>
  ^(subst [``P : string -> num set`` |-> lowered_pmap] (chain ``unit.cu_context``))
Proof
  strip_tac >> drule_all o2_lowered_src_code >> strip_tac >>
  `!f fn. MEM f unit.cu_context.ctx_functions ==>
          (fn = f \/ fn = reachable_fn f) ==>
          fn_ptr_ok ^lowered_pmap fn /\ no_ptr_eq ^lowered_pmap fn` by
    (rpt gen_tac >> rpt disch_tac >>
     MAP_EVERY (fn th =>
       Q.ISPECL_THEN [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,
                      `layouts`,`addr`,`art`,`f`,`fn`] mp_tac th >>
       impl_tac >- asm_rewrite_tac[] >> strip_tac)
       [o2_lowered_fn_ptr_ok, o2_lowered_no_ptr_eq] >>
     asm_rewrite_tac[]) >>
  `^lowered_row` by (simp[EVERY_MEM] >> metis_tac[]) >>
  asm_rewrite_tac[] >>
  rewrite_tac[o1_src_inv_parts] >> asm_rewrite_tac[] >>
  conj_tac >- (qexists_tac `^lowered_pmap` >> asm_rewrite_tac[]) >>
  qexists_tac `^lowered_lo` >> asm_rewrite_tac[] >> conj_tac
  >- (PURE_REWRITE_TAC [mem_inv_def, raw_mem_ok_def] >>
      qpat_assum `raw_unit_memory_ok _ _`
        (ACCEPT_TAC o PURE_REWRITE_RULE [raw_unit_memory_ok_def]))
  >> fs[GSYM ptr_discipline_of_fn_ptr_ok, ptr_discipline_of_run_ok]
QED

(* The lowering's landed shape facts, both modes. *)
Theorem lowered_source_unit_ok:
  ^lowering_premises ==> o1_source_unit_ok unit /\ unit_entry_no_params unit
Proof
  Cases_on `deploy` >> rw[] >>
  metis_tac[checked_lower_vyper_deploy_unit_source_shape_mods,
            lower_vyper_runtime_unit_source_unit_ok_mods]
QED

(* The pointer row at a fixed map across SimplifyCFG at the O1 shape, from the
   landed per-function simplify_cfg_fn_shape_ptr_ok. *)
Theorem scfg_fn_ptr_ok_o1:
  ctx_pass_stage rp (CFP_Simple VP_SimplifyCFG) view C C' /\ o1_ctx_shape C /\
  EVERY simplify_cfg_fn_ok C.ctx_functions /\
  EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    C.ctx_functions /\
  ^(every_both ``fn_ptr_ok`` ``C:venom_context``) ==>
  ^(every_both ``fn_ptr_ok`` ``C':venom_context``)
Proof
  strip_tac >> drule simplify_cfg_stage_functions >> strip_tac >>
  fs[EVERY_MEM, MEM_MAP, o1_ctx_shape_def, PULL_EXISTS] >> rpt gen_tac >>
  strip_tac >> irule simplify_cfg_fn_shape_ptr_ok >> fs[EVERY_MEM] >> metis_tac[]
QED

(* Position 1 by the landed O1 pre-walk contract, ending in what the pair
   stage takes besides the ShapeO2 shape. *)
Theorem scfg_chain:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u s =
    SOME (u',s') /\
  o1_ctx_shape u.cu_context /\ ALL_DISTINCT (unit_label_namespace u) /\
  ir_supply_inst_ok s /\
  EVERY (\fn. fn_defs_reach_uses fn /\
              EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
    u.cu_context.ctx_functions /\
  dead_wf D /\ o1_run_state_ok vs /\ ^(chain ``u.cu_context``) ==>
  ^(chain ``u'.cu_context``)
Proof
  strip_tac >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] u s = SOME (u',s')` by
    fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG) /\
   !view. o1_stage_contract rp D (CFP_Simple VP_SimplifyCFG) view no_pre
            (o1_pre_walk_inv D) (o1_walk_src_inv D)` by
    simp[o1_contract_simplify_cfg_pre_walk] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule_all o1_mapped_pass_sim >> strip_tac >>
  `o1_pre_walk_inv D u.cu_context vs` by
    (rewrite_tac[o1_pre_walk_inv_def] >> fs[EVERY_CONJ]) >>
  first_x_assum drule_all >> strip_tac >>
  `EVERY simplify_cfg_fn_ok u.cu_context.ctx_functions` by
    (fs[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def] >> rpt strip_tac >>
     irule simplify_cfg_fn_ok_no_phi >> fs[EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
     u.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
  drule_all scfg_fn_ptr_ok_o1 >> strip_tac >>
  drule simplify_cfg_stage_no_ptr_eq >>
  disch_then (qspecl_then [`ShapeO1`,`P`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[o1_ctx_shape_at_o1] >> strip_tac >>
  fs[o1_walk_src_inv_def]
QED

Theorem scfg_inst_count_bound:
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG]) u s =
    SOME (u',s') /\
  o1_ctx_shape u.cu_context /\ ALL_DISTINCT (unit_label_namespace u) /\
  ir_supply_inst_ok s /\ ^(inst_count_bound ``u.cu_context``) ==>
  ^(inst_count_bound ``u'.cu_context``)
Proof
  strip_tac >>
  `run_mapped_functions rp [CFP_Simple VP_SimplifyCFG] u s = SOME (u',s')` by
    fs[run_pipeline_stage_def] >>
  `o1_step_contract rp (CFP_Simple VP_SimplifyCFG)` by
    simp[o1_contract_simplify_cfg_pre_walk] >>
  drule_all mapped_pass_stage >> strip_tac >>
  drule simplify_cfg_stage_functions >> strip_tac >>
  fs[MEM_MAP, PULL_EXISTS, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
  rpt strip_tac >> res_tac >>
  drule simplify_cfg_fn_inst_count_le >> decide_tac
QED

val o2_walk_src_inv_from_lowering = ``
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs.
    ^address_premises /\ ^checked_exports /\
    ^(inst_count_bound ``unit.cu_context``) /\
    run_pipeline_stages rp
      [PS_MapFunctions [CFP_Simple VP_SimplifyCFG];
       ^pair_stage;
       PS_MapFunctions [CFP_Simple VP_DretDesugar];
       PS_InlineFunctions threshold;
       PS_DiscardAnalyses] unit (init_ir_supply unit) = SOME (pre,supply) /\
    fcg = fcg_analyze pre.cu_context /\
    walk = prune_unit_fcg_unreachable pre fcg /\
    dead_wf D /\ o1_run_state_ok vs /\ ^lowered_run_facts /\
    ^lowered_in_section /\ ^(output_room ``pre.cu_context``) /\ ^start_bounds ==>
    src_inv_of F o2_ptr_ok D walk.cu_context vs``

val (caller_premises, caller_conclusion) =
  dest_imp (snd (strip_forall o2_walk_src_inv_from_lowering))

(* u1 leaves SimplifyCFG and u2 the pair.  The caller's whole-list run already
   determines both; these equations only name them. *)
val pair_runs = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit (init_ir_supply unit) = SOME (u1,s1) /\
  run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2)``

(* What the caller needs after the pair, at pointer map P and write set Wp, one
   conjunct per conclusion of a pair text and in its wording: o2_pair_src_code
   (two), o2_pair_no_ptr_eq, o2_pair_src_run, o2_pair_fn_eom,
   o2_pair_global_reserved, o2_pair_inline_ptr_ok, and the count bound that
   o2_pair_inst_count_le gives.  The conjunct on fn_fmp_signature has no pair
   text: it was admitted, unused, and is deleted.  The run facts are a carry
   at every lo because the caller has lo only under an existential. *)
val pair_facts = ``
  EVERY pre_fmp_syntax_ok u2.cu_context.ctx_functions /\
  ^(fn_ptr_ok_carry ``u1.cu_context`` ``u2.cu_context``) /\
  ^(every_both ``no_ptr_eq`` ``u2.cu_context``) /\
  (!lo. ^(run_conj ``u1.cu_context``) ==> ^(run_conj ``u2.cu_context``)) /\
  EVERY (\fn. fn.fn_eom = NONE) u2.cu_context.ctx_functions /\
  EVERY (\fn. fn.fn_fmp_signature = NONE) u2.cu_context.ctx_functions /\
  u2.cu_context.ctx_global_reserved = u1.cu_context.ctx_global_reserved /\
  inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u2.cu_context) /\
  ^(inst_count_bound ``u2.cu_context``)``

val lowered_pair_facts =
  subst [``P : string -> num set`` |-> lowered_pmap,
         ``Wp : string -> num set`` |-> lowered_w] pair_facts

(* ===== Position 3: DretDesugar ===== *)

(* fn_ptr_ok refuses DRET: scratch dret_desugar_mapped_identity. *)
Theorem o2_dret_identity:
  !rp u sp u' sp' P.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u sp =
      SOME (u',sp') /\
    EVERY (fn_ptr_ok P) u.cu_context.ctx_functions ==>
    u'.cu_context = u.cu_context
Proof
  rpt gen_tac >> strip_tac >>
  `EVERY no_dret u.cu_context.ctx_functions` by
    (fs[EVERY_MEM, no_dret_def] >> rpt strip_tac >>
     qpat_assum `!fn. MEM fn u.cu_context.ctx_functions ==> _`
       (drule_then (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def])) >>
     qpat_assum `!inst. MEM inst (fn_insts _) ==> _` drule >> gvs[]) >>
  `!name unit supply unit' supply'.
    EVERY no_dret unit.cu_context.ctx_functions /\
    run_configured_fn_passes execute_configured_fn_pass rp
      [CFP_Simple VP_DretDesugar] name unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply` by
    (rpt gen_tac >> strip_tac >> drule run_configured_fn_passes_success >> strip_tac >>
     drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_member >> strip_tac >>
     `no_dret fn` by fs[EVERY_MEM] >>
     qpat_x_assum `run_configured_fn_pass_fold _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[venomFnScheduleRunnerTheory.run_configured_fn_pass_fold_def,
          venomPassDispatcherTheory.execute_configured_fn_pass_dret,
          dretDesugarProofsTheory.dret_desugar_function_identity,
          unitLabelMapTheory.resolve_label_map_def, unitLabelMapTheory.resolve_label_entries_def,
          AllCaseEqs()] >>
     strip_tac >> gvs[] >>
     `MAP (\f. if f.fn_name = fn.fn_name then fn else f)
          unit.cu_context.ctx_functions = MAP I unit.cu_context.ctx_functions` by
       (irule MAP_CONG >> rw[] >> metis_tac[venomFnScheduleRunnerPropsTheory.lookup_unique_function_unique]) >>
     fs[MAP_ID] >>
     drule venomFnScheduleRunnerPropsTheory.lookup_unique_function_FILTER >> strip_tac >>
     gvs[venomFnScheduleRunnerTheory.replace_unique_function_def,
         unitLabelMapEmptyTheory.no_ctor_empty_label_map,
         unitLabelMapTheory.apply_unit_data_relabels_def]) >>
  `!names unit supply unit' supply'.
    EVERY no_dret unit.cu_context.ctx_functions /\
    run_named_fn_schedules execute_configured_fn_pass rp
      [CFP_Simple VP_DretDesugar] names unit supply = SOME (unit',supply') ==>
    unit' = unit /\ supply' = supply` by
    (Induct >- simp[run_named_fn_schedules_def] >>
     rpt gen_tac >> strip_tac >>
     drule run_named_fn_schedules_cons_success >> strip_tac >>
     qpat_assum `!name. !unit supply unit' supply'. EVERY no_dret _ /\
       run_configured_fn_passes _ _ _ name _ _ = _ ==> _` (drule_all_then strip_assume_tac) >>
     gvs[] >> metis_tac[]) >>
  fs[run_pipeline_stage_def, run_mapped_functions_def] >> metis_tac[]
QED

(* ===== The prune ===== *)

(* The guard lane's export o2_inliner_output_reachable_wf (o2InlinerOutputWf
   at its scratch head 378602c98d, proved there), restated as text until it
   lands; the import replaces it. *)
Theorem o2_inliner_output_reachable_wf:
  !C threshold out P W.
    out = function_inliner_ctx threshold C /\
    inliner_shape_ok_at ShapeO2 C /\
    inliner_site_fresh C
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids C.ctx_functions)) |> /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx C).ctx_functions /\
    fmp_free_ctx C /\
    (!nm. W nm SUBSET P nm) /\
    EVERY (\fn. fn_ptr_ok P fn /\ fn_ptr_ok P (reachable_fn fn))
      C.ctx_functions /\
    inline_ptr_ok P W (functionInlinerContract$reachable_ctx C) ==>
    wf_invoke_targets (functionInlinerContract$reachable_ctx out) /\ ctx_wf (functionInlinerContract$reachable_ctx out)
Proof
  cheat
QED

val lowered_u3_ptr_row =
  subst [``P : string -> num set`` |-> lowered_pmap]
    (every_both ``fn_ptr_ok`` ``u3.cu_context``)

(* The code facts the stages ask beyond the chain, from the code alone: no
   dead set, no run state.  The entry member reads the inliner's input shape
   here at any entry state. *)
Theorem o2_pre_walk_stage_code:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
      SOME (u3,s3) /\
    (* the count bound at the DRET input, by the two count lemmas *)
    ^(inst_count_bound ``u2.cu_context``) ==>
    (* the walk-input supplier: the shapes at ShapeO2 *)
    o1_ctx_shape_at ShapeO2 u1.cu_context /\
    inliner_shape_ok_at ShapeO2 u3.cu_context /\
    (* the pointer row at the lowered map; the pointer judgment is folded
       from its stage rows in o2_walk_src_inv_from_lowering *)
    ^lowered_u3_ptr_row /\
    (* text under replacement *)
    inliner_input_guard u3.cu_context /\
    (* the two rows o2_inliner_output_reachable_wf asks beyond the chain, at
       the inliner's input: both follow from inliner_input_guard above by
       landed inliner_initial_id_bound and inliner_input_guard_names (site
       freshness); the entry length from the count bound (u3 = u2) *)
    inliner_site_fresh u3.cu_context
      <| is_inline_count := 0; is_label_counter := 0;
         is_next_inst_id := FOLDL (\n id. MAX n (SUC id)) 0
           (FLAT (MAP fn_ir_inst_ids u3.cu_context.ctx_functions)) |> /\
    EVERY (\fn. LENGTH (fn_entry_insts fn) < dimword (:256))
      (functionInlinerContract$reachable_ctx u3.cu_context).ctx_functions /\
    fmp_free_ctx u3.cu_context
Proof
  cheat
QED

val universal_windows = ``
  \fn. !opening a mids closing r. extend_decode_window_ok fn opening a mids closing r
``;

val prune_input = ``
  \fn. wf_function fn /\
    EVERY (\bb. bb_well_formed bb /\
      extend_window_targets (LAST bb.bb_instructions) =
        get_successors (LAST bb.bb_instructions)) fn.fn_blocks
``;

val forwarding_pair = ``
  PS_MapFunctions [CFP_Simple VP_InternalReturnCopyForwarding;
                   CFP_Simple VP_ReadonlyInvokeArgCopyForwarding]
``;

val pre_inliner_runs = ``
  \rp raw st cfg st1 copied st2 src st3.
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      raw st = SOME (cfg,st1) /\
    run_pipeline_stage rp ^forwarding_pair cfg st1 = SOME (copied,st2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      copied st2 = SOME (src,st3)
``;

val reachable_restore_geometry = ``
  \fn. ^prune_input fn /\
    (!bb. MEM bb fn.fn_blocks ==> fn_reachable fn bb.bb_label) /\
    (!i j v. MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
      i.inst_opcode = DALLOCA /\ j.inst_opcode = DALLOCA /\
      i.inst_outputs = [v] /\ j.inst_outputs = [v] ==> i = j)
``;

(* copy, dropped when the heads merge *)
Theorem lowered_unit_witness_decode_windows_pre_inliner:
  (if deploy then lower_vyper_deploy_unit_mods mods exps rp runtime_bc
   else lower_vyper_runtime_unit_mods mods exps rp) = SOME raw /\
  check_contract deploy layouts addr mods = SOME art /\
  EVERY wf_function raw.cu_context.ctx_functions /\
  ^pre_inliner_runs rp raw st cfg st1 copied st2 src st3 /\
  o1_ctx_shape raw.cu_context /\ ALL_DISTINCT (unit_label_namespace raw) /\
  ir_supply_inst_ok st /\
  EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks)
    raw.cu_context.ctx_functions /\
  EVERY wf_function cfg.cu_context.ctx_functions /\
  EVERY no_dret copied.cu_context.ctx_functions /\
  EVERY ^reachable_restore_geometry src.cu_context.ctx_functions ==>
  EVERY ^universal_windows src.cu_context.ctx_functions
Proof
  cheat
QED

(* Its proof uses o2_pre_walk_stage_code, o2_scfg_all_reachable,
   o2_scfg_outputs_single and o2_dret_identity. *)
Theorem o2_pre_inline_restore_geometry:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      u2 s2 = SOME (u3,s3) ==>
    EVERY ^reachable_restore_geometry u3.cu_context.ctx_functions
Proof
  cheat
QED

Theorem o2_pre_inline_defs_reach_uses:
  !deploy mods exps rp runtime_bc unit layouts addr art u1 s1 u2 s2 u3 s3.
    ^lowering_premises /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
      unit (init_ir_supply unit) = SOME (u1,s1) /\
    run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
    run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar])
      u2 s2 = SOME (u3,s3) ==>
    EVERY fn_defs_reach_uses u3.cu_context.ctx_functions
Proof
  cheat
QED

Theorem o2_walk_inline_stage_inv_remainder:
  !C C' D vs threshold.
    C' = function_inliner_ctx threshold C /\
    o1_run_state_ok vs /\ dead_wf D /\
    inliner_stage_inv_at ShapeO2 D C vs /\
    inliner_scoped_input_guard C /\
    EVERY ^universal_windows (functionInlinerContract$reachable_ctx C).ctx_functions /\
    inliner_o2_input_memory_ok_at F C vs /\
    inlined_allocas_fit vs C' /\ inlined_dallocas_fit vs C' /\
    mem_inv (\ctx fn inst s.
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s) C' vs ==>
    inliner_stage_inv_at ShapeO2 D C' vs
Proof
  cheat
QED

(* The size row before the n-th gas reading, at the units before the inliner. *)
fun dalloca_size_row C = ``
  !fn inst s.
    raw_reachable vs ^C fn inst s /\ o1SafeUpto$gas_cut n vs s ==>
    memSafeRun$dalloca_size_bound inst s``

val pre_inline_runs = ``
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_SimplifyCFG])
    unit (init_ir_supply unit) = SOME (u1,s1) /\
  run_pipeline_stage rp ^pair_stage u1 s1 = SOME (u2,s2) /\
  run_pipeline_stage rp (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
    SOME (u3,s3)``

(* ===== Stage inputs, up to the n-th gas reading ===== *)

(* In-section reads on the run before the n-th gas reading, with the code and
   data section of the start state: the clause the code-end row asks. *)
fun in_section_upto C = ``
  mem_inv (\ctx fn inst s.
    o1SafeUpto$gas_cut n vs s ==>
    memSafeRun$inst_dload_in_section inst s /\
    s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section) ^C vs``

(* The in-section row at the inliner's input, from the row at the lowered
   unit.  Owed, three legs, as o2_pre_inline_safe_upto: SimplifyCFG, the
   context equation, and o2_dret_identity. *)
Theorem o2_pre_inline_dload_in_section:
  !deploy mods exps rp runtime_bc unit layouts addr art
   u1 s1 u2 s2 u3 s3 n vs.
    ^lowering_premises /\ ^pre_inline_runs /\
    u2.cu_context = u1.cu_context /\ o1_run_state_ok vs /\
    ^(in_section_upto ``unit.cu_context``) ==>
    ^(in_section_upto ``u3.cu_context``)
Proof
  cheat
QED

(* The room rows of o2_pre_walk_upto_F at the inliner's output, before the
   n-th gas reading, with the pointer clause in the scoped form.  The whole run
   is n = SUC (LENGTH vs.vs_gas_readings).  The static frame row has no cut.
   The code rows are o2_pre_walk_stage_code's, which asks the count bound at u2;
   the caller has it in lowered_pair_facts.  Cut safety and the size row
   are asked at the inliner's input, as o2_inliner_output_dalloca_sizes_upto
   takes them, and the in-section row there too, so no run row before the inliner is owed here and one text serves
   both paths.  On the first path they are o2_pre_inline_safe_upto,
   o2_pre_inline_dalloca_sizes_upto and o2_pre_inline_dload_in_section. *)
Theorem o2_pre_walk_stage_inputs:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold
   u1 s1 u2 s2 u3 s3 u4 s4 D lo n vs.
    ^lowering_premises /\ ^pre_inline_runs /\
    run_pipeline_stage rp (PS_InlineFunctions threshold) u3 s3 = SOME (u4,s4) /\
    ^(inst_count_bound ``u2.cu_context``) /\
    dead_wf D /\ o1_run_state_ok vs /\
    o1SafeUpto$o1_safe_upto D lo n u3.cu_context vs /\
    ^(dalloca_size_row ``u3.cu_context``) /\
    ^(in_section_upto ``u3.cu_context``) /\
    ^(output_room ``u4.cu_context``) /\ ^start_bounds ==>
    inlined_allocas_fit vs u4.cu_context /\
    mem_inv (\ctx fn inst s.
      o1SafeUpto$gas_cut n vs s ==>
      dalloca_no_wrap inst s /\
      s.vs_alloca_next + 32 * ctx_dload_count ctx < 2 ** 254 /\
      inl_scoped_headroom_at (inl_restore_interior_at fn s) ctx fn inst s /\
      memSafeRun$inst_dload_in_section inst s /\
      s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
      u4.cu_context vs
Proof
  cheat
QED

Theorem probe_facts_chain:
  ^(chain ``u1.cu_context``) /\ ^pair_facts ==> ^(chain ``u2.cu_context``)
Proof
  strip_tac >>
  qpat_assum `o1_src_inv _ _ _` (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
  `fixed_region_reserved lo u2.cu_context` by fs[fixed_region_reserved_def] >>
  `fmp_free_ctx u2.cu_context` by fs[fmp_free_ctx_def, EVERY_CONJ] >>
  res_tac >> rewrite_tac[o1_src_inv_parts] >> fs[] >> metis_tac[]
QED

(* ===== 1. The body ===== *)

(* TEMPORARILY CHEATED - o2_pre_walk_stage_inputs is indexed by a readings
   count and no longer gives inliner_input_memory_ok; the inliner lane rebuilds
   this proof over the new texts; original body:
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `run_pipeline_stages _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [run_pipeline_stages_def, AllCaseEqs(), PULL_EXISTS] >>
  ntac 4 (asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  rename1 `run_pipeline_stage _ (PS_MapFunctions [CFP_Simple VP_DretDesugar]) u2 s2 =
             SOME (u3,s3)` >>
  drule_all o2_lowered_chain >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  drule_all o2_pre_walk_stage_inputs >> strip_tac >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1_source_unit_ok_ctx_shape >> fs[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[unit_wf_def, unit_labels_wf_namespace] >>
  assume_tac (Q.INST [`unit` |-> `unit`] init_ir_supply_inst_ok) >>
  drule_all scfg_chain >> strip_tac >>
  drule scfg_inst_count_bound >> rpt (disch_then drule) >> strip_tac >>
  drule_all o2_pre_walk_stage_code >> strip_tac >>
  `^(subst [``P : string -> num set`` |-> lowered_pmap] (chain ``u2.cu_context``))` by
    (mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.INST [`P` |-> `^lowered_pmap`, `Wp` |-> `^lowered_w`] probe_facts_chain)) >>
     CONV_TAC (DEPTH_CONV BETA_CONV) >>
     RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
     disch_then irule >> asm_rewrite_tac[]) >>
  `!nm. ^lowered_w nm SUBSET ^lowered_pmap nm` by simp[pred_setTheory.SUBSET_DEF] >>
  `EVERY wf_function unit.cu_context.ctx_functions /\ EVERY wf_function u1.cu_context.ctx_functions` by
    fs[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def, o1_ctx_shape_at_def, o1_fn_shape_at_def] >>
  `EVERY (\fn. scfg_static fn /\ EVERY no_phis fn.fn_blocks) unit.cu_context.ctx_functions` by
    (qpat_assum `o1_ctx_shape unit.cu_context` mp_tac >>
     qpat_assum `EVERY (\fn. fn_defs_reach_uses fn /\ _) unit.cu_context.ctx_functions` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >>
     simp[EVERY_MEM, o1_ctx_shape_def, o1_fn_shape_def, simplifyCfgStaticInterfaceTheory.scfg_static_def,
          cfgTransformTheory.no_phis_def] >> rpt strip_tac >> res_tac
     >- (irule simplifyCfgShapeCoreTheory.fn_shape_ok_scfg_shape >> first_assum ACCEPT_TAC)
     >- (irule simplify_cfg_fn_ok_no_phi >> simp[EVERY_MEM]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> i.inst_opcode <> PHI` (qspec_then `inst` mp_tac) >>
     simp[fn_insts_def, unitShapeDefsTheory.unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >> metis_tac[]) >>
  `EVERY no_dret u2.cu_context.ctx_functions` by
    (qpat_assum `EVERY (\fn. fn_ptr_ok _ fn /\ _) u2.cu_context.ctx_functions` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >>
     simp[EVERY_MEM, dretDesugarDefsTheory.no_dret_def] >> rpt strip_tac >>
     rename1 `MEM fn u2.cu_context.ctx_functions` >> first_x_assum drule >> strip_tac >>
     qpat_x_assum `fn_ptr_ok _ fn` (strip_assume_tac o REWRITE_RULE [fn_ptr_ok_def]) >>
     qpat_x_assum `!i. MEM i (fn_insts fn) ==> _` drule >> gvs[]) >>
  drule_all_then assume_tac (BETA_RULE o2_pre_inline_restore_geometry) >>
  mp_tac (Q.INST [`raw` |-> `unit`, `cfg` |-> `u1`, `copied` |-> `u2`, `src` |-> `u3`,
    `st` |-> `init_ir_supply unit`, `st1` |-> `s1`, `st2` |-> `s2`, `st3` |-> `s3`]
    (BETA_RULE lowered_unit_witness_decode_windows_pre_inliner)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `EVERY ^universal_windows (functionInlinerContract$reachable_ctx u3.cu_context).ctx_functions` by
    (qpat_assum `EVERY ^universal_windows u3.cu_context.ctx_functions`
       (fn th => rpt (pop_assum (K ALL_TAC)) >> mp_tac th) >>
     simp[functionInlinerContractTheory.reachable_ctx_def, EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `u3.cu_context = u2.cu_context` by
    (irule o2_dret_identity >> fs[EVERY_MEM] >> metis_tac[]) >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])) >>
  drule_all_then assume_tac o2_pre_inline_defs_reach_uses >>
  drule_then (assume_tac o CONJUNCT1) inliner_shape_context_functions_at >>
  mp_tac (Q.INST [`P` |-> `^lowered_pmap`, `C` |-> `u3.cu_context`] src_inv_o2_entry) >>
  impl_tac >- (fs[EVERY_MEM, fmp_free_ctx_def] >> metis_tac[inline_pruned_pre_fmp_syntax_ok]) >> strip_tac >>
  `inliner_o2_input_memory_ok_at F u3.cu_context vs` by
    (qpat_assum `inliner_input_memory_ok _ _` (strip_assume_tac o PURE_REWRITE_RULE
       [inliner_input_memory_ok_def, GSYM ptr_discipline_of_fn_ptr_ok, ptr_discipline_of_run_ok]) >>
     PURE_REWRITE_TAC [inliner_o2_input_memory_ok_at_def, ptr_discipline_of_run_ok] >>
     asm_rewrite_tac[] >> qexists_tac `lo` >> asm_rewrite_tac[] >>
     qexists_tac `^lowered_pmap` >> fs[EVERY_MEM]) >>
  `inliner_scoped_input_guard u3.cu_context` by
    (fs[inliner_input_guard_def, inliner_scoped_input_guard_def, EVERY_MEM] >>
     metis_tac[SIMP_RULE bool_ss [EVERY_MEM]
       functionInlinerRestoreDisciplineTheory.inl_restore_discipline_no_setfmp]) >>
  `inliner_stage_inv_at ShapeO2 D u3.cu_context vs` by
    (rewrite_tac[inliner_stage_inv_at_def] >> asm_rewrite_tac[] >>
     qexistsl_tac [`^lowered_pmap`,`^lowered_w`] >> fs[EVERY_MEM, inliner_fn_row_def,
       functionInlinerContractTheory.reachable_ctx_def, fcgReachableContextTheory.reachable_ctx_def]) >>
  `pre.cu_context = function_inliner_ctx threshold u3.cu_context` by
    (qpat_x_assum `run_pipeline_stage _ (PS_InlineFunctions _) _ _ = _` mp_tac >>
     simp[run_pipeline_stage_def] >> strip_tac >> gvs[]) >>
  `wf_invoke_targets (functionInlinerContract$reachable_ctx pre.cu_context) /\
   ctx_wf (functionInlinerContract$reachable_ctx pre.cu_context)` by
    (qspecl_then [`u3.cu_context`, `threshold`, `pre.cu_context`, `^lowered_pmap`,
                  `^lowered_w`]
       mp_tac o2_inliner_output_reachable_wf >>
     impl_tac >- (asm_rewrite_tac[] >> fs[o1_src_inv_parts]) >>
     simp[]) >>
  drule_all_then assume_tac o2_walk_inline_stage_inv_remainder >>
  qspecl_then [`pre`,`fcg_analyze pre.cu_context`,`D`,`vs`] mp_tac
    (REWRITE_RULE [GSYM inliner_stage_inv_at_f_def] o2_inliner_stage_inv_prune_F) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
  simp[inliner_stage_inv_at_def]
QED
*)
Theorem o2_walk_src_inv_from_pair_facts:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^caller_premises /\ ^pair_runs /\ ^lowered_pair_facts ==>
    ^caller_conclusion
Proof
  cheat
QED

(* ===== 2. The first path's supplier ===== *)

(* No pair run and no pair text: the equation and facts at u1. *)
Theorem o2_pair_facts_from_context_eq:
  !u1 u2 P Wp D vs.
    u2.cu_context = u1.cu_context /\
    EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
    ^(every_both ``no_ptr_eq`` ``u1.cu_context``) /\
    EVERY (\fn. fn.fn_eom = NONE) u1.cu_context.ctx_functions /\
    EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions /\
    inline_ptr_ok P Wp (functionInlinerContract$reachable_ctx u1.cu_context) /\
    ^(inst_count_bound ``u1.cu_context``) ==>
    ^pair_facts
Proof
  rpt gen_tac >> strip_tac >> asm_rewrite_tac[]
QED

(* ===== 4. The two callers ===== *)

(* The first path, from 1 and 2.  o2_idle_fwd_pre_walk_context
   (o2IdleFwdTexts) concludes the equation. *)
Theorem o2_walk_src_inv_from_lowering_context_eq:
  !deploy mods exps rp runtime_bc unit layouts addr art threshold pre supply
   fcg walk D vs u1 s1 u2 s2.
    ^caller_premises /\ ^pair_runs /\
    u2.cu_context = u1.cu_context ==>
    ^caller_conclusion
Proof
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  drule_all o2_lowered_chain >> strip_tac >>
  drule_all o2_lowered_src_code >> strip_tac >>
  drule_all lowered_source_unit_ok >> strip_tac >>
  `o1_ctx_shape unit.cu_context` by
    (irule o1_source_unit_ok_ctx_shape >> fs[]) >>
  `ALL_DISTINCT (unit_label_namespace unit)` by
    fs[unit_wf_def, unit_labels_wf_namespace] >>
  assume_tac (Q.INST [`unit` |-> `unit`] init_ir_supply_inst_ok) >>
  drule_all scfg_chain >> strip_tac >>
  drule scfg_inst_count_bound >> rpt (disch_then drule) >> strip_tac >>
  `inline_ptr_ok ^lowered_pmap ^lowered_w (functionInlinerContract$reachable_ctx u1.cu_context)` by
    (drule_all o2_lowered_inline_ptr_ok >> strip_tac >>
     drule_all (cj 5 o2LoweredWalkShapeTheory.o2_lowered_walk_shapes) >> strip_tac >>
     `EVERY (\fn. EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn))
        unit.cu_context.ctx_functions` by fs[EVERY_CONJ] >>
     drule_all o2_simplify_cfg_inline_ptr_ok >> simp[]) >>
  qpat_assum `o1_src_inv D u1.cu_context vs`
    (strip_assume_tac o REWRITE_RULE [o1_src_inv_parts]) >>
  `EVERY pre_fmp_syntax_ok u1.cu_context.ctx_functions /\
   EVERY (\fn. fn.fn_fmp_signature = NONE) u1.cu_context.ctx_functions` by
    fs[fmp_free_ctx_def, EVERY_CONJ] >>
  mp_tac (Q.INST [`P` |-> `^lowered_pmap`, `Wp` |-> `^lowered_w`] (SPEC_ALL o2_pair_facts_from_context_eq)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  first_assum (fn run => mp_tac (Q.SPECL [`deploy`,`mods`,`exps`,`rp`,`runtime_bc`,`unit`,`layouts`,`addr`,`art`,
    `threshold`,`pre`,`supply`,`fcg_analyze pre.cu_context`,
    `prune_unit_fcg_unreachable pre (fcg_analyze pre.cu_context)`,`D`,`vs`,`u1`,`s1`,`u2`,`s2`]
    o2_walk_src_inv_from_pair_facts)) >>
  impl_tac >- (rpt conj_tac >> TRY REFL_TAC >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED
