Theory bodyFullExtend
Ancestors
  valueInfMemory[qualified]
  bodyFullExtendSource bodyFullExtendCodeCuts bodyFullPredsMods bodyFullPreds
  bodyAppendNestedReceiver[qualified] bodyAppendSlotTail[qualified]
  bodyFullPostsMods bodySimFull bodyInvSplit bodyInvCodeProps targetPlaceSim
  vyperSubscriptOverlap vyperStorageTrace gasOutcomeInitialDomainMods
  gasOutcomeFullReferenceMods gasOutcomeFullBindMods gasOutcomeFullCompose gasOutcomeFullZeroPrefixMods exprSimDefs bodyPtrDefs fragExec loweringPosts
  gasSummary vyperStorageFootprint vyperInterpreter vyperState list
  bodyFullExtendRhs bodyFullAssignRhsRead
  bodyFullBopOperandEntry exprVvLinkedProjection bodyFullIfExpReach bodySimAugPlaceLoad
  targetSubscriptMemory targetPtrFacts bodyFullTargetDefs venomState
  exprSimProps ptrDiscipline bodyFullExtendFrame bodyFullExtendMemory bodyFullExtendMemoryPost
  bodyFullExtendSlots bodyFullExtendSlotsPost bodyFullExtendCode bodyFullExtendBounds bodyFullExtendStage
  typedMemoryCopy typedCopyOriginPtrBase typedCopyLayoutPtr reasonCopySourcePtr
  accountsRelProps storageDecodeAgree stmtSimAssignStorageCopy vyperStorageRegionWrite
  vyperValue vyperStorage vyperTypeValues vyperTypeInvariants vyperTyping context gasContext
  vyperTypeSystem
  vyperStorageBackend vyperLookupStorage vyperTypeStatePreservation
  stmtSimAugAssignPlaceStorage vyperFiniteStoragePreservation
  bodySimStmtFacts exprSimAbiDecodeCompose stmtSimForRounds gasOutcomeFull gasOriginPtrLabels
  exprSimMemorySource exprSimSource exprBodyPreProps exprOperandVar exprOperandRefs[qualified]
  bodyCopyReadPhysicalTypeMods loweringStateRelDefs stmtLoweringMono
  bodyMemoryDefs typedCopyCompatibility gasOutcomeFullMods
  targetLocalLive assignEmptyEntryTyping placeMemoryProtectedFrame bodyFullMemoryFrames
  bodyFullShadowBodyInv stateRelProj nameLoweringProps exprLoweringProps assignTuplePtrCopyLen
  bodyFullExtendImmutableReference bodyFullExtendImmutablePost bodyFullTargetRoots targetIndexPreProjection
  bodyFullSubscriptLiveImmSelect
  bodySimEntry tupleImmutableCursorSource vyperTypeEnv bodyFullExtCallCtorCopyReplay
  bodyPtrBytestringBuiltinsWindowGhost
  targetPlaceSimCases targetPlaceSimCasesBase vyperExprNoControl
  valueEncoding valueEncodingProps valueEncodingDefs valueEncodingTyping
  memoryValueTyping memoryValueFrame
  venomLayout createSizeExit fragGasOriginPtrDead staticWriteExit
  placeRelayoutOutcome placeRelayoutFrag placeMemoryStateRebuild
  bodyFullShared bodyFullPathHistory fragGasOriginPtrLoop fragGasOriginPtr fragGasOrigin fragGasMode
  vyperEvalExprPreservesScopesDom vyperScopePreservation
  stmtSimDefs exprOpenPrimitives emitHelper venomInst venomMemDefs
  gasOutcomeFullPostMods gasOutcomeFullPostPathMods
  bodyGhostSiteFragment[qualified,ignore_grammar] loweringParamPrefix[qualified,ignore_grammar]
  stmtLowering[qualified,ignore_grammar]
  exprLowering exprSimHypsDefs compileEnv vyperAST vyperTypeSystem finite_map
  immutableRegionTypingProps vyperTypeCallGraph
Libs
  monadsyntax bodyArrayRecheckLib

Triviality extend_compiled_suffix_open:
  compile_extend_array cenv dst loc elem cap src_ty vv sa = ((),sb) /\
  fn_has_code sa sb func ==> ~block_is_terminated sb
Proof
  strip_tac >> drule_all_then strip_assume_tac extend_array_code_cuts >>
  qpat_assum `emit_void SETFMP _ _ = _` (mp_tac o MATCH_MP emit_void_terminated) >> simp[is_terminator_def]
QED

val extend_tail_old_vars_tac =
  `!x. not_fresh_at after_unwrap x ==> lookup_var x finished = lookup_var x unwrapped /\
      FLOOKUP Gf x = FLOOKUP Gu x /\ op_taint tf (Var x) = op_taint tu (Var x)` by
    (qx_gen_tac `name` >> strip_tac >>
     `not_fresh_at after_stage name` by
       (irule compiler_ci_mono_not_fresh >> qexists_tac `after_unwrap` >> simp[]) >>
     `not_fresh_at after_assert name` by
       (qpat_assum `!x. not_fresh_at after_stage x ==> not_fresh_at after_assert x` irule >>
        first_assum ACCEPT_TAC) >>
     qpat_assum `!x. not_fresh_at after_assert x ==> lookup_var x finished = _ /\ _`
       (qspec_then `name` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `!x. not_fresh_at after_stage x ==> lookup_var x ready = _ /\ _`
       (qspec_then `name` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (qspec_then `name` (drule_then (assume_tac o SIMP_RULE (srw_ss()) [lookup_var_def])) o
         cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     rpt conj_tac >> simp[lookup_var_def]);

val extend_compiler_frame_tac =
  `ci_mono sp after_unwrap /\ ci_mono sa after_unwrap /\ ci_mono sa sb` by
    (qpat_assum `ci_mono sp sm` mp_tac >>
     qpat_assum `ci_mono sm sr` mp_tac >>
     qpat_assum `ci_mono sr after_unwrap` mp_tac >>
     qpat_assum `ci_mono sa sp` mp_tac >>
     qpat_assum `ci_mono sp sb` mp_tac >>
     POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_trans]) >>
  `sa.cs_next_id <= sp.cs_next_id /\ sp.cs_next_id <= after_unwrap.cs_next_id /\
   sa.cs_next_var <= sb.cs_next_var` by
    (qpat_assum `ci_mono sa sp` (assume_tac o cj 3 o REWRITE_RULE [ci_mono_def]) >>
     qpat_assum `ci_mono sp after_unwrap` (assume_tac o cj 3 o REWRITE_RULE [ci_mono_def]) >>
     qpat_assum `ci_mono sa sb` (assume_tac o cj 2 o REWRITE_RULE [ci_mono_def]) >>
     simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x /\ not_fresh_at sr x /\
    not_fresh_at after_unwrap x` by
    (qx_gen_tac `name` >> strip_tac >>
     `not_fresh_at sp name` by
       (match_mp_tac (Q.INST [`sa` |-> `sa`,`sb` |-> `sp`] compiler_ci_mono_not_fresh) >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     `ci_mono sp sr` by
       (qpat_assum `ci_mono sp sm` mp_tac >> qpat_assum `ci_mono sm sr` mp_tac >>
        POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_trans]) >>
     `not_fresh_at sr name` by
       (match_mp_tac (Q.INST [`sa` |-> `sp`,`sb` |-> `sr`] compiler_ci_mono_not_fresh) >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     `not_fresh_at after_unwrap name` by
       (match_mp_tac (Q.INST [`sa` |-> `sr`,`sb` |-> `after_unwrap`] compiler_ci_mono_not_fresh) >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC);

val extend_variable_frame_tac =
  `(!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x finished = SOME w) /\
   (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP unwrapped.vs_allocas aid = SOME b)` by
    (qpat_assum `expr_post hh ctx func cenv cx e mid sp after_unwrap target_state rhs_state _ _ unwrapped`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [expr_post_def]) >>
     conj_tac
     >- (qx_genl_tac [`name`,`word_val`] >> strip_tac >>
         `lookup_var name target_state = SOME word_val` by simp[] >>
         `lookup_var name unwrapped = SOME word_val` by simp[] >> simp[]) >>
     qx_genl_tac [`alloc_id`,`alloc_entry`] >> strip_tac >>
     `FLOOKUP target_state.vs_allocas alloc_id = SOME alloc_entry` by simp[] >> simp[]);

val extend_target_horizon_tac =
  `valid_horizon cx st0 hh mid.storage_trace` by simp[] >>
  `valid_horizon cx st0 hh es.storage_trace` by
    (`?delta. mid.storage_trace = es.storage_trace ++ delta` by
       (`storage_trace_frame (eval_target_reference cx t)` by simp[append_reference_trace_frame] >>
        drule_all_then mp_tac storage_trace_frame_prefix >> simp[Abbr `gas_target`]) >>
     metis_tac[valid_horizon_append]);

val extend_target_path_tac =
  extend_target_horizon_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?q src. _ /\ _) /\ _`
    (qspec_then `hh` (fn th => qpat_assum `valid_horizon cx st0 hh mid.storage_trace`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP th))) >>
  `gas_origin_ptr_path F (DF hh,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (s0,G0,tn0) target_marks (OK target_state,Gm,tm)` by simp[];

val extend_path_frame_tac =
  `s0.vs_alloca_next <= finished.vs_alloca_next` by
    (qpat_assum `s0.vs_alloca_next <= target_state.vs_alloca_next` mp_tac >>
     qpat_assum `target_state.vs_alloca_next <= gu.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next <= unwrapped.vs_alloca_next` mp_tac >>
     qpat_assum `finished.vs_alloca_next = unwrapped.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G0 x /\
    op_taint tf (Var x) = op_taint tn0 (Var x)` by
    (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (assume_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gu tu`
       (assume_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     qx_gen_tac `name` >> strip_tac >>
     `FLOOKUP Gu name = FLOOKUP Gm name /\ op_taint tu (Var name) = op_taint tm (Var name)` by simp[] >>
     `FLOOKUP Gm name = FLOOKUP G0 name /\ op_taint tm (Var name) = op_taint tn0 (Var name)` by simp[] >>
     simp[]) >>
  `return_buf_frame d cenv sb finished` by
    (irule return_buf_frame_frame >> qexistsl_tac [`cenv`,`s0`,`sa`] >>
     simp[]) >>
  `alloca_history func finished` by
    (`alloca_inv gu` by
       (qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==>
          stmt_state_rel H _ _ _ _ _ gu /\ _`
         (qspec_then `hh` (fn th => qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace`
           (ACCEPT_TAC o cj 2 o REWRITE_RULE [stmt_state_rel_def] o cj 1 o MATCH_MP th)))) >>
     drule_all_then ACCEPT_TAC body_full_path_alloca_history);

val extend_success_lands_tac =
  `ff with gas_obs := [] = ff` by simp[evaluation_state_component_equality] >>
  qpat_assum `ff with gas_obs := [] = ff` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
  simp[stmt_lands_def,cenv_top_ext_def,evaluation_state_component_equality];

val extend_return_buffer_tac =
  `!bw capacity. d = SOME (bw,capacity) ==>
    allocas_from (w2n bw + capacity) target_state` by
    (qpat_assum `gas_origin_ptr_path F (DF hh,_,_,_,_,_) (s0,G0,tn0) target_marks
         (OK target_state,Gm,tm)` (mp_then Any mp_tac return_buf_allocas_path) >>
     disch_then (drule_then (drule_then ACCEPT_TAC))) >>
  `!bw capacity. d = SOME (bw,capacity) ==>
    allocas_from (w2n bw + capacity) gu` by
    (`gas_origin_ptr_path F (DF hh,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
       (target_state,Gm,tm) marks (OK gu,Gg,tg)` by
       (qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==>
          (?v. _) /\ gas_origin_ptr_path F _ _ marks (OK u,Gr,trhs)`
          (qspec_then `hh` (fn th => qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace`
            (mp_tac o MATCH_MP gas_origin_ptr_path_append o CONJUNCT2 o MATCH_MP th))) >>
        disch_then (qspecl_then [`u`,`Gr`,`trhs`,`[]`,`OK gu`,`Gg`,`tg`] mp_tac) >>
        simp[]) >>
     qpat_assum `gas_origin_ptr_path F (DF hh,_,_,_,_,_) (target_state,Gm,tm) marks
        (OK gu,Gg,tg)` (mp_then Any mp_tac return_buf_allocas_suffix) >>
     disch_then (drule_then (drule_then ACCEPT_TAC))) >>
  `!bw capacity. d = SOME (bw,capacity) ==>
    allocas_from (w2n bw + capacity) finished` by
    (qpat_assum `gas_origin_ptr_path F (DF hh,_,_,_,_,_) (gu,Gg,tg) [] (OK finished,Gf,tf)`
       (mp_then Any mp_tac return_buf_allocas_suffix) >>
     disch_then (drule_then (drule_then ACCEPT_TAC))) >>
  `return_buf_sep d cenv ff finished` by
    (irule (INST_TYPE [alpha |-> ``:256``] return_buf_sep_locals_kept) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`hh`,`ctx`,`cx`,`es`,`func`,`s0`,`sa`] >>
     qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> stmt_state_rel _ _ _ _ _ _ s0 /\ _`
       (qspec_then `hh` (fn th => qpat_assum `valid_horizon cx st0 hh es.storage_trace`
         (assume_tac o cj 1 o MATCH_MP th))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC);

fun extend_alloca_frame_tac return_buffer_tac =
  `alloca_frame cenv mid sp target_state cenv rhs_state unwrapped` by
    (irule (INST_TYPE [alpha |-> ``:256``] expr_post_alloca_frame) >>
     qpat_assum `expr_post hh ctx func cenv cx e mid sp after_unwrap target_state rhs_state _ _ unwrapped`
       (irule_at Any) >> simp[]) >>
  `alloca_frame cenv es sa s0 cenv rhs_state unwrapped` by
    (irule alloca_frame_trans >> qexistsl_tac [`cenv`,`mid`,`target_state`,`sp`] >> simp[]) >>
  return_buffer_tac >>
  conj_tac >-
    (irule alloca_frame_trans >>
     qexistsl_tac [`cenv`,`rhs_state`,`unwrapped`,`after_unwrap`] >> simp[ci_mono_def]) >>
  `!aid off sz i.
     FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa.cs_next_id /\
     (!n b len. local_region cenv es.scopes s0 n b len ==> off+sz <= b \/ b+len <= off) /\
     off <= i /\ i < off+sz /\ i IN tu.t_mem ==> i IN tn0.t_mem` by
    (match_mp_tac (Q.INST [`c1` |-> `cenv`,`e1` |-> `mid`,`s1` |-> `target_state`,
       `sa1` |-> `sp`,`tn1` |-> `tm`]
       (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] alloca_taint_kept_trans)) >>
     qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 Gm tm`
       (assume_tac o cj 2 o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gu tu`
       (assume_tac o cj 2 o REWRITE_RULE [ghost_kept_at_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  match_mp_tac (Q.INST [`c1` |-> `cenv`,`e1` |-> `rhs_state`,`s1` |-> `unwrapped`,
    `sa1` |-> `after_unwrap`,`tn1` |-> `tu`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] alloca_taint_kept_trans)) >>
  qpat_assum `ci_mono sa after_unwrap` (assume_tac o cj 3 o REWRITE_RULE [ci_mono_def]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC;

val extend_ordinary_alloca_frame_tac =
  `alloca_frame cenv es sa s0 cenv mid target_state` by
    (irule (INST_TYPE [alpha |-> ``:256``] target_post_alloca_frame) >>
     qpat_assum `target_post hh ctx func cenv cx es sa sp s0 mid _ _ r target_state`
       (irule_at Any) >> simp[]) >>
  extend_alloca_frame_tac (conj_tac >- first_assum ACCEPT_TAC);

Triviality extend_accesses_include:
  (!key. MEM (WriteAcc (StateRef key)) writes ==>
         target_root t = TopLevelNameTarget key) ==>
  !src id. MEM (WriteAcc (StateRef (src,id)))
    (expr_accesses mods (target_to_expr t) ++ expr_accesses mods e ++ writes) ==>
    MEM (WriteAcc (StateRef (src,id))) (stmts_accesses mods [Extend t e])
Proof
  strip_tac >>
  assume_tac targetPlaceSimCasesBaseTheory.pop_target_accesses >>
  `!t key. target_root t = TopLevelNameTarget key ==>
           MEM (WriteAcc (StateRef key)) (accesses_target t)` by
    (recInduct base_assignment_target_induct >>
     simp[target_root_def,accesses_expr_def]) >>
  simp[expr_accesses_def,stmts_accesses_def,accesses_stmt_def,
       int_calls_stmt_def,reached_functions_def,MAP_APPEND,FLAT_APPEND,MEM_APPEND,
       MEM_MAP,MEM_FLAT] >> metis_tac[]
QED

Triviality extend_ctor_immutable_kept:
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules (target_to_expr t)) cenv cx s0 tn0 v tv /\
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx v tv u tu /\
  (!off len. off+len <= lo ==> mem_bytes_at off len z.vs_memory = mem_bytes_at off len u.vs_memory) /\
  (!i. i < lo /\ i IN tz.t_mem ==> i IN tu.t_mem) /\
  ctor_immutable_kept lo writes cenv cx z tz f tf /\
  (!key. MEM (WriteAcc (StateRef key)) writes ==> target_root t = TopLevelNameTarget key) ==>
  ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Extend t e]) cenv cx s0 tn0 f tf
Proof
  strip_tac >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx v tv z tz` by
    (PURE_REWRITE_TAC [ctor_immutable_kept_def] >>
     qx_genl_tac [`src`,`id`,`off`,`ty`,`itv`] >> strip_tac >>
     qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx v tv u tu`
       (mp_tac o Q.SPECL [`src`,`id`,`off`,`ty`,`itv`] o REWRITE_RULE [ctor_immutable_kept_def]) >>
     asm_rewrite_tac[] >> strip_tac >>
     conj_tac >- simp[] >>
     rpt strip_tac >>
     `i < lo` by decide_tac >>
     `i IN tu.t_mem` by (first_assum MATCH_MP_TAC >> simp[]) >>
     first_assum MATCH_MP_TAC >> simp[]) >>
  qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx v tv z tz`
    (fn rhs => qpat_assum `ctor_immutable_kept lo writes cenv cx z tz f tf`
       (fn store => qpat_assum `ctor_immutable_kept lo _ cenv cx s0 tn0 v tv`
          (fn target => assume_tac
             (MATCH_MP ctor_immutable_kept_append
                (CONJ target (MATCH_MP ctor_immutable_kept_append (CONJ rhs store))))))) >>
  irule ctor_immutable_kept_accesses_mono >>
  qexists_tac `expr_accesses cenv.ce_modules (target_to_expr t) ++
    (expr_accesses cenv.ce_modules e ++ writes)` >>
  conj_tac
  >- (qpat_assum `!key. MEM (WriteAcc (StateRef key)) writes ==>
                     target_root t = TopLevelNameTarget key`
        (ACCEPT_TAC o REWRITE_RULE [GSYM APPEND_ASSOC] o
         MATCH_MP (Q.INST [`mods` |-> `cenv.ce_modules`,`t` |-> `t`,`e` |-> `e`,
                            `writes` |-> `writes`] extend_accesses_include))) >>
  first_assum ACCEPT_TAC
QED

val extend_ordinary_ctor_frame_tac =
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Extend t e]) cenv cx s0 tn0 finished tf` by
    (MATCH_MP_TAC (Q.INST [`v` |-> `target_state`,`tv` |-> `tm`,`u` |-> `u`,`tu` |-> `trhs`,
       `z` |-> `unwrapped`,`tz` |-> `tu`,`writes` |-> `[]`]
       extend_ctor_immutable_kept) >> simp[] >>
     qpat_assum `tg.t_mem = trhs.t_mem` (fn eq =>
       qpat_assum `!i. i < lo /\ i IN tu.t_mem ==> i IN tg.t_mem`
         (ACCEPT_TAC o PURE_REWRITE_RULE [eq])));

Triviality extend_immutable_write_kept:
  contract_inv mods exps ctx cenv cx /\ expr_sim_inv_mods mods cenv cx env ee /\
  FLOOKUP cenv.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  cenv.ce_module_var_type (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME itv /\
  mem_path_offset itv path = SOME (k,ptv) /\ lo <= s.vs_alloca_next /\
  (!b n. b+n <= s.vs_alloca_next /\ regions_disjoint b n (off+k) (type_memory_size ptv) ==>
      mem_bytes_at b n u.vs_memory = mem_bytes_at b n s.vs_memory) /\
  (!i. i < s.vs_alloca_next /\ ~(off+k <= i /\ i < off+k+type_memory_size ptv) /\
      i IN tu.t_mem ==> i IN tn.t_mem) ==>
  ctor_immutable_kept lo [WriteAcc (StateRef (owner,id))] cenv cx s tn u tu
Proof
  strip_tac >>
  drule_then strip_assume_tac mem_path_offset_sound >>
  qpat_assum `contract_inv mods exps ctx cenv cx`
    (strip_assume_tac o REWRITE_RULE [immutable_section_layout_mods_def] o
     MATCH_MP contract_inv_immutable_section_layout) >>
  simp_tac bool_ss [ctor_immutable_kept_def, listTheory.MEM, var_access_11, var_ref_11] >>
  qx_genl_tac [`src`,`name`,`start`,`root_ty`,`root_rt`] >> strip_tac >>
  `?width. immutable_region_mods mods src name start width` by metis_tac[] >>
  `?width. immutable_region_mods mods owner id off width` by metis_tac[] >>
  qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
    qpat_assum `expr_sim_inv_mods mods cenv cx env ee` (fn sim =>
      qpat_assum `immutable_region_mods mods src name start width`
        (strip_assume_tac o MATCH_MP immutable_region_mods_type o
         (fn region => LIST_CONJ [inv,sim,region])) >>
      qpat_assum `immutable_region_mods mods owner id off width'`
        (strip_assume_tac o MATCH_MP immutable_region_mods_type o
         (fn region => LIST_CONJ [inv,sim,region])))) >>
  gvs[] >>
  `regions_disjoint start (type_memory_size root_rt) off (type_memory_size itv)` by
    (qpat_assum `!a b c d e f g h. _ ==> regions_disjoint c d g h`
       (qspecl_then [`src`,`name`,`start`,`type_memory_size root_rt`,
          `owner`,`id`,`off`,`type_memory_size itv`] MATCH_MP_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `regions_disjoint start (type_memory_size root_rt) (k+off) (type_memory_size ptv)` by
    (qpat_assum `regions_disjoint start _ off _` mp_tac >>
     simp[NoAsms,loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  conj_tac
  >- (first_assum MATCH_MP_TAC >> simp[] >> decide_tac) >>
  rpt strip_tac >>
  qpat_assum `!i. _ ==> i IN tn.t_mem` MATCH_MP_TAC >>
  fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac
QED

(* The full path can supply placement once the branch proofs give a
   successful landing. Keep the branch proofs focused on their writeback. *)
val extend_landing_post_tac =
  let
    val placement = prim_mk_const {Thy = "ptrDiscipline", Name = "ghost_sites_placed"}
    val success = ``INL () : unit + exception``
  in
    fn (g as (_, goal)) =>
      let
        val args = snd (strip_comb goal)
        val (params, post) = strip_abs (List.nth (args, length args - 2))
        val (ce, fields) = boolSyntax.dest_exists post
        val result = List.nth (params, 1)
        fun replace field =
          if same_const (fst (strip_comb field)) placement
          then boolSyntax.mk_eq (result, success)
          else field
        val landing_post = list_mk_abs (params, boolSyntax.mk_exists
          (ce, boolSyntax.list_mk_conj (map replace (boolSyntax.strip_conj fields))))
      in
        (irule gas_outcome_full_mods_post_path >> EXISTS_TAC landing_post >> BETA_TAC) g
      end
  end;

Theorem body_extend_case_full:
  !cx t e.
    (!s p mid. eval_target_place cx t s = (INL p,mid) ==>
       body_expr_full_ok_mods mods exps cx e) /\
    body_base_target_full_ok_mods mods exps cx t ==>
    body_stmt_full_ok_mods mods exps cx (Extend t e)
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[body_stmt_full_ok_mods_def, stmt_frag_full_mods_widened] >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `src = cenv.ce_module` by fs[module_body_inv_def] >>
  pop_assum SUBST_ALL_TAC >>
  drule_all_then assume_tac extend_main_target_indices_pre >>
  `!u. expr_sim_inv_mods mods cenv cx env u ==> expr_body_pre_mods mods cenv cx env e u` by
    (mp_tac (Q.INST [`mods` |-> `mods`,`cenv` |-> `cenv`,`cx` |-> `cx`,
       `env` |-> `env`,`e` |-> `e`,`target` |-> `t`,`exps` |-> `exps`,
       `ctx` |-> `ctx`,`bindings` |-> `bindings`,`ret_ty` |-> `ret_ty`,
       `env'` |-> `env'`] extend_main_rhs_pre) >> simp[]) >>
  drule_then (qx_choosel_then [`elem`,`cap`,`src_ty`,`src_cap`] strip_assume_tac)
    extend_typing_target >>
  drule_then (SUBST_ALL_TAC o SYM) contract_inv_cenv_modules >>
  `target_argument_rechecks cx t e = target_argument_overlap cenv.ce_modules t e` by
    fs[target_argument_rechecks_def,cj 1 contract_inv_def] >>
  rewrite_tac[stmt_frag_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then strip_assume_tac extend_paired_code_recheck_cuts >>
  qpat_x_assum `cenv' = cenv` SUBST_ALL_TAC >>
  `compile_stmt cenv lctx ret_ty (Extend t e) sa = ((),sb)` by
    (qpat_assum `stmt_env cenv lctx ret_ty (Extend t e) sa = _` mp_tac >>
     simp[NoAsms, stmt_env_def, stmtLoweringTheory.declare_stmt_local_def, comp_bind_def,
          comp_ignore_bind_def, comp_return_def] >>
     Cases_on `compile_stmt cenv lctx ret_ty (Extend t e) sa` >> simp[NoAsms]) >>
  `cs_extends sa sb` by
    (mp_tac (Q.SPECL [`cenv`,`lctx`,`ret_ty`,`Extend t e`,`sa`]
       (cj 1 compile_stmt_ci_mono)) >> simp[ci_mono_def]) >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sa sb)` by
    (`compile_stmts cenv lctx ret_ty [Extend t e] sa = ((),sb)` by
       (`compile_stmts cenv lctx ret_ty [] sb = ((),sb)` by
          simp[Once stmtLoweringTheory.compile_stmt_def, comp_return_def] >>
        ONCE_REWRITE_TAC[stmtLoweringTheory.compile_stmt_def] >>
        simp[stmtLoweringTheory.declare_stmt_local_def, comp_get_def, comp_bind_def, comp_ignore_bind_def,
             comp_return_def]) >>
     mp_tac (Q.INST [`n` |-> `LENGTH (state_insts sa)`, `st` |-> `sa`,
       `ce` |-> `cenv`, `lc` |-> `lctx`, `ty` |-> `ret_ty`, `ss` |-> `[Extend t e]`]
       loweringParamPrefixTheory.compile_stmts_no_param_suffix) >>
     simp[ctorCallFreeRulesTheory.state_inst_suffix_def, loweringShapeDefsTheory.added_insts_def,
          DROP_LENGTH_NIL, EVERY_MEM, venomInstTheory.is_param_opcode_iff]) >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[evaluate_storage_trace_frame] >> disch_tac >>
  `alloca_inv s0` by
    (qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H _ _ _ _ _ s0 /\ _`
       (qspec_then `storage_trace_horizon es.storage_trace` mp_tac) >>
     impl_tac >- fs[storage_trace_domain_def] >>
     disch_then (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca o cj 1)) >>
  extend_landing_post_tac >>
  conj_tac >-
    (map_every qx_gen_tac [`ms`,`hh`,`res`,`ee`,`G`,`tn`,`u`] >>
     disch_then (CONJUNCTS_THEN2 assume_tac (qx_choose_then `cf` strip_assume_tac)) >>
     `u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts` by
       fs[stmt_lands_def] >>
     qexists_tac `cf` >> asm_rewrite_tac[] >>
     qpat_assum `gas_origin_ptr_path F _ (s0,G0,tn0) ms (OK u,G,tn)` (fn path =>
       irule (REWRITE_RULE [AND_IMP_INTRO]
         (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          bodyGhostSiteFragmentTheory.ghost_sites_placed_compiled_fragment) path))) >>
     qpat_assum `contract_inv _ exps ctx cenv cx` (irule_at Any) >>
     qpat_assum `fn_has_code sa sb func` (irule_at Any) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_then assume_tac extend_target_reference_admissible >>
  Cases_on `immutable_root cx t`
  >- suspend "immutable_capture" >>
  `target_pre_mods cenv.ce_modules cenv cx env t es` by
    simp[target_pre_mods_def] >>
  qspecl_then [`cenv`,`cx`] (qx_choose_then `C`
    (CONJUNCTS_THEN2 (assume_tac o GSYM) (map_every assume_tac o CONJUNCTS)))
    bodyAppendNestedReceiverTheory.append_nested_target_reference_declared_full_kept >>
  qpat_x_assum `!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es st0 vt
      sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _` mp_tac >>
  disch_then (qspecl_then [`t`,`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,
      `func`,`shadow_func`,`env`,`es`,`st0`,`Type (ArrayT elem (Dynamic cap))`,
      `sa`,`sp`,`shadow_sa`,`shadow_sp`,`r`,`ancestors`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> fs[ret_pc_ok_def] >>
               rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` >>
  pure_once_rewrite_tac[cj 1 extend_source_splice] >>
  irule append_reference_bind_full >>
  conj_tac >- irule extend_reference_tail_frame >>
  qexists_tac `\H res ee G tn u. Q1 H res ee G tn u /\ ~u.vs_halted /\ ee.gas_obs = []` >>
  reverse (rpt conj_tac)
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` (irule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >> suspend "target_exit")
  >- simp[Abbr `Q1`,PULL_EXISTS] >>
  suspend "target_success"
QED

Resume body_extend_case_full[immutable_capture]:
  `IS_SOME (type_place_target env t)` by simp[] >>
  drule_all_then (qx_choosel_then [`owner`,`root_id`,`root_ty`]
    (map_every assume_tac o CONJUNCTS)) typed_immutable_target_root >>
  `IS_SOME (FLOOKUP cenv.ce_module_vars (owner,root_id))` by
    (qpat_assum `!key. MEM _ (accesses_stmt (Extend t e)) /\ _ ==> _`
       (qspec_then `(owner,root_id)` MATCH_MP_TAC) >> simp[accesses_stmt_def] >>
     disj1_tac >> qpat_assum `target_root t = TopLevelNameTarget (owner,root_id)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> qid_spec_tac `t` >>
     recInduct base_assignment_target_induct >> simp[target_root_def,accesses_expr_def]) >>
  `gas_admissible (eval_target_place cx t) target_place_res_ok es` by
    (rw[gas_admissible_def] >> Cases_on `res` >- simp[target_place_res_ok_def] >>
     rename1 `eval_target_place cx t (es with gas_obs := gs) = (INR ex,ee)` >>
     `no_control_exc ex` by drule_then ACCEPT_TAC eval_target_place_no_control >>
     `stmt_res_ok lctx (INR ex)` by
       (drule_then assume_tac (cj 3 extend_source_splice) >>
        irule (INST_TYPE [beta |-> ``:evaluation_state``] gas_admissible_result) >>
        qexistsl_tac [`ee`,`es`,`gs`,`eval_stmt cx (Extend t e)`] >> simp[]) >>
     gvs[stmt_res_ok_def,target_place_res_ok_def,no_control_exc_def]) >>
  qspecl_then [`cenv`,`cx`] (qx_choose_then `C`
    (CONJUNCTS_THEN2 (assume_tac o GSYM) (map_every assume_tac o CONJUNCTS)))
    (Q.INST [`mods` |-> `cenv.ce_modules`] body_imm_target_reference_sim_full) >>
  qpat_x_assum `!bt DF lo d PG tops ctx shadow_ctx func shadow_func env es owner root_id st0 ty
      sa sb shadow_sa shadow_sb r ir s0 G0 tn0. _` mp_tac >>
  disch_then (qspecl_then [`t`,`DF`,`lo`,`d`,`PG`,`tops`,`ctx`,`shadow_ctx`,
      `func`,`shadow_func`,`env`,`es`,`owner`,`root_id`,`st0`,`ArrayT elem (Dynamic cap)`,
      `sa`,`sp`,`shadow_sa`,`shadow_sp`,`r`,`ancestors`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >-
    (drule_then assume_tac target_indices_pre_mods_index >>
     simp[] >> fs[ret_pc_ok_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` >>
  pure_once_rewrite_tac[cj 1 extend_source_splice] >>
  irule append_reference_bind_full >>
  conj_tac >- irule extend_reference_tail_frame >>
  qexists_tac `\H res ee G tn u. Q1 H res ee G tn u /\ ~u.vs_halted /\ ee.gas_obs = []` >>
  reverse (rpt conj_tac)
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ Q1 R1` (irule_at Any) >>
      BETA_TAC >> conj_tac >- simp[] >> suspend "immutable_capture_exit")
  >- simp[Abbr `Q1`,PULL_EXISTS] >>
  suspend "immutable_capture_success"
QED

Resume body_extend_case_full[target_exit]:
  simp[Abbr `R1`,NoAsms] >> rpt gen_tac >> disch_tac >>
  pop_assum mp_tac >> POP_ASSUM_LIST kall_tac >> strip_tac >>
  Cases_on `res` >> Cases_on `r'` >> gvs[expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[expr_exit_def,stmt_exit_ptr_def,halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  gvs[expr_exit_def,stmt_exit_ptr_def]
QED

Resume body_extend_case_full[immutable_capture_exit]:
  simp[Abbr `R1`,NoAsms] >> rpt gen_tac >> disch_tac >>
  pop_assum mp_tac >> POP_ASSUM_LIST kall_tac >> strip_tac >>
  Cases_on `res` >> Cases_on `r'` >> gvs[expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[expr_exit_def,stmt_exit_ptr_def,halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  gvs[expr_exit_def,stmt_exit_ptr_def]
QED

fun extend_rhs_tac success exit =
  `expr_body_pre_mods cenv.ce_modules cenv cx env e mid` by
    (irule extend_rhs_pre_after_target >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`gas_target`,`p`,`t`] >>
     simp[Abbr `gas_target`,exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `body_const_cells_agree cenv.ce_modules cx env mid` by
    (irule body_const_cells_agree_target >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     simp[body_const_cells_agree_state_updates,Abbr `gas_target`]) >>
  qabbrev_tac `dst = FST r` >>
  `gas_admissible (bind (bind (eval_expr cx e) (read_result cx)) (\v.
      ignore_bind (if target_argument_overlap cenv.ce_modules t e then
        recheck_target_indices cx src else return ()) (extend_array_place cx p v)))
     (stmt_res_ok lctx) mid` by
    (qpat_assum `gas_admissible (eval_stmt _ _) _ _`
       (mp_tac o REWRITE_RULE [cj 1 extend_source_splice]) >>
     strip_tac >>
     drule_all (SRULE [SF ETA_ss,Abbr `gas_target`] gas_admissible_bind_tail) >>
     simp[get_place_def,bind_return,evaluation_state_component_equality]) >>
  `arg_type_fits (lowered_value_type cenv e) (ArrayT src_ty (Dynamic src_cap))` by
    (qpat_assum `expr_type e = _` (once_rewrite_tac o single o SYM) >>
     irule copy_lowered_fits_mods >>
     qexistsl_tac [`cx`,`env`,`es`,`cenv.ce_modules`] >> simp[]) >>
  `?src_elem n. lowered_value_type cenv e = ArrayT src_elem (Dynamic n)` by
    (qpat_assum `arg_type_fits (lowered_value_type _ _) _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     Cases_on `lowered_value_type cenv e` >> simp[arg_type_fits_def] >>
     rename1 `arg_type_fits (ArrayT _ bound) _` >> Cases_on `bound` >>
     simp[arg_type_fits_def]) >>
  qpat_assum `!dst loc elem cap src_ty src_bound. _ ==> _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_elem`,`Dynamic n`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`vv`,`sm`,`shadow_sm`,`sr`,`shadow_sr`] strip_assume_tac) >>
  `~block_is_terminated sb` by drule_all_then ACCEPT_TAC extend_compiled_suffix_open >>
  `body_expr_full_ok_mods cenv.ce_modules exps cx e` by
    (first_assum irule >> qexistsl_tac [`mid`,`p`,`gas_target`] >> simp[]) >>
  `local_ptrs_reserved cenv sp` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x)` by
    metis_tac[ret_pc_ok_def] >>
  `return_buf_frame d cenv sp target_state` by
    (irule return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[]) >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok mid` by
    (irule forced_expr_admissible_raw >>
     irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> irule body_inv_no_phi_mods >>
     goal_assum (drule_at (Pat `contract_inv _ _ _ _ _`)) >> qexists `func` >> simp[]) >>
  `!fn inst state. frag_reachable ctx func target_state fn inst state ==>
    dalloca_fmp_headroom inst state` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ _ target_marks (OK target_state,_,_)`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
     qpat_assum `!bb. MEM bb func.fn_blocks ==> _` mp_tac >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[gas_origin_ptr_path_dalloca_fmp_headroom]) >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (expr_type e) e mid` by
    (irule expr_vv_sim_full_mods_imp >>
     qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`expr_type e`,`mid`] mp_tac) >>
     simp[]) >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_vv_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sp`,`sm`,`shadow_sp`,`shadow_sm`,`vv`,
    `target_state`,`Gm`,`tm`] mp_tac) >>
  (impl_tac >- (simp[ret_pc_ok_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (eval_expr cx e) _ rhsQ rhsR` >>
  pure_once_rewrite_tac[bind_assoc] >>
  irule gas_outcome_full_mods_vv_read_bind >>
  conj_tac
  >- (gen_tac >> BETA_TAC >>
      qpat_assum `target_argument_rechecks _ _ _ <=> _`
        (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      irule extend_conditional_tail_frame) >>
  qexistsl_tac [`rhsQ`,`rhsR`,`cenv`,`sp`,`sm`,`vv`] >>
  rpt conj_tac
  >- success
  >- simp[Abbr `rhsQ`,PULL_EXISTS]
  >- exit >>
  first_assum ACCEPT_TAC

Resume body_extend_case_full[immutable_capture_success]:
  qx_genl_tac [`target_marks`,`ref`,`mid`,`Gm`,`tm`,`target_state`] >>
  PairCases_on `ref` >> rename1 `INL (pv,src)` >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qunabbrev_tac `Q1` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?owner id path sites tags. _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qabbrev_tac `gas_target = es with gas_obs := gas_explicit target_marks s0.vs_gas_readings` >>
  `eval_target_reference cx t gas_target = (INL (pv,src),mid)` by
    (`mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
     qpat_assum `!tail. eval_target_reference cx t _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC[APPEND_NIL] >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th => REWRITE_TAC[th]) >>
     simp[Abbr `gas_target`]) >>
  qpat_x_assum `pv = PlaceR (ImmutablePlace _ _ _)` SUBST_ALL_TAC >>
  qpat_assum `eval_target_reference cx t gas_target = (INL (PlaceR (ImmutablePlace _ _ _),_),mid)`
    (assume_tac o SIMP_RULE (srw_ss()) [get_place_def,return_def] o MATCH_MP
      (SPEC_ALL (cj 2 extend_source_splice))) >>
  simp[get_place_def,bind_return] >>
  `FST (SND r) = SOME LocCode /\ SND (SND r) = SOME (ValPT (ArrayT elem (Dynamic cap)))` by
    (qpat_assum `imm_target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
       es sa sp s0 mid place_src place_id path (ArrayT elem (Dynamic cap)) r target_state`
       (fn th => let val parts = REWRITE_RULE [imm_target_post_def] th
                 in ACCEPT_TAC (CONJ (cj 3 parts) (cj 4 parts)) end)) >>
  qabbrev_tac `loc = LocCode` >>
  `r = (FST r,SOME loc,SOME (ValPT (ArrayT elem (Dynamic cap))))` by
    (PairCases_on `r` >> gvs[Abbr `loc`]) >>
  qabbrev_tac `p = ImmutablePlace place_src place_id path` >>
  `sa.cs_next_var <= sp.cs_next_var` by
    (qpat_assum `ci_mono sa sp` (ACCEPT_TAC o cj 2 o REWRITE_RULE [ci_mono_def])) >>
  `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x target_state = SOME w` by
    (qpat_assum `imm_target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
       es sa sp s0 mid place_src place_id path (ArrayT elem (Dynamic cap)) r target_state` (ACCEPT_TAC o cj 7 o REWRITE_RULE [imm_target_post_def])) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid target_state /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid Gm tm target_state` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?owner id path sites tags. _) /\ _`
       (qspec_then `H` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
     qpat_assum `imm_target_post H ctx func cenv cx es sa sp s0 mid _ _ _ _ r target_state`
       (strip_assume_tac o REWRITE_RULE [imm_target_post_def]) >> simp[]) >>

  extend_rhs_tac (suspend "immutable_rhs_success") (suspend "immutable_rhs_exit")
QED

Resume body_extend_case_full[target_success]:
  qx_genl_tac [`target_marks`,`ref`,`mid`,`Gm`,`tm`,`target_state`] >>
  PairCases_on `ref` >> rename1 `INL (pv,src)` >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qunabbrev_tac `Q1` >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> (?pv src. _ /\ _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qabbrev_tac `gas_target = es with gas_obs := gas_explicit target_marks s0.vs_gas_readings` >>
  `eval_target_reference cx t gas_target = (INL (pv,src),mid)` by
    (`mid with gas_obs := [] = mid` by simp[evaluation_state_component_equality] >>
     qpat_assum `!tail. eval_target_reference cx t _ = _`
       (qspec_then `[]` mp_tac) >> REWRITE_TAC[APPEND_NIL] >>
     qpat_assum `mid with gas_obs := [] = mid` (fn th => REWRITE_TAC[th]) >>
     simp[Abbr `gas_target`]) >>
  drule_all_then strip_assume_tac bodyAppendNestedReceiverTheory.append_nested_reference_place_project >>
  qpat_x_assum `pv = PlaceR p` SUBST_ALL_TAC >>
  simp[get_place_def,bind_return] >>
  qpat_assum `target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
      es sa sp s0 mid (PlaceR p) (Type (ArrayT elem (Dynamic cap))) r target_state`
    (qx_choose_then `loc` assume_tac o MATCH_MP bodyAppendNestedReceiverTheory.append_reference_array_descriptor) >>
  `sa.cs_next_var <= sp.cs_next_var` by
    (qpat_assum `ci_mono sa sp` (ACCEPT_TAC o cj 2 o REWRITE_RULE [ci_mono_def])) >>
  `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x target_state = SOME w` by
    (qpat_assum `target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
       es sa sp s0 mid (PlaceR p) (Type (ArrayT elem (Dynamic cap))) r target_state` (ACCEPT_TAC o cj 7 o REWRITE_RULE [target_post_def])) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid target_state /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid Gm tm target_state` by
    (qx_gen_tac `H` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?q src. _ /\ _) /\ _`
       (qspec_then `H` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
     qpat_assum `target_post H ctx func cenv cx es sa sp s0 mid _ _ r target_state`
       (strip_assume_tac o REWRITE_RULE [target_post_def]) >> simp[]) >>

  `expr_body_pre_mods cenv.ce_modules cenv cx env e mid` by
    (irule extend_rhs_pre_after_target >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`gas_target`,`p`,`t`] >>
     simp[Abbr `gas_target`,exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `body_const_cells_agree cenv.ce_modules cx env mid` by
    (irule body_const_cells_agree_target >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     simp[body_const_cells_agree_state_updates,Abbr `gas_target`]) >>
  qabbrev_tac `dst = FST r` >>
  `gas_admissible (bind (bind (eval_expr cx e) (read_result cx)) (\v.
      ignore_bind (if target_argument_overlap cenv.ce_modules t e then
        recheck_target_indices cx src else return ()) (extend_array_place cx p v)))
     (stmt_res_ok lctx) mid` by
    (qpat_assum `gas_admissible (eval_stmt _ _) _ _`
       (mp_tac o REWRITE_RULE [cj 1 extend_source_splice]) >>
     strip_tac >>
     drule_all (SRULE [SF ETA_ss,Abbr `gas_target`] gas_admissible_bind_tail) >>
     simp[get_place_def,bind_return,evaluation_state_component_equality]) >>
  `arg_type_fits (lowered_value_type cenv e) (ArrayT src_ty (Dynamic src_cap))` by
    (qpat_assum `expr_type e = _` (once_rewrite_tac o single o SYM) >>
     irule copy_lowered_fits_mods >>
     qexistsl_tac [`cx`,`env`,`es`,`cenv.ce_modules`] >> simp[]) >>
  `?src_elem n. lowered_value_type cenv e = ArrayT src_elem (Dynamic n)` by
    (qpat_assum `arg_type_fits (lowered_value_type _ _) _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     Cases_on `lowered_value_type cenv e` >> simp[arg_type_fits_def] >>
     rename1 `arg_type_fits (ArrayT _ bound) _` >> Cases_on `bound` >>
     simp[arg_type_fits_def]) >>
  qpat_assum `!dst loc elem cap src_ty src_bound. _ ==> _`
    (qspecl_then [`dst`,`loc`,`elem`,`cap`,`src_elem`,`Dynamic n`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qx_choosel_then [`vv`,`sm`,`shadow_sm`,`sr`,`shadow_sr`] strip_assume_tac) >>
  `~block_is_terminated sb` by drule_all_then ACCEPT_TAC extend_compiled_suffix_open >>
  `body_expr_full_ok_mods cenv.ce_modules exps cx e` by
    (first_assum irule >> qexistsl_tac [`mid`,`p`,`gas_target`] >> simp[]) >>
  `local_ptrs_reserved cenv sp` by
    (irule local_ptrs_reserved_next_var >> goal_assum (drule_at Any) >> fs[ci_mono_def]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sp x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sp x)` by
    metis_tac[ret_pc_ok_def] >>
  `return_buf_frame d cenv sp target_state` by
    (irule return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[]) >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok mid` by
    (irule forced_expr_admissible_raw >>
     irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> irule body_inv_no_phi_mods >>
     goal_assum (drule_at (Pat `contract_inv _ _ _ _ _`)) >> qexists `func` >> simp[]) >>
  `!fn inst state. frag_reachable ctx func target_state fn inst state ==>
    dalloca_fmp_headroom inst state` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
       gas_origin_ptr_path F _ _ target_marks (OK target_state,_,_)`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then mp_tac)) >>
     qpat_assum `!bb. MEM bb func.fn_blocks ==> _` mp_tac >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     metis_tac[gas_origin_ptr_path_dalloca_fmp_headroom]) >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cenv cx (expr_type e) e mid` by
    (irule expr_vv_sim_full_mods_imp >>
     qpat_assum `body_expr_full_ok_mods _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [body_expr_full_ok_mods_def]) >>
     qpat_x_assum `!DF lo d PG src tops ctx shadow_ctx func shadow_func cenv env ty es.
       _ ==> expr_sim_full_mods F _ _ _ _ _ _ /\ _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,`shadow_ctx`,
                     `func`,`shadow_func`,`cenv`,`env`,`expr_type e`,`mid`] mp_tac) >>
     simp[]) >>
  qpat_x_assum `expr_vv_sim_full F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_vv_sim_full_def] >>
  disch_then (qspecl_then [`st0`,`sp`,`sm`,`shadow_sp`,`shadow_sm`,`vv`,
    `target_state`,`Gm`,`tm`] mp_tac) >>
  (impl_tac >- (simp[ret_pc_ok_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ (eval_expr cx e) _ rhsQ rhsR` >>
  pure_once_rewrite_tac[bind_assoc] >>
  irule gas_outcome_full_mods_vv_read_bind >>
  conj_tac
  >- (gen_tac >> BETA_TAC >>
      qpat_assum `target_argument_rechecks _ _ _ <=> _`
        (PURE_ONCE_REWRITE_TAC o single o SYM) >>
      irule extend_conditional_tail_frame) >>
  qexistsl_tac [`rhsQ`,`rhsR`,`cenv`,`sp`,`sm`,`vv`] >>
  rpt conj_tac
  >- suspend "rhs_success"
  >- simp[Abbr `rhsQ`,PULL_EXISTS]
  >- suspend "rhs_exit" >>
  first_assum ACCEPT_TAC
QED


val extend_rhs_exit_tac =
  simp[Abbr `rhsR`,NoAsms] >> rpt gen_tac >> disch_tac >>
  pop_assum mp_tac >> POP_ASSUM_LIST kall_tac >> strip_tac >>
  Cases_on `res` >> Cases_on `r'` >> gvs[expr_exit_def] >>
  rename1 `INR exc` >> Cases_on `exc` >>
  gvs[expr_exit_def,stmt_exit_ptr_def,halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  gvs[expr_exit_def,stmt_exit_ptr_def]

val extend_rhs_result_tac =
  qx_genl_tac [`marks`,`tv`,`value`,`rhs_state`,`Gr`,`trhs`,`u`] >>
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qunabbrev_tac `rhsQ` >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon rhs_state.storage_trace)
     rhs_state.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qabbrev_tac `H = storage_trace_horizon rhs_state.storage_trace` >>
  qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==> (?q. _) /\ _`
    (qspec_then `H` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
  qabbrev_tac `gas_in = mid with gas_obs := gas_explicit marks target_state.vs_gas_readings` >>
  `rhs_state with gas_obs := [] = rhs_state` by simp[evaluation_state_component_equality] >>
  `eval_expr cx e gas_in = (INL tv,rhs_state)` by
    (qunabbrev_tac `gas_in` >>
     qpat_assum `rhs_state with gas_obs := [] = rhs_state` (fn eq =>
       qpat_assum `!tail. eval_expr _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [listTheory.APPEND_NIL,eq])))) >>
  `read_result cx tv rhs_state = (INL value,rhs_state)` by
    (qpat_assum `rhs_state with gas_obs := [] = rhs_state` (fn eq =>
       qpat_assum `!tail. read_result _ _ _ = _`
         (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [eq])))) >>
  `bind (eval_expr cx e) (read_result cx) gas_in = (INL value,rhs_state)` by
    simp[bind_def] >>
  `expr_body_pre_mods cenv.ce_modules cenv cx env e gas_in` by
    simp[Abbr `gas_in`,abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state /\
    value_runtime_typed env (expr_type e) value` by
    (drule_all (SRULE [SF ETA_ss] expr_body_pre_eval_mods) >> simp[]) >>
  `?delta. rhs_state.storage_trace = mid.storage_trace ++ delta` by
    (`storage_trace_frame (eval_expr cx e)` by simp[evaluate_storage_trace_frame] >>
     drule_all_then mp_tac storage_trace_frame_prefix >> simp[Abbr `gas_in`]) >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
       valid_horizon cx st0 hh mid.storage_trace` by metis_tac[valid_horizon_append] >>
  `MAP FDOM rhs_state.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `bind (eval_expr cx e) (read_result cx) gas_in = (INL value,rhs_state)`
       (mp_tac o MATCH_MP eval_read_preserves_scopes_dom) >>
     simp[Abbr `gas_in`]) >>
  `!tail. bind (eval_expr cx e) (read_result cx)
      (mid with gas_obs := gas_explicit marks target_state.vs_gas_readings ++ tail) =
      (INL value,rhs_state with gas_obs := tail)` by
    (gen_tac >> PURE_ONCE_REWRITE_TAC[bind_def] >>
     qpat_assum `!tail. eval_expr _ _ _ = _` (fn th => PURE_REWRITE_TAC[th]) >>
     simp[]) >>
  `gas_admissible (ignore_bind (if target_argument_overlap cenv.ce_modules t e then
        recheck_target_indices cx src else return ()) (extend_array_place cx p value))
     (stmt_res_ok lctx) rhs_state` by
    (drule_all (SRULE [SF ETA_ss] gas_admissible_bind_tail) >> simp[])

val extend_rhs_guard_frame_tac =
  `MAP FDOM mid.scopes = MAP FDOM rhs_state.scopes` by simp[] >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    vv_post hh ctx func cenv cx e mid sp sm target_state rhs_state tv vv u /\
    ghost_inv_at (DF hh) lo d cenv cx rhs_state Gr trhs u` by
    (qx_gen_tac `hh` >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H rhs_state.storage_trace ==> (?q. _) /\ _`
       (qspec_then `hh` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >> simp[]) >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    stmt_state_rel hh ctx func cenv cx rhs_state u /\
    storage_well_formed_on cx rhs_state (FST hh) /\
    ghost_inv_at (DF hh) lo d cenv cx rhs_state Gr trhs u` by
    (qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==>
       vv_post hh _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[vv_post_def]) >>
  `stmt_state_rel H ctx func cenv cx rhs_state u /\
   storage_well_formed_on cx rhs_state (FST H) /\ dead_lo_ok H (DF H) lo cenv cx` by simp[] >>
  `(!x z. not_fresh_at sp x /\ lookup_var x target_state = SOME z ==> lookup_var x u = SOME z) /\
   (!aid b. FLOOKUP target_state.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b)` by
    (qpat_assum `vv_post H ctx func cenv cx e mid sp sm target_state rhs_state tv vv u` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[vv_post_def])

val extend_rhs_guard_return_pc_tac =
  `!x. not_fresh_at sp x ==> not_fresh_at sm x` by
    (qx_gen_tac `name` >> strip_tac >>
     irule compiler_ci_mono_not_fresh >>
     qexists_tac `sp` >> simp[]) >>
  `ret_pc_ok cenv sm u` by
    (rewrite_tac[ret_pc_ok_def] >> qx_genl_tac [`pc`,`sz`] >> strip_tac >>
     qpat_assum `ret_pc_ok cenv sa s0`
       (qspecl_then [`pc`,`sz`] (drule_then strip_assume_tac)
         o REWRITE_RULE [ret_pc_ok_def]) >>
     `not_fresh_at sp pc /\ not_fresh_at sm pc` by simp[] >>
     `lookup_var pc target_state = SOME w` by simp[] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `w` >> simp[])

val extend_rhs_guard_resources_tac =
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x` by
    (qx_genl_tac [`name`,`width`] >> strip_tac >>
     `not_fresh_at sp name` by simp[] >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sp` >>
     qpat_assum `ci_mono sp sm` (assume_tac o cj 2 o REWRITE_RULE [ci_mono_def]) >>
     simp[]) >>
  `allocas_from lo u` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u`
      (ACCEPT_TAC o cj 7 o REWRITE_RULE [ghost_inv_at_def])) >>
  `return_buf_frame d cenv sm u` by
    (irule return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`target_state`,`sp`] >>
     qpat_assum `ci_mono sp sm` (assume_tac o cj 2 o REWRITE_RULE [ci_mono_def]) >>
     simp[])

Resume body_extend_case_full[rhs_exit]:
  extend_rhs_exit_tac
QED

Resume body_extend_case_full[immutable_rhs_exit]:
  extend_rhs_exit_tac
QED

Resume body_extend_case_full[rhs_success]:
  extend_rhs_result_tac >> suspend "recheck"
QED

Resume body_extend_case_full[immutable_rhs_success]:
  extend_rhs_result_tac >> suspend "immutable_recheck"
QED

val extend_recheck_input_frame_tac =
  `u.vs_labels = target_state.vs_labels` by
    (qpat_assum `gas_origin_ptr_path F (DF H,lo,_,ctx,func,PG) (target_state,Gm,tm) marks (OK u,Gr,trhs)`
       (ACCEPT_TAC o MATCH_MP gas_origin_ptr_path_preserves_labels)) >>
  `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs` by
    (qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> (?q. _) /\ _`
       (qspec_then `H` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
     first_assum ACCEPT_TAC)

fun extend_recheck_program_tac relation =
  qabbrev_tac `overlap = target_argument_overlap cenv.ce_modules t e` >>
  qabbrev_tac `sites = if overlap then src else []` >>
  qabbrev_tac `guard_tags = if overlap then tags else []` >>
  relation >>
  `LIST_REL guard_rel sites guard_tags` by
    (Cases_on `overlap` >> simp[Abbr `sites`,Abbr `guard_tags`,Abbr `guard_rel`]) >>
  `compile_recheck_target cenv (MAP THE (FILTER IS_SOME guard_tags)) sm = ((),sr) /\
   compile_recheck_target (gas_shadow_env T cenv) (MAP THE (FILTER IS_SOME guard_tags)) shadow_sm =
     ((),shadow_sr)` by
    (qpat_assum `(if _ then compile_recheck_target cenv ancestors else comp_return ()) sm = ((),sr)` mp_tac >>
     qpat_assum `(if _ then compile_recheck_target (gas_shadow_env T cenv) ancestors else comp_return ())
        shadow_sm = ((),shadow_sr)` mp_tac >>
     qpat_assum `ancestors = _` (fn eq => PURE_REWRITE_TAC[eq]) >>
     qpat_assum `Abbrev (overlap = _)` (fn th =>
       PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qunabbrev_tac `guard_tags` >> POP_ASSUM_LIST kall_tac >>
     Cases_on `overlap` >> simp[compile_recheck_target_def,comp_return_def]) >>
  `!st. (if overlap then recheck_target_indices cx src else return ()) st =
    recheck_target_indices cx sites st` by
    (Cases_on `overlap` >> simp[Abbr `sites`,recheck_target_indices_def])

Resume body_extend_case_full[immutable_recheck]:
  extend_rhs_guard_frame_tac >>
  extend_rhs_guard_return_pc_tac >>
  extend_rhs_guard_resources_tac >>
  extend_recheck_input_frame_tac >>
  `LIST_REL (C sm Gr trhs u) src tags` by
    (irule LIST_REL_mono >>
     qpat_assum `LIST_REL (C sp Gm tm target_state) src tags` (irule_at Any) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (assume_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!a b G tn t J tf u site tag. _ ==> C _ _ _ _ _ _`
       (drule_all_then ACCEPT_TAC)) >>
  extend_recheck_program_tac (qabbrev_tac `guard_rel = C sm Gr trhs u`) >>
  qabbrev_tac `guard_frame = \b t J tf. ~t.vs_halted /\ t.vs_current_bb = b.cs_current_bb /\
    t.vs_inst_idx = LENGTH b.cs_current_insts /\ ci_mono sm b /\
    typed_copy_state_frame sm 0 0 u t /\ t.vs_memory = u.vs_memory /\
    tf.t_mem = trhs.t_mem /\ tf.t_stor = trhs.t_stor /\
    tf.t_trans = trhs.t_trans /\ tf.t_imm = trhs.t_imm /\
    (!x. not_fresh_at sm x ==> FLOOKUP J x = FLOOKUP Gr x /\
       op_taint tf (Var x) = op_taint trhs (Var x))` >>
  mp_tac (Q.INST [`s` |-> `u`,`G` |-> `Gr`,`tn` |-> `trhs`,`ee` |-> `rhs_state`,
    `src` |-> `sites`,`tags` |-> `guard_tags`,`C` |-> `guard_rel`,`P` |-> `guard_frame`,
    `ancestors` |-> `MAP THE (FILTER IS_SOME guard_tags)`,`sd` |-> `T`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:256``] bodyAppendNestedReceiverTheory.target_recheck_run)) >>
  impl_tac
  >- (simp[Abbr `guard_frame`] >> suspend "immutable_guard_callbacks") >>
  strip_tac >> suspend "immutable_recheck_source"
QED

Resume body_extend_case_full[recheck]:
  `place_readable cx mid (PlaceR p)` by
    (qpat_assum `target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
      es sa sp s0 mid (PlaceR p) _ r target_state`
       (ACCEPT_TAC o cj 6 o REWRITE_RULE [target_post_def])) >>
  `(!x z. not_fresh_at sa x /\ lookup_var x s0 = SOME z ==> lookup_var x target_state = SOME z)` by
    (qpat_assum `target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
      es sa sp s0 mid (PlaceR p) _ r target_state`
      (ACCEPT_TAC o cj 7 o REWRITE_RULE [target_post_def])) >>
  extend_rhs_guard_frame_tac >>
  extend_rhs_guard_return_pc_tac >>
  extend_rhs_guard_resources_tac >>
  qabbrev_tac `site_decl = \site (tag:(operand # operand # data_location) option). !id path sel.
    site = (PlaceR (MemoryPlace id path),sel) /\ tag = NONE ==>
    ?ty root_ty i. cenv.ce_var_type id = SOME ty /\
      evaluate_type (get_tenv cx) ty = SOME root_ty /\
      sel = ValueSubscript (IntV i) /\ 0 <= i /\
      ((?etv cap. subscripts_type root_ty path = SOME (ArrayTV etv (Fixed cap)) /\
                   Num i < cap) \/
       (?tvs. subscripts_type root_ty path = SOME (TupleTV tvs) /\
              Num i < LENGTH tvs))` >>
  `LIST_REL (\site tag. C sp mid Gm tm target_state site tag /\ site_decl site tag) src tags` by
    simp[Abbr `site_decl`] >>
  extend_recheck_input_frame_tac >>
  `LIST_REL (\site tag. C sm rhs_state Gr trhs u site tag /\ site_decl site tag) src tags` by
    (mp_tac (BETA_RULE (Q.INST
       [`C` |-> `\sa ee G tn t site tag.
         C sa ee G tn t site tag /\ site_decl site tag`,
        `sp` |-> `sp`,`mid` |-> `mid`,`G` |-> `Gm`,`tn` |-> `tm`,
        `t` |-> `target_state`,`src` |-> `src`,`tags` |-> `tags`,
        `sm` |-> `sm`,`ee` |-> `rhs_state`,`u` |-> `u`,`J` |-> `Gr`,`tf` |-> `trhs`]
       (INST_TYPE [alpha |-> ``:num # num``, beta |-> ``:eval_result # subscript``,
         gamma |-> ``:(operand # operand # data_location) option``]
         bodyAppendNestedReceiverTheory.append_recheck_sites_transport))) >>
     impl_tac
     >- (qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
           (assume_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
         asm_rewrite_tac[] >> conj_tac
         >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> simp[] >>
             qpat_assum `!a b mid ee G tn t J tf u site tag. _ ==> C _ _ _ _ _ _ _`
               (drule_all_then ACCEPT_TAC)) >>
         qexists_tac `delta` >> REFL_TAC) >>
     disch_then ACCEPT_TAC) >>
  extend_recheck_program_tac
    (qabbrev_tac `guard_rel = \site tag. C sm rhs_state Gr trhs u site tag /\ site_decl site tag`) >>
  mp_tac (Q.INST [`s` |-> `u`,`G` |-> `Gr`,`tn` |-> `trhs`,`ee` |-> `rhs_state`,
     `src` |-> `sites`,`tags` |-> `guard_tags`, `C` |-> `guard_rel`,
     `ancestors` |-> `MAP THE (FILTER IS_SOME guard_tags)`, `sd` |-> `T`,
     `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
     (INST_TYPE [alpha |-> ``:256``, beta |-> ``:256``] bodyAppendNestedReceiverTheory.append_nested_recheck_run)) >>
  (impl_tac >- (simp[] >> suspend "recheck_head")) >>
  strip_tac >> suspend "recheck_source"
QED

Resume body_extend_case_full[recheck_head]:
  bodyArrayRecheckLib.prepare_head bodyAppendNestedReceiverTheory.append_reference_recheck_head >>
  impl_tac
  >- (rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> simp[NoAsms,Abbr `site_decl`]) >>
  disch_then ACCEPT_TAC
QED

Resume body_extend_case_full[recheck_source]:
  bodyArrayRecheckLib.recheck_source bodyAppendNestedReceiverTheory.append_recheck_list_gas bodyAppendNestedReceiverTheory.append_recheck_index_gas >>
  suspend "recheck_result"
QED

fun extend_recheck_result_tac checked =
  qpat_x_assum `case FST (recheck_target_indices cx sites rhs_state) of
    INL _ => _ | INR _ => _` mp_tac >>
  Cases_on `FST (recheck_target_indices cx sites rhs_state)` >> simp[NoAsms]
  >- (disch_then (qx_choosel_then [`gu`,`Gg`,`tg`] (map_every assume_tac o CONJUNCTS)) >>
      checked) >>
  disch_then (qx_choosel_then [`aborted`,`Gg`,`tg`] (map_every assume_tac o CONJUNCTS)) >>
  rename1 `FST (recheck_target_indices cx sites rhs_state) = INR ex` >>
  `ex <> HaltException` by
    (qpat_assum `!hh tail. stmt_exit_ptr _ _ _ _ _ /\ halt_exit hh _ _ _ _`
       (qspecl_then [`H`,`[]`] (mp_tac o cj 2)) >>
     simp[NoAsms,exprSimDefsTheory.halt_exit_def,exprSimDefsTheory.expr_exit_def]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_exit >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gg`,`rhs_state`,`Abort Revert_abort aborted`,`INR ex`,`tg`] >>
  simp[ignore_bind_def,bind_def,fragExecTheory.exit_result_def,
       vyperStateTheory.evaluation_state_fupdfupds_comp,
       exprSimDefsTheory.halt_exit_def,exprSimDefsTheory.expr_exit_def]

val extend_recheck_pass_tac =
  `!tail. (if overlap then recheck_target_indices cx src else return ())
      (rhs_state with gas_obs := tail) = (INL (),rhs_state with gas_obs := tail)` by simp[] >>
  `gas_admissible (extend_array_place cx p value) (stmt_res_ok lctx) rhs_state` by
    (qpat_x_assum `gas_admissible (ignore_bind _ _) _ _` (mp_tac o REWRITE_RULE [ignore_bind_def]) >>
     disch_tac >>
     drule_all_then mp_tac (SIMP_RULE (srw_ss()) [SF ETA_ss]
       (Q.INST [`xs` |-> `[]`] stmtSimForRoundsTheory.gas_admissible_bind_tail)) >> simp[]) >>
  irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >>
  qexists_tac `extend_array_place cx p value` >>
  conj_tac >- simp[ignore_bind_def,bind_def] >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`Gg`,`gu`,`tg`] >>
  conj_tac >- simp[]

Resume body_extend_case_full[recheck_result]:
  extend_recheck_result_tac (suspend "recheck_pass")
QED

Resume body_extend_case_full[recheck_pass]:
  extend_recheck_pass_tac >> suspend "destination_rebase"
QED

Resume body_extend_case_full[immutable_recheck_source]:
  `!tail. recheck_target_indices cx sites (rhs_state with gas_obs := tail) =
    (FST (recheck_target_indices cx sites rhs_state),rhs_state with gas_obs := tail)` by
    (irule bodyAppendNestedReceiverTheory.append_recheck_list_gas >> qx_genl_tac [`pv`,`sel`] >> strip_tac >>
     drule_all_then (qx_choose_then `tag` (mp_tac o cj 2)) listTheory.LIST_REL_MEM_IMP >>
     simp[NoAsms,Abbr `guard_rel`] >>
     qpat_assum `(\sb G tn t site tag. _) = C`
       (fn th => PURE_REWRITE_TAC[GSYM th]) >> BETA_TAC >>
     POP_ASSUM_LIST kall_tac >>
     strip_tac >> gvs[bodyAppendNestedReceiverTheory.immutable_recheck_index_gas]) >>
  extend_recheck_result_tac (suspend "immutable_recheck_pass")
QED

Resume body_extend_case_full[immutable_recheck_pass]:
  extend_recheck_pass_tac >> suspend "immutable_destination_rebase"
QED

Resume body_extend_case_full[destination_rebase]:
  qpat_assum `target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
      es sa sp s0 mid (PlaceR p) _ r target_state`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [target_post_def]) >>
  `FST (SND r) = SOME loc` by
    (qpat_assum `r = (dst,SOME loc,_)` (PURE_ONCE_REWRITE_TAC o single) >>
     rewrite_tac[pairTheory.FST,pairTheory.SND]) >>
  `?addr. eval_operand dst target_state = SOME addr /\
    place_ptr_rel cenv cx target_state (PlaceR p) addr (SOME loc)
      (Type (ArrayT elem (Dynamic cap)))` by
    (qpat_assum `FST (SND r) = SOME loc` (fn eq =>
       qpat_assum `?w. eval_operand (FST r) target_state = SOME w /\ _`
         (mp_tac o PURE_REWRITE_RULE[eq])) >>
     qpat_assum `Abbrev (dst = FST r)`
       (fn th => PURE_REWRITE_TAC[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     disch_then ACCEPT_TAC) >>
  `!x. dst = Var x ==> not_fresh_at sp x` by simp[Abbr `dst`] >>
  `!x. not_fresh_at sp x ==> not_fresh_at sr x` by
    (rpt strip_tac >>
     drule_all_then assume_tac compiler_ci_mono_not_fresh >>
     drule_all_then ACCEPT_TAC compiler_ci_mono_not_fresh) >>
  `!x w. not_fresh_at sp x /\ lookup_var x target_state = SOME w ==>
    lookup_var x gu = SOME w` by
    (qx_genl_tac [`var`,`w`] >> strip_tac >> `not_fresh_at sm var` by simp[] >> simp[]) >>
  `place_ptr_rel cenv cx gu (PlaceR p) addr (SOME loc)
    (Type (ArrayT elem (Dynamic cap)))` by
    (irule target_place_ptr_values_frame >> qexistsl_tac [`target_state`,`sp`] >> simp[]) >>
  `eval_operand dst gu = SOME addr` by
    (Cases_on `dst` >>
     qpat_assum `eval_operand _ target_state = SOME addr`
       (assume_tac o REWRITE_RULE [eval_operand_def]) >> simp[eval_operand_def]) >>
  `!x. not_fresh_at sp x ==> FLOOKUP Gg x = FLOOKUP Gm x /\
      op_taint tg (Var x) = op_taint tm (Var x)` by
    (qx_gen_tac `var` >> strip_tac >> `not_fresh_at sm var` by simp[] >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >> simp[]) >>
  `op_taint tg dst = op_taint tm dst /\ op_prov Gg dst = op_prov Gm dst` by
    (Cases_on `dst` >> simp[op_taint_def,op_prov_def]) >>
  `target_ptr_ok cenv (PlaceR p) r Gg tg gu` by
    (irule target_ptr_ok_operand_transport >>
     qpat_assum `target_ptr_ok cenv (PlaceR p) r Gm tm target_state` (irule_at Any) >>
     `op_taint tm dst = {}` by fs[target_ptr_ok_def,Abbr `dst`] >>
     qpat_assum `local_ptrs_reserved cenv sp`
       (strip_assume_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
     qpat_assum `Abbrev (dst = FST r)`
       (fn th => PURE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_rewrite_tac[] >> qx_genl_tac [`name`,`base_var`,`len`] >> strip_tac >>
     qpat_assum `!n1 n2 p sz1 sz2. FLOOKUP cenv.ce_vars n1 = SOME (PtrVar (Var p) sz1) ==> _`
       (qspecl_then [`name`,`name`,`base_var`,`len`,`len`] (drule_then strip_assume_tac)) >>
     simp[]) >>
  suspend "rhs_rebase"
QED

val extend_rhs_rebase_tac =
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    stmt_state_rel hh ctx func cenv cx rhs_state gu /\
    storage_well_formed_on cx rhs_state (FST hh) /\
    ghost_inv_at (DF hh) lo d cenv cx rhs_state Gg tg gu` by
    (qx_gen_tac `hh` >> strip_tac >>
     qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==>
       stmt_state_rel hh _ _ _ _ _ u /\ _`
       (qspec_then `hh` (drule_then strip_assume_tac)) >> simp[]) >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    (qpat_assum `compile_expr cenv (expr_type e) e sp = (vv,sm)` (fn cmp =>
       qpat_assum `local_ptrs_reserved cenv sp`
         (ACCEPT_TAC o MATCH_MP (cj 1 compiler_compile_var) o CONJ cmp))) >>
  `EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (vv_refs vv)` by
    (qpat_assum `compile_expr cenv (expr_type e) e sp = (vv,sm)` (fn cmp =>
       qpat_assum `local_ptrs_reserved cenv sp`
         (ACCEPT_TAC o MATCH_MP exprOperandRefsTheory.compiler_compile_refs_not_fresh o CONJ cmp))) >>
  `vv_location vv = SOME LocMemory \/ vv_location vv = NONE /\
    ~is_word_type (post_value_type cenv e) ==>
    ptr_buf_ok cenv e (vv_operand vv) Gr u` by
    (qpat_assum `!t op. vv = StackValue t op /\ _ ==> ptr_buf_ok cenv e op Gr u` mp_tac >>
     qpat_assum `!t p. vv = LocatedValue t p /\ _ ==> ptr_buf_ok cenv e _ Gr u` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `vv` >> simp[vv_location_def,vv_operand_def]) >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    vv_post hh ctx func cenv cx e mid sp sm target_state rhs_state tv vv u /\
    vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) rhs_state tv vv u /\
    ptr_vv_ok cx (post_value_type cenv e) tv vv rhs_state Gr trhs u` by
    (qx_gen_tac `hh` >> disch_tac >>
     qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> (?q. _) /\ _`
       (qspec_then `hh` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >> simp[]) >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    vv_post hh ctx func cenv cx e mid sp sm target_state rhs_state tv vv gu /\
    vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) rhs_state tv vv gu /\
    ptr_vv_ok cx (post_value_type cenv e) tv vv rhs_state Gg tg gu /\
    (vv_location vv = SOME LocMemory \/
       vv_location vv = NONE /\ ~is_word_type (post_value_type cenv e) ==>
       ptr_buf_ok cenv e (vv_operand vv) Gg gu)` by
    (qx_gen_tac `hh` >> strip_tac >>
     qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==>
         vv_post hh _ _ _ _ _ _ _ _ _ _ _ _ u /\ vv_store_bound _ _ _ _ _ _ u /\ _`
       (qspec_then `hh` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> stmt_state_rel hh _ _ _ _ _ gu /\ _`
       (qspec_then `hh` (drule_then strip_assume_tac)) >>
     `!var. not_fresh_at sm var ==> FLOOKUP Gg var = FLOOKUP Gr var /\
       op_taint tg (Var var) = op_taint trhs (Var var)` by
       (qx_gen_tac `var` >> strip_tac >>
        qpat_assum `!name. not_fresh_at sm name ==> not_fresh_at sr name /\ _`
          (qspec_then `var` (drule_then (map_every assume_tac o CONJUNCTS))) >>
        asm_rewrite_tac[]) >>
     mp_tac (Q.INST [`H` |-> `hh`, `sa` |-> `sp`, `s` |-> `u`, `t` |-> `gu`,
       `G` |-> `Gr`, `J` |-> `Gg`, `tn` |-> `trhs`, `tf` |-> `tg`,
       `s0` |-> `target_state`, `es` |-> `mid`, `ee` |-> `rhs_state`, `raw` |-> `tv`]
       (INST_TYPE [alpha |-> ``:256``] extend_rhs_recheck_frame)) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (map_every assume_tac o CONJUNCTS) >> asm_rewrite_tac[]) >>
  qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> vv_post hh _ _ _ _ _ _ _ _ _ _ _ _ gu /\ _`
    (qspec_then `H` (drule_then strip_assume_tac))

Resume body_extend_case_full[rhs_rebase]:
  extend_rhs_rebase_tac >> suspend "rhs_layout"
QED

Resume body_extend_case_full[immutable_destination_rebase]:
  qpat_assum `imm_target_post (storage_trace_horizon mid.storage_trace) ctx func cenv cx
      es sa sp s0 mid place_src place_id path (ArrayT elem (Dynamic cap)) r target_state`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [imm_target_post_def]) >>
  qpat_x_assum `?off itv iv k ptv v. FLOOKUP cenv.ce_module_vars (place_src,place_id) = _ /\ _`
    (qx_choosel_then [`root_off`,`itv`,`iv0`,`k`,`ptv`,`old`]
      (map_every assume_tac o CONJUNCTS)) >>
  `?dtv. evaluate_type (get_tenv cx) elem = SOME dtv /\ ptv = ArrayTV dtv (Dynamic cap)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME ptv`
       (mp_tac o MATCH_MP vyperTypeValuesTheory.evaluate_type_ArrayT_cases) >>
     simp[NoAsms,CONJ_COMM]) >>
  qpat_x_assum `ptv = ArrayTV dtv (Dynamic cap)` SUBST_ALL_TAC >>
  `!x. dst = Var x ==> not_fresh_at sp x` by simp[Abbr `dst`] >>
  `!x. not_fresh_at sp x ==> not_fresh_at sr x` by
    (rpt strip_tac >>
     drule_all_then assume_tac compiler_ci_mono_not_fresh >>
     drule_all_then ACCEPT_TAC compiler_ci_mono_not_fresh) >>
  `!x w. not_fresh_at sp x /\ lookup_var x target_state = SOME w ==>
     lookup_var x gu = SOME w` by
    (qx_genl_tac [`var`,`w`] >> strip_tac >> `not_fresh_at sm var` by simp[] >> simp[]) >>
  `eval_operand dst target_state = SOME (n2w (root_off+k))` by simp[Abbr `dst`] >>
  `eval_operand dst gu = SOME (n2w (root_off+k))` by
    (Cases_on `dst` >>
     qpat_assum `eval_operand _ target_state = SOME (n2w (root_off+k))`
       (assume_tac o REWRITE_RULE [eval_operand_def]) >> simp[eval_operand_def]) >>
  `!x. not_fresh_at sp x ==> FLOOKUP Gg x = FLOOKUP Gm x /\
      op_taint tg (Var x) = op_taint tm (Var x)` by
    (qx_gen_tac `var` >> strip_tac >> `not_fresh_at sm var` by simp[] >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >> simp[]) >>
  `op_taint tm dst = {}` by
    (qpat_assum `target_ptr_ok cenv (PlaceR p) r Gm tm target_state`
       (mp_tac o cj 1 o REWRITE_RULE [target_ptr_ok_def]) >>
     simp[NoAsms,Abbr `dst`]) >>
  `op_taint tg dst = {} /\ op_prov Gg dst = NONE` by
    (Cases_on `dst` >> simp[op_prov_def,op_taint_def] >>
     qpat_assum `op_prov Gm (Var _) = NONE`
       (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_prov_def])) >>
  suspend "immutable_rhs_rebase"
QED

Resume body_extend_case_full[immutable_rhs_rebase]:
  extend_rhs_rebase_tac >> suspend "immutable_rhs_layout"
QED

val extend_rhs_layout_tac =
  drule_all_then strip_assume_tac extend_target_element_size >>
  drule_then assume_tac contract_inv_acyclic_struct_metadata >>
  `bind (eval_expr cx e) (read_result cx)
    (mid with gas_obs := gas_explicit marks target_state.vs_gas_readings) = (INL value,rhs_state)` by
    fs[Abbr `gas_in`] >>
  mp_tac (Q.INST [`mods` |-> `cenv.ce_modules`, `ce` |-> `cenv`,
    `es` |-> `mid`, `ee` |-> `rhs_state`,
    `gs` |-> `gas_explicit marks target_state.vs_gas_readings`,
    `ann_elem` |-> `src_ty`, `ann_cap` |-> `src_cap`, `dst_ty` |-> `elem`, `v` |-> `value`]
    extend_rhs_array_layout) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`physical_ty`,`physical_cap`,`stv`,`ys`]
    (map_every assume_tac o CONJUNCTS)) >>
  `physical_ty = src_elem /\ physical_cap = n` by
    (qpat_assum `lowered_value_type cenv e = ArrayT physical_ty (Dynamic physical_cap)` (fn th =>
       qpat_assum `lowered_value_type cenv e = ArrayT src_elem (Dynamic n)` (mp_tac o TRANS (SYM th))) >>
     simp[NoAsms]) >>
  qpat_x_assum `physical_ty = src_elem` SUBST_ALL_TAC >>
  qpat_x_assum `physical_cap = n` SUBST_ALL_TAC >>
  qpat_x_assum `value = ArrayV (DynArrayV ys)` SUBST_ALL_TAC

Resume body_extend_case_full[rhs_layout]:
  `?dtv. evaluate_type (get_tenv cx) elem = SOME dtv` by
    (qpat_assum `place_ptr_rel _ _ gu (PlaceR p) _ _ _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `p` >> simp[place_ptr_rel_def] >>
     metis_tac[vyperTypeValuesTheory.evaluate_type_ArrayT_cases]) >>
  `target_place_type cenv t = SOME (ValPT (ArrayT elem (Dynamic cap)))` by
    (drule_all bodyAppendNestedReceiverTheory.append_typed_target_place >> simp[value_type_place_def]) >>
  extend_rhs_layout_tac >> suspend "stage_rhs"
QED

Resume body_extend_case_full[immutable_rhs_layout]:
  `target_place_type cenv t = SOME (ValPT (ArrayT elem (Dynamic cap)))` by
    (drule_all_then strip_assume_tac (SPEC_ALL immutable_target_place_type) >> fs[]) >>
  extend_rhs_layout_tac >> suspend "immutable_stage_rhs"
QED

val extend_stage_rhs_tac =
  `!fn inst state. frag_reachable ctx func u fn inst state ==>
    dalloca_fmp_headroom inst state` by
    (mp_tac (Q.INST [`D` |-> `DF (H:(bool # 256 word # type_value) list # num list)`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
       `s0` |-> `target_state`, `G0` |-> `Gm`, `tn0` |-> `tm`,
       `s1` |-> `u`, `G1` |-> `Gr`, `tn1` |-> `trhs`, `retaint` |-> `F`]
       gas_origin_ptr_path_dalloca_fmp_headroom) >> asm_rewrite_tac[]) >>
  `!fn inst state. frag_reachable ctx func gu fn inst state ==>
    dalloca_fmp_headroom inst state` by
    (qpat_assum `!D. gas_origin_ptr_path F (D,lo,_,ctx,func,PG) (u,Gr,trhs) [] (OK gu,Gg,tg)`
       (assume_tac o Q.SPEC `DF (H:(bool # 256 word # type_value) list # num list)`) >>
     mp_tac (Q.INST [`D` |-> `DF (H:(bool # 256 word # type_value) list # num list)`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
       `s0` |-> `u`, `G0` |-> `Gr`, `tn0` |-> `trhs`, `marks` |-> `[]`,
       `s1` |-> `gu`, `G1` |-> `Gg`, `tn1` |-> `tg`, `retaint` |-> `F`]
       gas_origin_ptr_path_dalloca_fmp_headroom) >> asm_rewrite_tac[]) >>
  `alloca_inv u` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state u`
       (ACCEPT_TAC o cj 2 o REWRITE_RULE [stmt_state_rel_def])) >>
  `alloca_history func gu /\ return_buf_frame d cenv sr gu /\
    target_state.vs_alloca_next <= gu.vs_alloca_next` by simp[] >>
  `ghost_kept_at lo cenv mid sp Gm tm target_state Gg tg` by
    (PURE_REWRITE_TAC[ghost_kept_at_def] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `tg.t_mem = trhs.t_mem` (fn eq => PURE_REWRITE_TAC[eq]) >>
     qpat_assum `ghost_kept_at lo cenv mid sp Gm tm target_state Gr trhs`
       (ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE [ghost_kept_at_def])) >>
  `eval_operand (vv_operand vv) gu = eval_operand (vv_operand vv) u` by
    (Cases_on `vv_operand vv` >> simp[eval_operand_def]) >>
  `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
      eval_operand (vv_operand vv) gu = SOME w ==>
       w2n w + type_memory_size rt <= lo /\
       (!m. mem_agree_outside tg.t_mem gu.vs_memory m ==>
         val_in_memory rt (ArrayV (DynArrayV ys)) (w2n w) m)` by
    (strip_tac >>
     qpat_assum `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v. _`
       mp_tac >> impl_tac >- asm_rewrite_tac[] >>
     disch_then (qx_choose_then `v` (map_every assume_tac o CONJUNCTS)) >>
     `v = ArrayV (DynArrayV ys)` by
       (qpat_assum `read_result cx tv rhs_state = (INL v,rhs_state)` (fn th =>
          qpat_assum `read_result cx tv rhs_state = (INL (ArrayV (DynArrayV ys)),rhs_state)`
            (mp_tac o TRANS (SYM th))) >> simp[NoAsms]) >>
     qpat_assum `v = _` SUBST_ALL_TAC >> simp[]) >>
  `eval_expr cx e (mid with gas_obs := gas_explicit marks target_state.vs_gas_readings) =
    (INL tv,rhs_state)` by simp[Abbr `gas_in`] >>
  `compile_extend_array cenv dst loc elem cap src_elem vv sr = ((),sb)` by simp[] >>
  drule_all_then (qx_choosel_then [`read_op`,`staged`,`dst_len`,`src_len`,`sum_op`,`fits`,
      `src_data`,`dst_data`,`off`,`dst_start`,`after_unwrap`,`after_stage`,
      `after_dst_len`,`after_src_len`,`after_add`,`after_lt`,`after_assert`,
      `after_src_data`,`after_dst_data`,`after_mul`,`after_dst_start`,`after_copy`,
      `after_store`] (map_every assume_tac o CONJUNCTS)) extend_array_code_cuts

Resume body_extend_case_full[stage_rhs]:
  extend_stage_rhs_tac >> suspend "stage_exec"
QED

Resume body_extend_case_full[immutable_stage_rhs]:
  extend_stage_rhs_tac >> suspend "immutable_stage_exec"
QED

val extend_stage_exec_tac =
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
    vv_post hh ctx func cenv cx e mid sp sm target_state rhs_state tv vv gu /\
    ghost_inv_at (DF hh) lo d cenv cx rhs_state Gg tg gu` by simp[] >>
  `vv_location vv = SOME LocMemory \/ vv_location vv = NONE ==>
    ptr_buf_ok cenv e (vv_operand vv) Gg gu` by
    (strip_tac >> qpat_assum `_ ==> ptr_buf_ok cenv e (vv_operand vv) Gg gu` irule >>
     simp[is_word_type_def]) >>
  `!i. i < LENGTH ys ==> typed_copy_origin_ptr_entry F cenv ctx elem src_elem dtv stv (EL i ys) /\
    val_wf dtv (EL i ys)` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_assum `!i. i < LENGTH ys ==> _ /\ value_has_type _ _ /\ val_wf _ _`
       (qspec_then `i` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`gs` |-> `gas_explicit marks target_state.vs_gas_readings`,
    `es` |-> `mid`,`ee` |-> `rhs_state`,`sa` |-> `sp`,`sb` |-> `sr`,
    `sc` |-> `after_unwrap`,`sf` |-> `after_stage`,`s0` |-> `target_state`,
    `s` |-> `gu`,`Gi` |-> `Gm`,`ti` |-> `tm`,`G` |-> `Gg`,`tn` |-> `tg`,
    `raw` |-> `tv`,`op` |-> `read_op`,`scratch` |-> `staged`,
    `src_ty` |-> `src_elem`,`cap` |-> `n`,`vs` |-> `ys`,`mods` |-> `cenv.ce_modules`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] extend_unwrap_and_stage_rhs) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`unwrapped`,`Gu`,`tu`,`scratch_var`,`staged_state`,`Gs`,`ts`]
    (map_every assume_tac o CONJUNCTS))

Resume body_extend_case_full[stage_exec]:
  extend_stage_exec_tac >> suspend "staged_destination"
QED

Resume body_extend_case_full[immutable_stage_exec]:
  extend_stage_exec_tac >> suspend "immutable_staged_destination"
QED

val extend_staged_destination_tac =
  qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==>
       gas_origin_ptr_path F _ _ _ (OK staged_state,Gs,ts) /\ _`
    (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  `stmt_state_rel H ctx func cenv cx rhs_state unwrapped` by
    (qpat_assum `expr_post H ctx func cenv cx e mid sp after_unwrap target_state rhs_state
      (ArrayV (DynArrayV ys)) read_op unwrapped`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [expr_post_def]))

Resume body_extend_case_full[staged_destination]:
  extend_staged_destination_tac >>
  Cases_on `p`
  >- suspend "storage_destination"
  >- suspend "memory_destination" >>
  qpat_assum `place_ptr_rel cenv cx gu (PlaceR (ImmutablePlace _ _ _)) _ _ _`
    (mp_tac o REWRITE_RULE [place_ptr_rel_def]) >> simp[NoAsms]
QED

Resume body_extend_case_full[immutable_staged_destination]:
  extend_staged_destination_tac >>
  `owner = place_src /\ root_id = place_id` by
    (qpat_assum `target_root t = TopLevelNameTarget (place_src,place_id)` mp_tac >>
     qpat_assum `target_root t = TopLevelNameTarget (owner,root_id)`
       (fn eq => simp[NoAsms,eq])) >>
  qpat_x_assum `owner = place_src` SUBST_ALL_TAC >>
  qpat_x_assum `root_id = place_id` SUBST_ALL_TAC >>
  `cenv.ce_module_var_type (place_src,place_id) = SOME root_ty` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
       (assume_tac o MATCH_MP expr_sim_inv_mods_env) >>
     match_mp_tac (Q.INST [`mods` |-> `cenv.ce_modules`, `exps` |-> `exps`,
       `active` |-> `cenv.ce_module`, `tops` |-> `tops`,
       `ctx` |-> `ctx`, `es` |-> `rhs_state`, `env` |-> `env`, `cx` |-> `cx`]
       body_inv_bare_global_type_mods) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `evaluate_type (get_tenv cx) root_ty = SOME itv` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ e mid`
       (strip_assume_tac o REWRITE_RULE [expr_body_pre_mods_def,expr_sim_inv_mods_def,
         env_consistent_def,env_immutables_consistent_def]) >>
     qpat_assum `!src id ty tv v. FLOOKUP env.bare_globals (src,id) = SOME ty /\ _ ==> _`
       (qspecl_then [`place_src`,`place_id`,`root_ty`,`itv`,`iv0`] MATCH_MP_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `FLOOKUP (case ALOOKUP mid.immutables cx.txn.target of _ => _ | _ => _) place_id =
       SOME (itv,iv0)` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     Cases_on `ALOOKUP mid.immutables cx.txn.target` >> simp[get_source_immutables_def]) >>
  `eval_target_reference cx t gas_target =
      (INL (PlaceR (ImmutablePlace place_src place_id path),src),mid)` by
    (qpat_assum `eval_target_reference cx t gas_target = _` mp_tac >>
     simp[NoAsms,Abbr `p`]) >>
  qpat_assum `eval_target_reference cx t gas_target =
      (INL (PlaceR (ImmutablePlace place_src place_id path),src),mid)`
    (assume_tac o cj 1 o MATCH_MP bodyAppendNestedReceiverTheory.extend_immutable_reference_order) >>
  suspend "immutable_destination_live"
QED

Resume body_extend_case_full[immutable_destination_live]:
  `?imms iv live. ALOOKUP rhs_state.immutables cx.txn.target = SOME imms /\
    FLOOKUP (get_source_immutables place_src imms) place_id = SOME (itv,iv) /\
    evaluate_subscripts itv iv path = INL live` by
    (Cases_on `overlap`
     >- (drule_all_then (qx_choosel_then [`imms`,`iv`] (map_every assume_tac o CONJUNCTS))
           (Q.INST [`es` |-> `rhs_state`, `src` |-> `place_src`, `id` |-> `place_id`]
             tuple_immutable_source_lookup) >>
         `state_well_typed rhs_state` by
           (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
              (ACCEPT_TAC o cj 2 o REWRITE_RULE [expr_sim_inv_mods_def])) >>
         drule_all_then assume_tac state_well_typed_immutables_ALOOKUP >>
         drule_all_then (map_every assume_tac o CONJUNCTS)
           imms_well_typed_get_source_immutables >>
         `recheck_target_indices cx src rhs_state = (INL (),rhs_state)` by
           (`rhs_state with gas_obs := [] = rhs_state` by simp[evaluation_state_component_equality] >>
            qpat_assum `rhs_state with gas_obs := [] = rhs_state` (fn same =>
              qpat_assum `!tail. (if T then recheck_target_indices cx src else return ()) _ = _`
                (qspec_then `[]` (ACCEPT_TAC o PURE_REWRITE_RULE [COND_CLAUSES,same])))) >>
         qexistsl_tac [`imms`,`iv`] >> asm_rewrite_tac[] >>
         match_mp_tac (Q.INST [`cx` |-> `cx`, `ee` |-> `rhs_state`,
           `owner` |-> `place_src`, `id` |-> `place_id`, `imms` |-> `imms`, `pre` |-> `src`]
           (Q.SPECL [`path`,`ArrayTV dtv (Dynamic cap)`] bodyAppendNestedReceiverTheory.extend_immutable_recheck_path)) >>
         drule_then (assume_tac o cj 1) mem_path_offset_sound >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `~target_subscript_overlap cenv t e` by
       (qpat_assum `Abbrev (F = target_argument_overlap _ _ _)`
          (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        POP_ASSUM_LIST kall_tac >>
        simp[target_argument_overlap_def,allocLimitsTheory.target_subscript_overlap_def,
             LET_THM] >> metis_tac[]) >>
     `expr_body_pre_mods cenv.ce_modules cenv cx env e gas_in` by
       simp[Abbr `gas_in`,expr_body_pre_mods_def,expr_sim_inv_mods_gas_obs] >>
     `eval_expr cx e gas_in = (INL tv,rhs_state)` by simp[Abbr `gas_in`] >>
     `FLOOKUP (case ALOOKUP gas_in.immutables cx.txn.target of NONE => FEMPTY
                 | SOME imms => get_source_immutables place_src imms) place_id = SOME (itv,iv0)` by
       simp[Abbr `gas_in`] >>
     `~target_through_dynarray cenv t ==> fixed_shape_path itv path` by
       (strip_tac >> qpat_assum `!itv iv. _ ==> fixed_shape_path itv path`
          (qspecl_then [`itv`,`iv0`] MATCH_MP_TAC) >> simp[]) >>
     drule_all_then (qx_choosel_then [`iv`,`live`] (map_every assume_tac o CONJUNCTS) o cj 2)
       (Q.INST [`es` |-> `gas_in`, `ee` |-> `rhs_state`, `bt` |-> `t`,
         `idx` |-> `e`, `path` |-> `path`, `old` |-> `iv0`, `v` |-> `old`]
         immutable_target_path_after_index) >>
     qpat_assum `FLOOKUP (case ALOOKUP rhs_state.immutables cx.txn.target of
         NONE => FEMPTY | SOME imms => _) place_id = SOME (itv,iv)` mp_tac >>
     Cases_on `ALOOKUP rhs_state.immutables cx.txn.target` >>
     simp[NoAsms] >> strip_tac >>
     qexists_tac `live` >> asm_rewrite_tac[]) >>
  suspend "immutable_destination_view"
QED

Resume body_extend_case_full[immutable_destination_view]:
  drule_all_then (qx_choose_then `xs` (map_every assume_tac o CONJUNCTS))
    (Q.INST [`s` |-> `unwrapped`, `G` |-> `Gu`, `tn` |-> `tu`, `ee` |-> `rhs_state`,
       `path` |-> `path`, `id` |-> `place_id`, `v` |-> `live`, `off` |-> `root_off`,
       `lo` |-> `lo`] bodyAppendNestedReceiverTheory.extend_immutable_array_view) >>
  qpat_x_assum `live = ArrayV (DynArrayV xs)` SUBST_ALL_TAC >>
  `val_wf (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))` by
    (`val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) (root_off+k) unwrapped.vs_memory` by
       (first_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
     drule_all_then ACCEPT_TAC (CONJUNCT1 valueInfMemoryTheory.typed_value_in_memory_wf)) >>
  `LENGTH xs <= cap /\ EVERY (val_wf dtv) xs` by
    (qpat_assum `val_wf (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))` mp_tac >>
     simp[NoAsms,val_wf_def,memoryValueFrameTheory.elems_val_wf_every]) >>
  `n <= src_cap` by
    (drule_all (Q.SPECL [`cenv`,`e`] copy_lowered_fits_mods) >> simp[arg_type_fits_def]) >>
  `LENGTH ys <= src_cap` by
    (`LENGTH ys <= n` by
       (qpat_assum `val_wf (ArrayTV stv (Dynamic n)) (ArrayV (DynArrayV ys))` mp_tac >>
        simp[NoAsms, val_wf_def]) >>
     qpat_assum `LENGTH ys <= n` mp_tac >>
     qpat_assum `n <= src_cap` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `LENGTH xs + LENGTH ys < dimword (:256) /\ SUC cap < dimword (:256)` by
    drule_all_then ACCEPT_TAC extend_capacity_bounds >>
  `subscripts_type itv path = SOME (ArrayTV dtv (Dynamic cap))` by
    drule_then (ACCEPT_TAC o cj 1) mem_path_offset_sound >>
  `!tail. extend_array_place cx p (ArrayV (DynArrayV ys)) (rhs_state with gas_obs := tail) =
    if LENGTH xs + LENGTH ys <= cap then
      write_place cx p (ArrayV (DynArrayV (xs ++ ys))) (rhs_state with gas_obs := tail)
    else (INR (Error (RuntimeError "extend full array")),rhs_state with gas_obs := tail)` by
    (gen_tac >> qunabbrev_tac `p` >>
     MATCH_MP_TAC (Q.INST [`tv` |-> `dtv`, `cap` |-> `cap`,
       `xs` |-> `xs:value list`] extend_nonstorage_place_update) >>
     simp[place_type_value_def,read_place_def,get_immutables_def,get_address_immutables_def,
          bind_def,lift_option_type_def,lift_sum_def,return_def,raise_def]) >>
  suspend "immutable_destination_stage"
QED

Resume body_extend_case_full[immutable_destination_stage]:
  qabbrev_tac `addr = n2w (root_off+k):bytes32` >>
  `eval_operand dst gu = SOME addr /\ w2n addr = root_off+k` by simp[Abbr `addr`] >>
  `ci_mono sr after_unwrap /\ ci_mono after_unwrap after_stage` by
    metis_tac[ci_mono_unwrap_value,ci_mono_stage_extend_source,pairTheory.SND] >>
  `!x. dst = Var x ==> not_fresh_at after_unwrap x /\ not_fresh_at after_stage x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `staged_state.vs_labels = unwrapped.vs_labels` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ _ staged_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality]) >>
  `eval_operand dst staged_state = SOME addr /\ op_taint ts dst = {} /\ op_prov Gs dst = NONE` by
    (qpat_assum `wb_frame cenv rhs_state rhs_state sr gu unwrapped`
       (mp_tac o cj 1 o REWRITE_RULE [wb_frame_def]) >>
     qpat_assum `ghost_kept_at lo cenv rhs_state sr Gg tg gu Gu tu`
       (mp_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ _ staged_state`
       (mp_tac o cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `!p. not_fresh_at after_unwrap p ==> FLOOKUP Gs p = _ /\ _` mp_tac >>
     map_every (fn fact => qpat_assum fact mp_tac)
       [`eval_operand dst gu = SOME addr`,`op_taint tg dst = {}`,`op_prov Gg dst = NONE`,
        `unwrapped.vs_labels = gu.vs_labels`,`staged_state.vs_labels = unwrapped.vs_labels`,
        `!x. dst = Var x ==> not_fresh_at sp x`,
        `!x. not_fresh_at sp x ==> not_fresh_at sr x`,
        `!x. dst = Var x ==> not_fresh_at after_unwrap x /\ _`] >>
     POP_ASSUM_LIST kall_tac >> Cases_on `dst` >>
     simp[lookup_var_def,eval_operand_def,op_taint_def,op_prov_def] >> metis_tac[]) >>
  `lo <= unwrapped.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gu tu unwrapped`
       (ACCEPT_TAC o cj 8 o REWRITE_RULE [ghost_inv_at_def])) >>
  `lo <= w2n unwrapped.vs_fmp /\
    w2n staged_state.vs_initial_fmp <= w2n unwrapped.vs_fmp` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped`
       (mp_tac o MATCH_MP stmt_state_rel_fmp_room) >>
     qpat_assum `ctx_has_dalloca ctx` mp_tac >>
     qpat_assum `staged_state.vs_initial_fmp = unwrapped.vs_initial_fmp`
       (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `lo <= unwrapped.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[fmp_room_def] >> decide_tac) >>
  `lo <= staged_state.vs_alloca_next` by simp[] >>
  suspend "immutable_destination_header"
QED

Resume body_extend_case_full[immutable_destination_header]:
  `w2n unwrapped.vs_fmp + (32 + LENGTH ys * type_memory_size dtv) <= w2n staged_state.vs_fmp` by
    (qpat_assum `w2n staged_state.vs_fmp = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[ceil32_ge]) >>
  `root_off+k+type_memory_size (ArrayTV dtv (Dynamic cap)) <= w2n unwrapped.vs_fmp` by
    (qpat_assum `root_off+k+type_memory_size (ArrayTV dtv (Dynamic cap)) <= lo` mp_tac >>
     qpat_assum `lo <= w2n unwrapped.vs_fmp` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!m. mem_agree_outside ts.t_mem staged_state.vs_memory m ==>
      val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) (root_off+k) m` by
    (match_mp_tac (Q.INST [`s` |-> `unwrapped`, `t` |-> `staged_state`,
       `sa` |-> `after_unwrap`, `n` |-> `32 + LENGTH (ys:value list)*type_memory_size dtv`,
       `tn` |-> `tu`] extend_stage_preserves_region) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `mload (root_off+k) staged_state = n2w (LENGTH xs)` by
    (qpat_assum `!m. _ ==> val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))
        (root_off+k) m` (qspec_then `staged_state.vs_memory` mp_tac) >>
     simp[NoAsms,mem_agree_outside_def,val_in_memory_dynarray,mem_word_at_eq_mload]) >>
  `mem_word_taint ts.t_mem (root_off+k) = {}` by
    (qpat_assum `!m. _ ==> val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))
        (root_off+k) m`
       (ACCEPT_TAC o MATCH_MP
         (Q.SPECL [`dtv`,`cap`,`xs`,`root_off+k`,`staged_state.vs_memory`,`ts`]
          bodyPtrBopInMemoryContentsTheory.dynarray_memory_header_clean))) >>
  `root_off+k+32 <= lo` by
    (qpat_assum `root_off+k+type_memory_size (ArrayTV dtv (Dynamic cap)) <= lo` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[type_memory_size_def] >> decide_tac) >>
  `(lo:num) <> 0` by
    (qpat_assum `root_off+k+32 <= lo` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  suspend "immutable_length"
QED

Resume body_extend_case_full[storage_destination]:
  rename1 `place_ptr_rel cenv cx gu (PlaceR (StoragePlace tr slot leaf)) addr _ _` >>
  qpat_assum `place_ptr_rel cenv cx gu (PlaceR (StoragePlace tr slot leaf)) addr _ _` mp_tac >>
  simp[NoAsms,place_ptr_rel_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `addr = slot` SUBST_ALL_TAC >>
  qpat_x_assum `loc = slot_loc tr` SUBST_ALL_TAC >>
  `leaf = ArrayTV dtv (Dynamic cap)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME leaf` mp_tac >>
     drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> simp[]) >>
  qpat_x_assum `leaf = ArrayTV _ _` SUBST_ALL_TAC >>
  `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) =
    SOME (ArrayTV dtv (Dynamic cap))` by simp[] >>
  `well_formed_type_value (ArrayTV dtv (Dynamic cap)) /\
   well_formed_type_value dtv` by metis_tac[evaluate_type_well_formed_type_value] >>
  `eval_target_place cx t gas_target =
    (INL (StoragePlace tr slot (ArrayTV dtv (Dynamic cap))),mid)` by simp[] >>
  `!hh. valid_horizon cx st0 hh rhs_state.storage_trace ==>
     storage_place_observed hh (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))` by
    (qx_gen_tac `hh` >> strip_tac >>
     `valid_horizon cx st0 hh mid.storage_trace` by simp[] >>
     drule_all_then ACCEPT_TAC aug_place_target_observed) >>
  `regions_consistent (FST H)` by fs[valid_horizon_def] >>
  `storage_place_observed H (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))` by
    (qpat_assum `valid_horizon cx st0 H rhs_state.storage_trace` (fn horizon =>
       qpat_assum `!hh. valid_horizon _ _ hh _ ==> storage_place_observed _ _`
         (fn action => ACCEPT_TAC (MATCH_MP action horizon)))) >>
  qpat_assum `storage_place_observed H (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))`
    (fn observed => qpat_assum `regions_consistent (FST H)`
      (strip_assume_tac o MATCH_MP bodyAppendSlotTailTheory.append_observed_array_bounds o CONJ observed)) >>
  rename1 `MEM (tr,root_slot,root_type) (FST H)` >>
  rename1 `storage_subregion root_type root_path root_offset (ArrayTV dtv (Dynamic cap))` >>
  suspend "storage_snapshot"
QED

Resume body_extend_case_full[storage_snapshot]:
  qabbrev_tac `bank = get_storage cx rhs_state tr` >>
  qabbrev_tac `low_bank = if tr then contract_transient unwrapped else contract_storage unwrapped` >>
  `storage_well_formed_on cx rhs_state (FST H)` by
    (qpat_assum `valid_horizon cx st0 H rhs_state.storage_trace` (fn horizon =>
       qpat_assum `!hh. valid_horizon _ _ hh _ ==> stmt_state_rel hh ctx func cenv cx rhs_state gu /\ _`
         (ACCEPT_TAC o cj 2 o C MATCH_MP horizon))) >>
  `slots_in_range bank (w2n slot) (ArrayTV dtv (Dynamic cap))` by
    (qunabbrev_tac `bank` >> irule aug_place_observed_slots_in_range >>
     conj_tac >- simp[type_slot_size_def] >> qexists_tac `H` >> asm_rewrite_tac[]) >>
  `w2n (lookup_storage slot bank) <= cap` by
    (qpat_assum `slots_in_range bank (w2n slot) _` mp_tac >>
     simp[NoAsms,Once slots_in_range_def,LET_THM,read_slot_def,AllCaseEqs()]) >>
  `?xs. decode_value bank (w2n slot) (ArrayTV dtv (Dynamic cap)) =
      SOME (ArrayV (DynArrayV xs)) /\
      LENGTH xs = w2n (lookup_storage slot bank) /\ LENGTH xs <= cap` by
    (drule_all_then strip_assume_tac decode_value_from_slots_in_range >>
     qpat_assum `decode_value bank (w2n slot) (ArrayTV dtv (Dynamic cap)) = SOME _` mp_tac >>
     simp[NoAsms,Once decode_value_def,AllCaseEqs(),read_slot_def] >>
     strip_tac >> drule_then assume_tac decode_dyn_array_length >>
     rename1 `decode_dyn_array bank _ dtv _ = SOME contents` >>
     qexists_tac `contents` >> asm_rewrite_tac[] >>
     qpat_assum `w2n (lookup_storage slot bank) <= cap` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[arithmeticTheory.MIN_DEF]) >>
  `storage_read_live H tr bank slot (ArrayTV dtv (Dynamic cap))` by
    (irule storage_place_observed_read_live >> simp[type_slot_size_def]) >>
  `storage_agree (storage_dead H tr bank) bank low_bank` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped`
       (qspec_then `tr` mp_tac o MATCH_MP storage_copy_initial_agree) >>
     simp[Abbr `bank`,Abbr `low_bank`]) >>
  `w2n slot + type_slot_size (ArrayTV dtv (Dynamic cap)) <= dimword (:256)` by
    (PURE_ONCE_REWRITE_TAC[type_slot_size_def] >> first_assum ACCEPT_TAC) >>
  `storage_range_agree bank low_bank slot (ArrayTV dtv (Dynamic cap))` by
    drule_all_then ACCEPT_TAC (SPEC_ALL storage_range_agree_of_live) >>
  `decode_value low_bank (w2n slot) (ArrayTV dtv (Dynamic cap)) =
    SOME (ArrayV (DynArrayV xs))` by
    (drule_then (SUBST1_TAC o SYM) (SPEC_ALL decode_value_storage_range_agree) >>
     first_assum ACCEPT_TAC) >>
  `key_taint (if tr then tu.t_trans else tu.t_stor) slot = {}` by
    (irule bodyAppendNestedReceiverTheory.append_recheck_live_storage_key_clean >>
     qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped` (irule_at Any) >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gu tu unwrapped` (irule_at Any) >>
     qexists_tac `ArrayTV dtv (Dynamic cap)` >> simp[Abbr `bank`,type_slot_size_def]) >>
  `op_taint tg dst = {}` by
    (qpat_assum `target_ptr_ok cenv (PlaceR (StoragePlace _ _ _)) r Gg tg gu`
       (mp_tac o cj 1 o REWRITE_RULE [target_ptr_ok_def]) >> simp[Abbr `dst`]) >>
  `op_taint tu dst = {} /\ eval_operand dst unwrapped = SOME slot` by
    (qpat_assum `wb_frame cenv rhs_state rhs_state sr gu unwrapped`
       (mp_tac o cj 1 o REWRITE_RULE [wb_frame_def]) >>
     qpat_assum `ghost_kept_at lo cenv rhs_state sr Gg tg gu Gu tu`
       (mp_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     qpat_assum `eval_operand dst gu = SOME slot` mp_tac >>
     qpat_assum `op_taint tg dst = {}` mp_tac >>
     qpat_assum `unwrapped.vs_labels = gu.vs_labels` mp_tac >>
     qpat_assum `!x. dst = Var x ==> not_fresh_at sp x` mp_tac >>
     qpat_assum `!x. not_fresh_at sp x ==> not_fresh_at sr x` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `dst` >> simp[op_taint_def,eval_operand_def] >> metis_tac[]) >>
  `n <= src_cap` by
    (drule_all (Q.SPECL [`cenv`,`e`] copy_lowered_fits_mods) >>
     simp[arg_type_fits_def]) >>
  `LENGTH ys <= src_cap` by
    (`LENGTH ys <= n` by fs[val_wf_def] >>
     qpat_assum `LENGTH ys <= n` mp_tac >>
     qpat_assum `n <= src_cap` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `LENGTH xs + LENGTH ys < dimword (:256) /\ SUC cap < dimword (:256)` by
    drule_all_then ACCEPT_TAC extend_capacity_bounds >>
  suspend "storage_staged"
QED

Resume body_extend_case_full[storage_staged]:
  `ci_mono sr after_unwrap /\ ci_mono after_unwrap after_stage` by
    metis_tac[ci_mono_unwrap_value,ci_mono_stage_extend_source,pairTheory.SND] >>
  `!x. dst = Var x ==> not_fresh_at after_unwrap x /\ not_fresh_at after_stage x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `staged_state.vs_accounts = unwrapped.vs_accounts /\
   staged_state.vs_call_ctx = unwrapped.vs_call_ctx /\
   staged_state.vs_labels = unwrapped.vs_labels /\
   staged_state.vs_transient = unwrapped.vs_transient` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ _ staged_state`
      (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality]) >>
  `eval_operand dst staged_state = SOME slot /\ op_taint ts dst = {}` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ _ staged_state`
       (mp_tac o cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `!p. not_fresh_at after_unwrap p ==> FLOOKUP Gs p = _ /\ _` mp_tac >>
     qpat_assum `!x. dst = Var x ==> not_fresh_at after_unwrap x /\ _` mp_tac >>
     qpat_assum `staged_state.vs_labels = unwrapped.vs_labels` mp_tac >>
     qpat_assum `op_taint tu dst = {}` mp_tac >>
     qpat_assum `eval_operand dst unwrapped = SOME slot` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `dst` >>
     simp[lookup_var_def,eval_operand_def,op_taint_def] >> metis_tac[]) >>
  `(if tr then contract_transient staged_state else contract_storage staged_state) = low_bank` by
    (Cases_on `tr` >> simp[Abbr `low_bank`,contract_transient_def,contract_storage_def]) >>
  `decode_value (if tr then contract_transient staged_state else contract_storage staged_state)
    (w2n slot) (ArrayTV dtv (Dynamic cap)) = SOME (ArrayV (DynArrayV xs))` by
    (qpat_assum `(if tr then contract_transient staged_state else contract_storage staged_state) = low_bank`
       (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  `(if tr then tload slot staged_state else sload slot staged_state) = n2w (LENGTH xs)` by
    (`lookup_storage slot low_bank = lookup_storage slot bank` by
       (irule storage_range_agree_head >>
        qexists_tac `ArrayTV dtv (Dynamic cap)` >> simp[type_slot_size_def]) >>
     `n2w (LENGTH xs) : bytes32 = lookup_storage slot low_bank` by
       (qpat_assum `lookup_storage slot low_bank = _` (PURE_ONCE_REWRITE_TAC o single) >>
        qpat_assum `LENGTH xs = _` (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
     `(if tr then tload slot staged_state else sload slot staged_state) =
       lookup_storage slot (if tr then contract_transient staged_state else contract_storage staged_state)` by
       (Cases_on `tr` >> simp[NoAsms,sload_def,tload_def]) >>
     qpat_assum `(if tr then tload slot staged_state else sload slot staged_state) = _`
       (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `(if tr then contract_transient staged_state else contract_storage staged_state) = low_bank`
       (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum (ACCEPT_TAC o SYM)) >>
  `?old_len. dst_len = Var old_len` by
    (qpat_assum `compile_ptr_load _ _ (slot_loc tr) dst after_stage = (dst_len,after_dst_len)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `tr` >>
     simp[slot_loc_def,compile_ptr_load_def,emit_op_def,comp_bind_def,comp_ignore_bind_def,
          fresh_var_def,emit_def,emit_inst_def,fresh_id_def,comp_return_def] >> metis_tac[]) >>
  qpat_x_assum `dst_len = Var old_len` SUBST_ALL_TAC >>
  suspend "storage_length"
QED

Triviality extend_emit_result:
  emit_op opc ops a = (out,b) ==> ?x. out = Var x
Proof
  simp[emit_op_def,comp_bind_def,comp_ignore_bind_def,fresh_var_def,
       emit_def,emit_inst_def,fresh_id_def,comp_return_def] >> metis_tac[]
QED

Resume body_extend_case_full[storage_length]:
  qpat_x_assum `staged = Var scratch_var` SUBST_ALL_TAC >>
  `key_taint (if tr then ts.t_trans else ts.t_stor) slot = {}` by
    (qpat_assum `ts.t_trans = tu.t_trans` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `ts.t_stor = tu.t_stor` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `compile_ptr_load _ _ (slot_loc tr) dst after_stage = (Var old_len,after_dst_len)`
    (assume_tac o REWRITE_RULE [slot_loc_def]) >>
  mp_tac (Q.INST [`a` |-> `after_stage`, `b` |-> `after_dst_len`, `arg` |-> `dst`,
    `ctor` |-> `cenv.ce_is_ctor`, `imm` |-> `cenv.ce_imm_alloca`,
    `s` |-> `staged_state`, `G` |-> `Gs`, `tn` |-> `ts`, `key` |-> `slot`,
    `out` |-> `old_len`, `n` |-> `LENGTH (xs:value list)`,
    `D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] extend_read_slots_length) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> strip_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`length_state`,`Gl`,`tl`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "storage_length_path"
QED

val extend_length_path_tac =
  `!dead. gas_origin_ptr_path F (dead,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (OK length_state,Gl,tl)` by
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC)

Resume body_extend_case_full[storage_length_path]:
  extend_length_path_tac >> suspend "storage_guard_input"
QED

Resume body_extend_case_full[immutable_length]:
  qunabbrev_tac `loc` >>
  qpat_x_assum `staged = Var scratch_var` SUBST_ALL_TAC >>
  `?old_len. dst_len = Var old_len` by
    (qpat_assum `compile_ptr_load _ _ LocCode dst after_stage = (dst_len,after_dst_len)` mp_tac >>
     qpat_assum `cenv.ce_is_ctor` mp_tac >> POP_ASSUM_LIST kall_tac >>
     Cases_on `cenv.ce_imm_alloca` >>
     simp[compile_ptr_load_def,compile_imm_load_word_def,comp_bind_def,emit_op_def,
          comp_ignore_bind_def,emit_def,emit_inst_def,fresh_id_def,fresh_var_def,comp_return_def] >>
     metis_tac[]) >>
  qpat_x_assum `dst_len = Var old_len` SUBST_ALL_TAC >>
  `local_ptrs_reserved cenv after_unwrap` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sr` >>
     qpat_assum `ci_mono sr after_unwrap` (mp_tac o REWRITE_RULE [ci_mono_def]) >> simp[]) >>
  `immutable_base_zero cenv unwrapped` by
    drule_then ACCEPT_TAC stmt_state_rel_immutable_base_zero >>
  `!x. not_fresh_at after_unwrap x ==> lookup_var x staged_state = lookup_var x unwrapped /\
    FLOOKUP Gs x = FLOOKUP Gu x /\ op_taint ts (Var x) = op_taint tu (Var x)` by
    (qx_gen_tac `prior_var` >> strip_tac >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ _ staged_state`
       (qspec_then `prior_var` (drule_then assume_tac) o
        SIMP_RULE (srw_ss()) [lookup_var_def] o cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `!x. not_fresh_at after_unwrap x ==> FLOOKUP Gs x = _ /\ _`
       (qspec_then `prior_var` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     simp[lookup_var_def]) >>
  `!region. cenv.ce_imm_alloca = SOME region ==>
       eval_operand region staged_state = SOME 0w /\
       copy_old_operand after_stage region /\ op_taint ts region = {} /\ op_prov Gs region = NONE` by
    (qx_gen_tac `region` >> strip_tac >>
     `eval_operand region unwrapped = SOME 0w /\ copy_old_operand after_unwrap region /\
      op_taint tu region = {} /\ op_prov Gu region = NONE` by
       (match_mp_tac (Q.INST [`D` |-> `DF (H:(bool # 256 word # type_value) list # num list)`, `lo` |-> `lo:num`,
          `d` |-> `d`, `cx` |-> `cx`, `ee` |-> `rhs_state`, `ce` |-> `cenv`]
          saved_ctor_immutable_operand) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> simp[]) >>
     `eval_operand region staged_state = eval_operand region unwrapped /\
      op_taint ts region = op_taint tu region /\ op_prov Gs region = op_prov Gu region` by
       (match_mp_tac (Q.INST [`st` |-> `after_unwrap`]
          decoderArraySetupPtrTheory.old_operand_ghost_frame) >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def]) >>
     simp[] >> irule exprSimCopyTheory.copy_old_operand_mono >> qexists_tac `after_unwrap` >>
     qpat_assum `ci_mono after_unwrap after_stage` (mp_tac o REWRITE_RULE [ci_mono_def]) >> simp[]) >>
  `copy_old_operand after_stage dst` by simp[exprSimCopyTheory.copy_old_operand_def] >>
  `compile_ptr_load T cenv.ce_imm_alloca LocCode dst after_stage = (Var old_len,after_dst_len)` by
    (qpat_assum `compile_ptr_load _ _ LocCode dst after_stage = (Var old_len,after_dst_len)`
       mp_tac >> qpat_assum `cenv.ce_is_ctor` (fn th => simp[NoAsms,th])) >>
  mp_tac (Q.INST [`a` |-> `after_stage`, `b` |-> `after_dst_len`, `arg` |-> `dst`,
    `imm` |-> `cenv.ce_imm_alloca`, `s` |-> `staged_state`, `G` |-> `Gs`, `tn` |-> `ts`,
    `w` |-> `addr`, `out` |-> `old_len`, `n` |-> `LENGTH (xs:value list)`,
    `D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] extend_read_code_length) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
  disch_then (qx_choosel_then [`length_state`,`Gl`,`tl`] (map_every assume_tac o CONJUNCTS)) >>
  extend_length_path_tac >> suspend "immutable_guard_input"
QED

val extend_guard_input_tac =
  qpat_assum `emit_op MLOAD [Var scratch_var] after_dst_len = (src_len,after_src_len)`
    (qx_choose_then `new_len` assume_tac o MATCH_MP extend_emit_result) >>
  qpat_x_assum `src_len = Var new_len` SUBST_ALL_TAC >>
  qpat_assum `emit_op ADD [Var old_len;Var new_len] after_src_len = (sum_op,after_add)`
    (qx_choose_then `sum_len` assume_tac o MATCH_MP extend_emit_result) >>
  qpat_x_assum `sum_op = Var sum_len` SUBST_ALL_TAC >>
  `ci_mono after_stage after_dst_len` by
    metis_tac[ci_mono_compile_ptr_load,pairTheory.SND] >>
  `not_fresh_at after_dst_len scratch_var` by metis_tac[compiler_ci_mono_not_fresh] >>
  `lookup_var scratch_var length_state = SOME unwrapped.vs_fmp` by
    (qpat_assum `!x. not_fresh_at after_stage x ==> lookup_var x length_state = _ /\ _`
       (qspec_then `scratch_var` (drule_then (PURE_ONCE_REWRITE_TAC o single o cj 1))) >>
     first_assum ACCEPT_TAC) >>
  `length_state.vs_fmp = staged_state.vs_fmp /\
   length_state.vs_initial_fmp = staged_state.vs_initial_fmp /\
   length_state.vs_alloca_next = staged_state.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state length_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality]) >>
  `ptr_covers Gl tl scratch_var length_state (32 + LENGTH ys * type_memory_size dtv)` by
    (irule ptr_covers_lookup_frame >> qexistsl_tac [`Gs`,`staged_state`,`ts`] >> simp[]) >>
  `ptr_covers Gl tl scratch_var length_state 32` by
    (irule ptr_covers_mono >>
     qexists_tac `32 + LENGTH ys * type_memory_size dtv` >> simp[]) >>
  `w2n unwrapped.vs_fmp + 32 + LENGTH ys * type_memory_size dtv <= w2n length_state.vs_fmp` by
    (qpat_assum `length_state.vs_fmp = staged_state.vs_fmp` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n staged_state.vs_fmp = _` (PURE_ONCE_REWRITE_TAC o single) >>
     mp_tac (Q.INST [`n` |-> `32 + LENGTH (ys:value list) * type_memory_size dtv`] ceil32_ge) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `w2n unwrapped.vs_fmp + 32 < dimword (:256) /\
   w2n unwrapped.vs_fmp + 32 <= w2n length_state.vs_fmp` by
    (qpat_assum `w2n unwrapped.vs_fmp + 32 + LENGTH ys * type_memory_size dtv <= _` mp_tac >>
     mp_tac (Q.ISPEC `length_state.vs_fmp:bytes32` wordsTheory.w2n_lt) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `w2n length_state.vs_initial_fmp <= w2n unwrapped.vs_fmp` by
    (qpat_assum `length_state.vs_initial_fmp = staged_state.vs_initial_fmp` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `staged_state.vs_initial_fmp = unwrapped.vs_initial_fmp` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped`
       (mp_tac o MATCH_MP stmt_state_rel_fmp_room) >> simp[fmp_room_def]) >>
  `lo <= length_state.vs_alloca_next` by
    (qpat_assum `length_state.vs_alloca_next = staged_state.vs_alloca_next` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `staged_state.vs_alloca_next = unwrapped.vs_alloca_next` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gu tu unwrapped`
       (mp_tac o cj 8 o REWRITE_RULE [ghost_inv_at_def]) >> simp[]) >>
  `!m. mem_agree_outside tl.t_mem length_state.vs_memory m ==>
    mem_word_at (w2n unwrapped.vs_fmp) m = n2w (LENGTH ys)` by
    (qpat_assum `tl.t_mem = ts.t_mem` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `length_state.vs_memory = staged_state.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
     MATCH_MP_TAC (SPECL [``dtv:type_value``,``n:num``] dynarray_in_memory_robust_length) >>
     simp[])

Resume body_extend_case_full[storage_guard_input]:
  extend_guard_input_tac >>
  suspend "storage_guard"
QED

Triviality extend_payload_encode:
  EVERY (\v. value_has_type tv v /\ value_no_inf tv v) ys ==>
  ?payload. LIST_REL (\y ws. encode_value tv y = SOME ws) ys payload
Proof
  Induct_on `ys` >- (strip_tac >> qexists_tac `[]` >> simp[]) >>
  gen_tac >> simp_tac bool_ss [EVERY_DEF] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `IS_SOME (encode_value tv h)` by metis_tac[cj 1 value_has_type_equiv] >>
  qpat_assum `IS_SOME (encode_value tv h)`
    (qx_choose_then `words` assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  qpat_assum `EVERY _ ys ==> _`
    (drule_then (qx_choose_then `rest` assume_tac)) >>
  qexists_tac `words::rest` >> simp[]
QED

val extend_guard_tac =
  `allocas_below_fmp length_state` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp length_state` irule >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`sp` |-> `after_dst_len`, `sq` |-> `after_src_len`, `sr` |-> `after_add`,
    `su` |-> `after_lt`, `sb` |-> `after_assert`, `scratch` |-> `scratch_var`,
    `s` |-> `length_state`, `G` |-> `Gl`, `tn` |-> `tl`, `sw` |-> `unwrapped.vs_fmp`,
    `n` |-> `LENGTH (xs:value list)`, `mlen` |-> `LENGTH (ys:value list)`,
    `D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] extend_read_staged_check_capacity) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`checked`,`Gc`,`tc`] (map_every assume_tac o CONJUNCTS)) >>
  `!dead. gas_origin_ptr_path F (dead,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (length_state,Gl,tl) []
    ((if LENGTH xs + LENGTH ys <= cap then OK (checked with vs_inst_idx := LENGTH after_assert.cs_current_insts)
      else Abort Revert_abort (revert_state (set_returndata [] checked))),Gc,tc)` by
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC)

Resume body_extend_case_full[immutable_guard_input]:
  extend_guard_input_tac >> extend_guard_tac >>
  Cases_on `LENGTH xs + LENGTH ys <= cap`
  >- suspend "immutable_guard_pass" >>
  suspend "immutable_full_abort"
QED

Resume body_extend_case_full[storage_guard]:
  extend_guard_tac >>
  `assignable_type (get_tenv cx) elem` by
    (drule exprSimAbiDecodeEntryTypingTheory.abi_decode_inv_type_env >> disch_then (fn eq =>
       qpat_assum `assignable_type env.type_defs elem`
         (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  `!v. value_no_inf dtv v` by
    (drule_all vyperTypeValuesTheory.assignable_type_evaluate_no_inf >> simp[]) >>
  `EVERY (\v. value_has_type dtv v /\ value_no_inf dtv v) ys` by simp[EVERY_EL] >>
  drule_then (qx_choose_then `payload` assume_tac) extend_payload_encode >>
  `!tail. extend_array_place cx (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))
      (ArrayV (DynArrayV ys)) (rhs_state with gas_obs := tail) =
    if cap < LENGTH xs + LENGTH ys then (INR (Error (RuntimeError "extend full storage array")),rhs_state with gas_obs := tail)
    else if cx.txn.is_static then (INR (Error (RuntimeError "write in static context")),rhs_state with gas_obs := tail)
    else
      (INL (),set_storage cx (rhs_state with gas_obs := tail) tr
        (update_storage slot (n2w (LENGTH xs+LENGTH ys))
          (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size dtv)))
          (bank,slot+n2w (1+LENGTH xs*type_slot_size dtv)) payload))))` by
    (gen_tac >> qunabbrev_tac `bank` >> MATCH_MP_TAC (Q.INST [`len` |-> `LENGTH (xs:value list)`]
       (Q.SPECL [`cx`,`rhs_state with gas_obs := tail`,`tr`]
         (Q.GENL [`cx`,`st`,`tr`] extend_array_storage_source))
       |> PURE_REWRITE_RULE [stmtSimAppendStorageComposeTheory.get_storage_gas_obs]) >>
     simp[]) >>
  Cases_on `LENGTH xs + LENGTH ys <= cap`
  >- suspend "storage_guard_pass" >>
  suspend "storage_full_abort"
QED

val extend_full_abort_tac_failure = fn failure =>
  `!dead_set. gas_origin_ptr_path F (dead_set,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (Abort Revert_abort (revert_state (set_returndata [] checked)),Gc,tc)` by
    (qx_gen_tac `dead_set` >>
     qpat_assum `!dead_set. gas_origin_ptr_path F _ (staged_state,Gs,ts) [] (OK length_state,Gl,tl)`
       (qspec_then `dead_set` (fn prefix =>
          qpat_assum `!dead_set. gas_origin_ptr_path F _ (length_state,Gl,tl) [] _`
            (qspec_then `dead_set` (mp_tac o MATCH_MP gas_origin_ptr_path_trans o CONJ prefix)))) >>
     simp[]) >>
  irule gas_outcome_full_mods_exit >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gc`,`rhs_state`,`Abort Revert_abort (revert_state (set_returndata [] checked))`,
    failure,`tc`] >>
  simp[exit_result_def,stmt_exit_ptr_def,expr_exit_def,halt_exit_def,
       create_size_exit_ok_def,oversized_create_abort_def,evaluation_state_component_equality] >>
  qx_gen_tac `hh` >> disch_tac >>
  `valid_horizon cx st0 hh rhs_state.storage_trace` by simp[] >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `hh` (mp_tac o MATCH_MP gas_origin_ptr_path_append o cj 1 o
        (fn th => MATCH_MP th horizon)))) >>
  disch_then (qspecl_then [`staged_state`,`Gs`,`ts`,`[]`,
    `Abort Revert_abort (revert_state (set_returndata [] checked))`,`Gc`,`tc`] mp_tac) >>
  simp[]

Resume body_extend_case_full[immutable_full_abort]:
  `!tail. extend_array_place cx p (ArrayV (DynArrayV ys)) (rhs_state with gas_obs := tail) =
      (INR (Error (RuntimeError "extend full array")),rhs_state with gas_obs := tail)` by
    (qx_gen_tac `tail` >>
     qpat_assum `!tail. extend_array_place cx p _ _ = _`
       (qspec_then `tail` (PURE_ONCE_REWRITE_TAC o single)) >> simp[]) >>
  extend_full_abort_tac_failure `INR (Error (RuntimeError "extend full array"))`
QED

Resume body_extend_case_full[storage_full_abort]:
  `!tail. extend_array_place cx (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))
    (ArrayV (DynArrayV ys)) (rhs_state with gas_obs := tail) =
    (INR (Error (RuntimeError "extend full storage array")),rhs_state with gas_obs := tail)` by
    (qx_gen_tac `tail` >>
     qpat_assum `!tail. extend_array_place cx (StoragePlace tr slot _) _ _ = _`
       (qspec_then `tail` (PURE_ONCE_REWRITE_TAC o single)) >> simp[]) >>
  extend_full_abort_tac_failure `INR (Error (RuntimeError "extend full storage array"))`
QED

val extend_guard_pass_tac =
  qabbrev_tac `ready = checked with vs_inst_idx := LENGTH after_assert.cs_current_insts` >>
  `!dead_set. gas_origin_ptr_path F (dead_set,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (OK ready,Gc,tc)` by
    (qx_gen_tac `dead_set` >>
     qpat_assum `!dead_set. gas_origin_ptr_path F _ (staged_state,Gs,ts) [] (OK length_state,Gl,tl)`
       (qspec_then `dead_set` (fn prefix =>
          qpat_assum `!dead_set. gas_origin_ptr_path F _ (length_state,Gl,tl) [] _`
            (qspec_then `dead_set` (mp_tac o MATCH_MP gas_origin_ptr_path_trans o CONJ prefix)))) >>
     simp[Abbr `ready`]) >>
  `typed_copy_state_frame after_dst_len 0 0 length_state ready` by
    (qpat_assum `typed_copy_state_frame after_dst_len 0 0 length_state checked` mp_tac >>
     simp[NoAsms,Abbr `ready`,typed_copy_state_frame_def,lookup_var_def]) >>
  `typed_copy_state_frame after_stage 0 0 staged_state ready` by
    (irule typed_copy_state_frame_trans >> qexists_tac `length_state` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule typed_copy_state_frame_mono >> qexists_tac `after_dst_len` >>
     conj_tac >> first_assum ACCEPT_TAC);

fun extend_compiler_mono_tac pattern th =
  qpat_assum pattern (fn code => ACCEPT_TAC
    (PART_MATCH (rand o rand) th (lhs (concl code))
     |> PURE_REWRITE_RULE [code,pairTheory.SND]));

val extend_guard_old_vars_tac =
  `!x. not_fresh_at after_stage x ==> lookup_var x ready = lookup_var x staged_state /\
      FLOOKUP Gc x = FLOOKUP Gs x /\ op_taint tc (Var x) = op_taint ts (Var x)` by
    (qx_gen_tac `framed_var` >> strip_tac >>
     `not_fresh_at after_dst_len framed_var` by metis_tac[compiler_ci_mono_not_fresh] >>
     qpat_assum `!x. not_fresh_at after_dst_len x ==> lookup_var x checked = _ /\ _`
       (qspec_then `framed_var` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qpat_assum `!x. not_fresh_at after_stage x ==> lookup_var x length_state = _ /\ _`
       (qspec_then `framed_var` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     rpt conj_tac
     >- (qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state ready`
          (qspec_then `framed_var` (drule_then ACCEPT_TAC) o cj 2 o
           REWRITE_RULE [typed_copy_state_frame_def]))
     >- (qpat_assum `FLOOKUP Gc framed_var = FLOOKUP Gl framed_var` (PURE_ONCE_REWRITE_TAC o single) >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `op_taint tc (Var framed_var) = op_taint tl (Var framed_var)`
       (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC);

val extend_guard_mono_tac =
  `ci_mono after_dst_len after_src_len /\ ci_mono after_src_len after_add /\
    ci_mono after_add after_lt /\ ci_mono after_lt after_assert` by
    (rpt conj_tac
     >- extend_compiler_mono_tac `emit_op MLOAD _ after_dst_len = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op ADD _ after_src_len = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op LT _ after_add = _` ci_mono_emit_op >>
     extend_compiler_mono_tac `emit_void ASSERT _ after_lt = _` ci_mono_emit_void) >>
  `ci_mono after_stage after_assert` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`ci_mono after_stage after_dst_len`,`ci_mono after_dst_len after_src_len`,
        `ci_mono after_src_len after_add`,`ci_mono after_add after_lt`,
        `ci_mono after_lt after_assert`] >>
     POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_trans]) >>
  `!x. not_fresh_at after_stage x ==> not_fresh_at after_assert x` by
    (gen_tac >> strip_tac >>
     match_mp_tac (Q.INST [`sa` |-> `after_stage`] compiler_ci_mono_not_fresh) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)

Resume body_extend_case_full[immutable_guard_pass]:
  extend_guard_pass_tac >> extend_guard_old_vars_tac >> extend_guard_mono_tac >> suspend "immutable_tail_frame"
QED

Resume body_extend_case_full[storage_guard_pass]:
  extend_guard_pass_tac >> extend_guard_old_vars_tac >> extend_guard_mono_tac >>
  suspend "storage_tail_input"
QED

Resume body_extend_case_full[storage_tail_input]:
  `w2n slot + 1 + (LENGTH xs + LENGTH ys) * type_slot_size dtv <= dimword (:256)` by
    (`(LENGTH xs + LENGTH ys) * type_slot_size dtv <= cap * type_slot_size dtv` by
       simp[arithmeticTheory.LE_MULT_RCANCEL] >>
     qpat_assum `w2n slot + (1+cap*type_slot_size dtv) <= dimword (:256)` mp_tac >>
     qpat_assum `(LENGTH xs + LENGTH ys) * type_slot_size dtv <= cap * type_slot_size dtv` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `cap < dimword (:256)` by
    (qpat_assum `SUC cap < dimword (:256)` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `well_formed_type_value dtv` by
    drule_then ACCEPT_TAC vyperTypeValuesTheory.evaluate_type_well_formed_type_value >>
  `EVERY (val_wf dtv) ys` by simp[EVERY_EL] >>
  drule_then (map_every assume_tac o CONJUNCTS)
    internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >>
  `word_scale (slot_loc tr) = 1 /\ elem_size_in_location cenv (slot_loc tr) elem = type_slot_size dtv` by
    (Cases_on `tr` >> simp[slot_loc_def,elem_size_in_location_def,word_scale_def,is_slot_addressed_def,
      valueEncodingPropsTheory.type_memory_size_slots,arithmeticTheory.ADD_DIV_RWT]) >>
  qpat_assum `word_scale (slot_loc tr) = 1` (fn scale =>
    qpat_assum `emit_op ADD [dst;Lit (n2w (word_scale (slot_loc tr)))] after_src_data = _`
      (assume_tac o PURE_REWRITE_RULE [scale])) >>
  qpat_assum `elem_size_in_location cenv (slot_loc tr) elem = type_slot_size dtv` (fn size =>
    qpat_assum `emit_op MUL [Var old_len;Lit (n2w (elem_size_in_location cenv (slot_loc tr) elem))]
      after_dst_data = _` (assume_tac o PURE_REWRITE_RULE [size])) >>
  `compile_copy_elements_to_slots cenv src_data dst_start elem (Var new_len) tr after_dst_start =
    ((),after_copy)` by
    (qpat_assum `(case slot_loc tr of _ => _ | _ => _ | _ => _ | _ => _ | _ => _) after_dst_start = _`
       mp_tac >> Cases_on `tr` >> simp[NoAsms,slot_loc_def]) >>
  qpat_assum `compile_ptr_store _ _ (slot_loc tr) dst (Var sum_len) after_copy = _`
    (assume_tac o REWRITE_RULE [slot_loc_def]) >>
  `ci_mono after_assert after_src_data /\ ci_mono after_src_data after_dst_data /\
   ci_mono after_dst_data after_mul /\ ci_mono after_mul after_dst_start /\
   ci_mono after_dst_start after_copy /\ ci_mono after_copy after_store /\ ci_mono after_store sb` by
    (rpt conj_tac
     >- extend_compiler_mono_tac `emit_op ADD _ after_assert = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op ADD _ after_src_data = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op MUL _ after_dst_data = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op ADD _ after_mul = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `compile_copy_elements_to_slots _ _ _ _ _ _ after_dst_start = _`
          (cj 3 ci_mono_compile_store_slots)
     >- extend_compiler_mono_tac `compile_ptr_store _ _ _ _ _ after_copy = _` ci_mono_compile_ptr_store >>
     extend_compiler_mono_tac `emit_void SETFMP _ after_store = _` ci_mono_emit_void) >>
  `ci_mono sr after_src_data /\ ci_mono after_src_data after_dst_start /\
   ci_mono after_dst_start sb` by
    (ASSUM_LIST (map_every mp_tac o List.filter (can (match_term ``ci_mono a b``) o concl)) >>
     POP_ASSUM_LIST kall_tac >> rpt strip_tac >> metis_tac[ci_mono_trans]) >>
  `fn_has_code after_src_data after_dst_start func` by
    (qspecl_then [`sr`,`after_src_data`,`after_dst_start`,`sb`,`func`] mp_tac fn_has_code_mid >>
     map_every (fn fact => qpat_assum fact (mp_tac o cj 1 o REWRITE_RULE [ci_mono_def]))
       [`ci_mono sr after_src_data`,`ci_mono after_src_data after_dst_start`,`ci_mono after_dst_start sb`] >>
     simp[]) >>
  suspend "storage_tail_frame"
QED

val extend_guard_frame_tac =
  `ready.vs_memory = length_state.vs_memory /\ ready.vs_memory = staged_state.vs_memory` by
    simp[Abbr `ready`] >>
  `ready.vs_allocas = staged_state.vs_allocas /\
   ready.vs_fmp = staged_state.vs_fmp /\ ready.vs_initial_fmp = staged_state.vs_initial_fmp /\
   ready.vs_alloca_next = staged_state.vs_alloca_next /\ ready.vs_call_ctx = staged_state.vs_call_ctx /\
   ready.vs_accounts = staged_state.vs_accounts /\ ready.vs_transient = staged_state.vs_transient /\ ready.vs_labels = staged_state.vs_labels` by
    (qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state ready`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality]) >>
  `tc.t_mem = ts.t_mem` by simp[] >>
  `lookup_var scratch_var ready = SOME unwrapped.vs_fmp` by
    (qpat_assum `!x. not_fresh_at after_stage x ==> lookup_var x ready = _ /\ _`
       (qspec_then `scratch_var` (drule_then (PURE_ONCE_REWRITE_TAC o single o cj 1))) >>
     first_assum ACCEPT_TAC) >>
  `ptr_covers Gc tc scratch_var ready (32 + LENGTH ys * type_memory_size dtv)` by
    (irule ptr_covers_lookup_frame >> qexistsl_tac [`Gs`,`staged_state`,`ts`] >> simp[]) >>
  `w2n ready.vs_initial_fmp <= w2n unwrapped.vs_fmp /\
   w2n unwrapped.vs_fmp + 32 + LENGTH ys * type_memory_size dtv <= w2n ready.vs_fmp /\
   lo <= ready.vs_alloca_next /\ allocas_from lo ready /\ allocas_below_fmp ready` by
    (rpt conj_tac
     >- (qpat_assum `ready.vs_initial_fmp = staged_state.vs_initial_fmp` (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `length_state.vs_initial_fmp = staged_state.vs_initial_fmp`
           (PURE_ONCE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC)
     >- (qpat_assum `ready.vs_fmp = staged_state.vs_fmp` (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `length_state.vs_fmp = staged_state.vs_fmp`
           (PURE_ONCE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC)
     >- (qpat_assum `ready.vs_alloca_next = staged_state.vs_alloca_next` (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `length_state.vs_alloca_next = staged_state.vs_alloca_next`
           (PURE_ONCE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC)
     >- (qpat_assum `allocas_from lo checked` mp_tac >> simp[Abbr `ready`,allocas_from_def]) >>
     qpat_assum `allocas_below_fmp checked` mp_tac >> simp[Abbr `ready`,allocas_below_fmp_def]) >>
  `!q. mem_agree_outside tc.t_mem ready.vs_memory q ==>
     val_in_memory (ArrayTV dtv (Dynamic n)) (ArrayV (DynArrayV ys)) (w2n unwrapped.vs_fmp) q` by
    (qpat_assum `ready.vs_memory = staged_state.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `tc.t_mem = ts.t_mem` (PURE_ONCE_REWRITE_TAC o single) >> simp[])

Resume body_extend_case_full[immutable_tail_frame]:
  extend_guard_frame_tac >>
  `eval_operand dst ready = SOME addr /\ op_taint tc dst = {} /\ op_prov Gc dst = NONE` by
    (`eval_operand dst ready = eval_operand dst staged_state /\
      op_taint tc dst = op_taint ts dst /\ op_prov Gc dst = op_prov Gs dst` by
       (match_mp_tac (Q.INST [`st` |-> `after_stage`]
          decoderArraySetupPtrTheory.old_operand_ghost_frame) >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def]) >>
     asm_rewrite_tac[]) >>
  `copy_old_operand after_assert dst` by
    (simp[exprSimCopyTheory.copy_old_operand_def] >> metis_tac[]) >>
  `!region. cenv.ce_imm_alloca = SOME region ==>
       copy_old_operand after_assert region /\ eval_operand region ready = SOME 0w /\
       op_taint tc region = {} /\ op_prov Gc region = NONE` by
    (qx_gen_tac `region` >> strip_tac >>
     qpat_assum `!r. cenv.ce_imm_alloca = SOME r ==> eval_operand r staged_state = SOME _ /\ _`
       (qspec_then `region` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     `eval_operand region ready = eval_operand region staged_state /\
      op_taint tc region = op_taint ts region /\ op_prov Gc region = op_prov Gs region` by
       (match_mp_tac (Q.INST [`st` |-> `after_stage`]
          decoderArraySetupPtrTheory.old_operand_ghost_frame) >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
        simp[GSYM exprSimCopyTheory.copy_old_operand_def]) >>
     asm_rewrite_tac[] >> simp[exprSimCopyTheory.copy_old_operand_def] >>
     metis_tac[exprSimCopyTheory.copy_old_operand_def]) >>
  `!q. mem_agree_outside tc.t_mem ready.vs_memory q ==>
      val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n addr) q` by
    asm_rewrite_tac[] >>
  `ready.vs_alloca_next <= w2n ready.vs_initial_fmp` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped`
       (mp_tac o MATCH_MP stmt_state_rel_fmp_room) >>
     qpat_assum `ctx_has_dalloca ctx` mp_tac >>
     map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`ready.vs_alloca_next = staged_state.vs_alloca_next`,
        `staged_state.vs_alloca_next = unwrapped.vs_alloca_next`,
        `ready.vs_initial_fmp = staged_state.vs_initial_fmp`,
        `staged_state.vs_initial_fmp = unwrapped.vs_initial_fmp`] >>
     POP_ASSUM_LIST kall_tac >> simp[fmp_room_def] >> decide_tac) >>
  `w2n addr+32+(LENGTH xs+LENGTH ys)*type_memory_size dtv <= lo` by
    (`(LENGTH xs+LENGTH ys)*type_memory_size dtv <= cap*type_memory_size dtv` by
       simp[arithmeticTheory.LE_MULT_RCANCEL] >>
     qpat_assum `root_off+k+type_memory_size (ArrayTV dtv (Dynamic cap)) <= lo` mp_tac >>
     qpat_assum `(LENGTH xs+LENGTH ys)*type_memory_size dtv <= cap*type_memory_size dtv` mp_tac >>
     qpat_assum `w2n addr = root_off+k` (PURE_ONCE_REWRITE_TAC o single) >>
     POP_ASSUM_LIST kall_tac >> PURE_REWRITE_TAC[type_memory_size_def] >> decide_tac) >>
  `cap < dimword (:256)` by
    (qpat_assum `SUC cap < dimword (:256)` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `EVERY (val_wf dtv) ys` by simp[EVERY_EL] >>
  suspend "immutable_tail_compiler"
QED

Resume body_extend_case_full[immutable_tail_compiler]:
  `elem_size_in_location cenv LocCode elem = type_memory_size dtv` by
    simp[elem_size_in_location_def,is_slot_addressed_def] >>
  qpat_assum `emit_op ADD [dst;Lit (n2w (word_scale LocCode))] after_src_data = _`
    (assume_tac o SIMP_RULE (srw_ss()) [word_scale_def]) >>
  qpat_assum `elem_size_in_location cenv LocCode elem = type_memory_size dtv` (fn size =>
    qpat_assum `emit_op MUL [Var old_len;Lit (n2w (elem_size_in_location cenv LocCode elem))]
      after_dst_data = _` (assume_tac o PURE_REWRITE_RULE [size])) >>
  `?count_op after_count copy_exit. emit_op MUL [Var new_len;Lit (n2w (type_memory_size dtv DIV 32))]
        after_dst_start = (count_op,after_count) /\
      compile_word_copy_loop_base src_data dst_start count_op LocMemory LocCode
        T cenv.ce_imm_alloca after_count = (copy_exit,after_copy)` by
    (qpat_assum `(case LocCode of _ => _ | _ => _ | _ => _ | _ => _ | _ => _) after_dst_start = _` mp_tac >>
     qpat_assum `elem_size_in_location cenv LocCode elem = type_memory_size dtv` (fn size =>
       qpat_assum `cenv.ce_is_ctor` (fn ctor => simp[NoAsms,size,ctor,comp_bind_def,comp_ignore_bind_def,comp_return_def])) >>
     pairarg_tac >> simp[] >> strip_tac >> pairarg_tac >>
     qpat_assum `compile_word_copy_loop_base _ _ _ _ _ _ _ _ = (_,last_cs)` (fn copy =>
       qpat_assum `(\(_,s). ((),s)) (compile_word_copy_loop_base _ _ _ _ _ _ _ _) = _`
         (mp_tac o PURE_REWRITE_RULE [copy]) >>
       simp[NoAsms,copy])) >>
  `compile_ptr_store T cenv.ce_imm_alloca LocCode dst (Var sum_len) after_copy = ((),after_store)` by
    (qpat_assum `compile_ptr_store _ _ LocCode dst (Var sum_len) after_copy = _` mp_tac >>
     qpat_assum `cenv.ce_is_ctor` (fn th => simp[NoAsms,th])) >>
  suspend "immutable_tail_cuts"
QED

Resume body_extend_case_full[immutable_tail_cuts]:
  `ci_mono after_assert after_src_data /\ ci_mono after_src_data after_dst_data /\
   ci_mono after_dst_data after_mul /\ ci_mono after_mul after_dst_start /\
   ci_mono after_dst_start after_count /\ ci_mono after_count after_copy /\
   ci_mono after_copy after_store /\ ci_mono after_store sb` by
    (rpt conj_tac
     >- extend_compiler_mono_tac `emit_op ADD _ after_assert = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op ADD _ after_src_data = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op MUL _ after_dst_data = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op ADD _ after_mul = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `emit_op MUL _ after_dst_start = _` ci_mono_emit_op
     >- extend_compiler_mono_tac `compile_word_copy_loop_base _ _ _ _ _ _ _ after_count = _`
          ci_mono_word_copy
     >- extend_compiler_mono_tac `compile_ptr_store T _ _ _ _ after_copy = _` ci_mono_compile_ptr_store >>
     extend_compiler_mono_tac `emit_void SETFMP _ after_store = _` ci_mono_emit_void) >>
  `ci_mono sr after_src_data /\ ci_mono after_src_data after_dst_start /\
   ci_mono after_count sb` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`ci_mono sr after_unwrap`,`ci_mono after_unwrap after_stage`,
        `ci_mono after_stage after_assert`,`ci_mono after_assert after_src_data`,
        `ci_mono after_src_data after_dst_data`,`ci_mono after_dst_data after_mul`,
        `ci_mono after_mul after_dst_start`,`ci_mono after_count after_copy`,
        `ci_mono after_copy after_store`,`ci_mono after_store sb`] >>
     POP_ASSUM_LIST kall_tac >> metis_tac[ci_mono_trans]) >>
  `fn_has_code after_src_data after_dst_start func /\ fn_has_code after_dst_start after_count func /\
   fn_has_code after_count after_copy func` by
    (conj_tac
     >- (qspecl_then [`sr`,`after_src_data`,`after_dst_start`,`sb`,`func`] mp_tac fn_has_code_mid >>
         map_every (fn fact => qpat_assum fact (mp_tac o cj 1 o REWRITE_RULE [ci_mono_def]))
           [`ci_mono sr after_src_data`,`ci_mono after_src_data after_dst_start`,
            `ci_mono after_dst_start after_count`,`ci_mono after_count sb`] >>
         simp[] >> metis_tac[cs_extends_trans]) >>
     qspecl_then [`after_dst_start`,`after_count`,`after_copy`,`func`] mp_tac fn_has_code_split >>
     map_every (fn fact => qpat_assum fact (mp_tac o cj 1 o REWRITE_RULE [ci_mono_def]))
       [`ci_mono after_dst_start after_count`,`ci_mono after_count after_copy`] >>
     simp[]) >>
  suspend "immutable_tail_execute"
QED

Triviality extend_immutable_transfer_fields:
  !n off s.
    ((immutable_transfers T T a b n off s) with
      <|vs_memory := s.vs_memory; vs_immutables := s.vs_immutables|>) = s
Proof
  Induct >> simp[immutableCopyExecutionTheory.immutable_transfers_def] >>
  rpt gen_tac >> first_x_assum (qspecl_then [`off+32`,`immutable_word_transfer T T a b off s`] mp_tac) >>
  disch_then
    (mp_tac o Q.AP_TERM `\st:venom_state. st with
      <|vs_memory := s.vs_memory; vs_immutables := s.vs_immutables|>`) >>
  simp_tac (srw_ss()) [LET_THM, venom_state_fupdfupds, venom_state_fupdcanon,
    venom_state_fupdselfid, immutableCopyExecutionTheory.immutable_word_transfer_def,
    venomExecSemanticsTheory.istore_def, mstore_def]
QED

Triviality extend_immutable_write_memory:
  at+32 <= b /\ b+32*n <= at+span /\ at+span < dimword (:256) ==>
  typed_copy_frame at span s.vs_memory
    (istore at w (immutable_transfers T T a (n2w b) n 0 s)).vs_memory
Proof
  strip_tac >>
  simp[typed_copy_frame_def,venomExecSemanticsTheory.istore_def] >> conj_tac
  >- (qx_genl_tac [`q`,`len`] >> strip_tac >>
      `q+len <= at \/ at+32 <= q` by decide_tac >>
      simp[mstore_mem_bytes_at_disjoint] >>
      irule immutableDeployAssignTransferTheory.immutable_transfers_memory_frame >> decide_tac) >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  qexists_tac `LENGTH (immutable_transfers T T a (n2w b) n 0 s).vs_memory` >>
  simp[immutableBytestringFootprintTheory.immutable_transfers_memory_nondecreasing,
       venomMemPropsTheory.mstore_memory_nondecreasing]
QED

Resume body_extend_case_full[immutable_tail_execute]:
  `lookup_var old_len ready = SOME (n2w (LENGTH xs)) /\
    lookup_var new_len ready = SOME (n2w (LENGTH ys)) /\
    lookup_var sum_len ready = SOME (n2w (LENGTH xs+LENGTH ys))` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`lookup_var old_len checked = _`, `lookup_var new_len checked = _`,
        `lookup_var sum_len checked = _`] >>
     simp[NoAsms,Abbr `ready`,lookup_var_def]) >>
  mp_tac (Q.INST [`sa` |-> `after_assert`, `sp` |-> `after_src_data`,
    `sq` |-> `after_dst_data`, `sr` |-> `after_mul`, `su` |-> `after_dst_start`,
    `sv` |-> `after_count`, `u` |-> `copy_exit:string`, `sx` |-> `after_store`, `count_op` |-> `count_op`,
    `dest` |-> `dst_start`, `off_op` |-> `off`, `target` |-> `dst`, `scratch` |-> `scratch_var`,
    `imm` |-> `cenv.ce_imm_alloca`, `s` |-> `ready`, `G` |-> `Gc`, `tn` |-> `tc`,
    `old` |-> `unwrapped.vs_fmp`, `dw` |-> `addr`, `stride` |-> `type_memory_size dtv`,
    `tv` |-> `dtv`, `source_cap` |-> `n:num`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    extend_execute_code_tail) >>
  impl_tac >-
    (asm_rewrite_tac[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     simp[Abbr `ready`,op_prov_def,lookup_var_def]) >>
  disch_then (qx_choosel_then [`finished`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "immutable_tail_post"
QED

Resume body_extend_case_full[immutable_tail_post]:
  `p = ImmutablePlace place_src place_id path` by simp[Abbr `p`] >>
  qpat_x_assum `p = ImmutablePlace place_src place_id path` SUBST_ALL_TAC >>
  Cases_on `write_place cx (ImmutablePlace place_src place_id path)
    (ArrayV (DynArrayV (xs ++ ys))) rhs_state` >>
  rename1 `write_place _ _ _ _ = (res,ff)` >>
  `stmt_res_ok lctx res` by
    (qpat_assum `gas_admissible (extend_array_place _ _ _) _ _`
       (qspecl_then [`[]`,`res`,`ff`] mp_tac o REWRITE_RULE [gas_admissible_def]) >>
     simp[]) >>
  `res = INL ()` by
    drule_all_then (ACCEPT_TAC o cj 1) bodyImmutableAugAssignStoreTheory.immutable_augassign_path_write_source >>
  qpat_x_assum `res = INL ()` SUBST_ALL_TAC >>
  `!tail. extend_array_place cx (ImmutablePlace place_src place_id path) (ArrayV (DynArrayV ys))
     (rhs_state with gas_obs := tail) = (INL (),ff with gas_obs := tail)` by
    (gen_tac >> qpat_assum `!tail. extend_array_place _ _ _ _ = _`
       (qspec_then `tail` (fn th => PURE_REWRITE_TAC[th])) >>
     simp[] >>
     qpat_assum `write_place _ _ _ rhs_state = (INL (),ff)`
       (qspec_then `tail` ACCEPT_TAC o MATCH_MP
        bodyImmutableAugAssignExecTheory.immutable_write_place_gas_obs)) >>
  `ff.storage_trace = rhs_state.storage_trace /\ ff.scopes = rhs_state.scopes /\ ff.gas_obs = [] /\
    ff.accounts = rhs_state.accounts /\ ff.tStorage = rhs_state.tStorage` by
    (qpat_assum `write_place _ _ _ rhs_state = (INL (),ff)`
       (strip_assume_tac o MATCH_MP vyperPlaceFramesTheory.write_immutable_place_frame) >>
     simp[]) >>
  `value_has_type (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys)))` by
    (`EVERY (value_has_type dtv) ys` by simp[EVERY_EL] >>
     qpat_assum `value_has_type (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))`
       (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss())
         [Once value_has_type_def,all_have_type_EVERY]) >>
     simp[Once value_has_type_def,all_have_type_EVERY,EVERY_APPEND]) >>
  `!dead_set. gas_origin_ptr_path F (dead_set,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (OK finished,Gf,tf)` by
    (qx_gen_tac `dead_set` >> irule gas_origin_ptr_path_trans >>
     qexistsl_tac [`Gc`,`ready`,`tc`] >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gf`,`ff`,`INL ()`,`finished`,`tf`] >> simp[] >>
  qx_gen_tac `hh` >> strip_tac >>
  `valid_horizon cx st0 hh rhs_state.storage_trace` by simp[] >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `hh` (map_every assume_tac o CONJUNCTS o C MATCH_MP horizon))) >>
  `gas_origin_ptr_path F (DF hh,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (gu,Gg,tg) [] (OK finished,Gf,tf)` by
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gs`,`staged_state`,`ts`] >>
     conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  suspend "immutable_post_physical"
QED

Resume body_extend_case_full[immutable_post_physical]:
  qabbrev_tac `copy_at = w2n addr + 32 + LENGTH (xs:value list) * type_memory_size dtv` >>
  qabbrev_tac `word_count = LENGTH (ys:value list) * (type_memory_size dtv DIV 32)` >>
  qabbrev_tac `copied = immutable_transfers T T (n2w (w2n unwrapped.vs_fmp + 32))
    (n2w copy_at) word_count 0 ready` >>
  qabbrev_tac `len_word = n2w (LENGTH (xs:value list) + LENGTH (ys:value list)) : bytes32` >>
  `finished.vs_memory = (istore (w2n addr) len_word copied).vs_memory` by
    (qpat_assum `store_copy_normalize ready (finished with vs_fmp := ready.vs_fmp) = _`
       (mp_tac o Q.AP_TERM `\s. s.vs_memory`) >>
     simp[NoAsms,stmtSimStoreCopyTheory.store_copy_normalize_def]) >>
  `(copied with <|vs_memory := ready.vs_memory; vs_immutables := ready.vs_immutables|>) = ready` by
    simp[Abbr `copied`,extend_immutable_transfer_fields] >>
  `(finished with <|vs_vars := unwrapped.vs_vars; vs_memory := unwrapped.vs_memory;
                     vs_immutables := unwrapped.vs_immutables; vs_prev_bb := unwrapped.vs_prev_bb;
                     vs_current_bb := unwrapped.vs_current_bb;
                     vs_inst_idx := unwrapped.vs_inst_idx|>) = unwrapped` by
    (qpat_assum `store_copy_normalize ready (finished with vs_fmp := ready.vs_fmp) = _` mp_tac >>
     qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state ready`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `(copied with <|vs_memory := _; vs_immutables := _|>) = ready` mp_tac >>
     qpat_assum `finished.vs_fmp = unwrapped.vs_fmp` (fn th => simp_tac (srw_ss())
       [th,stmtSimStoreCopyTheory.store_copy_normalize_def,venomExecSemanticsTheory.istore_def,mstore_def,
        venom_state_component_equality,LET_THM]) >>
     POP_ASSUM_LIST kall_tac >> rpt strip_tac >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> metis_tac[]) >>
  `finished.vs_allocas = unwrapped.vs_allocas /\ finished.vs_alloca_next = unwrapped.vs_alloca_next` by
    (qpat_assum `(_ with <|vs_vars := _; vs_memory := _; vs_immutables := _;
        vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|>) = unwrapped` mp_tac >>
     simp[NoAsms,venom_state_component_equality]) >>
  suspend "immutable_post_memory"
QED

Resume body_extend_case_full[immutable_post_memory]:
  qabbrev_tac `array_span = type_memory_size (ArrayTV dtv (Dynamic cap))` >>
  `type_memory_size dtv MOD 32 = 0` by simp[exprSimAggregateLayoutTheory.type_memory_size_aligned] >>
  `32 * (type_memory_size dtv DIV 32) = type_memory_size dtv` by
    (mp_tac (Q.SPEC `32` arithmeticTheory.DIVISION) >> simp[] >>
     disch_then (qspec_then `type_memory_size dtv` mp_tac) >> simp[arithmeticTheory.MULT_COMM]) >>
  `32 * word_count = LENGTH ys * (32 * (type_memory_size dtv DIV 32))` by
    simp[Abbr `word_count`] >>
  `copy_at + 32*word_count = w2n addr+32+(LENGTH xs+LENGTH ys)*type_memory_size dtv` by
    (qunabbrev_tac `copy_at` >>
     map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
       [`32 * word_count = _`, `32 * (type_memory_size dtv DIV 32) = _`] >>
     PURE_REWRITE_TAC[arithmeticTheory.RIGHT_ADD_DISTRIB,arithmeticTheory.ADD_ASSOC] >> REFL_TAC) >>
  `32 + (LENGTH xs+LENGTH ys)*type_memory_size dtv <= array_span` by
    (qunabbrev_tac `array_span` >>
     PURE_REWRITE_TAC[type_memory_size_def,arithmeticTheory.LE_ADD_LCANCEL,
       arithmeticTheory.LE_MULT_RCANCEL] >> simp[]) >>
  `w2n unwrapped.vs_fmp < dimword (:256)` by simp[wordsTheory.w2n_lt] >>
  `w2n addr + array_span < dimword (:256)` by
    (qpat_assum `root_off+k+array_span <= lo` mp_tac >>
     qpat_assum `w2n addr = root_off+k` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n ready.vs_initial_fmp <= w2n unwrapped.vs_fmp` mp_tac >>
     qpat_assum `ready.vs_alloca_next <= w2n ready.vs_initial_fmp` mp_tac >>
     qpat_assum `lo <= ready.vs_alloca_next` mp_tac >>
     qpat_assum `w2n unwrapped.vs_fmp < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `typed_copy_frame (w2n addr) array_span ready.vs_memory finished.vs_memory` by
    (qpat_assum `finished.vs_memory = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qunabbrev_tac `copied` >> match_mp_tac extend_immutable_write_memory >>
     conj_tac >- (simp[Abbr `copy_at`]) >>
     qpat_assum `copy_at + 32*word_count = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[GSYM arithmeticTheory.ADD_ASSOC]) >>
  suspend "immutable_post_frame"
QED

Resume body_extend_case_full[immutable_post_frame]:
  `unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp` by
    (qpat_assum `staged_state.vs_alloca_next = unwrapped.vs_alloca_next`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `ready.vs_alloca_next = staged_state.vs_alloca_next`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `ready.vs_alloca_next <= w2n ready.vs_initial_fmp` mp_tac >>
     qpat_assum `w2n ready.vs_initial_fmp <= w2n unwrapped.vs_fmp` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `typed_copy_frame (w2n unwrapped.vs_fmp) (32 + LENGTH ys * type_memory_size dtv)
     unwrapped.vs_memory ready.vs_memory` by
    (qpat_assum `ready.vs_memory = staged_state.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 3 o REWRITE_RULE [typed_copy_state_frame_def]) >> simp[NoAsms]) >>
  `LENGTH unwrapped.vs_memory <= LENGTH finished.vs_memory` by
    (qpat_assum `typed_copy_frame (w2n unwrapped.vs_fmp) _ _ _`
       (mp_tac o cj 2 o REWRITE_RULE [typed_copy_frame_def]) >>
     qpat_assum `typed_copy_frame (w2n addr) _ _ _`
       (mp_tac o cj 2 o REWRITE_RULE [typed_copy_frame_def]) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!b n. b+n <= unwrapped.vs_alloca_next /\
         loweringStateRelDefs$regions_disjoint b n (root_off+k) array_span ==>
     mem_bytes_at b n finished.vs_memory = mem_bytes_at b n unwrapped.vs_memory` by
    (qx_genl_tac [`slice`,`width`] >>
     PURE_REWRITE_TAC[loweringStateRelDefsTheory.regions_disjoint_def] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     `mem_bytes_at slice width finished.vs_memory = mem_bytes_at slice width ready.vs_memory` by
       (qpat_assum `typed_copy_frame (w2n addr) _ _ _`
          (qspecl_then [`slice`,`width`] MATCH_MP_TAC o cj 1 o REWRITE_RULE [typed_copy_frame_def]) >>
        simp[]) >>
     `mem_bytes_at slice width ready.vs_memory = mem_bytes_at slice width unwrapped.vs_memory` by
       (qpat_assum `typed_copy_frame (w2n unwrapped.vs_fmp) _ _ _`
          (qspecl_then [`slice`,`width`] MATCH_MP_TAC o cj 1 o REWRITE_RULE [typed_copy_frame_def]) >>
        DISJ1_TAC >> irule arithmeticTheory.LESS_EQ_TRANS >>
        qexists_tac `unwrapped.vs_alloca_next` >> simp[]) >>
     simp[]) >>
  `!i. i < unwrapped.vs_alloca_next /\ ~(root_off+k <= i /\ i < root_off+k+array_span) /\
       i IN tf.t_mem ==> i IN tu.t_mem` by
    (qx_gen_tac `byte_pos` >> strip_tac >>
     `byte_pos IN ts.t_mem <=> byte_pos IN tu.t_mem` by
       (qpat_assum `!i. ~(w2n unwrapped.vs_fmp <= i /\ i < w2n staged_state.vs_fmp) ==> _`
          (qspec_then `byte_pos` MATCH_MP_TAC) >>
        qpat_assum `byte_pos < unwrapped.vs_alloca_next` mp_tac >>
        qpat_assum `unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp` mp_tac >>
        POP_ASSUM_LIST kall_tac >> decide_tac) >>
     `byte_pos IN tf.t_mem <=> byte_pos IN tc.t_mem` by
       (qpat_assum `!i. ~(w2n addr <= i /\ i < w2n addr+32+_) ==> (i IN tf.t_mem <=> _)`
          (qspec_then `byte_pos` MATCH_MP_TAC) >>
        qpat_assum `w2n addr = root_off+k` (PURE_REWRITE_TAC o single) >>
        qpat_assum `~(root_off+k <= byte_pos /\ _)` mp_tac >>
        qpat_assum `32 + (LENGTH xs+LENGTH ys)*type_memory_size dtv <= array_span` mp_tac >>
        POP_ASSUM_LIST kall_tac >> decide_tac) >>
     qpat_assum `byte_pos IN ts.t_mem <=> byte_pos IN tu.t_mem` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `tc.t_mem = ts.t_mem` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `byte_pos IN tf.t_mem <=> byte_pos IN tc.t_mem` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  extend_tail_old_vars_tac >>
  suspend "immutable_post_relation"
QED

Resume body_extend_case_full[immutable_post_relation]:
  extend_compiler_frame_tac >>
  `!x. not_fresh_at sp x ==> not_fresh_at after_unwrap x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `(!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==>
      not_fresh_at after_unwrap x) /\
    (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==>
      not_fresh_at after_unwrap x)` by
    (conj_tac >> qx_genl_tac [`name`,`capacity`] >> strip_tac >>
     `not_fresh_at sp name` by simp[] >> simp[]) >>
  `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped` by
    (qpat_assum `expr_post hh ctx func cenv cx e mid sp after_unwrap target_state rhs_state _ _ unwrapped`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [expr_post_def])) >>
  `dead_lo_ok hh (DF hh) lo cenv cx` by
    (qpat_assum `!h. dead_lo_ok h (DF h) lo cenv cx` (qspec_then `hh` ACCEPT_TAC)) >>
  `tf.t_stor = tu.t_stor /\ tf.t_trans = tu.t_trans` by simp[] >>
  qunabbrev_tac `array_span` >>
  mp_tac (Q.INST [`H` |-> `hh:(bool # 256 word # type_value) list # num list`,
    `D` |-> `DF (hh:(bool # 256 word # type_value) list # num list)`,
    `ee` |-> `rhs_state`,`s` |-> `unwrapped`,`sa` |-> `after_unwrap`,`G` |-> `Gu`,
    `tn` |-> `tu`,`t` |-> `finished`,`Gf` |-> `Gf`,`tf` |-> `tf`,`ff` |-> `ff`,
    `v` |-> `ArrayV (DynArrayV (xs ++ ys))`, `ptv` |-> `ArrayTV dtv (Dynamic cap)`,
    `off` |-> `root_off`, `k` |-> `k`, `ty` |-> `root_ty`, `owner` |-> `place_src`,
    `id` |-> `place_id`, `mods` |-> `cenv.ce_modules`] body_extend_immutable_place_store_post) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qpat_assum `w2n addr = root_off+k` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "immutable_post_finish"
QED

Resume body_extend_case_full[immutable_post_finish]:
  BETA_TAC >>
  extend_target_horizon_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?owner id path sites tags. _) /\ _`
    (qspec_then `hh` (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []))) >>
  `gas_origin_ptr_path F (DF hh,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (s0,G0,tn0) target_marks (OK target_state,Gm,tm)` by simp[] >>
  extend_variable_frame_tac >>
  extend_path_frame_tac >>
  `storage_well_formed_on cx rhs_state (FST hh)` by
    (qpat_assum `!h. valid_horizon cx st0 h rhs_state.storage_trace ==>
       stmt_state_rel h ctx func cenv cx rhs_state gu /\ _`
       (qspec_then `hh` (drule_then (ACCEPT_TAC o cj 2)))) >>
  `storage_well_formed_on cx ff (FST hh)` by
    (qpat_assum `ff.accounts = rhs_state.accounts` (fn accounts =>
       qpat_assum `ff.tStorage = rhs_state.tStorage` (fn transient =>
         qpat_assum `storage_well_formed_on cx rhs_state (FST hh)`
           (ACCEPT_TAC o MATCH_MP
             (iffRL (MATCH_MP storage_well_formed_on_backends (CONJ accounts transient))))))) >>
  `ff with gas_obs := [] = ff` by simp[evaluation_state_component_equality] >>
  qpat_assum `ff with gas_obs := [] = ff` (fn th => PURE_ONCE_REWRITE_TAC[th]) >>
  simp[stmt_lands_def, cenv_top_ext_def, evaluation_state_component_equality] >>
  suspend "immutable_post_scopes"
QED

Resume body_extend_case_full[immutable_post_scopes]:
  qpat_assum `imm_target_post hh ctx func cenv cx es sa sp s0 mid _ _ _ _ r target_state`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [imm_target_post_def]) >>
  `MAP FDOM mid.scopes = MAP FDOM es.scopes` by
    (qpat_assum `locals_kept cenv es mid s0 target_state` mp_tac >>
     simp[NoAsms,locals_kept_def,EQ_SYM_EQ]) >>
  `MAP FDOM rhs_state.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `eval_expr cx e (mid with gas_obs := _) = (INL tv,rhs_state)`
       (mp_tac o MATCH_MP eval_expr_preserves_scopes_dom) >>
     simp[NoAsms,EQ_SYM_EQ]) >>
  `MAP FDOM ff.scopes = MAP FDOM es.scopes` by simp[] >>
  extend_return_buffer_tac >>
  `stmt_state_rel hh ctx func cenv cx es s0` by
    (qpat_assum `!h. valid_horizon cx st0 h es.storage_trace ==> stmt_state_rel h _ _ _ _ _ s0 /\ _`
       (qspec_then `hh` (drule_then (ACCEPT_TAC o cj 1)))) >>
  `alloca_frame cenv es sa s0 cenv mid target_state` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qexistsl_tac [`hh`,`ctx`,`cx`,`func`] >> first_assum ACCEPT_TAC) >>
  `!aid off sz i.
     FLOOKUP unwrapped.vs_allocas aid = SOME (off,sz) /\ aid < after_unwrap.cs_next_id /\
     (!n b len. local_region cenv rhs_state.scopes unwrapped n b len ==>
       off+sz <= b \/ b+len <= off) /\
     off <= i /\ i < off+sz /\ i IN tf.t_mem ==> i IN tu.t_mem` by
    (qx_genl_tac [`alloc_id`,`area`,`width`,`byte_pos`] >> strip_tac >>
     qpat_assum `!aid b n i. FLOOKUP unwrapped.vs_allocas aid = SOME (b,n) /\ _ ==> i IN tu.t_mem`
       (qspecl_then [`alloc_id`,`area`,`width`,`byte_pos`] MATCH_MP_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `lo <= unwrapped.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF hh) lo d cenv cx rhs_state Gu tu unwrapped`
       (ACCEPT_TAC o cj 8 o REWRITE_RULE [ghost_inv_at_def])) >>
  `ctor_immutable_kept lo [WriteAcc (StateRef (place_src,place_id))] cenv cx unwrapped tu finished tf` by
    (MATCH_MP_TAC (Q.INST [`exps` |-> `exps`,`ctx` |-> `ctx`,`env` |-> `env`,`ee` |-> `rhs_state`,
       `mods` |-> `cenv.ce_modules`,`off` |-> `root_off`,`k` |-> `k`,`ptv` |-> `ArrayTV dtv (Dynamic cap)`,
       `ty` |-> `root_ty`,`itv` |-> `itv`,`path` |-> `path`]
       extend_immutable_write_kept) >> asm_rewrite_tac[]) >>
  `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Extend t e]) cenv cx s0 tn0 finished tf` by
    (MATCH_MP_TAC (Q.INST [`v` |-> `target_state`,`tv` |-> `tm`,`u` |-> `u`,`tu` |-> `trhs`,
       `z` |-> `unwrapped`,`tz` |-> `tu`,`writes` |-> `[WriteAcc (StateRef (place_src,place_id))]`]
       extend_ctor_immutable_kept) >> simp[var_access_11,var_ref_11] >>
     qpat_assum `tg.t_mem = trhs.t_mem` (fn eq =>
       qpat_assum `!i. i < lo /\ i IN tu.t_mem ==> i IN tg.t_mem`
         (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  asm_rewrite_tac[] >> extend_alloca_frame_tac ALL_TAC
QED

Resume body_extend_case_full[storage_tail_frame]:
  extend_guard_frame_tac >>
  `copy_old_operand after_assert dst /\ eval_operand dst ready = SOME slot /\ op_taint tc dst = {}` by
    (`copy_old_operand after_stage dst` by simp[exprSimCopyTheory.copy_old_operand_def] >>
     `staged_state.vs_labels = ready.vs_labels` by
       (qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state ready`
          (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
        simp[NoAsms,venom_state_component_equality]) >>
     qpat_assum `!x. not_fresh_at after_stage x ==> lookup_var x ready = _ /\ _` mp_tac >>
     qpat_assum `!x. not_fresh_at after_stage x ==> not_fresh_at after_assert x` mp_tac >>
     qpat_assum `staged_state.vs_labels = ready.vs_labels` mp_tac >>
     qpat_assum `eval_operand dst staged_state = SOME slot` mp_tac >>
     qpat_assum `op_taint ts dst = {}` mp_tac >>
     qpat_assum `copy_old_operand after_stage dst` mp_tac >>
     POP_ASSUM_LIST kall_tac >> Cases_on `dst` >>
     simp[exprSimCopyTheory.copy_old_operand_def,eval_operand_def,op_taint_def] >> metis_tac[]) >>
  `decode_value (if tr then contract_transient ready else contract_storage ready)
     (w2n slot) (ArrayTV dtv (Dynamic cap)) = SOME (ArrayV (DynArrayV xs))` by
    (`(if tr then contract_transient ready else contract_storage ready) =
       (if tr then contract_transient staged_state else contract_storage staged_state)` by
       (Cases_on `tr` >> PURE_REWRITE_TAC[contract_storage_def,contract_transient_def] >>
        map_every (fn fact => qpat_assum fact (PURE_ONCE_REWRITE_TAC o single))
          [`ready.vs_call_ctx = staged_state.vs_call_ctx`,
           `ready.vs_accounts = staged_state.vs_accounts`,
           `ready.vs_transient = staged_state.vs_transient`] >>
        simp[NoAsms]) >>
     pop_assum (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  `ready.vs_call_ctx.cc_static = cx.txn.is_static` by
    (qpat_assum `ready.vs_call_ctx = staged_state.vs_call_ctx` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `staged_state.vs_call_ctx = unwrapped.vs_call_ctx` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped`
       (mp_tac o MATCH_MP state_rel_call_ctx_rel o cj 1 o REWRITE_RULE [stmt_state_rel_def]) >>
     simp[NoAsms,call_ctx_rel_def]) >>
  `~ready.vs_halted /\ ready.vs_current_bb = after_assert.cs_current_bb /\
   ready.vs_inst_idx = LENGTH after_assert.cs_current_insts /\
   lookup_var old_len ready = SOME (n2w (LENGTH xs)) /\
   lookup_var new_len ready = SOME (n2w (LENGTH ys)) /\
   lookup_var sum_len ready = SOME (n2w (LENGTH xs + LENGTH ys))` by
    (`!v. lookup_var v ready = lookup_var v checked` by simp[Abbr `ready`,lookup_var_def] >>
     simp[Abbr `ready`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `not_fresh_at after_assert scratch_var` by
    (first_assum irule >> first_assum ACCEPT_TAC) >>
  `op_prov Gc (Var new_len) = NONE` by simp[op_prov_def] >>
  `EVERY (value_has_type dtv) ys` by simp[EVERY_EL] >>
  mp_tac (Q.INST [`sa` |-> `after_assert`, `sp` |-> `after_src_data`,
    `sq` |-> `after_dst_data`, `sr` |-> `after_mul`, `su` |-> `after_dst_start`,
    `sx` |-> `after_store`, `s` |-> `ready`, `G` |-> `Gc`, `tn` |-> `tc`,
    `target` |-> `dst`, `dest` |-> `dst_start`, `off_op` |-> `off`, `scratch` |-> `scratch_var`,
    `dw` |-> `slot`, `old` |-> `unwrapped.vs_fmp`, `tv` |-> `dtv`,
    `tenv` |-> `get_tenv cx`, `source_cap` |-> `n`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] extend_execute_slots_tail) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `cx.txn.is_static` >>
  qpat_assum `ready.vs_call_ctx.cc_static = cx.txn.is_static`
    (PURE_ONCE_REWRITE_TAC o single) >> asm_simp_tac bool_ss []
  >- suspend "storage_tail_static" >>
  disch_then (qx_choosel_then [`finished`,`Gf`,`tf`,`ks`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "storage_tail_post"
QED


Resume body_extend_case_full[storage_tail_post]:
  qabbrev_tac `len_word = n2w (LENGTH xs+LENGTH ys):bytes32` >>
  qabbrev_tac `offset = 1+LENGTH xs*type_slot_size dtv` >>
  qabbrev_tac `dst_base = w2n (slot:bytes32)+offset` >>
  qabbrev_tac `src_base = w2n unwrapped.vs_fmp+32` >>
  qabbrev_tac `source_bank = update_storage slot len_word
    (FST (FOLDL (\(q,k) ws. (apply_writes k ws q,k+n2w (type_slot_size dtv)))
      (bank,n2w dst_base) payload))` >>
  qabbrev_tac `ff = set_storage cx rhs_state tr source_bank` >>
  `slot+n2w offset = n2w dst_base` by
    (simp_tac bool_ss [Abbr `dst_base`] >>
     PURE_ONCE_REWRITE_TAC[GSYM (Q.SPECL [`w2n (slot:bytes32)`,`offset:num`] wordsTheory.word_add_n2w)] >>
     simp[NoAsms,wordsTheory.n2w_w2n]) >>
  `!tail. extend_array_place cx (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))
    (ArrayV (DynArrayV ys)) (rhs_state with gas_obs := tail) =
    (INL (),ff with gas_obs := tail)` by
    (qx_gen_tac `tail` >>
     qpat_assum `!tail. extend_array_place cx (StoragePlace tr slot _) _ _ = _`
       (qspec_then `tail` (PURE_ONCE_REWRITE_TAC o single)) >>
     qpat_assum `LENGTH xs + LENGTH ys <= cap` (fn fits =>
       qpat_assum `~cx.txn.is_static` (fn dynamic =>
         simp_tac bool_ss [GSYM arithmeticTheory.NOT_LESS |> (fn th => PURE_REWRITE_RULE [th] fits),dynamic])) >>
     qpat_assum `slot+n2w offset = n2w dst_base`
       (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac bool_ss [Abbr `ff`,Abbr `source_bank`,Abbr `len_word`] >>
     Cases_on `tr` >> simp[NoAsms,set_storage_def,evaluation_state_component_equality]) >>
  `ff.storage_trace = rhs_state.storage_trace /\ ff.scopes = rhs_state.scopes /\ ff.gas_obs = []` by
    (Cases_on `tr` >> simp[Abbr `ff`,set_storage_def]) >>
  `!dead_set. gas_origin_ptr_path F (dead_set,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (OK finished,Gf,tf)` by
    (qx_gen_tac `dead_set` >> irule gas_origin_ptr_path_trans >>
     qexistsl_tac [`Gc`,`ready`,`tc`] >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gf`,`ff`,`INL ()`,`finished`,`tf`] >> simp[] >>
  qx_gen_tac `hh` >> strip_tac >>
  `valid_horizon cx st0 hh rhs_state.storage_trace` by simp[] >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `hh` (map_every assume_tac o CONJUNCTS o C MATCH_MP horizon))) >>
  `gas_origin_ptr_path F (DF hh,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (gu,Gg,tg) [] (OK finished,Gf,tf)` by
    (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gs`,`staged_state`,`ts`] >>
     conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  suspend "storage_post_horizon"
QED

Resume body_extend_case_full[storage_post_horizon]:
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!h. valid_horizon _ _ h rhs_state.storage_trace ==> storage_place_observed h _`
      (assume_tac o C MATCH_MP horizon)) >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [valid_horizon_def]) >>
  qpat_assum `storage_place_observed hh (StoragePlace tr slot _)` (fn obs =>
    qpat_assum `regions_consistent (FST hh)`
      (qx_choosel_then [`hh_slot`,`hh_type`,`hh_path`,`hh_offset`]
        (map_every assume_tac o CONJUNCTS) o MATCH_MP bodyAppendSlotTailTheory.append_observed_array_bounds o CONJ obs)) >>
  `w2n slot + type_slot_size (ArrayTV dtv (Dynamic cap)) <= dimword (:256)` by
    (PURE_REWRITE_TAC[type_slot_size_def] >> first_assum ACCEPT_TAC) >>
  `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped` by
    (qpat_assum `expr_post hh ctx func cenv cx e mid sp after_unwrap target_state rhs_state _ _ unwrapped`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [expr_post_def])) >>
  `storage_agree (storage_dead hh tr bank) bank low_bank` by
    (qpat_assum `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped`
       (qspec_then `tr` mp_tac o MATCH_MP storage_copy_initial_agree) >>
     simp[Abbr `bank`,Abbr `low_bank`]) >>
  `(if tr then contract_transient ready else contract_storage ready) = low_bank` by
    (Cases_on `tr` >> simp_tac bool_ss [Abbr `low_bank`,contract_storage_def,contract_transient_def] >>
     asm_simp_tac bool_ss []) >>
  `!m. mem_agree_outside tc.t_mem ready.vs_memory m ==>
    elems_in_memory ys src_base dtv m` by
    (qpat_assum `!m. mem_agree_outside tc.t_mem ready.vs_memory m ==> val_in_memory _ _ _ m`
       (mp_tac o REWRITE_RULE [val_in_memory_dynarray]) >>
     simp[NoAsms,Abbr `src_base`]) >>
  suspend "storage_post_copy"
QED

Resume body_extend_case_full[storage_post_copy]:
  qabbrev_tac `low_final = update_storage slot len_word
    (FOLDL (\u j. update_storage (slot+n2w (offset+j)) (mload (src_base+32*j) ready) u)
       low_bank ks)` >>
  `store_copy_normalize ready (finished with vs_fmp := ready.vs_fmp) =
    (if tr then ready with vs_transient := (ready.vs_call_ctx.cc_address =+ low_final) ready.vs_transient
     else ready with vs_accounts :=
       (ready.vs_call_ctx.cc_address =+ (lookup_account ready.vs_call_ctx.cc_address ready.vs_accounts
         with storage := low_final)) ready.vs_accounts)` by
    (irule extend_slots_bank_frame >>
     qexistsl_tac [`slot`,`ks`,`len_word`,`offset`,`\j. mload (src_base+32*j) ready`] >>
     BETA_TAC >>
     conj_tac
     >- (simp_tac bool_ss [Abbr `low_final`] >>
         qpat_assum `(if tr then contract_transient ready else contract_storage ready) = low_bank`
           (SUBST1_TAC o SYM) >> simp_tac bool_ss [COND_RATOR]) >>
     simp_tac bool_ss [Abbr `src_base`,Abbr `offset`,Abbr `len_word`,arithmeticTheory.ADD_ASSOC] >>
     map_every (fn fact => qpat_assum fact SUBST1_TAC)
       [`LENGTH xs = w2n (lookup_storage slot bank)`,`ready.vs_fmp = staged_state.vs_fmp`] >>
     qpat_assum `store_copy_normalize ready (finished with vs_fmp := _) = _`
       (ACCEPT_TAC o PURE_REWRITE_RULE [arithmeticTheory.ADD_ASSOC])) >>
  `(if tr then contract_transient finished else contract_storage finished) = low_final /\
   (if tr then contract_storage finished = contract_storage ready
          else contract_transient finished = contract_transient ready) /\
   finished.vs_call_ctx = ready.vs_call_ctx /\ finished.vs_memory = ready.vs_memory /\
   finished.vs_allocas = ready.vs_allocas /\ finished.vs_alloca_next = ready.vs_alloca_next /\
   finished.vs_immutables = ready.vs_immutables` by
    (qpat_assum `store_copy_normalize ready (finished with vs_fmp := ready.vs_fmp) =
       (if tr then ready with vs_transient := _ else ready with vs_accounts := _)` mp_tac >>
     Cases_on `tr` >> simp[NoAsms,stmtSimStoreCopyTheory.store_copy_normalize_def,venom_state_component_equality,
       contract_storage_def,contract_transient_def,combinTheory.APPLY_UPDATE_THM,
       vfmStateTheory.lookup_account_def]) >>
  `tc.t_stor = tu.t_stor /\ tc.t_trans = tu.t_trans /\ tc.t_imm = tu.t_imm` by simp[] >>
  `unwrapped.vs_call_ctx.cc_address = cx.txn.target` by
    (qpat_assum `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped`
       (mp_tac o MATCH_MP state_rel_call_ctx_rel o cj 1 o REWRITE_RULE [stmt_state_rel_def]) >>
     simp[NoAsms,call_ctx_rel_def]) >>
  `storage_dead hh tr low_bank = storage_dead hh tr bank` by
    (irule storage_agree_storage_dead >> first_assum ACCEPT_TAC) >>
  `(if tr then tc.t_trans else tc.t_stor) SUBSET {(q,b) | storage_dead hh tr bank (w2n q) b}` by
    (qpat_assum `ghost_inv_at (DF hh) lo d cenv cx rhs_state Gu tu unwrapped`
       (mp_tac o cj 4 o REWRITE_RULE [ghost_inv_at_def]) >>
     qpat_assum `storage_dead hh tr low_bank = storage_dead hh tr bank` mp_tac >>
     qpat_assum `!h. dead_lo_ok h (DF h) lo cenv cx` (qspec_then `hh` mp_tac) >>
     qpat_assum `unwrapped.vs_call_ctx.cc_address = cx.txn.target` mp_tac >>
     qpat_assum `tc.t_stor = tu.t_stor` mp_tac >>
     qpat_assum `tc.t_trans = tu.t_trans` mp_tac >>
     Cases_on `tr` >>
     simp_tac (srw_ss()) [stor_taint_ok_at_def,dead_lo_ok_def,Abbr `low_bank`,
       contract_storage_def,contract_transient_def,vfmStateTheory.lookup_account_def] >>
     POP_ASSUM_LIST kall_tac >>
     rpt strip_tac >>
     fs[sourceUnitExecutionTheory.cx_dead_def] >> metis_tac[]) >>
  `0 < type_slot_size dtv` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME _`
       (mp_tac o PURE_ONCE_REWRITE_RULE [evaluate_type_def]) >>
     asm_simp_tac (srw_ss()) [LET_THM,type_slot_size_def]) >>
  mp_tac (Q.INST [`H` |-> `hh`,`rootk` |-> `hh_slot:bytes32`,`root` |-> `hh_type`,
    `path` |-> `hh_path`,`delta` |-> `hh_offset`,`tv` |-> `dtv`,
    `st` |-> `bank`,`st'` |-> `source_bank`,`low` |-> `low_bank`,`low'` |-> `low_final`,
    `src` |-> `src_base`,`s` |-> `ready`,`a` |-> `dst_base`,`M` |-> `tc.t_mem`,
    `X` |-> `if tr then tc.t_trans else tc.t_stor`,`h` |-> `len_word:bytes32`,
    `len` |-> `LENGTH (xs:value list)`] extend_slots_live_copy) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
    simp_tac bool_ss [Abbr `offset`,Abbr `dst_base`,Abbr `source_bank`,Abbr `low_final`])) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "storage_post_state"
QED

Resume body_extend_case_full[storage_post_state]:
  `unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp` by
    (qpat_assum `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped`
       (mp_tac o cj 4 o REWRITE_RULE [stmt_state_rel_def]) >>
     qpat_assum `ctx_has_dalloca ctx` (fn th => simp_tac (srw_ss()) [fmp_room_def,th]) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `LENGTH unwrapped.vs_memory <= LENGTH finished.vs_memory /\
   (!a n. a+n <= unwrapped.vs_alloca_next ==>
     mem_bytes_at a n finished.vs_memory = mem_bytes_at a n unwrapped.vs_memory)` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 3 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp_tac (srw_ss()) [typed_copy_frame_def] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `finished.vs_memory = ready.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `ready.vs_memory = staged_state.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qx_genl_tac [`slice`,`width`] >> strip_tac >>
     first_assum irule >> DISJ1_TAC >>
     irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `unwrapped.vs_alloca_next` >> simp[]) >>
  extend_tail_old_vars_tac >>
  qabbrev_tac `old_memory_frame = unwrapped with vs_memory := finished.vs_memory` >>
  `stmt_state_rel hh ctx func cenv cx rhs_state old_memory_frame` by
    (qunabbrev_tac `old_memory_frame` >> irule extend_stmt_memory_update >> simp[]) >>
  `store_copy_normalize unwrapped finished =
    (if tr then old_memory_frame with vs_transient :=
       (old_memory_frame.vs_call_ctx.cc_address =+ low_final) old_memory_frame.vs_transient
     else old_memory_frame with vs_accounts :=
       (old_memory_frame.vs_call_ctx.cc_address =+
         (lookup_account old_memory_frame.vs_call_ctx.cc_address old_memory_frame.vs_accounts
           with storage := low_final)) old_memory_frame.vs_accounts)` by
    (qpat_assum `store_copy_normalize ready (finished with vs_fmp := ready.vs_fmp) = _` mp_tac >>
     qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state ready`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `finished.vs_fmp = unwrapped.vs_fmp` mp_tac >>
     Cases_on `tr` >> simp[NoAsms,Abbr `old_memory_frame`,stmtSimStoreCopyTheory.store_copy_normalize_def,
       venom_state_component_equality] >>
     rpt strip_tac >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     metis_tac[]) >>
  `local_ptrs_reserved cenv after_unwrap` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sr` >>
     qpat_assum `ci_mono sr after_unwrap` (assume_tac o cj 2 o REWRITE_RULE [ci_mono_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `stmt_state_rel hh ctx func cenv cx ff finished` by
    (irule placeStoreStorageTheory.place_store_normalized_stmt_state >>
     qexistsl_tac [`unwrapped`,`after_unwrap`] >>
     conj_tac >- simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `store_copy_normalize unwrapped finished = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qunabbrev_tac `ff` >> irule placeStoreStorageTheory.place_store_storage_replace >> simp[]) >>
  suspend "storage_post_ghost"
QED

Resume body_extend_case_full[storage_post_ghost]:
  `(if tr then tf.t_trans else tf.t_stor) SUBSET {(q,b) | storage_dead hh tr source_bank (w2n q) b}` by
    (irule pred_setTheory.SUBSET_TRANS >>
     qpat_assum `(if tr then tf.t_trans else tf.t_stor) SUBSET _` (fn th =>
       exists_tac (rand (concl th)) >> conj_tac >- ACCEPT_TAC th) >>
     qpat_x_assum `key_update (FOLDL _ _ ks) slot {} SUBSET
       {(q,b) | storage_dead hh tr source_bank (w2n q) b}` mp_tac >>
     asm_simp_tac bool_ss [Abbr `src_base`,Abbr `offset`,arithmeticTheory.ADD_ASSOC]) >>
  `storage_dead hh tr low_final = storage_dead hh tr source_bank` by
    (irule storage_agree_storage_dead >> first_assum ACCEPT_TAC) >>
  `finished.vs_call_ctx.cc_address = cx.txn.target /\ finished.vs_immutables = unwrapped.vs_immutables` by
    (qpat_assum `typed_copy_state_frame after_stage 0 0 staged_state ready`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[venom_state_component_equality] >>
     metis_tac[]) >>
  `contract_storage ready = contract_storage unwrapped /\
    contract_transient ready = contract_transient unwrapped` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     simp[contract_storage_def,contract_transient_def]) >>
  `(if tr then contract_storage finished else contract_transient finished) =
   (if tr then contract_storage unwrapped else contract_transient unwrapped)` by
    (qpat_assum `if tr then contract_storage finished = contract_storage ready
      else contract_transient finished = contract_transient ready` mp_tac >>
     Cases_on `tr` >> simp[NoAsms] >> strip_tac >> simp[] >> metis_tac[]) >>
  `stor_taint_ok_at (DF hh) tf finished` by
    (qpat_assum `ghost_inv_at (DF hh) lo d cenv cx rhs_state Gu tu unwrapped`
       (mp_tac o cj 4 o REWRITE_RULE [ghost_inv_at_def]) >>
     qpat_assum `!h. dead_lo_ok h (DF h) lo cenv cx` (qspec_then `hh` mp_tac) >>
     map_every (fn fact => qpat_assum fact mp_tac)
       [`(if tr then tf.t_trans else tf.t_stor) SUBSET _`,
        `storage_dead hh tr low_final = storage_dead hh tr source_bank`,
        `(if tr then contract_transient finished else contract_storage finished) = low_final`,
        `(if tr then contract_storage finished else contract_transient finished) =
         (if tr then contract_storage unwrapped else contract_transient unwrapped)`,
        `finished.vs_call_ctx.cc_address = cx.txn.target`,`unwrapped.vs_call_ctx.cc_address = cx.txn.target`,
        `(if tr then tf.t_stor = tu.t_stor else tf.t_trans = tu.t_trans)`,
        `tf.t_imm = tu.t_imm`,`finished.vs_immutables = unwrapped.vs_immutables`] >>
     Cases_on `tr` >>
     simp_tac (srw_ss()) [stor_taint_ok_at_def,dead_lo_ok_def,contract_storage_def,
       contract_transient_def,vfmStateTheory.lookup_account_def] >>
     POP_ASSUM_LIST kall_tac >>
     rpt strip_tac >>
     fs[sourceUnitExecutionTheory.cx_dead_def] >> metis_tac[]) >>
  `!i. i < unwrapped.vs_alloca_next ==> (i IN tf.t_mem <=> i IN tu.t_mem)` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_assum `tf.t_mem = ts.t_mem` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `!i. ~(w2n unwrapped.vs_fmp <= i /\ i < w2n staged_state.vs_fmp) ==> _`
       (qspec_then `i` irule) >>
     qpat_assum `unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp` mp_tac >>
     qpat_assum `i < unwrapped.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  suspend "storage_post_ghost_frame"
QED

Resume body_extend_case_full[storage_post_ghost_frame]:
  `!x. not_fresh_at sp x ==> not_fresh_at after_unwrap x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `(!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==>
      not_fresh_at after_unwrap x) /\
    (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==>
      not_fresh_at after_unwrap x)` by
    (conj_tac >> qx_genl_tac [`name`,`capacity`] >> strip_tac >>
     `not_fresh_at sp name` by simp[] >> simp[]) >>
  `local_ptrs_rel func cenv rhs_state.scopes unwrapped /\ alloca_inv unwrapped` by
    (qpat_assum `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
  `!name a n. local_region cenv rhs_state.scopes unwrapped name a n ==>
    a+n <= unwrapped.vs_alloca_next` by
    (rpt strip_tac >> drule_all_then ACCEPT_TAC exprSimConvertFromBytesTheory.dynamic_local_region_bound) >>
  `finished.vs_allocas = unwrapped.vs_allocas /\ finished.vs_alloca_next = unwrapped.vs_alloca_next` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`
       (mp_tac o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[venom_state_component_equality] >> metis_tac[]) >>
  `allocas_from lo finished /\ lo <= unwrapped.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF hh) lo d cenv cx rhs_state Gu tu unwrapped`
       (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     simp[allocas_from_def] >> metis_tac[]) >>
  `lo <= finished.vs_alloca_next` by simp[] >>
  `mem_bytes_at 0 lo finished.vs_memory = mem_bytes_at 0 lo unwrapped.vs_memory` by
    (qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
       (qspecl_then [`0`,`lo`] mp_tac) >>
     qpat_assum `lo <= unwrapped.vs_alloca_next` (fn th => simp_tac (srw_ss()) [th])) >>
  `!i. i < lo /\ i IN tf.t_mem ==> i IN tu.t_mem` by
    (qx_gen_tac `byte_pos` >> strip_tac >>
     `byte_pos < unwrapped.vs_alloca_next` by
       (map_every (fn fact => qpat_assum fact mp_tac)
          [`byte_pos < lo`,`lo <= unwrapped.vs_alloca_next`] >>
        POP_ASSUM_LIST kall_tac >> decide_tac) >>
     qpat_assum `!i. i < unwrapped.vs_alloca_next ==> (i IN tf.t_mem <=> i IN tu.t_mem)`
       (qspec_then `byte_pos` (drule_then (fn eq => PURE_ONCE_REWRITE_TAC[GSYM eq]))) >>
     first_assum ACCEPT_TAC) >>
  `ghost_inv_at (DF hh) lo d cenv cx ff Gf tf finished` by
    (irule ghost_inv_at_local_window_transport >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qexistsl_tac [`Gu`,`rhs_state`,`func`,`unwrapped`,`after_unwrap`,`tu`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >- (qx_genl_tac [`name`,`old_word`] >> strip_tac >>
         qpat_assum `!x. not_fresh_at after_unwrap x ==> lookup_var x finished = _ /\ _`
           (qspec_then `name` (drule_then (PURE_ONCE_REWRITE_TAC o single o cj 1))) >>
         first_assum ACCEPT_TAC)
     >- (qx_genl_tac [`name`,`area`,`width`] >> disch_tac >>
         `area+width <= unwrapped.vs_alloca_next` by
           (qpat_assum `!name a n. local_region cenv rhs_state.scopes unwrapped name a n ==> _`
              (drule_then ACCEPT_TAC)) >>
         conj_tac
         >- (qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
               (qspecl_then [`area`,`width`] (drule_then ACCEPT_TAC))) >>
         qx_gen_tac `byte_pos` >> strip_tac >>
         `byte_pos < unwrapped.vs_alloca_next` by
           (map_every (fn fact => qpat_assum fact mp_tac)
              [`byte_pos < area+width`,`area+width <= unwrapped.vs_alloca_next`] >>
            POP_ASSUM_LIST kall_tac >> decide_tac) >>
         qpat_assum `!i. i < unwrapped.vs_alloca_next ==> (i IN tf.t_mem <=> i IN tu.t_mem)`
           (qspec_then `byte_pos` (drule_then (fn eq => PURE_ONCE_REWRITE_TAC[GSYM eq]))) >>
         first_assum ACCEPT_TAC) >>
     qx_gen_tac `name` >> strip_tac >>
     qpat_assum `!x. not_fresh_at after_unwrap x ==> lookup_var x finished = _ /\ _`
       (qspec_then `name` (drule_then (ACCEPT_TAC o CONJUNCT2)))) >>
  suspend "storage_post_finish"
QED

Resume body_extend_case_full[storage_post_finish]:
  BETA_TAC >>
  extend_compiler_frame_tac >>
  extend_variable_frame_tac >>
  extend_target_path_tac >>
  extend_path_frame_tac >>
  `storage_well_formed_on cx ff (FST hh)` by suspend "storage_post_finite" >>
  extend_success_lands_tac >>
  `MAP FDOM mid.scopes = MAP FDOM es.scopes` by
    (`eval_base_place cx t gas_target =
        (INL (PlaceR (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))),mid)` by
       (PURE_ONCE_REWRITE_TAC[cj 1 eval_base_place_reference_bridge] >>
        qexists_tac `src` >> first_assum ACCEPT_TAC) >>
     qpat_assum `eval_base_place cx t gas_target = _`
       (mp_tac o MATCH_MP eval_base_place_preserves_scopes_dom) >>
     simp[NoAsms,Abbr `gas_target`,EQ_SYM_EQ]) >>
  `MAP FDOM rhs_state.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `eval_expr cx e (mid with gas_obs := _) = (INL tv,rhs_state)`
       (mp_tac o MATCH_MP eval_expr_preserves_scopes_dom) >>
     simp[NoAsms,EQ_SYM_EQ]) >>
  `MAP FDOM ff.scopes = MAP FDOM es.scopes` by simp[] >>
  `!aid off sz. FLOOKUP unwrapped.vs_allocas aid = SOME (off,sz) ==>
      off+sz <= unwrapped.vs_alloca_next` by
    (qpat_assum `alloca_inv unwrapped`
       (ACCEPT_TAC o PURE_REWRITE_RULE [alloca_next_valid_def] o cj 2 o
        PURE_REWRITE_RULE [alloca_inv_def])) >>
  `alloca_frame cenv rhs_state after_unwrap unwrapped cenv ff finished` by
    (irule (INST_TYPE [alpha |-> ``:256``] alloca_frame_of_mem_frame) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >- (qx_genl_tac [`name`,`old_word`] >> strip_tac >>
         qpat_assum `!x. not_fresh_at after_unwrap x ==> lookup_var x finished = _ /\ _`
           (qspec_then `name` (drule_then (PURE_ONCE_REWRITE_TAC o single o cj 1))) >>
         first_assum ACCEPT_TAC)
     >- (qx_genl_tac [`alloc_id`,`area`,`width`] >> strip_tac >>
         `area+width <= unwrapped.vs_alloca_next` by
           (qpat_assum `!aid off sz. FLOOKUP unwrapped.vs_allocas aid = SOME (off,sz) ==> _`
              (drule_then ACCEPT_TAC)) >>
         qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
           (qspecl_then [`area`,`width`] (drule_then ACCEPT_TAC)))
     >- simp[] >>
     qexistsl_tac [`hh`,`ctx`,`cx`,`func`] >> first_assum ACCEPT_TAC) >>
  `!aid off sz i.
     FLOOKUP unwrapped.vs_allocas aid = SOME (off,sz) /\ aid < after_unwrap.cs_next_id /\
     (!n b len. local_region cenv rhs_state.scopes unwrapped n b len ==>
       off+sz <= b \/ b+len <= off) /\
     off <= i /\ i < off+sz /\ i IN tf.t_mem ==> i IN tu.t_mem` by
    (qx_genl_tac [`alloc_id`,`area`,`width`,`byte_pos`] >> strip_tac >>
     `area+width <= unwrapped.vs_alloca_next` by
           (qpat_assum `!aid off sz. FLOOKUP unwrapped.vs_allocas aid = SOME (off,sz) ==> _`
              (drule_then ACCEPT_TAC)) >>
     `byte_pos < unwrapped.vs_alloca_next` by
       (map_every (fn fact => qpat_assum fact mp_tac)
          [`byte_pos < area+width`,`area+width <= unwrapped.vs_alloca_next`] >>
        POP_ASSUM_LIST kall_tac >> decide_tac) >>
     qpat_assum `!i. i < unwrapped.vs_alloca_next ==> (i IN tf.t_mem <=> i IN tu.t_mem)`
       (qspec_then `byte_pos` (drule_then (fn eq => PURE_ONCE_REWRITE_TAC[GSYM eq]))) >>
     first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo [] cenv cx unwrapped tu finished tf` by
    (simp_tac bool_ss [ctor_immutable_kept_def,listTheory.MEM] >>
     qx_genl_tac [`imm_owner`,`imm_id`,`imm_off`,`imm_ty`,`imm_tv`] >> strip_tac >>
     conj_tac
     >- (qpat_assum `!a n. a+n <= unwrapped.vs_alloca_next ==> mem_bytes_at a n finished.vs_memory = _`
           (qspecl_then [`imm_off`,`type_memory_size imm_tv`] MATCH_MP_TAC) >>
         irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `lo` >> simp[]) >>
     rpt strip_tac >> qpat_assum `!i. i < lo /\ i IN tf.t_mem ==> i IN tu.t_mem` MATCH_MP_TAC >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `imm_off + type_memory_size imm_tv` >> simp[]) >>
  extend_ordinary_ctor_frame_tac >>
  qpat_assum `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Extend t e]) cenv cx s0 tn0 finished tf`
    (fn th => simp_tac bool_ss [th]) >>
  extend_return_buffer_tac >>
  qpat_assum `tf.t_mem = ts.t_mem` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  extend_ordinary_alloca_frame_tac
QED

Resume body_extend_case_full[storage_tail_static]:
  disch_then (qx_choosel_then [`aborted`,`Ga`,`ta`] (map_every assume_tac o CONJUNCTS)) >>
  `!tail. extend_array_place cx (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))
    (ArrayV (DynArrayV ys)) (rhs_state with gas_obs := tail) =
    (INR (Error (RuntimeError "write in static context")),rhs_state with gas_obs := tail)` by
    (qx_gen_tac `tail` >>
     qpat_assum `!tail. extend_array_place cx (StoragePlace tr slot _) _ _ = _`
       (qspec_then `tail` (PURE_ONCE_REWRITE_TAC o single)) >> simp[]) >>
  `!dead_set. gas_origin_ptr_path F (dead_set,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (Abort ExHalt_abort aborted,Ga,ta)` by
    (qx_gen_tac `dead_set` >> irule gas_origin_ptr_path_trans >>
     qexistsl_tac [`Gc`,`ready`,`tc`] >> conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  irule gas_outcome_full_mods_exit >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Ga`,`rhs_state`,`Abort ExHalt_abort aborted`,
    `INR (Error (RuntimeError "write in static context"))`,`ta`] >>
  simp[exit_result_def,stmt_exit_ptr_def,expr_exit_def,halt_exit_def,
       create_size_exit_ok_def,oversized_create_abort_def,evaluation_state_component_equality] >>
  qx_gen_tac `hh` >> disch_tac >>
  `valid_horizon cx st0 hh rhs_state.storage_trace` by simp[] >>
  `aborted.vs_requests = unwrapped.vs_requests` by
    (qpat_assum `aborted.vs_requests = ready.vs_requests` (pure_rewrite_tac o single) >>
     map_every (fn frame => qpat_assum frame
       (mp_tac o Q.AP_TERM `\v. v.vs_requests` o cj 1 o REWRITE_RULE [typed_copy_state_frame_def]))
       [`typed_copy_state_frame after_stage 0 0 staged_state ready`,
        `typed_copy_state_frame after_unwrap _ _ (unwrapped with vs_fmp := _) staged_state`] >>
     simp[NoAsms]) >>
  `static_write_request_agreement hh cx.txn.target ctx rhs_state.requests
       (Abort ExHalt_abort aborted)` by
    (irule static_write_request_agreement_abort >>
     qpat_assum `aborted.vs_requests = unwrapped.vs_requests` SUBST1_TAC >>
     qpat_assum `!h. valid_horizon cx st0 h rhs_state.storage_trace ==>
        gas_origin_ptr_path F _ (gu,Gg,tg) [] (OK staged_state,Gs,ts) /\
        expr_post h ctx func cenv cx e mid sp after_unwrap target_state rhs_state _ _ unwrapped /\ _`
       (qspec_then `hh` (drule_then
          (ACCEPT_TAC o cj 12 o REWRITE_RULE [state_rel_def] o
           MATCH_MP stmt_state_rel_state_rel o cj 1 o REWRITE_RULE [expr_post_def] o cj 2)))) >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `hh` (mp_tac o MATCH_MP gas_origin_ptr_path_append o cj 1 o
        (fn th => MATCH_MP th horizon)))) >>
  disch_then (qspecl_then [`staged_state`,`Gs`,`ts`,`[]`,
    `Abort ExHalt_abort aborted`,`Ga`,`ta`] mp_tac) >>
  simp[]
QED

Resume body_extend_case_full[memory_destination]:
  rename1 `place_ptr_rel cenv cx target_state (PlaceR (MemoryPlace id path)) addr _ _` >>
  qpat_assum `place_ptr_rel cenv cx target_state (PlaceR (MemoryPlace id path)) addr _ _` mp_tac >>
  simp[NoAsms,place_ptr_rel_def] >>
  disch_then (qx_choosel_then [`root_var`,`root_size`,`root_word`,`root_ty`,`root_tv`,
    `byte_offset`,`leaf`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `loc = LocMemory` SUBST_ALL_TAC >>
  `leaf = ArrayTV dtv (Dynamic cap)` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME leaf` mp_tac >>
     drule vyperTypeValuesTheory.evaluate_type_ArrayT_cases >> simp[]) >>
  qpat_x_assum `leaf = ArrayTV _ _` SUBST_ALL_TAC >>
  `eval_base_place cx t gas_target = (INL (PlaceR (MemoryPlace id path)),mid)` by
    (simp[eval_base_place_reference_bridge] >> qexists_tac `src` >> simp[]) >>
  `target_pre_mods cenv.ce_modules cenv cx env t gas_target` by
    fs[target_pre_mods_def,Abbr `gas_target`,expr_sim_inv_mods_gas_obs] >>
  `?initial old. lookup_scopes id mid.scopes = SOME initial /\
      evaluate_subscripts initial.type initial.value path = INL old` by
    (drule_then assume_tac target_base_memory_root_ptr >>
     drule_all_then (qx_choosel_then [`seen_path`,`seen_entry`,`seen_value`]
       (map_every assume_tac o CONJUNCTS)) local_base_place_live_mods >>
     qpat_assum `PlaceR (MemoryPlace id path) = PlaceR (MemoryPlace id seen_path)` mp_tac >>
     simp[NoAsms] >> strip_tac >> qexistsl_tac [`seen_entry`,`seen_value`] >> simp[]) >>
  `expr_sim_inv_mods cenv.ce_modules cenv cx env mid` by
    (irule aug_place_target_inv_mods >>
     qpat_assum `eval_target_place cx t gas_target = _` (irule_at Any) >>
     simp[exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs,Abbr `gas_target`]) >>
  `initial.type = root_tv` by
    (drule_all_then mp_tac assign_empty_entry_type >> simp[]) >>
  `not_fresh_at sp root_var` by
    (qpat_assum `local_ptrs_reserved cenv sp`
       (mp_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
     strip_tac >> qpat_assum `!n1 n2 p sz1 sz2. _`
       (qspecl_then [`id`,`id`,`root_var`,`root_size`,`root_size`] mp_tac) >> simp[]) >>
  `local_region cenv mid.scopes target_state id (w2n root_word) root_size` by
    simp[local_region_def] >>
  suspend "memory_source_view"
QED

Resume body_extend_case_full[memory_source_view]:
  `0 < root_size ==> lo <= w2n root_word` by
    (disch_tac >>
     `dead_lo_ok_mods H (DF H) lo cenv cx` by
       (qpat_assum `dead_lo_ok H (DF H) lo cenv cx` mp_tac >>
        simp[NoAsms,dead_lo_ok_mods_def,dead_lo_ok_def]) >>
     `immutable_decl_sep_mods cenv cx mid.scopes target_state.vs_vars
        target_state.vs_allocas target_state.vs_alloca_next` by
       (rw[immutable_decl_sep_mods_def] >>
        `immutable_alloca_sep func (cenv with ce_module := src') cx mid target_state` by
          (irule (INST_TYPE [alpha |-> ``:256``] stmt_state_rel_immutable_alloca_sep_source) >>
           simp[] >> qexistsl_tac [`H`,`ctx`] >> simp[]) >>
        qpat_assum `immutable_alloca_sep func (cenv with ce_module := _) cx mid target_state`
          (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [immutable_alloca_sep_def])) >>
     irule (INST_TYPE [alpha |-> ``:256``] body_full_local_region_lower_bound_mods) >>
     qpat_assum `local_region cenv mid.scopes target_state id (w2n root_word) root_size` (irule_at Any) >>
     qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env mid` (irule_at Any) >>
     simp[] >> qexistsl_tac [`exps`,`ctx`,`H`,`DF H`] >> simp[]) >>
  `mid with gas_obs := gas_in.gas_obs = gas_in` by simp[Abbr `gas_in`] >>
  `valid_horizon cx st0 H mid.storage_trace` by simp[] >>
  qpat_assum `!hh. valid_horizon _ _ hh mid.storage_trace ==> stmt_state_rel hh _ _ _ _ mid target_state /\ _`
    (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  `eval_target_reference cx t gas_target = (INL (PlaceR (MemoryPlace id path),src),mid)` by simp[] >>
  `(if target_argument_rechecks cx t e then recheck_target_indices cx src else return ()) rhs_state =
      (INL (),rhs_state)` by
    (`(rhs_state with gas_obs := rhs_state.gas_obs) = rhs_state` by
       simp[evaluation_state_component_equality] >>
     qpat_assum `!tail. (if _ then recheck_target_indices cx src else return ())
                         (rhs_state with gas_obs := tail) = _`
       (qspec_then `rhs_state.gas_obs` mp_tac) >>
     qpat_assum `(rhs_state with gas_obs := rhs_state.gas_obs) = rhs_state`
       (fn same => PURE_REWRITE_TAC [same]) >>
     qpat_assum `target_argument_rechecks cx t e <=> _`
       (fn guard => simp[NoAsms, guard])) >>
  `?entry xs.
      lookup_scopes id rhs_state.scopes = SOME entry /\
      entry.type = initial.type /\
      subscripts_type entry.type path = SOME (ArrayTV dtv (Dynamic cap)) /\
      evaluate_subscripts entry.type entry.value path = INL (ArrayV (DynArrayV xs)) /\
      value_has_type (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) /\
      lo <= w2n addr /\ w2n addr + 32 + cap * type_memory_size dtv <= unwrapped.vs_alloca_next /\
      (!mem. mem_agree_outside tu.t_mem unwrapped.vs_memory mem ==>
        val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n addr) mem)` by
    (irule (INST_TYPE [alpha |-> ``:256``] bodyAppendNestedReceiverTheory.append_nested_memory_rhs_view_mods) >>
     qpat_assum `expr_post H ctx func cenv cx e mid sp after_unwrap target_state rhs_state
       (ArrayV (DynArrayV ys)) read_op unwrapped` (irule_at Any) >>
     qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gu tu unwrapped` (irule_at Any) >>
     qpat_assum `eval_target_reference cx t gas_target = (INL (PlaceR (MemoryPlace id path),src),mid)`
       (irule_at Any) >>
     qpat_assum `(if target_argument_rechecks cx t e then _ else _) rhs_state = _` (irule_at Any) >>
     qpat_assum `lookup_scopes id mid.scopes = SOME initial` (irule_at Any) >>
     simp[] >> qexistsl_tac [`cenv.ce_modules`,`gas_in.gas_obs`,`env`] >> simp[Abbr `gas_in`]) >>
  suspend "memory_pointer"
QED

Resume body_extend_case_full[memory_pointer]:
  `lookup_var root_var gu = SOME root_word` by
    (qpat_assum `!x w. not_fresh_at sp x /\ lookup_var x target_state = SOME w ==> _`
       (qspecl_then [`root_var`,`root_word`] mp_tac) >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx rhs_state gu /\
   ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu` by simp[] >>
  `w2n root_word + root_size <= gu.vs_alloca_next /\ type_memory_size entry.type <= root_size` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
       (strip_assume_tac o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
     drule_all_then mp_tac local_ptrs_rel_value >> simp[eval_operand_def]) >>
  `ptr_covers Gg tg root_var gu root_size` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gg tg gu`
      (mp_tac o cj 1 o REWRITE_RULE [ghost_inv_at_def]) >>
     disch_then (qspecl_then [`id`,`entry`,`root_var`,`root_size`] mp_tac) >> simp[]) >>
  `gu.vs_alloca_next < dimword (:256)` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state gu`
       (ACCEPT_TAC o MATCH_MP alloca_room_next_lt o MATCH_MP stmt_state_rel_alloca_room)) >>
  `type_memory_size root_tv <= root_size` by
    (qpat_assum `entry.type = initial.type` (fn same =>
       qpat_assum `initial.type = root_tv` (fn root =>
         qpat_assum `type_memory_size entry.type <= root_size`
           (ACCEPT_TAC o PURE_REWRITE_RULE[same,root])))) >>
  `byte_offset + (32 + cap * type_memory_size dtv) <= root_size` by
    (qpat_assum `mem_path_offset root_tv path = SOME _`
       (mp_tac o MATCH_MP mem_path_offset_sound) >>
     simp[type_memory_size_def] >> strip_tac >> irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `type_memory_size root_tv` >> simp[]) >>
  `w2n addr = w2n root_word + byte_offset` by
    (qpat_assum `addr = root_word + n2w byte_offset` (fn eq => PURE_REWRITE_TAC[eq]) >>
     irule buffer_offset_no_wrap >> qexists_tac `root_size` >>
     qpat_assum `byte_offset + _ <= root_size` mp_tac >>
     qpat_assum `w2n root_word + root_size <= gu.vs_alloca_next` mp_tac >>
     qpat_assum `gu.vs_alloca_next < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `?target. dst = Var target /\ ptr_covers Gg tg target gu (32 + cap * type_memory_size dtv)` by
    (qpat_assum `r = (dst,_,_)` (fn eq =>
       qpat_assum `target_ptr_ok cenv (PlaceR (MemoryPlace id path)) r Gg tg gu`
         (assume_tac o PURE_REWRITE_RULE[eq])) >>
     drule_all_then mp_tac (INST_TYPE [alpha |-> ``:256``] bodyAppendNestedReceiverTheory.append_recheck_memory_span) >> simp[]) >>
  `lookup_var target gu = SOME addr` by
    (qpat_assum `dst = Var target` (fn eq =>
       qpat_assum `eval_operand dst gu = SOME addr`
         (ACCEPT_TAC o PURE_REWRITE_RULE[eq,eval_operand_def]))) >>
  `not_fresh_at sr target` by simp[] >>
  qpat_assum `wb_frame cenv rhs_state rhs_state sr gu unwrapped`
    (assume_tac o cj 1 o REWRITE_RULE [wb_frame_def]) >>
  `lookup_var target unwrapped = SOME addr` by simp[] >>
  `ptr_covers Gu tu target unwrapped (32 + cap * type_memory_size dtv)` by
    (qpat_assum `ghost_kept_at lo cenv rhs_state sr Gg tg gu Gu tu`
       (assume_tac o cj 1 o REWRITE_RULE [ghost_kept_at_def]) >>
     irule ptr_covers_lookup_frame >> qexistsl_tac [`Gg`,`gu`,`tg`] >> simp[]) >>
  suspend "memory_ready"
QED

Resume body_extend_case_full[memory_ready]:
  `ci_mono sr after_unwrap` by
    (qpat_assum `unwrap_value _ _ sr = (_,after_unwrap)` (fn eq =>
       let val (_, args) = strip_comb (lhs (concl eq)) in
         ACCEPT_TAC (REWRITE_RULE [eq,pairTheory.SND] (ISPECL args ci_mono_unwrap_value))
       end)) >>
  `ci_mono after_unwrap after_stage` by
    (qpat_assum `stage_extend_source _ _ _ _ after_unwrap = (_,after_stage)` (fn eq =>
       qspecl_then [`cenv`,`read_op`,`src_elem`,`elem`,`after_unwrap`]
         (ACCEPT_TAC o REWRITE_RULE [eq,pairTheory.SND]) ci_mono_stage_extend_source)) >>
  `not_fresh_at after_unwrap target` by
    (irule compiler_ci_mono_not_fresh >> qexists_tac `sr` >> simp[]) >>
  `not_fresh_at after_stage target` by
    (irule compiler_ci_mono_not_fresh >> qexists_tac `after_unwrap` >> simp[]) >>
  `lookup_var target staged_state = SOME addr` by
    (qpat_assum `typed_copy_state_frame after_unwrap _ _ _ staged_state`
       (qspec_then `target` (drule_then assume_tac) o cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `lookup_var target staged_state = _` (fn fr => PURE_REWRITE_TAC[fr]) >>
     qpat_assum `lookup_var target unwrapped = SOME addr` mp_tac >>
     simp[NoAsms,lookup_var_def]) >>
  `ptr_covers Gs ts target staged_state (32 + cap * type_memory_size dtv)` by
    (irule ptr_covers_lookup_frame >> qexistsl_tac [`Gu`,`unwrapped`,`tu`] >> simp[]) >>
  `w2n unwrapped.vs_initial_fmp <= w2n unwrapped.vs_fmp /\
   unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp /\
   unwrapped.vs_alloca_next < 2 ** 254` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state unwrapped`
       (mp_tac o MATCH_MP stmt_state_rel_fmp_room) >>
     simp[fmp_room_def] >> decide_tac) >>
  `val_wf (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))` by
    (`val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n addr) unwrapped.vs_memory` by
       (first_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
     drule_all_then ACCEPT_TAC (CONJUNCT1 valueInfMemoryTheory.typed_value_in_memory_wf)) >>
  `EVERY (val_wf dtv) xs /\ LENGTH xs <= cap` by
    (qpat_assum `val_wf (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))` mp_tac >>
     simp[NoAsms,val_wf_def,elems_val_wf_every]) >>
  `EVERY (val_wf dtv) ys` by simp[EVERY_EL] >>
  `0 < type_slot_size dtv` by
    (qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cx env rhs_state`
       (assume_tac o MATCH_MP exprSimAbiDecodeEntryTypingTheory.abi_decode_inv_type_env) >>
     qpat_assum `env.type_defs = get_tenv cx` (fn eq =>
       qpat_assum `assignable_type env.type_defs elem`
         (assume_tac o PURE_REWRITE_RULE[eq])) >>
     qpat_assum `assignable_type (get_tenv cx) elem` (fn well =>
       qpat_assum `evaluate_type (get_tenv cx) elem = SOME dtv`
         (ACCEPT_TAC o MATCH_MP vyperTypeSystemTheory.assignable_type_slot_size_pos o CONJ well))) >>
  `0 < type_memory_size dtv` by drule_then ACCEPT_TAC (cj 1 type_memory_size_pos) >>
  `cap <= cap * type_memory_size dtv` by
    (`1 * cap <= type_memory_size dtv * cap` by simp[arithmeticTheory.LE_MULT_RCANCEL] >>
     pop_assum mp_tac >> once_rewrite_tac[arithmeticTheory.MULT_COMM] >> simp[]) >>
  `LENGTH ys <= n` by
    (qpat_assum `val_wf (ArrayTV _ (Dynamic n)) (ArrayV (DynArrayV ys))` mp_tac >>
     simp[NoAsms, val_wf_def]) >>
  `LENGTH ys < 2 ** 64` by
    (drule_all_then (ACCEPT_TAC o cj 1) (Q.INST [`stride` |-> `type_memory_size dtv`]
       extend_stage_allocation_size)) >>
  `cap < 2 ** 254` by
    (qpat_assum `cap <= cap * type_memory_size dtv` mp_tac >>
     qpat_assum `w2n addr + 32 + cap * type_memory_size dtv <= unwrapped.vs_alloca_next` mp_tac >>
     qpat_assum `unwrapped.vs_alloca_next < 2 ** 254` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `LENGTH xs + LENGTH ys < dimword (:256) /\ SUC cap < dimword (:256)` by
    (qpat_assum `cap < 2 ** 254` mp_tac >>
     qpat_assum `LENGTH xs <= cap` mp_tac >>
     qpat_assum `LENGTH ys < 2 ** 64` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[wordsTheory.dimword_def] >> decide_tac) >>
  `w2n addr + type_memory_size (ArrayTV dtv (Dynamic cap)) <= w2n unwrapped.vs_fmp` by
    (qpat_assum `w2n addr + 32 + cap * type_memory_size dtv <= unwrapped.vs_alloca_next` mp_tac >>
     qpat_assum `unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[type_memory_size_def] >> decide_tac) >>
  `w2n unwrapped.vs_fmp + 32 + LENGTH ys * type_memory_size dtv <= w2n staged_state.vs_fmp` by
    (qpat_assum `w2n staged_state.vs_fmp = _` mp_tac >>
     mp_tac (Q.INST [`n` |-> `32 + LENGTH (ys:value list) * type_memory_size dtv`] ceil32_ge) >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `!m. mem_agree_outside ts.t_mem staged_state.vs_memory m ==>
     val_in_memory (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs)) (w2n addr) m` by
    (MATCH_MP_TAC (Q.INST [`sa` |-> `after_unwrap`,
       `s` |-> `unwrapped`,`t` |-> `staged_state`,`tn` |-> `tu`,`tf` |-> `ts`,
       `n` |-> `32 + LENGTH (ys:value list) * type_memory_size dtv`] extend_stage_preserves_region) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     PURE_ONCE_REWRITE_TAC[arithmeticTheory.ADD_ASSOC] >> first_assum ACCEPT_TAC) >>
  suspend "memory_execute"
QED

Resume body_extend_case_full[memory_execute]:
  `!q. mem_agree_outside ts.t_mem staged_state.vs_memory q ==>
     val_in_memory (ArrayTV dtv (Dynamic n)) (ArrayV (DynArrayV ys))
       (w2n unwrapped.vs_fmp) q` by simp[] >>
  `w2n addr + 32 + cap * type_memory_size dtv < dimword (:256)` by
    (qpat_assum `w2n addr + 32 + cap * type_memory_size dtv <= unwrapped.vs_alloca_next` mp_tac >>
     qpat_assum `unwrapped.vs_alloca_next < 2 ** 254` mp_tac >>
     POP_ASSUM_LIST kall_tac >> simp[wordsTheory.dimword_def] >> decide_tac) >>
  `w2n addr + 32 + cap * type_memory_size dtv <= staged_state.vs_alloca_next` by
    (qpat_assum `staged_state.vs_alloca_next = unwrapped.vs_alloca_next`
       (fn eq => PURE_REWRITE_TAC[eq]) >> first_assum ACCEPT_TAC) >>
  `w2n staged_state.vs_initial_fmp <= w2n unwrapped.vs_fmp` by
    (qpat_assum `staged_state.vs_initial_fmp = unwrapped.vs_initial_fmp`
       (fn eq => PURE_REWRITE_TAC[eq]) >> first_assum ACCEPT_TAC) >>
  `lo <= staged_state.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gu tu unwrapped`
       (mp_tac o cj 8 o REWRITE_RULE [ghost_inv_at_def]) >> simp[]) >>
  qpat_assum `dst = Var target` (fn same =>
    qpat_assum `compile_extend_array cenv dst LocMemory elem cap src_elem vv sr = ((),sb)`
      (assume_tac o PURE_REWRITE_RULE[same])) >>
  qpat_assum `staged = Var scratch_var` (fn same =>
    qpat_assum `stage_extend_source cenv read_op src_elem elem after_unwrap = (staged,after_stage)`
      (assume_tac o PURE_REWRITE_RULE[same])) >>
  mp_tac (Q.INST [`s` |-> `staged_state`,`G` |-> `Gs`,`tn` |-> `ts`,
    `sa` |-> `sr`,`su` |-> `after_unwrap`,`ss` |-> `after_stage`,
    `src` |-> `read_op`,`src_ty` |-> `src_elem`,`scratch` |-> `scratch_var`,
    `dw` |-> `addr`,`old` |-> `unwrapped.vs_fmp`,`stride` |-> `type_memory_size dtv`,
    `tv` |-> `dtv`,`source_cap` |-> `n`,
    `D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`] extend_execute_compiled_memory) >>
  (impl_tac >- (rpt conj_tac >> TRY REFL_TAC >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`outcome`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  `!dead. gas_origin_ptr_path F (dead,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (staged_state,Gs,ts) [] (outcome,Gf,tf)` by
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> first_assum ACCEPT_TAC) >>
  `!tail. extend_array_place cx (MemoryPlace id path) (ArrayV (DynArrayV ys))
      (rhs_state with gas_obs := tail) =
    if LENGTH xs + LENGTH ys <= cap then
      write_place cx (MemoryPlace id path) (ArrayV (DynArrayV (xs ++ ys)))
        (rhs_state with gas_obs := tail)
    else (INR (Error (RuntimeError "extend full array")),rhs_state with gas_obs := tail)` by
    (gen_tac >> irule extend_nonstorage_place_update >>
     simp[place_type_value_def,read_place_def,bind_def,get_scopes_def,
          lift_option_type_def,lift_sum_def,return_def]) >>
  Cases_on `LENGTH xs + LENGTH ys <= cap`
  >- suspend "memory_success" >>
  suspend "memory_full_abort"
QED

Resume body_extend_case_full[memory_full_abort]:
  qpat_assum `~(LENGTH xs + LENGTH ys <= cap)` (fn over =>
    qpat_assum `if LENGTH xs + LENGTH ys <= cap then _ else _`
      (qx_choose_then `aborted` assume_tac o SIMP_RULE bool_ss [over])) >>
  qpat_x_assum `outcome = Abort Revert_abort _` SUBST_ALL_TAC >>
  irule gas_outcome_full_mods_exit >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gf`,`rhs_state`,`Abort Revert_abort (revert_state (set_returndata [] aborted))`,
    `INR (Error (RuntimeError "extend full array"))`,`tf`] >>
  simp[exit_result_def,stmt_exit_ptr_def,expr_exit_def,halt_exit_def,
       create_size_exit_ok_def,oversized_create_abort_def,evaluation_state_component_equality] >>
  qx_gen_tac `hh` >> disch_tac >>
  `valid_horizon cx st0 hh rhs_state.storage_trace` by simp[] >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `hh` (mp_tac o MATCH_MP gas_origin_ptr_path_append o cj 1 o
        (fn th => MATCH_MP th horizon)))) >>
  disch_then (qspecl_then [`staged_state`,`Gs`,`ts`,`[]`,
    `Abort Revert_abort (revert_state (set_returndata [] aborted))`,`Gf`,`tf`] mp_tac) >>
  simp[]
QED

Resume body_extend_case_full[memory_success]:
  qpat_assum `LENGTH xs + LENGTH ys <= cap` (fn fits =>
    qpat_assum `if LENGTH xs + LENGTH ys <= cap then _ else _`
      (qx_choose_then `finished` (map_every assume_tac o CONJUNCTS) o SIMP_RULE bool_ss [fits])) >>
  qpat_x_assum `outcome = OK finished` SUBST_ALL_TAC >>
  Cases_on `write_place cx (MemoryPlace id path) (ArrayV (DynArrayV (xs ++ ys))) rhs_state` >>
  rename1 `write_place _ _ _ _ = (res,ff)` >>
  `res = INL ()` by
    (irule stmtSimAugAssignPlaceMemoryTheory.aug_place_memory_write_success >>
     qpat_assum `write_place _ _ _ rhs_state = (res,ff)` (irule_at Any) >>
     qpat_assum `lookup_scopes id rhs_state.scopes = SOME entry` (irule_at Any) >>
     qpat_assum `evaluate_subscripts entry.type entry.value path = INL _` (irule_at Any) >>
     qexists_tac `lctx` >>
     qpat_assum `gas_admissible (extend_array_place _ _ _) _ _`
       (qspecl_then [`[]`,`res`,`ff`] mp_tac o REWRITE_RULE [gas_admissible_def]) >> simp[]) >>
  qpat_x_assum `res = INL ()` SUBST_ALL_TAC >>
  `!tail. extend_array_place cx (MemoryPlace id path) (ArrayV (DynArrayV ys))
     (rhs_state with gas_obs := tail) = (INL (),ff with gas_obs := tail)` by
    (gen_tac >> qpat_assum `!tail. extend_array_place _ _ _ _ = _`
       (qspec_then `tail` (fn th => PURE_REWRITE_TAC[th])) >>
     simp[] >>
     qpat_assum `write_place _ _ _ rhs_state = (INL (),ff)`
       (qspec_then `tail` ACCEPT_TAC o MATCH_MP
         stmtSimAugAssignPlaceMemoryTheory.aug_place_memory_write_gas_obs)) >>
  `value_has_type (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV (xs ++ ys)))` by
    (`EVERY (value_has_type dtv) ys` by simp[EVERY_EL] >>
     qpat_assum `value_has_type (ArrayTV dtv (Dynamic cap)) (ArrayV (DynArrayV xs))`
       (map_every assume_tac o CONJUNCTS o SIMP_RULE (srw_ss())
         [Once value_has_type_def,all_have_type_EVERY]) >>
     simp[Once value_has_type_def,all_have_type_EVERY,EVERY_APPEND]) >>
  `place_ptr_rel cenv cx unwrapped (PlaceR (MemoryPlace id path)) addr (SOME LocMemory)
    (Type (ArrayT elem (Dynamic cap)))` by
    (irule target_place_ptr_values_frame >> qexistsl_tac [`gu`,`sr`] >> simp[]) >>
  `!x. not_fresh_at sr x ==> not_fresh_at after_unwrap x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `local_ptrs_reserved cenv after_unwrap` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sr` >>
     qpat_assum `ci_mono sr after_unwrap`
       (assume_tac o cj 2 o REWRITE_RULE [ci_mono_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `write_place _ _ _ rhs_state = (INL (),ff)`
    (strip_assume_tac o MATCH_MP write_memory_place_entry_update) >>
  `ff.storage_trace = rhs_state.storage_trace /\ ff.gas_obs = []` by
    (qpat_assum `ff = rhs_state with scopes := _` (fn eq => PURE_ONCE_REWRITE_TAC[eq]) >> simp[]) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Gf`,`ff`,`INL ()`,`finished`,`tf`] >> simp[] >>
  qx_gen_tac `hh` >> strip_tac >>
  `valid_horizon cx st0 hh rhs_state.storage_trace` by simp[] >>
  qpat_assum `valid_horizon cx st0 hh rhs_state.storage_trace` (fn horizon =>
    qpat_assum `!hh. valid_horizon _ _ hh rhs_state.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
      (qspec_then `hh` (map_every assume_tac o CONJUNCTS o (fn th => MATCH_MP th horizon)))) >>
  conj_tac >-
    (qpat_assum `gas_origin_ptr_path F _ (gu,Gg,tg) [] (OK staged_state,Gs,ts)`
       (mp_tac o MATCH_MP gas_origin_ptr_path_append) >>
     disch_then (qspecl_then [`staged_state`,`Gs`,`ts`,`[]`,`OK finished`,`Gf`,`tf`] mp_tac) >> simp[]) >>
  suspend "memory_post_frame"
QED

Resume body_extend_case_full[memory_post_frame]:
  mp_tac (Q.INST [`s` |-> `unwrapped`,`u` |-> `staged_state`,`t` |-> `finished`,
    `sa` |-> `after_unwrap`,`sm` |-> `after_stage`,
    `G` |-> `Gu`,`tn` |-> `tu`,`Gu` |-> `Gs`,`tu` |-> `ts`,
    `dest` |-> `w2n (addr:bytes32)`,
    `len` |-> `32 + (LENGTH (xs:value list)+LENGTH (ys:value list))*type_memory_size dtv`,
    `scratch_len` |-> `32 + LENGTH (ys:value list) * type_memory_size dtv`]
    (INST_TYPE [alpha |-> ``:num # num``] extend_restored_frame)) >>
  (impl_tac >-
    ((rpt conj_tac >> TRY (first_assum ACCEPT_TAC))
     >- (qx_gen_tac `i` >> strip_tac >>
         qpat_assum `!i. ~(w2n unwrapped.vs_fmp <= i /\ i < w2n staged_state.vs_fmp) ==>
           (i IN ts.t_mem <=> i IN tu.t_mem)` (qspec_then `i` MATCH_MP_TAC) >>
         simp[arithmeticTheory.NOT_LESS_EQUAL]) >>
     PURE_ONCE_REWRITE_TAC[arithmeticTheory.ADD_ASSOC] >>
     PURE_REWRITE_TAC[DE_MORGAN_THM] >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `32 + (LENGTH xs+LENGTH ys)*type_memory_size dtv <=
    type_memory_size (ArrayTV dtv (Dynamic cap))` by
    (PURE_REWRITE_TAC[type_memory_size_def,arithmeticTheory.LE_ADD_LCANCEL,
       arithmeticTheory.LE_MULT_RCANCEL] >> simp[]) >>
  `state_well_typed rhs_state` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state` mp_tac >>
     simp[NoAsms,expr_sim_inv_mods_def]) >>
  `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) =
    SOME (ArrayTV dtv (Dynamic cap))` by
    (qpat_assum `evaluate_type (get_tenv cx) (ArrayT elem (Dynamic cap)) = SOME _` ACCEPT_TAC) >>
  `!name local_path entry ty. MemoryPlace id path = MemoryPlace name local_path /\
    lookup_scopes name rhs_state.scopes = SOME entry /\ cenv.ce_var_type name = SOME ty ==>
    evaluate_type (get_tenv cx) ty = SOME entry.type` by
    (qx_genl_tac [`name`,`local_path`,`slot_entry`,`ty`] >> strip_tac >>
     irule assign_empty_entry_type >>
     qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state` (irule_at Any) >>
     qexists_tac `name` >> simp[]) >>
  `!x. not_fresh_at sp x ==> not_fresh_at after_unwrap x` by
    (qx_gen_tac `name` >> strip_tac >> `not_fresh_at sr name` by simp[] >> simp[]) >>
  `(!x cap. cenv.ce_return_buf = SOME (PtrVar (Var x) cap) ==>
      not_fresh_at after_unwrap x) /\
    (!x cap. cenv.ce_return_pc = SOME (PtrVar (Var x) cap) ==>
      not_fresh_at after_unwrap x)` by
    (conj_tac >> qx_genl_tac [`name`,`capacity`] >> strip_tac >>
     `not_fresh_at sp name` by simp[] >> simp[]) >>
  `stmt_state_rel hh ctx func cenv cx rhs_state unwrapped` by
    (qpat_assum `expr_post hh ctx func cenv cx e mid sp after_unwrap target_state rhs_state _ _ unwrapped`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [expr_post_def])) >>
  `!a n. a+n <= unwrapped.vs_alloca_next /\
    (a+n <= w2n addr \/ w2n addr+type_memory_size (ArrayTV dtv (Dynamic cap)) <= a) ==>
    mem_bytes_at a n finished.vs_memory = mem_bytes_at a n unwrapped.vs_memory` by
    (qx_genl_tac [`slice_off`,`slice_size`] >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
       (qspecl_then [`slice_off`,`slice_size`] MATCH_MP_TAC) >>
     conj_tac >-
       (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `unwrapped.vs_alloca_next` >> simp[]) >>
     qpat_assum `slice_off+slice_size <= w2n addr \/ _` DISJ_CASES_TAC
     >- (DISJ1_TAC >> first_assum ACCEPT_TAC) >>
     DISJ2_TAC >> irule arithmeticTheory.LESS_EQ_TRANS >>
      qexists_tac `w2n addr+type_memory_size (ArrayTV dtv (Dynamic cap))` >>
      PURE_REWRITE_TAC[arithmeticTheory.LE_ADD_LCANCEL] >> rpt conj_tac >>
      first_assum ACCEPT_TAC) >>
  `!i. i < unwrapped.vs_alloca_next /\
    ~(w2n addr <= i /\ i < w2n addr+type_memory_size (ArrayTV dtv (Dynamic cap))) ==>
    (i IN tf.t_mem <=> i IN tu.t_mem)` by
    (qx_gen_tac `taint_off` >> strip_tac >>
     qpat_assum `!i. i < w2n unwrapped.vs_fmp /\ _ ==> (i IN tf.t_mem <=> i IN tu.t_mem)`
       (qspec_then `taint_off` MATCH_MP_TAC) >>
     qpat_assum `taint_off < unwrapped.vs_alloca_next` mp_tac >>
     qpat_assum `unwrapped.vs_alloca_next <= w2n unwrapped.vs_fmp` mp_tac >>
     qpat_assum `~(w2n addr <= taint_off /\ _)` mp_tac >>
     qpat_assum `32 + (LENGTH xs+LENGTH ys)*type_memory_size dtv <= _` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  mp_tac (Q.INST [`s` |-> `unwrapped`,`t` |-> `finished`,`ee` |-> `rhs_state`,
    `sa` |-> `after_unwrap`,`G` |-> `Gu`,`tn` |-> `tu`,`H` |-> `hh`,
    `D` |-> `DF (hh:(bool # 256 word # type_value) list # num list)`,
    `dw` |-> `addr`,`p` |-> `MemoryPlace id path`,`dty` |-> `ArrayT elem (Dynamic cap)`,
    `dtv` |-> `ArrayTV dtv (Dynamic cap)`,`v` |-> `ArrayV (DynArrayV (xs ++ ys))`]
    (INST_TYPE [alpha |-> ``:256``] body_extend_memory_place_store_post)) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    qx_gen_tac `name` >> strip_tac >>
    qpat_assum `!x. not_fresh_at after_unwrap x ==> lookup_var x finished = _ /\ _`
      (qspec_then `name` (drule_then (fn th => REWRITE_TAC[th]))))) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "memory_post_finish"
QED

Resume body_extend_case_full[memory_post_finish]:
  BETA_TAC >>
  `finished.vs_alloca_next = unwrapped.vs_alloca_next /\
   finished.vs_allocas = unwrapped.vs_allocas` by
    (qpat_assum `finished with <|vs_vars := _; vs_memory := _;
       vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|> = unwrapped` mp_tac >>
     simp[NoAsms,venom_state_component_equality]) >>
  `gas_origin_ptr_path F (DF hh,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (gu,Gg,tg) [] (OK finished,Gf,tf)` by
    (irule gas_origin_ptr_path_trans >>
     qexistsl_tac [`Gs`,`staged_state`,`ts`] >> simp[]) >>
  extend_compiler_frame_tac >>
  extend_variable_frame_tac >>
  extend_target_path_tac >>
  extend_path_frame_tac >>
  `storage_well_formed_on cx ff (FST hh)` by
    (qpat_assum `ff = rhs_state with scopes := _` (fn eq =>
       PURE_ONCE_REWRITE_TAC[eq]) >>
     simp[storage_well_formed_on_scopes]) >>
  extend_success_lands_tac >>
  suspend "memory_post_scopes"
QED

Resume body_extend_case_full[memory_post_scopes]:
  `MAP FDOM mid.scopes = MAP FDOM es.scopes` by
    (`eval_base_place cx t gas_target = (INL (PlaceR (MemoryPlace id path)),mid)`
       by (PURE_ONCE_REWRITE_TAC[cj 1 eval_base_place_reference_bridge] >>
           qexists_tac `src` >> first_assum ACCEPT_TAC) >>
     qpat_assum `eval_base_place cx t gas_target = _`
       (mp_tac o MATCH_MP eval_base_place_preserves_scopes_dom) >>
     simp[NoAsms,Abbr `gas_target`,EQ_SYM_EQ]) >>
  `MAP FDOM rhs_state.scopes = MAP FDOM mid.scopes` by
    (qpat_assum `eval_expr cx e (mid with gas_obs := _) = (INL tv,rhs_state)`
       (mp_tac o MATCH_MP eval_expr_preserves_scopes_dom) >>
     simp[NoAsms,EQ_SYM_EQ]) >>
  `MAP FDOM ff.scopes = MAP FDOM es.scopes` by
    (qpat_assum `write_place _ _ _ rhs_state = (INL (),ff)`
       (mp_tac o MATCH_MP write_place_scopes_dom) >> simp[]) >>
  `lo <= unwrapped.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF hh) lo d cenv cx rhs_state Gu tu unwrapped`
       (ACCEPT_TAC o cj 8 o REWRITE_RULE [ghost_inv_at_def])) >>
  `ctor_immutable_kept lo [] cenv cx unwrapped tu finished tf` by
    (simp_tac bool_ss [ctor_immutable_kept_def,listTheory.MEM] >>
     qx_genl_tac [`imm_owner`,`imm_id`,`imm_off`,`imm_ty`,`imm_tv`] >> strip_tac >>
     `imm_off + type_memory_size imm_tv <= w2n addr /\
      imm_off + type_memory_size imm_tv <= unwrapped.vs_alloca_next` by
       (conj_tac >> irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `lo` >> simp[]) >>
     conj_tac
     >- (qpat_assum `!a n. _ ==> mem_bytes_at a n finished.vs_memory = _`
           (qspecl_then [`imm_off`,`type_memory_size imm_tv`] MATCH_MP_TAC) >> simp[]) >>
     qx_gen_tac `i` >> strip_tac >>
     `i < unwrapped.vs_alloca_next /\ i < w2n addr` by
       (map_every (fn fact => qpat_assum fact mp_tac)
          [`i < imm_off + type_memory_size imm_tv`,`imm_off + type_memory_size imm_tv <= w2n addr`,
           `imm_off + type_memory_size imm_tv <= unwrapped.vs_alloca_next`] >>
        POP_ASSUM_LIST kall_tac >> decide_tac) >>
     qpat_assum `!i. i < unwrapped.vs_alloca_next /\ _ ==> (i IN tf.t_mem <=> i IN tu.t_mem)`
       (qspec_then `i` mp_tac) >>
     simp[] >> qpat_assum `i < w2n addr` mp_tac >> simp[]) >>
  extend_ordinary_ctor_frame_tac >>
  qpat_assum `ctor_immutable_kept lo (stmts_accesses cenv.ce_modules [Extend t e]) cenv cx s0 tn0 finished tf`
    (fn th => simp_tac bool_ss [th]) >>
  extend_return_buffer_tac >> extend_ordinary_alloca_frame_tac
QED

val extend_immutable_site_prefix_tac =
  qpat_assum `!pre pv sel rest. pre ++ (pv,sel)::rest = sites ==> _`
    (qspecl_then [`pre`,`pv`,`sel`,`suffix`] (fn rule =>
      qpat_assum `pre ++ [(pv,sel)] ++ suffix = sites`
        (qx_choosel_then [`prefix`,`path_tail`] (map_every assume_tac o CONJUNCTS) o
         MATCH_MP rule o PURE_REWRITE_RULE [GSYM APPEND_ASSOC,APPEND])))

val extend_immutable_site_descriptor_tac =
  disch_then (qx_choosel_then
    [`site_owner`,`site_id`,`site_path`,`site_ty`,`itv`,`etv`,`bd`,`i`,
     `pre_capture`,`post_capture`,`child`]
    (map_every assume_tac o CONJUNCTS))

val extend_immutable_site_root_tac =
  `site_owner = place_src /\ site_id = place_id /\ site_path = prefix` by
    (qpat_assum `(pv,sel) = (PlaceR (ImmutablePlace site_owner site_id site_path),_)`
       mp_tac >>
     qpat_assum `pv = PlaceR (ImmutablePlace place_src place_id prefix)`
       (fn eq => simp[NoAsms,eq])) >>
  qpat_x_assum `site_owner = place_src` SUBST_ALL_TAC >>
  qpat_x_assum `site_id = place_id` SUBST_ALL_TAC >>
  qpat_x_assum `site_path = prefix` SUBST_ALL_TAC >>
  `owner = place_src /\ root_id = place_id` by
    (qpat_assum `target_root t = TopLevelNameTarget (place_src,place_id)` mp_tac >>
     qpat_assum `target_root t = TopLevelNameTarget (owner,root_id)`
       (fn eq => simp[NoAsms,eq])) >>
  qpat_x_assum `owner = place_src` SUBST_ALL_TAC >>
  qpat_x_assum `root_id = place_id` SUBST_ALL_TAC

val extend_immutable_site_value_tac =
  `env_consistent env cx rhs_state` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
       (ACCEPT_TAC o MATCH_MP expr_sim_inv_mods_env)) >>
  `site_ty = root_ty` by
    (`cenv.ce_module_var_type (place_src,place_id) = SOME root_ty` by
       (match_mp_tac (Q.INST [`mods` |-> `cenv.ce_modules`, `exps` |-> `exps`,
          `active` |-> `cenv.ce_module`, `tops` |-> `tops`, `ctx` |-> `ctx`,
          `es` |-> `rhs_state`, `env` |-> `env`, `cx` |-> `cx`]
          body_inv_bare_global_type_mods) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `cenv.ce_module_var_type (place_src,place_id) = SOME root_ty` mp_tac >>
     qpat_assum `cenv.ce_module_var_type (place_src,place_id) = SOME site_ty`
       (fn eq => simp[NoAsms,eq])) >>
  qpat_x_assum `site_ty = root_ty` SUBST_ALL_TAC

val extend_immutable_site_lookup_tac =
  drule_all_then (qx_choosel_then [`imms`,`iv`] (map_every assume_tac o CONJUNCTS))
    tuple_immutable_source_lookup >>
  `state_well_typed rhs_state` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ rhs_state`
       (ACCEPT_TAC o cj 2 o REWRITE_RULE [expr_sim_inv_mods_def])) >>
  drule_all_then assume_tac state_well_typed_immutables_ALOOKUP >>
  drule_all_then (map_every assume_tac o CONJUNCTS)
    imms_well_typed_get_source_immutables

val extend_immutable_site_read_tac =
  `?av. evaluate_subscripts itv iv prefix = INL (ArrayV av) /\
        value_has_type (ArrayTV etv bd) (ArrayV av)` by
    (`?v. evaluate_subscripts itv iv prefix = INL v` by
       (match_mp_tac (Q.INST [`cx` |-> `cx`, `ee` |-> `rhs_state`, `owner` |-> `place_src`,
          `id` |-> `place_id`, `imms` |-> `imms`, `pre` |-> `pre`]
          (Q.SPECL [`prefix`, `ArrayTV etv bd`] bodyAppendNestedReceiverTheory.extend_immutable_recheck_path)) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `value_has_type (ArrayTV etv bd) v` by
       (match_mp_tac (Q.SPECL [`prefix`,`itv`,`iv`,`ArrayTV etv bd`,`v`]
           vyperPlaceStatePreservationTheory.evaluate_subscripts_type) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `value_has_type (ArrayTV etv bd) v` mp_tac >>
     Cases_on `v` >> simp[NoAsms,Once value_has_type_def] >>
     strip_tac >>
     rename1 `evaluate_subscripts itv iv prefix = INL (ArrayV array_contents)` >>
     qexists_tac `array_contents` >> rpt conj_tac >> first_assum ACCEPT_TAC)

val extend_immutable_site_subst_tac =
  `(pv,sel) = (PlaceR (ImmutablePlace place_src place_id prefix),ValueSubscript (IntV i))` by
    first_assum ACCEPT_TAC >>
  qpat_x_assum `(pv,sel) = (PlaceR (ImmutablePlace place_src place_id prefix),ValueSubscript _)`
    (CONJUNCTS_THEN SUBST_ALL_TAC o PURE_REWRITE_RULE [pairTheory.PAIR_EQ])

Resume body_extend_case_full[immutable_guard_callbacks]:
  `!pre pv sel suffix. pre ++ (pv,sel)::suffix = sites ==>
     ?prefix path_tail. pv = PlaceR (ImmutablePlace place_src place_id prefix) /\
     path = prefix ++ sel::path_tail /\
     !q v qs. prefix = q ++ ValueSubscript v::qs ==>
       MEM (PlaceR (ImmutablePlace place_src place_id q),ValueSubscript v) pre` by
    (rpt gen_tac >> strip_tac >>
     `sites = src` by
       (qpat_assum `pre ++ (pv,sel)::suffix = sites` mp_tac >>
        simp_tac bool_ss [Abbr `sites`] >>
        Cases_on `overlap` >> simp[NoAsms,APPEND_eq_NIL]) >>
     qpat_assum `Abbrev (p = ImmutablePlace place_src place_id path)` (fn p_eq =>
       qpat_assum `eval_target_reference cx t gas_target = (INL (PlaceR p,src),mid)`
         (mp_tac o cj 2 o MATCH_MP (SPEC_ALL bodyAppendNestedReceiverTheory.extend_immutable_reference_order) o
          PURE_REWRITE_RULE [PURE_REWRITE_RULE [markerTheory.Abbrev_def] p_eq])) >>
     disch_then (qspecl_then [`pre`,`pv`,`sel`,`suffix`] MATCH_MP_TAC) >>
     qpat_assum `sites = src` (SUBST1_TAC o SYM) >>
     qpat_assum `pre ++ (pv,sel)::suffix = sites` (ACCEPT_TAC o SYM)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
  >- suspend "immutable_fixed_guard" >>
  suspend "immutable_dynamic_guard"
QED

Resume body_extend_case_full[immutable_fixed_guard]:
  qx_genl_tac [`pre`,`pv`,`sel`,`suffix`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  extend_immutable_site_prefix_tac >>
  qpat_assum `guard_rel (pv,sel) NONE` mp_tac >>
  simp_tac bool_ss [Abbr `guard_rel`] >>
  qpat_assum `(\sb G tn t site tag. _) = C` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  BETA_TAC >> disch_then DISJ_CASES_TAC
  >- suspend "immutable_fixed_array_guard" >> suspend "immutable_tuple_guard"
QED

Resume body_extend_case_full[immutable_fixed_array_guard]:
  qpat_x_assum `?site_owner site_id site_path site_ty itv etv bd i initial final child. _` mp_tac >>
  extend_immutable_site_descriptor_tac >>
  extend_immutable_site_root_tac >>
  extend_immutable_site_value_tac >>
  extend_immutable_site_lookup_tac >>
  extend_immutable_site_read_tac >>
  extend_immutable_site_subst_tac >>
  Cases_on `bd` >>
  qpat_x_assum `case _ of Fixed _ => _ | Dynamic _ => _` (mp_tac) >>
  simp[NoAsms]
  >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (qx_choose_then `msg` mp_tac) bodyAppendNestedReceiverTheory.extend_immutable_recheck_index >>
  rename1 `value_has_type (ArrayTV etv (Fixed bound)) (ArrayV av)` >>
  qpat_assum `value_has_type (ArrayTV etv (Fixed bound)) (ArrayV av)` mp_tac >>
  qpat_assum `Num i < bound` (fn bound_ok =>
    Cases_on `av` >>
    simp[NoAsms,value_has_type_def,vyperValueOperationTheory.array_length_def,bound_ok])
QED

Resume body_extend_case_full[immutable_tuple_guard]:
  qpat_x_assum `?site_owner site_id site_path site_ty itv tvs i initial final child. _` mp_tac >>
  disch_then (qx_choosel_then
    [`site_owner`,`site_id`,`site_path`,`site_ty`,`itv`,`tvs`,`i`,
     `pre_capture`,`post_capture`,`child`]
    (map_every assume_tac o CONJUNCTS)) >>
  extend_immutable_site_root_tac >>
  extend_immutable_site_value_tac >>
  extend_immutable_site_lookup_tac >>
  extend_immutable_site_subst_tac >>
  `?v. evaluate_subscripts itv iv prefix = INL v` by
    (match_mp_tac (Q.INST [`cx` |-> `cx`, `ee` |-> `rhs_state`, `owner` |-> `place_src`,
       `id` |-> `place_id`, `imms` |-> `imms`, `pre` |-> `pre`]
       (Q.SPECL [`prefix`, `TupleTV tvs`] bodyAppendNestedReceiverTheory.extend_immutable_recheck_path)) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `value_has_type (TupleTV tvs) v` by
    (irule vyperPlaceStatePreservationTheory.evaluate_subscripts_type >>
     qexistsl_tac [`iv`,`prefix`,`itv`] >> simp[]) >>
  `?vs. v = ArrayV (TupleV vs) /\ LENGTH vs = LENGTH tvs` by
    (qpat_assum `value_has_type (TupleTV tvs) v` mp_tac >>
     Cases_on `v` >> simp[NoAsms,value_has_type_def] >>
     rename1 `ArrayV av` >> Cases_on `av` >>
     simp[NoAsms,value_has_type_def,values_have_types_length]) >>
  qpat_x_assum `v = ArrayV (TupleV vs)` SUBST_ALL_TAC >>
  map_every (fn fact => qpat_assum fact mp_tac)
    [`ALOOKUP rhs_state.immutables cx.txn.target = SOME imms`,
     `FLOOKUP (get_source_immutables place_src imms) place_id = SOME (itv,iv)`,
     `subscripts_type itv prefix = SOME (TupleTV tvs)`,
     `evaluate_subscripts itv iv prefix = INL (ArrayV (TupleV vs))`,
     `LENGTH vs = LENGTH tvs`, `0 <= i`, `Num i < LENGTH tvs`] >>
  POP_ASSUM_LIST kall_tac >> rpt disch_tac >>
  simp[recheck_target_index_def,extend_place_def,place_type_value_def,read_place_def,
       get_immutables_def,get_address_immutables_def,ignore_bind_def,bind_def,return_def,
       lift_option_type_def,lift_sum_def,evaluate_subscripts_def,
       vyperValueOperationTheory.array_index_def,oEL_THM]
QED

Resume body_extend_case_full[storage_post_finite]:
  `extend_array_place cx (StoragePlace tr slot (ArrayTV dtv (Dynamic cap)))
      (ArrayV (DynArrayV ys)) rhs_state = (INL (),ff)` by
    (qpat_assum `!tail. extend_array_place cx (StoragePlace tr slot _) _ _ = _`
       (qspec_then `[]` mp_tac) >>
     `rhs_state with gas_obs := [] = rhs_state /\ ff with gas_obs := [] = ff` by
       simp[evaluation_state_component_equality] >>
     qpat_assum `rhs_state with gas_obs := [] = rhs_state` SUBST1_TAC >>
     qpat_assum `ff with gas_obs := [] = ff` SUBST1_TAC >>
     simp[NoAsms]) >>
  `storage_well_formed_on cx rhs_state (FST hh)` by
    (qpat_assum `!h. valid_horizon _ _ h rhs_state.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
       (qspec_then `hh` (drule_then (ACCEPT_TAC o cj 2)))) >>
  match_mp_tac (Q.INST [`regions` |-> `FST (hh:(bool # 256 word # type_value) list # num list)`,
    `cx` |-> `cx`, `st` |-> `rhs_state`, `st'` |-> `ff`,
    `b` |-> `tr`, `slot` |-> `slot`, `etv` |-> `dtv`, `n` |-> `cap`,
    `root` |-> `hh_slot`, `tv` |-> `hh_type`, `path` |-> `hh_path`,
    `delta` |-> `hh_offset`, `vs` |-> `ys`, `res` |-> `INL ():unit + exception`]
    extend_subregion_preserves_on) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume body_extend_case_full[immutable_dynamic_guard]:
  qx_genl_tac [`pre`,`pv`,`sel`,`suffix`,`h`,`rest`,`a`,`shadow_a`,`current`,`J`,`tf`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  extend_immutable_site_prefix_tac >>
  `!x w. not_fresh_at sm x /\ lookup_var x u = SOME w ==> lookup_var x current = SOME w` by
    (qpat_assum `typed_copy_state_frame sm 0 0 u current`
       (mp_tac o cj 2 o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,lookup_var_def]) >>
  `C a J tf current (pv,sel) (SOME h)` by
    (qpat_assum `!a b G tn t J tf u site tag. _ ==> C _ _ _ _ _ _`
       (qspecl_then [`sm`,`a`,`Gr`,`trhs`,`u`,`J`,`tf`,`current`,`(pv,sel)`,`SOME h`]
         MATCH_MP_TAC) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     qpat_assum `guard_rel (pv,sel) (SOME h)` mp_tac >>
     simp_tac bool_ss [Abbr `guard_rel`]) >>
  qpat_assum `C a J tf current (pv,sel) (SOME h)` mp_tac >>
  qpat_assum `(\sb G tn t site tag. _) = C` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  BETA_TAC >> simp_tac bool_ss [optionTheory.NOT_SOME_NONE] >>
  extend_immutable_site_descriptor_tac >>
  extend_immutable_site_root_tac >>
  extend_immutable_site_value_tac >>
  extend_immutable_site_lookup_tac >>
  extend_immutable_site_read_tac >>
  extend_immutable_site_subst_tac >>
  Cases_on `bd` >>
  qpat_x_assum `case _ of Fixed _ => _ | Dynamic _ => _` mp_tac >>
  simp[NoAsms,Abbr `loc`] >>
  rename1 `subscripts_type itv prefix = SOME (ArrayTV etv (Dynamic bound))` >>
  disch_then (qx_choosel_then [`bop`,`iop`,`off`,`k`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `h = (bop,iop,LocCode)` SUBST_ALL_TAC >>
  suspend "immutable_dynamic_view"
QED

Resume body_extend_case_full[immutable_dynamic_view]:
  mp_tac (Q.INST [`a` |-> `sm`, `q` |-> `a`, `s` |-> `u`, `t` |-> `current`,
    `G` |-> `Gr`, `Gf` |-> `J`, `tn` |-> `trhs`, `tf` |-> `tf`,
    `es` |-> `rhs_state`, `cenv` |-> `cenv`, `cx` |-> `cx`,
    `ctx` |-> `ctx`, `func` |-> `func`, `lo` |-> `lo`, `d` |-> `d`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:num # num``] bodyAppendNestedReceiverTheory.append_recheck_rebase)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `!h. _ ==> stmt_state_rel h ctx func cenv cx rhs_state current`
    (fn step => qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state u`
      (assume_tac o MATCH_MP step)) >>
  qpat_assum `!D. _ ==> ghost_inv_at D lo d cenv cx rhs_state J tf current`
    (fn step => qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state Gr trhs u`
      (assume_tac o MATCH_MP step)) >>
  qpat_assum `typed_copy_state_frame sm 0 0 u current`
    (map_every assume_tac o CONJUNCTS o MATCH_MP bodyAppendNestedReceiverTheory.append_recheck_allocas_frame) >>
  `lo <= current.vs_alloca_next /\ allocas_from lo current` by
    (qpat_assum `ghost_inv_at (DF H) lo d cenv cx rhs_state J tf current`
       (fn th => let val parts = REWRITE_RULE [ghost_inv_at_def] th
                 in ACCEPT_TAC (CONJ (cj 8 parts) (cj 7 parts)) end)) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp current` by simp[] >>
  drule_all_then (qx_choose_then `xs` (map_every assume_tac o CONJUNCTS))
    (Q.INST [`s` |-> `current`, `G` |-> `J`, `tn` |-> `tf`,
      `path` |-> `prefix`, `v` |-> `ArrayV av`, `lo` |-> `lo`]
      bodyAppendNestedReceiverTheory.extend_immutable_array_view) >>
  suspend "immutable_dynamic_test"
QED

Resume body_extend_case_full[immutable_dynamic_test]:
  `LENGTH xs <= bound` by
    (qpat_assum `value_has_type (ArrayTV etv (Dynamic bound)) (ArrayV av)` mp_tac >>
     qpat_assum `ArrayV av = ArrayV (DynArrayV xs)` SUBST1_TAC >>
     simp[NoAsms,Once value_has_type_def]) >>
  `well_formed_type_value (ArrayTV etv (Dynamic bound))` by
    (match_mp_tac (Q.SPECL [`prefix`,`itv`,`ArrayTV etv (Dynamic bound)`]
       vyperPlaceStatePreservationTheory.subscripts_type_well_formed) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `bound < dimword (:256)` by
    (qpat_assum `well_formed_type_value (ArrayTV etv (Dynamic bound))` mp_tac >>
     simp[NoAsms,well_formed_type_value_def]) >>
  `LENGTH xs < dimword (:256) /\ Num i < dimword (:256)` by
    (map_every (fn fact => qpat_assum fact mp_tac)
       [`LENGTH xs <= bound`,`Num i < bound`,`bound < dimword (:256)`] >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `w2n (n2w (Num i):bytes32) = Num i /\
   w2n (n2w (LENGTH xs):bytes32) = LENGTH xs` by simp[wordsTheory.w2n_n2w] >>
  `off+k+32 <= lo` by
    (`32 <= type_memory_size (ArrayTV etv (Dynamic bound))` by
       simp[type_memory_size_def] >>
     qpat_assum `off+k+type_memory_size (ArrayTV etv (Dynamic bound)) <= lo` mp_tac >>
     qpat_assum `32 <= type_memory_size (ArrayTV etv (Dynamic bound))` mp_tac >>
     POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `(lo:num) <> 0` by
    (qpat_assum `off+k+32 <= lo` mp_tac >> POP_ASSUM_LIST kall_tac >> decide_tac) >>
  `immutable_base_zero cenv current` by
    (qpat_assum `stmt_state_rel H ctx func cenv cx rhs_state current`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_immutable_base_zero)) >>
  `!region. cenv.ce_imm_alloca = SOME region ==>
     eval_operand region current = SOME 0w /\ copy_old_operand a region /\
     op_taint tf region = {} /\ op_prov J region = NONE` by
    (gen_tac >> strip_tac >>
     match_mp_tac (Q.INST [`lo` |-> `lo`, `D` |-> `DF (H:(bool # 256 word # type_value) list # num list)`, `d` |-> `d`,
       `cx` |-> `cx`, `ee` |-> `rhs_state`, `ce` |-> `cenv`,
       `su` |-> `a`, `tn` |-> `tf`, `G` |-> `J`, `t` |-> `current`]
       (INST_TYPE [alpha |-> ``:num # num``] saved_ctor_immutable_operand)) >>
     asm_rewrite_tac[]) >>
  `!x. iop = Var x ==> not_fresh_at a x` by
    (qpat_assum `copy_old_operand a iop` mp_tac >>
     Cases_on `iop` >> simp[NoAsms,exprSimCopyTheory.copy_old_operand_def]) >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at a x` by
    (rpt gen_tac >> strip_tac >>
     match_mp_tac (Q.INST [`sa` |-> `sm`] compiler_ci_mono_not_fresh) >>
     simp[]) >>
  suspend "immutable_dynamic_cut"
QED

Resume body_extend_case_full[immutable_dynamic_cut]:
  drule_all_then (qx_choose_then `msg` mp_tac)
    (Q.INST [`ee` |-> `rhs_state`, `owner` |-> `place_src`, `id` |-> `place_id`,
      `path` |-> `prefix`, `av` |-> `av`, `i` |-> `i`]
      bodyAppendNestedReceiverTheory.extend_immutable_recheck_index) >>
  `av = DynArrayV xs` by
    (qpat_assum `ArrayV av = ArrayV (DynArrayV xs)` mp_tac >> simp[NoAsms]) >>
  qpat_assum `av = DynArrayV xs` (fn av_eq =>
    simp[NoAsms,av_eq,vyperValueOperationTheory.array_length_def]) >>
  disch_tac >>
  mp_tac (Q.INST [`s` |-> `current`, `G` |-> `J`, `tn` |-> `tf`,
    `a` |-> `a`, `shadow_a` |-> `shadow_a`, `sf` |-> `sr`, `shadow_sf` |-> `shadow_sr`,
    `ctx` |-> `ctx`, `cenv` |-> `cenv`, `func` |-> `func`, `shadow_func` |-> `shadow_func`,
    `sd` |-> `T`, `rest` |-> `rest`, `lo` |-> `lo`, `d` |-> `d`, `PG` |-> `PG`,
    `explicit` |-> `gas_explicit_sites ctx shadow_ctx`, `cx` |-> `cx`, `es` |-> `rhs_state`,
    `bop` |-> `bop`, `iop` |-> `iop`, `w` |-> `n2w (off+k):bytes32`,
    `iw` |-> `n2w (Num i):bytes32`, `n` |-> `LENGTH (xs:value list)`]
    (INST_TYPE [alpha |-> ``:256``,beta |-> ``:num # num``] bodyAppendNestedReceiverTheory.extend_recheck_code_head)) >>
  (impl_tac >-
    (asm_rewrite_tac[] >> conj_tac >- simp[arithmeticTheory.ADD_COMM] >>
     qpat_assum `tf.t_mem = trhs.t_mem` (fn same =>
       qpat_assum `mem_word_taint tf.t_mem (off+k) = {}`
         (ACCEPT_TAC o PURE_REWRITE_RULE [same])))) >>
  disch_then (qx_choosel_then [`q`,`shadow_q`] (map_every assume_tac o CONJUNCTS)) >>
  Cases_on `Num i < LENGTH xs`
  >- suspend "immutable_dynamic_pass" >>
  suspend "immutable_dynamic_abort"
QED

Resume body_extend_case_full[immutable_dynamic_pass]:
  qpat_assum `Num i < LENGTH xs` (fn cmp =>
    qpat_assum `w2n (n2w (Num i):bytes32) = Num i` (fn idx_eq =>
      qpat_assum `w2n (n2w (LENGTH xs):bytes32) = LENGTH xs` (fn len_eq =>
        qpat_assum `if w2n (n2w (Num i):bytes32) < _ then _ else _`
          (mp_tac o SIMP_RULE (srw_ss()) [idx_eq,len_eq,cmp])))) >>
  disch_then (qx_choosel_then [`checked`,`Gn`,`tk`] (map_every assume_tac o CONJUNCTS)) >>
  DISJ1_TAC >>
  qexistsl_tac [`q`,`shadow_q`,`checked`,`Gn`,`tk`] >>
  `!x. not_fresh_at a x ==> FLOOKUP Gn x = FLOOKUP J x /\
    op_taint tk (Var x) = op_taint tf (Var x)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!x. not_fresh_at a x ==> not_fresh_at q x /\ _`
       (drule_then (fn th => ACCEPT_TAC (CONJ (cj 3 th) (cj 4 th))))) >>
  mp_tac (Q.INST [`a` |-> `sm`, `b` |-> `a`, `c` |-> `q`, `s` |-> `u`,
    `t` |-> `current`, `u` |-> `checked`, `G0` |-> `Gr`, `G1` |-> `J`, `G2` |-> `Gn`,
    `tn0` |-> `trhs`, `tn1` |-> `tf`, `tn2` |-> `tk`]
    (INST_TYPE [alpha |-> ``:num # num``] bodyAppendNestedReceiverTheory.append_recheck_frame_trans)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  simp[]
QED

Resume body_extend_case_full[immutable_dynamic_abort]:
  qpat_assum `~(Num i < LENGTH xs)` (fn cmp =>
    qpat_assum `w2n (n2w (Num i):bytes32) = Num i` (fn idx_eq =>
      qpat_assum `w2n (n2w (LENGTH xs):bytes32) = LENGTH xs` (fn len_eq =>
        qpat_assum `if w2n (n2w (Num i):bytes32) < _ then _ else _`
          (mp_tac o SIMP_RULE (srw_ss()) [idx_eq,len_eq,cmp])))) >>
  disch_then (qx_choosel_then [`aborted`,`Gn`,`tk`] assume_tac) >>
  DISJ2_TAC >>
  qexistsl_tac [`aborted`,`Gn`,`tk`] >> simp[]
QED

Finalise body_extend_case_full
