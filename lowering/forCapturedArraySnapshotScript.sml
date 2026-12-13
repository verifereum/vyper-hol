(* Snapshot continuation of an array For, at the actual expression cut. *)
Theory forCapturedArraySnapshot
Ancestors
  compileUnit
  vyperSubscriptOverlap[qualified]
  exprBodyPreProps forArraySnapshotCutMods forCapturedArraySnapshotAssemble
  bodyFullForNonslotReachedLength[qualified]
  bodyFullForArrayComposeMods
  bodyAugGuardedPrefixMods gasOutcomeFullBindMods gasOutcomeFullCompose gasExemptCertMods
  bodyFullForExprCut bodyFullForArray bodyFullForArrayRound bodyFullIfExpReach
  bodyFullShared bodyFullTargetArrayLoad ptrDiscipline
  gasOutcomeFullGuarded gasExemptCert reasonEndpointResourcesPtr
  bodySimFull bodySim vyperInterpreter vyperState vyperTyping vyperValueOperation
  vyperStorageFootprint vyperStorageTrace exprSimSource exprSimHyps loweringPosts
  vyperAST vyperValue vyperTypeValues
  exprSimProps exprSimOperands exprSimCopy exprSimBopRestWordLoads exprSimMemorySource
  exprLoweringProps compileEnv context emitHelper stmtLowering
  fragExec fragGasOriginPtr fragGasMode stmtSimDefs stmtSimProps haltExitProj
  gasContext gasOutcomeFull bodyPtrDefs bodyMemoryDefs exprSimMemDefs
  venomState venomInst venomExecSemantics list arithmetic words
  supportedStmts bodyFullPreds bodyFullShadowBodyInv
  bodyInvSplit[qualified] bodyFullPostsMods[qualified] bodyFullPredsMods[qualified]
  gasOutcomeFullMods[qualified]
  vyperTypeContract[qualified,ignore_grammar]
  supportedExprTraverse[qualified,ignore_grammar]
Libs monadsyntax

Theorem snapshot_read:
  expr_body_pre c cx env e start /\ eval_expr cx e start = (INL rv,em) /\
  expr_type e = ArrayT typ bd /\ evaluate_type (get_tenv cx) typ = SOME tyv /\
  vv_post H ctx func c cx e es sa se s0 em rv vv u /\
  ((?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) ==>
  evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV tyv bd) /\
  ?av xs. read_result cx rv em = (INL (ArrayV av),em) /\
    value_has_type (ArrayTV tyv bd) (ArrayV av) /\
    extract_elements (ArrayTV tyv bd) (ArrayV av) = SOME xs /\
    (rv = Value (ArrayV av) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
      (INL (MAP Value xs),em with gas_obs := tail)) /\
    (!tr slot etv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV etv b))) /\
    LENGTH xs <= bound_length bd
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `expr_body_pre_mods [(NONE,cx_tops cx)] c cx env e start` by
    fs[exprSimHypsDefsTheory.expr_body_pre_split_def] >>
  drule_all forArraySnapshotLengthModsTheory.snapshot_read_mods >>
  simp[]
QED

Theorem snapshot_location:
  expr_body_pre c cx env e es /\ expr_type e = ArrayT typ bd /\
  vv_post H ctx func c cx e es sa se s0 em rv vv u /\
  (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
       ~is_bytestring_type (post_value_type c e) ==>
       vv_own c cx (post_value_type c e) sa se em rv vv u /\
       (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)) /\
  (rv = Value (ArrayV av) \/ ?src name path. rv = PlaceR (ImmutablePlace src name path)) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) ==>
  (loc = LocMemory \/ loc = LocCode) /\ (loc = LocMemory ==> rv = Value (ArrayV av))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `expr_body_pre_mods [(NONE,cx_tops cx)] c cx env e es` by
    fs[exprSimHypsDefsTheory.expr_body_pre_split_def] >>
  drule_all forArraySnapshotLengthModsTheory.snapshot_location_mods >>
  simp[]
QED

Theorem for_array_snapshot_length_setup:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty
    (gas_shadow_stmt (For id typ (Array e) n loop_body)) sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  compile_expr (gas_shadow_env T c) (expr_type e) (gas_shadow_expr e) sha = (vv,she) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  body_inv tops ctx c cx /\ shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  vyperTypeContract$stmt_loop_calls_ok [(NONE,tops)] (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\ ci_mono sa se /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre c cx env e es /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func c cx es s0) /\
  ((?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) /\
  (!av. read_result cx rv em = (INL (ArrayV av),em) ==>
     for_nonslot_code_frame mods c cx env ctx func id e loop_body
       (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv av em u) ==>
  ?she0 loc len_op sl bc saD saA xd capacity aidItem
   entry cond bod incr exit idx invalid valid done_var next_var
   sa' stride off_op sm sum_op sn addr saCopy sbCopy sbBody sj shadow_sbCopy shadow_sbBody
   av xs vs tL GL tnL.
    for_nonslot_layout (c,id,typ,e,typ,bd,ret_ty,loop_body) (func,shadow_func)
      (sa,vv,se,sha,she0,loc,len_op,sl) (bc,saD,saA,xd,capacity,aidItem)
      (entry,cond,bod,incr,exit,idx,invalid,valid,done_var,next_var)
      (sa',stride,off_op,sm,sum_op,sn,addr,saCopy,sbCopy)
      (sbBody,sj,sb,shadow_sbCopy,shadow_sbBody) /\
    body_const_cells_agree [(NONE,tops)] cx env em /\
    (!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    ~u.vs_halted /\ em with gas_obs := [] = em /\
    (!D. gas_origin_ptr_path (D,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (u,Gu,tu) [] (OK tL,GL,tnL)) /\
    vs = MAP Value xs /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
      (INL vs,em with gas_obs := tail)) /\
    array_iterator_results cx (expr_type e) rv em = (INL vs,em) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV tyv bd) /\
    read_result cx rv em = (INL (ArrayV av),em) /\
    value_has_type (ArrayTV tyv bd) (ArrayV av) /\
    extract_elements (ArrayTV tyv bd) (ArrayV av) = SOME xs /\
    (loc = LocMemory \/ loc = LocCode) /\
    (loc = LocMemory ==> rv = Value (ArrayV av) \/ ?name path. rv = PlaceR (MemoryPlace name path)) /\
    (!name path. rv = PlaceR (MemoryPlace name path) ==>
       runtime_place_typed cx em (MemoryPlace name path) (ArrayTV tyv bd)) /\
    (!name path. rv = PlaceR (MemoryPlace name path) ==>
       ?ent. lookup_scopes name em.scopes = SOME ent /\
         evaluate_subscripts ent.type ent.value path = INL (ArrayV av)) /\
    for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em tL /\
    (!fn inst t. frag_reachable ctx func tL fn inst t ==> dalloca_fmp_headroom inst t) /\
    return_buf_sep d c em tL /\
    eval_operand len_op tL = SOME (n2w (LENGTH vs)) /\ op_taint tnL len_op = {} /\
    op_prov GL len_op = NONE /\ ~tL.vs_halted /\ tL.vs_current_bb = sl.cs_current_bb /\
    tL.vs_inst_idx = LENGTH sl.cs_current_insts /\
    alloca_history func tL /\ (ctx_has_dalloca ctx ==> allocas_below_fmp tL) /\ allocas_from lo tL /\
    s0.vs_alloca_next <= tL.vs_alloca_next /\ alloca_frame c es sa s0 c em tL /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP tL.vs_allocas aid = SOME b) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x tL = SOME w) /\
    ghost_kept_at lo c es sa G0 tn0 s0 GL tnL /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
       stmt_state_rel H ctx func c cx em tL /\ storage_well_formed_on cx em (FST H) /\
       ghost_inv_at (DF H) lo d c cx em GL tnL tL) /\
    vv_post (storage_trace_horizon em.storage_trace) ctx func c cx e es sa se s0 em rv vv tL /\
    vv_store_bound cx (post_value_type c e) (lowered_value_type c e) em rv vv tL /\
    ptr_vv_ok cx (post_value_type c e) rv vv em GL tnL tL /\
    (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      vv_own c cx (post_value_type c e) sa se em rv vv tL /\
      (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)) /\
    (c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
      !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
        eval_operand (vv_operand vv) tL = SOME w ==>
        w2n w + type_memory_size rt <= lo /\
        (!mem. mem_agree_outside tnL.t_mem tL.vs_memory mem ==>
            val_in_memory rt (ArrayV av) (w2n w) mem)) /\
    (!ty op. vv = StackValue ty op /\ ~is_word_type (post_value_type c e) ==>
      ptr_buf_ok c e op GL tL) /\
    (!ty p. vv = LocatedValue ty p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok c e p.ptr_operand GL tL)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all_then (qx_choosel_then [`vv0`,`se0`,`she0`,`loc`,`len_op`,`sl`] assume_tac)
    (Q.INST [`sty` |-> `typ`] for_nonslot_array_layout_full) >>
  qpat_x_assum `?bc. _` strip_assume_tac >>
  `compile_expr c (expr_type e) e sa = (vv0,se0) /\
   loc = (case vv_location vv0 of NONE => LocMemory | SOME l => l) /\
   (case bd of Fixed cnt => comp_return (Lit (n2w cnt))
       | Dynamic _ => compile_ptr_load c.ce_is_ctor c.ce_imm_alloca loc
                        (vv_operand vv0)) se0 = (len_op,sl) /\ fn_has_code se0 sl func` by
    (qpat_assum `for_nonslot_layout _ _ _ _ _ _ _`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [for_nonslot_layout_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `vv0 = vv /\ se0 = se` by metis_tac[pairTheory.PAIR_EQ] >>
  qpat_x_assum `vv0 = vv` SUBST_ALL_TAC >>
  qpat_x_assum `se0 = se` SUBST_ALL_TAC >>
  qabbrev_tac `H0 = storage_trace_horizon em.storage_trace` >>
  `valid_horizon cx st0 H0 em.storage_trace` by fs[Abbr `H0`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS o
      REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  qabbrev_tac `start = es with gas_obs := obs` >>
  `em with gas_obs := [] = em` by simp[vyperStateTheory.evaluation_state_component_equality] >>
  `eval_expr cx e start = (INL rv,em)` by
    (drule_all_then mp_tac (cj 1 for_array_replay_empty) >> simp[Abbr `start`]) >>
  `expr_body_pre c cx env e start` by simp[Abbr `start`] >>
  `body_const_cells_agree [(NONE,tops)] cx env em` by
    (irule body_const_cells_agree_expr >>
     qpat_assum `eval_expr cx e start = _`
       (irule_at (Pat `eval_expr _ _ _ = _`)) >>
     qpat_assum `expr_body_pre c cx env e start`
       (assume_tac o cj 2 o MATCH_MP exprBodyPrePropsTheory.expr_body_pre_static_facts) >>
     simp[Abbr `start`]) >>
  drule_all snapshot_read >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`av`,`xs`] (map_every assume_tac o CONJUNCTS))) >>
  `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u` by
    simp[] >>
  `loc = LocCode ==> !v. rv <> Value v` by
    (qpat_assum `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em _`
       (mp_tac o REWRITE_RULE [for_nonslot_code_frame_def]) >>
     rpt strip_tac >> res_tac >> gvs[]) >>
  `!ty p v. rv = Value v /\ vv = LocatedValue ty p ==>
      p.ptr_location <> LocCode` by
    (rpt strip_tac >>
     qpat_assum `loc = LocCode ==> !v. rv <> Value v` mp_tac >>
     qpat_assum `loc = case vv_location vv of NONE => LocMemory | SOME l => l` SUBST1_TAC >>
     gvs[vv_location_def]) >>
  `!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
       ~is_bytestring_type (post_value_type c e) ==>
       vv_own c cx (post_value_type c e) sa se em rv vv u /\
       (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!v. rv = Value v /\ _ ==> vv_own _ _ _ _ _ _ _ _ _ /\ _`
       (drule_all_then strip_assume_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt strip_tac >> res_tac >> gvs[]) >>
  drule_all snapshot_location >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac `INL (vs : eval_result list)` >> suspend "length"
QED

Resume for_array_snapshot_length_setup[length]:
  `!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
     (INL vs,em with gas_obs := tail)` by simp[Abbr `vs`] >>
  `array_iterator_results cx (expr_type e) rv em = (INL vs,em)` by
    drule_all_then ACCEPT_TAC (cj 2 for_array_replay_empty) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    (simp[FUN_EQ_THM,compatible_bound_def,check_def,assert_def,return_def,Abbr `vs`] >> decide_tac) >>
  `expr_body_pre_mods [(NONE,cx_tops cx)] c cx env e es` by
    fs[exprSimHypsDefsTheory.expr_body_pre_split_def] >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,cx_tops cx)]`, `saL` |-> `sl`,
    `G` |-> `Gu`, `tn` |-> `tu`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    bodyFullForNonslotReachedLengthTheory.nonslot_length_frame) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`tL`,`GL`,`tnL`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `read_result cx rv em = (INL (ArrayV av),em)` (fn eq =>
    qpat_assum `c.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v.
        _ /\ !rt w. (_ /\ eval_operand _ tL = SOME w) ==> _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq])) >>
  `!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
       ~is_bytestring_type (post_value_type c e) ==>
       vv_own c cx (post_value_type c e) sa se em rv vv tL /\
       (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!v. rv = Value v /\ _ ==> vv_own _ _ _ _ _ _ _ _ tL /\ _`
       (drule_all_then strip_assume_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt strip_tac >> res_tac >> gvs[]) >>
  suspend "round_frame"
QED

Resume for_array_snapshot_length_setup[round_frame]:
  `!fn inst t. frag_reachable ctx func tL fn inst t ==> dalloca_fmp_headroom inst t` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       metis_tac[body_inv_no_phi] >>
     qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tu) [] (OK tL,GL,tnL)`
       (qspec_then `DF H0` assume_tac) >>
     rpt strip_tac >> drule_all_then ACCEPT_TAC gas_origin_ptr_path_dalloca_fmp_headroom) >>
  `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em tL` by
    (`for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u` by
       (qpat_assum `loc = case vv_location vv of NONE => LocMemory | SOME l => l` SUBST1_TAC >> simp[]) >>
     qpat_x_assum `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u`
       (mp_tac o REWRITE_RULE [for_nonslot_code_frame_def]) >>
     `vv_place_ptr c cx em u rv vv /\ vv_place_ptr c cx em tL rv vv` by
       (conj_tac >> fs[vv_post_def]) >>
     simp[for_nonslot_code_frame_def]) >>
  suspend "package"
QED

Resume for_array_snapshot_length_setup[package]:
  `vs = MAP Value xs` by simp[Abbr `vs`] >>
  `loc = LocMemory ==> rv = Value (ArrayV av) \/ ?name path. rv = PlaceR (MemoryPlace name path)` by simp[] >>
  `!name path. rv = PlaceR (MemoryPlace name path) ==> runtime_place_typed cx em (MemoryPlace name path) (ArrayTV tyv bd)` by
    (qpat_assum `rv = Value _ \/ _` strip_assume_tac >> simp[]) >>
  `!name path. rv = PlaceR (MemoryPlace name path) ==>
    ?ent. lookup_scopes name em.scopes = SOME ent /\ evaluate_subscripts ent.type ent.value path = INL (ArrayV av)` by
    (qpat_assum `rv = Value _ \/ _` strip_assume_tac >> simp[]) >>
  `vv_post H0 ctx func c cx e es sa se s0 em rv vv tL` by simp[Abbr `H0`] >>
  qpat_assum `for_nonslot_layout _ _ _ _ _ _ _` (irule_at Any) >>
  qexistsl [`xs`,`vs`,`tnL`,`tL`,`av`,`GL`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise for_array_snapshot_length_setup

Theorem for_array_snapshot_continue_full:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty
    (gas_shadow_stmt (For id typ (Array e) n loop_body)) sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  compile_expr (gas_shadow_env T c) (expr_type e) (gas_shadow_expr e) sha = (vv,she) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  contract_inv mods exps ctx c cx /\
  module_body_inv mods c.ce_module tops c cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  vyperTypeContract$stmt_loop_calls_ok mods (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root c env)
    (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\ ci_mono sa se /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func c cx es s0) /\
  ((?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) /\
  (!av. read_result cx rv em = (INL (ArrayV av),em) ==>
     for_nonslot_code_frame mods c cx env ctx func id e loop_body
       (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv av em u) /\
  (!vs. (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em) ==>
  gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    c.ce_modules cx st0
    (bind (array_iterator_results cx (expr_type e) rv)
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body NONE items)))
    (em,u,Gu,tu) (for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb)
    (for_array_loop_exit ctx cx RetQ)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    (SPEC_ALL for_array_snapshot_length_setup_mods)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then
    [`she0`,`loc`,`len_op`,`sl`,`bc`,`saD`,`saA`,`xd`,`capacity`,`aidItem`,
     `entry`,`cond`,`bod`,`incr`,`exit`,`idx`,`invalid`,`valid`,`done_var`,`next_var`,
     `sa'`,`stride`,`off_op`,`sm`,`sum_op`,`sn`,`addr`,`saCopy`,`sbCopy`,
     `sbBody`,`sj`,`shadow_sbCopy`,`shadow_sbBody`,`av`,`xs`,`vs`,`tL`,`GL`,`tnL`]
    (map_every assume_tac o CONJUNCTS)) >>
  `body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
   gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em` by
    (qpat_assum `!vs. _ ==> body_for_full_ok_mods _ _ _ _ _ _ _ /\ _` irule >>
     simp[return_def]) >>
  pop_assum strip_assume_tac >>
  `declare_local c id typ sl = (bc,saD)` by
    (qhdtm_assum `for_nonslot_layout`
       (mp_tac o REWRITE_RULE [for_nonslot_layout_def]) >>
     rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `bc.ce_module_vars = c.ce_module_vars` by
    (drule_all_then strip_assume_tac declare_local_ptr >>
     qpat_assum `_ = (c:compile_env)` (SUBST1_TAC o SYM) >> simp[]) >>
  drule_all_then strip_assume_tac bodyFullForFactsTheory.for_body_allocation_guards >>
  mp_tac (Q.INST [`u` |-> `tL`, `Gu` |-> `GL`, `tu` |-> `tnL`,
     `sty` |-> `typ`, `fty` |-> `typ`, `dtv` |-> `tyv`, `stv` |-> `tyv`, `es0` |-> `es`,
     `sa` |-> `sa'`, `sa0` |-> `sa`, `sbExpr` |-> `se`, `saL` |-> `sl`,
     `shadow_sa0` |-> `sha`, `shadow_sbExpr` |-> `she0`]
    (SPEC_ALL for_nonslot_array_round_contracts_at)) >>
  (impl_tac >-
    (rpt (conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     conj_tac >- (qexists `obs` >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`s`,`G`,`tn`,`Inv`,`Done`] (map_every assume_tac o CONJUNCTS)) >>
  irule for_array_snapshot_outcome_from_rounds >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Done`,`G`,`GL`,`Inv`,`s`,`tL`,`tn`,`tnL`,`vs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `!a rs ee z J tz. _ ==> gas_outcome_full_mods _ _ _ _ _ (ee,z,J,tz) _ _` mp_tac >>
     simp[NoAsms,for_array_loop_exit_def,exprSimDefsTheory.halt_exit_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (simp[NoAsms,for_array_loop_post_def] >> rpt gen_tac >> strip_tac >>
     qpat_assum `!H ee G1 tn1 t. Done H ee G1 tn1 t ==> _` (drule_then strip_assume_tac) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tu) _ _` (qspec_then `DF H` ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_array_snapshot_continue_full_kept:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty
    (gas_shadow_stmt (For id typ (Array e) n loop_body)) sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  compile_expr (gas_shadow_env T c) (expr_type e) (gas_shadow_expr e) sha = (vv,she) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  contract_inv mods exps ctx c cx /\
  module_body_inv mods c.ce_module tops c cx /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  vyperTypeContract$stmt_loop_calls_ok mods (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists (unallocated_bare_global_root c env)
    (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\ ci_mono sa se /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func c cx es s0) /\
  ((?av. rv = Value (ArrayV av)) \/ (?src name path. rv = PlaceR (ImmutablePlace src name path))) /\
  (!av. read_result cx rv em = (INL (ArrayV av),em) ==>
     for_nonslot_code_frame mods c cx env ctx func id e loop_body
       (case vv_location vv of NONE => LocMemory | SOME l => l) rv vv av em u) /\
  (!vs. (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em) ==>
  gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    c.ce_modules cx st0
    (bind (array_iterator_results cx (expr_type e) rv)
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body NONE items)))
    (em,u,Gu,tu)
    (\H res ee G1 tn1 t.
      for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb H res ee G1 tn1 t /\
      ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
        c cx s0 tn0 t tn1)
    (\H res ee gt r. for_array_loop_exit ctx cx RetQ H res ee gt r /\
      (!ir t. r = IntRet ir t ==>
        ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
          c cx s0 tn0 t (SND gt)))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
    (SPEC_ALL for_array_snapshot_length_setup_mods_kept)) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then
    [`she0`,`loc`,`len_op`,`sl`,`bc`,`saD`,`saA`,`xd`,`capacity`,`aidItem`,
     `entry`,`cond`,`bod`,`incr`,`exit`,`idx`,`invalid`,`valid`,`done_var`,`next_var`,
     `sa'`,`stride`,`off_op`,`sm`,`sum_op`,`sn`,`addr`,`saCopy`,`sbCopy`,
     `sbBody`,`sj`,`shadow_sbCopy`,`shadow_sbBody`,`av`,`xs`,`vs`,`tL`,`GL`,`tnL`]
    (map_every assume_tac o CONJUNCTS)) >>
  `body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
   gas_admissible (eval_for cx tyv id loop_body NONE vs) (stmt_res_ok lctx) em` by
    (qpat_assum `!vs. _ ==> body_for_full_ok_mods _ _ _ _ _ _ _ /\ _` irule >>
     simp[return_def]) >>
  pop_assum strip_assume_tac >>
  `declare_local c id typ sl = (bc,saD)` by
    (qhdtm_assum `for_nonslot_layout`
       (mp_tac o REWRITE_RULE [for_nonslot_layout_def]) >>
     rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `bc.ce_module_vars = c.ce_module_vars` by
    (drule_all_then strip_assume_tac declare_local_ptr >>
     qpat_assum `_ = (c:compile_env)` (SUBST1_TAC o SYM) >> simp[]) >>
  drule_all_then strip_assume_tac bodyFullForFactsTheory.for_body_allocation_guards >>
  mp_tac (Q.INST [`u` |-> `tL`, `Gu` |-> `GL`, `tu` |-> `tnL`,
     `sty` |-> `typ`, `fty` |-> `typ`, `dtv` |-> `tyv`, `stv` |-> `tyv`, `es0` |-> `es`,
     `sa` |-> `sa'`, `sa0` |-> `sa`, `sbExpr` |-> `se`, `saL` |-> `sl`,
     `shadow_sa0` |-> `sha`, `shadow_sbExpr` |-> `she0`]
    (SPEC_ALL for_nonslot_array_round_contracts_at_kept)) >>
  (impl_tac >-
    (rpt (conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     conj_tac >- (qexists `obs` >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`s`,`G`,`tn`,`Inv`,`Done`] (map_every assume_tac o CONJUNCTS)) >>
  `mods = c.ce_modules` by
    (sym_tac >> drule_then ACCEPT_TAC bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  `ctor_immutable_kept lo (expr_accesses mods e) c cx s0 tn0 u tu` by
    (`valid_horizon cx st0 (storage_trace_horizon em.storage_trace) em.storage_trace` by
       fs[storage_trace_domain_def] >>
     qpat_assum `!H. valid_horizon cx st0 H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon em.storage_trace` (drule_then mp_tac)) >>
     simp[NoAsms,for_array_expr_endpoint_def] >>
     qpat_assum `mods = c.ce_modules` (pure_rewrite_tac o single) >> simp[NoAsms]) >>
  `!end_state end_taint.
     ctor_immutable_kept lo (stmts_accesses mods loop_body) c cx tL tnL end_state end_taint ==>
     ctor_immutable_kept lo (stmts_accesses c.ce_modules [For id typ (Array e) n loop_body])
       c cx s0 tn0 end_state end_taint` by
    (rpt strip_tac >>
     qpat_assum `mods = c.ce_modules` (pure_rewrite_tac o single o SYM) >>
     drule_all for_nonslot_array_loop_kept >>
     disch_then (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  irule for_array_snapshot_outcome_from_rounds_kept >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Done`,`G`,`GL`,`Inv`,`s`,`tL`,`tn`,`tnL`,`vs`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (rpt gen_tac >> disch_then (fn pre =>
       qpat_assum `!a rs src z J tz. _ ==> gas_outcome_full_mods _ _ _ _ _ _ _ _`
         (fn round => assume_tac (MATCH_MP round pre))) >>
     irule gas_outcome_full_mods_post_mono >> pop_assum (irule_at Any) >>
      simp[NoAsms,for_array_loop_exit_def,exprSimDefsTheory.halt_exit_def] >>
      map_every qx_gen_tac [`Hout`,`res_out`,`es_out`,`gt_out`,`r_out`] >>
      strip_tac >> qexists `ex` >> asm_rewrite_tac[] >>
      map_every qx_gen_tac [`iret`,`end_state`] >> disch_tac >>
      qpat_assum `!t tt. ctor_immutable_kept lo (stmts_accesses mods loop_body) c cx tL tnL t tt ==> _` irule >>
      qpat_assum `!ir t. r_out = IntRet ir t ==> ctor_immutable_kept _ _ _ _ _ _ t _`
        (drule_then ACCEPT_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!H ee G1 tn1 t. Done H ee G1 tn1 t ==> _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     conj_tac
     >- (rewrite_tac [for_array_loop_post_def] >> BETA_TAC >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
     first_assum (drule_then ACCEPT_TAC)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tu) _ _` (qspec_then `DF H` ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
