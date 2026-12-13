(* Transport the loop-entry packet across a linked snapshot's length load. *)
Theory forArraySnapshotCutMods
Ancestors
  forArraySnapshotLengthMods bodyFullForNonslotReachedLength
  bodyFullForExprCut bodyFullForArrayRound
  bodyFullIfExpReach bodyFullPreds
  exprSimHypsDefs exprBodyPreProps
  vyperStorageFootprint vyperInterpreter vyperState vyperAST
  bodyPtrDefs bodyInvSplit fragGasOriginPtr
  exprLoweringProps compileEnv context venomState list arithmetic
  vyperValue vyperValueOperation loweringPosts stmtSimDefs bodySimFull ptrDiscipline

Theorem snapshot_owned_location[local]:
  (loc = case vv_location vv of NONE => LocMemory | SOME l => l) /\
  for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em t /\
  (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
    ~is_bytestring_type (post_value_type c e) ==>
    vv_own c cx (post_value_type c e) sa se em rv vv t /\
    (!ty p. vv = LocatedValue ty p ==>
      p.ptr_location = LocMemory \/ c.ce_is_ctor /\ p.ptr_location = LocCode)) ==>
  !v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
    ~is_bytestring_type (post_value_type c e) ==>
    vv_own c cx (post_value_type c e) sa se em rv vv t /\
    (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  `vv_own c cx (post_value_type c e) sa se em rv vv t /\
   (!ty p. vv = LocatedValue ty p ==>
     p.ptr_location = LocMemory \/ c.ce_is_ctor /\ p.ptr_location = LocCode)` by
    (qpat_assum `!v. rv = Value v /\ _ ==> _` drule >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!ty p. vv = LocatedValue ty p ==> _` drule >> strip_tac >> simp[] >>
  `loc = LocCode` by fs[vv_location_def] >>
  qpat_assum `for_nonslot_code_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [for_nonslot_code_frame_def]) >> simp[]
QED

Theorem for_array_snapshot_length_setup_mods:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty
    (gas_shadow_stmt (For id typ (Array e) n loop_body)) sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  contract_inv mods exps ctx c cx /\ MEM func ctx.ctx_functions /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\ ci_mono sa se /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  expr_body_pre_mods mods c cx env e es /\ body_const_cells_agree mods cx env es /\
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
    body_const_cells_agree mods cx env em /\
    (!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    ~u.vs_halted /\ em with gas_obs := [] = em /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (u,Gu,tu) [] (OK tL,GL,tnL)) /\
    vs = MAP Value xs /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
      (INL vs,em with gas_obs := tail)) /\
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
  `expr_body_pre_mods mods c cx env e start` by
    (qpat_assum `expr_body_pre_mods mods c cx env e es` mp_tac >>
     simp[NoAsms, Abbr `start`,expr_body_pre_mods_def,expr_sim_inv_mods_gas_obs]) >>
  `body_const_cells_agree mods cx env em` by
    (irule body_const_cells_agree_expr >>
     qpat_assum `eval_expr cx e start = _` (irule_at (Pat `eval_expr _ _ _ = _`)) >>
     `well_typed_expr env e` by drule_then ACCEPT_TAC expr_body_pre_mods_well_typed >>
     simp[Abbr `start`]) >>
  drule_at_then (Pat `eval_expr _ _ _ = (INL _,_)`) drule_all snapshot_read_mods >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`av`,`xs`] (map_every assume_tac o CONJUNCTS))) >>
  `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u` by
    (qpat_assum `loc = case vv_location vv of NONE => LocMemory | SOME l => l` SUBST1_TAC >> simp[]) >>
  `!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      vv_own c cx (post_value_type c e) sa se em rv vv u /\
      (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (mp_tac (Q.INST [`t` |-> `u`] snapshot_owned_location) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  drule_at_then (Pat `loc = _`) drule_all snapshot_location_mods >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac `INL (vs : eval_result list)` >> suspend "length"
QED

Resume for_array_snapshot_length_setup_mods[length]:
  `!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
     (INL vs,em with gas_obs := tail)` by simp[Abbr `vs`] >>
  `array_iterator_results cx (expr_type e) rv em = (INL vs,em)` by
    drule_all_then ACCEPT_TAC (cj 2 for_array_replay_empty) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    (simp[FUN_EQ_THM,compatible_bound_def,check_def,assert_def,return_def,Abbr `vs`] >> decide_tac) >>
  mp_tac (Q.INST [`saL` |-> `sl`, `G` |-> `Gu`, `tn` |-> `tu`]
    nonslot_length_frame) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`tL`,`GL`,`tnL`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `read_result cx rv em = (INL (ArrayV av),em)` (fn eq =>
    qpat_assum `c.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v.
        _ /\ !rt w. (_ /\ eval_operand _ tL = SOME w) ==> _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq])) >>
  suspend "round_frame"
QED

Resume for_array_snapshot_length_setup_mods[round_frame]:
  `!fn inst t. frag_reachable ctx func tL fn inst t ==> dalloca_fmp_headroom inst t` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       (mp_tac (Q.INST [`fn` |-> `func`, `cenv` |-> `c`] body_inv_no_phi_mods) >> simp[]) >>
     qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tu) [] (OK tL,GL,tnL)`
       (qspec_then `DF H0` assume_tac) >>
     rpt strip_tac >> drule_all_then ACCEPT_TAC gas_origin_ptr_path_dalloca_fmp_headroom) >>
  `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em tL` by
    (`for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u` by
       (qpat_assum `loc = case vv_location vv of NONE => LocMemory | SOME l => l` SUBST1_TAC >> simp[]) >>
     qpat_x_assum `for_nonslot_code_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [for_nonslot_code_frame_def]) >>
     `vv_place_ptr c cx em u rv vv /\ vv_place_ptr c cx em tL rv vv` by
       (conj_tac >> fs[vv_post_def]) >>
     simp[for_nonslot_code_frame_def]) >>
  suspend "package"
QED

Resume for_array_snapshot_length_setup_mods[package]:
  `!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      vv_own c cx (post_value_type c e) sa se em rv vv tL /\
      (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (mp_tac (Q.INST [`t` |-> `tL`] snapshot_owned_location) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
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

Finalise for_array_snapshot_length_setup_mods

Theorem for_array_snapshot_length_setup_mods_kept:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty
    (gas_shadow_stmt (For id typ (Array e) n loop_body)) sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  contract_inv mods exps ctx c cx /\ MEM func ctx.ctx_functions /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\ ci_mono sa se /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  expr_body_pre_mods mods c cx env e es /\ body_const_cells_agree mods cx env es /\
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
    body_const_cells_agree mods cx env em /\
    (!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    ~u.vs_halted /\ em with gas_obs := [] = em /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (u,Gu,tu) [] (OK tL,GL,tnL)) /\
    vs = MAP Value xs /\
    (!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
      (INL vs,em with gas_obs := tail)) /\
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
      ptr_buf_ok c e p.ptr_operand GL tL) /\
    ctor_immutable_kept lo [] c cx u tu tL tnL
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
  `expr_body_pre_mods mods c cx env e start` by
    (qpat_assum `expr_body_pre_mods mods c cx env e es` mp_tac >>
     simp[NoAsms, Abbr `start`,expr_body_pre_mods_def,expr_sim_inv_mods_gas_obs]) >>
  `body_const_cells_agree mods cx env em` by
    (irule body_const_cells_agree_expr >>
     qpat_assum `eval_expr cx e start = _` (irule_at (Pat `eval_expr _ _ _ = _`)) >>
     `well_typed_expr env e` by drule_then ACCEPT_TAC expr_body_pre_mods_well_typed >>
     simp[Abbr `start`]) >>
  drule_at_then (Pat `eval_expr _ _ _ = (INL _,_)`) drule_all snapshot_read_mods >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`av`,`xs`] (map_every assume_tac o CONJUNCTS))) >>
  `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u` by
    (qpat_assum `loc = case vv_location vv of NONE => LocMemory | SOME l => l` SUBST1_TAC >> simp[]) >>
  `!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      vv_own c cx (post_value_type c e) sa se em rv vv u /\
      (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (mp_tac (Q.INST [`t` |-> `u`] snapshot_owned_location) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  drule_at_then (Pat `loc = _`) drule_all snapshot_location_mods >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qmatch_asmsub_abbrev_tac `INL (vs : eval_result list)` >> suspend "length"
QED

Resume for_array_snapshot_length_setup_mods_kept[length]:
  `!tail. array_iterator_results cx (expr_type e) rv (em with gas_obs := tail) =
     (INL vs,em with gas_obs := tail)` by simp[Abbr `vs`] >>
  `array_iterator_results cx (expr_type e) rv em = (INL vs,em)` by
    drule_all_then ACCEPT_TAC (cj 2 for_array_replay_empty) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    (simp[FUN_EQ_THM,compatible_bound_def,check_def,assert_def,return_def,Abbr `vs`] >> decide_tac) >>
  mp_tac (Q.INST [`saL` |-> `sl`, `G` |-> `Gu`, `tn` |-> `tu`]
    nonslot_length_frame_kept) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`tL`,`GL`,`tnL`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `read_result cx rv em = (INL (ArrayV av),em)` (fn eq =>
    qpat_assum `c.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v.
        _ /\ !rt w. (_ /\ eval_operand _ tL = SOME w) ==> _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq])) >>
  suspend "round_frame"
QED

Resume for_array_snapshot_length_setup_mods_kept[round_frame]:
  `!fn inst t. frag_reachable ctx func tL fn inst t ==> dalloca_fmp_headroom inst t` by
    (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
       (mp_tac (Q.INST [`fn` |-> `func`, `cenv` |-> `c`] body_inv_no_phi_mods) >> simp[]) >>
     qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tu) [] (OK tL,GL,tnL)`
       (qspec_then `DF H0` assume_tac) >>
     rpt strip_tac >> drule_all_then ACCEPT_TAC gas_origin_ptr_path_dalloca_fmp_headroom) >>
  `for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em tL` by
    (`for_nonslot_code_frame mods c cx env ctx func id e loop_body loc rv vv av em u` by
       (qpat_assum `loc = case vv_location vv of NONE => LocMemory | SOME l => l` SUBST1_TAC >> simp[]) >>
     qpat_x_assum `for_nonslot_code_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [for_nonslot_code_frame_def]) >>
     `vv_place_ptr c cx em u rv vv /\ vv_place_ptr c cx em tL rv vv` by
       (conj_tac >> fs[vv_post_def]) >>
     simp[for_nonslot_code_frame_def]) >>
  suspend "package"
QED

Resume for_array_snapshot_length_setup_mods_kept[package]:
  `!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      vv_own c cx (post_value_type c e) sa se em rv vv tL /\
      (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)` by
    (mp_tac (Q.INST [`t` |-> `tL`] snapshot_owned_location) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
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

Finalise for_array_snapshot_length_setup_mods_kept
