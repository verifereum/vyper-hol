(* Transport the prepared iterator endpoint across the non-slot length slice. *)
Theory bodyFullForNonslotReachedLength
Ancestors
  forArraySnapshotLengthMods bodyFullForExprCut bodyFullForArray
  exprOperandRefs[qualified]
  bodyFullTargetArrayLoad bodyFullShared reasonEndpointResourcesPtr
  exprSimCopy exprSimOperands exprSimProps exprLoweringProps exprSimHypsDefs
  vyperStorageTrace vyperStorageFootprint vyperInterpreter vyperState vyperAST
  bodyMemoryDefs bodyPtrDefs fragGasOriginPtr stmtSimProps stmtSimDefs bodySimFull
  compileEnv context venomState list arithmetic vyperValue vyperValueOperation
  loweringPosts ptrDiscipline gasContext

fun length_ctor_read_tac g =
  (`c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    ?v. read_result cx rv em = (INL v,em) /\
      !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
        eval_operand (vv_operand vv) u = SOME w ==>
        w2n w + type_memory_size rt <= lo /\
        (!mem. mem_agree_outside tn.t_mem u.vs_memory mem ==>
          val_in_memory rt v (w2n w) mem)` by
    (strip_tac >>
     qpat_assum `c.ce_is_ctor /\ vv_location vv = SOME LocCode ==> ?v. _`
       (drule_all_then (qx_choose_then `v` strip_assume_tac)) >>
     qexists `v` >> conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> strip_tac >>
     qpat_assum `!rt w. _ ==> w2n w + type_memory_size rt <= lo /\ _`
       (drule_all_then strip_assume_tac) >>
     conj_tac >> first_assum ACCEPT_TAC)) g;

Theorem nonslot_length_frame_kept:
  expr_body_pre_mods mods c cx env e es /\
  compile_expr c (expr_type e) e sa = (vv,se) /\ ci_mono sa se /\
  local_ptrs_reserved c sa /\ ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\
  return_buf_sep d c em u /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em G tn u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func c cx es s0) /\
  expr_type e = ArrayT typ bd /\ evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV tyv bd) /\
  (!tr slot etv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV etv b))) /\
  array_iterator_results cx (expr_type e) rv em = (INL vs,em) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) /\
  (loc = LocMemory \/ loc = LocCode) /\
  (case bd of Fixed cnt => comp_return (Lit (n2w cnt))
       | Dynamic _ => compile_ptr_load c.ce_is_ctor c.ce_imm_alloca loc
                        (vv_operand vv)) se = (len_op,saL) /\
  fn_has_code se saL func ==>
  ?tL GL tnL.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (u,G,tn) [] (OK tL,GL,tnL)) /\
    (ghost_sites_placed ctx G u ==> ghost_sites_placed ctx GL tL) /\
    eval_operand len_op tL = SOME (n2w (LENGTH vs)) /\
    op_taint tnL len_op = {} /\ op_prov GL len_op = NONE /\
    ~tL.vs_halted /\ tL.vs_current_bb = saL.cs_current_bb /\
    tL.vs_inst_idx = LENGTH saL.cs_current_insts /\
    return_buf_sep d c em tL /\
    (!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
      stmt_state_rel H ctx func c cx em tL /\ storage_well_formed_on cx em (FST H) /\
      ghost_inv_at (DF H) lo d c cx em GL tnL tL) /\
    alloca_history func tL /\ (ctx_has_dalloca ctx ==> allocas_below_fmp tL) /\ allocas_from lo tL /\
    s0.vs_alloca_next <= tL.vs_alloca_next /\ alloca_frame c es sa s0 c em tL /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP tL.vs_allocas aid = SOME b) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x tL = SOME w) /\
    ghost_kept_at lo c es sa G0 tn0 s0 GL tnL /\
    vv_post (storage_trace_horizon em.storage_trace) ctx func c cx e es sa se s0 em rv vv tL /\
    vv_store_bound cx (post_value_type c e) (lowered_value_type c e) em rv vv tL /\
    ptr_vv_ok cx (post_value_type c e) rv vv em GL tnL tL /\
    (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      (vv_own c cx (post_value_type c e) sa se em rv vv tL \/
       expr_writes_ok (λ_. F) e /\
       vv_widened_local c cx e (post_value_type c e) em v vv tL) /\
      (!ty p. vv = LocatedValue ty p ==>
          p.ptr_location = LocMemory \/ (c.ce_is_ctor /\ p.ptr_location = LocCode))) /\
    (c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
      ?v. read_result cx rv em = (INL v,em) /\
        !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
          eval_operand (vv_operand vv) tL = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tnL.t_mem tL.vs_memory mem ==>
             val_in_memory rt v (w2n w) mem)) /\
    (!ty op. vv = StackValue ty op /\ ~is_word_type (post_value_type c e) ==>
      ptr_buf_ok c e op GL tL) /\
    (!ty p. vv = LocatedValue ty p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok c e p.ptr_operand GL tL) /\
    eval_operand (vv_operand vv) tL = eval_operand (vv_operand vv) u /\
    ctor_immutable_kept lo [] c cx u tn tL tnL
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `H0 = storage_trace_horizon em.storage_trace` >>
  `valid_horizon cx st0 H0 em.storage_trace` by fs[Abbr `H0`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ H _ _ _ _ _`
    (qspec_then `H0` (drule_then (assume_tac o cj 2 o REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  drule_all_then assume_tac (cj 1 for_array_replay_empty) >>
  `?tL GL tnL.
     (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
         (u,G,tn) [] (OK tL,GL,tnL)) /\
     (ghost_sites_placed ctx G u ==> ghost_sites_placed ctx GL tL) /\
     eval_operand len_op tL = SOME (n2w (LENGTH vs)) /\
     op_taint tnL len_op = {} /\ op_prov GL len_op = NONE /\
     ~tL.vs_halted /\ tL.vs_current_bb = saL.cs_current_bb /\
     tL.vs_inst_idx = LENGTH saL.cs_current_insts /\
     array_length_frame se u G tn tL GL tnL /\
     saL.cs_current_bb = se.cs_current_bb /\
     saL.cs_current_insts = se.cs_current_insts ++ emitted_insts se saL /\
     EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts se saL)` by suspend "execute" >>
  `sa.cs_next_var <= se.cs_next_var` by fs[ci_mono_def] >>
  `local_ptrs_reserved c se` by (irule local_ptrs_reserved_next_var >> qexists `sa` >> simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at se x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists `sa` >> simp[]) >>
  `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    (qpat_assum `return_buf_frame d c sa s0` (fn th => POP_ASSUM_LIST (K (mp_tac th))) >>
     Cases_on `d` >> simp[return_buf_frame_def,pairTheory.FORALL_PROD,pairTheory.EXISTS_PROD] >>
     PairCases_on `x` >> rw[return_buf_frame_def] >> gvs[]) >>
  `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x` by simp[] >>
  `!x sz. c.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x` by fs[ret_pc_ok_def] >>
  drule_all_then (assume_tac o REWRITE_RULE [copy_old_operand_def]) compile_expr_old_operand >>
  `return_buf_sep d c em tL` by suspend "separation" >>
  `ctor_immutable_kept lo [] c cx u tn tL tnL` by
    (qpat_assum `array_length_frame _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [array_length_frame_def]) >>
     qpat_assum `_ with vs_vars := _ = u`
       (mp_tac o AP_TERM ``\s:venom_state. s.vs_memory``) >>
     simp[NoAsms] >> disch_tac >>
     simp[NoAsms,ctor_immutable_kept_def] >>
     qpat_assum `tL.vs_memory = u.vs_memory` (fn th => simp[NoAsms,th]) >>
     qpat_assum `tnL.t_mem = tn.t_mem` (fn th => simp[NoAsms,th])) >>
  qexistsl [`tL`,`GL`,`tnL`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  suspend "resources"
QED

Resume nonslot_length_frame_kept[execute]:
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ H _ _ _ _ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  length_ctor_read_tac >>
  `expr_body_pre_mods mods c cx env e (es with gas_obs := obs)` by
    fs[expr_body_pre_mods_def,expr_sim_inv_mods_gas_obs] >>
  `vv_post H0 ctx func c cx e (es with gas_obs := obs) sa se s0 em rv vv u` by simp[vv_post_initial_gas] >>
  drule_at_then (Pat `eval_expr _ _ _ = (INL _,_)`) drule_all snapshot_length_mods >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choosel_then [`tL`,`GL`,`tnL`] (map_every assume_tac o CONJUNCTS))) >>
  qexistsl [`tL`,`GL`,`tnL`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume nonslot_length_frame_kept[separation]:
  qpat_assum `array_length_frame _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [array_length_frame_def]) >>
  `tL = u with <|vs_vars := tL.vs_vars; vs_inst_idx := tL.vs_inst_idx|>` by
    (qpat_assum `_ with vs_vars := _ = u` (SUBST1_TAC o SYM) >>
     simp[venom_state_component_equality]) >>
  `tL.vs_allocas = u.vs_allocas` by pop_assum (fn th => simp[Once th]) >>
  irule return_buf_sep_transport >>
  conj_tac >-
    (map_every qx_gen_tac [`bw`,`cap`] >> disch_then SUBST_ALL_TAC >>
     qpat_assum `return_buf_sep (SOME (bw,cap)) c em u`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [return_buf_sep_def]) >>
     simp[allocas_from_def]) >>
  qexistsl [`c`,`em`,`u`] >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  `!x. not_fresh_at se x ==> lookup_var x tL = lookup_var x u` by simp[] >>
  drule_all_then (fn th => simp[th]) (Q.SPECL [`c`,`se`,`u`,`tL`] copy_buffer_local_region_frame)
QED

Resume nonslot_length_frame_kept[resources]:
  `!H. valid_horizon cx st0 H em.storage_trace ==>
    stmt_state_rel H ctx func c cx em tL /\ storage_well_formed_on cx em (FST H) /\
    ghost_inv_at (DF H) lo d c cx em GL tnL tL /\
    alloca_history func tL /\ (ctx_has_dalloca ctx ==> allocas_below_fmp tL) /\ allocas_from lo tL /\
    s0.vs_alloca_next <= tL.vs_alloca_next /\ alloca_frame c es sa s0 c em tL /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP tL.vs_allocas aid = SOME b) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x tL = SOME w) /\
    ghost_kept_at lo c es sa G0 tn0 s0 GL tnL /\
    vv_post H ctx func c cx e es sa se s0 em rv vv tL /\
    vv_store_bound cx (post_value_type c e) (lowered_value_type c e) em rv vv tL /\
    ptr_vv_ok cx (post_value_type c e) rv vv em GL tnL tL /\
    (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      (vv_own c cx (post_value_type c e) sa se em rv vv tL \/
       expr_writes_ok (λ_. F) e /\
       vv_widened_local c cx e (post_value_type c e) em v vv tL) /\
      (!ty p. vv = LocatedValue ty p ==>
        p.ptr_location = LocMemory \/ (c.ce_is_ctor /\ p.ptr_location = LocCode))) /\
    (c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
      ?v. read_result cx rv em = (INL v,em) /\
        !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
          eval_operand (vv_operand vv) tL = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tnL.t_mem tL.vs_memory mem ==>
             val_in_memory rt v (w2n w) mem)) /\
    (!ty op. vv = StackValue ty op /\ ~is_word_type (post_value_type c e) ==>
      ptr_buf_ok c e op GL tL) /\
    (!ty p. vv = LocatedValue ty p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok c e p.ptr_operand GL tL) /\
    eval_operand (vv_operand vv) tL = eval_operand (vv_operand vv) u` by suspend "at_horizon" >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ em tL /\ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  conj_tac >-
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ _ _ em tL /\ _`
       (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS))) >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume nonslot_length_frame_kept[at_horizon]:
  gen_tac >> disch_tac >>
  `valid_horizon cx st0 H es.storage_trace` by
    (`valid_horizon cx st0 H (es with gas_obs := obs).storage_trace` suffices_by simp[] >>
     irule (Q.ISPEC `eval_expr cx e` (Q.GEN `f` valid_horizon_frame)) >>
     qexistsl [`e`,`INL rv`,`em`] >> simp[cj 5 evaluate_storage_trace_frame]) >>
  `stmt_state_rel H ctx func c cx es s0` by simp[] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_array_expr_endpoint _ _ _ _ _ _ H _ _ _ _ _`
    (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  length_ctor_read_tac >>
  `!x. MEM (Var x) (vv_refs vv) ==> not_fresh_at se x` by
    (drule_all exprOperandRefsTheory.compiler_compile_refs_not_fresh >> simp[EVERY_MEM]) >>
  drule_at_then (Pat `array_length_frame _ _ _ _ _ _ _`)
    (drule_at_then (Pat `stmt_state_rel _ _ _ _ _ _ _`)
      (drule_at_then (Pat `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`) drule_all))
    for_nonslot_array_length_frame_transport >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise nonslot_length_frame_kept

Theorem nonslot_length_frame:
  expr_body_pre_mods mods c cx env e es /\
  compile_expr c (expr_type e) e sa = (vv,se) /\ ci_mono sa se /\
  local_ptrs_reserved c sa /\ ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\
  return_buf_sep d c em u /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL rv,em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H rv em G tn u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel H ctx func c cx es s0) /\
  expr_type e = ArrayT typ bd /\ evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV tyv bd) /\
  (!tr slot etv b. rv <> PlaceR (StoragePlace tr slot (ArrayTV etv b))) /\
  array_iterator_results cx (expr_type e) rv em = (INL vs,em) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) /\
  (loc = LocMemory \/ loc = LocCode) /\
  (case bd of Fixed cnt => comp_return (Lit (n2w cnt))
       | Dynamic _ => compile_ptr_load c.ce_is_ctor c.ce_imm_alloca loc
                        (vv_operand vv)) se = (len_op,saL) /\
  fn_has_code se saL func ==>
  ?tL GL tnL.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (u,G,tn) [] (OK tL,GL,tnL)) /\
    (ghost_sites_placed ctx G u ==> ghost_sites_placed ctx GL tL) /\
    eval_operand len_op tL = SOME (n2w (LENGTH vs)) /\
    op_taint tnL len_op = {} /\ op_prov GL len_op = NONE /\
    ~tL.vs_halted /\ tL.vs_current_bb = saL.cs_current_bb /\
    tL.vs_inst_idx = LENGTH saL.cs_current_insts /\
    return_buf_sep d c em tL /\
    (!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
      stmt_state_rel H ctx func c cx em tL /\ storage_well_formed_on cx em (FST H) /\
      ghost_inv_at (DF H) lo d c cx em GL tnL tL) /\
    alloca_history func tL /\ (ctx_has_dalloca ctx ==> allocas_below_fmp tL) /\ allocas_from lo tL /\
    s0.vs_alloca_next <= tL.vs_alloca_next /\ alloca_frame c es sa s0 c em tL /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP tL.vs_allocas aid = SOME b) /\
    (!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==> lookup_var x tL = SOME w) /\
    ghost_kept_at lo c es sa G0 tn0 s0 GL tnL /\
    vv_post (storage_trace_horizon em.storage_trace) ctx func c cx e es sa se s0 em rv vv tL /\
    vv_store_bound cx (post_value_type c e) (lowered_value_type c e) em rv vv tL /\
    ptr_vv_ok cx (post_value_type c e) rv vv em GL tnL tL /\
    (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
      ~is_bytestring_type (post_value_type c e) ==>
      (vv_own c cx (post_value_type c e) sa se em rv vv tL \/
       expr_writes_ok (λ_. F) e /\
       vv_widened_local c cx e (post_value_type c e) em v vv tL) /\
      (!ty p. vv = LocatedValue ty p ==>
          p.ptr_location = LocMemory \/ (c.ce_is_ctor /\ p.ptr_location = LocCode))) /\
    (c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
      ?v. read_result cx rv em = (INL v,em) /\
        !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
          eval_operand (vv_operand vv) tL = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tnL.t_mem tL.vs_memory mem ==>
             val_in_memory rt v (w2n w) mem)) /\
    (!ty op. vv = StackValue ty op /\ ~is_word_type (post_value_type c e) ==>
      ptr_buf_ok c e op GL tL) /\
    (!ty p. vv = LocatedValue ty p /\ p.ptr_location = LocMemory ==>
      ptr_buf_ok c e p.ptr_operand GL tL) /\
    eval_operand (vv_operand vv) tL = eval_operand (vv_operand vv) u
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (SPEC_ALL nonslot_length_frame_kept) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`tL`,`GL`,`tnL`]
    (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`tL`,`GL`,`tnL`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
