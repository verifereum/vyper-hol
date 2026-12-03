(* Array-element preparation at the reached non-slot cursor.  The address
   and copy endpoints are chosen before specializing any storage horizon. *)
Theory bodyFullForArrayReachedPrepare
Ancestors
  bodyFullForArrayAddress bodyFullForArrayAddressEntry
  bodyFullForArrayMemoryCopy bodyFullForArrayCodeElement
  bodyFullForArrayScopeInstall bodyFullForArrayOuterFrame bodyFullForFacts
  stmtLoweringMono exprSimHypsDefs memoryValueAbiStatic vyperTypeSystem
  vyperStorageFootprint vyperValueOperation bodyMemoryDefs fragGasOriginPtrLoop
  freshWrites compileEnv exprLoweringProps typedMemoryCopy venomState loweringPosts
  bodyPtrDefs context finite_map words arithmetic

(* Select the contextual fact before resolving a premise: the context
   contains both the saved state and the reached state at the same horizon. *)
fun use_facts [] next rule = next rule
  | use_facts ((asm_pat,prem_pat)::rest) next rule =
      qpat_assum asm_pat
        (fn fact => resolve_then (Pat prem_pat) (use_facts rest next) fact rule)

Theorem for_nonslot_array_element_prepare_reached:
  (contract_inv mods exps ctx c cx /\
     module_body_inv mods c.ce_module tops c cx) /\ expr_sim_inv_mods mods c cx env es /\
  type_stmt env ret_ty (For id fty (Array e) bound loop_body) = SOME env' /\
  stmt_exprs_ok c (For id fty (Array e) bound loop_body) /\
  evaluate_type (get_tenv cx) fty = SOME dtv /\
  expr_type e = ArrayT sty bd /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (ArrayTV stv bd) /\
  compile_expr c (expr_type e) e sa0 = (vv,sbExpr) /\
  read_result cx rv em = (INL (ArrayV av),em) /\
  (rv = Value (ArrayV av) ==> value_has_type (ArrayTV stv bd) (ArrayV av)) /\
  extract_elements (ArrayTV stv bd) (ArrayV av) = SOME xs /\
  vs = MAP Value xs /\ k < LENGTH vs /\
  vv_store_bound cx (post_value_type c e) (lowered_value_type c e) em rv vv u /\
  ptr_vv_ok cx (post_value_type c e) rv vv em Gu tu u /\
  (!v. rv = Value v /\ ~is_word_type (post_value_type c e) /\
    ~is_bytestring_type (post_value_type c e) ==>
    vv_own c cx (post_value_type c e) sa0 sbExpr em rv vv u /\
    (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)) /\
  (c.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    !rt w. evaluate_type (get_tenv cx) (post_value_type c e) = SOME rt /\
      eval_operand (vv_operand vv) u = SOME w ==>
      w2n w + type_memory_size rt <= lo /\
      (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
        val_in_memory rt (ArrayV av) (w2n w) mem)) /\
  (!ty op. vv = StackValue ty op /\ ~is_word_type (post_value_type c e) ==>
    ptr_buf_ok c e op Gu u) /\
  (!ty p. vv = LocatedValue ty p /\ p.ptr_location = LocMemory ==>
    ptr_buf_ok c e p.ptr_operand Gu u) /\
  loc = (case vv_location vv of NONE => LocMemory | SOME l => l) /\
  (loc = LocMemory \/ loc = LocCode) /\
  (loc = LocMemory ==> rv = Value (ArrayV av) \/
    ?name path. rv = PlaceR (MemoryPlace name path)) /\
  (loc = LocMemory ==> !name path. rv = PlaceR (MemoryPlace name path) ==>
    OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
      (lookup_scopes name es.scopes) =
    OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
      (lookup_scopes name em.scopes)) /\
  (loc = LocCode ==>
    immutable_holds c cx (post_value_type c e) (Value (ArrayV av)) bw es s) /\
  (!name path. rv = PlaceR (MemoryPlace name path) ==>
    runtime_place_typed cx em (MemoryPlace name path) (ArrayTV stv bd)) /\
  (!name path. rv = PlaceR (MemoryPlace name path) ==>
    ?entry. lookup_scopes name em.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
  (!name path root sz w. rv = PlaceR (MemoryPlace name path) /\
    FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) sz) /\
    lookup_var root u = SOME w ==> lookup_var root s = SOME w) /\
  alloca_frame c em sbExpr u c es s /\
  (!aid r. FLOOKUP u.vs_allocas aid = SOME r ==> FLOOKUP s.vs_allocas aid = SOME r) /\
  (!aid b len i. FLOOKUP u.vs_allocas aid = SOME (b,len) /\
    aid < sbExpr.cs_next_id /\
    (!name lb lsz. local_region c em.scopes u name lb lsz ==>
      b + len <= lb \/ lb + lsz <= b) /\
    b <= i /\ i < b + len /\ i IN tn.t_mem ==> i IN tu.t_mem) /\
  eval_operand (vv_operand vv) u = SOME bw /\
  eval_operand (vv_operand vv) s = SOME bw /\
  op_prov G (vv_operand vv) = op_prov Gu (vv_operand vv) /\
  op_taint tn (vv_operand vv) = {} /\
  (!p. vv_operand vv = Var p ==> not_fresh_at sa p) /\
  lookup_var idx s = SOME (n2w k) /\ op_taint tn (Var idx) = {} /\
  stride = elem_size_in_location c loc sty /\
  dyn = (case bd of Fixed _ => F | Dynamic _ => T) /\
  emit_op MUL [Var idx;Lit (n2w stride)] sa = (offOp,sm) /\
  (if (if dyn then word_scale loc else 0) > 0 then
     emit_op ADD [Lit (n2w (if dyn then word_scale loc else 0));offOp] sm = (sumOp,sn)
   else sumOp = offOp /\ sn = sm) /\
  emit_op ADD [vv_operand vv;sumOp] sn = (addr,saCopy) /\
  compile_iter_elem_copy c addr (Var xd) stride loc (is_slot_addressed loc) fty sty
    saCopy = ((),sbCopy) /\
  fn_has_code sa saCopy func /\ fn_has_code saCopy sbCopy func /\
  fn_inst_ids_distinct func /\
  cenv_top_ext c bc (FEMPTY :: es.scopes) /\
  local_ptrs_reserved c sa /\
  local_ptrs_reserved c saCopy /\ local_ptrs_reserved bc sbCopy /\
  (!x sz. c.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at saCopy x) /\
  not_fresh_at sa xd /\ not_fresh_at saCopy xd /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
  (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
  lookup_scopes id es.scopes = NONE /\
  capacity = type_memory_size dtv /\
  sa0.cs_next_id <= aidItem /\ sbExpr.cs_next_id <= aidItem /\ aidItem < sa.cs_next_id /\
  FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  (?inst. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
     inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
  lookup_var xd s = SOME dw /\ ptr_covers G tn xd s capacity /\
  alloca_frame c es0 sa0 s0 c es s /\
  alloca_frame c es0 sa0 s0 bc (es with scopes updated_by CONS FEMPTY) s /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP s.vs_allocas aid = SOME b) /\
  (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x s = SOME w) /\
  (!x. not_fresh_at sa0 x ==> not_fresh_at sa x) /\
  (!x. not_fresh_at sa0 x ==>
    FLOOKUP G x = FLOOKUP G0 x /\ op_taint tn (Var x) = op_taint tn0 (Var x)) /\
  (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < sa0.cs_next_id /\
    (!name b len. local_region c es0.scopes s0 name b len ==>
      off + sz <= b \/ b + len <= off) /\
    off <= i /\ i < off + sz /\ i IN tn.t_mem ==> i IN tn0.t_mem) /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  storage_trace_domain cx st0 es.storage_trace /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    vv_post H ctx func c cx e es0 sa0 sbExpr s0 em rv vv u /\
    stmt_state_rel H ctx func c cx es s /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d c cx es G tn s) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==> dead_lo_ok H (DF H) lo c cx) /\
  return_buf_frame d c sa s /\
  alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?v ee t Gf tnf.
    read_result cx (EL k vs) es = (INL v,es) /\
    value_has_type dtv v /\ val_wf dtv v /\
    push_scope_with_var id dtv v es = (INL (),ee) /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sbCopy.cs_current_bb /\
    t.vs_inst_idx = LENGTH sbCopy.cs_current_insts /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    FLOOKUP t.vs_allocas aidItem = SOME (w2n dw,capacity) /\
    lookup_var xd t = SOME dw /\ ptr_covers Gf tnf xd t capacity /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func bc cx ee t /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d bc cx ee Gf tnf t) /\
    return_buf_frame d bc sbCopy t /\
    alloca_history func t /\ allocas_from lo t /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    s0.vs_alloca_next <= t.vs_alloca_next /\
    alloca_frame c es0 sa0 s0 bc ee t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
    typed_copy_frame (w2n dw) capacity s.vs_memory t.vs_memory /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
      (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP t.vs_allocas aid = SOME b) /\
    (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x t = SOME w) /\
    (!x. not_fresh_at sa0 x ==>
      FLOOKUP Gf x = FLOOKUP G0 x /\ op_taint tnf (Var x) = op_taint tn0 (Var x)) /\
    (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
      aid < sa0.cs_next_id /\
      (!name b len. local_region c es0.scopes s0 name b len ==>
        off + sz <= b \/ b + len <= off) /\
      off <= i /\ i < off + sz /\ i IN tnf.t_mem ==> i IN tn0.t_mem)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs = MAP Value (array_elements (ArrayTV stv bd) av)` by
    fs[extract_elements_def] >>
  drule type_stmt_for_projection >> strip_tac >>
  `post_value_type c e = expr_type e` by
    (irule post_value_type_not_int_call >> rpt strip_tac >>
     qpat_assum `well_typed_iterator _ _ _`
       (mp_tac o REWRITE_RULE [well_typed_iterator_def]) >> gvs[call_result_expr_def]) >>
  `sty = fty` by
    (qpat_x_assum `well_typed_iterator _ _ _` mp_tac >> simp[well_typed_iterator_def]) >>
  `stv = dtv` by (drule evaluate_type_ArrayTV_result >> fs[] >> metis_tac[]) >>
  `type_memory_bytes c fty = type_memory_size dtv` by
    (irule typed_copy_memory_size >> qexists_tac `get_tenv cx` >>
     qpat_assum `expr_sim_inv_mods _ _ _ _ _` mp_tac >>
     simp[NoAsms,expr_sim_inv_mods_def] >> strip_tac >> simp[] >>
     rpt gen_tac >> disch_tac >> first_x_assum drule >> simp[]) >>
  `stride = type_memory_size dtv /\ word_scale loc = 32` by
    (qpat_assum `loc = LocMemory \/ loc = LocCode` DISJ_CASES_TAC >>
     fs[elem_size_in_location_def,is_slot_addressed_def,word_scale_def]) >>
  `(if dyn then emit_op ADD [Lit 32w;offOp] sm = (sumOp,sn)
    else sumOp = offOp /\ sn = sm)` by (Cases_on `dyn` >> fs[]) >>
  `ci_mono sa saCopy` by
    (Cases_on `dyn` >> fs[] >> metis_tac[typed_copy_emit_op_mono,ci_mono_trans]) >>
  drule_all for_nonslot_array_address_cursor >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`]
    (qx_choosel_then [`out`,`sCopy`,`GCopy`,`tnCopy`] (map_every assume_tac o CONJUNCTS))) >>
  suspend "address_entry"
QED

Resume for_nonslot_array_element_prepare_reached[address_entry]:
  `typed_copy_state_frame sa 0 0 s sCopy` by simp[] >>
  drule_all for_nonslot_array_address_entry_frame >>
  disch_then (map_every assume_tac o CONJUNCTS o SPEC_ALL) >>
  `FLOOKUP sCopy.vs_allocas aidItem = SOME (w2n dw,capacity) /\
   lookup_var xd sCopy = SOME dw /\ ptr_covers GCopy tnCopy xd sCopy capacity` by simp[] >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func c cx es sCopy /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d c cx es GCopy tnCopy sCopy` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     conj_tac >- (irule for_nonslot_array_address_state_rel >> qexistsl [`s`,`sa`] >> simp[]) >>
     simp[]) >>
  qabbrev_tac `H0 = storage_trace_horizon es.storage_trace` >>
  `valid_horizon cx st0 H0 es.storage_trace` by fs[Abbr `H0`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> stmt_state_rel _ _ _ _ _ _ sCopy /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `!H. valid_horizon cx st0 H es.storage_trace ==> dead_lo_ok _ _ _ _ _`
    (drule_then assume_tac) >>
  `lookup_var out sCopy = SOME
    (bw + n2w ((case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride))` by
    (Cases_on `bd` >> fs[]) >>
  suspend "copy"
QED

Resume for_nonslot_array_element_prepare_reached[copy]:
  Q.SUBGOAL_THEN
    `?v t Gf tnf.
      EL k vs = Value v /\ value_has_type dtv v /\ val_wf dtv v /\
      (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (sCopy,GCopy,tnCopy) [] (OK t,Gf,tnf)) /\
      ~t.vs_halted /\ t.vs_current_bb = sbCopy.cs_current_bb /\
      t.vs_inst_idx = LENGTH sbCopy.cs_current_insts /\
      val_in_memory dtv v (w2n dw) t.vs_memory /\
      (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
        val_in_memory dtv v (w2n dw) mem) /\
      FLOOKUP t.vs_allocas aidItem = SOME (w2n dw,capacity) /\
      lookup_var xd t = SOME dw /\ ptr_covers Gf tnf xd t capacity /\
      typed_copy_state_frame saCopy (w2n dw) capacity sCopy t /\
      (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
        (i IN tnf.t_mem <=> i IN tnCopy.t_mem)) /\
      tnf.t_stor = tnCopy.t_stor /\ tnf.t_trans = tnCopy.t_trans /\ tnf.t_imm = tnCopy.t_imm /\
      (!p. not_fresh_at saCopy p ==>
        FLOOKUP Gf p = FLOOKUP GCopy p /\ op_taint tnf (Var p) = op_taint tnCopy (Var p))`
    (qx_choosel_then [`v`,`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS))
  >- (qpat_assum `loc = LocMemory \/ loc = LocCode` DISJ_CASES_TAC
      >- suspend "memory" >> suspend "code") >>
  suspend "join"
QED

Resume for_nonslot_array_element_prepare_reached[memory]:
  qpat_x_assum `loc = LocMemory` SUBST_ALL_TAC >>
  Q.SUBGOAL_THEN `vv_location vv = NONE \/ vv_location vv = SOME LocMemory` assume_tac
  >- (Cases_on `vv_location vv` >> fs[]) >>
  `post_value_type c e = ArrayT fty bd` by simp[] >>
  qpat_x_assum `addr = Var out` SUBST_ALL_TAC >>
  qpat_x_assum `compile_iter_elem_copy c (Var out) _ _ _ _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [is_slot_addressed_def]) >>
  use_facts
    [(`vv_post H0 _ _ _ _ _ _ _ _ _ _ _ _ _`, `vv_post`),
     (`ghost_inv_at (DF H0) lo d c cx es G tn s`, `ghost_inv_at`),
     (`ptr_vv_ok _ _ _ _ _ Gu tu _`, `ptr_vv_ok`),
     (`read_result cx rv em = _`, `read_result _ _ _ = _`),
     (`compile_iter_elem_copy c (Var out) _ _ _ F _ _ _ = _`,
      `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`),
     (`FLOOKUP bc.ce_vars id = _`, `FLOOKUP _.ce_vars _ = _`),
     (`expr_sim_inv_mods mods c cx env es`, `expr_sim_inv_mods`),
     (`contract_inv mods exps ctx c cx`, `contract_inv`)]
    irule for_nonslot_array_memory_copy_reached >>
  simp[is_word_type_def,is_bytestring_type_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_x_assum `sty = fty` SUBST_ALL_TAC >>
      qpat_x_assum `stv = dtv` SUBST_ALL_TAC >> fs[]) >>
  qpat_assum `?inst. MEM inst (fn_insts func) /\ _`
    (qx_choose_then `inst` (map_every assume_tac o CONJUNCTS)) >>
  qexists_tac `inst` >> simp[]
QED

Resume for_nonslot_array_element_prepare_reached[code]:
  qpat_x_assum `loc = LocCode` SUBST_ALL_TAC >>
  qpat_x_assum `addr = Var out` SUBST_ALL_TAC >>
  qpat_x_assum `sty = fty` SUBST_ALL_TAC >>
  qpat_x_assum `stv = dtv` SUBST_ALL_TAC >>
  qpat_x_assum `compile_iter_elem_copy c (Var out) _ _ _ _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [is_slot_addressed_def]) >>
  `op_prov GCopy (Var out) = NONE` by
    (Cases_on `vv` >> fs[vv_location_def,vv_operand_def,ptr_vv_ok_def]) >>
  `immutable_holds c cx (ArrayT fty bd) (Value (ArrayV av)) bw es sCopy` by
    (qpat_assum `LocCode = LocCode ==> immutable_holds _ _ _ _ _ _ s` mp_tac >>
     qpat_assum `post_value_type c e = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `expr_type e = _` (fn th => PURE_REWRITE_TAC [th]) >>
     simp[NoAsms,immutable_holds_def]) >>
  use_facts
    [(`stmt_state_rel H0 ctx func c cx es sCopy`, `stmt_state_rel`),
     (`ghost_inv_at (DF H0) lo d c cx es GCopy tnCopy sCopy`, `ghost_inv_at`),
     (`immutable_holds c cx (ArrayT fty bd) _ bw es sCopy`, `immutable_holds`),
     (`compile_iter_elem_copy c (Var out) _ _ _ F _ _ _ = _`,
      `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`),
     (`expr_sim_inv_mods mods c cx env es`, `expr_sim_inv_mods`),
     (`contract_inv mods exps ctx c cx`, `contract_inv`)]
    irule for_nonslot_array_code_copy_reached >>
  qpat_x_assum `LocCode = case _ of _ => _ | _ => _` kall_tac >> fs[] >>
  conj_tac
  >- (qpat_assum `extract_elements _ _ = SOME xs`
        (mp_tac o REWRITE_RULE [extract_elements_def,optionTheory.SOME_11]) >>
      disch_then (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qpat_assum `expr_type e = _` (fn eq =>
    qpat_assum `evaluate_type (get_tenv cx) (expr_type e) = _`
      (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))
QED

Resume for_nonslot_array_element_prepare_reached[join]:
  `sa.cs_next_var <= saCopy.cs_next_var` by fs[ci_mono_def] >>
  `return_buf_frame d c saCopy sCopy` by
    (irule return_buf_frame_frame >> qexistsl [`c`,`s`,`sa`] >> simp[]) >>
  Q.SUBGOAL_THEN
    `?ee. read_result cx (EL k vs) es = (INL v,es) /\
      push_scope_with_var id dtv v es = (INL (),ee) /\
      (!H. valid_horizon cx st0 H es.storage_trace ==>
        stmt_state_rel H ctx func bc cx ee t /\ storage_well_formed_on cx ee (FST H) /\
        ghost_inv_at (DF H) lo d bc cx ee Gf tnf t)`
    (qx_choose_then `ee` (map_every assume_tac o CONJUNCTS))
  >- suspend "scope" >>
  `!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)` by
    (gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl [`GCopy`,`sCopy`,`tnCopy`] >> simp[]) >>
  `typed_copy_state_frame sa (w2n dw) capacity sCopy t` by
    (irule typed_copy_state_frame_mono >> qexists_tac `saCopy` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `typed_copy_state_frame sa (w2n dw) capacity s t` by
    (irule typed_copy_state_frame_trans >> qexists_tac `sCopy` >> simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at saCopy x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  `!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)` by (rpt strip_tac >> simp[]) >>
  `ci_mono saCopy sbCopy` by
    (qpat_assum `compile_iter_elem_copy c addr _ _ _ _ _ _ _ = _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[cj 6 ci_mono_stmt_helpers,pairTheory.SND]) >>
  `sa.cs_next_var <= sbCopy.cs_next_var` by (fs[ci_mono_def] >> decide_tac) >>
  suspend "outer"
QED

Resume for_nonslot_array_element_prepare_reached[scope]:
  use_facts
    [(`typed_copy_state_frame saCopy _ _ sCopy t`, `typed_copy_state_frame`),
     (`return_buf_frame d c saCopy sCopy`, `return_buf_frame`),
     (`FLOOKUP bc.ce_vars id = _`, `FLOOKUP _.ce_vars _ = _`)]
    irule for_nonslot_array_install_copy_scope >>
  simp[] >> conj_tac >- (qexistsl [`GCopy`,`tnCopy`] >> simp[]) >>
  conj_tac
  >- (qpat_assum `?inst. MEM inst (fn_insts func) /\ _`
        (qx_choose_then `inst` (map_every assume_tac o CONJUNCTS)) >>
      qexists_tac `inst` >> fs[]) >>
  qexists_tac `sbCopy` >> simp[]
QED

Resume for_nonslot_array_element_prepare_reached[outer]:
  `!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==>
    (i IN tnf.t_mem <=> i IN tn.t_mem)` by simp[] >>
  use_facts
    [(`stmt_state_rel H0 ctx func c cx es s`, `stmt_state_rel`),
     (`typed_copy_state_frame sa _ _ s t`, `typed_copy_state_frame`),
     (`push_scope_with_var id dtv v es = (INL (),ee)`, `push_scope_with_var _ _ _ _ = _`),
     (`alloca_frame c es0 sa0 s0 bc (es with scopes updated_by CONS FEMPTY) s`,
      `alloca_frame`)]
    (drule_all_then (map_every assume_tac o CONJUNCTS)) for_nonslot_array_copy_outer_frames >>
  qexistsl [`v`,`ee`,`t`,`Gf`,`tnf`] >> asm_rewrite_tac[]
QED

Finalise for_nonslot_array_element_prepare_reached
