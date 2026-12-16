(* Copy from the actual indexed address. Memory certifies the source using
   the capture and pre-address state; Code uses the reached immutable view.
   Neither branch installs the loop scope. *)
Theory bodyFullForArrayReachedCopy
Ancestors
  bodyFullForArrayMemoryCopy bodyFullForArrayCodeElement forArrayIteratorSource
  bodyInvSplit exprSimHypsDefs loweringStateRelDefs loweringPosts bodyPtrDefs
  stmtLowering compileEnv freshWrites typedMemoryCopy fragGasOriginPtrLoop
  exprSimLayoutTransport vyperTypeArgFits vyperTypeSystem valueEncodingTyping
  vyperValueOperation venomState finite_map words

(* Select the contextual head before resolving a copy-kernel premise. *)
fun resolve_head head =
  disch_then (fn rule =>
    qhdtm_assum head (fn fact => resolve_then (Pat head) mp_tac fact rule))

Theorem for_nonslot_array_reached_copy_at_address:
  (loc = LocMemory \/ loc = LocCode) /\
  compile_iter_elem_copy c (Var out) (Var xd) stride loc (is_slot_addressed loc) fty sty
    saCopy = ((),sbCopy) /\
  type_widens_to (get_tenv cx) sty fty /\ stride = type_memory_size stv /\
  evaluate_type (get_tenv cx) (ArrayT sty bd) = SOME (ArrayTV stv bd) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) fty = SOME dtv /\
  vs = MAP Value (array_elements (ArrayTV stv bd) av) /\ k < LENGTH vs /\
  contract_inv mods exps ctx c cx /\ expr_sim_inv_mods mods c cx env es /\
  lookup_var out sCopy = SOME (bw + n2w ((case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride)) /\
  not_fresh_at saCopy out /\ op_taint tnCopy (Var out) = {} /\
  not_fresh_at saCopy xd /\ FLOOKUP sCopy.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  lookup_var xd sCopy = SOME dw /\ ptr_covers GCopy tnCopy xd sCopy capacity /\
  allocas_from lo sCopy /\ (ctx_has_dalloca ctx ==> allocas_below_fmp sCopy) /\
  fn_has_code saCopy sbCopy func /\ ~sCopy.vs_halted /\
  sCopy.vs_current_bb = saCopy.cs_current_bb /\ sCopy.vs_inst_idx = LENGTH saCopy.cs_current_insts /\
  (loc = LocMemory ==>
    capacity = type_memory_size dtv /\ type_memory_bytes c fty = type_memory_size dtv /\
    post_value_type c e = ArrayT sty bd /\ read_result cx rv em = (INL (ArrayV av),em) /\
    (rv = Value (ArrayV av) ==> value_has_type (ArrayTV stv bd) (ArrayV av)) /\
    ptr_vv_ok cx (post_value_type c e) rv vv em Gu tu u /\
    (rv = Value (ArrayV av) ==>
      (vv_own c cx (post_value_type c e) sa0 sbExpr em rv vv u \/
       expr_writes_ok (λ_. F) e /\
       vv_widened_local c cx e (post_value_type c e) em (ArrayV av) vv u) /\
      (!ty p. vv = LocatedValue ty p ==> p.ptr_location = LocMemory)) /\
    (vv_location vv = NONE \/ vv_location vv = SOME LocMemory) /\
    (rv = Value (ArrayV av) \/ ?name path. rv = PlaceR (MemoryPlace name path)) /\
    (!name path. for_array_local_path e rv em name path ==>
      OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
        (lookup_scopes name es.scopes) =
      OPTION_MAP (\entry. (entry.type,evaluate_subscripts entry.type entry.value path))
        (lookup_scopes name em.scopes)) /\
    (!name path. rv = PlaceR (MemoryPlace name path) ==>
      runtime_place_typed cx em (MemoryPlace name path) (ArrayTV stv bd)) /\
    (!name path. rv = PlaceR (MemoryPlace name path) ==>
      ?entry. lookup_scopes name em.scopes = SOME entry /\
        evaluate_subscripts entry.type entry.value path = INL (ArrayV av)) /\
    (!name root sz w. FLOOKUP c.ce_vars name = SOME (PtrVar (Var root) sz) /\
      lookup_var root u = SOME w ==> lookup_var root s = SOME w) /\
    alloca_frame c em sbExpr u c es s /\
    (!aid r. FLOOKUP u.vs_allocas aid = SOME r ==> FLOOKUP s.vs_allocas aid = SOME r) /\
    (!aid b len i. FLOOKUP u.vs_allocas aid = SOME (b,len) /\
      aid < sbExpr.cs_next_id /\
      (!name lb lsz. local_region c em.scopes u name lb lsz ==>
        b + len <= lb \/ lb + lsz <= b) /\
      b <= i /\ i < b + len /\ i IN tn.t_mem ==> i IN tu.t_mem) /\
    eval_operand (vv_operand vv) u = SOME bw /\ eval_operand (vv_operand vv) s = SOME bw /\
    vv_post H ctx func c cx e es0 sa0 sbExpr s0 em rv vv u /\
    stmt_state_rel (H : (bool # bytes32 # type_value) list # num list) ctx func c cx es s /\
    ghost_inv_at (DF H) lo d c cx es G tn s /\
    op_prov GCopy (Var out) = op_prov Gu (vv_operand vv) /\
    sCopy.vs_memory = s.vs_memory /\ sCopy.vs_alloca_next = s.vs_alloca_next /\
    sCopy.vs_allocas = s.vs_allocas /\ tnCopy.t_mem = tn.t_mem /\
    lookup_scopes id es.scopes = NONE /\
    FLOOKUP bc.ce_vars id = SOME (PtrVar (Var xd) capacity) /\
    (!name. name <> id ==> FLOOKUP bc.ce_vars name = FLOOKUP c.ce_vars name) /\
    local_ptrs_reserved bc sbCopy /\ cenv_top_ext c bc (FEMPTY :: es.scopes) /\
    sbExpr.cs_next_id <= aidItem /\
    (?inst. MEM inst (fn_insts func) /\ inst.inst_outputs = [xd] /\ inst.inst_id = aidItem) /\
    fn_inst_ids_distinct func /\ lo <= sCopy.vs_alloca_next) /\
  (loc = LocCode ==>
    stmt_state_rel H ctx func c cx es sCopy /\ ghost_inv_at (DF H) lo d c cx es GCopy tnCopy sCopy /\
    dead_lo_ok H (DF H) lo c cx /\
    immutable_holds c cx (ArrayT sty bd) (Value (ArrayV av)) bw es sCopy /\
  (immutable_holds (c with ce_is_ctor := F) cx (ArrayT sty bd) (Value (ArrayV av)) bw es sCopy \/
   (immutable_base_zero c sCopy /\
    w2n bw + type_memory_size (ArrayTV stv bd) <= lo /\
    (!mem. bodyPtrDefs$mem_agree_outside tnCopy.t_mem sCopy.vs_memory mem ==>
      val_in_memory (ArrayTV stv bd) (ArrayV av) (w2n bw) mem))) /\
    punnable c sty fty /\ stride = elem_size_in_location c LocCode sty /\ stride <= capacity /\
    op_prov GCopy (Var out) = NONE /\ local_ptrs_reserved c saCopy) ==>
  ?v t Gf tnf.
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
      FLOOKUP Gf p = FLOOKUP GCopy p /\ op_taint tnf (Var p) = op_taint tnCopy (Var p))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `loc = LocMemory \/ loc = LocCode` DISJ_CASES_TAC >>
  pop_assum SUBST_ALL_TAC >>
  qpat_x_assum `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [is_slot_addressed_def])
  >- (qpat_x_assum `LocMemory = LocCode ==> _` kall_tac >>
      qpat_x_assum `LocMemory = LocMemory ==> _`
        (map_every assume_tac o CONJUNCTS o REWRITE_RULE []) >>
      drule_at (Pat `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`)
        (INST_TYPE [alpha |-> ``:256``] for_nonslot_array_memory_copy_reached) >>
      resolve_head `vv_post` >>
      resolve_head `ptr_vv_ok` >>
      resolve_head `ghost_inv_at` >>
      disch_then (drule_at (Pat `FLOOKUP _.ce_vars _ = _`)) >>
      resolve_head `expr_sim_inv_mods` >>
      resolve_head `contract_inv` >>
      disch_then (drule_at (Pat `read_result _ _ _ = _`)) >>
      disch_then (drule_at (Pat `post_value_type _ _ = _`)) >>
      disch_then (drule_at (Pat `eval_operand (vv_operand _) _ = _`)) >>
      disch_then irule >> simp[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_assum `?inst. MEM inst (fn_insts func) /\ _`
        (qx_choose_then `inst` strip_assume_tac) >>
      qexists_tac `inst` >> simp[]) >>
  qpat_x_assum `LocCode = LocMemory ==> _` kall_tac >>
  qpat_x_assum `LocCode = LocCode ==> _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE []) >>
  `compile_iter_elem_copy c (Var out) (Var xd) stride LocCode F sty sty saCopy =
      ((),sbCopy)` by
    (qpat_x_assum `compile_iter_elem_copy _ _ _ _ LocCode F fty sty _ = _` mp_tac >>
     simp[compile_iter_elem_copy_def]) >>
  `arg_type_fits sty fty` by fs[type_widens_to_def] >>
  `!v b mem. val_in_memory stv v b mem <=> val_in_memory dtv v b mem` by
    (mp_tac (Q.INST [`cenv` |-> `c`, `tenv` |-> `get_tenv cx`]
       compatible_layout_memory) >>
     impl_tac >-
       (rpt strip_tac >> irule typed_copy_memory_size >>
        qexists_tac `get_tenv cx` >>
        qpat_assum `expr_sim_inv_mods _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
        simp[] >> rpt strip_tac >>
        qpat_assum `!name fields. FLOOKUP c.ce_struct_fields name = SOME fields ==> _`
          (drule_then (ACCEPT_TAC o cj 2))) >>
     disch_then (mp_tac o Q.SPECL [`sty`,`fty`,`stv`,`dtv`] o cj 1) >>
     simp[]) >>
  drule_at (Pat `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`)
    for_nonslot_array_code_copy_reached >>
  resolve_head `immutable_holds` >>
  resolve_head `stmt_state_rel` >>
  resolve_head `ghost_inv_at` >>
  resolve_head `expr_sim_inv_mods` >>
  resolve_head `contract_inv` >>
  disch_then (qspecl_then [`vs`,`k`,`explicit`,`dw`,`stv`,`capacity`,`aidItem`,`PG`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`v`,`t`,`Gf`,`tnf`]
    (map_every assume_tac o CONJUNCTS)) >>
  `value_has_type dtv v` by
    (drule_all type_widens_to_value_has_type >> simp[]) >>
  qexistsl [`v`,`t`,`Gf`,`tnf`] >>
  simp[value_has_type_val_wf] >> metis_tac[]
QED
