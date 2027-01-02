(* Copy from the actual indexed address. Memory certifies the source using
   the capture and pre-address state; Code uses the reached immutable view.
   Neither branch installs the loop scope. *)
Theory bodyFullForArrayReachedCopy
Ancestors
  memoryValueTyping[qualified]
  bodyFullForArrayMemoryCopy bodyFullForArrayCodeElement forArrayIteratorSource
  bodyInvSplit exprSimHypsDefs loweringStateRelDefs loweringPosts bodyPtrDefs
  stmtLowering compileEnv freshWrites typedMemoryCopy fragGasOriginPtrLoop
  exprSimLayoutTransport vyperTypeArgFits vyperTypeSystem valueEncodingTyping
  vyperValueOperation venomState finite_map words
  bodyFullForMemoryElementDispatch exprOperandVar typedCopyOriginPtrBase
  stateRelProj venomMemDefs exprLoweringProps assignTuplePtrCopyLen ptrDiscipline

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
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (sCopy,GCopy,tnCopy) [] (OK t,Gf,tnf)) /\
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
      qpat_assum `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`
        (mp_then (Pat `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`) mp_tac
          (INST_TYPE [alpha |-> ``:256``] for_nonslot_array_memory_copy_reached)) >>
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
  drule_all (cj 1 memoryValueTypingTheory.arg_type_fits_val_wf) >>
  simp[] >> metis_tac[]
QED

Theorem for_code_array_element_staged:
  contract_inv mods exps ctx c cx /\ expr_sim_inv_mods mods c cx env es /\
  stmt_state_rel (H : (bool # bytes32 # type_value) list # num list) ctx func c cx es s /\
  ghost_inv_at (DF H) lo d c cx es G tn s /\ dead_lo_ok H (DF H) lo c cx /\
  immutable_holds c cx (ArrayT sty bd) (Value (ArrayV av)) bw es s /\
  immutable_holds (c with ce_is_ctor := F) cx (ArrayT sty bd) (Value (ArrayV av)) bw es s /\
  evaluate_type (get_tenv cx) (ArrayT sty bd) = SOME (ArrayTV stv bd) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) fty = SOME dtv /\
  type_widens_to (get_tenv cx) sty fty /\ ~is_word_type fty /\
  type_memory_bytes c fty = type_memory_size dtv /\ type_memory_size dtv <= capacity /\
  vs = MAP Value (array_elements (ArrayTV stv bd) av) /\ k < LENGTH vs /\
  stride = elem_size_in_location c LocCode sty /\ stride = type_memory_size stv /\
  lookup_var out s = SOME (bw + n2w ((case bd of Fixed _ => 0 | Dynamic _ => 32) + k * stride)) /\
  not_fresh_at sa out /\ op_taint tn (Var out) = {} /\ op_prov G (Var out) = NONE /\
  compile_iter_elem_copy c (Var out) (Var xs) stride LocCode F sty sty sa = ((),sm) /\
  compile_store_memory c (Var xs) (Var xd) fty sty sm = ((),sb) /\
  ci_mono sa sm /\ local_ptrs_reserved c sa /\
  aidStage <> aidItem /\
  FLOOKUP s.vs_allocas aidStage = SOME (w2n sw,stride) /\
  not_fresh_at sa xs /\ lookup_var xs s = SOME sw /\ ptr_covers G tn xs s stride /\
  FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,capacity) /\
  not_fresh_at sa xd /\ lookup_var xd s = SOME dw /\ ptr_covers G tn xd s capacity /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sm func /\ fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?v m Gm tnm t Gf tnf.
    EL k vs = Value v /\ value_has_type dtv v /\ val_wf dtv v /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK m,Gm,tnm)) /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (m,Gm,tnm) [] (OK t,Gf,tnf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    val_in_memory dtv v (w2n dw) t.vs_memory /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    FLOOKUP t.vs_allocas aidItem = SOME (w2n dw,capacity) /\
    lookup_var xd t = SOME dw /\ ptr_covers Gf tnf xd t capacity /\
    typed_copy_state_frame sa (w2n sw) stride s m /\
    typed_copy_state_frame sm (w2n dw) capacity m t /\
    (!i. ~(w2n sw <= i /\ i < w2n sw + stride) ==> (i IN tnm.t_mem <=> i IN tn.t_mem)) /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + capacity) ==> (i IN tnf.t_mem <=> i IN tnm.t_mem)) /\
    tnm.t_stor = tn.t_stor /\ tnm.t_trans = tn.t_trans /\ tnm.t_imm = tn.t_imm /\
    tnf.t_stor = tnm.t_stor /\ tnf.t_trans = tnm.t_trans /\ tnf.t_imm = tnm.t_imm /\
    (!x. not_fresh_at sa x ==> FLOOKUP Gm x = FLOOKUP G x /\
       op_taint tnm (Var x) = op_taint tn (Var x)) /\
    (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP Gm x /\
       op_taint tnf (Var x) = op_taint tnm (Var x))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_at (Pat `compile_iter_elem_copy _ _ _ _ _ _ _ _ _ = _`)
    bodyFullForArrayCodeElementTheory.for_nonslot_array_code_copy_reached >>
  resolve_head `immutable_holds` >>
  resolve_head `stmt_state_rel` >>
  resolve_head `ghost_inv_at` >>
  resolve_head `expr_sim_inv_mods` >>
  resolve_head `contract_inv` >>
  disch_then (qspecl_then [`vs`,`k`,`explicit`,`sw`,`stv`,`stride`,`aidStage`,`PG`] mp_tac) >>
  impl_tac >-
    ((rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC))
     >- (disj1_tac >> first_assum ACCEPT_TAC) >> simp[NoAsms]) >>
  disch_then (qx_choosel_then [`v`,`m`,`Gm`,`tnm`] (map_every assume_tac o CONJUNCTS)) >>
  `acyclic_struct_metadata c.ce_struct_fields` by
    (drule_then ACCEPT_TAC bodyInvCodePropsTheory.contract_inv_acyclic_struct_metadata) >>
  `sfields_tenv_consistent c.ce_struct_fields (get_tenv cx) /\
    (!name fields. FLOOKUP c.ce_struct_fields name = SOME fields ==>
      ALL_DISTINCT (MAP FST fields) /\
      EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
        sz = type_memory_size tv) fields)` by
    (qpat_assum `expr_sim_inv_mods _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rpt gen_tac >> disch_tac >>
     qpat_assum `!name fields. FLOOKUP c.ce_struct_fields name = _ ==> _`
       (drule_then ACCEPT_TAC)) >>
  `m.vs_allocas = s.vs_allocas /\ m.vs_alloca_next = s.vs_alloca_next /\
   (!x. not_fresh_at sa x ==> lookup_var x m = lookup_var x s)` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality]) >>
  `alloca_inv m /\ m.vs_alloca_next < dimword (:256)` by
    (qpat_assum `stmt_state_rel H ctx func c cx es s` (fn th =>
       assume_tac (cj 2 (MATCH_MP stmt_state_rel_local_ptrs_alloca th)) >>
       assume_tac (MATCH_MP alloca_room_next_lt (MATCH_MP stmt_state_rel_alloca_room th))) >>
     rewrite_tac[alloca_inv_def,alloca_next_valid_def,allocas_non_overlapping_def] >>
     qpat_assum `m.vs_allocas = s.vs_allocas` (pure_rewrite_tac o single) >>
     qpat_assum `m.vs_alloca_next = s.vs_alloca_next` (pure_rewrite_tac o single) >>
     conj_tac >-
       qpat_assum `alloca_inv s` (ACCEPT_TAC o
         REWRITE_RULE [alloca_inv_def,alloca_next_valid_def,allocas_non_overlapping_def]) >>
     first_assum ACCEPT_TAC) >>
  `not_fresh_at sm xs /\ not_fresh_at sm xd` by
    (conj_tac >> irule compiler_ci_mono_not_fresh >> qexists_tac `sa` >> simp[]) >>
  `ptr_covers Gm tnm xd m capacity /\ lookup_var xd m = SOME dw` by
    (conj_tac >-
      (irule ptr_covers_lookup_frame >> qexistsl [`G`,`s`,`tn`] >> simp[]) >>
     simp[]) >>
  `allocas_from lo m /\ (ctx_has_dalloca ctx ==> allocas_below_fmp m)` by
    (drule_then (fn th => simp[th,allocas_from_def]) typed_copy_state_frame_allocas_below_fmp >>
     fs[allocas_from_def]) >>
  qpat_assum `compile_store_memory _ _ _ _ _ _ = _`
    (mp_then Any mp_tac for_staged_element_store_frame) >>
  disch_then (qspecl_then [`v`,`tnm`,`get_tenv cx`,`sw`,`stv`,`m`,`lo`,`func`,`explicit`,
    `dw`,`dtv`,`ctx`,`capacity`,`aidStage`,`aidItem`,`PG`,`Gm`] mp_tac) >>
  impl_tac >-
    (qpat_assum `stride = type_memory_size stv` (pure_rewrite_tac o single o SYM) >>
     (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >> simp[]) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`v`,`m`,`Gm`,`tnm`,`t`,`Gf`,`tnf`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
