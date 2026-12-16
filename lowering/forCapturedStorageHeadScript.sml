Theory forCapturedStorageHead
Ancestors
  forCapturedStorageHeadPrefix forIterCondition bodyFullForStorage bodyFullShared bodySimFull
  forCapturedStorageLive slotCopyExecution freshWrites bodyFullPreds
  bodyFullForMemoryElementDispatch typedMemoryCopy venomMemDefs loweringPosts valueEncodingProps
  vyperTypeArgFits exprSimLayoutTransport context
  bodyPtrDefs stmtSimDefs compileEnv emitHelper venomState venomExecSemantics
  ptrDiscipline venomInst vyperStorageFootprint vyperStoragePlaceObserved
  vyperInterpreter vyperState vyperTypeValues words finite_map list

Theorem for_captured_storage_element_direct:
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME dtv /\
  type_widens_to (get_tenv cx) sty typ /\ punnable c sty typ /\
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes c ty = type_memory_size tv) /\
  value_has_type stv v /\
  read_result cx (PlaceR (StoragePlace tr addr stv)) es = (INL v,es) /\
  type_memory_size stv <= nb /\
  compile_slot_to_memory (Var ep) (Var p) (type_slot_size stv)
    (slot_loc tr) sa = (slot_copy_body sa,sb) /\
  storage_holds cx tr sty (PlaceR (StoragePlace tr addr stv)) addr es s /\
  ptr_vv_ok cx sty (PlaceR (StoragePlace tr addr stv))
    (LocatedValue sty (mk_ptr (Var ep) (slot_loc tr))) es G tn s /\
  eval_operand (Var ep) s = SOME addr /\ op_taint tn (Var ep) = {} /\
  slot_copy_external sa (Var ep) /\ not_fresh_at sa p /\
  lookup_var p s = SOME dw /\ ptr_covers G tn p s nb /\
  w2n dw + nb < dimword (:256) /\ w2n dw + nb <= s.vs_alloca_next /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted /\
  lookup_block sa.cs_current_bb func.fn_blocks =
    SOME <|bb_label := sa.cs_current_bb;
           bb_instructions := sa.cs_current_insts ++ slot_copy_init_insts sa|> /\
  lookup_block (slot_copy_cond sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_cond sa;
           bb_instructions := slot_copy_cond_insts sa (type_slot_size stv)|> /\
  lookup_block (slot_copy_body sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_body sa;
           bb_instructions := slot_copy_body_insts sa (Var ep) (Var p)
             (if tr then TLOAD else SLOAD)|> /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?t Gf tnf.
    value_has_type dtv v /\ val_wf dtv v /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    lookup_var p t = SOME dw /\ ptr_covers Gf tnf p t nb /\
    typed_copy_state_frame sa (w2n dw) nb s t /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + nb) ==> (i IN tnf.t_mem <=> i IN tn.t_mem)) /\
    tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> FLOOKUP Gf x = FLOOKUP G x /\
       op_taint tnf (Var x) = op_taint tn (Var x))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `compile_iter_elem_copy c (Var ep) (Var p) (type_slot_size stv)
     (slot_loc tr) T sty sty sa = ((),sb)` by
    simp[stmtLoweringTheory.compile_iter_elem_copy_def,comp_ignore_bind_def,
         comp_bind_def,comp_return_def] >>
  `ptr_covers G tn p s (type_memory_size stv)` by
    (irule reasonCopySourcePtrTheory.ptr_covers_mono >> qexists `nb` >> simp[]) >>
  `w2n dw + type_memory_size stv < dimword (:256) /\
    w2n dw + type_memory_size stv <= s.vs_alloca_next /\ type_slot_size stv < dimword (:256)` by
    (qpat_assum `type_memory_size stv <= nb` mp_tac >>
     qpat_assum `w2n dw + nb < dimword (:256)` mp_tac >>
     qpat_assum `w2n dw + nb <= s.vs_alloca_next` mp_tac >>
     simp[NoAsms, type_memory_size_slots] >> decide_tac) >>
  drule_all for_storage_source_copy_to_scratch >>
  disch_then (qspec_then `PG`
    (qx_choosel_then [`v'`,`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS))) >>
  `v' = v` by
    (qpat_assum `read_result cx _ es = (INL v',es)` mp_tac >>
     qpat_assum `read_result cx _ es = (INL v,es)` (pure_rewrite_tac o single) >> simp[NoAsms]) >>
  pop_assum SUBST_ALL_TAC >>
  `value_has_type dtv v` by
    (drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> simp[]) >>
  `!mem. val_in_memory stv v (w2n dw) mem <=> val_in_memory dtv v (w2n dw) mem` by
    (qpat_assum `!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==> _`
       (fn sizes => mp_tac (Q.SPECL [`sty`,`typ`,`stv`,`dtv`]
          (cj 1 (MATCH_MP exprSimLayoutTransportTheory.compatible_layout_memory sizes)))) >>
     `arg_type_fits sty typ` by
       (qpat_assum `type_widens_to (get_tenv cx) sty typ` mp_tac >>
        simp[NoAsms,vyperTypeSystemTheory.type_widens_to_def] >>
        metis_tac[vyperTypeSystemTheory.arg_type_fits_refl]) >>
     simp[]) >>
  qexistsl [`t`,`Gf`,`tnf`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[valueEncodingTypingTheory.value_has_type_val_wf] >>
  conj_tac >-
    (gen_tac >> qpat_assum `!D explicit. gas_origin_ptr_path _ (s,G,tn) [] (OK t,Gf,tnf)`
      (qspecl_then [`D`,`explicit`] ACCEPT_TAC)) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (rpt strip_tac >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qexistsl [`G`,`s`,`tn`] >> simp[]) >>
  conj_tac >-
    (irule typed_copy_state_frame_subinterval >>
     qexistsl [`w2n dw`,`type_memory_size stv`] >> simp[]) >>
  conj_tac >-
    (rpt strip_tac >>
     `~(w2n dw <= i /\ i < w2n dw + type_memory_size stv)` by decide_tac >>
     first_assum (drule_then ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_captured_storage_element_staged:
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME dtv /\
  type_widens_to (get_tenv cx) sty typ /\ ~is_word_type typ /\
  value_has_type stv v /\
  read_result cx (PlaceR (StoragePlace tr addr stv)) es = (INL v,es) /\
  acyclic_struct_metadata c.ce_struct_fields /\
  sfields_tenv_consistent c.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP c.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  type_memory_bytes c typ = type_memory_size dtv /\ type_memory_size dtv <= nb /\
  compile_iter_elem_copy c (Var ep) (Var scratch) (type_slot_size stv)
    (slot_loc tr) T sty sty sa = ((),sm) /\
  compile_slot_to_memory (Var ep) (Var scratch) (type_slot_size stv)
    (slot_loc tr) sa = (slot_copy_body sa,sm) /\
  compile_store_memory c (Var scratch) (Var p) typ sty sm = ((),sb) /\
  ci_mono sa sm /\ fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  storage_holds cx tr sty (PlaceR (StoragePlace tr addr stv)) addr es s /\
  ptr_vv_ok cx sty (PlaceR (StoragePlace tr addr stv))
    (LocatedValue sty (mk_ptr (Var ep) (slot_loc tr))) es G tn s /\
  eval_operand (Var ep) s = SOME addr /\ op_taint tn (Var ep) = {} /\
  slot_copy_external sa (Var ep) /\ not_fresh_at sa scratch /\
  lookup_var scratch s = SOME sw /\ ptr_covers G tn scratch s (type_memory_size stv) /\
  alloca_inv s /\ s.vs_alloca_next < dimword (:256) /\ aidStage <> aidItem /\
  FLOOKUP s.vs_allocas aidStage = SOME (w2n sw,type_memory_size stv) /\
  FLOOKUP s.vs_allocas aidItem = SOME (w2n dw,nb) /\
  not_fresh_at sa p /\ lookup_var p s = SOME dw /\ ptr_covers G tn p s nb /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted /\
  lookup_block sa.cs_current_bb func.fn_blocks =
    SOME <|bb_label := sa.cs_current_bb;
           bb_instructions := sa.cs_current_insts ++ slot_copy_init_insts sa|> /\
  lookup_block (slot_copy_cond sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_cond sa;
           bb_instructions := slot_copy_cond_insts sa (type_slot_size stv)|> /\
  lookup_block (slot_copy_body sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_body sa;
           bb_instructions := slot_copy_body_insts sa (Var ep) (Var scratch)
             (if tr then TLOAD else SLOAD)|> /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?m Gm tnm t Gf tnf.
    value_has_type dtv v /\ val_wf dtv v /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK m,Gm,tnm)) /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (m,Gm,tnm) [] (OK t,Gf,tnf)) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (!mem. mem_agree_outside tnf.t_mem t.vs_memory mem ==>
      val_in_memory dtv v (w2n dw) mem) /\
    FLOOKUP t.vs_allocas aidItem = SOME (w2n dw,nb) /\
    lookup_var p t = SOME dw /\ ptr_covers Gf tnf p t nb /\
    typed_copy_state_frame sa (w2n sw) (type_memory_size stv) s m /\
    typed_copy_state_frame sm (w2n dw) nb m t /\
    (!i. ~(w2n sw <= i /\ i < w2n sw + type_memory_size stv) ==>
      (i IN tnm.t_mem <=> i IN tn.t_mem)) /\
    (!i. ~(w2n dw <= i /\ i < w2n dw + nb) ==> (i IN tnf.t_mem <=> i IN tnm.t_mem)) /\
    tnm.t_stor = tn.t_stor /\ tnm.t_trans = tn.t_trans /\ tnm.t_imm = tn.t_imm /\
    tnf.t_stor = tnm.t_stor /\ tnf.t_trans = tnm.t_trans /\ tnf.t_imm = tnm.t_imm /\
    (!x. not_fresh_at sa x ==> FLOOKUP Gm x = FLOOKUP G x /\
       op_taint tnm (Var x) = op_taint tn (Var x)) /\
    (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP Gm x /\
       op_taint tnf (Var x) = op_taint tnm (Var x))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `w2n sw + type_memory_size stv <= s.vs_alloca_next` by
    (irule allocaSiteResourceTheory.alloca_site_registered_below >> simp[] >>
     qexists_tac `aidStage` >> first_assum ACCEPT_TAC) >>
  `w2n sw + type_memory_size stv < dimword (:256) /\ type_slot_size stv < dimword (:256)` by
    (qpat_assum `w2n sw + type_memory_size stv <= s.vs_alloca_next` mp_tac >>
     qpat_assum `s.vs_alloca_next < dimword (:256)` mp_tac >>
     simp[NoAsms, type_memory_size_slots] >> decide_tac) >>
  drule_all for_storage_source_copy_to_scratch >>
  disch_then (qspec_then `PG`
    (qx_choosel_then [`v'`,`m`,`Gm`,`tnm`] (map_every assume_tac o CONJUNCTS))) >>
  `v' = v` by
    (qpat_assum `read_result cx _ es = (INL v',es)` mp_tac >>
     qpat_assum `read_result cx _ es = (INL v,es)` (pure_rewrite_tac o single) >> simp[NoAsms]) >>
  pop_assum SUBST_ALL_TAC >>
  `m.vs_allocas = s.vs_allocas /\ m.vs_alloca_next = s.vs_alloca_next /\
   (!x. not_fresh_at sa x ==> lookup_var x m = lookup_var x s)` by
    (qpat_assum `typed_copy_state_frame _ _ _ _ _`
       (mp_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     simp[NoAsms,venom_state_component_equality]) >>
  `alloca_inv m /\ m.vs_alloca_next < dimword (:256)` by
    (rewrite_tac[alloca_inv_def,alloca_next_valid_def,allocas_non_overlapping_def] >>
     qpat_assum `m.vs_allocas = s.vs_allocas` (pure_rewrite_tac o single) >>
     qpat_assum `m.vs_alloca_next = s.vs_alloca_next` (pure_rewrite_tac o single) >>
     conj_tac >-
       qpat_assum `alloca_inv s` (ACCEPT_TAC o
         REWRITE_RULE [alloca_inv_def,alloca_next_valid_def,allocas_non_overlapping_def]) >>
     first_assum ACCEPT_TAC) >>
  `not_fresh_at sm scratch /\ not_fresh_at sm p` by
    (conj_tac >> irule exprOperandVarTheory.compiler_ci_mono_not_fresh >>
     qexists_tac `sa` >> simp[]) >>
  `ptr_covers Gm tnm p m nb /\ lookup_var p m = SOME dw` by
    (conj_tac >-
      (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
       qexistsl [`G`,`s`,`tn`] >> simp[]) >>
     simp[]) >>
  qpat_assum `compile_store_memory _ _ _ _ _ _ = _`
    (mp_then Any mp_tac bodyFullForMemoryElementDispatchTheory.for_staged_element_store_frame) >>
  disch_then (qspecl_then [`v`,`tnm`,`get_tenv cx`,`sw`,`stv`,`m`,`lo`,`func`,`explicit`,
    `dw`,`dtv`,`ctx`,`nb`,`aidStage`,`aidItem`,`PG`,`Gm`] mp_tac) >>
  impl_tac >-
    ((rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >> simp[]) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`m`,`Gm`,`tnm`,`t`,`Gf`,`tnf`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> qpat_assum `!D explicit. gas_origin_ptr_path _ (s,G,tn) [] (OK m,Gm,tnm)`
      (qspecl_then [`D`,`explicit`] ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* The scalar head and the copy meet at the actual copy-start state. *)

Theorem for_captured_storage_source_read[local]:
  stmt_state_rel H ctx func c cx ei u /\
  ghost_inv_at D lo d c cx ei G tn u /\
  dead_lo_ok H D lo c cx /\
  storage_place_observed H (StoragePlace tr addr stv) /\
  regions_consistent (FST H) /\ storage_well_formed_on cx ei (FST H) /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  type_widens_to (get_tenv cx) sty typ /\
  well_formed_type_value stv /\ 0 < type_slot_size stv /\
  eval_operand (Var ep) u = SOME addr /\ op_taint tn (Var ep) = {} ==>
  storage_holds cx tr sty (PlaceR (StoragePlace tr addr stv)) addr ei u /\
  ptr_vv_ok cx sty (PlaceR (StoragePlace tr addr stv))
    (LocatedValue sty (mk_ptr (Var ep) (slot_loc tr))) ei G tn u /\
  ?v. read_result cx (PlaceR (StoragePlace tr addr stv)) ei = (INL v,ei) /\
    value_has_type stv v /\ value_has_type tyv v /\ val_wf tyv v /\
    !tail. bind (read_result cx (PlaceR (StoragePlace tr addr stv)))
      (\w. push_scope_with_var id tyv w) (ei with gas_obs := tail) =
      (INL (), (ei with scopes :=
        (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
        ei.scopes) with gas_obs := tail)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `storage_holds cx tr sty (PlaceR (StoragePlace tr addr stv)) addr ei u` by
    drule_all_then ACCEPT_TAC for_storage_current_child_holds >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (irule for_storage_current_child_ptr >> simp[mk_ptr_def] >>
     qexistsl [`D`,`H`,`c`,`ctx`,`d`,`func`,`lo`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all (BETA_RULE (REWRITE_RULE [LET_THM] for_storage_current_read_push)) >>
  disch_then (qspec_then `id` (qx_choose_then `v` strip_assume_tac)) >>
  `value_has_type tyv v` by
    (drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> simp[]) >>
  qexists_tac `v` >>
  simp[valueEncodingTypingTheory.value_has_type_val_wf,
       push_scope_with_var_def,bind_def,return_def,evaluation_state_component_equality]
QED

Theorem for_captured_storage_head_full_kept:
  !body.
  0 < type_slot_size tyv /\ body_for_full_ok_mods c0.ce_modules exps cx tyv id body vs /\
  id NOTIN FDOM env.var_types /\
  declare_local c0 id typ sd = (bc,st) /\ c0.ce_alloca_locals /\
  type_memory_bytes c0 typ < 2 ** 64 /\
  (!l. FLOOKUP c0.ce_vars id = SOME l ==> ?q sz. l = PtrVar q sz) /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var p) nb) /\
  sa0.cs_next_var <= sb0.cs_next_var /\
  (!x. not_fresh_at sa0 x ==> not_fresh_at sa x) /\
  local_ptrs_reserved c0 sa /\ local_ptrs_reserved bc sa /\
  (!x cap. c0.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa0 x) /\
  (!x cap. c0.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa0 x) /\
  not_fresh_at sa p /\ not_fresh_at sa idx /\
  (!x. lvo = Var x ==> not_fresh_at sa x) /\ (!lbl. lvo <> Label lbl) /\
  (!scs. lookup_scopes id scs = NONE ==> not_local_ptr bc (FEMPTY::scs) p) /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
  inst.inst_outputs = [p] /\ inst.inst_id = sd.cs_next_id /\
  sa0.cs_next_id <= inst.inst_id /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo c0 cx) /\
  compile_iter_elem_copy bc (Var ep) (Var p) (type_slot_size tyv) (slot_loc tr) T typ typ sa = ((),sb0) /\
  compile_slot_to_memory (Var ep) (Var p) (type_slot_size tyv) (slot_loc tr) sa = (slot_copy_body sa,sb0) /\
  slot_copy_external sa (Var ep) /\
  lookup_block sa.cs_current_bb func.fn_blocks =
    SOME <|bb_label := sa.cs_current_bb;
           bb_instructions := sa.cs_current_insts ++ slot_copy_init_insts sa|> /\
  lookup_block (slot_copy_cond sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_cond sa;
           bb_instructions := slot_copy_cond_insts sa (type_slot_size tyv)|> /\
  lookup_block (slot_copy_body sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_body sa; bb_instructions :=
      slot_copy_body_insts sa (Var ep) (Var p) (if tr then TLOAD else SLOAD)|> /\
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = (if reread then
    iter_checked_prefix tr iid name bop idx lvo ++
      [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []]
    else [mk_inst (h - 2) EQ [Var idx;lvo] [dv];
          mk_inst (h - 1) JNZ [Var dv;Label exit;Label bod] []]) /\
  (reread ==> (?cap. bd = Dynamic cap) /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    for_index_in_bounds cx
      (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)) (LENGTH rs) ei = (INL T,ei)) /\
  lookup_block bod func.fn_blocks = SOME bb /\ sa.cs_current_bb = bod /\
  sa.cs_current_insts =
    [mk_inst h MUL [Var idx;Lit (n2w (type_slot_size tyv))] [ov]] ++
    (if (case bd of Fixed _ => F | Dynamic _ => T)
     then [mk_inst (h + 1) ADD [Lit 1w;Var ov] [tot]] else []) ++
    [mk_inst (h + if (case bd of Fixed _ => F | Dynamic _ => T) then 2 else 1) ADD
       [bop;Var (if (case bd of Fixed _ => F | Dynamic _ => T) then tot else ov)] [ep]] /\
  (!j. j < LENGTH sa.cs_current_insts ==>
       get_instruction bb j = SOME (fEL sa.cs_current_insts j)) /\
  ALL_DISTINCT (if (case bd of Fixed _ => F | Dynamic _ => T)
                then [dv;ov;tot;ep] else [dv;ov;ep]) /\
  outs = (if reread then MAP name [0;1;2;3;4] else [dv]) ++
    (case bd of Fixed _ => [ov;ep] | Dynamic _ => [ov;tot;ep]) /\
  (!x. MEM x outs ==> ~not_fresh_at sa0 x) /\
  ~MEM idx outs /\ ~MEM p outs /\
  (!x. lvo = Var x ==> ~MEM x outs) /\
  (!x. bop = Var x ==> ~MEM x outs) /\
  sbExpr.cs_next_var <= sa.cs_next_var /\ local_ptrs_reserved c0 sa0 /\
  storage_trace_domain cx st0 ei.storage_trace /\
  (!H. valid_horizon cx st0 H ei.storage_trace ==>
       ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,body)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,bd,vs,len)
         (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,ei,G,tn,s)) /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
        (INL T,ei with gas_obs := gs)) /\
  gas_admissible (eval_for cx tyv id body cur (a::rs)) (stmt_res_ok lctx) ei ==>
  (?v. !tail. bind (read_result cx a) (\w. push_scope_with_var id tyv w)
    (ei with gas_obs := tail) =
    (INL (), (ei with scopes :=
      (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
      ei.scopes) with gas_obs := tail)) /\
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) c0.ce_modules cx st0
    (bind (read_result cx a) (\v. push_scope_with_var id tyv v)) (ei,s,G,tn)
    (\H res eb Gf tnf z. res = INL () /\ eb.gas_obs = [] /\
      ?v k. eb = (ei with gas_obs := []) with scopes :=
        (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
        (ei with gas_obs := []).scopes /\
        read_result cx a ei = (INL v,ei) /\
        (push_scope_with_var id tyv v (ei with gas_obs := []) =
           (INL (), (ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) /\
         expr_sim_inv_mods c0.ce_modules bc cx (extend_local env id typ F)
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) /\
         ce_locals_declared bc (extend_local env id typ F) /\
         locals_alloc_ok bc (extend_local env id typ F) /\
         cenv_top_ext c0 bc
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes).scopes /\
         stmt_state_rel H ctx func bc cx
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) z /\
         storage_well_formed_on cx
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) (FST H) /\
         ghost_inv_at (DF H) lo d bc cx
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) Gf tnf z /\
         ret_pc_ok bc sb0 z /\ return_buf_frame d bc sb0 z /\
         return_buf_sep d bc
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) z /\
         (alloca_history func z /\
          (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
          s0.vs_alloca_next <= z.vs_alloca_next /\
          (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==>
                 lookup_var x z = SOME w) /\
          (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
                   FLOOKUP z.vs_allocas aid = SOME b) /\
          (!x. not_fresh_at sa0 x ==>
               FLOOKUP Gf x = FLOOKUP G0 x /\
               op_taint tnf (Var x) = op_taint tn0 (Var x)) /\
          alloca_frame c0 e0 sa0 s0 bc
            ((ei with gas_obs := []) with scopes :=
              (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
              (ei with gas_obs := []).scopes) z /\
          !aid off sz i.
            FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id /\
            (!name b sz'. local_region c0 e0.scopes s0 name b sz' ==>
                          off + sz <= b \/ b + sz' <= off) /\
            off <= i /\ i < off + sz /\ i IN tnf.t_mem ==> i IN tn0.t_mem) /\
         ~z.vs_halted /\ z.vs_current_bb = sb0.cs_current_bb /\
         z.vs_inst_idx = LENGTH sb0.cs_current_insts /\
         lookup_var idx z = SOME (n2w k) /\ FLOOKUP Gf idx = NONE /\
         op_taint tnf (Var idx) = {} /\ lookup_var p z = SOME dst /\
         eval_operand lvo z = SOME (n2w len) /\ op_prov Gf lvo = NONE /\
         op_taint tnf lvo = {} /\ allocas_from lo z /\
         FLOOKUP z.vs_allocas inst.inst_id = SOME (w2n dst,nb) /\
         ptr_covers Gf tnf p z nb /\
         !aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
                 FLOOKUP z.vs_allocas aid = SOME b) /\
        eval_operand bop z = SOME slot /\ op_taint tnf bop = {} /\ a::rs = DROP k vs /\
        body_stmts_full_ok_mods c0.ce_modules exps cx body /\
        gas_admissible (eval_stmts cx body) (stmt_res_ok (InLoop exit incr)) eb /\
        ctor_immutable_kept lo [] c0 cx s tn z tnf)
    (\H res ee gt r. F)
Proof
  gen_tac >> strip_tac >>
  qmatch_asmsub_rename_tac `body_for_full_ok_mods c0.ce_modules exps cx tyv id loop_body vs` >>
  mp_tac (Q.INST [`saCopy` |-> `sa`] for_captured_storage_head_prefix) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `k` (qx_choose_then `u`
    (qx_choose_then `Gu` (qx_choose_then `tnu` strip_assume_tac)))) >>
  qabbrev_tac `H0 = storage_trace_horizon ei.storage_trace` >>
  `valid_horizon cx st0 H0 ei.storage_trace` by
    simp[Abbr `H0`, GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_captured_storage_live _ _ _ _ _ _ _ /\ _`
    (qspec_then `H0` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H0,k,_,_,_,_,_)`
    (strip_assume_tac o REWRITE_RULE [for_captured_storage_live_def]) >>
  `return_buf_sep d c0 ei u` by
    (irule return_buf_sep_transport >> conj_tac
     >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >>
         qpat_assum `return_buf_sep (SOME _) c0 ei s`
           (mp_tac o CONJUNCT1 o REWRITE_RULE [return_buf_sep_def]) >>
         asm_rewrite_tac[allocas_from_def]) >>
     qexistsl [`c0`,`ei`,`s`] >> reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!name b sz. local_region c0 ei.scopes u name b sz <=> _`
       (rewrite_tac o single)) >>
  MATCH_MP_TAC for_storage_observed_head_from_prefix_kept >>
  qmatch_asmsub_abbrev_tac `eval_operand (Var ep) u = SOME addr` >>
  qexistsl [`lctx`,`tr`,`sd`,`ep`,`sa`,`st`,`cur`,`k`,`addr`,`u`,`Gu`,`tnu`] >>
  `k < LENGTH vs` by
    (qpat_assum `len = LENGTH vs` (rewrite_tac o single o SYM) >> first_assum ACCEPT_TAC) >>
  `w2n dst + nb < 2 ** 256` by
    (qpat_assum `w2n dst + nb < dimword (:256)` mp_tac >> simp[NoAsms, dimword_def]) >>
  `FLOOKUP u.vs_allocas sd.cs_next_id = SOME (w2n dst,nb) /\
   w2n dst + nb <= u.vs_alloca_next` by
    (map_every (fn q => qpat_assum q (rewrite_tac o single))
       [`u.vs_allocas = s.vs_allocas`,`u.vs_alloca_next = s.vs_alloca_next`] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `!name b sz. local_region c0 ei.scopes u name b sz ==>
     w2n dst + nb <= b \/ b + sz <= w2n dst` by
    (qpat_assum `!name b sz. local_region c0 ei.scopes u name b sz <=> _`
       (rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> for_captured_storage_live _ _ _ _ _ _ _ /\ _`
        (qspec_then `H` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_captured_storage_head_full:
  !body.
  0 < type_slot_size tyv /\ body_for_full_ok_mods c0.ce_modules exps cx tyv id body vs /\
  id NOTIN FDOM env.var_types /\
  declare_local c0 id typ sd = (bc,st) /\ c0.ce_alloca_locals /\
  type_memory_bytes c0 typ < 2 ** 64 /\
  (!l. FLOOKUP c0.ce_vars id = SOME l ==> ?q sz. l = PtrVar q sz) /\
  FLOOKUP bc.ce_vars id = SOME (PtrVar (Var p) nb) /\
  sa0.cs_next_var <= sb0.cs_next_var /\
  (!x. not_fresh_at sa0 x ==> not_fresh_at sa x) /\
  local_ptrs_reserved c0 sa /\ local_ptrs_reserved bc sa /\
  (!x cap. c0.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa0 x) /\
  (!x cap. c0.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa0 x) /\
  not_fresh_at sa p /\ not_fresh_at sa idx /\
  (!x. lvo = Var x ==> not_fresh_at sa x) /\ (!lbl. lvo <> Label lbl) /\
  (!scs. lookup_scopes id scs = NONE ==> not_local_ptr bc (FEMPTY::scs) p) /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
  inst.inst_outputs = [p] /\ inst.inst_id = sd.cs_next_id /\
  sa0.cs_next_id <= inst.inst_id /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo c0 cx) /\
  compile_iter_elem_copy bc (Var ep) (Var p) (type_slot_size tyv) (slot_loc tr) T typ typ sa = ((),sb0) /\
  compile_slot_to_memory (Var ep) (Var p) (type_slot_size tyv) (slot_loc tr) sa = (slot_copy_body sa,sb0) /\
  slot_copy_external sa (Var ep) /\
  lookup_block sa.cs_current_bb func.fn_blocks =
    SOME <|bb_label := sa.cs_current_bb;
           bb_instructions := sa.cs_current_insts ++ slot_copy_init_insts sa|> /\
  lookup_block (slot_copy_cond sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_cond sa;
           bb_instructions := slot_copy_cond_insts sa (type_slot_size tyv)|> /\
  lookup_block (slot_copy_body sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_body sa; bb_instructions :=
      slot_copy_body_insts sa (Var ep) (Var p) (if tr then TLOAD else SLOAD)|> /\
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = (if reread then
    iter_checked_prefix tr iid name bop idx lvo ++
      [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []]
    else [mk_inst (h - 2) EQ [Var idx;lvo] [dv];
          mk_inst (h - 1) JNZ [Var dv;Label exit;Label bod] []]) /\
  (reread ==> (?cap. bd = Dynamic cap) /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    for_index_in_bounds cx
      (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)) (LENGTH rs) ei = (INL T,ei)) /\
  lookup_block bod func.fn_blocks = SOME bb /\ sa.cs_current_bb = bod /\
  sa.cs_current_insts =
    [mk_inst h MUL [Var idx;Lit (n2w (type_slot_size tyv))] [ov]] ++
    (if (case bd of Fixed _ => F | Dynamic _ => T)
     then [mk_inst (h + 1) ADD [Lit 1w;Var ov] [tot]] else []) ++
    [mk_inst (h + if (case bd of Fixed _ => F | Dynamic _ => T) then 2 else 1) ADD
       [bop;Var (if (case bd of Fixed _ => F | Dynamic _ => T) then tot else ov)] [ep]] /\
  (!j. j < LENGTH sa.cs_current_insts ==>
       get_instruction bb j = SOME (fEL sa.cs_current_insts j)) /\
  ALL_DISTINCT (if (case bd of Fixed _ => F | Dynamic _ => T)
                then [dv;ov;tot;ep] else [dv;ov;ep]) /\
  outs = (if reread then MAP name [0;1;2;3;4] else [dv]) ++
    (case bd of Fixed _ => [ov;ep] | Dynamic _ => [ov;tot;ep]) /\
  (!x. MEM x outs ==> ~not_fresh_at sa0 x) /\
  ~MEM idx outs /\ ~MEM p outs /\
  (!x. lvo = Var x ==> ~MEM x outs) /\
  (!x. bop = Var x ==> ~MEM x outs) /\
  sbExpr.cs_next_var <= sa.cs_next_var /\ local_ptrs_reserved c0 sa0 /\
  storage_trace_domain cx st0 ei.storage_trace /\
  (!H. valid_horizon cx st0 H ei.storage_trace ==>
       ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,body)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,bd,vs,len)
         (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,ei,G,tn,s)) /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
        (INL T,ei with gas_obs := gs)) /\
  gas_admissible (eval_for cx tyv id body cur (a::rs)) (stmt_res_ok lctx) ei ==>
  (?v. !tail. bind (read_result cx a) (\w. push_scope_with_var id tyv w)
    (ei with gas_obs := tail) =
    (INL (), (ei with scopes :=
      (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
      ei.scopes) with gas_obs := tail)) /\
  gas_outcome_full_mods (DF,lo,explicit,ctx,func,PG) c0.ce_modules cx st0
    (bind (read_result cx a) (\v. push_scope_with_var id tyv v)) (ei,s,G,tn)
    (\H res eb Gf tnf z. res = INL () /\ eb.gas_obs = [] /\
      ?v k. eb = (ei with gas_obs := []) with scopes :=
        (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
        (ei with gas_obs := []).scopes /\
        read_result cx a ei = (INL v,ei) /\
        (push_scope_with_var id tyv v (ei with gas_obs := []) =
           (INL (), (ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) /\
         expr_sim_inv_mods c0.ce_modules bc cx (extend_local env id typ F)
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) /\
         ce_locals_declared bc (extend_local env id typ F) /\
         locals_alloc_ok bc (extend_local env id typ F) /\
         cenv_top_ext c0 bc
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes).scopes /\
         stmt_state_rel H ctx func bc cx
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) z /\
         storage_well_formed_on cx
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) (FST H) /\
         ghost_inv_at (DF H) lo d bc cx
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) Gf tnf z /\
         ret_pc_ok bc sb0 z /\ return_buf_frame d bc sb0 z /\
         return_buf_sep d bc
           ((ei with gas_obs := []) with scopes :=
             (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
             (ei with gas_obs := []).scopes) z /\
         (alloca_history func z /\
          (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
          s0.vs_alloca_next <= z.vs_alloca_next /\
          (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==>
                 lookup_var x z = SOME w) /\
          (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
                   FLOOKUP z.vs_allocas aid = SOME b) /\
          (!x. not_fresh_at sa0 x ==>
               FLOOKUP Gf x = FLOOKUP G0 x /\
               op_taint tnf (Var x) = op_taint tn0 (Var x)) /\
          alloca_frame c0 e0 sa0 s0 bc
            ((ei with gas_obs := []) with scopes :=
              (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
              (ei with gas_obs := []).scopes) z /\
          !aid off sz i.
            FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id /\
            (!name b sz'. local_region c0 e0.scopes s0 name b sz' ==>
                          off + sz <= b \/ b + sz' <= off) /\
            off <= i /\ i < off + sz /\ i IN tnf.t_mem ==> i IN tn0.t_mem) /\
         ~z.vs_halted /\ z.vs_current_bb = sb0.cs_current_bb /\
         z.vs_inst_idx = LENGTH sb0.cs_current_insts /\
         lookup_var idx z = SOME (n2w k) /\ FLOOKUP Gf idx = NONE /\
         op_taint tnf (Var idx) = {} /\ lookup_var p z = SOME dst /\
         eval_operand lvo z = SOME (n2w len) /\ op_prov Gf lvo = NONE /\
         op_taint tnf lvo = {} /\ allocas_from lo z /\
         FLOOKUP z.vs_allocas inst.inst_id = SOME (w2n dst,nb) /\
         ptr_covers Gf tnf p z nb /\
         !aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
                 FLOOKUP z.vs_allocas aid = SOME b) /\
        eval_operand bop z = SOME slot /\ op_taint tnf bop = {} /\ a::rs = DROP k vs /\
        body_stmts_full_ok_mods c0.ce_modules exps cx body /\
        gas_admissible (eval_stmts cx body) (stmt_res_ok (InLoop exit incr)) eb)
    (\H res ee gt r. ?ex. res = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ee (INR ex) r /\
      (ctx_has_dalloca ctx ==> !s. r = Halt s \/ (?ir. r = IntRet ir s) ==>
                                  allocas_below_fmp s))
Proof
  gen_tac >> strip_tac >>
  rename1 `body_for_full_ok_mods c0.ce_modules exps cx tyv id loop_body vs` >>
  qspec_then `loop_body` mp_tac for_captured_storage_head_full_kept >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> conj_tac >- (qexists_tac `v` >> first_assum ACCEPT_TAC) >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  pop_assum (irule_at Any) >> BETA_TAC >>
  reverse conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rename1 `read_result cx a ei = (INL selected,ei)` >>
  qexistsl [`selected`,`k`] >> asm_rewrite_tac[]
QED
