Theory forCapturedStorageHead
Ancestors
  forCapturedStorageHeadPrefix forIterCondition bodyFullForStorage bodyFullShared bodySimFull
  forCapturedStorageLive slotCopyExecution freshWrites bodyFullPreds
  bodyFullForMemoryElementDispatch bodyFullForArrayScopeInstall[qualified]
  bodyFullForArrayRound[qualified] bodyFullPathHistory[qualified] stmtSimProps stateRelProj
  typedMemoryCopy venomMemDefs loweringPosts valueEncodingProps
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

Theorem for_captured_storage_scratch_frame[local]:
  stmt_state_rel (H:(bool # 256 word # type_value) list # num list) ctx func c cx ei u /\
  local_ptrs_reserved c sa0 /\ sa0.cs_next_var <= sa.cs_next_var /\
  FLOOKUP u.vs_allocas stage_id = SOME (off,cap) /\
  sa0.cs_next_id <= stage_id /\
  typed_copy_state_frame sa off cap u m /\
  (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP u.vs_allocas aid = SOME b) /\
  alloca_frame c e0 sa0 s0 c ei u /\
  (!i. ~(off <= i /\ i < off + cap) ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)) ==>
  alloca_frame c e0 sa0 s0 c ei m /\
  !aid b n i. FLOOKUP s0.vs_allocas aid = SOME (b,n) /\ aid < sa0.cs_next_id /\
    b <= i /\ i < b + n ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `stmt_state_rel H ctx func c cx ei u`
    (mp_then Any strip_assume_tac stmt_state_rel_local_ptrs_alloca) >>
  `allocas_non_overlapping u` by
    (qpat_assum `alloca_inv u` (ACCEPT_TAC o cj 1 o REWRITE_RULE [alloca_inv_def])) >>
  `!aid b n. FLOOKUP s0.vs_allocas aid = SOME (b,n) /\ aid < sa0.cs_next_id ==>
    b + n <= off \/ off + cap <= b` by
    (rpt gen_tac >> strip_tac >>
     `FLOOKUP u.vs_allocas aid = SOME (b,n)` by
       (qpat_assum `!aid row. FLOOKUP s0.vs_allocas aid = SOME row ==> _`
          (drule_then ACCEPT_TAC)) >>
     `aid <> stage_id` by decide_tac >>
     qpat_assum `allocas_non_overlapping u`
       (mp_tac o REWRITE_RULE [allocas_non_overlapping_def]) >>
     disch_then (qspecl_then [`aid`,`stage_id`,`b`,`n`,`off`,`cap`] mp_tac) >>
     simp[]) >>
  conj_tac
  >- (irule alloca_frame_trans >> qexistsl [`c`,`ei`,`u`,`sa0`] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >> simp[] >>
      MATCH_MP_TAC (Q.INST [`ctx` |-> `ctx`,`func` |-> `func`,`cx` |-> `cx`]
        (Q.ISPEC `H:(bool # 256 word # type_value) list # num list`
           (Q.GEN `H` alloca_frame_of_mem_frame))) >>
      `typed_copy_state_frame sa0 off cap u m` by
        (qpat_assum `typed_copy_state_frame sa off cap u m` mp_tac >>
         simp[NoAsms,typed_copy_state_frame_def] >>
         rpt strip_tac >> qpat_assum `!x. not_fresh_at sa x ==> _` irule >>
         irule not_fresh_at_mono >> qexists_tac `sa0` >> simp[]) >>
      qpat_assum `typed_copy_state_frame sa0 off cap u m`
        (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
      simp[] >>
      rpt gen_tac >> strip_tac >>
      rename1 `mem_bytes_at b n m.vs_memory = _` >>
      qpat_assum `!a n. _ ==> mem_bytes_at a n m.vs_memory = _` irule >>
      qpat_assum `!aid b n. FLOOKUP s0.vs_allocas aid = SOME (b,n) /\ _ ==> _` kall_tac >>
      `aid <> stage_id` by decide_tac >>
      qpat_assum `allocas_non_overlapping u`
        (mp_tac o REWRITE_RULE [allocas_non_overlapping_def]) >>
      disch_then (qspecl_then [`aid`,`stage_id`,`b`,`n`,`off`,`cap`] mp_tac) >>
      simp[DISJ_COMM]) >>
  rpt gen_tac >> strip_tac >>
  `b + n <= off \/ off + cap <= b` by
    (qpat_assum `!aid b n. FLOOKUP s0.vs_allocas aid = SOME (b,n) /\ _ ==> _`
       (drule_all_then ACCEPT_TAC)) >>
  `~(off <= i /\ i < off + cap)` by decide_tac >>
  qpat_assum `!i. _ ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)` (drule_then ACCEPT_TAC)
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

Theorem for_captured_storage_head_widened_kept:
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
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  type_widens_to (get_tenv cx) sty typ /\
  sa0.cs_next_var <= sa.cs_next_var /\
  0 < type_slot_size stv /\
  acyclic_struct_metadata c0.ce_struct_fields /\
  type_memory_size stv <= nb /\
  type_memory_size tyv = nb /\
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes c0 ty = type_memory_size tv) /\
  ci_mono sa copy_mid /\
  (!x. not_fresh_at (SND (FST stage)) x ==> not_fresh_at sa x /\ ~MEM x outs) /\
  (FST (FST stage) = NONE ==> punnable c0 sty typ /\ copy_mid = sb0) /\
  (!scratch. FST (FST stage) = SOME scratch ==>
    ~punnable c0 sty typ /\ SND (SND stage) = type_memory_size stv /\
    sa0.cs_next_id <= FST (SND stage) /\ FST (SND stage) <> sd.cs_next_id /\
    (?instStage. MEM instStage (fn_insts func) /\ instStage.inst_opcode = ALLOCA /\
      instStage.inst_id = FST (SND stage) /\
      ?x. scratch = Var x /\ instStage.inst_outputs = [x] /\
          not_local_ptr c0 ei.scopes x) /\
    compile_store_memory c0 scratch (Var p) typ sty copy_mid = ((),sb0) /\
    fn_has_code copy_mid sb0 func) /\
  compile_slot_to_memory (Var ep)
    (case FST (FST stage) of NONE => Var p | SOME scratch => scratch)
    (type_slot_size stv) (slot_loc tr) sa = (slot_copy_body sa,copy_mid) /\
  slot_copy_external sa (Var ep) /\
  lookup_block sa.cs_current_bb func.fn_blocks =
    SOME <|bb_label := sa.cs_current_bb;
           bb_instructions := sa.cs_current_insts ++ slot_copy_init_insts sa|> /\
  lookup_block (slot_copy_cond sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_cond sa;
           bb_instructions := slot_copy_cond_insts sa (type_slot_size stv)|> /\
  lookup_block (slot_copy_body sa) func.fn_blocks =
    SOME <|bb_label := slot_copy_body sa; bb_instructions :=
      slot_copy_body_insts sa (Var ep)
        (case FST (FST stage) of NONE => Var p | SOME scratch => scratch)
        (if tr then TLOAD else SLOAD)|> /\
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = (if reread then
    iter_checked_prefix tr iid name bop idx lvo ++
      [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []]
    else [mk_inst (h - 2) EQ [Var idx;lvo] [dv];
          mk_inst (h - 1) JNZ [Var dv;Label exit;Label bod] []]) /\
  (reread ==> (?cap. bd = Dynamic cap) /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    for_index_in_bounds cx
      (SOME (PlaceR (StoragePlace tr slot (ArrayTV stv bd)),len)) (LENGTH rs) ei = (INL T,ei)) /\
  lookup_block bod func.fn_blocks = SOME bb /\ sa.cs_current_bb = bod /\
  sa.cs_current_insts =
    [mk_inst h MUL [Var idx;Lit (n2w (type_slot_size stv))] [ov]] ++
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
       ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,body)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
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
        bodyFullForArrayRound$nonslot_stage_at stage Gf tnf z /\
        eval_operand bop z = SOME slot /\ op_taint tnf bop = {} /\ a::rs = DROP k vs /\
        body_stmts_full_ok_mods c0.ce_modules exps cx body /\
        gas_admissible (eval_stmts cx body) (stmt_res_ok (InLoop exit incr)) eb /\
        ctor_immutable_kept lo [] c0 cx s tn z tnf)
    (\H res ee gt r. F)
Proof
  gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  rename1 `body_for_full_ok_mods c0.ce_modules exps cx tyv id loop_body vs` >>
  mp_tac (Q.INST [`saCopy` |-> `sa`,`typ` |-> `sty`,`tyv` |-> `stv`]
    for_captured_storage_head_prefix) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`k`,`u`,`Gu`,`tnu`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `H0 = storage_trace_horizon ei.storage_trace` >>
  `valid_horizon cx st0 H0 ei.storage_trace` by
    simp[Abbr `H0`, GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_captured_storage_live _ _ _ _ _ _ _ /\ _`
    (qspec_then `H0` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H0,k,_,_,_,_,_)`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [for_captured_storage_live_def]) >>
  qmatch_asmsub_abbrev_tac `eval_operand (Var ep) u = SOME addr` >>
  `regions_consistent (FST H0)` by
    (qpat_assum `valid_horizon cx st0 H0 _`
       (ACCEPT_TAC o cj 1 o REWRITE_RULE [valid_horizon_def])) >>
  qpat_assum `!H. dead_lo_ok H _ _ _ _` (qspec_then `H0` assume_tac) >>
  mp_tac (Q.INST [`H` |-> `H0`,`D` |-> `DF (H0:(bool # 256 word # type_value) list # num list)`,
    `G` |-> `Gu`,`tn` |-> `tnu`,
    `c` |-> `c0`,`ep` |-> `ep`,`id` |-> `id`] for_captured_storage_source_read) >>
  (impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC)) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (qx_choose_then `v` (map_every assume_tac o CONJUNCTS)))) >>
  `!tail. bind (read_result cx a) (\w. push_scope_with_var id tyv w)
      (ei with gas_obs := tail) =
      (INL (), (ei with scopes :=
        (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) ::
        ei.scopes) with gas_obs := tail)` by
    (qpat_assum `a = PlaceR _` (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `v` >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `EB = \ee v. ee with scopes :=
    (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) :: ee.scopes` >>
  `body_stmts_full_ok_mods c0.ce_modules exps cx loop_body` by
    (reverse (Cases_on `k = 0`)
     >- (qpat_assum `k <> 0 ==> _` irule >> first_assum ACCEPT_TAC) >>
     `a::rs = vs` by
       (qpat_assum `a::rs = DROP k vs` mp_tac >>
        qpat_assum `k = 0` (fn th => simp[NoAsms,th])) >>
     qpat_assum `body_for_full_ok_mods _ _ _ _ _ _ _`
       (MATCH_MP_TAC o REWRITE_RULE [bodyFullPredsModsTheory.body_for_full_ok_mods_def]) >>
     qpat_assum `a::rs = vs` (SUBST1_TAC o SYM) >>
     qexistsl [`ei`,`v`,`ei`] >> rewrite_tac [NOT_CONS_NIL, HD] >>
     qpat_assum `a = PlaceR _` (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  `gas_admissible (eval_stmts cx loop_body) (stmt_res_ok (InLoop exit incr))
       (EB (ei with gas_obs := []) v)` by
    (simp[Abbr `EB`] >>
     irule forConsBodyGasTheory.captured_storage_body_admissible >>
     simp[] >> qexistsl [`a`,`cur`,`lctx`,`stmt_res_ok lctx`,`rs`] >> simp[]) >>
  suspend "prepare_copy"
QED

Resume for_captured_storage_head_widened_kept[prepare_copy]:
  `FLOOKUP u.vs_allocas sd.cs_next_id = SOME (w2n dst,nb) /\
    w2n dst+nb <= u.vs_alloca_next` by
    (map_every (fn q => qpat_assum q (pure_rewrite_tac o single))
      [`u.vs_allocas = s.vs_allocas`,`u.vs_alloca_next = s.vs_alloca_next`] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `alloca_inv u /\ u.vs_alloca_next < dimword (:256)` by
    (conj_tac >-
       (qpat_assum `stmt_state_rel H0 ctx func c0 cx ei u`
          (mp_then Any ACCEPT_TAC bodyMemBopRestWordPathTheory.rest_word_state_alloca_inv)) >>
     qpat_assum `stmt_state_rel H0 ctx func c0 cx ei u`
       (mp_then Any (MATCH_ACCEPT_TAC o MATCH_MP exprLoweringPropsTheory.alloca_room_next_lt)
          stmt_state_rel_alloca_room)) >>
  `lo <= u.vs_alloca_next` by
    (qpat_assum `ghost_inv_at (DF H0) lo d c0 cx ei Gu tnu u`
       (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ghost_inv_at_def]) >>
     first_assum ACCEPT_TAC) >>
  `bodyFullForArrayRound$nonslot_stage_at stage Gu tnu u` by
    (irule bodyFullForArrayRoundTheory.nonslot_stage_at_frame >>
     qexistsl [`G`,`s`,`tn`] >>
     qpat_assum `u.vs_allocas = s.vs_allocas` (rewrite_tac o single) >> simp[NoAsms] >>
     (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
     rpt gen_tac >> strip_tac >>
     `~MEM x outs` by
       (qpat_assum `!x. not_fresh_at (SND (FST stage)) x ==> _`
          (drule_then (ACCEPT_TAC o cj 2))) >>
     qpat_assum `!x. ~MEM x outs ==> _` (drule_then strip_assume_tac) >>
     simp[]) >>
  `!x. not_fresh_at sa0 x ==> not_fresh_at copy_mid x` by
    (rpt strip_tac >> irule exprOperandVarTheory.compiler_ci_mono_not_fresh >>
     qexists_tac `sa` >> simp[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at copy_mid x` by
    (rpt strip_tac >> irule exprOperandVarTheory.compiler_ci_mono_not_fresh >>
     qexists_tac `sa` >> simp[]) >>
  suspend "execute_copy"
QED

Resume for_captured_storage_head_widened_kept[execute_copy]:
  `?m Gm tnm sm z Gf tnf.
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (u,Gu,tnu) [] (OK m,Gm,tnm)) /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (m,Gm,tnm) [] (OK z,Gf,tnf)) /\
    sa.cs_next_var <= sm.cs_next_var /\
    ~z.vs_halted /\ z.vs_current_bb = sb0.cs_current_bb /\
    z.vs_inst_idx = LENGTH sb0.cs_current_insts /\
    (!mem. mem_agree_outside tnf.t_mem z.vs_memory mem ==>
      val_in_memory tyv v (w2n dst) mem) /\
    lookup_var p z = SOME dst /\ ptr_covers Gf tnf p z nb /\
    typed_copy_state_frame sm (w2n dst) nb m z /\
    (!i. ~(w2n dst <= i /\ i < w2n dst+nb) ==> (i IN tnf.t_mem <=> i IN tnm.t_mem)) /\
    tnf.t_stor = tnm.t_stor /\ tnf.t_trans = tnm.t_trans /\ tnf.t_imm = tnm.t_imm /\
    (!x. not_fresh_at sm x ==> FLOOKUP Gf x = FLOOKUP Gm x /\
       op_taint tnf (Var x) = op_taint tnm (Var x)) /\
    (!x. not_fresh_at sa x ==> lookup_var x m = lookup_var x u /\
      FLOOKUP Gm x = FLOOKUP Gu x /\ op_taint tnm (Var x) = op_taint tnu (Var x)) /\
    m.vs_allocas = u.vs_allocas /\ m.vs_alloca_next = u.vs_alloca_next /\
    m.vs_immutables = u.vs_immutables /\
    (!H. valid_horizon cx st0 H ei.storage_trace ==>
       stmt_state_rel H ctx func c0 cx ei m /\ ghost_inv_at (DF H) lo d c0 cx ei Gm tnm m /\
       alloca_frame c0 e0 sa0 s0 c0 ei m) /\
    (!aid b n i. FLOOKUP s0.vs_allocas aid = SOME (b,n) /\ aid < sa0.cs_next_id /\
      b <= i /\ i < b+n ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)) /\
    ctor_immutable_kept lo [] c0 cx u tnu m tnm` by suspend "copy_plan" >>
  suspend "copy_post"
QED

Resume for_captured_storage_head_widened_kept[copy_plan]:
  Cases_on `FST (FST stage)`
  >- suspend "direct_copy" >>
  suspend "staged_copy"
QED

Resume for_captured_storage_head_widened_kept[direct_copy]:
  qpat_assum `NONE = NONE ==> _` (strip_assume_tac o SIMP_RULE bool_ss []) >>
  qpat_x_assum `copy_mid = sb0` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [optionTheory.option_case_def]) >>
  mp_tac (Q.INST [`c` |-> `c0`,`dtv` |-> `tyv`,`s` |-> `u`,`G` |-> `Gu`,`tn` |-> `tnu`,
    `es` |-> `ei`,`dw` |-> `dst`,`sb` |-> `sb0`]
    for_captured_storage_element_direct) >>
  impl_tac >-
    (rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     simp[NoAsms] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`z`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl [`u`,`Gu`,`tnu`,`sa`,`z`,`Gf`,`tnf`] >>
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
  simp[fragGasOriginPtrTheory.gas_origin_ptr_path_rules,ctor_immutable_kept_def] >>
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_captured_storage_live _ _ _ _ _ _ _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_head_widened_kept[staged_copy]:
  rename1 `FST (FST stage) = SOME op` >>
  qpat_assum `!scratch. SOME op = SOME scratch ==> _`
    (qspec_then `op` (map_every assume_tac o CONJUNCTS o SIMP_RULE bool_ss [])) >>
  qpat_x_assum `?instStage. _`
    (qx_choose_then `iscratch` (strip_assume_tac)) >>
  qpat_assum `bodyFullForArrayRound$nonslot_stage_at stage Gu tnu u` mp_tac >>
  PairCases_on `stage` >>
  simp[NoAsms,bodyFullForArrayRoundTheory.nonslot_stage_at_def] >>
  strip_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [pairTheory.FST,pairTheory.SND,optionTheory.option_case_def]) >>
  qpat_assum `!slot. _ = SOME slot ==> _`
    (drule_then (qx_choosel_then [`scratch`,`sw`] (map_every assume_tac o CONJUNCTS))) >>
  `op = Var scratch` by first_assum ACCEPT_TAC >>
  qpat_x_assum `op = Var scratch` SUBST_ALL_TAC >>
  `x = scratch` by
    (qpat_assum `Var scratch = Var x` (mp_tac o SYM) >> simp[NoAsms]) >>
  qpat_x_assum `x = scratch` SUBST_ALL_TAC >>
  qpat_x_assum `stage3 = type_memory_size stv` SUBST_ALL_TAC >>
  `not_fresh_at sa scratch` by
    (qpat_assum `!x. not_fresh_at stage1 x ==> _` (drule_then (ACCEPT_TAC o cj 1))) >>
  `~is_word_type typ` by
    (strip_tac >>
     `sty = typ` by drule_all_then ACCEPT_TAC typedMemoryCopyTheory.typed_copy_word_widening >>
     qpat_assum `~punnable c0 sty typ` mp_tac >>
     qpat_assum `sty = typ` (pure_rewrite_tac o single) >>
     simp[NoAsms,punnable_reflexive]) >>
  `compile_iter_elem_copy c0 (Var ep) (Var scratch) (type_slot_size stv)
      (slot_loc tr) T sty sty sa = ((),copy_mid)` by
    simp[stmtLoweringTheory.compile_iter_elem_copy_def,comp_bind_def,comp_ignore_bind_def,comp_return_def] >>
  qpat_assum `expr_sim_inv_mods c0.ce_modules c0 cx env ei`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [exprSimHypsDefsTheory.expr_sim_inv_mods_def]) >>
  `type_memory_bytes c0 typ = nb` by
    (qpat_assum `type_memory_size tyv = nb` (pure_rewrite_tac o single o SYM) >>
     qpat_assum `!ty tv. evaluate_type _ ty = SOME tv ==> _`
       (qspecl_then [`typ`,`tyv`] MATCH_MP_TAC) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`c` |-> `c0`,`dtv` |-> `tyv`,`s` |-> `u`,`G` |-> `Gu`,`tn` |-> `tnu`,
    `es` |-> `ei`,`dw` |-> `dst`,`sm` |-> `copy_mid`,`sb` |-> `sb0`,
    `aidStage` |-> `stage2`,`aidItem` |-> `sd.cs_next_id`]
    for_captured_storage_element_staged) >>
  impl_tac >-
    ((rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >> asm_rewrite_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  disch_then (qx_choosel_then [`m`,`Gm`,`tnm`,`z`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "scratch_post"
QED

Resume for_captured_storage_head_widened_kept[scratch_post]:
  `m.vs_allocas = u.vs_allocas /\ m.vs_alloca_next = u.vs_alloca_next /\
    m.vs_immutables = u.vs_immutables /\
    (!x. not_fresh_at sa x ==> lookup_var x m = lookup_var x u)` by
    (qpat_assum `typed_copy_state_frame sa _ _ u m` mp_tac >>
     simp[NoAsms,typed_copy_state_frame_def,venom_state_component_equality]) >>
  `FLOOKUP u.vs_allocas iscratch.inst_id = SOME (w2n sw,type_memory_size stv)` by
    (qpat_assum `iscratch.inst_id = stage2` (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  `alloca_frame c0 e0 sa0 s0 c0 ei m /\
    !aid b n i. FLOOKUP s0.vs_allocas aid = SOME (b,n) /\ aid < sa0.cs_next_id /\
      b <= i /\ i < b+n ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)` by
    (match_mp_tac (Q.INST [`H` |-> `H0:(bool # 256 word # type_value) list # num list`,
      `c` |-> `c0`,`stage_id` |-> `iscratch.inst_id`,
      `off` |-> `w2n (sw:256 word)`,`cap` |-> `type_memory_size stv`]
      for_captured_storage_scratch_frame) >>
     (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >> simp[]) >>
  `ctor_immutable_kept lo [] c0 cx u tnu m tnm` by
    (irule ctor_immutable_kept_from_frame >>
     `lo <= w2n sw` by
       (qpat_assum `allocas_from lo u` (mp_tac o REWRITE_RULE [allocas_from_def]) >>
        disch_then (qspecl_then [`iscratch.inst_id`,`w2n sw`,`type_memory_size stv`] mp_tac) >>
        simp[]) >>
     qpat_assum `typed_copy_state_frame sa _ _ u m`
       (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
     conj_tac >-
       (rpt strip_tac >> qpat_assum `!a n. _ ==> mem_bytes_at a n m.vs_memory = _` irule >>
        disj1_tac >> irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `lo` >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     rpt strip_tac >>
     `~(w2n sw <= i /\ i < w2n sw + type_memory_size stv)` by
       (qpat_assum `i < lo` mp_tac >> qpat_assum `lo <= w2n sw` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     qpat_assum `!i. _ ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)` (drule_then mp_tac) >>
     simp[]) >>
  qexistsl [`m`,`Gm`,`tnm`,`copy_mid`,`z`,`Gf`,`tnf`] >>
  `sa.cs_next_var <= copy_mid.cs_next_var` by
    (qpat_assum `ci_mono sa copy_mid` (mp_tac o REWRITE_RULE [exprLoweringPropsTheory.ci_mono_def]) >>
     simp[NoAsms]) >>
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
  simp_tac bool_ss []
  >- (qpat_assum `!i. _ ==> (i IN tnf.t_mem <=> i IN tnm.t_mem)` mp_tac >>
      simp[NoAsms,arithmeticTheory.ADD_COMM])
  >-
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x m = _` (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> FLOOKUP Gm x = _ /\ _` (drule_then strip_assume_tac) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> for_captured_storage_live _ _ _ _ _ _ _ /\ _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (match_mp_tac (Q.INST [`s` |-> `u`,`off` |-> `w2n (sw:256 word)`,
      `cap` |-> `type_memory_size stv`,`inst` |-> `iscratch`,`x` |-> `scratch`,`sa` |-> `sa`]
      bodyFullForArrayScopeInstallTheory.for_array_copy_to_scratch_state) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  `return_buf_frame d c0 sa u` by
    (match_mp_tac (Q.SPECL [`d`,`c0`,`c0`,`sa0`,`sa`,`u`,`u`]
       bodyMemoryDefsTheory.return_buf_frame_frame) >>
     asm_simp_tac bool_ss [arithmeticTheory.LESS_EQ_REFL]) >>
  match_mp_tac (Q.INST [`H` |-> `H`,`ctx` |-> `ctx`,`func` |-> `func`,`s` |-> `u`,
    `G` |-> `Gu`,`tn` |-> `tnu`,`sa` |-> `sa`,`off` |-> `w2n (sw:256 word)`,
    `cap` |-> `type_memory_size stv`,`inst` |-> `iscratch`,`xd` |-> `scratch`]
    bodyFullForArrayScopeInstallTheory.for_array_copy_preserves_old_ghost) >>
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
  rpt strip_tac >>
  qpat_assum `!x cap. c0.ce_return_pc = SOME _ ==> not_fresh_at sa0 x`
    (drule_then assume_tac) >>
  qpat_assum `!x. not_fresh_at sa0 x ==> not_fresh_at sa x` (drule_then ACCEPT_TAC)
QED

Resume for_captured_storage_head_widened_kept[copy_post]:
  markerLib.RESUME_TAC >>
  `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
    (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  `sa0.cs_next_var <= sm.cs_next_var` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `sa.cs_next_var` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `alloca_inv m /\ allocas_non_overlapping m` by
    (rewrite_tac[alloca_inv_def,alloca_next_valid_def,allocas_non_overlapping_def] >>
     map_every (fn q => qpat_assum q (pure_rewrite_tac o single))
       [`m.vs_allocas = u.vs_allocas`,`m.vs_alloca_next = u.vs_alloca_next`] >>
     qpat_assum `alloca_inv u`
       (mp_tac o REWRITE_RULE [alloca_inv_def,alloca_next_valid_def,allocas_non_overlapping_def]) >>
     strip_tac >> asm_rewrite_tac[]) >>
  `alloca_history func m /\ alloca_history func z` by suspend "copy_history" >>
  `z.vs_allocas = m.vs_allocas /\ z.vs_alloca_next = m.vs_alloca_next /\
    z.vs_immutables = m.vs_immutables /\
    (!x. not_fresh_at sm x ==> lookup_var x z = lookup_var x m)` by
    (qpat_assum `typed_copy_state_frame sm _ _ m z` mp_tac >>
     simp[NoAsms,typed_copy_state_frame_def,venom_state_component_equality]) >>
  `allocas_from lo z` by
    (rewrite_tac[allocas_from_def] >>
     map_every (fn q => qpat_assum q (pure_rewrite_tac o single))
       [`z.vs_allocas = m.vs_allocas`,`m.vs_allocas = u.vs_allocas`] >>
     qpat_assum `allocas_from lo u` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp z` by
    (disch_tac >>
     qpat_assum `typed_copy_state_frame sm _ _ m z`
       (pure_rewrite_tac o single o MATCH_MP typedCopyOriginPtrBaseTheory.typed_copy_state_frame_allocas_below_fmp) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ m /\ _`
       (qspec_then `H0` (drule_then strip_assume_tac)) >>
     qpat_assum `stmt_state_rel H0 _ _ _ _ _ m`
       (mp_then Any MATCH_MP_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
     first_assum ACCEPT_TAC) >>
  `!x. not_fresh_at sa x ==> lookup_var x z = lookup_var x u /\
     FLOOKUP Gf x = FLOOKUP Gu x /\ op_taint tnf (Var x) = op_taint tnu (Var x)` by
    (gen_tac >> disch_tac >>
     `not_fresh_at sm x` by (qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sm x`
        (drule_then ACCEPT_TAC)) >>
     qpat_assum `!x. not_fresh_at sm x ==> lookup_var x z = _` (drule_then SUBST1_TAC) >>
     qpat_assum `!x. not_fresh_at sm x ==> FLOOKUP Gf x = _ /\ _`
        (drule_then (pure_rewrite_tac o CONJUNCTS)) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x m = _ /\ _` (drule_then ACCEPT_TAC)) >>
  suspend "scalar_post"
QED

Resume for_captured_storage_head_widened_kept[copy_history]:
  markerLib.RESUME_TAC >>
  qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tnu) [] _` (qspec_then `ARB:dead` assume_tac) >>
  qpat_assum `!D. gas_origin_ptr_path _ (m,Gm,tnm) [] _` (qspec_then `ARB:dead` assume_tac) >>
  `alloca_history func m` by drule_all_then ACCEPT_TAC bodyFullPathHistoryTheory.body_full_path_alloca_history >>
  `alloca_history func z` by drule_all_then ACCEPT_TAC bodyFullPathHistoryTheory.body_full_path_alloca_history >>
  conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_head_widened_kept[scalar_post]:
  markerLib.RESUME_TAC >>
  `bodyFullForArrayRound$nonslot_stage_at stage Gf tnf z` by
    (irule bodyFullForArrayRoundTheory.nonslot_stage_at_frame >>
     qexistsl [`Gu`,`u`,`tnu`] >> simp[NoAsms,
       ASSUME ``z.vs_allocas = m.vs_allocas``,ASSUME ``m.vs_allocas = u.vs_allocas``] >>
     (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
     rpt gen_tac >> strip_tac >>
     `not_fresh_at sa x` by
       (qpat_assum `!x. not_fresh_at (SND (FST stage)) x ==> _` (drule_then (ACCEPT_TAC o cj 1))) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x z = _ /\ _`
        (drule_then strip_assume_tac) >> simp[]) >>
  `lookup_var idx z = SOME (n2w k) /\ FLOOKUP Gf idx = NONE /\ op_taint tnf (Var idx) = {} ` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x z = _ /\ _`
       (qspec_then `idx` (drule_then (pure_rewrite_tac o CONJUNCTS))) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand lvo z = SOME (n2w len) /\ op_prov Gf lvo = NONE /\ op_taint tnf lvo = {} ` by
    (Cases_on `lvo` >>
     (rpt (conj_tac >- first_assum ACCEPT_TAC)) >>
     fs[eval_operand_def,op_prov_def,op_taint_def]) >>
  `eval_operand bop z = SOME slot /\ op_taint tnf bop = {}` by
    (`!x. bop = Var x ==> not_fresh_at sa x` by
       (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `sbExpr` >> simp[]) >>
     Cases_on `bop`
     >- (qpat_assum `eval_operand (Lit _) u = _` mp_tac >> simp[NoAsms,eval_operand_def,op_taint_def])
     >- (rename1 `eval_operand (Var x) z = _ /\ _` >>
         `not_fresh_at sa x` by
           (qpat_assum `!x'. Var x = Var x' ==> _` (qspec_then `x` MATCH_MP_TAC) >> REFL_TAC) >>
         rewrite_tac[eval_operand_def] >>
         qpat_assum `!x. not_fresh_at sa x ==> lookup_var x z = _ /\ _`
           (drule_then (pure_rewrite_tac o CONJUNCTS)) >>
         qpat_assum `eval_operand (Var x) u = SOME slot` mp_tac >>
         simp[NoAsms,eval_operand_def] >> disch_tac >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `!l. Label _ <> Label l` mp_tac >> simp[NoAsms]) >>
  `lo <= w2n dst` by
    (qpat_assum `allocas_from lo u` (mp_tac o REWRITE_RULE [allocas_from_def]) >>
     disch_then (qspecl_then [`sd.cs_next_id`,`w2n dst`,`nb`] mp_tac) >>
     simp[]) >>
  `ctor_immutable_kept lo [] c0 cx s tn z tnf` by suspend "copy_immutable" >>
  suspend "register_body"
QED

Resume for_captured_storage_head_widened_kept[copy_immutable]:
  markerLib.RESUME_TAC >>
  `ctor_immutable_kept lo [] c0 cx s tn m tnm` by
    (qpat_assum `ctor_immutable_kept lo [] c0 cx u tnu m tnm`
       (mp_tac o REWRITE_RULE [ctor_immutable_kept_def]) >>
     pure_rewrite_tac [ctor_immutable_kept_def] >>
     map_every (fn q => qpat_assum q (pure_rewrite_tac o single))
       [`u.vs_memory = s.vs_memory`,`tnu.t_mem = tn.t_mem`] >>
     simp_tac bool_ss []) >>
  qpat_assum `typed_copy_state_frame sm _ _ m z`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def,typed_copy_frame_def]) >>
  match_mp_tac (Q.INST [`s` |-> `m`,`tn` |-> `tnm`] ctor_immutable_kept_extend_frame) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt gen_tac >> disch_tac >>
      qpat_assum `!a n. _ ==> mem_bytes_at a n z.vs_memory = _` match_mp_tac >>
      disj1_tac >> irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `lo` >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  qx_gen_tac `i` >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `~(w2n dst <= i /\ i < w2n dst+nb)` by
    (qpat_assum `i < lo` mp_tac >> qpat_assum `lo <= w2n dst` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  qpat_assum `!i. _ ==> (i IN tnf.t_mem <=> i IN tnm.t_mem)` (drule_then mp_tac) >>
  simp[]
QED

Resume for_captured_storage_head_widened_kept[register_body]:
  markerLib.RESUME_TAC >>
  `(!x w. not_fresh_at sa0 x /\ lookup_var x u = SOME w ==> lookup_var x m = SOME w)` by
    (rpt strip_tac >>
     `not_fresh_at sa x` by
       (qpat_assum `!x. not_fresh_at sa0 x ==> not_fresh_at sa x` (drule_then ACCEPT_TAC)) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x m = _ /\ _`
       (drule_then (pure_rewrite_tac o single o cj 1)) >>
     first_assum ACCEPT_TAC) >>
  `return_buf_frame d c0 sa0 m /\ ret_pc_ok c0 sa0 m` by
    (conj_tac >-
       (match_mp_tac (Q.SPECL [`d`,`c0`,`c0`,`sa0`,`sa0`,`u`,`m`]
          bodyMemoryDefsTheory.return_buf_frame_frame) >> simp[]) >>
     match_mp_tac (Q.SPECL [`c0`,`c0`,`sa0`,`sa0`,`u`,`m`] ret_pc_ok_frame) >>
     simp[]) >>
  `return_buf_sep d c0 ei m` by
    (match_mp_tac (Q.INST [`ctx` |-> `ctx`,`cx` |-> `cx`,`es` |-> `ei`,
        `func` |-> `func`,`s` |-> `s`,`sa` |-> `sa0`]
        (Q.ISPEC `H0:(bool # 256 word # type_value) list # num list`
          (Q.GEN `H` return_buf_sep_locals_kept))) >>
     (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC))
     >-
       (rpt strip_tac >> qpat_x_assum `d = SOME _` SUBST_ALL_TAC >>
        pure_rewrite_tac[allocas_from_def, ASSUME ``m.vs_allocas = u.vs_allocas``,
          ASSUME ``u.vs_allocas = s.vs_allocas``] >>
        qpat_assum `return_buf_sep (SOME _) c0 ei s`
          (mp_tac o cj 1 o REWRITE_RULE [return_buf_sep_def,allocas_from_def]) >>
        simp[NoAsms])
     >- simp[NoAsms] >>
     rpt gen_tac >> strip_tac >>
     `~MEM x outs` by
       (strip_tac >> qpat_assum `!x. MEM x outs ==> _` (drule_then mp_tac) >> simp[]) >>
     `lookup_var x u = SOME w` by
       (qpat_assum `!x. ~MEM x outs ==> _` (drule_then (pure_rewrite_tac o single o cj 1)) >>
        first_assum ACCEPT_TAC) >>
     qpat_assum `!x w. not_fresh_at sa0 x /\ lookup_var x u = SOME w ==> _`
       (drule_all_then ACCEPT_TAC)) >>
  `local_ptrs_reserved c0 sm /\ local_ptrs_reserved bc sm` by
    (conj_tac >> irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists_tac `sa` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!name b sz. local_region c0 ei.scopes m name b sz ==> w2n dst+nb <= b \/ b+sz <= w2n dst` by
    (map_every qx_gen_tac [`other`,`off`,`sz`] >> disch_tac >>
     `local_region c0 ei.scopes u other off sz` by
       (match_mp_tac (Q.INST [`ctx` |-> `ctx`,`cx` |-> `cx`,
          `func` |-> `func`,`sa` |-> `sa0`,`es'` |-> `ei`,`s0` |-> `u`,
          `s` |-> `m`] (Q.ISPEC `H0:(bool # 256 word # type_value) list # num list`
            (Q.GEN `H` local_region_kept))) >>
        (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >> simp[NoAsms]) >>
     qpat_assum `!name b sz. local_region c0 ei.scopes u name b sz <=> _`
       (fn th => drule_then assume_tac (iffLR th)) >>
     qpat_assum `!name b sz. local_region c0 ei.scopes s name b sz ==> _`
       (drule_then ACCEPT_TAC)) >>
  `!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK z,Gf,tnf)` by
    (gen_tac >>
     qpat_assum `!D explicit. gas_origin_ptr_path _ (s,G,tn) [] _`
       (qspecl_then [`D`,`explicit`] (mp_then Any mp_tac fragGasOriginPtrTheory.gas_origin_ptr_path_append)) >>
     disch_then (qspecl_then [`u`,`Gu`,`tnu`,`[]`,`OK z`,`Gf`,`tnf`] mp_tac) >>
     simp[] >> disch_then irule >>
     qpat_assum `!D. gas_origin_ptr_path _ (u,Gu,tnu) [] _`
       (qspec_then `D` (mp_then Any mp_tac fragGasOriginPtrTheory.gas_origin_ptr_path_append)) >>
     disch_then (qspecl_then [`m`,`Gm`,`tnm`,`[]`,`OK z`,`Gf`,`tnf`] mp_tac) >>
     simp[]) >>
  irule gasOutcomeFullComposeTheory.gas_outcome_full_mods_pure >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Gf`,`EB ei v`,`INL ()`,`z`,`tnf`] >>
  conj_tac >-
    (qpat_assum `!tail. bind (read_result cx a) _ _ = _` mp_tac >>
     simp[NoAsms,Abbr `EB`]) >>
  qx_gen_tac `H` >>
  `(EB ei v).storage_trace = ei.storage_trace /\
   (EB ei v with gas_obs := [] = EB (ei with gas_obs := []) v) /\
   (EB (ei with gas_obs := []) v).gas_obs = []` by simp[NoAsms,Abbr `EB`] >>
  simp[NoAsms] >> disch_tac >>
  conj_tac >- (qpat_assum `!D. gas_origin_ptr_path _ (s,G,tn) [] _`
    (qspec_then `DF H` ACCEPT_TAC)) >>
  qexistsl [`v`,`k`] >>
  suspend "install_scope"
QED

Resume for_captured_storage_head_widened_kept[install_scope]:
  `valid_horizon cx st0 H ei.storage_trace` by
    (qpat_assum `valid_horizon cx st0 H (EB ei v).storage_trace` mp_tac >>
     qpat_assum `(EB ei v).storage_trace = ei.storage_trace` (pure_rewrite_tac o single) >>
     simp_tac bool_ss []) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel H _ _ _ _ _ m /\ _`
    (fn th => qpat_assum `valid_horizon cx st0 H ei.storage_trace`
      (map_every assume_tac o CONJUNCTS o MATCH_MP th)) >>
  qabbrev_tac `er = ei with gas_obs := []` >>
  `return_buf_sep d c0 er m /\ stmt_state_rel H ctx func c0 cx er m /\
    ghost_inv_at (DF H) lo d c0 cx er Gm tnm m /\
    expr_sim_inv_mods c0.ce_modules c0 cx env er /\ storage_well_formed_on cx er (FST H) /\
    alloca_frame c0 e0 sa0 s0 c0 er m /\ lookup_scopes id er.scopes = NONE` by
    (rpt conj_tac
     >- simp[Abbr `er`,return_buf_sep_gas_obs]
     >- simp[Abbr `er`,exprLoweringPropsTheory.stmt_state_rel_start_gas_obs]
     >- (qpat_assum `ghost_inv_at (DF H) lo d c0 cx ei Gm tnm m` mp_tac >>
         simp[NoAsms,Abbr `er`,ghost_inv_at_def] >>
         strip_tac >> first_assum ACCEPT_TAC)
     >- simp[Abbr `er`,exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]
     >- (qpat_assum `!H. valid_horizon _ _ H _ ==> for_captured_storage_live _ _ _ _ _ _ _ /\ _`
           (fn th => qpat_assum `valid_horizon cx st0 H ei.storage_trace`
             (map_every assume_tac o CONJUNCTS o MATCH_MP th)) >>
         qpat_assum `storage_well_formed_on cx ei (FST H)` mp_tac >>
         simp[NoAsms,Abbr `er`,vyperStorageFootprintTheory.storage_well_formed_on_def,
              stmtSimAppendStorageComposeTheory.get_storage_gas_obs])
     >- simp[Abbr `er`,alloca_frame_gas_obs] >>
     simp[Abbr `er`]) >>
  mp_tac (BETA_RULE (Q.SPECL [`DF (H:(bool # 256 word # type_value) list # num list)`,
    `lo`,`d`,`ctx`,`func`,`cx`,`c0`,`e0`,`sa0`,
    `s0`,`G0`,`tn0`,`er`,`env`,`id`,`typ`,`tyv`,`v`,`sd`,`st`,`bc`,`sm`,`sb0`,`inst`,
    `p`,`nb`,`dst`,`m`,`Gm`,`tnm`,`z`,`Gf`,`tnf`,`idx`,`k`,`lvo`,`len`]
    (Q.ISPEC `H:(bool # 256 word # type_value) list # num list`
      (Q.INST [`mods` |-> `c0.ce_modules`] for_storage_typed_copy_body_entry)))) >>
  impl_tac >- suspend "install_premises" >>
  `er.scopes = ei.scopes` by simp[NoAsms,Abbr `er`] >>
  qpat_assum `er.scopes = ei.scopes`
    (fn th => DISCH_THEN (map_every assume_tac o CONJUNCTS o REWRITE_RULE [th])) >>
  `EB ei v with gas_obs := [] =
    er with scopes := (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>))::ei.scopes` by
    simp[NoAsms,Abbr `EB`,Abbr `er`] >>
  `read_result cx a ei = (INL v,ei)` by
    (qpat_assum `a = PlaceR _` (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  `gas_admissible (eval_stmts cx loop_body) (stmt_res_ok (InLoop exit incr)) (EB ei v)` by
    (`EB er v = EB ei v with gas_obs := []` by simp[NoAsms,Abbr `EB`,Abbr `er`] >>
     qpat_assum `EB er v = _` (fn th =>
       qpat_assum `gas_admissible _ _ (EB er v)`
         (ACCEPT_TAC o REWRITE_RULE [th,gasContextTheory.gas_admissible_gas_obs]))) >>
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
  qpat_assum `cenv_top_ext c0 bc _` mp_tac >> simp[NoAsms]
QED

Resume for_captured_storage_head_widened_kept[install_premises]:
  (rpt conj_tac >>> SELECT_LT (first_assum ACCEPT_TAC)) >>
  simp[Abbr `er`,ASSUME ``type_memory_size tyv = nb``]
  >- (strip_tac >>
      qpat_assum `stmt_state_rel H ctx func c0 cx ei m`
        (mp_then Any MATCH_MP_TAC bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) >>
      first_assum ACCEPT_TAC)
  >- (rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
      `i IN tnu.t_mem` by
        (qpat_assum `!aid b n i. _ ==> (i IN tnm.t_mem <=> i IN tnu.t_mem)`
           (drule_all_then (ACCEPT_TAC o C MATCH_MP (ASSUME ``i IN tnm.t_mem``) o iffLR))) >>
      `i IN tn.t_mem` by
        (qpat_assum `tnu.t_mem = tn.t_mem` (pure_rewrite_tac o single o SYM) >>
         first_assum ACCEPT_TAC) >>
      qpat_assum `!aid off sz i. _ ==> i IN tn0.t_mem` (drule_all_then ACCEPT_TAC))
  >> (qpat_assum `!name b sz. local_region c0 ei.scopes m name b sz ==> _` mp_tac >>
      simp[NoAsms])
QED

Finalise for_captured_storage_head_widened_kept
