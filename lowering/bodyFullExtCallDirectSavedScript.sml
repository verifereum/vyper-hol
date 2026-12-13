Theory bodyFullExtCallDirectSaved
Ancestors
  bodyFullExtCallTupleStores bodyFullExtCallSavedOperand bodyFullExtCallDirectUnwrap
  bodyFullExtCallPosTransport exprOperandVar freshWrites fragExec exprSimHypsDefs
  exprLoweringProps exprSimHyps vyperTyping valueEncodingDefs
  targetPurePostTransport exprBopSimProps stateRelProj
  loweringPosts loweringStateRelDefs bodyPtrDefs fragGasOriginPtrDead
  vyperStorageFootprint compileEnv exprLowering context venomState freshWrites
  bodyInvSplit[qualified]
  exprSimMemDefs[qualified]
Libs horizonTypeLib pureFrameLib

(* Each later row reads the same saved value at its actual unwrap cut.
   Its original allocation interval is independent of the frame cutoff. *)
Theorem extcall_direct_saved_advance:
  vv_holds ce cx ty raw saved ee s /\ vv_at ce cx ty si ss ee raw saved s /\
  ptr_vv_ok cx ty raw saved ee G tn s /\ vv_store_bound cx ty ty ee raw saved s /\
  read_result cx raw ee = (INL v,ee) /\ evaluate_type (get_tenv cx) ty = SOME tv /\
  (vv_location saved = SOME LocMemory ==> ~is_word_type ty) /\
  (!tag p. saved = LocatedValue tag p ==> tag = ty) /\
  ((case saved of StackValue tag op0 => ~is_word_type ty
      | LocatedValue tag p => p.ptr_location = LocMemory) ==>
       ptr_buf_ok ce e (vv_operand saved) G s) /\
  (!x. vv_operand saved = Var x ==> not_fresh_at front x) /\
  (!l. vv_operand saved <> Label l) /\
  (!x. MEM (Var x) (vv_refs saved) ==> not_fresh_at front x) /\
  (!l. MEM (Label l) (vv_refs saved) ==> FLOOKUP t.vs_labels l = FLOOKUP s.vs_labels l) /\
  ss.cs_next_var <= front.cs_next_var /\ ss.cs_next_id <= front.cs_next_id /\
  local_ptrs_reserved ce front /\
  wb_frame ce ee ee front s t /\ ghost_kept_at lo ce ee front G tn s Gnext tt /\
  (ce.ce_is_ctor /\ vv_location saved = SOME LocCode /\
   ~vv_holds (ce with ce_is_ctor := F) cx ty raw saved ee s ==>
   (!op. ce.ce_imm_alloca = SOME op ==> eval_operand op t = eval_operand op s) /\
   !base w.
     (case ce.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) =
       SOME base /\
     eval_operand (vv_operand saved) s = SOME w ==>
     mem_bytes_at (w2n (base + w)) (type_memory_size tv) t.vs_memory =
       mem_bytes_at (w2n (base + w)) (type_memory_size tv) s.vs_memory) /\
  s.vs_alloca_next <= t.vs_alloca_next /\
  stmt_state_rel (H:(bool # bytes32 # type_value) list # num list) ctx func ce cx ee s /\
  stmt_state_rel H ctx func ce cx ee t /\ ghost_inv_at (DF H) lo d ce cx ee Gnext tt t /\
  vv_storage_live H cx saved ee s /\ dead_lo_ok H (DF H) lo ce cx ==>
  vv_holds ce cx ty raw saved ee t /\ vv_at ce cx ty si ss ee raw saved t /\
  ptr_vv_ok cx ty raw saved ee Gnext tt t /\ vv_store_bound cx ty ty ee raw saved t /\
  ((case saved of StackValue tag op0 => ~is_word_type ty
      | LocatedValue tag p => p.ptr_location = LocMemory) ==>
       ptr_buf_ok ce e (vv_operand saved) Gnext t) /\
  (!(hz:(bool # bytes32 # type_value) list # num list).
    vv_storage_live hz cx saved ee s ==> vv_storage_live hz cx saved ee t)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_assum `stmt_state_rel H ctx func ce cx ee s`
    (assume_tac o CONJUNCT1 o MATCH_MP stmt_state_rel_local_ptrs_alloca) >>
  `vv_holds ce cx ty raw saved ee t /\ vv_at ce cx ty si ss ee raw saved t /\
    ptr_vv_ok cx ty raw saved ee Gnext tt t /\ vv_store_bound cx ty ty ee raw saved t /\
    ((case saved of StackValue tag op0 => ~is_word_type ty
        | LocatedValue tag p => p.ptr_location = LocMemory) ==>
         ptr_buf_ok ce e (vv_operand saved) Gnext t)` by
    (mp_tac (Q.INST [`origin` |-> `si`,`end_st` |-> `ss`,`cut` |-> `front`,
       `fn` |-> `func`, `H` |-> `H`, `q` |-> `t`,`Gq` |-> `Gnext`,`tq` |-> `tt`,`D` |-> `(DF:((bool # bytes32 # type_value) list # num list) -> dead) H`]
       (horizonTypeLib.at_horizon_named "H" extcall_tuple_saved_entry)) >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then ACCEPT_TAC) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  qpat_assum `vv_holds ce cx ty raw saved ee s`
    (strip_assume_tac o MATCH_MP target_saved_operand_exists) >>
  `!x w. not_fresh_at front x /\ lookup_var x s = SOME w ==> lookup_var x t = SOME w` by
    fs[wb_frame_def] >>
  `!w. eval_operand (vv_operand saved) s = SOME w ==>
    eval_operand (vv_operand saved) t = SOME w` by
    (rpt strip_tac >> irule eval_operand_frame >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`front`,`s`] >> simp[]) >>
  irule target_saved_storage_live_frame >>
  qexists_tac `s` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem extcall_saved_code_value[local]:
  vv_location saved = SOME LocCode /\
  (!tag p. saved = LocatedValue tag p ==> tag = ty) ==>
  ?p. saved = LocatedValue ty p /\ p.ptr_location = LocCode
Proof
  Cases_on `saved` >> simp[vv_location_def] >> metis_tac[]
QED

Theorem extcall_saved_runtime_hold[local]:
  saved = LocatedValue ty p /\ p.ptr_location = LocCode /\
  eval_operand p.ptr_operand s = SOME w /\
  vv_holds (ce with ce_is_ctor := F) cx ty raw saved ee s ==>
  immutable_holds (ce with ce_is_ctor := F) cx ty raw w ee u
Proof
  strip_tac >>
  qpat_x_assum `vv_holds _ _ _ _ _ _ _` mp_tac >>
  asm_simp_tac (srw_ss()) [vv_holds_def, immutable_holds_def]
QED

Theorem saved_physical_posts[local]:
  (vv_holds ce cx ty raw (LocatedValue tag (p with ptr_refs := [])) ee s <=>
   vv_holds ce cx ty raw (LocatedValue tag p) ee s) /\
  (ptr_vv_ok cx ty raw (LocatedValue tag (p with ptr_refs := [])) ee G tn s <=>
   ptr_vv_ok cx ty raw (LocatedValue tag p) ee G tn s) /\
  (vv_store_bound cx ty ty ee raw (LocatedValue tag (p with ptr_refs := [])) s <=>
   vv_store_bound cx ty ty ee raw (LocatedValue tag p) s)
Proof
  simp[vv_holds_def, ptr_vv_ok_def, exprSimMemDefsTheory.vv_store_bound_def]
QED

Theorem saved_vv_at_erase_refs[local]:
  vv_at ce cx ty si ss ee raw (LocatedValue tag p) s <=>
  vv_at ce cx ty si ss ee raw (LocatedValue tag (p with ptr_refs := [])) s /\
  (p.ptr_location = LocMemory ==> EVERY (\op. IS_SOME (eval_operand op s)) p.ptr_refs)
Proof
  simp[vv_at_def, AC CONJ_ASSOC CONJ_COMM]
QED

(* Keep Stage 1's saved value and provenance through the encoder's own
   cursor and address arithmetic, then materialize at the actual unwrap. *)
Theorem extcall_direct_restore_saved_pure_lo_frame:
  ty = lowered_value_type ce e /\
  compile_expr ce (expr_type e) e si = (vv,sm) /\
  compile_snapshot_vv ce copy (ext_call_arg_value ty vv) sm = (saved,ss) /\
  ((?tag op0. saved = StackValue tag op0) \/
   (?p. saved = LocatedValue ty p /\ ~is_word_type ty /\ p.ptr_location = LocMemory) \/
   (?p. saved = LocatedValue ty p /\ ~is_word_type ty /\ p.ptr_location <> LocMemory /\
        ty = expr_type e /\ saved = vv)) /\
  local_ptrs_reserved ce si /\ sm.cs_next_var <= su.cs_next_var /\ sm.cs_next_id <= su.cs_next_id /\
  ss.cs_next_var <= front.cs_next_var /\ ss.cs_next_id <= front.cs_next_id /\
  front.cs_next_var <= su.cs_next_var /\ local_ptrs_reserved ce front /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x) /\
  (~is_word_type ty ==> ~is_word_type (expr_type e)) /\
  (!l. vv_operand saved <> Label l) /\
  read_result cx raw ee = (INL v,ee) /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ type_memory_bytes ce ty = type_memory_size tv /\
  type_memory_size tv < 2**64 /\ value_has_type tv v /\
  vv_holds ce cx ty raw saved ee s /\ vv_at ce cx ty si ss ee raw saved s /\
  ptr_vv_ok cx ty raw saved ee G tn s /\ vv_store_bound cx ty ty ee raw saved s /\
  ((case saved of StackValue tag op0 => ~is_word_type ty
      | LocatedValue tag p => p.ptr_location = LocMemory) ==>
    ptr_buf_ok ce e (vv_operand saved) G s) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func ce cx ee s /\ vv_storage_live H cx saved ee s) /\
  (?H. valid_horizon cx st0 H ee.storage_trace) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func ce cx ee u /\ storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d ce cx ee Gu tu u) /\
  (!H. dead_lo_ok H (DF H) lo ce cx) /\
  wb_frame ce ee ee front s u /\ ghost_kept_at lo ce ee front G tn s Gu tu /\
  (ce.ce_is_ctor /\ vv_location saved = SOME LocCode /\
   ~vv_holds (ce with ce_is_ctor := F) cx ty raw saved ee s ==>
   (!op. ce.ce_imm_alloca = SOME op ==> eval_operand op u = eval_operand op s) /\
   (!base w.
     (case ce.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) =
        SOME base /\
     eval_operand (vv_operand saved) s = SOME w ==>
     mem_bytes_at (w2n (base + w)) (type_memory_size tv) u.vs_memory =
       mem_bytes_at (w2n (base + w)) (type_memory_size tv) s.vs_memory /\
     w2n w + type_memory_size tv <= lo /\
     (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
       val_in_memory tv v (w2n (base + w)) mem))) /\
  s.vs_alloca_next <= u.vs_alloca_next /\
  (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\ expr_sim_inv_mods mods ce cx env ee /\
  storage_trace_domain cx st0 ee.storage_trace /\
  unwrap_value ce saved su = (src,sb) /\ fn_has_code su sb func /\ fn_inst_ids_distinct func /\
  alloca_history func u /\ ~u.vs_halted /\ u.vs_current_bb = su.cs_current_bb /\
  u.vs_inst_idx = LENGTH su.cs_current_insts ==>
  ?z Gz tz.
    (!j. j < lo ==> mem_bytes_at j 1 z.vs_memory = mem_bytes_at j 1 u.vs_memory /\
      (j IN tz.t_mem ==> j IN tu.t_mem)) /\
    pure_frame ce func ee su u z /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func ce cx ee z /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d ce cx ee Gz tz z) /\
    expr_val_rel cx ty v src z /\ ptr_val_ok cx ty v src Gz tz z /\
    expr_store_bound cx ty v src z /\ (~is_word_type ty ==> ptr_buf_ok ce e src Gz z) /\
    alloca_history func z /\ u.vs_alloca_next <= z.vs_alloca_next /\
    ~z.vs_halted /\ z.vs_current_bb = sb.cs_current_bb /\
    z.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (!x. not_fresh_at su x ==>
      lookup_var x z = lookup_var x u /\ FLOOKUP Gz x = FLOOKUP Gu x /\
      op_taint tz (Var x) = op_taint tu (Var x)) /\
    wb_frame ce ee ee su u z /\ ghost_kept_at lo ce ee su Gu tu u Gz tz /\
    (!j. j < lo /\ j IN tz.t_mem ==> j IN tu.t_mem) /\
    (!x. src = Var x ==> not_fresh_at sb x) /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (u,Gu,tu) [] (OK z,Gz,tz)) /\
    (~is_word_type ty ==> expr_val_at ce cx ty si ss ee v src z \/
                          expr_val_at ce cx ty su sb ee v src z)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `?H. valid_horizon cx st0 H ee.storage_trace`
    (qx_choose_then `hz` assume_tac) >>
  `!x. vv_operand saved = Var x ==> not_fresh_at ss x` by
    metis_tac[extcall_saved_operand_not_fresh] >>
  `!x. vv_operand saved = Var x ==> not_fresh_at front x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. vv_operand saved = Var x ==> not_fresh_at su x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `(vv_location saved = SOME LocMemory ==> ~is_word_type ty) /\
    (!tag p. saved = LocatedValue tag p ==> tag = ty)` by
    (qpat_assum `(?tag op0. saved = StackValue tag op0) \/ _` mp_tac >>
     Cases_on `saved` >> simp_tac (srw_ss()) [vv_location_def] >> metis_tac[]) >>
  qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel H ctx func ce cx ee s /\ _`
    (qspec_then `hz` (drule_then strip_assume_tac)) >>
  qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel H ctx func ce cx ee u /\ _`
    (qspec_then `hz` (drule_then strip_assume_tac)) >>
  `dead_lo_ok hz (DF hz) lo ce cx` by
    (qpat_assum `!H. dead_lo_ok H (DF H) lo ce cx` (ACCEPT_TAC o Q.SPEC `hz`)) >>
  (* Unwrapping reads the operand and location. The encoder frame need
     only preserve that physical value. *)
  Q.SUBGOAL_THEN `?ready.
    (ready = saved \/
     ?p. saved = LocatedValue ty p /\ p.ptr_location = LocMemory /\
         ready = LocatedValue ty (p with ptr_refs := [])) /\
    vv_holds ce cx ty raw ready ee u /\ vv_at ce cx ty si ss ee raw ready u /\
    ptr_vv_ok cx ty raw ready ee Gu tu u /\ vv_store_bound cx ty ty ee raw ready u /\
    ((case ready of StackValue tag op0 => ~is_word_type ty
        | LocatedValue tag p => p.ptr_location = LocMemory) ==>
         ptr_buf_ok ce e (vv_operand ready) Gu u) /\
    (!(h:(bool # bytes32 # type_value) list # num list).
      vv_storage_live h cx saved ee s ==> vv_storage_live h cx ready ee u)`
    (qx_choose_then `ready` (MAP_EVERY assume_tac o CONJUNCTS))
  >- (Cases_on `saved`
     >- (rename1 `StackValue tag op0` >> qexists_tac `StackValue tag op0` >>
         simp[] >>
         mp_tac (Q.INST [`saved` |-> `StackValue tag op0`, `t` |-> `u`,
           `Gnext` |-> `Gu`, `tt` |-> `tu`, `H` |-> `hz`] extcall_direct_saved_advance) >>
         fs[vv_refs_def, vv_location_def, vv_operand_def]) >>
     rename1 `LocatedValue tag p` >> `tag = ty` by metis_tac[] >>
     qpat_x_assum `tag = ty` SUBST_ALL_TAC >>
     RULE_ASSUM_TAC (SIMP_RULE bool_ss [vv_location_def, vv_operand_def,
       TypeBase.case_def_of ``:vyper_value``]) >>
     mp_tac (Q.INST [`saved` |-> `LocatedValue ty (p with ptr_refs := [])`, `t` |-> `u`,
       `Gnext` |-> `Gu`, `tt` |-> `tu`, `H` |-> `hz`] extcall_direct_saved_advance) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         simp_tac (srw_ss()) [saved_physical_posts, vv_location_def, vv_operand_def, vv_refs_def] >>
         TRY (first_assum ACCEPT_TAC) >>
         all_tac >~ [`vv_at _ _ _ _ _ _ _ _ _`] >-
           (qpat_assum `vv_at _ _ _ _ _ _ _ _ _`
             (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (fst (EQ_IMP_RULE saved_vv_at_erase_refs)))) >>
         fs[optionTheory.SOME_11]) >>
     strip_tac >>
     Cases_on `p.ptr_location = LocMemory`
     >- (qexists_tac `LocatedValue ty (p with ptr_refs := [])` >> simp[]) >>
     qexists_tac `LocatedValue ty p` >>
     RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [saved_physical_posts, vv_operand_def]) >>
     rpt conj_tac
     >- (disj1_tac >> REFL_TAC)
     >- first_assum ACCEPT_TAC
     >- (once_rewrite_tac [saved_vv_at_erase_refs] >> conj_tac
         >- first_assum ACCEPT_TAC >>
         disch_tac >> fs[])
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- (simp_tac (srw_ss()) [vv_operand_def] >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
  `unwrap_value ce ready su = (src,sb) /\
    vv_operand ready = vv_operand saved /\ vv_location ready = vv_location saved /\
    (!tag p. ready = LocatedValue tag p ==> tag = ty)` by
    (qpat_assum `ready = saved \/ _` strip_assume_tac >>
     gvs[unwrap_value_def, vv_operand_def, vv_location_def]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func ce cx ee u /\ storage_well_formed_on cx ee (FST H) /\
    vv_storage_live H cx ready ee u /\ ghost_inv_at (DF H) lo d ce cx ee Gu tu u` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel H _ _ _ _ _ u /\ _`
       (drule_then strip_assume_tac) >>
     qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel H _ _ _ _ _ s /\ _`
       (drule_then strip_assume_tac) >>
     simp[]) >>
  Q.SUBGOAL_THEN `(?tag op0. ready = StackValue tag op0) \/
   (?p. ready = LocatedValue ty p /\ ~is_word_type ty /\ p.ptr_location = LocMemory) \/
   (?p. ready = LocatedValue ty p /\ ~is_word_type ty /\ p.ptr_location <> LocMemory /\
        ty = expr_type e /\ compile_expr ce (expr_type e) e si = (ready,sm) /\
        (!x. p.ptr_operand = Var x ==> not_fresh_at sm x))` ASSUME_TAC
  >- (qpat_assum `ready = saved \/ _` strip_assume_tac
      >- (qpat_x_assum `ready = saved` SUBST_ALL_TAC >>
          qpat_assum `(?tag op0. saved = StackValue tag op0) \/ _` mp_tac >>
          disch_then (DISJ_CASES_THEN2 strip_assume_tac
            (DISJ_CASES_THEN strip_assume_tac))
          >- (disj1_tac >> metis_tac[])
          >- (disj2_tac >> disj1_tac >> metis_tac[]) >>
          disj2_tac >> disj2_tac >> qexists_tac `p` >> asm_rewrite_tac[] >>
          qpat_assum `compile_expr ce (expr_type e) e si = (vv,sm)`
            (mp_then (Pos hd) mp_tac (cj 1 compiler_compile_var)) >>
          strip_tac >> simp[vv_operand_def] >> metis_tac[vv_operand_def]) >>
      disj2_tac >> disj1_tac >> qexists_tac `p with ptr_refs := []` >>
      simp_tac (srw_ss()) [ASSUME ``ready = LocatedValue ty (p with ptr_refs := [])``,
                           ASSUME ``p.ptr_location = LocMemory``] >>
      qpat_assum `vv_location saved = SOME LocMemory ==> _` mp_tac >>
      qpat_assum `saved = LocatedValue ty p` SUBST1_TAC >>
      simp_tac (srw_ss()) [vv_location_def, ASSUME ``p.ptr_location = LocMemory``]) >>
  `ce.ce_is_ctor /\ vv_location ready = SOME LocCode ==>
    !w. eval_operand (vv_operand ready) u = SOME w ==>
      w2n w + type_memory_size tv <= lo /\
      (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
        val_in_memory tv v (w2n w) mem)` by
    (strip_tac >> gen_tac >> disch_tac >>
     mp_tac (Q.INST [`saved` |-> `ready`] extcall_saved_code_value) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `code_p` strip_assume_tac) >>
     `saved = LocatedValue ty code_p` by
       (qpat_assum `ready = saved \/ _` strip_assume_tac
        >- (qpat_assum `ready = saved` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
        fs[vv_location_def]) >>
     `vv_holds ce cx ty raw (LocatedValue ty code_p) ee u /\
      eval_operand code_p.ptr_operand u = SOME w` by
       metis_tac[vv_operand_def] >>
     mp_tac (Q.INST [`cenv` |-> `ce`, `entry` |-> `ee`, `p` |-> `code_p`, `G` |-> `Gu`,
       `tn` |-> `tu`, `H` |-> `(hz:(bool # bytes32 # type_value) list # num list)`,
       `D` |-> `(DF:((bool # bytes32 # type_value) list # num list) -> dead) hz`]
       (horizonTypeLib.at_horizon_named "H" extcall_request_saved_ctor_read)) >>
     impl_tac
     >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY REFL_TAC >>
         TRY (qexists_tac `raw` >> asm_rewrite_tac[]) >>
         TRY (qpat_assum `!H. dead_lo_ok H (DF H) lo ce cx`
                (ACCEPT_TAC o Q.SPEC `hz`)) >>
         qx_genl_tac [`rt`,`w1`] >> strip_tac >>
         `?w0. eval_operand (vv_operand saved) s = SOME w0` by
           (irule target_saved_operand_exists >> goal_assum (drule_at Any) >> simp[]) >>
         `eval_operand (vv_operand saved) u = SOME w0` by
           (qspecl_then [`vv_operand saved`,`front`,`s`,`u`,`w0`]
              MATCH_MP_TAC eval_operand_frame >>
            rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
            qpat_assum `wb_frame ce ee ee front s u`
              (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [wb_frame_def])) >>
         `w0 = w1` by
           (qpat_assum `saved = LocatedValue ty code_p` (fn saved_eq =>
              qpat_assum `eval_operand (vv_operand saved) u = SOME w0`
                (mp_tac o REWRITE_RULE [saved_eq, vv_operand_def])) >> simp[]) >>
         pop_assum SUBST_ALL_TAC >>
         `rt = tv` by fs[] >>
         pop_assum SUBST_ALL_TAC >>
         `~vv_holds (ce with ce_is_ctor := F) cx ty raw saved ee s` by
           (disch_tac >>
            `eval_operand code_p.ptr_operand s = SOME w1` by
              (qpat_assum `saved = LocatedValue ty code_p` (fn saved_eq =>
                 qpat_assum `eval_operand (vv_operand saved) s = SOME w1`
                   (ACCEPT_TAC o REWRITE_RULE [saved_eq, vv_operand_def]))) >>
            `immutable_holds (ce with ce_is_ctor := F) cx ty raw w1 ee u` by
              (MATCH_MP_TAC (Q.INST [`p` |-> `code_p`, `s` |-> `s`, `saved` |-> `saved`]
                 extcall_saved_runtime_hold) >>
               rpt conj_tac >> first_assum ACCEPT_TAC) >>
            qpat_assum `~(?r. read_result cx r ee = (INL v,ee) /\
                immutable_holds (ce with ce_is_ctor := F) cx ty r w1 ee u)`
              (MATCH_MP_TAC o NOT_ELIM) >>
            qexists_tac `raw` >> conj_tac >> first_assum ACCEPT_TAC) >>
         `(case ce.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) = SOME 0w` by
           (qpat_assum `stmt_state_rel hz ctx func ce cx ee s`
              (mp_tac o MATCH_MP stmt_state_rel_immutable_base_zero) >>
            Cases_on `ce.ce_imm_alloca` >> simp[immutable_base_zero_def]) >>
         `vv_location saved = SOME LocCode` by
           (qpat_assum `vv_location ready = vv_location saved` (SUBST1_TAC o SYM) >>
            first_assum ACCEPT_TAC) >>
         qpat_assum `ce.ce_is_ctor /\ vv_location saved = SOME LocCode /\ _ ==> _` mp_tac >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (qspecl_then [`0w`,`w1`] mp_tac o CONJUNCT2) >>
         impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (strip_assume_tac o PURE_REWRITE_RULE [wordsTheory.WORD_ADD_0]) >>
         conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`tv`,`w`] mp_tac) >> asm_rewrite_tac[]) >>
  mp_tac (Q.INST [`fn` |-> `func`, `rt` |-> `tv`, `t` |-> `u`,
    `G` |-> `Gu`, `tn` |-> `tu`, `saved` |-> `ready`] extcall_direct_saved_unwrap_pure_lo_frame) >>
  impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`z`,`Gz`,`tz`] strip_assume_tac) >>
  qexistsl_tac [`z`,`Gz`,`tz`] >>
  conj_tac
  >- (gen_tac >> disch_tac >> conj_tac
      >- (qpat_assum `!off len. _ ==> mem_bytes_at off len z.vs_memory = _`
            irule >> decide_tac) >>
      disch_tac >> first_assum (drule_all_then ACCEPT_TAC)) >>
  asm_rewrite_tac[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem extcall_direct_restore_saved_pure =
  pureFrameLib.drop_frame extcall_direct_restore_saved_pure_lo_frame

Theorem extcall_direct_restore_saved =
  pureFrameLib.drop_frame extcall_direct_restore_saved_pure
