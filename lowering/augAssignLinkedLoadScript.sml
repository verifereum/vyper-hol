(* Ordinary augmented-assignment load resources for a linked unit. *)
Theory augAssignLinkedLoad
Ancestors emitHelperProps bodySimAugPlaceLoad bodyFullTargetDefs bodyPtrDefs stateRelProj augAssignFullLoadMemoryStep augAssignFullLoadStorageJoin augAssignFullLoadFrame assignTuplePtrLoadStep exprSimProps exprSimBuffer exprLoweringProps loweringPosts loweringStateRelDefs valueEncodingProps memoryValueEncoding exprSimHypsDefs ptrSafeRun ptrDiscipline contextCodegenRel codegenRel memLocDefs venomExecSemantics venomInstProofs venomInst venomState vyperState vyperPlaceStatePreservation vyperTypeSystem vyperValueOperation vyperTypeInvariants compileEnv freshWrites loweringShapeRules finite_map words pred_set list arithmetic

Theorem augassign_load_joint_mods:
  expr_sim_inv_mods mods cenv cx env st /\
  eval_target_place cx bt es = (INL p,st) /\
  (!id path. p = MemoryPlace id path ==> ?entry v. lookup_scopes id st.scopes = SOME entry /\
      evaluate_subscripts entry.type entry.value path = INL v) /\
  is_word_type ty /\ valid_horizon cx st0 H0 st.storage_trace /\
  FST (SND r) = SOME loc /\
  emit_op (case loc of LocStorage => SLOAD | LocTransient => TLOAD | _ => MLOAD)
     [FST r] sb = (old,sc) /\ fn_has_code sb sc func /\
  local_ptrs_reserved cenv sb /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x) /\
  sa.cs_next_var <= sb.cs_next_var /\
  (!H. valid_horizon cx st0 H st.storage_trace ==>
    target_post H ctx func cenv cx es sa sb s0 st (PlaceR p) (Type ty) r s /\
    target_ptr_ok cenv (PlaceR p) r G tn s /\ ghost_inv_at (DF H) lo d cenv cx st G tn s /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\ dead_lo_ok H (DF H) lo cenv cx /\
    return_buf_frame d cenv sb s /\ alloca_history func s /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\ s.vs_inst_idx = LENGTH sb.cs_current_insts) ==>
  ?addr cur ptv u G1 tn1.
    !H. valid_horizon cx st0 H st.storage_trace ==>
      read_place cx p st = (INL cur,st) /\ place_type_value cx p st = (INL ptv,st) /\
      evaluate_type (get_tenv cx) ty = SOME ptv /\ value_has_type ptv cur /\
      gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G1,tn1) /\
      eval_operand old u = SOME (typed_val_to_w256 ptv cur) /\
      eval_operand (FST r) s = SOME addr /\ eval_operand (FST r) u = SOME addr /\
      op_taint tn1 old = {} /\ op_prov G1 old = NONE /\
      (!x. old = Var x ==> not_fresh_at sc x) /\
      (!x. FST r = Var x ==> not_fresh_at sc x) /\ local_ptrs_reserved cenv sc /\
      (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x) /\
      (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x) /\
      stmt_state_rel H ctx func cenv cx st u /\ ghost_inv_at (DF H) lo d cenv cx st G1 tn1 u /\
      target_ptr_ok cenv (PlaceR p) r G1 tn1 u /\ ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
      return_buf_frame d cenv sc u /\ alloca_history func u /\ u.vs_alloca_next = s.vs_alloca_next /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\ ~u.vs_halted /\
      u.vs_current_bb = sc.cs_current_bb /\ u.vs_inst_idx = LENGTH sc.cs_current_insts /\
      state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
      tn1.t_mem = tn.t_mem /\
      (!x. not_fresh_at sb x ==> lookup_var x u = lookup_var x s)
Proof
  strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `p`
  >- suspend "storage"
  >- suspend "memory" >> fs[target_post_def, place_ptr_rel_def]
QED

Theorem augassign_linked_local_entry:
  expr_sim_inv_mods mods cenv cx env st /\
  lookup_scopes id st.scopes = SOME entry ==>
  value_has_type entry.type entry.value /\ well_formed_type_value entry.type /\
  (!ty. cenv.ce_var_type id = SOME ty ==>
    evaluate_type (get_tenv cx) ty = SOME entry.type)
Proof
  simp[expr_sim_inv_mods_def, state_well_typed_def, env_consistent_def,
       env_scopes_consistent_def] >> rpt strip_tac
  >- metis_tac[aug_place_lookup_typed]
  >- metis_tac[aug_place_lookup_typed] >>
  `?ety. FLOOKUP env.var_types id = SOME ety` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
  metis_tac[optionTheory.SOME_11]
QED

Theorem augassign_linked_memory_shape[local]:
  expr_sim_inv_mods mods cenv cx env st /\
  target_post H ctx func cenv cx es sa sb s0 st
    (PlaceR (MemoryPlace id path)) (Type ty) r s /\
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL cur ==>
  ?a root k sz b t ptv.
    eval_operand (FST r) s = SOME a /\ FST (SND r) = SOME LocMemory /\
    FLOOKUP cenv.ce_vars id = SOME (PtrVar (Var root) sz) /\
    cenv.ce_var_type id = SOME t /\
    lookup_var root s = SOME b /\ a = b + n2w k /\
    mem_path_offset entry.type path = SOME (k,ptv) /\
    k + type_memory_size ptv <= type_memory_size entry.type /\
    evaluate_type (get_tenv cx) ty = SOME ptv /\
    value_has_type ptv cur /\
    read_place cx (MemoryPlace id path) st = (INL cur,st) /\
    place_type_value cx (MemoryPlace id path) st = (INL ptv,st)
Proof
  strip_tac >> drule_all augassign_linked_local_entry >> strip_tac >>
  qpat_x_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp_tac bool_ss [target_post_def] >> strip_tac >>
  qpat_x_assum `place_ptr_rel _ _ _ _ _ _ _` mp_tac >>
  simp[place_ptr_rel_def] >> strip_tac >> gvs[] >>
  `subscripts_type entry.type path = SOME tv /\
   k + type_memory_size tv <= type_memory_size entry.type` by
    metis_tac[mem_path_offset_sound] >>
  `value_has_type tv cur` by metis_tac[evaluate_subscripts_type] >>
  simp[read_place_def, get_scopes_def, bind_def, lift_option_type_def,
       lift_sum_def, return_def, read_memory_path_def, place_type_value_def]
QED

Theorem augassign_linked_mload_resources[local]:
  expr_sim_inv_mods mods cenv cx env st /\
  target_post H ctx func cenv cx es sa sb s0 st
    (PlaceR (MemoryPlace id path)) (Type ty) r s /\
  target_ptr_ok cenv (PlaceR (MemoryPlace id path)) r G tn s /\
  ghost_inv_at D lo d cenv cx st G tn s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL cur /\
  is_word_type ty ==>
  ?a ptv. eval_operand (FST r) s = SOME a /\ FST (SND r) = SOME LocMemory /\
    read_place cx (MemoryPlace id path) st = (INL cur,st) /\
    place_type_value cx (MemoryPlace id path) st = (INL ptv,st) /\
    evaluate_type (get_tenv cx) ty = SOME ptv /\ value_has_type ptv cur /\
    mload (w2n a) s = typed_val_to_w256 ptv cur /\
    (!q. FST r = Var q ==> not_fresh_at sb q) /\
    w2n a + 32 <= s.vs_alloca_next /\
    (!j. w2n a <= j /\ j < w2n a + 32 ==> j NOTIN tn.t_mem) /\
    (!iid out. ptr_inst_ok D lo 0 ctx func G tn (mk_inst iid MLOAD [FST r] [out]) s)
Proof
  strip_tac >> drule_all augassign_linked_local_entry >> strip_tac >>
  drule_all augassign_linked_memory_shape >> strip_tac >>
  qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
     (strip_assume_tac o REWRITE_RULE [target_post_def]) >>
  `type_memory_size ptv = 32` by metis_tac[word_tv_memory_size] >>
  `w2n b + sz <= s.vs_alloca_next /\ type_memory_size entry.type <= sz /\
   s.vs_alloca_next < dimword (:256)` by
    (drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
     drule stmt_state_rel_alloca_room >> strip_tac >>
     gvs[local_ptrs_rel_def] >>
     qpat_x_assum `!name entry p sz. _` drule_all >> strip_tac >> gvs[] >>
     metis_tac[alloca_room_next_lt]) >>
  `w2n (b + n2w k) = w2n b + k` by
    (irule buffer_offset_no_wrap >> qexists_tac `sz` >> decide_tac) >>
  `ptr_covers G tn root s sz /\
   (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory entry.type entry.value (w2n b) mem) /\ allocas_from lo s` by
    (qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
     qpat_assum `!name entry p sz. _ ==> ptr_covers _ _ _ _ _ /\ _`
       (qspecl_then [`id`,`entry`,`root`,`sz`] mp_tac) >> simp[]) >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
     val_in_memory ptv cur (w2n b + k) mem` by
    (rpt strip_tac >> irule aug_place_path_project >>
     qexistsl_tac [`entry.value`, `path`, `entry.type`] >> simp[]) >>
  `mload (w2n b + k) s = typed_val_to_w256 ptv cur /\
   (!j. w2n b + k <= j /\ j < w2n b + k + 32 ==> j NOTIN tn.t_mem)` by
    (drule_all robust_typed_word_clean >> strip_tac >> conj_tac
     >- (qpat_x_assum `!m. _ ==> mem_word_at _ _ = _`
           (qspec_then `s.vs_memory` mp_tac) >>
         simp[mem_agree_outside_def, mem_word_at_eq_mload, ADD_COMM]) >>
     simp[]) >>
  `w = b + n2w k` by (qpat_x_assum `eval_operand (FST r) s = SOME w` mp_tac >> simp[]) >>
  qexistsl_tac [`b + n2w k`,`ptv`] >> gvs[] >>
  fs[ptr_covers_def] >>
  `?q. FST r = Var q` by
    (Cases_on `FST r` >> gvs[op_prov_def, target_ptr_ok_def]) >>
  gvs[op_prov_def, target_ptr_ok_def] >> rpt gen_tac >>
  simp[ptr_inst_ok_def] >>
  conj_tac
  >- (simp[access_ok_def, mk_inst_def, source_memory_read_ranges_def,
           source_memory_write_ranges_def, eval_operand_def] >>
      rpt strip_tac >> gvs[] >>
      gvs[mem_read_ops_def] >> decide_tac) >>
  conj_tac >- simp[taint_ok_def, mk_inst_def] >>
  `step_inst 0 ctx (mk_inst iid MLOAD [Var q] [out]) s =
   OK (update_var out (mload (w2n (b + n2w k)) s) s)` by
    (simp[step_inst_non_invoke, step_MLOAD, SimpLHS] >> simp[mk_inst_def, step_inst_non_invoke]) >>
  simp[update_var_def]
QED

Theorem augassign_linked_memory_load[local]:
  expr_sim_inv_mods mods cenv cx env st /\
  lookup_scopes id st.scopes = SOME entry /\
  evaluate_subscripts entry.type entry.value path = INL cur /\
  is_word_type ty /\
  valid_horizon cx st0 H0 st.storage_trace /\
  (!H. valid_horizon cx st0 H st.storage_trace ==>
    target_post H ctx func cenv cx es sa sb s0 st (PlaceR (MemoryPlace id path)) (Type ty) r s /\
    target_ptr_ok cenv (PlaceR (MemoryPlace id path)) r G tn s /\
    ghost_inv_at (DF H) lo d cenv cx st G tn s) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  emit_op MLOAD [FST r] sb = (old,sc) /\ fn_has_code sb sc func /\
  ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\ s.vs_inst_idx = LENGTH sb.cs_current_insts ==>
  ?a ptv u G1 tn1.
    FST (SND r) = SOME LocMemory /\ eval_operand (FST r) s = SOME a /\
    read_place cx (MemoryPlace id path) st = (INL cur,st) /\
    place_type_value cx (MemoryPlace id path) st = (INL ptv,st) /\
    evaluate_type (get_tenv cx) ty = SOME ptv /\ value_has_type ptv cur /\
    (!H. valid_horizon cx st0 H st.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G1,tn1)) /\
    eval_operand old u = SOME (typed_val_to_w256 ptv cur) /\
    eval_operand (FST r) u = SOME a /\ op_taint tn1 old = {} /\ op_prov G1 old = NONE /\
    ~u.vs_halted /\ u.vs_current_bb = sc.cs_current_bb /\ u.vs_inst_idx = LENGTH sc.cs_current_insts /\
    state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
    tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\ tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
    (!q. not_fresh_at sb q ==> lookup_var q u = lookup_var q s /\
      FLOOKUP G1 q = FLOOKUP G q /\ op_taint tn1 (Var q) = op_taint tn (Var q))
Proof
  strip_tac >>
  `!H iid out. valid_horizon cx st0 H st.storage_trace ==>
    ptr_inst_ok (DF H) lo 0 ctx func G tn (mk_inst iid MLOAD [FST r] [out]) s` by
    (rpt strip_tac >>
     qpat_assum `!K. valid_horizon _ _ K _ ==> _` (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     drule_all_then strip_assume_tac augassign_linked_mload_resources >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
      (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  drule_all_then strip_assume_tac augassign_linked_mload_resources >>
  qabbrev_tac `x = STRING #"%" (toString sb.cs_next_var)` >>
  qabbrev_tac `i = mk_inst sb.cs_next_id MLOAD [FST r] [x]` >>
  qabbrev_tac `raw = update_var x (mload (w2n a) s) s` >>
  qexistsl_tac [`a`,`ptv`,`raw with vs_inst_idx := SUC s.vs_inst_idx`,
    `step_prov PG G i raw`,`step_taint i s raw tn`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `mload _ _ = _` (fn th => pure_rewrite_tac[GSYM th]) >>
  irule (BETA_RULE (Q.ISPEC `\h. valid_horizon cx st0 h st.storage_trace`
    augassign_mload_joint_step)) >>
  simp[Abbr `x`, Abbr `i`, Abbr `raw`]
QED

Resume augassign_load_joint_mods[memory]:
  rename1 `MemoryPlace id path` >>
  qpat_x_assum `!id path. MemoryPlace _ _ = _ ==> _` (qspecl_then [`id`,`path`] mp_tac) >>
  simp[] >> strip_tac >>
  `loc = LocMemory` by
    (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [target_post_def, place_ptr_rel_def] >> metis_tac[optionTheory.SOME_11]) >>
  qpat_x_assum `loc = LocMemory` SUBST_ALL_TAC >>
  qpat_x_assum `emit_op _ _ _ = _` (assume_tac o SRULE []) >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
    target_post H ctx func cenv cx es sa sb s0 st (PlaceR (MemoryPlace id path)) (Type ty) r s /\
    target_ptr_ok cenv (PlaceR (MemoryPlace id path)) r G tn s /\
    ghost_inv_at (DF H) lo d cenv cx st G tn s` by
    (qx_gen_tac `H` >> disch_tac >> simp[] >>
     first_assum (drule_then strip_assume_tac) >> simp[]) >>
  drule_all augassign_linked_memory_load >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  rename1 `read_place _ _ _ = (INL cur,_)` >>
  qexistsl_tac [`a`,`cur`,`ptv`,`u`,`G1`,`tn1`] >>
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `MLOAD <> ALLOCA` by simp[] >>
  drule emit_op_facts >> strip_tac >>
  `sb.cs_next_var <= sc.cs_next_var` by simp[] >>
  qpat_assum `target_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [target_post_def]) >>
  `sc.cs_current_insts = sb.cs_current_insts ++ emitted_insts sb sc /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sb sc)` by
    (drule emitted_insts_emit_op >> simp[mk_inst_def]) >>
  drule_all augassign_load_endpoint_frame >> strip_tac >>
  `local_ptrs_reserved cenv sc` by metis_tac[local_ptrs_reserved_next_var] >>
  `!x. not_fresh_at sb x ==> not_fresh_at sc x` by metis_tac[not_fresh_at_mono] >> gvs[]
QED

Resume augassign_load_joint_mods[storage]:
  rename1 `StoragePlace tr slot tv` >>
  `eval_operand (FST r) s = SOME slot /\ loc = (if tr then LocTransient else LocStorage)` by
    (qpat_assum `target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp_tac bool_ss [target_post_def, place_ptr_rel_def] >>
     simp[slot_loc_def] >> metis_tac[]) >>
  qpat_x_assum `loc = _` SUBST_ALL_TAC >>
  qabbrev_tac `opc = if tr then TLOAD else SLOAD` >>
  `emit_op opc [FST r] sb = (old,sc)` by (Cases_on `tr` >> gvs[Abbr `opc`]) >>
  qabbrev_tac `x = STRING #"%" (toString sb.cs_next_var)` >>
  qabbrev_tac `i = mk_inst sb.cs_next_id opc [FST r] [x]` >>
  qabbrev_tac `w = if tr then tload slot s else sload slot s` >>
  qabbrev_tac `raw = update_var x w s` >>
  qabbrev_tac `u = raw with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `G1 = step_prov PG G i raw` >>
  qabbrev_tac `tn1 = step_taint i s raw tn` >>
  `!H. valid_horizon cx st0 H st.storage_trace ==>
      (?cur. read_place cx (StoragePlace tr slot tv) st = (INL cur,st) /\
        place_type_value cx (StoragePlace tr slot tv) st = (INL tv,st) /\
        evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv cur /\
        w = typed_val_to_w256 tv cur /\ eval_operand old u = SOME (typed_val_to_w256 tv cur)) /\
      gas_origin_ptr_path (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G1,tn1) /\
      eval_operand (FST r) u = SOME slot /\ op_taint tn1 old = {} /\ op_prov G1 old = NONE /\
      ~u.vs_halted /\ u.vs_current_bb = sc.cs_current_bb /\ u.vs_inst_idx = LENGTH sc.cs_current_insts /\
      state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
      tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\ tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
      (!q. not_fresh_at sb q ==> lookup_var q u = lookup_var q s /\
        FLOOKUP G1 q = FLOOKUP G q /\ op_taint tn1 (Var q) = op_taint tn (Var q))` by
    (match_mp_tac augassign_storage_load_joint >>
     goal_assum (drule_at (Pat `eval_target_place _ _ _ = _`)) >>
     simp[Abbr `x`, Abbr `i`, Abbr `w`, Abbr `raw`, Abbr `u`,
          Abbr `G1`, Abbr `tn1`, Abbr `opc`] >> metis_tac[]) >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> (?cur. _) /\ _`
    (qspec_then `H0` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qexistsl_tac [`slot`,`cur`,`tv`,`u`,`G1`,`tn1`] >> qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> target_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ _ _ ==> (?cur. _) /\ _`
    (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  `opc <> ALLOCA` by (Cases_on `tr` >> simp[Abbr `opc`]) >>
  drule emit_op_facts >> strip_tac >>
  `sb.cs_next_var <= sc.cs_next_var` by simp[] >>
  qpat_assum `target_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [target_post_def]) >>
  `sc.cs_current_insts = sb.cs_current_insts ++ emitted_insts sb sc /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sb sc)` by
    (drule emitted_insts_emit_op >> simp[mk_inst_def]) >>
  drule_all augassign_load_endpoint_frame >> strip_tac >>
  `local_ptrs_reserved cenv sc` by metis_tac[local_ptrs_reserved_next_var] >>
  `!x. not_fresh_at sb x ==> not_fresh_at sc x` by metis_tac[not_fresh_at_mono] >>
  Cases_on `tr` >> gvs[Abbr `opc`]
QED

Finalise augassign_load_joint_mods
