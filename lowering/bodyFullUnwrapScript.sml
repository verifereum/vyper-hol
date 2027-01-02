(* The shared joint unwrap_value step of the full family, at every finite
   horizon valid for the read's trace: one no-GAS origin/pointer path to one
   endpoint chosen before the horizon, with the memory posts and the
   pointer ghosts on it. *)
Theory bodyFullUnwrap
Ancestors
  valueInfMemory[qualified]
  bodyFullUnwrapIdentity bodyFullUnwrapWord bodyFullUnwrapSlot
  bodyFullUnwrapCodeCopy exprSimUnwrap bodySimFull fragGasOriginPtr bodyPtrDefs loweringPosts exprSimMemDefs
  vyperStorageFootprint exprLowering exprLoweringProps ptrDiscipline venomMemDefs
  compileEnv allocaHistory context venomState list loweringStateRelDefs
  exprSimVVFrame exprSimSubscriptArrayFrame[qualified] stateRelProj
  bodyPtrBytestringBuiltinsWindowGhost[qualified] revertReasonPrefixPtr[qualified]
  valueTypingMemoryProps[qualified] freshWrites

(* One piece per value form: its premises are this theorem's, so each
   closes from the assumptions, and the wrong pieces fail on their case. *)
val PIECE_TAC = fn th =>
  mp_tac th >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >> NO_TAC) >>
  disch_then (qx_choose_then `v` (qx_choose_then `z`
    (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)))) >>
  qexistsl [`v`, `z`, `G'`, `tn'`] >> gvs[vv_location_def];

Theorem unwrap_value_origin_ptr:
  compile_expr cenv ty e sa = (vv,sm) /\
  sm.cs_next_var <= sb.cs_next_var /\ sm.cs_next_id <= sb.cs_next_id /\
  unwrap_value cenv vv sb = (op,sc) /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  fn_has_code sb sc func /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
    ~is_word_type (post_value_type cenv e) ==>
    type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
    type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!v. read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv s /\
  alloca_history func s /\ s0.vs_alloca_next <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\
  s.vs_inst_idx = LENGTH sb.cs_current_insts /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
  (!t op0. vv = StackValue t op0 /\ ~is_word_type (post_value_type cenv e) ==>
    ptr_buf_ok cenv e op0 G s) /\
  (!t p. vv = LocatedValue t p /\ p.ptr_location = LocMemory ==>
    ptr_buf_ok cenv e p.ptr_operand G s) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   ?val. read_result cx tv ee = (INL val, ee) /\
         !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                eval_operand (vv_operand vv) s = SOME w ==>
                w2n w + type_memory_size rt <= lo /\
                (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                       val_in_memory rt val (w2n w) mem)) /\
  ghost_kept_at lo cenv es sa Gi ti s0 G tn /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ?v z G' tn'.
    read_result cx tv ee = (INL v, ee) /\
    (!ann p. vv = LocatedValue ann p /\ ~is_word_type ann /\
      (p.ptr_location = LocStorage \/ p.ptr_location = LocTransient \/
       p.ptr_location = LocCode) ==>
      vv_own cenv cx (post_value_type cenv e) sb sc ee (Value v)
        (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
         (s, G, tn) [] (OK z, G', tn') /\
       expr_post H ctx func cenv cx e es sa sc s0 ee v op z /\
       ghost_inv_at (DF H) lo d cenv cx ee G' tn' z) /\
    (~is_word_type (post_value_type cenv e) ==>
     vv_at cenv cx (post_value_type cenv e) sa sc ee tv
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
    (~is_word_type (post_value_type cenv e) ==>
     vv_at cenv cx (post_value_type cenv e) sa sm ee tv
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z \/
     vv_at cenv cx (post_value_type cenv e) sb sc ee tv
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
    expr_store_bound cx (post_value_type cenv e) v op z /\
    z.vs_current_bb = sc.cs_current_bb /\
    z.vs_inst_idx = LENGTH sc.cs_current_insts /\
    alloca_history func z /\ s.vs_alloca_next <= z.vs_alloca_next /\
    s0.vs_alloca_next <= z.vs_alloca_next /\
    ptr_val_ok cx (post_value_type cenv e) v op G' tn' z /\
    (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G' z) /\
    (~is_word_type (post_value_type cenv e) ==>
     !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
            eval_operand op z = SOME w ==>
            type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next) /\
    ghost_kept_at lo cenv es sa Gi ti s0 G' tn' /\
    (!x. not_fresh_at sb x ==>
         lookup_var x z = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
    wb_frame cenv ee ee sb s z /\
    ghost_kept_at lo cenv ee sb G tn s G' tn' /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' z)
Proof
  strip_tac >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s)` by
    (strip_tac >>
     `stmt_state_rel (storage_trace_horizon ee.storage_trace)
        ctx func cenv cx ee s` by
       (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
          (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
        impl_tac >- fs[storage_trace_domain_def] >>
        simp[vv_post_def]) >>
     `alloca_inv s /\ fmp_room ctx func s` by fs[stmt_state_rel_def] >>
     qpat_x_assum `alloca_inv s` mp_tac >>
     qpat_x_assum `fmp_room ctx func s` mp_tac >>
     simp[allocas_below_fmp_def, fmp_room_def,
       venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
     rpt strip_tac >> res_tac >> decide_tac) >>
  Cases_on `is_word_type (post_value_type cenv e)`
  >- (`!ann p. vv = LocatedValue ann p ==> is_word_type ann` by
        (rpt strip_tac >> gvs[] >>
         qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
           (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
         impl_tac >- fs[storage_trace_domain_def] >>
         simp[vv_post_def, vv_holds_def] >> strip_tac >>
         metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
      PIECE_TAC unwrap_word_value_origin_ptr >> rpt strip_tac >> metis_tac[]) >>
  Cases_on `vv`
  >- (rename1 `StackValue t0 op0` >>
      PIECE_TAC (Q.INST [`vv` |-> `StackValue t0 op0`] unwrap_stack_origin_ptr)) >>
  rename1 `LocatedValue t p` >>
  Cases_on `p.ptr_location = LocCalldata`
  >- (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
      impl_tac >- fs[storage_trace_domain_def] >>
      simp[vv_post_calldata]) >>
  Cases_on `p.ptr_location` >>
  TRY (qpat_x_assum `p.ptr_location = LocCalldata`
         (fn th => qpat_x_assum `p.ptr_location <> _`
                     (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
  TRY (qpat_x_assum `LocCalldata <> LocCalldata` mp_tac >> simp[] >> NO_TAC) >>
  Cases_on `is_word_type t` >>
  FIRST (map (fn th => PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] th))
    [unwrap_memory_origin_ptr, unwrap_memory_word_origin_ptr,
     unwrap_slot_word_origin_ptr, unwrap_slot_copy_origin_ptr,
     unwrap_code_word_origin_ptr] @
    [Cases_on `cenv.ce_is_ctor`
     >- PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_code_copy_ctor_origin_ptr) >>
     PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_code_copy_runtime_origin_ptr)])
QED

Theorem unwrap_value_origin_ptr_lo_frame:
  compile_expr cenv ty e sa = (vv,sm) /\
  sm.cs_next_var <= sb.cs_next_var /\ sm.cs_next_id <= sb.cs_next_id /\
  unwrap_value cenv vv sb = (op,sc) /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  fn_has_code sb sc func /\ fn_inst_ids_distinct func /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
    ~is_word_type (post_value_type cenv e) ==>
    type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
    type_memory_size rt < 2**64) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!v. read_result cx tv ee = (INL v,ee) ==> value_has_type rty v) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv s /\
  alloca_history func s /\ s0.vs_alloca_next <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sb.cs_current_bb /\
  s.vs_inst_idx = LENGTH sb.cs_current_insts /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
  (!t op0. vv = StackValue t op0 /\ ~is_word_type (post_value_type cenv e) ==>
    ptr_buf_ok cenv e op0 G s) /\
  (!t p. vv = LocatedValue t p /\ p.ptr_location = LocMemory ==>
    ptr_buf_ok cenv e p.ptr_operand G s) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   ?val. read_result cx tv ee = (INL val, ee) /\
         !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                eval_operand (vv_operand vv) s = SOME w ==>
                w2n w + type_memory_size rt <= lo /\
                (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                       val_in_memory rt val (w2n w) mem)) /\
  ghost_kept_at lo cenv es sa Gi ti s0 G tn /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ?v z G' tn'.
    ((!off len. off + len <= lo ==>
      mem_bytes_at off len z.vs_memory = mem_bytes_at off len s.vs_memory) /\
     (!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem) /\
     (~is_word_type (post_value_type cenv e) ==>
       z.vs_accounts = s.vs_accounts /\ z.vs_transient = s.vs_transient /\
      z.vs_call_ctx = s.vs_call_ctx /\
      tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
      (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
       z = s /\ G' = G /\ tn' = tn))) /\
    read_result cx tv ee = (INL v, ee) /\
    (!ann p. vv = LocatedValue ann p /\ ~is_word_type ann /\
      (p.ptr_location = LocStorage \/ p.ptr_location = LocTransient \/
       p.ptr_location = LocCode) ==>
      vv_own cenv cx (post_value_type cenv e) sb sc ee (Value v)
        (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
         (s, G, tn) [] (OK z, G', tn') /\
       expr_post H ctx func cenv cx e es sa sc s0 ee v op z /\
       ghost_inv_at (DF H) lo d cenv cx ee G' tn' z) /\
    (~is_word_type (post_value_type cenv e) ==>
     vv_at cenv cx (post_value_type cenv e) sa sc ee tv
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
    (~is_word_type (post_value_type cenv e) ==>
     vv_at cenv cx (post_value_type cenv e) sa sm ee tv
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z \/
     vv_at cenv cx (post_value_type cenv e) sb sc ee tv
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z) /\
    expr_store_bound cx (post_value_type cenv e) v op z /\
    z.vs_current_bb = sc.cs_current_bb /\
    z.vs_inst_idx = LENGTH sc.cs_current_insts /\
    alloca_history func z /\ s.vs_alloca_next <= z.vs_alloca_next /\
    s0.vs_alloca_next <= z.vs_alloca_next /\
    ptr_val_ok cx (post_value_type cenv e) v op G' tn' z /\
    (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G' z) /\
    (~is_word_type (post_value_type cenv e) ==>
     !rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
            eval_operand op z = SOME w ==>
            type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next) /\
    ghost_kept_at lo cenv es sa Gi ti s0 G' tn' /\
    (!x. not_fresh_at sb x ==>
         lookup_var x z = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
    wb_frame cenv ee ee sb s z /\
    ghost_kept_at lo cenv ee sb G tn s G' tn' /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G' z)
Proof
  strip_tac >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s)` by
    (strip_tac >>
     `stmt_state_rel (storage_trace_horizon ee.storage_trace)
        ctx func cenv cx ee s` by
       (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
          (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
        impl_tac >- fs[storage_trace_domain_def] >>
        simp[vv_post_def]) >>
     `alloca_inv s /\ fmp_room ctx func s` by fs[stmt_state_rel_def] >>
     qpat_x_assum `alloca_inv s` mp_tac >>
     qpat_x_assum `fmp_room ctx func s` mp_tac >>
     simp[allocas_below_fmp_def, fmp_room_def,
       venomMemDefsTheory.alloca_inv_def, venomMemDefsTheory.alloca_next_valid_def] >>
     rpt strip_tac >> res_tac >> decide_tac) >>
  Cases_on `is_word_type (post_value_type cenv e)`
  >- (`!ann p. vv = LocatedValue ann p ==> is_word_type ann` by
        (rpt strip_tac >> gvs[] >>
         qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
           (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
         impl_tac >- fs[storage_trace_domain_def] >>
         simp[vv_post_def, vv_holds_def] >> strip_tac >>
         metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
      PIECE_TAC unwrap_word_value_origin_ptr_lo_frame >> rpt strip_tac >> metis_tac[]) >>
  Cases_on `vv`
  >- (rename1 `StackValue t0 op0` >>
      PIECE_TAC (Q.INST [`vv` |-> `StackValue t0 op0`] unwrap_stack_origin_ptr_lo_frame)) >>
  rename1 `LocatedValue t p` >>
  Cases_on `p.ptr_location = LocCalldata`
  >- (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
      impl_tac >- fs[storage_trace_domain_def] >>
      simp[vv_post_calldata]) >>
  `~is_word_type t` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- fs[storage_trace_domain_def] >>
     simp[vv_post_def, vv_holds_def] >> strip_tac >>
     metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
  Cases_on `p.ptr_location` >> gvs[]
  >- PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_memory_origin_ptr_lo_frame)
  >- PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_slot_copy_origin_ptr_lo_frame)
  >- PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_slot_copy_origin_ptr_lo_frame) >>
  Cases_on `cenv.ce_is_ctor`
  >- PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_code_copy_ctor_origin_ptr_lo_frame) >>
  PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] unwrap_code_copy_runtime_origin_ptr_lo_frame)
QED

(* An aggregate can be read again from its original place after a pure
   unwrap. Only the copy's fresh allocation can change memory. *)
Theorem vv_after_nonword_read:
  ~is_word_type (post_value_type cenv e) /\
  vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
  expr_post H ctx func cenv cx e es sa sc s0 ee v op z /\
  read_result cx tv ee = (INL v,ee) /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
        value_has_type rt v) /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv s /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
   ptr_buf_ok cenv e (vv_operand vv) G s) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) s = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                 val_in_memory rt v (w2n w) mem)) /\
  local_ptrs_reserved cenv sm /\ wb_frame cenv ee ee sm s z /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  EVERY (\r. !x. r = Var x ==> not_fresh_at sm x) (vv_refs vv) /\
  (!x. not_fresh_at sm x ==>
    lookup_var x z = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
    op_taint tn' (Var x) = op_taint tn (Var x)) /\
  (!off len. off + len <= lo ==>
    mem_bytes_at off len z.vs_memory = mem_bytes_at off len s.vs_memory) /\
  (!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem) /\
  z.vs_labels = s.vs_labels /\
  z.vs_accounts = s.vs_accounts /\ z.vs_transient = s.vs_transient /\
  z.vs_call_ctx = s.vs_call_ctx /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
   z = s /\ G' = G /\ tn' = tn) /\
  s.vs_alloca_next <= z.vs_alloca_next ==>
  vv_post H ctx func cenv cx e es sa sm s0 ee tv vv z /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv vv z /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G' tn' z /\
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory ==>
   ptr_buf_ok cenv e (vv_operand vv) G' z) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) z = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn'.t_mem z.vs_memory mem ==>
                 val_in_memory rt v (w2n w) mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand (vv_operand vv) z = eval_operand (vv_operand vv) s` by
    (Cases_on `vv_operand vv` >> fs[eval_operand_def] >> metis_tac[]) >>
  `EVERY (\r. eval_operand r z = eval_operand r s) (vv_refs vv)` by
    (fs[EVERY_MEM] >> qx_gen_tac `r` >> Cases_on `r` >>
     fs[eval_operand_def] >> metis_tac[]) >>
  `local_ptrs_rel func cenv ee.scopes s` by
    (qpat_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o CONJUNCT1 o MATCH_MP stmt_state_rel_local_ptrs_alloca o
        cj 1 o REWRITE_RULE [vv_post_def])) >>
  `!n b sz. local_region cenv ee.scopes z n b sz <=>
             local_region cenv ee.scopes s n b sz` by
    (rpt gen_tac >> irule exprSimSubscriptArrayFrameTheory.local_region_wb_frame >>
     conj_tac >- (qexists_tac `func` >> simp[]) >>
     qexistsl_tac [`ee`,`sm`] >> simp[]) >>
  `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
    !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
           eval_operand (vv_operand vv) s = SOME w ==>
           w2n w + type_memory_size rt <= lo /\
           (!mem. mem_agree_outside tn'.t_mem z.vs_memory mem ==>
                  val_in_memory rt v (w2n w) mem)` by
    (strip_tac >> rpt gen_tac >> strip_tac >>
     `w2n w + type_memory_size rt <= lo` by metis_tac[] >>
     `val_wf rt v` by (fs[bodyPtrDefsTheory.mem_agree_outside_def] >> metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf]) >>
     simp[] >>
     match_mp_tac (Q.INST [`len` |-> `type_memory_size rt`,
       `mem` |-> `s.vs_memory`, `mem'` |-> `z.vs_memory`,
       `dirty` |-> `tn.t_mem`, `dirty'` |-> `tn'.t_mem`]
       (SPEC_ALL bodyPtrBytestringBuiltinsWindowGhostTheory.robust_val_in_memory_window_transport)) >>
     simp[exprSimPropsTheory.val_footprint_le] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`op` |-> `op`, `s` |-> `s`,
       `sc` |-> `sc`, `v` |-> `v`] (SPEC_ALL vv_post_after_read)) >>
      simp[] >> rpt conj_tac
      >~ [`vv_holds _ _ _ _ _ _ z`]
      >- (irule vv_holds_read_frame >> qexists_tac `s` >>
          simp[contract_storage_def, contract_transient_def] >>
          rpt conj_tac
          >~ [`vv_holds _ _ _ _ _ _ s`] >- fs[vv_post_def]
          >~ [`u \/ v ==> z.vs_memory = s.vs_memory`] >- metis_tac[] >>
          strip_tac >>
          `immutable_base_zero cenv s /\ immutable_base_zero cenv z` by
            metis_tac[expr_post_def,vv_post_def,stmt_state_rel_immutable_base_zero] >>
          fs[immutable_base_zero_def] >>
          Cases_on `cenv.ce_imm_alloca` >> simp[] >>
          rpt strip_tac >> gvs[wordsTheory.WORD_ADD_0] >>
          metis_tac[mem_agree_outside_def]) >>
      fs[wb_frame_def,local_ptrs_reserved_def] >> rpt strip_tac >> metis_tac[]) >>
  conj_tac >- metis_tac[vv_store_bound_frame_mem_src] >>
  conj_tac
  >- (Cases_on `vv_location vv = NONE \/ vv_location vv = SOME LocMemory`
      >- metis_tac[] >>
      Cases_on `vv` >> fs[vv_location_def,vv_operand_def] >>
      irule revertReasonPrefixPtrTheory.ptr_vv_ok_nonmemory_frame >> simp[] >>
      qexistsl_tac [`G`,`s`,`tn`] >>
      simp[] >> Cases_on `p.ptr_operand` >>
      gvs[op_prov_def,op_taint_def] >> metis_tac[]) >>
  simp[] >> metis_tac[]
QED

(* Bounds rechecks and allocation preserve every non-memory read.
   Allocation can introduce taint only outside the constructor section. *)
Theorem vv_nonmemory_read_frame:
  vv = LocatedValue ty p /\ p.ptr_location <> LocMemory /\
  vv_post H ctx func cenv cx e es sa sm s0 ee tv vv s /\
  stmt_state_rel H ctx func cenv cx ee z /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G tn s /\
  ci_mono sa sm /\ ci_mono sm sc /\ local_ptrs_reserved cenv sc /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  EVERY (\r. !x. r = Var x ==> not_fresh_at sm x) (vv_refs vv) /\
  (!x. not_fresh_at sc x ==>
    lookup_var x z = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
    op_taint tn' (Var x) = op_taint tn (Var x)) /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
     FLOOKUP z.vs_allocas aid = SOME entry) /\
  z.vs_memory = s.vs_memory /\ z.vs_labels = s.vs_labels /\
  z.vs_accounts = s.vs_accounts /\ z.vs_transient = s.vs_transient /\
  z.vs_call_ctx = s.vs_call_ctx /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
  (!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem) /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
        value_has_type rt v) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) s = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                 val_in_memory rt v (w2n w) mem)) ==>
  vv_post H ctx func cenv cx e es sa sm s0 ee tv vv z /\
  ptr_vv_ok cx (post_value_type cenv e) tv vv ee G' tn' z /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand (vv_operand vv) z = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn'.t_mem z.vs_memory mem ==>
                 val_in_memory rt v (w2n w) mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!x. not_fresh_at sm x ==> not_fresh_at sc x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `!x. not_fresh_at sa x ==> not_fresh_at sc x` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `eval_operand (vv_operand vv) z = eval_operand (vv_operand vv) s` by
    (Cases_on `vv_operand vv` >> fs[eval_operand_def] >> metis_tac[]) >>
  `EVERY (\r. eval_operand r z = eval_operand r s) (vv_refs vv)` by
    (fs[EVERY_MEM] >> qx_gen_tac `r` >> Cases_on `r` >>
     fs[eval_operand_def] >> metis_tac[]) >>
  conj_tac
  >- (match_mp_tac (Q.INST [`s` |-> `s`, `sm` |-> `sm`]
       (SPEC_ALL vv_post_alloc_mono_frame)) >>
      simp[contract_storage_def,contract_transient_def] >> rpt conj_tac
      >~ [`local_region _ _ _ _ _ _ <=> local_region _ _ _ _ _ _`]
      >- (rw[local_region_def] >> fs[local_ptrs_reserved_def] >> metis_tac[]) >>
      fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  conj_tac
  >- (gvs[vv_operand_def] >>
      irule revertReasonPrefixPtrTheory.ptr_vv_ok_nonmemory_frame >> simp[] >>
      qexistsl_tac [`G`,`s`,`tn`] >>
      simp[] >> Cases_on `p.ptr_operand` >>
      gvs[op_prov_def,op_taint_def] >> metis_tac[]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  `w2n w + type_memory_size rt <= lo` by metis_tac[] >>
  `val_wf rt v` by (fs[bodyPtrDefsTheory.mem_agree_outside_def] >> metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf]) >>
  simp[] >>
  match_mp_tac (Q.INST [`len` |-> `type_memory_size rt`,
     `mem` |-> `s.vs_memory`, `mem'` |-> `z.vs_memory`,
     `dirty` |-> `tn.t_mem`, `dirty'` |-> `tn'.t_mem`]
     (SPEC_ALL bodyPtrBytestringBuiltinsWindowGhostTheory.robust_val_in_memory_window_transport)) >>
  simp[exprSimPropsTheory.val_footprint_le] >>
  metis_tac[]
QED
