(* The shared joint unwrap_value step of the full family, at every finite
   horizon valid for the read's trace: one no-GAS origin/pointer path to one
   endpoint chosen before the horizon, with the memory posts and the
   pointer ghosts on it. *)
Theory bodyFullUnwrap
Ancestors
  bodyFullUnwrapIdentity bodyFullUnwrapWord bodyFullUnwrapSlot
  bodyFullUnwrapCodeCopy exprSimUnwrap bodySimFull fragGasOriginPtr bodyPtrDefs loweringPosts exprSimMemDefs
  vyperStorageFootprint exprLowering exprLoweringProps ptrDiscipline venomMemDefs
  compileEnv allocaHistory context

(* One piece per value form: its premises are this theorem's, so each
   closes from the assumptions, and the wrong pieces fail on their case. *)
val PIECE_TAC = fn th =>
  mp_tac th >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >> NO_TAC) >>
  simp[] >>
  disch_then (qx_choose_then `v` (qx_choose_then `z`
    (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)))) >>
  qexistsl [`v`, `z`, `G'`, `tn'`] >> simp[];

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
     (!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem)) /\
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
  let
    fun piece th = PIECE_TAC (Q.INST [`vv` |-> `LocatedValue t p`] th)
    val slot = Cases_on `is_word_type t`
      >- piece unwrap_slot_word_origin_ptr_lo_frame >>
      piece unwrap_slot_copy_origin_ptr_lo_frame
  in
    Cases_on `p.ptr_location` >> gvs[] >>> TACS_TO_LT
      [Cases_on `is_word_type t`
       >- piece unwrap_memory_word_origin_ptr_lo_frame >>
       piece unwrap_memory_origin_ptr_lo_frame,
       slot,
       slot,
       Cases_on `is_word_type t`
       >- piece unwrap_code_word_origin_ptr_lo_frame >>
       Cases_on `cenv.ce_is_ctor`
       >- piece unwrap_code_copy_ctor_origin_ptr_lo_frame >>
       piece unwrap_code_copy_runtime_origin_ptr_lo_frame]
  end
QED
