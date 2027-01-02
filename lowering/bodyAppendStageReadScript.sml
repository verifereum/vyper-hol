Theory bodyAppendStageRead
Ancestors
  memoryValueTyping[qualified]
  bodyCopyReadPhysicalTypeMods[qualified] exprBodyPreProps[qualified,ignore_grammar]
  exprValAtBytestringRetag[qualified] placeMemoryTypeInterfaces[qualified]
  vyperTypeEvalCaseProofs[qualified] exprSafeOperand[qualified]
  exprSimSource[qualified] assignRelayoutCaller[qualified] typedMemoryCopy[qualified]
  vyperTypeArgFits[qualified] assignBasePtrBoundary[qualified] valueCopyBytes[qualified]
  bodyDeclCopyMemory[qualified] stateRelProj[qualified] exprLoweringProps
  bodyFullAllocaFresh[qualified] bodyFullUnwrap[qualified]
  exprOperandVar[qualified] exprOperandRefs[qualified] exprSimUnwrap[qualified]
  exprSimWordArgs[qualified] wordArgsPtr[qualified] assignTuplePtrCopyLen[qualified]
  vyperStorageFootprint context finite_map list
  freshWrites venomState[qualified,ignore_grammar] ptrDiscipline[qualified,ignore_grammar]
  fragExec[qualified,ignore_grammar] fragGasOriginPtr[qualified,ignore_grammar]
  fragGasSeqPtr[qualified,ignore_grammar]
  valueTypingMemoryProps[qualified] exprSimMemDefs[qualified]
  bodyFullPredsMods[qualified] loweringPosts loweringStateRelDefs bodyPtrDefs
  compileEnv exprLowering vyperTypeSystem vyperContext vyperInterpreter vyperValue
  vyperAST vyperTyping valueEncodingDefs
  words[qualified,ignore_grammar]

(* The compiler equation for the first read is not needed at the replay cut.
   Only the age of the operand at the end of this read is used here. *)
Theorem append_aggregate_input_at_read:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s0 ee v op s /\
  (!x. op = Var x ==> not_fresh_at sb x) /\
  local_ptrs_reserved cenv sa /\
  ptr_val_ok cx (post_value_type cenv e) v op G tn s /\
  (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G s) /\
  expr_store_bound cx (post_value_type cenv e) v op s /\
  ~is_word_type dty /\ type_widens_to env.type_defs (expr_type e) dty /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ 0 < type_memory_size dtv ==>
  ?stv src w.
    type_widens_to (get_tenv cx) (lowered_value_type cenv e) dty /\
    evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv /\
    ~is_word_type (lowered_value_type cenv e) /\
    type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size stv /\
    0 < type_memory_size stv /\ value_has_type stv v /\ val_wf stv v /\
    value_has_type dtv v /\ val_wf dtv v /\
    expr_val_at cenv cx (lowered_value_type cenv e) sa sb ee v op s /\
    op = Var src /\ not_fresh_at sb src /\ lookup_var src s = SOME w /\
    ptr_covers G tn src s (type_memory_size stv) /\
    w2n w + val_store_size stv v <= s.vs_alloca_next /\
    w2n w + val_store_size stv v < dimword (:256) /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory stv v (w2n w) mem)
Proof
  strip_tac >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
  drule_all_then assume_tac bodyCopyReadPhysicalTypeModsTheory.copy_lowered_fits_mods >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  `well_formed_type env.type_defs (expr_type e)` by
    (irule exprSafeOperandTheory.well_typed_expr_type_well_formed >>
     simp[well_formed_type_def] >>
     metis_tac[exprSimSourceTheory.env_consistent_var_type_evaluates]) >>
  `type_widens_to env.type_defs (lowered_value_type cenv e) (expr_type e)` by
    simp[vyperTypeSystemTheory.type_widens_to_def] >>
  `type_widens_to (get_tenv cx) (lowered_value_type cenv e) dty` by
    metis_tac[assignRelayoutCallerTheory.type_widens_to_trans] >>
  `~is_word_type (expr_type e) /\ ~is_word_type (lowered_value_type cenv e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  drule_all
    (SRULE [SF ETA_ss] bodyCopyReadPhysicalTypeModsTheory.copy_read_physical_type_mods) >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`ptv`,`stv`] strip_assume_tac))) >>
  `0 < type_memory_size stv` by
    (drule_all placeMemoryTypeInterfacesTheory.type_widens_to_zero_memory_size >>
     decide_tac) >>
  `value_has_type dtv v` by
    metis_tac[vyperTypeArgFitsTheory.type_widens_to_value_has_type, optionTheory.SOME_11] >>
  qpat_x_assum `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ s`
    (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
  qpat_x_assum `expr_val_rel _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [expr_val_rel_def]) >>
  `op_taint tn op = {} /\ ptr_mem_ok cx (post_value_type cenv e) v op G tn s` by
    fs[ptr_val_ok_def] >>
  `?src. op = Var src /\ ptr_covers G tn src s (type_memory_size stv)` by
    (irule assignBasePtrBoundaryTheory.ptr_buf_ok_read_covers >> simp[] >>
     qexistsl_tac [`cenv`,`e`] >> simp[]) >>
  `not_fresh_at sb src` by metis_tac[] >>
  `lookup_var src s = SOME w` by fs[venomStateTheory.eval_operand_def] >>
  `val_store_size stv v = val_store_size ptv v` by
    (Cases_on `post_value_type cenv e = lowered_value_type cenv e`
     >- fs[] >>
     irule valueCopyBytesTheory.bytestring_val_store_size_eq >> simp[] >>
     qexistsl_tac [`lowered_value_type cenv e`,`post_value_type cenv e`,`get_tenv cx`] >>
     fs[]) >>
  `0 < val_store_size stv v` by simp[bodyDeclCopyMemoryTheory.val_store_size_pos] >>
  `w2n w + val_store_size stv v <= s.vs_alloca_next` by
    (qpat_assum `expr_store_bound _ _ _ _ _`
       (mp_tac o REWRITE_RULE [exprSimMemDefsTheory.expr_store_bound_def]) >>
     disch_then (qspecl_then [`ptv`,`w`] mp_tac) >> simp[] >> decide_tac) >>
  `s.vs_alloca_next < dimword (:256)` by
    (drule_then assume_tac stateRelProjTheory.stmt_state_rel_alloca_room >>
     drule exprLoweringPropsTheory.alloca_room_next_lt >> simp[]) >>
  `w2n w + val_store_size stv v < dimword (:256)` by decide_tac >>
  `val_in_memory ptv v (w2n w) s.vs_memory` by
    fs[ptr_mem_ok_def,mem_agree_outside_def] >>
  `val_in_memory stv v (w2n w) s.vs_memory` by
    (Cases_on `post_value_type cenv e = lowered_value_type cenv e` >- gvs[] >>
     irule valueCopyBytesTheory.bytestring_val_in_memory_transfer >> fs[] >>
     qexistsl_tac [`post_value_type cenv e`,`lowered_value_type cenv e`,`get_tenv cx`,`ptv`] >> fs[]) >>
  drule_all memoryValueTypingTheory.widened_memory_value_wf >> strip_tac >>
  qexistsl_tac [`stv`,`src`,`w`] >> simp[] >>
  conj_tac
  >- (Cases_on `post_value_type cenv e = lowered_value_type cenv e`
      >- fs[] >>
      fs[] >>
      irule exprValAtBytestringRetagTheory.expr_val_at_bytestring_retag >> simp[] >>
      qexistsl_tac [`post_value_type cenv e`,`ptv`] >> simp[]) >>
  rpt strip_tac >>
  `val_in_memory ptv v (w2n w) mem` by fs[ptr_mem_ok_def] >>
  Cases_on `post_value_type cenv e = lowered_value_type cenv e`
  >- fs[] >>
  irule valueCopyBytesTheory.bytestring_val_in_memory_transfer >> simp[] >>
  qexistsl_tac [`post_value_type cenv e`,`lowered_value_type cenv e`,`get_tenv cx`,`ptv`] >> fs[]
QED

(* First-read adapter for callers with a lower_value compiler cut. *)
Theorem append_aggregate_input:
  expr_body_pre_mods mods cenv cx env e es /\
  bind (eval_expr cx e) (read_result cx) es = (INL v,ee) /\
  expr_post H ctx func cenv cx e es sa sb s0 ee v op s /\
  lower_value compile_expr cenv dty e sa = (op,sb) /\
  local_ptrs_reserved cenv sa /\
  ptr_val_ok cx (post_value_type cenv e) v op G tn s /\
  (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e op G s) /\
  expr_store_bound cx (post_value_type cenv e) v op s /\
  ~is_word_type dty /\ type_widens_to env.type_defs (expr_type e) dty /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\ 0 < type_memory_size dtv ==>
  ?stv src w.
    type_widens_to (get_tenv cx) (lowered_value_type cenv e) dty /\
    evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv /\
    ~is_word_type (lowered_value_type cenv e) /\
    type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size stv /\
    0 < type_memory_size stv /\ value_has_type stv v /\ val_wf stv v /\
    value_has_type dtv v /\ val_wf dtv v /\
    expr_val_at cenv cx (lowered_value_type cenv e) sa sb ee v op s /\
    op = Var src /\ not_fresh_at sb src /\ lookup_var src s = SOME w /\
    ptr_covers G tn src s (type_memory_size stv) /\
    w2n w + val_store_size stv v <= s.vs_alloca_next /\
    w2n w + val_store_size stv v < dimword (:256) /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> val_in_memory stv v (w2n w) mem)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  irule append_aggregate_input_at_read >>
  metis_tac[exprOperandVarTheory.compile_lower_value_var]
QED

(* The argument uses its original non-memory location for the second
   read. The staging ALLOCA must run before that read. *)
Theorem append_alloc_read_nonmemory:
  compile_expr cenv elem e sa = (LocatedValue ann p,sv) /\
  p.ptr_location <> LocMemory /\ ~is_word_type (post_value_type cenv e) /\
  compile_alloc_buffer n sr = (buf,sc) /\
  unwrap_value cenv (LocatedValue ann p) sc = (arg,su) /\
  ci_mono sa sv /\ ci_mono sv sr /\
  fn_has_code sr sc func /\ fn_has_code sc su func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\ n < dimword (:256) /\
  alloca_history func s /\ ghost_sites_placed ctx G s /\
  ~s.vs_halted /\ s.vs_current_bb = sr.cs_current_bb /\
  s.vs_inst_idx = LENGTH sr.cs_current_insts /\ s0.vs_alloca_next <= s.vs_alloca_next /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    vv_post H ctx func cenv cx e es sa sv s0 ee tv (LocatedValue ann p) s /\
    ghost_inv_at (DF H) lo d cenv cx ee G tn s) /\
  evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty /\
  (!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt ==>
    type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
    type_memory_size rt < 2**64) /\
  read_result cx tv ee = (INL v,ee) /\ value_has_type rty v /\
  ptr_vv_ok cx (post_value_type cenv e) tv (LocatedValue ann p) ee G tn s /\
  (cenv.ce_is_ctor /\ p.ptr_location = LocCode ==>
   !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
          eval_operand p.ptr_operand s = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
                       val_in_memory rt v (w2n w) mem)) ==>
  ?z G' tn' root w.
    buf.buf_operand = Var root /\ eval_operand (Var root) z = SOME w /\
    not_fresh_at su root /\ ptr_covers G' tn' root z n /\
    FLOOKUP z.vs_allocas sr.cs_next_id = SOME (w2n w,n) /\
    w2n w+n < dimword (:256) /\ w2n w+n <= z.vs_alloca_next /\
    s.vs_alloca_next <= z.vs_alloca_next /\ alloca_history func z /\
    ghost_sites_placed ctx G' z /\ ~z.vs_halted /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK z,G',tn') /\
      expr_post H ctx func cenv cx e es sa su s0 ee v arg z /\
      ghost_inv_at (DF H) lo d cenv cx ee G' tn' z) /\
    z.vs_current_bb = su.cs_current_bb /\ z.vs_inst_idx = LENGTH su.cs_current_insts /\
    expr_store_bound cx (post_value_type cenv e) v arg z /\
    ptr_val_ok cx (post_value_type cenv e) v arg G' tn' z /\
    ptr_buf_ok cenv e arg G' z /\
    vv_own cenv cx (post_value_type cenv e) sc su ee (Value v)
      (LocatedValue (post_value_type cenv e) (mk_ptr arg LocMemory)) z /\
    wb_frame cenv ee ee sr s z /\ ghost_kept_at lo cenv ee sr G tn s G' tn' /\
    ctor_immutable_kept lo [] cenv cx s tn z tn' /\
    (!x. not_fresh_at sr x ==> lookup_var x z = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    sr.cs_next_id < sc.cs_next_id /\ (!x. arg = Var x ==> not_fresh_at su x) /\
    z.vs_accounts = s.vs_accounts /\ z.vs_transient = s.vs_transient /\
    z.vs_call_ctx = s.vs_call_ctx /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    (!off len. off+len <= lo ==>
      mem_bytes_at off len z.vs_memory = mem_bytes_at off len s.vs_memory) /\
    (!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `hz = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 hz ee.storage_trace` by
    fs[Abbr `hz`,storage_trace_domain_def] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     stmt_state_rel H ctx func cenv cx ee s /\ storage_well_formed_on cx ee (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn s` by fs[vv_post_def] >>
  `ci_mono sa sr` by metis_tac[ci_mono_trans] >>
  `local_ptrs_reserved cenv sv /\ local_ptrs_reserved cenv sr` by
    metis_tac[local_ptrs_reserved_next_var,ci_mono_def] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sr x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sr x)` by
    metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  mp_tac (Q.INST [`a` |-> `sr`, `b` |-> `sc`, `es` |-> `ee`]
    (SPEC_ALL bodyFullAllocaFreshTheory.alloc_buffer_full_path)) >>
  (impl_tac >- (simp[] >> qexists_tac `hz` >> simp[])) >>
  disch_then (qx_choosel_then [`root`,`w`,`u`,`Ga`,`ta`,`inst`] strip_assume_tac) >>
  `ci_mono sr sc /\ ci_mono sc su` by
    metis_tac[ci_mono_compile_alloc_buffer,ci_mono_unwrap_value,pairTheory.SND] >>
  `ci_mono sv sc` by metis_tac[ci_mono_trans] >>
  `!x. vv_operand (LocatedValue ann p) = Var x ==> not_fresh_at sv x` by
    metis_tac[cj 1 exprOperandVarTheory.compiler_compile_var] >>
  `!x. arg = Var x ==> not_fresh_at su x` by
    (drule_at (Pos hd) exprOperandVarTheory.compiler_unwrap_value_var >>
     fs[contextTheory.vv_operand_def] >>
     metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh]) >>
  drule_all exprOperandRefsTheory.compiler_compile_refs_not_fresh >> strip_tac >>
  qpat_assum `ghost_kept_at lo cenv ee sr G tn s Ga ta`
    (strip_assume_tac o REWRITE_RULE [ghost_kept_at_def]) >>
  `!x. not_fresh_at sr x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP Ga x = FLOOKUP G x /\ op_taint ta (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     qpat_assum `!op. _ ==> eval_operand op u = _ /\ _`
       (qspec_then `Var x` mp_tac) >> simp[venomStateTheory.eval_operand_def]) >>
  `!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
     FLOOKUP u.vs_allocas aid = SOME entry` by fs[wb_frame_def] >>
  suspend "at_alloc"
QED

Resume append_alloc_read_nonmemory[at_alloc]:
  SUBGOAL_THEN
    ``!H. valid_horizon cx st0 H ee.storage_trace ==>
        vv_post H ctx func cenv cx e es sa sv s0 ee tv (LocatedValue ann p) u /\
        ptr_vv_ok cx (post_value_type cenv e) tv (LocatedValue ann p) ee Ga ta u /\
        (cenv.ce_is_ctor /\ p.ptr_location = LocCode ==>
         !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                eval_operand p.ptr_operand u = SOME w ==>
                w2n w + type_memory_size rt <= lo /\
                (!mem. mem_agree_outside ta.t_mem u.vs_memory mem ==>
                       val_in_memory rt v (w2n w) mem))``
    ASSUME_TAC
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >>
      mp_tac (Q.INST [`sm` |-> `sv`, `sc` |-> `sr`, `z` |-> `u`, `G'` |-> `Ga`,
        `tn'` |-> `ta`, `ty` |-> `ann`, `vv` |-> `LocatedValue ann p`]
        (INST_TYPE [alpha |-> ``:256``] (SPEC_ALL bodyFullUnwrapTheory.vv_nonmemory_read_frame))) >>
      simp[contextTheory.vv_operand_def,contextTheory.vv_location_def,wb_frame_def] >>
      rpt conj_tac >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
  `ghost_kept_at lo cenv es sa Ga ta s0 Ga ta` by simp[wordArgsPtrTheory.ghost_kept_at_refl] >>
  mp_tac (Q.INST [`vv` |-> `LocatedValue ann p`,`ty` |-> `elem`,
    `sm` |-> `sv`,`sb` |-> `sc`,`sc` |-> `su`,`op` |-> `arg`,
    `s` |-> `u`,`G` |-> `Ga`,`tn` |-> `ta`,`Gi` |-> `Ga`,`ti` |-> `ta`]
    (SPEC_ALL bodyFullUnwrapTheory.unwrap_value_origin_ptr_lo_frame)) >>
  suspend "read_input"
QED

Resume append_alloc_read_nonmemory[read_input]:
  (impl_tac >-
    (simp[contextTheory.vv_location_def,contextTheory.vv_operand_def,
          exprSimMemDefsTheory.vv_store_bound_nonmem,ci_mono_def] >>
     rpt conj_tac >> rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >>
     fs[ci_mono_def,contextTheory.vv_operand_def] >> metis_tac[])) >>
  disch_then (qx_choosel_then [`v'`,`z`,`G'`,`tn'`] strip_assume_tac) >>
  `v' = v` by
    (qpat_assum `read_result cx tv ee = (INL v',ee)` mp_tac >>
     qpat_assum `read_result cx tv ee = (INL v,ee)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  qpat_x_assum `v' = v` SUBST_ALL_TAC >>
  `vv_post hz ctx func cenv cx e es sa sv s0 ee tv (LocatedValue ann p) s` by
    (qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ s /\ _`
       (qspec_then `hz` (drule_then (ACCEPT_TAC o CONJUNCT1)))) >>
  `p.ptr_location = LocStorage \/ p.ptr_location = LocTransient \/
   p.ptr_location = LocCode` by
    (`p.ptr_location <> LocCalldata` by metis_tac[exprSimUnwrapTheory.vv_post_calldata] >>
     qspec_then `p.ptr_location` mp_tac compileEnvTheory.data_location_nchotomy >>
     simp[]) >>
  `~is_word_type ann` by
    (qpat_assum `vv_post hz ctx func cenv cx e es sa sv s0 ee tv (LocatedValue ann p) s`
       (mp_tac o cj 3 o REWRITE_RULE [vv_post_def]) >>
     simp[vv_holds_def] >> metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
  `vv_own cenv cx (post_value_type cenv e) sc su ee (Value v)
     (LocatedValue (post_value_type cenv e) (mk_ptr arg LocMemory)) z` by
    (qpat_assum `!ann p. _ ==> vv_own _ _ _ _ _ _ _ _ _`
       (qspecl_then [`ann`,`p`] mp_tac) >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK z,G',tn') /\
      expr_post H ctx func cenv cx e es sa su s0 ee v arg z /\
      ghost_inv_at (DF H) lo d cenv cx ee G' tn' z` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F _ (u,Ga,ta) _ _ /\ _` (drule_then strip_assume_tac) >>
     simp[] >>
     qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) _ _`
       (qspec_then `DF H` (mp_tac o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_append)) >>
     disch_then (qspecl_then [`u`,`Ga`,`ta`,`[]`,`OK z`,`G'`,`tn'`] mp_tac) >>
     simp[]) >>
  `~z.vs_halted` by
    (qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> gas_origin_ptr_path F _ (u,Ga,ta) _ _ /\ _`
       (qspec_then `hz` (drule_then
          (ACCEPT_TAC o MATCH_MP fragGasSeqPtrTheory.gas_path_ptr_ok_not_halted o
           CONJUNCT2 o MATCH_MP fragGasOriginPtrTheory.gas_origin_ptr_path_projections o
           CONJUNCT1)))) >>
  suspend "frame"
QED

Resume append_alloc_read_nonmemory[frame]:
  markerLib.RESUME_TAC >>
  `stmt_state_rel hz ctx func cenv cx ee s` by
    (qpat_assum `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel _ _ _ _ _ _ s /\ _`
       (qspec_then `hz` (drule_then (ACCEPT_TAC o CONJUNCT1)))) >>
  `wb_frame cenv ee ee sr s z` by
    (match_mp_tac (Q.INST [`H` |-> `hz`, `es1` |-> `ee`, `s1` |-> `sc`,
       `t` |-> `u`, `u` |-> `z`]
       (SPEC_ALL (horizonTypeLib.at_horizon_named "H" exprSimWordArgsTheory.wb_frame_trans))) >>
     fs[ci_mono_def]) >>
  `ghost_kept_at lo cenv ee sr G tn s G' tn'` by
    (match_mp_tac (Q.INST [`H` |-> `hz`, `es1` |-> `ee`, `es'` |-> `ee`,
       `s1` |-> `u`, `sm` |-> `sc`, `G1` |-> `Ga`, `tn1` |-> `ta`]
       (SPEC_ALL (horizonTypeLib.at_horizon_named "H" wordArgsPtrTheory.ghost_kept_at_wb_trans))) >>
     fs[ci_mono_def]) >>
  `ctor_immutable_kept lo [] cenv cx s tn z tn'` by
    (irule ctor_immutable_kept_from_frame >> simp[] >>
     rpt strip_tac >> res_tac >> simp[]) >>
  `lookup_var root z = lookup_var root u /\ FLOOKUP G' root = FLOOKUP Ga root /\
   op_taint tn' (Var root) = op_taint ta (Var root)` by
    (qpat_assum `!x. not_fresh_at sc x ==> lookup_var x z = _ /\ _`
       (qspec_then `root` (drule_then ACCEPT_TAC))) >>
  `ptr_covers G' tn' root z n` by
    (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qexistsl_tac [`Ga`,`u`,`ta`] >> simp[]) >>
  `eval_operand (Var root) z = SOME w` by
    fs[venomStateTheory.eval_operand_def] >>
  `not_fresh_at su root` by metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
  `FLOOKUP z.vs_allocas sr.cs_next_id = SOME (w2n w,n)` by
    (qpat_assum `wb_frame cenv ee ee sc u z`
       (irule o cj 2 o REWRITE_RULE [wb_frame_def]) >> first_assum ACCEPT_TAC) >>
  `s.vs_alloca_next <= z.vs_alloca_next /\ w2n w+n <= z.vs_alloca_next` by
    metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  `ghost_sites_placed ctx G' z` by
    (qpat_assum `ghost_sites_placed ctx Ga u ==> ghost_sites_placed ctx G' z` irule >>
     qpat_assum `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Ga u` irule >>
     first_assum ACCEPT_TAC) >>
  `ptr_buf_ok cenv e arg G' z` by
    (qpat_assum `~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e arg G' z`
       (drule_then ACCEPT_TAC)) >>
  `!x. not_fresh_at sr x ==> lookup_var x z = lookup_var x s /\
   FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)` by
    (gen_tac >> strip_tac >>
      `not_fresh_at sc x` by metis_tac[exprOperandVarTheory.compiler_ci_mono_not_fresh] >>
      qpat_assum `!x. not_fresh_at sc x ==> lookup_var x z = _ /\ _`
        (qspec_then `x` (drule_then strip_assume_tac)) >>
      qpat_assum `!x. not_fresh_at sr x ==> lookup_var x u = _ /\ _`
        (qspec_then `x` (drule_then strip_assume_tac)) >>
      asm_rewrite_tac[]) >>
  `z.vs_accounts = s.vs_accounts /\ z.vs_transient = s.vs_transient /\
   z.vs_call_ctx = s.vs_call_ctx /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans` by
    (qpat_assum `~is_word_type (post_value_type cenv e) ==> z.vs_accounts = _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `!off len. off+len <= lo ==>
     mem_bytes_at off len z.vs_memory = mem_bytes_at off len s.vs_memory` by simp[] >>
  `!i. i < lo /\ i IN tn'.t_mem ==> i IN tn.t_mem` by
    (rpt strip_tac >>
     `i IN ta.t_mem` by (first_x_assum irule >> simp[]) >>
     qpat_assum `!j. j < lo ==> mem_bytes_at j 1 u.vs_memory = _ /\ _`
        (qspec_then `i` (drule_then strip_assume_tac)) >> simp[]) >>
  qexistsl_tac [`z`,`G'`,`tn'`,`root`,`w`] >>
  asm_rewrite_tac[] >> rpt conj_tac >> rpt strip_tac >>
  first_assum ACCEPT_TAC
QED

Finalise append_alloc_read_nonmemory
