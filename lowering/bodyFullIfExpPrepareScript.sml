(* Uniform IfExp VV preparation, independent of the VV-to-expression conversion. *)
Theory bodyFullIfExpPrepare
Ancestors
  valueInfMemory[qualified]
  vyperTyping[qualified] valueEncodingDefs[qualified]
  bodyFullIfExpWiden bodyFullIfExpWidenCall
  bodyFullIfExpFinish bodyFullIfExpShadow bodyFullAllocGeneric typedCopyOriginPtr
  bodyFullUnwrap bodyFullPreds bodyFullIfExpReach bodyFullHashKeccakFixed
  bodySimFull gasOutcomeFullCompose gasOutcomeFull gasOutcomeFullGuarded gasShadowCompile
  fragGasPathFrameMem
  bodyIfExpConditionalMods bodyIfExpSuffixMods bodyAugGuardedPrefixMods
  gasOutcomeFullBindMods gasExemptCertMods
  gasShadowCompileHelpers gasShadowCompileStmtHelpers
  exprSimMemorySource exprSimIfExp exprSimDefs exprSimVVFrame
  exprSimCalldataSlice exprSimIfExpWidenedAdapter
  exprSimMemDefs bodyPtrDefs loweringPosts exprLowering exprLoweringProps
  typedCopyDomain vyperTypeSystem vyperTypeInvariants compileEnv context vyperAST
  vyperInterpreter vyperState venomState valueCopyBytes
  memoryLocalRhsProps[qualified]
  exprSimHypsDefs[qualified] assignRelayoutLinkedTyping[qualified] forArrayIteratorSource[qualified] bodyFullBopRestWordSource[qualified]

val _ = Parse.hide "body";


(* An owned physical value never needs the local-place alternative. *)
Theorem ifexp_nocopy_physical_owned_vv[local]:
  ~is_word_type src /\ ~is_word_type dst /\
  evaluate_type (get_tenv cx) src = SOME sv /\
  evaluate_type (get_tenv cx) dst = SOME dv /\ val_wf dv v /\
  val_footprint sv v = val_footprint dv v /\
  expr_val_own ce cx src sa sb ee v op s /\
  read_result cx tv ee = (INL v,ee) ==>
  vv_at ce cx dst sa sb ee tv (LocatedValue dst (mk_ptr op LocMemory)) s /\
  vv_own ce cx dst sa sb ee tv (LocatedValue dst (mk_ptr op LocMemory)) s
Proof
  simp[vv_at_def, vv_own_def, mk_ptr_def, expr_val_own_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `sv` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem ifexp_nocopy_physical_post[local]:
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes ce ty = type_memory_size tv) /\
  same_memory_layout ce (post_value_type ce e) (expr_type e) /\
  arg_type_fits (post_value_type ce e) (expr_type e) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME sv /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME dv /\
  ~is_word_type (expr_type e) /\ value_has_type dv v /\
  (~expr_has_effect (IfExp (expr_type e) c a b) ==> ~expr_has_effect e) /\
  expr_post H ctx func ce cx e es sa sb s0 ee v op s ==>
  expr_post H ctx func ce cx (IfExp (expr_type e) c a b) es sa sb s0 ee v op s
Proof
  strip_tac >> Cases_on `post_value_type ce e = expr_type e`
  >- (gvs[expr_post_def, expr_type_def] >> metis_tac[]) >>
  qpat_assum `expr_post H _ _ _ _ e _ _ _ _ _ _ _ _`
    (strip_assume_tac o PURE_REWRITE_RULE[expr_post_def]) >>
  `expr_val_rel cx (expr_type e) v op s` by
    (irule exprSimLayoutTransportTheory.expr_val_rel_layout_transport >>
     goal_assum (drule_at Any) >> metis_tac[]) >>
  `?off mem. val_in_memory dv v off mem` by
    (fs[expr_val_rel_def] >> metis_tac[]) >>
  `expr_val_at ce cx (expr_type e) sa sb ee v op s` by
    (irule exprSimLayoutTransportTheory.expr_val_at_layout_transport >>
     goal_assum (drule_at Any) >> metis_tac[]) >>
  gvs[expr_post_def, expr_type_def] >> metis_tac[]
QED

Theorem ifexp_nocopy_physical_endpoint_vv[local]:
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes ce ty = type_memory_size tv) /\
  same_memory_layout ce (post_value_type ce e) (expr_type e) /\
  arg_type_fits (post_value_type ce e) (expr_type e) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME sv /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME dv /\
  ~is_word_type (expr_type e) /\ value_has_type dv v /\
  post_value_type ce e <> expr_type e /\
  expr_post H ctx fn ce cx e es sa sb s0 ee v op s /\
  read_result cx raw ee = (INL v,ee) ==>
  vv_at ce cx (expr_type e) sa sb ee raw
    (LocatedValue (expr_type e) (mk_ptr op LocMemory)) s /\
  vv_own ce cx (expr_type e) sa sb ee raw
    (LocatedValue (expr_type e) (mk_ptr op LocMemory)) s
Proof
  strip_tac >> irule ifexp_nocopy_physical_owned_vv >>
  simp[] >> qexistsl_tac [`post_value_type ce e`, `sv`] >>
  simp[] >> rpt conj_tac
  >- metis_tac[exprSimLayoutTransportTheory.compatible_word_type]
  >- (fs[same_memory_layout_def] >>
      metis_tac[exprSimLayoutTransportTheory.compatible_footprint])
  >- (`expr_val_rel cx (expr_type e) v op s` by
        (irule exprSimLayoutTransportTheory.expr_val_rel_layout_transport >>
         fs[expr_post_def] >> goal_assum (drule_at Any) >> metis_tac[]) >>
      fs[expr_val_rel_def] >> metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf])
  >> fs[expr_post_def]
QED

Theorem ifexp_nocopy_physical_store_size[local]:
  ~is_bytestring_type ty /\ evaluate_type tenv ty = SOME tv ==>
  val_store_size tv v = type_memory_size tv
Proof
  rpt strip_tac >> Cases_on `v` >> simp[exprSimPropsTheory.val_store_size_def] >>
  Cases_on `tv` >> simp[] >>
  rename1 `BaseTV b` >> Cases_on `b` >> simp[] >>
  TRY (rename1 `BytesT bd` >> Cases_on `bd` >> simp[]) >>
  Cases_on `ty` >>
  gvs[vyperValueTheory.evaluate_type_def, AllCaseEqs(), is_bytestring_type_def]
QED

Theorem ifexp_nocopy_physical_buffer[local]:
  same_memory_layout ce (lowered_value_type ce e) t /\
  ptr_buf_ok ce e op G s ==>
  !e'. lowered_value_type ce e' = t ==> ptr_buf_ok ce e' op G s
Proof
  simp[same_memory_layout_def, ptr_buf_ok_def] >> metis_tac[]
QED

Theorem ifexp_nocopy_physical_bound[local]:
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes ce ty = type_memory_size tv) /\
  same_memory_layout ce src dst /\
  evaluate_type (get_tenv cx) dst = SOME dv /\ type_memory_size dv < 2 ** 64 ==>
  !sv. evaluate_type (get_tenv cx) src = SOME sv ==>
    type_memory_bytes ce src = type_memory_size sv /\ type_memory_size sv < 2 ** 64
Proof
  simp[same_memory_layout_def] >> metis_tac[]
QED

Theorem ifexp_nocopy_physical_ptr[local]:
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes ce ty = type_memory_size tv) /\
  same_memory_layout ce src dst /\ arg_type_fits src dst /\
  evaluate_type (get_tenv cx) src = SOME sv /\
  evaluate_type (get_tenv cx) dst = SOME dv /\
  ~is_word_type dst /\ ~is_bytestring_type src /\ ~is_bytestring_type dst /\
  ptr_val_ok cx src v op G tn s ==>
  ptr_val_ok cx dst v op G tn s
Proof
  strip_tac >>
  `~is_word_type src` by
    metis_tac[exprSimLayoutTransportTheory.compatible_word_type] >>
  `type_memory_size sv = type_memory_size dv` by
    (fs[same_memory_layout_def] >> metis_tac[]) >>
  `val_footprint sv v = val_footprint dv v` by
    metis_tac[exprSimLayoutTransportTheory.compatible_footprint] >>
  `val_store_size sv v = val_store_size dv v` by
    metis_tac[ifexp_nocopy_physical_store_size] >>
  `!b mem. val_in_memory sv v b mem <=> val_in_memory dv v b mem` by
    (drule exprSimLayoutTransportTheory.compatible_layout_memory >>
     strip_tac >> first_x_assum irule >>
     qexistsl_tac [`dst`, `src`] >> fs[same_memory_layout_def]) >>
  gvs[ptr_val_ok_def, ptr_mem_ok_def] >> metis_tac[]
QED

(* Retyping keeps the one physical unwrap endpoint outside the horizon guard. *)
Theorem ifexp_nocopy_physical_family[local]:
  expr_type e = t /\ post_value_type ce e <> t /\
  post_value_type ce e = lowered_value_type ce e /\
  same_memory_layout ce (lowered_value_type ce e) t /\
  type_widens_to (get_tenv cx) (lowered_value_type ce e) t /\
  (!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
    type_memory_bytes ce ty = type_memory_size tv) /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME sv /\
  evaluate_type (get_tenv cx) t = SOME dv /\
  value_has_type dv v /\ ~is_word_type t /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  read_result cx raw ee = (INL v,ee) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK z,Gz,tf) /\
    expr_post H ctx func ce cx e es sa sb u ee v op z /\
    ghost_inv_at (DF H) lo d ce cx ee Gz tf z) /\
  expr_store_bound cx (post_value_type ce e) v op z /\
  ptr_val_ok cx (post_value_type ce e) v op Gz tf z /\
  ptr_buf_ok ce e op Gz z /\
  (!rt w. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME rt /\
    eval_operand op z = SOME w ==>
    type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next) ==>
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK z,Gz,tf) /\
    expr_post H ctx func ce cx (IfExp t c a b) es sa sb u ee v op z /\
    ghost_inv_at (DF H) lo d ce cx ee Gz tf z) /\
  vv_at ce cx t sa sb ee raw (LocatedValue t (mk_ptr op LocMemory)) z /\
  vv_own ce cx t sa sb ee raw (LocatedValue t (mk_ptr op LocMemory)) z /\
  expr_store_bound cx t v op z /\
  ptr_val_ok cx t v op Gz tf z /\
  (!e'. lowered_value_type ce e' = t ==> ptr_buf_ok ce e' op Gz z) /\
  (!rt w. evaluate_type (get_tenv cx) t = SOME rt /\
    eval_operand op z = SOME w ==>
    type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z.vs_alloca_next)
Proof
  strip_tac >>
  `arg_type_fits (post_value_type ce e) t` by
    fs[type_widens_to_def] >>
  `~is_word_type (post_value_type ce e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  `~is_bytestring_type t` by metis_tac[post_value_type_bytestring] >>
  `~is_bytestring_type (post_value_type ce e)` by
    metis_tac[typedMemoryCopyTheory.type_widens_from_bytestring] >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `type_memory_size sv = type_memory_size dv` by
    (fs[same_memory_layout_def] >> metis_tac[]) >>
  `val_store_size sv v = val_store_size dv v` by
    metis_tac[ifexp_nocopy_physical_store_size] >>
  `expr_store_bound cx t v op z` by
    (qpat_x_assum `expr_store_bound cx (post_value_type ce e) v op z` mp_tac >>
     simp[expr_store_bound_def] >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `vv_at ce cx t sa sb ee raw (LocatedValue t (mk_ptr op LocMemory)) z /\
   vv_own ce cx t sa sb ee raw (LocatedValue t (mk_ptr op LocMemory)) z` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_assum `expr_type e = t` (fn th => rewrite_tac[GSYM th]) >>
     irule (INST_TYPE [``:'a`` |-> ``:256``] ifexp_nocopy_physical_endpoint_vv) >>
     goal_assum (drule_at Any) >> gvs[] >>
     qexistsl [`storage_trace_horizon ee.storage_trace`,`ctx`,`es`,`func`,`u`] >>
     metis_tac[]) >>
  qpat_x_assum `expr_type e = t` (SUBST_ALL_TAC o SYM) >>
  rpt conj_tac
  >- (rpt strip_tac >> res_tac >> simp[] >>
      irule ifexp_nocopy_physical_post >> goal_assum (drule_at Any) >> simp[] >>
      metis_tac[])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (irule ifexp_nocopy_physical_ptr >>
      goal_assum (drule_at Any) >> simp[] >> metis_tac[])
  >- (rpt strip_tac >> drule_all ifexp_nocopy_physical_buffer >> simp[])
  >> fs[same_memory_layout_def] >> metis_tac[]
QED

Theorem ifexp_unwrap_place_ptr_frame[local]:
  vv_holds ce cx sty (PlaceR (MemoryPlace id path)) vv ee s /\
  vv_at ce cx sty sa sm ee (PlaceR (MemoryPlace id path)) vv s /\
  vv_place_ptr ce cx ee s (PlaceR (MemoryPlace id path)) vv /\
  ~is_word_type sty /\ unwrap_value ce vv sm = (op,sb) /\
  local_ptrs_reserved ce sm /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  u.vs_labels = s.vs_labels /\
  (!x. not_fresh_at sm x ==> lookup_var x u = lookup_var x s) ==>
  vv_place_ptr ce cx ee u (PlaceR (MemoryPlace id path))
    (LocatedValue t (mk_ptr op LocMemory))
Proof
  strip_tac >> Cases_on `vv` >> fs[vv_at_def] >>
  rename1 `LocatedValue vt p` >>
  `p.ptr_location = LocMemory` by metis_tac[] >>
  `~is_word_type vt` by
    (fs[vv_holds_def] >> metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
  gvs[unwrap_value_def, comp_return_def] >>
  `eval_operand p.ptr_operand u = eval_operand p.ptr_operand s` by
    (Cases_on `p.ptr_operand` >> fs[vv_operand_def, eval_operand_def]) >>
  `!id q sz w. FLOOKUP ce.ce_vars id = SOME (PtrVar (Var q) sz) /\
    lookup_var q s = SOME w ==> lookup_var q u = SOME w` by
    (fs[loweringStateRelDefsTheory.local_ptrs_reserved_def] >> metis_tac[]) >>
  `vv_place_ptr ce cx ee u (PlaceR (MemoryPlace id path)) (LocatedValue vt p)` by
    (irule vv_place_ptr_vars_frame >> qexists_tac `s` >> simp[vv_operand_def] >>
     first_assum ACCEPT_TAC) >>
  irule ifexp_place_ptr_mem_ptr >> simp[] >> qexists_tac `vt` >> simp[]
QED

(* Uniform selected-arm conversion; the endpoint is shared by all horizons. *)
Theorem ifexp_conditional_value_eq[local]:
  read_result cx raw ee = (INL v,ee) /\
  conditional_result cx raw ee = (INL (Value v'),ee) ==> v' = v
Proof
  strip_tac >>
  `(do r <- conditional_result cx raw; read_result cx r od) ee = (INL v',ee)` by
    simp[vyperStateTheory.bind_def, read_result_def, vyperStateTheory.return_def] >>
  drule exprSimIfExpTheory.conditional_read_cases >> strip_tac >> gvs[]
QED

Theorem ifexp_vv_own_conditional_value[local]:
  vv_own ce cx t sa sb ee raw vv z /\
  read_result cx raw ee = (INL v,ee) /\
  conditional_result cx raw ee = (INL (Value v'),ee) ==>
  vv_own ce cx t sa sb ee (Value v') vv z
Proof
  strip_tac >> `v' = v` by metis_tac[ifexp_conditional_value_eq] >>
  Cases_on `vv` >> fs[vv_own_def, read_result_def, vyperStateTheory.return_def] >>
  rpt strip_tac >> first_x_assum drule_all >> metis_tac[]
QED

Theorem ifexp_unwrap_identity_owned[local]:
  ~is_word_type t /\ ~is_bytestring_type t /\
  vv_holds ce cx t (Value v) vv ee z /\
  vv_own ce cx t sa sm ee (Value v) vv z /\
  (vv_location vv = NONE \/ vv_location vv = SOME LocMemory) /\
  unwrap_value ce vv sm = (op,sb) /\
  local_ptrs_reserved ce sm /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!x. not_fresh_at sm x ==> lookup_var x z' = lookup_var x z) /\
  z'.vs_labels = z.vs_labels /\
  wb_frame ce ee ee sm z z' ==>
  vv_own ce cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) z'
Proof
  strip_tac >>
  `!n b sz. local_region ce ee.scopes z' n b sz <=>
            local_region ce ee.scopes z n b sz` by
    (rpt gen_tac >> irule exprSimCopyTheory.copy_buffer_local_region_frame >>
     qexists `sm` >> simp[]) >>
  `eval_operand (vv_operand vv) z' = eval_operand (vv_operand vv) z` by
    (Cases_on `vv_operand vv` >> simp[eval_operand_def] >> metis_tac[]) >>
  `vv_own ce cx t sa sm ee (Value v) vv z'` by
    (irule exprSimVVFrameTheory.vv_own_alloc_mono_frame >>
     qpat_assum `vv_own ce cx t sa sm ee (Value v) vv z` (irule_at Any) >>
     simp[] >> fs[wb_frame_def]) >>
  Cases_on `vv` >> gvs[vv_location_def]
  >- (gvs[unwrap_value_def, comp_return_def] >>
      fs[vv_own_def, expr_val_own_def, read_result_def, vyperStateTheory.return_def, mk_ptr_def] >>
      metis_tac[]) >>
  `t' = t` by (fs[vv_holds_def] >> metis_tac[]) >>
  gvs[unwrap_value_def, comp_return_def] >> fs[vv_own_def, mk_ptr_def] >> metis_tac[]
QED

Theorem ifexp_unwrap_identity_detached[local]:
  ~is_word_type ann /\
  vv_detached_local ce cx t ee v (LocatedValue ann p) z /\
  unwrap_value ce (LocatedValue ann p) sm = (op,sb) /\
  local_ptrs_reserved ce sm /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (!x. not_fresh_at sm x ==> lookup_var x z' = lookup_var x z) /\
  z'.vs_labels = z.vs_labels /\
  wb_frame ce ee ee sm z z' ==>
  vv_detached_local ce cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z'
Proof
  strip_tac >>
  `p.ptr_location = LocMemory` by fs[vv_detached_local_def] >>
  gvs[unwrap_value_def, comp_return_def] >>
  fs[wb_frame_def] >>
  irule vv_detached_local_frame >>
  qpat_assum `vv_detached_local _ _ _ _ _ _ z` (irule_at Any) >>
  simp[mk_ptr_def] >> conj_tac
  >- (rpt strip_tac >>
      `local_region ce ee.scopes z' id b sz <=> local_region ce ee.scopes z id b sz` by
        (irule exprSimCopyTheory.copy_buffer_local_region_frame >>
         qexists_tac `sb` >> simp[]) >> simp[]) >>
  Cases_on `p.ptr_operand` >> fs[eval_operand_def] >> metis_tac[]
QED

Theorem ifexp_unwrap_identity_widened[local]:
  ~is_word_type ann /\
  vv_widened_local ce cx e t ee v (LocatedValue ann p) z /\
  unwrap_value ce (LocatedValue ann p) sm = (op,sb) /\
  local_ptrs_reserved ce sm /\
  (!x. p.ptr_operand = Var x ==> not_fresh_at sm x) /\
  (!x. not_fresh_at sm x ==> lookup_var x z' = lookup_var x z) /\
  z'.vs_labels = z.vs_labels /\
  wb_frame ce ee ee sm z z' ==>
  vv_widened_local ce cx e t ee v (LocatedValue t (mk_ptr op LocMemory)) z'
Proof
  strip_tac >>
  `p.ptr_location = LocMemory` by fs[vv_widened_local_def] >>
  gvs[unwrap_value_def, comp_return_def] >>
  fs[wb_frame_def] >>
  irule vv_widened_local_frame >>
  qpat_assum `vv_widened_local _ _ _ _ _ _ _ z` (irule_at Any) >>
  simp[mk_ptr_def] >> conj_tac
  >- (rpt strip_tac >>
      `local_region ce ee.scopes z' id b sz <=> local_region ce ee.scopes z id b sz` by
        (irule exprSimCopyTheory.copy_buffer_local_region_frame >>
         qexists_tac `sb` >> simp[]) >> simp[]) >>
  Cases_on `p.ptr_operand` >> fs[eval_operand_def] >> metis_tac[]
QED

Theorem typed_aggregate_memory_conditional[local]:
  evaluate_type tenv ty = SOME tv /\
  ~is_word_type ty /\ ~is_bytestring_type ty /\ ty <> NoneT /\
  ~is_inf_bytestring_type ty /\
  runtime_place_typed cx st (MemoryPlace id path) tv ==>
  conditional_result cx (PlaceR (MemoryPlace id path)) st =
    (INL (PlaceR (MemoryPlace id path)),st)
Proof
  strip_tac >>
  `place_type_value cx (MemoryPlace id path) st = (INL tv,st)` by
    fs[runtime_place_typed_def] >>
  simp[conditional_result_def, vyperStateTheory.bind_def, vyperStateTheory.return_def] >>
  Cases_on `ty` >>
  gvs[is_word_type_def, is_bytestring_type_def, vyperValueTheory.evaluate_type_def, vyperStateTheory.return_def, AllCaseEqs()] >>
  rename1 `BaseT bt` >> Cases_on `bt` >>
  gvs[is_word_type_def, is_bytestring_type_def, vyperValueTheory.evaluate_type_def, vyperStateTheory.return_def, AllCaseEqs()] >>
  rename1 `BytesT bd` >> Cases_on `bd` >>
  gvs[is_word_type_def, is_bytestring_type_def, vyperValueTheory.evaluate_type_def, vyperStateTheory.return_def, AllCaseEqs()]
QED

val ifexp_unwrap_pre_tac =
  `unwrap_value cenv vv sm = (op,sb)` by
    (qpat_x_assum `compile_ifexp_arm _ _ _ _ _ = _` mp_tac >>
     simp[compile_ifexp_arm_def]) >>
  `local_ptrs_reserved cenv sm` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
     qexists `sa` >> simp[]) >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    metis_tac[cj 1 exprOperandVarTheory.compiler_compile_var];

fun ifexp_post_layout_tac bounds =
  `!rt. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
     ~is_word_type (post_value_type cenv e) ==>
     type_memory_bytes cenv (post_value_type cenv e) = type_memory_size rt /\
     type_memory_size rt < 2 ** 64` by bounds;

Theorem ifexp_selected_arm_step_full_kept:
  compile_expr cenv ty e sa = (vv,sm) /\
  (is_word_type (post_value_type cenv e) ==> is_word_type (expr_type e)) /\
  compile_ifexp_arm cenv t (lowered_value_type cenv e) vv sm = (op,sb) /\
  (post_value_type cenv e = t /\
   (is_word_type t \/
    expr_type e = t /\ same_memory_layout cenv (lowered_value_type cenv e) t /\
    (?rtp. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rtp)) \/
   ~is_word_type t /\ ~is_bytestring_type t /\
   ~same_memory_layout cenv (lowered_value_type cenv e) t /\
   post_value_type cenv e = lowered_value_type cenv e /\
   type_widens_to (get_tenv cx) (lowered_value_type cenv e) t /\
   (?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv) \/
   expr_type e <> t /\ ~is_word_type t /\ ~is_bytestring_type t /\
   same_memory_layout cenv (lowered_value_type cenv e) t /\
   post_value_type cenv e = lowered_value_type cenv e /\
   type_widens_to (get_tenv cx) (lowered_value_type cenv e) t /\
   (?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv) \/
   expr_type e = t /\ ~is_word_type t /\ post_value_type cenv e <> t /\
   post_value_type cenv e = lowered_value_type cenv e /\
   same_memory_layout cenv (lowered_value_type cenv e) t /\
   type_widens_to (get_tenv cx) (lowered_value_type cenv e) t /\
   (?stv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME stv) \/
   ~is_word_type t /\ is_bytestring_type t /\ is_bytestring_type (lowered_value_type cenv e) /\
   arg_type_fits (lowered_value_type cenv e) t /\ is_bytestring_type (post_value_type cenv e) /\
   arg_type_fits (post_value_type cenv e) t /\
   (?ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv) /\
   (~same_memory_layout cenv (lowered_value_type cenv e) t \/ expr_type e <> t)) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (e = a \/ e = b) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
     ALL_DISTINCT (MAP FST fields) /\
     EVERY (\(fname,fty,sz). !tv.
       evaluate_type (get_tenv cx) fty = SOME tv ==> sz = type_memory_size tv) fields) /\
  (!ty' tvt. evaluate_type (get_tenv cx) ty' = SOME tvt ==>
     type_memory_bytes cenv ty' = type_memory_size tvt) /\
  (!tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ ~is_word_type t ==>
     type_memory_size tvt < 2 ** 64) /\
  evaluate_type (get_tenv cx) t = SOME rty /\
  (!v. read_result cx tva ee = (INL v,ee) ==>
     value_has_type rty v /\
     !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
       value_has_type ptv v) /\
  MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
  (!id path. expr_type e = t /\ tva = PlaceR (MemoryPlace id path) ==>
    same_memory_layout cenv (lowered_value_type cenv e) t) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  eval_result_typed (env,cx,ee) tva (Type (expr_type e)) /\
  eval_expr cx e start = (INL tva,ee) /\
  (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
    cenv.ce_var_type id = SOME root_ty ==>
    evaluate_type (get_tenv cx) root_ty = SOME entry.type) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     vv_post H ctx func cenv cx e es1 sa sm u ee tva vv z /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn z) /\
  vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tva vv z /\
  z.vs_current_bb = sm.cs_current_bb /\
  z.vs_inst_idx = LENGTH sm.cs_current_insts /\ ~z.vs_halted /\
  alloca_history func z /\ u.vs_alloca_next <= z.vs_alloca_next /\
  (!v. tva = Value v /\ ~is_word_type (post_value_type cenv e) /\
    ~is_bytestring_type (post_value_type cenv e) ==>
    (vv_own cenv cx (post_value_type cenv e) sa sm ee tva vv z \/
     (~expr_writes_ok (\_. F) e /\
      post_value_type cenv e = expr_type e /\
      vv_detached_local cenv cx (post_value_type cenv e) ee v vv z) \/
     vv_widened_local cenv cx e (post_value_type cenv e) ee v vv z)) /\
  ptr_vv_ok cx (post_value_type cenv e) tva vv ee G tn z /\
  (!t' op0. vv = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
     ptr_buf_ok cenv e op0 G z) /\
  (!t' p. vv = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
     ptr_buf_ok cenv e p.ptr_operand G z) /\
  (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
   ?val. read_result cx tva ee = (INL val,ee) /\
         !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
                eval_operand (vv_operand vv) z = SOME w ==>
                w2n w + type_memory_size rt <= lo /\
                (!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
                       val_in_memory rt val (w2n w) mem)) /\
  ghost_kept_at lo cenv es1 sa G1 tn1 u G tn ==>
  ?v z' Gz tf.
    read_result cx tva ee = (INL v,ee) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H, lo, explicit, ctx, func, PG)
         (z, G, tn) [] (OK z', Gz, tf) /\
       expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z' /\
       ghost_inv_at (DF H) lo d cenv cx ee Gz tf z') /\
    (~is_word_type t ==>
     vv_at cenv cx t sa sb ee (if expr_type e = t then tva else Value v)
       (LocatedValue t (mk_ptr op LocMemory)) z') /\
    (~is_word_type t ==> !id path. expr_type e = t /\ tva = PlaceR (MemoryPlace id path) ==>
      vv_place_ptr cenv cx ee z' tva (LocatedValue t (mk_ptr op LocMemory))) /\
    (!ctv v. (if expr_type e = t then conditional_result cx
              else \r. bind (read_result cx r) (\v. return (Value v))) tva ee = (INL ctv,ee) /\
      ctv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
      (vv_own cenv cx t sa sb ee ctv (LocatedValue t (mk_ptr op LocMemory)) z' \/
       (~expr_writes_ok (\_. F) (IfExp t c a b) /\
        vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z') \/
       vv_widened_local cenv cx (IfExp t c a b) t ee v
          (LocatedValue t (mk_ptr op LocMemory)) z')) /\
    expr_store_bound cx t v op z' /\
    z'.vs_current_bb = sb.cs_current_bb /\
    z'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func z' /\ u.vs_alloca_next <= z'.vs_alloca_next /\
    ptr_val_ok cx t v op Gz tf z' /\
    (~is_word_type t ==>
     !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op Gz z') /\
    (~is_word_type t ==>
     !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
            eval_operand op z' = SOME w ==>
            type_memory_size rt = 0 \/
            w2n w + type_memory_size rt <= z'.vs_alloca_next) /\
    ghost_kept_at lo cenv es1 sa G1 tn1 u Gz tf /\
    ctor_immutable_kept lo [] cenv cx z tn z' tf
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `(post_value_type cenv e = t /\ _) \/ _`
    (REPEAT_TCL DISJ_CASES_THEN
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
  >>~- ([`arg_type_fits (post_value_type cenv e) t`],
    Cases_on `same_memory_layout cenv (lowered_value_type cenv e) t`
    >- suspend "bytes_nocopy" >>
    suspend "bytes")
  >>~- ([`post_value_type cenv e <> t`, `same_memory_layout cenv _ t`],
    suspend "physical")
  >>~- ([`expr_type e <> t`, `same_memory_layout cenv _ t`, `type_widens_to _ _ _`],
    suspend "widened_nocopy")
  >>~- ([`type_widens_to _ _ _`], suspend "widened") >>
  suspend "nocopy"
QED

val ifexp_unwrap_kept_tac =
  simp[NoAsms,ctor_immutable_kept_def] >> rpt gen_tac >> strip_tac >>
  conj_tac >-
    (qpat_assum `!off len. off + len <= lo ==> mem_bytes_at off len _ = _`
       irule >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  qpat_assum `!i. i < lo /\ i IN _.t_mem ==> i IN _.t_mem` irule >>
  conj_tac >- decide_tac >>
  first_assum ACCEPT_TAC;

Resume ifexp_selected_arm_step_full_kept[nocopy]:
  markerLib.RESUME_TAC >>
  `expr_type e = t` by
    (Cases_on `is_word_type t` >> metis_tac[post_value_type_word]) >>
  `is_word_type t \/ same_memory_layout cenv (lowered_value_type cenv e) t`
    by metis_tac[] >>
  `~is_word_type t ==>
     same_memory_layout cenv (lowered_value_type cenv e) t /\
     ?rtp. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rtp`
    by metis_tac[] >>
  ifexp_unwrap_pre_tac >>
  ifexp_post_layout_tac (metis_tac[]) >>
  `evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rty` by metis_tac[] >>
  `!v. read_result cx tva ee = (INL v,ee) ==> value_has_type rty v` by metis_tac[] >>
  `sm.cs_next_var <= sm.cs_next_var /\ sm.cs_next_id <= sm.cs_next_id` by simp[] >>
  drule_all unwrap_value_origin_ptr_lo_frame >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `ctor_immutable_kept lo [] cenv cx z tn z' tn'` by ifexp_unwrap_kept_tac >>
  `z'.vs_labels = z.vs_labels` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
     strip_tac >> drule fragGasOriginPtrTheory.gas_origin_ptr_path_projections >>
     strip_tac >> drule fragGasPathPtrTheory.gas_path_ptr_erase >>
     strip_tac >> drule gas_path_code_labels >> simp[]) >>
  `~is_word_type t ==> !id path. tva = PlaceR (MemoryPlace id path) ==>
    vv_place_ptr cenv cx ee z' tva (LocatedValue t (mk_ptr op LocMemory))` by
    (rpt strip_tac >> gvs[] >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     (impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
     simp[vv_post_def] >> strip_tac >>
     irule ifexp_unwrap_place_ptr_frame >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z'` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_x_assum `expr_post H ctx func cenv cx e es1 sa sb u ee v op z'` mp_tac >>
     qpat_assum `post_value_type cenv e = t` mp_tac >>
     qpat_assum `expr_type e = t` mp_tac >>
     qpat_assum `e = a \/ e = b` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[expr_post_def, post_value_type_def, expr_type_def, expr_has_effect_thm] >>
     metis_tac[]) >>
  qexistsl_tac [`v`,`z'`,`G'`,`tn'`] >> gns[] >> rpt strip_tac
  >>~- ([`vv_own _ _ _ _ _ _ _ _ _ \/ _ (* g *)`],
    (Cases_on `?id path. tva = PlaceR (MemoryPlace id path)`
         >- (disj1_tac >> `v' = v` by metis_tac[ifexp_conditional_value_eq] >>
             Cases_on `t = NoneT`
             >- (gvs[] >> qpat_assum `vv_at cenv cx NoneT sa sb ee _ _ z'` mp_tac >>
                 qpat_assum `read_result cx _ ee = (INL NoneV,ee)` mp_tac >>
                 POP_ASSUM_LIST (K all_tac) >>
                 simp[vv_own_def, vv_at_def, mk_ptr_def, read_result_def, vyperStateTheory.return_def,
                      vyperValueTheory.evaluate_type_def,
                      valueEncodingTheory.type_memory_size_def, val_footprint_def] >>
                 rpt strip_tac >> metis_tac[]) >>
             `?off. val_in_memory rty v off z'.vs_memory` by
               (qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
                 (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
                (impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
                simp[expr_post_def, post_value_type_def, expr_type_def, expr_val_rel_def] >>
                metis_tac[]) >>
             `~is_inf_bytestring_type t` by
               (qpat_assum `evaluate_type (get_tenv cx) t = SOME rty` mp_tac >>
                qpat_assum `value_has_type rty v` mp_tac >>
                qpat_assum `val_in_memory rty v _ _` mp_tac >> POP_ASSUM_LIST (K all_tac) >>
                Cases_on `t` >> simp[] >> rename1 `BaseT bt` >> Cases_on `bt` >> simp[] >>
                Cases_on `v` >> simp[vyperValueTheory.evaluate_type_def] >>
                rpt strip_tac >> gvs[vyperTypingTheory.value_has_type_def, valueEncodingDefsTheory.val_in_memory_def]) >>
             gvs[] >> drule_all typed_aggregate_memory_conditional >> simp[]) >>
         suspend "nocopyown"))
  >>~- ([`ptr_buf_ok _ _ _ _ _ (* g *)`],
    (irule ifexp_nocopy_physical_buffer >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[])) >>
  `?rtp. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rtp`
    by metis_tac[] >>
  qpat_assum `~is_word_type t ==>
    !rt w. _ /\ eval_operand op z' = SOME w ==> _` mp_tac >>
  qpat_assum `same_memory_layout cenv _ t` mp_tac >>
  qpat_assum `!ty' tvt. evaluate_type _ ty' = SOME tvt ==> _` mp_tac >>
  qpat_assum `evaluate_type _ (lowered_value_type cenv _) = SOME _` mp_tac >>
  qpat_assum `evaluate_type _ t = SOME _` mp_tac >>
  qpat_assum `~is_word_type t` mp_tac >>
  qpat_assum `eval_operand op z' = SOME _` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[same_memory_layout_def] >> rpt strip_tac >> metis_tac[]
QED

Resume ifexp_selected_arm_step_full_kept[physical]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `?stv. evaluate_type _ (lowered_value_type cenv e) = SOME stv`
    (qx_choose_then `stv` assume_tac) >>
  ifexp_unwrap_pre_tac >>
  ifexp_post_layout_tac
    (rpt gen_tac >> disch_tac >> irule ifexp_nocopy_physical_bound >>
     qexistsl [`cx`,`t`,`rty`] >> gvs[]) >>
  `evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME stv` by metis_tac[] >>
  `!v. read_result cx tva ee = (INL v,ee) ==> value_has_type stv v` by metis_tac[] >>
  `vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tva vv z` by metis_tac[] >>
  `sm.cs_next_var <= sm.cs_next_var /\ sm.cs_next_id <= sm.cs_next_id` by simp[] >>
  drule_all unwrap_value_origin_ptr_lo_frame >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  `ctor_immutable_kept lo [] cenv cx z tn z' tn'` by ifexp_unwrap_kept_tac >>
  `~is_word_type (post_value_type cenv e)` by
    metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
  `~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e` by
    (qpat_assum `e = a \/ e = b` mp_tac >>
     simp[NoAsms] >> metis_tac[]) >>
  `value_has_type rty v` by metis_tac[] >>
  `z'.vs_labels = z.vs_labels` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
     strip_tac >> drule fragGasOriginPtrTheory.gas_origin_ptr_path_projections >>
     strip_tac >> drule fragGasPathPtrTheory.gas_path_ptr_erase >>
     strip_tac >> drule gas_path_code_labels >> simp[]) >>
  `!id path. tva = PlaceR (MemoryPlace id path) ==>
    vv_place_ptr cenv cx ee z' tva (LocatedValue t (mk_ptr op LocMemory))` by
    (rpt strip_tac >> gvs[] >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     (impl_tac >- fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
     simp[vv_post_def] >> strip_tac >>
     irule ifexp_unwrap_place_ptr_frame >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `ptr_buf_ok cenv e op G' z'` by metis_tac[] >>
  `!rt w. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME rt /\
    eval_operand op z' = SOME w ==>
    type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z'.vs_alloca_next` by metis_tac[] >>
  drule_all ifexp_nocopy_physical_family >> strip_tac >>
  qexistsl_tac [`v`,`z'`,`G'`,`tn'`] >> simp[] >> rpt strip_tac >>
  disj1_tac >> irule ifexp_vv_own_conditional_value >>
  qpat_assum `vv_own cenv cx t sa sb ee tva _ z'` (irule_at Any) >>
  simp[] >> metis_tac[]
QED

Resume ifexp_selected_arm_step_full_kept[nocopyown]:
  markerLib.RESUME_TAC >>
  `v' = v` by metis_tac[ifexp_conditional_value_eq] >>
  qpat_x_assum `v' = v` SUBST_ALL_TAC >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ z`
    (strip_assume_tac o REWRITE_RULE [vv_post_def]) >>
  Cases_on `vv_location vv = NONE \/ vv_location vv = SOME LocMemory`
  >- (`!id path. tva <> PlaceR (MemoryPlace id path)` by metis_tac[] >>
      `tva = Value v` by
        (qpat_assum `vv_at _ _ _ _ _ _ tva vv z` mp_tac >>
         qpat_assum `vv_place_ptr _ _ _ z tva vv` mp_tac >>
         qpat_assum `vv_location vv = NONE \/ vv_location vv = SOME LocMemory` mp_tac >>
         qpat_assum `!id path. tva <> PlaceR (MemoryPlace id path)` mp_tac >>
         qpat_assum `read_result cx tva ee = (INL v,ee)` mp_tac >>
         qpat_assum `post_value_type cenv _ = t` mp_tac >>
         qpat_assum `~is_word_type t` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
         Cases_on `tva` >> Cases_on `vv` >>
         gvs[vv_location_def, read_result_def, vyperStateTheory.return_def,
             vyperStateTheory.raise_def, vv_at_def, vv_place_ptr_def] >>
         rename1 `read_place cx place ee` >> Cases_on `place` >>
         gvs[slot_loc_def, COND_RATOR, COND_RAND] >> metis_tac[]) >>
      qpat_x_assum `tva = Value v` SUBST_ALL_TAC >>
      `vv_holds cenv cx t (Value v) vv ee z` by
        (qpat_assum `post_value_type cenv e = t` (SUBST1_TAC o SYM) >>
         first_assum ACCEPT_TAC) >>
      qpat_assum `!w. Value v = Value w /\ _ ==> _ \/ _ \/ _`
        (qspec_then `v` mp_tac) >>
      (impl_tac >- simp[]) >>
      disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN2 strip_assume_tac assume_tac))
      >- (disj1_tac >> irule ifexp_unwrap_identity_owned >>
          qpat_assum `unwrap_value cenv vv sm = (op,sb)` (irule_at Any) >>
          qexists_tac `z` >> simp[])
      >- (disj2_tac >> disj1_tac >> suspend "nocopydetached") >>
      disj2_tac >> disj2_tac >>
      `?ann p. vv = LocatedValue ann p /\ p.ptr_location = LocMemory` by
        fs[vv_widened_local_def] >>
      qpat_x_assum `vv = LocatedValue ann p` SUBST_ALL_TAC >>
      `~is_word_type ann` by
        (qpat_assum `vv_holds cenv cx t (Value v) (LocatedValue ann p) ee z` mp_tac >>
         qpat_assum `~is_word_type t` mp_tac >>
         qpat_assum `~is_bytestring_type t` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> simp[vv_holds_def]) >>
      `vv_widened_local cenv cx e t ee v
         (LocatedValue t (mk_ptr op LocMemory)) z'` by
        (irule ifexp_unwrap_identity_widened >>
         goal_assum (drule_at (Pat `vv_widened_local _ _ _ _ _ _ _ z`)) >>
         goal_assum (drule_at (Pat `unwrap_value _ _ _ = _`)) >>
         simp[vv_operand_def]) >>
      irule (Q.INST [`dv` |-> `rty`, `e` |-> `e`, `src` |-> `t`,
                     `sv` |-> `rty`,
                     `vv` |-> `LocatedValue t (mk_ptr op LocMemory)`]
                    ifexp_widened_local_arm) >>
      simp[mk_ptr_def, vv_operand_def] >> qexists_tac `e` >> fs[mk_ptr_def]) >>
  disj1_tac >>
  `?ann p. vv = LocatedValue ann p /\ p.ptr_location <> LocMemory` by
    (qpat_assum `~(vv_location vv = NONE \/ vv_location vv = SOME LocMemory)` mp_tac >>
     Cases_on `vv` >> simp[vv_location_def]) >>
  qpat_x_assum `vv = LocatedValue ann p` SUBST_ALL_TAC >>
  `~is_word_type ann /\
   (p.ptr_location = LocStorage \/ p.ptr_location = LocTransient \/
    p.ptr_location = LocCode)` by
    (qpat_assum `vv_holds _ _ _ tva (LocatedValue ann p) ee z` mp_tac >>
     qpat_assum `p.ptr_location <> LocMemory` mp_tac >>
     qpat_assum `~is_word_type t` mp_tac >>
     qpat_assum `post_value_type cenv _ = t` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `p.ptr_location` >>
     simp[vv_holds_def] >> metis_tac[]) >>
  `vv_own cenv cx t sm sb ee (Value v)
     (LocatedValue t (mk_ptr op LocMemory)) z'` by metis_tac[] >>
  irule exprSimCalldataSliceTheory.vv_own_start_mono >>
  qexists `sm` >> simp[]
QED

Resume ifexp_selected_arm_step_full_kept[nocopydetached]:
  markerLib.RESUME_TAC >>
  conj_tac
      >- (qpat_assum `e = a \/ e = b` mp_tac >>
          qpat_assum `~expr_writes_ok _ e` mp_tac >>
          POP_ASSUM_LIST (K all_tac) >>
          simp[vyperTypeSystemTheory.expr_writes_ok_def] >> metis_tac[]) >>
      Cases_on `vv`
      >- (qpat_x_assum `vv_detached_local _ _ _ _ _ (StackValue _ _) z` mp_tac >>
          simp[vv_detached_local_def]) >>
      rename1 `LocatedValue ann p` >>
      `~is_word_type ann` by
        (qpat_assum `vv_holds cenv cx t (Value v) (LocatedValue ann p) ee z`
           mp_tac >>
         qpat_assum `~is_word_type t` mp_tac >>
         qpat_assum `~is_bytestring_type t` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> simp[vv_holds_def] >> metis_tac[]) >>
      irule ifexp_unwrap_identity_detached >>
      qpat_assum `unwrap_value cenv (LocatedValue ann p) sm = (op,sb)` (irule_at Any) >>
      qexists_tac `z` >> simp[vv_operand_def]
QED

Resume ifexp_selected_arm_step_full_kept[widened_nocopy]:
  markerLib.RESUME_TAC >>
  `arg_type_fits (post_value_type cenv e) t` by
    (qpat_assum `type_widens_to _ _ t` mp_tac >>
     qpat_assum `post_value_type cenv e = lowered_value_type cenv e` SUBST1_TAC >>
     simp[NoAsms,type_widens_to_def] >> metis_tac[arg_type_fits_refl]) >>
  `~is_word_type (post_value_type cenv e) /\
   ~is_bytestring_type (post_value_type cenv e)` by
    metis_tac[exprSimLayoutTransportTheory.compatible_word_type,
              typedMemoryCopyTheory.type_widens_from_bytestring] >>
  ifexp_unwrap_pre_tac >>
  `type_memory_size rty < 2 ** 64` by
    (qpat_assum `!tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ _ ==> _`
       (qspec_then `rty` mp_tac) >> simp[]) >>
  ifexp_post_layout_tac
    (qpat_assum `post_value_type cenv e = lowered_value_type cenv e` SUBST1_TAC >>
     mp_tac (Q.INST [`ce` |-> `cenv`, `cx` |-> `cx`,
                     `src` |-> `lowered_value_type cenv e`,
                     `dst` |-> `t`, `dv` |-> `rty`]
                    ifexp_nocopy_physical_bound) >>
     simp[]) >>
  `?sv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME sv` by metis_tac[] >>
  pop_assum strip_assume_tac >>
  `evaluated_memory_layout sv = evaluated_memory_layout rty` by
    (drule exprSimLayoutTransportTheory.compatible_evaluated_memory_layout >>
     strip_tac >> first_x_assum irule >>
     qexistsl_tac [`t`,`lowered_value_type cenv e`] >> gvs[]) >>
  `type_memory_size sv = type_memory_size rty` by
    metis_tac[exprSimPropsTheory.evaluated_memory_layout_size] >>
  `sm.cs_next_var <= sm.cs_next_var /\ sm.cs_next_id <= sm.cs_next_id` by simp[] >>
  `!v. read_result cx tva ee = (INL v,ee) ==> value_has_type sv v` by
    (qpat_assum `!v. read_result cx tva ee = (INL v,ee) ==> _ /\ _` mp_tac >>
     qpat_assum `post_value_type cenv e = lowered_value_type cenv e`
       (SUBST1_TAC o SYM) >> simp[]) >>
  drule_all unwrap_value_origin_ptr_lo_frame >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `ctor_immutable_kept lo [] cenv cx z tn z' tn'` by ifexp_unwrap_kept_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  `z'.vs_labels = z.vs_labels` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     drule fragGasOriginPtrTheory.gas_origin_ptr_path_projections >>
     strip_tac >> drule fragGasPathPtrTheory.gas_path_ptr_erase >>
     strip_tac >> drule gas_path_code_labels >> simp[]) >>
  `value_has_type rty v /\ value_has_type sv v` by metis_tac[] >>
  `evaluated_type_fits sv rty` by
    metis_tac[exprSimPropsTheory.arg_type_fits_evaluated] >>
  `val_footprint sv v = val_footprint rty v` by
    metis_tac[exprSimLayoutTransportTheory.compatible_footprint] >>
  `val_footprint sv v = type_memory_size sv` by
    drule_all_then MATCH_ACCEPT_TAC exprSimIfExpCompatTheory.nonbytes_evaluated_val_footprint >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z'` by
    (rpt strip_tac >>
     irule exprSimLayoutTransportTheory.expr_post_same_layout >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (drule_then (irule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`) o cj 2)) >>
     simp[post_value_type_def, expr_type_def, expr_has_effect_thm] >> metis_tac[]) >>
  `vv_at cenv cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) z'` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (drule_then (strip_assume_tac o PURE_REWRITE_RULE [expr_post_def])) >>
     qpat_assum `expr_val_at cenv cx (post_value_type cenv (IfExp t c a b)) sa sb ee v op z'`
       (qspec_then `rty` mp_tac o REWRITE_RULE [post_value_type_def, expr_type_def, expr_val_at_def]) >>
     simp[vv_at_def, local_place_at_def, mk_ptr_def, read_result_def, vyperStateTheory.return_def]) >>
  `ptr_val_ok cx t v op G' tn' z'` by
    (irule ifexp_nocopy_physical_ptr >> metis_tac[]) >>
  `expr_store_bound cx t v op z'` by
    (qpat_assum `expr_store_bound cx (post_value_type cenv e) v op z'` mp_tac >>
     simp[expr_store_bound_def] >>
     metis_tac[ifexp_nocopy_physical_store_size]) >>
  `!e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G' z'` by
    (mp_tac (Q.INST [`ce` |-> `cenv`, `e` |-> `e`, `t` |-> `t`,
                     `op` |-> `op`, `G` |-> `G'`, `s` |-> `z'`]
                    ifexp_nocopy_physical_buffer) >> simp[]) >>
  `!rt w. evaluate_type (get_tenv cx) t = SOME rt /\ eval_operand op z' = SOME w ==>
    type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z'.vs_alloca_next` by
    metis_tac[] >>
  qexistsl_tac [`v`, `z'`, `G'`, `tn'`] >>
  simp[bind_def, vyperStateTheory.return_def] >> rpt strip_tac >>
  suspend "widened_nocopy_owner"
QED

Resume ifexp_selected_arm_step_full_kept[widened_nocopy_owner]:
  markerLib.RESUME_TAC >>
  Cases_on `?id path. tva = PlaceR (MemoryPlace id path)`
  >- (qpat_x_assum `?id path. tva = PlaceR (MemoryPlace id path)`
        (qx_choosel_then [`id`,`path`] SUBST_ALL_TAC) >>
      `vv_own cenv cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) z' \/
       vv_widened_local cenv cx (IfExp t c a b) t ee v
         (LocatedValue t (mk_ptr op LocMemory)) z'` by
        (irule ifexp_widened_local_live_arm >> simp[] >>
         qexistsl_tac [`post_value_type cenv e`,`e`,`id`,`path`,
                       `post_value_type cenv e`,`start`,`sv`] >>
         simp[] >> metis_tac[]) >>
      metis_tac[]) >>
  `val_footprint rty v = type_memory_size rty` by
    (qpat_assum `val_footprint sv v = val_footprint rty v` (SUBST1_TAC o SYM) >>
     simp[]) >>
  `vv_own cenv cx (post_value_type cenv e) sa sb ee (Value v)
       (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z' ==>
   vv_own cenv cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) z'` by
    simp[vv_own_def, mk_ptr_def, read_result_def, vyperStateTheory.return_def, arithmeticTheory.ADD_COMM] >>
  Cases_on `vv_location vv = NONE \/ vv_location vv = SOME LocMemory`
  >- (qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
        (drule_then (strip_assume_tac o REWRITE_RULE [vv_post_def])) >>
      `tva = Value v` by
        (qpat_assum `vv_at _ _ _ _ _ _ tva vv z` mp_tac >>
         qpat_assum `vv_place_ptr _ _ _ z tva vv` mp_tac >>
         qpat_assum `vv_location vv = NONE \/ vv_location vv = SOME LocMemory` mp_tac >>
         qpat_assum `~(?id path. tva = PlaceR (MemoryPlace id path))` mp_tac >>
         qpat_assum `read_result cx tva ee = (INL v,ee)` mp_tac >>
         qpat_assum `~is_word_type (post_value_type cenv e)` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
         Cases_on `tva` >> Cases_on `vv` >>
         gvs[vv_location_def, read_result_def, vyperStateTheory.return_def,
             vyperStateTheory.raise_def, vv_at_def, vv_place_ptr_def] >>
         rename1 `read_place cx place ee` >> Cases_on `place` >>
         gvs[slot_loc_def, COND_RATOR, COND_RAND] >> metis_tac[]) >>
      qpat_x_assum `tva = Value v` SUBST_ALL_TAC >>
      qpat_assum `!w. Value v = Value w /\ _ ==> _ \/ _ \/ _`
        (qspec_then `v` mp_tac) >>
      (impl_tac >- simp[]) >>
      disch_then (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN2 strip_assume_tac assume_tac))
      >- (disj1_tac >> first_assum irule >>
          irule ifexp_unwrap_identity_owned >> simp[] >>
          qexistsl_tac [`sm`,`vv`,`z`] >> rpt conj_tac
          >~ [`!x. not_fresh_at sm x ==> lookup_var x z' = lookup_var x z`]
          >- (rpt strip_tac >>
              qpat_assum `!x. not_fresh_at sm x ==> lookup_var x z' = _ /\ _`
                (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
          metis_tac[]) >>
      disj2_tac >> disj2_tac >>
      `?ann p. vv = LocatedValue ann p` by
        (Cases_on `vv` >> fs[vv_detached_local_def, vv_widened_local_def]) >>
      qpat_x_assum `vv = LocatedValue ann p` SUBST_ALL_TAC >>
      `~is_word_type ann` by
        (qpat_assum `vv_holds cenv cx (post_value_type cenv e) (Value v)
                       (LocatedValue ann p) ee z` mp_tac >>
         qpat_assum `~is_word_type (post_value_type cenv e)` mp_tac >>
         qpat_assum `~is_bytestring_type (post_value_type cenv e)` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> simp[vv_holds_def]) >>
      simp[] >> suspend "widened_nocopy_local") >>
  `?ann p. vv = LocatedValue ann p /\ p.ptr_location <> LocMemory` by
    (qpat_assum `~(vv_location vv = NONE \/ vv_location vv = SOME LocMemory)` mp_tac >>
     Cases_on `vv` >> simp[vv_location_def]) >>
  qpat_x_assum `vv = LocatedValue ann p` SUBST_ALL_TAC >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (drule_then (strip_assume_tac o REWRITE_RULE [vv_post_def])) >>
  `~is_word_type ann /\
   (p.ptr_location = LocStorage \/ p.ptr_location = LocTransient \/ p.ptr_location = LocCode)` by
    (qpat_assum `vv_holds _ _ _ tva (LocatedValue ann p) ee z` mp_tac >>
     qpat_assum `p.ptr_location <> LocMemory` mp_tac >>
     qpat_assum `~is_word_type (post_value_type cenv e)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `p.ptr_location` >>
     simp[vv_holds_def] >> metis_tac[]) >>
  disj1_tac >> first_assum irule >>
  irule exprSimCalldataSliceTheory.vv_own_start_mono >>
  qexists `sm` >> simp[] >> metis_tac[]
QED

Resume ifexp_selected_arm_step_full_kept[widened_nocopy_local]:
  markerLib.RESUME_TAC >>
  qmatch_goalsub_abbrev_tac `vv_widened_local _ _ _ _ _ _ out z'`
  >~ [`vv_detached_local _ _ _ _ _ _ z`]
  >- (`vv_detached_local cenv cx (post_value_type cenv e) ee v
         (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z'` by
        (irule ifexp_unwrap_identity_detached >>
         goal_assum (drule_at (Pat `unwrap_value _ _ _ = _`)) >>
         goal_assum (drule_at (Pat `vv_detached_local _ _ _ _ _ _ z`)) >>
         simp[vv_operand_def]) >>
      unabbrev_all_tac >>
      irule ifexp_widened_local_detached_arm >> simp[] >>
      conj_tac >- (qexists_tac `e` >> simp[]) >>
      qexistsl_tac [`post_value_type cenv e`,`sv`,
                    `LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)`] >>
      conj_tac >- simp[NoAsms, mk_ptr_def, vv_operand_def] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `vv_widened_local cenv cx e (post_value_type cenv e) ee v
     (LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)) z'` by
    (irule ifexp_unwrap_identity_widened >>
     goal_assum (drule_at (Pat `unwrap_value _ _ _ = _`)) >>
     goal_assum (drule_at (Pat `vv_widened_local _ _ _ _ _ _ _ z`)) >>
     simp[vv_operand_def]) >>
  unabbrev_all_tac >>
  irule ifexp_widened_local_arm >> simp[] >>
  qexistsl_tac [`e`,`post_value_type cenv e`,`sv`,
                `LocatedValue (post_value_type cenv e) (mk_ptr op LocMemory)`] >>
  conj_tac >- simp[NoAsms, mk_ptr_def, vv_operand_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume ifexp_selected_arm_step_full_kept[widened]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `?stv. evaluate_type _ (lowered_value_type cenv e) = SOME stv`
    (qx_choose_then `stv` assume_tac) >>
      (`!id path. expr_type e = t /\ tva = PlaceR (MemoryPlace id path) ==> F` by metis_tac[] >>
      mp_tac (Q.INST [`ptv` |-> `stv`] ifexp_widened_call_arm_step_full) >>
      impl_tac
      >- (rpt conj_tac >>
      FIRST_PROVE [(rpt gen_tac >> strip_tac >>
                    drule_all unwrap_value_origin_ptr_lo_frame >>
                    disch_then (qspecl_then [`explicit`,`PG`]
                      (qx_choosel_then [`readval`,`endstate`,`endG`,`endtn`] strip_assume_tac)) >>
                    qexistsl [`readval`,`endstate`,`endG`,`endtn`] >> simp[] >> NO_TAC),
             MATCH_ACCEPT_TAC (GEN_ALL ifexp_alloca_origin_ptr_edge),
             MATCH_ACCEPT_TAC (GEN_ALL compile_alloc_buffer_ghost_frame_at),
             MATCH_ACCEPT_TAC (GEN_ALL compile_alloc_buffer_kept_frame_at),
             MATCH_ACCEPT_TAC (GEN_ALL (Q.INST [`retaint` |-> `F`] compile_store_memory_typed_origin_ptr_path)),
             (qpat_assum `post_value_type cenv e = lowered_value_type cenv e`
                (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC),
             (asm_simp_tac bool_ss [] >> NO_TAC),
             first_assum MATCH_ACCEPT_TAC,
             (qexists_tac `rty` >> simp[] >> rpt strip_tac >>
              qpat_x_assum `!v. read_result cx tva ee = _ ==> _` drule >> simp[]),
             (qexistsl_tac [`e`,`stv`,`sm`,`stv`,`ty`,`vv`] >>
              simp[] >> rpt strip_tac >> first_x_assum drule >> simp[])] >> gvs[]) >>
      disch_then (qx_choosel_then [`v`,`z'`,`Gz`,`tf`] strip_assume_tac) >>
      qexistsl [`v`,`z'`,`Gz`,`tf`] >> simp[] >>
      conj_tac >- (Cases_on `expr_type e = t` >> simp[] >> metis_tac[ifexp_vv_at_conditional]) >>
      conj_tac >- (rpt strip_tac >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      `~is_word_type (post_value_type cenv e)` by
        metis_tac[typedMemoryCopyTheory.return_source_word_widens_eq] >>
      `~is_bytestring_type (post_value_type cenv e)` by
        metis_tac[typedMemoryCopyTheory.type_widens_from_bytestring] >>
      `v' = v` by
        (Cases_on `expr_type e = t`
         >- (fs[] >> irule ifexp_conditional_value_eq >>
             qexistsl_tac [`cx`,`ee`,`tva`] >> asm_rewrite_tac[]) >>
         qpat_assum `read_result cx tva ee = (INL v,ee)`
           (fn th => fs[bind_def,return_def,th])) >>
      qpat_x_assum `v' = v` SUBST_ALL_TAC >>
      disj1_tac >> irule exprSimCalldataSliceTheory.vv_own_start_mono >>
      qexists `sm` >> simp[])
QED

Resume ifexp_selected_arm_step_full_kept[bytes]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `?ptv. evaluate_type _ (post_value_type cenv e) = SOME ptv`
    (qx_choose_then `ptv` assume_tac) >>
      `!id path. expr_type e = t /\ tva = PlaceR (MemoryPlace id path) ==> F` by metis_tac[] >>
      qpat_assum `is_bytestring_type t` (fn th => SIMP_TAC bool_ss [th]) >>
      mp_tac (Q.INST [`ptv` |-> `ptv`] ifexp_widen_arm_step_full) >>
      impl_tac >- (rpt conj_tac >>
      FIRST [(rpt gen_tac >> strip_tac >>
              drule_all unwrap_value_origin_ptr_lo_frame >>
              disch_then (qspecl_then [`explicit`,`PG`]
                (qx_choosel_then [`readval`,`endstate`,`endG`,`endtn`] strip_assume_tac)) >>
              qexistsl [`readval`,`endstate`,`endG`,`endtn`] >> simp[] >> NO_TAC),
             MATCH_ACCEPT_TAC (GEN_ALL ifexp_alloca_origin_ptr_edge),
             MATCH_ACCEPT_TAC (GEN_ALL compile_alloc_buffer_ghost_frame_at),
             MATCH_ACCEPT_TAC (GEN_ALL compile_alloc_buffer_kept_frame_at),
             (qx_genl_tac [`copy_lo`,`explicit`,`copy_ctx`,`fn`,`PG`,`sc`,`sd`,`src`,`dst`,
                           `Gc`,`tc`,`state`,`wc`,`wd`,`len`,`n`,`bb`] >>
              strip_tac >>
              mp_tac (Q.SPECL [`copy_lo`,`explicit`,`copy_ctx`,`fn`,`PG`,`sc`,`sd`,`src`,`dst`,
                              `Gc`,`tc`,`state`,`wc`,`wd`,`len`,`n`,`bb`]
                (Q.INST [`retaint` |-> `F`] compile_store_bytestring_origin_ptr_path)) >>
              (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
              disch_then (qx_choosel_then [`Gf`,`tnf`,`sf`] (map_every assume_tac o CONJUNCTS)) >>
              qexistsl [`Gf`,`tnf`,`sf`] >> rpt conj_tac >> first_assum ACCEPT_TAC),
             (asm_simp_tac bool_ss [] >> NO_TAC),
             first_assum MATCH_ACCEPT_TAC,
             (qexists_tac `rty` >> simp[] >> rpt strip_tac >>
              qpat_x_assum `!v. read_result cx tva ee = _ ==> _` drule >> simp[]),
             (irule valueCopyBytesTheory.is_bytestring_word_type >> first_assum MATCH_ACCEPT_TAC),
             (qexistsl_tac [`e`,`sm`,`ty`,`vv`] >> gvs[]),
             FAIL_TAC "bytes concrete"] >> gvs[]) >>
      disch_then (qx_choosel_then [`v`,`z'`,`Gz`,`tf`] strip_assume_tac) >>
      qexistsl [`v`,`z'`,`Gz`,`tf`] >> simp[] >>
      Cases_on `expr_type e = t` >> simp[] >> metis_tac[ifexp_vv_at_conditional]
QED

Resume ifexp_selected_arm_step_full_kept[bytes_nocopy]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `?ptv. evaluate_type _ (post_value_type cenv e) = SOME ptv`
    (qx_choose_then `ptv` assume_tac) >>
  `expr_type e <> t` by metis_tac[] >>
  `~is_word_type (post_value_type cenv e)` by metis_tac[is_bytestring_word_type] >>
  ifexp_unwrap_pre_tac >>
  `type_memory_bytes cenv (post_value_type cenv e) = type_memory_size ptv /\
   type_memory_bytes cenv t = type_memory_size rty /\
   type_memory_size rty < 2 ** 64` by metis_tac[] >>
  `type_memory_bytes cenv (post_value_type cenv e) <= type_memory_bytes cenv t` by
    (irule memoryLocalRhsPropsTheory.arg_type_fits_bytestring_memory_bytes >> simp[]) >>
  `type_memory_size ptv < 2 ** 64` by metis_tac[arithmeticTheory.LESS_EQ_LESS_TRANS] >>
  ifexp_post_layout_tac (metis_tac[optionTheory.SOME_11]) >>
  `!v. read_result cx tva ee = (INL v,ee) ==> value_has_type ptv v` by metis_tac[] >>
  `sm.cs_next_var <= sm.cs_next_var /\ sm.cs_next_id <= sm.cs_next_id` by simp[] >>
  drule_all unwrap_value_origin_ptr_lo_frame >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `ctor_immutable_kept lo [] cenv cx z tn z' tn'` by ifexp_unwrap_kept_tac >>
  `value_has_type ptv v /\ value_has_type rty v` by metis_tac[] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z' /\
    vv_at cenv cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) z'` by
    (gen_tac >> disch_tac >>
     irule (SRULE [post_value_type_def,expr_type_def]
       (Q.INST [`out` |-> `IfExp t c a b`, `e` |-> `e`,
                `stv` |-> `ptv`, `dtv` |-> `rty`] ifexp_bytestring_expr_post_retag)) >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `val_store_size ptv v = val_store_size rty v /\ val_footprint ptv v = val_footprint rty v` by
    metis_tac[bytestring_val_store_size_eq, bytestring_val_footprint_eq] >>
  `ptr_val_ok cx t v op G' tn' z'` by
    (qpat_x_assum `ptr_val_ok cx (post_value_type cenv e) v op G' tn' z'` mp_tac >>
     simp[ptr_val_ok_def,ptr_mem_ok_def] >> strip_tac >> rpt strip_tac >>
     qpat_assum `!w. eval_operand op z' = SOME w ==> _`
       (qspec_then `w` mp_tac) >> simp[] >>
     metis_tac[bytestring_val_in_memory_transfer]) >>
  `expr_store_bound cx t v op z'` by
    (qpat_x_assum `expr_store_bound cx (post_value_type cenv e) v op z'` mp_tac >>
     simp[expr_store_bound_def] >> metis_tac[]) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qexistsl [`v`,`z'`,`G'`,`tn'`] >> simp[] >>
  conj_tac >- metis_tac[] >>
  conj_tac >- (rpt strip_tac >> metis_tac[ifexp_nocopy_physical_buffer]) >>
  `type_memory_bytes cenv (lowered_value_type cenv e) = type_memory_size rty` by
    metis_tac[same_memory_layout_def] >>
  `type_memory_bytes cenv (lowered_value_type cenv e) < 2 ** 64` by metis_tac[] >>
  `?ltv. evaluate_type (get_tenv cx) (lowered_value_type cenv e) = SOME ltv` by
    metis_tac[memoryLocalRhsPropsTheory.bytestring_memory_bound_evaluates] >>
  `type_memory_size ltv = type_memory_size rty` by metis_tac[] >>
  qpat_x_assum `~is_word_type (post_value_type cenv e) ==> !rt w. _` (fn bounds =>
    qpat_assum `~is_word_type (post_value_type cenv e)` (fn nonword =>
      qspec_then `ltv` mp_tac (MATCH_MP bounds nonword))) >>
  simp[]
QED

Finalise ifexp_selected_arm_step_full_kept

Theorem ifexp_selected_arm_step_full:
  ^(let
      val (premises, post) = dest_imp (concl ifexp_selected_arm_step_full_kept)
      val (witnesses, result) = strip_exists post
      val facts = strip_conj result
    in
      mk_imp (premises,
        list_mk_exists (witnesses, list_mk_conj (List.take (facts, length facts - 1))))
    end)
Proof
  disch_then (strip_assume_tac o MATCH_MP ifexp_selected_arm_step_full_kept) >>
  qexistsl [`v`,`z'`,`Gz`,`tf`] >> asm_rewrite_tac []
QED

Theorem ifexp_body_bytestring_evaluates[local]:
  !src dst tenv tv.
    is_bytestring_type src /\ is_bytestring_type dst /\
    arg_type_fits src dst /\ evaluate_type tenv dst = SOME tv ==>
    ?sv. evaluate_type tenv src = SOME sv
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `src` >> gvs[is_bytestring_type_def] >>
  rename1 `is_bytestring_type (BaseT sb)` >> Cases_on `sb` >>
  gvs[is_bytestring_type_def] >>
  Cases_on `dst` >> gvs[is_bytestring_type_def] >>
  rename1 `is_bytestring_type (BaseT db)` >> Cases_on `db` >>
  gvs[is_bytestring_type_def, arg_type_fits_def,
      vyperValueTheory.evaluate_type_def, vyperValueTheory.type_slot_size_def] >>
  TRY (rename1 `arg_type_fits (BaseT (BytesT sbd)) (BaseT (BytesT dbd))` >>
       Cases_on `sbd` >> Cases_on `dbd` >>
       gvs[is_bytestring_type_def, arg_type_fits_def,
           vyperValueTheory.evaluate_type_def, vyperValueTheory.type_slot_size_def]) >>
  rename1 `word_size n + 1 <= dimword (:256)` >>
  qpat_x_assum `n <= m` mp_tac >>
  disch_then (mp_tac o MATCH_MP exprSimPropsTheory.word_size_monotone) >> simp[]
QED

Theorem ifexp_body_arm_kind:
  expr_body_pre_mods mods ce cx env e es ==>
  (is_word_type (post_value_type ce e) ==> is_word_type (expr_type e)) /\
  (post_value_type ce e = expr_type e /\
    (is_word_type (expr_type e) \/
     same_memory_layout ce (lowered_value_type ce e) (expr_type e) /\
       (?rtp. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME rtp) \/
     ~same_memory_layout ce (lowered_value_type ce e) (expr_type e) /\
       is_bytestring_type (expr_type e) /\ is_bytestring_type (lowered_value_type ce e) /\
       arg_type_fits (lowered_value_type ce e) (expr_type e)) \/
   ~is_word_type (expr_type e) /\
     post_value_type ce e = lowered_value_type ce e /\
     type_widens_to (get_tenv cx) (lowered_value_type ce e) (expr_type e) /\
     (?stv. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME stv))
Proof
  strip_tac >>
  conj_tac
  >- (drule forArrayIteratorSourceTheory.linked_post_value_type_widens >>
      simp[type_widens_to_def] >>
      metis_tac[exprSimLayoutTransportTheory.compatible_word_type]) >>
  Cases_on `is_word_type (expr_type e)` >- simp[] >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_inv >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_env >>
  `env.type_defs = get_tenv cx` by
    metis_tac[vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv] >>
  Cases_on `?ann abstract fid args drv. e = Call ann (IntCall abstract fid) args drv`
  >- (pop_assum (qx_choosel_then [`ann`,`abstract`,`fid`,`args`,`drv`] SUBST_ALL_TAC) >>
      PairCases_on `fid` >>
      qpat_assum `well_typed_expr _ _` mp_tac >>
      simp[NoAsms, Once well_typed_expr_def] >> strip_tac >>
      rename1 `FLOOKUP env.fn_sigs _ = SOME sg` >>
      drule_all_then strip_assume_tac
        assignRelayoutLinkedTypingTheory.linked_signature_return_evaluates >>
      drule_all_then assume_tac exprBodyPrePropsTheory.expr_sim_inv_mods_return_type >>
      Cases_on `is_bytestring_type ann` >>
      fs[post_value_type_def, expr_type_def, lowered_value_type_def]
      >- (disj1_tac >>
          `arg_type_fits sg.ret_ty ann` by metis_tac[type_widens_to_def, arg_type_fits_refl] >>
          metis_tac[arg_type_fits_bytestring_source]) >>
      metis_tac[]) >>
  `!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t` by
    (simp[well_formed_type_def] >> metis_tac[exprSimSourceTheory.env_consistent_var_type_evaluates]) >>
  drule_then strip_assume_tac internalReturnMemoryMemTheory.expr_sim_inv_mods_memory_layout >>
  drule exprSimIfExpCompatTheory.ifexp_lowered_type_classify >>
  disch_then (qspec_then `ce` mp_tac) >>
  (impl_tac >- metis_tac[exprBodyPrePropsTheory.expr_sim_inv_mods_return_type]) >>
  `post_value_type ce e = expr_type e` by metis_tac[post_value_type_not_int_call] >>
  drule bodyFullBopRestWordSourceTheory.expr_body_pre_mods_type_evaluates >>
  simp[optionTheory.IS_SOME_EXISTS] >> strip_tac >> strip_tac
  >- gvs[same_memory_layout_def, punnable_reflexive] >>
  Cases_on `same_memory_layout ce (lowered_value_type ce e) (expr_type e)` >>
  fs[] >> metis_tac[ifexp_body_bytestring_evaluates]
QED

Theorem ifexp_body_pre_children:
  !cenv cx env t c a b es.
    expr_body_pre_mods mods cenv cx env (IfExp t c a b) es ==>
    expr_type c = BaseT BoolT /\
    type_widens_to env.type_defs (expr_type a) t /\
    type_widens_to env.type_defs (expr_type b) t /\
    expr_body_pre_mods mods cenv cx env c es /\
    !es'. expr_sim_inv_mods mods cenv cx env es' ==>
          expr_body_pre_mods mods cenv cx env a es' /\ expr_body_pre_mods mods cenv cx env b es'
Proof
  rpt gen_tac >>
  simp[exprSimHypsDefsTheory.expr_body_pre_mods_def, vyperTypeSystemTheory.well_typed_expr_def,
       vyperTypeCallGraphTheory.int_calls_expr_def,
       exprSimHypsDefsTheory.byte_widths_expr_def, allocLimitsTheory.alloc_limits_expr_def,
       supportedExprTraverseTheory.expr_has_evm_run_def,
       supportedExprTraverseTheory.supported_expr_exists_def,
       supportedExprTraverseTheory.expr_evm_run_root_def, listTheory.EVERY_APPEND] >>
  strip_tac >>
  metis_tac[vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_left,
            vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_right]
QED

Theorem ifexp_root_jnz_origin_path:
  expr_post H ctx func cenv cx c es sa sc s0 mid (BoolV sel) cop u /\
  expr_type c = BaseT BoolT /\
  emit_inst JNZ [cop; Label tl; Label el] [] sj = ((),sn) /\
  fn_has_code sj sn func /\ sj.cs_current_bb = sc.cs_current_bb /\
  sj.cs_current_insts = sc.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  ~u.vs_halted /\ u.vs_current_bb = sc.cs_current_bb /\
  u.vs_inst_idx = LENGTH sc.cs_current_insts /\
  allocas_from lo u /\ op_taint tn cop = {} ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (u,G,tn) [] (OK (jump_to (if sel then tl else el) u),G,tn)
Proof
  strip_tac >> irule fragGasEmitCtrlTheory.emit_jnz_origin_ptr >> simp[] >>
  qexistsl_tac [`cop`,`sj`,`sn`] >> simp[] >>
  fs[expr_post_def, expr_val_rel_def, vyperValueTheory.evaluate_type_def, is_word_type_def,
     valueEncodingTheory.typed_val_to_w256_def,
     valueEncodingTheory.val_to_w256_def]
QED

Theorem ifexp_ghost_inv_at_jump:
  ghost_inv_at D lo d cenv cx es G tn (jump_to l s) <=>
  ghost_inv_at D lo d cenv cx es G tn s
Proof
  `es with gas_obs := es.gas_obs = es` by
    simp[evaluation_state_component_equality] >>
  mp_tac (Q.INST [`gs` |-> `es.gas_obs`]
    fragGasEmitCtrlTheory.ghost_inv_at_jump_to) >>
  pop_assum SUBST1_TAC >> simp[]
QED

Theorem ifexp_vv_own_assigned_root_frame[local]:
  vv_own ce cx ty sc sd es tv (LocatedValue ty (mk_ptr op LocMemory)) u /\
  eval_operand op u = SOME w /\ local_ptrs_reserved ce sa /\
  ss.vs_allocas = u.vs_allocas /\ lookup_var rv ss = SOME w /\
  (!x. not_fresh_at sa x ==> lookup_var x ss = lookup_var x u) /\
  sa.cs_next_id <= sc.cs_next_id /\ sd.cs_next_id <= sb.cs_next_id ==>
  vv_own ce cx ty sa sb es tv
    (LocatedValue ty (mk_ptr (Var rv) LocMemory with ptr_refs := refs)) ss
Proof
  strip_tac >>
  `!n b sz. local_region ce es.scopes ss n b sz <=>
            local_region ce es.scopes u n b sz` by
    (rpt gen_tac >> irule exprSimCopyTheory.copy_buffer_local_region_frame >>
     qexists `sa` >> simp[]) >>
  qpat_x_assum `vv_own _ _ _ sc sd _ _ _ u` mp_tac >>
  simp[vv_own_def, mk_ptr_def, eval_operand_def] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >> gvs[] >>
  disj1_tac >> qexistsl [`aid`,`b`,`sz`] >>
  `sa.cs_next_id <= aid /\ aid < sb.cs_next_id` by decide_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ifexp_detached_local_assigned_root_frame[local]:
  vv_detached_local ce cx ty es v (LocatedValue ty (mk_ptr op LocMemory)) u /\
  eval_operand op u = SOME w /\ local_ptrs_reserved ce sa /\
  ss.vs_allocas = u.vs_allocas /\ ss.vs_memory = u.vs_memory /\
  lookup_var rv ss = SOME w /\
  (!x. not_fresh_at sa x ==> lookup_var x ss = lookup_var x u) ==>
  vv_detached_local ce cx ty es v
    (LocatedValue ty (mk_ptr (Var rv) LocMemory with ptr_refs := refs)) ss
Proof
  strip_tac >> irule vv_detached_local_frame >>
  qpat_assum `vv_detached_local _ _ _ _ _ _ u` (irule_at Any) >>
  simp[mk_ptr_def, eval_operand_def, exprSimPropsTheory.locals_kept_mem] >>
  rpt strip_tac >>
  `local_region ce es.scopes ss id b sz <=> local_region ce es.scopes u id b sz` by
    (irule exprSimCopyTheory.copy_buffer_local_region_frame >>
     qexists_tac `sa` >> simp[]) >>
  simp[]
QED

Theorem ifexp_widened_local_assigned_root_frame[local]:
  vv_widened_local ce cx e ty es v (LocatedValue ty (mk_ptr op LocMemory)) u /\
  eval_operand op u = SOME w /\ local_ptrs_reserved ce sa /\
  ss.vs_memory = u.vs_memory /\ lookup_var rv ss = SOME w /\
  (!x. not_fresh_at sa x ==> lookup_var x ss = lookup_var x u) ==>
  vv_widened_local ce cx e ty es v
    (LocatedValue ty (mk_ptr (Var rv) LocMemory with ptr_refs := refs)) ss
Proof
  strip_tac >> irule vv_widened_local_frame >>
  qpat_assum `vv_widened_local _ _ _ _ _ _ _ u` (irule_at Any) >>
  simp[mk_ptr_def, eval_operand_def, exprSimPropsTheory.locals_kept_mem] >>
  rpt strip_tac >>
  `local_region ce es.scopes ss id b sz <=> local_region ce es.scopes u id b sz` by
    (irule exprSimCopyTheory.copy_buffer_local_region_frame >>
     qexists_tac `sa` >> simp[]) >>
  simp[]
QED

Theorem ifexp_arm_finish_vv_family[local]:
  return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
  local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  ghost_sites_placed ctx G u /\
  fn_inst_ids_distinct func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!H. valid_horizon cx st0 H tr ==>
     stmt_state_rel H ctx func cenv cx es s0 /\
     ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0 /\
     expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
     stmt_state_rel H ctx func cenv cx es1 (jump_to lbl tt) /\
     expr_post H ctx func cenv cx e es1 sc sd (jump_to lbl tt) ee v op u /\
     ghost_inv_at (DF H) lo d cenv cx ee G tn u) /\
  s0.vs_alloca_next <= tt.vs_alloca_next /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  read_result cx tv ee = (INL v,ee) /\
  MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
  (~is_word_type t ==>
   vv_at cenv cx t sc sd ee tv (LocatedValue t (mk_ptr op LocMemory)) u) /\
  (~is_word_type t ==>
   vv_place_ptr cenv cx ee u tv (LocatedValue t (mk_ptr op LocMemory))) /\
  (!v. tv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
    (vv_own cenv cx t sc sd ee tv (LocatedValue t (mk_ptr op LocMemory)) u \/
         (~expr_writes_ok (\_. F) (IfExp t c a b) /\
          vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) u) \/
         vv_widened_local cenv cx (IfExp t c a b) t ee v
            (LocatedValue t (mk_ptr op LocMemory)) u)) /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) /\
  expr_store_bound cx t v op u /\
  u.vs_current_bb = sd.cs_current_bb /\
  u.vs_inst_idx = LENGTH sd.cs_current_insts /\ ~u.vs_halted /\
  alloca_history func u /\ tt.vs_alloca_next <= u.vs_alloca_next /\
  ptr_val_ok cx t v op G tn u /\
  (~is_word_type t ==>
   !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op G u) /\
  (~is_word_type t ==>
   !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
          eval_operand op u = SOME w ==>
          type_memory_size rt = 0 \/
          w2n w + type_memory_size rt <= u.vs_alloca_next) /\
  ghost_kept_at lo cenv es1 sc G1 tn1 (jump_to lbl tt) G tn /\
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules (IfExp t c a b))
    cenv cx s0 tn0 u tn /\
  expr_type e = t /\ post_value_type cenv e = t /\
  (!x. not_fresh_at sa x ==> x <> rv) /\
  sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= sc.cs_next_var /\
  sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= sc.cs_next_id /\
  sd.cs_next_id <= sb.cs_next_id /\
  sb.cs_current_bb = xl /\ sb.cs_current_insts = [] /\
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\
  fn_has_code sd sy func /\ fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
  sa.cs_next_var <= sy.cs_next_var /\ not_fresh_at sy rv /\
  (if sel then
     if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp)
   else sy = s13 /\ sjmp = s13a) /\
  sy.cs_next_var <= s13.cs_next_var /\
  LENGTH rs = LENGTH ts /\ merge_else_edge rs ts s13 = (vs,s13a) /\
  emit_inst JMP [Label (if sel then tx else xl)] [] sjmp = ((),sz) /\
  (if is_word_type t then tx = xl
   else ?sm sm' sm''. sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
     merge_then_edge vs rs sm = ((),sm') /\
     emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
     fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
  EVERY (\r. IS_SOME (eval_operand r u)) (if sel then rs else ts) ==>
  ?z Gz tf. !H. valid_horizon cx st0 H tr ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (u,G,tn) [] (OK z,Gz,tf) /\
    (?tv'. INL tv = INL tv' /\
      vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv'
        (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs))) z /\
      vv_store_bound cx (expr_type (IfExp t c a b))
        (lowered_value_type cenv (IfExp t c a b)) ee tv'
        (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs))) z /\
      z.vs_current_bb = sb.cs_current_bb /\
      z.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func z /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
      ghost_sites_placed ctx Gz z /\
      s0.vs_alloca_next <= z.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee Gz tf z /\
      ptr_vv_ok cx (post_value_type cenv (IfExp t c a b)) tv'
        (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs))) ee Gz tf z /\
      (!v. tv' = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
        (vv_own cenv cx t sa sb ee tv'
          (LocatedValue t ((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs)) z \/
         (~expr_writes_ok (\_. F) (IfExp t c a b) /\
          vv_detached_local cenv cx t ee v
            (LocatedValue t (mk_ptr (Var rv) LocMemory with ptr_refs := merged_refs rs vs)) z) \/
         vv_widened_local cenv cx (IfExp t c a b) t ee v
           (LocatedValue t (mk_ptr (Var rv) LocMemory with ptr_refs := merged_refs rs vs)) z) /\
        (!t' p. LocatedValue t ((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs) = LocatedValue t' p ==>
          p.ptr_location = LocMemory \/ (cenv.ce_is_ctor /\ p.ptr_location = LocCode))) /\
      (cenv.ce_is_ctor /\
       vv_location (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs))) = SOME LocCode ==>
       ?val. read_result cx tv' ee = (INL val,ee) /\
         !rt w. evaluate_type (get_tenv cx) (post_value_type cenv (IfExp t c a b)) = SOME rt /\
          eval_operand (vv_operand (if is_word_type t then StackValue t (Var rv)
           else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs)))) z = SOME w ==>
          w2n w + type_memory_size rt <= lo /\
          !mem. mem_agree_outside tf.t_mem z.vs_memory mem ==> val_in_memory rt val (w2n w) mem) /\
      (!t' op'. (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs))) = StackValue t' op' /\
         ~is_word_type (post_value_type cenv (IfExp t c a b)) ==>
         ptr_buf_ok cenv (IfExp t c a b) op' Gz z) /\
      (!t' p. (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t (((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs))) = LocatedValue t' p /\
         p.ptr_location = LocMemory ==> ptr_buf_ok cenv (IfExp t c a b) p.ptr_operand Gz z) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 Gz tf /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules (IfExp t c a b))
        cenv cx s0 tn0 z tf)
Proof
  strip_tac >>
  reverse (Cases_on `?H0. valid_horizon cx st0 H0 tr`)
  >- (qexistsl_tac [`ARB`,`ARB`,`ARB`] >> fs[]) >>
  pop_assum (qx_choose_then `H0` assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H tr ==> _`
    (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `?w. eval_operand op u = SOME w` by
    (qpat_assum `expr_post H0 _ _ _ _ e _ _ _ _ _ _ _ u` mp_tac >>
     simp[NoAsms, expr_post_def, expr_val_rel_def] >> metis_tac[]) >>
  `sa.cs_next_var <= sc.cs_next_var /\ sa.cs_next_id <= sc.cs_next_id` by decide_tac >>
  `ghost_kept_at lo cenv es sa G0 tn0 s0 G tn` by
    (drule_all bodyFullIfExpFinishTheory.ifexp_arm_kept >> simp[]) >>
  `!H. valid_horizon cx st0 H tr ==> ghost_inv_at (DF H) lo d cenv cx ee G tn u` by
    (gen_tac >> strip_tac >> qpat_assum `!H. valid_horizon _ _ H tr ==> _` drule >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (BETA_RULE (Q.ISPEC `\H. valid_horizon cx st0 H tr`
    (Q.GEN `ok` bodyFullIfExpFinishTheory.ifexp_result_merge_origin_ptr))) >>
  (impl_tac >- (simp[] >> metis_tac[])) >>
  disch_then (qx_choose_then `q` (qx_choose_then `Gz` (qx_choose_then `tf` strip_assume_tac))) >>
  qabbrev_tac `p = update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts` >>
  `(q with vs_vars := p.vs_vars) = p` by
    (qpat_assum `(q with vs_vars := _) = p` mp_tac >>
     simp[NoAsms, Abbr `p`, update_var_def]) >>
  qabbrev_tac `z = jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q)` >>
  qexistsl_tac [`z`,`Gz`,`tf`] >>
  gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H tr ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
    drule >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H tr ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    drule >> strip_tac >>
  `z.vs_current_bb = xl /\ z.vs_inst_idx = 0` by simp[Abbr `z`, jump_to_def] >>
  `z.vs_allocas = u.vs_allocas /\ z.vs_alloca_next = u.vs_alloca_next /\
   z.vs_memory = u.vs_memory` by
    (qpat_assum `(q with vs_vars := p.vs_vars) = p` (fn th =>
       mp_tac (AP_TERM ``\s:venom_state. (s.vs_allocas,s.vs_alloca_next,s.vs_memory)`` th)) >>
     simp[Abbr `z`, Abbr `p`, jump_to_def, update_var_def, COND_RAND, COND_RATOR]) >>
  `!x. not_fresh_at sy x ==> lookup_var x z = lookup_var x (update_var rv w u)` by
    (simp[Abbr `z`, jump_to_def, lookup_var_def, COND_RAND, COND_RATOR] >>
     qpat_assum `!x. not_fresh_at sy x ==> lookup_var x q = _` mp_tac >>
     simp[NoAsms, lookup_var_def]) >>
  `lookup_var rv z = SOME w` by
    (qpat_assum `!x. not_fresh_at sy x ==> lookup_var x z = _` drule >>
     simp[lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `!x. not_fresh_at sa x ==> lookup_var x z = lookup_var x u` by
    (rpt strip_tac >>
     `not_fresh_at sy x /\ x <> rv` by metis_tac[freshWritesTheory.not_fresh_at_mono] >>
     qpat_assum `!x. not_fresh_at sy x ==> lookup_var x z = _` drule >>
     simp[lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `alloca_history func z` by
    (irule allocaHistoryTheory.alloca_history_jump >> simp[] >>
     qexists_tac `u` >> simp[]) >>
  qabbrev_tac `bare = if is_word_type t then StackValue t (Var rv)
                        else LocatedValue t (mk_ptr (Var rv) LocMemory)` >>
  `vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv bare p` by
    (simp[Abbr `p`, Abbr `bare`] >>
     irule (SRULE [exprSimVVFrameTheory.rest_word_vv_post_jump]
       exprSimIfExpTheory.ifexp_root_finish_post) >>
     simp[] >> conj_tac >- metis_tac[] >>
     qexistsl_tac [`cop`,`e`,`es1`,`lbl`,`op`,`s1`,`sc`,`sd`,`tt`,`v1`] >>
     simp[]) >>
  `vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv bare q` by
    (irule exprSimIfExpTheory.ifexp_root_merge_post >>
     conj_tac >- (Cases_on `is_word_type t` >> simp[Abbr `bare`, vv_refs_def, mk_ptr_def]) >>
     simp[] >> qexistsl_tac [`p`,`rv`,`sy`] >>
     Cases_on `is_word_type t` >>
     fs[Abbr `bare`, Abbr `p`, vv_operand_def, lookup_var_def, mk_ptr_def]) >>
  `vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv
     (if is_word_type t then StackValue t (Var rv)
      else LocatedValue t ((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs)) z` by
    (simp[Abbr `z`, exprSimVVFrameTheory.rest_word_vv_post_jump] >>
     Cases_on `is_word_type t` >> Cases_on `sel` >>
     fs[Abbr `bare`, exprSimVVFrameTheory.rest_word_vv_post_jump] >>
     irule exprSimVVFrameTheory.vv_post_mk_ptr_refs >> simp[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp z)` by
    (qpat_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ z`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [vv_post_def]) >>
     drule stmt_state_rel_allocas_below_fmp >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (IfExp t c a b))
     cenv cx s0 tn0 z tf` by
    (qpat_assum `z.vs_memory = u.vs_memory` (fn mem =>
       qpat_assum `tf.t_mem = tn.t_mem` (fn taint =>
         simp[NoAsms,ctor_immutable_kept_def,mem,taint])) >>
     qpat_assum `ctor_immutable_kept lo _ cenv cx s0 tn0 u tn`
       (ACCEPT_TAC o REWRITE_RULE [ctor_immutable_kept_def])) >>
  `eval_operand (Var rv) z = SOME w` by simp[eval_operand_def] >>
  `op_prov Gz (Var rv) = op_prov G op /\ op_taint tf (Var rv) = op_taint tn op` by
    (qpat_assum `!x. not_fresh_at sy x ==> FLOOKUP Gz x = _ /\ _`
       (qspec_then `rv` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     simp[bodyPtrIfExpAssignFrameTheory.assign_result_taint] >>
     mp_tac (Q.INST [`src` |-> `op`, `out` |-> `rv`, `id` |-> `sd.cs_next_id`,
       `u` |-> `update_var rv w u`] bodyPtrIfExpAssignFrameTheory.assign_result_prov) >>
     simp[ptrDisciplineTheory.op_prov_def]) >>
  `FLOOKUP Gz rv = op_prov G op` by
    fs[ptrDisciplineTheory.op_prov_def] >>
  `ptr_val_ok cx t v (Var rv) Gz tf z` by
    (drule_all bodyPtrIfExpAssignFrameTheory.assign_ptr_val_ok >>
     disch_then (qspecl_then [`rv`,`sd.cs_next_id`,`PG`] mp_tac) >>
     simp[ptr_val_ok_def, ptr_mem_ok_def,
          bodyPtrIfExpAssignFrameTheory.assign_result_prov,
          SRULE [ptrDisciplineTheory.op_prov_def] bodyPtrIfExpAssignFrameTheory.assign_result_prov,
          bodyPtrIfExpAssignFrameTheory.assign_result_taint,
          bodyPtrIfExpAssignFrameTheory.assign_result_value, update_var_def,
          bodyPtrIfExpAssignFrameTheory.assign_taint] >>
     simp[ptrDisciplineTheory.op_prov_def]) >>
  `(~is_word_type t ==> ptr_buf_ok cenv (IfExp t c a b) (Var rv) Gz z)` by
    (strip_tac >>
     `ptr_buf_ok cenv (IfExp t c a b) op G u` by
       (first_x_assum irule >> simp[lowered_value_type_def, expr_type_def]) >>
     drule_all (Q.INST [`e` |-> `IfExp t c a b`]
       bodyPtrIfExpAssignFrameTheory.ifexp_assign_ptr_buf_ok) >>
     disch_then (qspecl_then [`rv`,`sd.cs_next_id`,`PG`] mp_tac) >>
     simp[ptr_buf_ok_def, bodyPtrIfExpAssignFrameTheory.assign_result_value,
          SRULE [ptrDisciplineTheory.op_prov_def] bodyPtrIfExpAssignFrameTheory.assign_result_prov] >>
     simp[ptrDisciplineTheory.op_prov_def]) >>
  `!v. tv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
       vv_own cenv cx t sa sb ee tv
         (LocatedValue t (mk_ptr (Var rv) LocMemory with ptr_refs := merged_refs rs vs)) z \/
       (~expr_writes_ok (\_. F) (IfExp t c a b) /\
        vv_detached_local cenv cx t ee v
          (LocatedValue t (mk_ptr (Var rv) LocMemory with ptr_refs := merged_refs rs vs)) z) \/
       vv_widened_local cenv cx (IfExp t c a b) t ee v
         (LocatedValue t (mk_ptr (Var rv) LocMemory with ptr_refs := merged_refs rs vs)) z` by
    (qx_gen_tac `val0` >> strip_tac >>
     qpat_assum `!v. _ ==> (vv_own _ _ _ sc sd _ _ _ u \/ _)`
       (qspec_then `val0` mp_tac) >> (impl_tac >- simp[]) >>
     disch_then (REPEAT_TCL DISJ_CASES_THEN strip_assume_tac)
     >- (disj1_tac >> irule ifexp_vv_own_assigned_root_frame >>
         qpat_assum `vv_own _ _ _ sc sd _ _ _ u` (irule_at Any) >>
         simp[] >> qexists_tac `sa` >> simp[]) >>
     disj2_tac
     >- (disj1_tac >> simp[] >> irule ifexp_detached_local_assigned_root_frame >>
         qpat_assum `vv_detached_local _ _ _ _ _ _ u` (irule_at Any) >>
         simp[] >> qexists_tac `sa` >> simp[]) >>
     disj2_tac >> irule ifexp_widened_local_assigned_root_frame >>
     qpat_assum `vv_widened_local _ _ _ _ _ _ _ u` (irule_at Any) >>
     simp[] >> qexists_tac `sa` >> simp[]) >>
  qunabbrev_tac `bare` >> Cases_on `is_word_type t` >>
  fs[contextTheory.vv_location_def, post_value_type_def, expr_type_def,
     lowered_value_type_def, mk_ptr_def, ptr_vv_ok_def, ptr_val_ok_def,
     vv_store_bound_def, vv_store_bound_stack_word] >>
  rpt conj_tac
  >~ [`val_store_size _ _ = 0 \/ _`]
  >- (qpat_assum `expr_store_bound cx t v op u`
        (mp_tac o REWRITE_RULE [expr_store_bound_def]) >> simp[]) >>
  rpt strip_tac >> first_assum ACCEPT_TAC
QED

(* Bind the condition's linked outcome, run only the selected arm, then
   transport its value and ghost post through the final jump. *)
Theorem ifexp_vv_full_root_uniform:
  expr_type c = BaseT BoolT /\
  (!e sa sm av op sb es1 u G1 tn1 st0.
    (e = a \/ e = b) /\
    compile_expr cenv ty e sa = (av,sm) /\
    compile_ifexp_arm cenv t (lowered_value_type cenv e) av sm = (op,sb) /\
    fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
    MEM func ctx.ctx_functions /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    local_ptrs_reserved cenv sa /\
    sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
    !gs ee tv z G tn.
      eval_expr cx e (es1 with gas_obs := gs) = (INL tv,ee) /\
      ghost_sites_placed ctx G z /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
      MAP FDOM es1.scopes = MAP FDOM ee.scopes /\
      (!id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
        same_memory_layout cenv (lowered_value_type cenv e) t) /\
      storage_trace_domain cx st0 ee.storage_trace /\
      eval_result_typed (env,cx,ee) tv (Type (expr_type e)) /\
      (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
        cenv.ce_var_type id = SOME root_ty ==>
        evaluate_type (get_tenv cx) root_ty = SOME entry.type) /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        vv_post H ctx func cenv cx e es1 sa sm u ee tv av z /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn z) /\
      vv_store_bound cx (post_value_type cenv e) (lowered_value_type cenv e) ee tv av z /\
      z.vs_current_bb = sm.cs_current_bb /\
      z.vs_inst_idx = LENGTH sm.cs_current_insts /\ ~z.vs_halted /\
      alloca_history func z /\ u.vs_alloca_next <= z.vs_alloca_next /\
      (!v. tv = Value v /\ ~is_word_type (post_value_type cenv e) /\
    ~is_bytestring_type (post_value_type cenv e) ==>
    (vv_own cenv cx (post_value_type cenv e) sa sm ee tv av z \/
     (~expr_writes_ok (\_. F) e /\
      post_value_type cenv e = expr_type e /\
      vv_detached_local cenv cx (post_value_type cenv e) ee v av z) \/
     vv_widened_local cenv cx e (post_value_type cenv e) ee v av z)) /\
      ptr_vv_ok cx (post_value_type cenv e) tv av ee G tn z /\
      (!t' op0. av = StackValue t' op0 /\ ~is_word_type (post_value_type cenv e) ==>
        ptr_buf_ok cenv e op0 G z) /\
      (!t' p. av = LocatedValue t' p /\ p.ptr_location = LocMemory ==>
        ptr_buf_ok cenv e p.ptr_operand G z) /\
      (cenv.ce_is_ctor /\ vv_location av = SOME LocCode ==>
        ?val. read_result cx tv ee = (INL val,ee) /\
          !rt w. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME rt /\
            eval_operand (vv_operand av) z = SOME w ==>
            w2n w + type_memory_size rt <= lo /\
            (!mem. mem_agree_outside tn.t_mem z.vs_memory mem ==>
              val_in_memory rt val (w2n w) mem)) /\
      ghost_kept_at lo cenv es1 sa G1 tn1 u G tn /\
      (!v. read_result cx tv ee = (INL v,ee) ==>
        value_has_type rty v /\
        !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
          value_has_type ptv v) ==>
      ?v z' Gz tf.
        read_result cx tv ee = (INL v,ee) /\
        (!H. valid_horizon cx st0 H ee.storage_trace ==>
          gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
            (z,G,tn) [] (OK z',Gz,tf) /\
          expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op z' /\
          ghost_inv_at (DF H) lo d cenv cx ee Gz tf z') /\
        (~is_word_type t ==>
          vv_at cenv cx t sa sb ee (if expr_type e = t then tv else Value v)
            (LocatedValue t (mk_ptr op LocMemory)) z') /\
        (~is_word_type t ==> !id path. expr_type e = t /\ tv = PlaceR (MemoryPlace id path) ==>
          vv_place_ptr cenv cx ee z' tv (LocatedValue t (mk_ptr op LocMemory))) /\
    (!ctv v. (if expr_type e = t then conditional_result cx
              else \r. bind (read_result cx r) (\v. return (Value v))) tv ee = (INL ctv,ee) /\
      ctv = Value v /\ ~is_word_type t /\ ~is_bytestring_type t ==>
      (vv_own cenv cx t sa sb ee ctv (LocatedValue t (mk_ptr op LocMemory)) z' \/
       (~expr_writes_ok (\_. F) (IfExp t c a b) /\
        vv_detached_local cenv cx t ee v (LocatedValue t (mk_ptr op LocMemory)) z') \/
       vv_widened_local cenv cx (IfExp t c a b) t ee v
          (LocatedValue t (mk_ptr op LocMemory)) z')) /\
        expr_store_bound cx t v op z' /\
        z'.vs_current_bb = sb.cs_current_bb /\
        z'.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func z' /\ u.vs_alloca_next <= z'.vs_alloca_next /\
        ghost_sites_placed ctx Gz z' /\
        ptr_val_ok cx t v op Gz tf z' /\
        (~is_word_type t ==>
          !e'. lowered_value_type cenv e' = t ==> ptr_buf_ok cenv e' op Gz z') /\
        (~is_word_type t ==>
          !rt w. evaluate_type (get_tenv cx) t = SOME rt /\
            eval_operand op z' = SOME w ==>
            type_memory_size rt = 0 \/ w2n w + type_memory_size rt <= z'.vs_alloca_next) /\
        ghost_kept_at lo cenv es1 sa G1 tn1 u Gz tf /\
        ctor_immutable_kept lo [] cenv cx z tn z' tf) /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields (get_tenv cx) /\
  (!name fields.
     FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
     ALL_DISTINCT (MAP FST fields) /\
     EVERY (\(fname,fty,sz). !tv.
       evaluate_type (get_tenv cx) fty = SOME tv ==> sz = type_memory_size tv)
       fields) /\
  (!ty' tvt. evaluate_type (get_tenv cx) ty' = SOME tvt ==>
     type_memory_bytes cenv ty' = type_memory_size tvt) /\
  (!tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ ~is_word_type t ==>
     type_memory_size tvt < 2 ** 64) /\
  evaluate_type (get_tenv cx) t = SOME rty /\
  expr_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx (BaseT BoolT) c es /\
  (!gs v es1.
     bind (eval_expr cx c) (read_result cx) (es with gas_obs := gs) =
       (INL v,es1) ==>
     expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty a es1 /\
     expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty b es1 /\
     (!e gs' raw ee. (e = a \/ e = b) /\
       eval_expr cx e (es1 with gas_obs := gs') = (INL raw,ee) ==>
       eval_result_typed (env,cx,ee) raw (Type (expr_type e)) /\
       (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
         cenv.ce_var_type id = SOME root_ty ==>
         evaluate_type (get_tenv cx) root_ty = SOME entry.type)) /\
     !e gs' v' es2.
       (e = a \/ e = b) /\
       bind (eval_expr cx e) (read_result cx) (es1 with gas_obs := gs') =
         (INL v',es2) ==>
       value_has_type rty v' /\
       !ptv. evaluate_type (get_tenv cx) (post_value_type cenv e) = SOME ptv ==>
             value_has_type ptv v') ==>
  expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func) cenv cx ty (IfExp t c a b) es
Proof
  strip_tac >> rewrite_tac[expr_vv_sim_full_def] >> rpt strip_tac >>
  `!ty' e. gas_shadow_compiles (compile_expr cenv ty' e)
      (compile_expr (gas_shadow_env T cenv) ty' (gas_shadow_expr e))` by
    (rpt gen_tac >> irule gas_shadow_stmt_compile_expr_env) >>
  `!ty' e. gas_shadow_compiles (lower_value compile_expr cenv ty' e)
      (lower_value compile_expr (gas_shadow_env T cenv) ty' (gas_shadow_expr e))` by
    (rpt gen_tac >> irule gas_shadow_stmt_lower_value_env) >>
  `!rt at av. gas_shadow_compiles (compile_ifexp_arm cenv rt at av)
      (compile_ifexp_arm (gas_shadow_env T cenv) rt at av)` by
    simp[gasShadowCompileConvertTheory.gas_shadow_compiles_ifexp_arm] >>
  drule_all bodyFullIfExpShadowTheory.ifexp_shadow_code_layout >>
  disch_then (assume_tac o GEN_ALL) >>
  `?cop sc shadow_sc.
    lower_value compile_expr cenv (BaseT BoolT) c sa = (cop,sc) /\
    lower_value compile_expr (gas_shadow_env T cenv) (BaseT BoolT)
      (gas_shadow_expr c) shadow_sa = (cop,shadow_sc) /\
    gas_shadow_state sc shadow_sc /\ fn_has_code sa sc func /\
    fn_has_code shadow_sa shadow_sc shadow_func` by
    (qpat_assum `!sel. ?cop. _` (qspec_then `T` strip_assume_tac) >>
     qexistsl [`cop`,`sc`,`shadow_sc`] >> simp[]) >>
  `gas_admissible (bind (eval_expr cx c) (read_result cx)) expr_res_ok es` by
    metis_tac[exprSimIfExpTheory.ifexp_root_condition_admissible] >>
  qpat_x_assum `expr_sim_full F _ _ _ _ c _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`sc`,`shadow_sa`,`shadow_sc`,`cop`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  rewrite_tac[exprSimIfExpTheory.ifexp_root_eval_forced] >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ condQ condR` >>
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ finalQ finalR` >>
  irule gas_outcome_full_mods_bind_all_path >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      qexistsl [`mid`,`t'`,`v`] >> gvs[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind _ _)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_bind,
       vyperStorageTraceTheory.evaluate_storage_trace_frame,
       vyperStorageTraceTheory.storage_trace_frame_read_result]
  >- (gen_tac >> BETA_TAC >> MATCH_ACCEPT_TAC ifexp_eval_cont_frame) >>
  qexists `\H res ee G tn z. condQ H res ee G tn z /\ ~z.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ condQ condR` (irule_at Any) >>
      conj_tac >- simp[] >> simp[Abbr `condR`] >> rpt strip_tac >>
      Cases_on `res` >- fs[expr_exit_def] >>
      qpat_assum `halt_exit H cx ee (INR y) r`
        (assume_tac o REWRITE_RULE [halt_exit_def]) >>
      qexists `y` >> simp[Abbr `finalR`, halt_exit_def] >>
      ONCE_REWRITE_TAC [INST_TYPE [beta |-> ``:value``]
        stmtSimPropsTheory.expr_exit_INR_type] >> simp[]) >>
  suspend "condition_success"
QED

Resume ifexp_vv_full_root_uniform[condition_success]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`z`] >>
  BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> condQ _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  simp[Abbr `condQ`] >> BETA_TAC >> strip_tac >>
  rule_assum_tac BETA_RULE >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?v. _) /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `res = INL _` SUBST_ALL_TAC >>
  disj1_tac >> qexists `v` >> simp[] >>
  `bind (eval_expr cx c) (read_result cx)
     (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL v,mid)` by
    (`mid with gas_obs := [] = mid` by
       (Cases_on `mid` >> gvs (TypeBase.updates_of ``:evaluation_state``)) >>
     qpat_assum `!tail. bind _ _ _ = _` (qspec_then `[]` mp_tac) >>
     pure_rewrite_tac [listTheory.APPEND_NIL] >>
     disch_then assume_tac >> fs[]) >>
  drule_all exprSimIfExpTheory.ifexp_root_condition_bool >> strip_tac >>
  qpat_x_assum `v = BoolV _` SUBST_ALL_TAC >>
  qpat_assum `!sel. ?cop. _` (qspec_then `sel` strip_assume_tac) >>
  `cop' = cop /\ sc' = sc /\ shadow_sc' = shadow_sc` by
    (qpat_x_assum `lower_value compile_expr cenv (BaseT BoolT) c sa = (cop',sc')` mp_tac >>
     qpat_x_assum `lower_value compile_expr _ (BaseT BoolT) (gas_shadow_expr c) shadow_sa = (cop',shadow_sc')` mp_tac >> simp[]) >>
  qpat_x_assum `cop' = cop` SUBST_ALL_TAC >>
  qpat_x_assum `sc' = sc` SUBST_ALL_TAC >>
  qpat_x_assum `shadow_sc' = shadow_sc` SUBST_ALL_TAC >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (z,G1,tn1) [] (OK (jump_to (if sel then tl else el) z),G1,tn1)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?v. _) /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     `allocas_from lo z` by fs[ghost_inv_at_def] >>
     `op_taint tn1 cop = {}` by
       fs[ptr_val_ok_def, is_word_type_def] >>
     drule_all ifexp_root_jnz_origin_path >> simp[]) >>
  `(!gs v es1. bind (eval_expr cx c) (read_result cx) (es with gas_obs := gs) =
      (INL v,es1) ==> expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx ty (if sel then a else b) es1)` by
    (Cases_on `sel` >> simp[] >> metis_tac[]) >>
  `expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
        cenv cx ty (if sel then a else b) mid` by metis_tac[] >>
  `(!gs raw ee. eval_expr cx (if sel then a else b)
       (mid with gas_obs := gs) = (INL raw,ee) ==>
       eval_result_typed (env,cx,ee) raw
         (Type (expr_type (if sel then a else b))) /\
       (!id entry root_ty. lookup_scopes id ee.scopes = SOME entry /\
         cenv.ce_var_type id = SOME root_ty ==>
         evaluate_type (get_tenv cx) root_ty = SOME entry.type))` by
    (qpat_assum `!gs v es1. bind (eval_expr cx c) (read_result cx)
       (es with gas_obs := gs) = (INL v,es1) ==> _ /\ _`
       (qspecl_then [`gas_explicit marks s0.vs_gas_readings`,`BoolV sel`,`mid`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     strip_tac >>
     qpat_x_assum `!e gs raw ee. _ ==> eval_result_typed _ _ _ /\ _`
       (qspec_then `if sel then a else b` mp_tac) >>
     Cases_on `sel` >> simp[]) >>
  `(!gs v ee. bind (eval_expr cx (if sel then a else b)) (read_result cx)
       (mid with gas_obs := gs) = (INL v,ee) ==>
       value_has_type rty v /\
       !ptv. evaluate_type (get_tenv cx) (post_value_type cenv (if sel then a else b)) = SOME ptv ==>
         value_has_type ptv v)` by
    (qpat_assum `!gs v es1. bind (eval_expr cx c) (read_result cx)
       (es with gas_obs := gs) = (INL v,es1) ==> _ /\ _`
       (qspecl_then [`gas_explicit marks s0.vs_gas_readings`,`BoolV sel`,`mid`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     strip_tac >>
     qpat_x_assum `!e gs v ee. _ ==> value_has_type rty v /\ _`
       (qspec_then `if sel then a else b` mp_tac) >>
     Cases_on `sel` >> simp[]) >>
  qabbrev_tac `arm_action = \raw.
    if expr_type (if sel then a else b) = t then conditional_result cx raw
    else bind (read_result cx raw) (\v. return (Value v))` >>
  `gas_admissible (bind (eval_expr cx (if sel then a else b)) arm_action)
      expr_vv_res_ok mid` by
    (drule_all exprSimIfExpTheory.ifexp_root_branch_admissible >>
     `mid with gas_obs := [] = mid` by
       (Cases_on `mid` >> gvs (TypeBase.updates_of ``:evaluation_state``)) >>
     simp[Abbr `arm_action`]) >>
  `storage_trace_frame (bind (eval_expr cx (if sel then a else b)) arm_action)` by
    (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[vyperStorageTraceTheory.evaluate_storage_trace_frame,
          ifexp_eval_arm_frame, Abbr `arm_action`]) >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cenv.ce_modules cx st0
     (bind (eval_expr cx (if sel then a else b)) arm_action)
     (mid,z,G1,tn1)
     finalQ finalR` suffices_by (Cases_on `sel` >> simp[Abbr `arm_action`]) >>
  irule augassign_zero_prefix_guarded_mods >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`G1`,`jump_to (if sel then tl else el) z`,`tn1`] >>
  simp[] >>
  suspend "selected_arm"
QED

Resume ifexp_vv_full_root_uniform[selected_arm]:
  `gas_origin_ptr_path F
     (DF (storage_trace_horizon mid.storage_trace),lo,
      gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     (z,G1,tn1) [] (OK (jump_to (if sel then tl else el) z),G1,tn1)` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ (z,G1,tn1) [] _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[]) >>
  `!i. active_inst func i (jump_to (if sel then tl else el) z) ==>
       frag_reachable ctx func s0 func i (jump_to (if sel then tl else el) z)` by
    (rpt strip_tac >> irule ifexp_selected_entry_reachable >>
     qpat_assum `compile_expr cenv ty (if sel then a else b) se = (av,sea)` (irule_at Any) >>
     qpat_assum `compile_ifexp_arm cenv t _ av sea = (aop,sx)` (irule_at Any) >>
     qpat_assum `emit_inst ASSIGN [aop] [rv] sx = ((),sy)` (irule_at Any) >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ (s0,G0,tn0) marks _`
       (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (irule_at Any) >> simp[]) >>
  `!fn inst s. frag_reachable ctx func (jump_to (if sel then tl else el) z) fn inst s ==>
       dalloca_fmp_headroom inst s` by
    (qx_genl_tac [`afn`,`inst`,`u0`] >> strip_tac >>
     qpat_assum `!fn inst s. frag_reachable ctx func s0 fn inst s ==> _` irule >>
     qexists_tac `afn` >>
     irule contextRawReachableTheory.frag_reachable_trans >>
     qpat_assum `frag_reachable ctx func (jump_to (if sel then tl else el) z) afn inst u0`
       (irule_at Any) >> first_assum ACCEPT_TAC) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp (jump_to (if sel then tl else el) z))` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp z` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[jump_to_def, ptrDisciplineTheory.allocas_below_fmp_def] >> metis_tac[]) >>
  `arm_action =
    (if expr_type (if sel then a else b) = t then conditional_result cx
     else \r. bind (read_result cx r) (\v. return (Value v)))` by
    simp[Abbr `arm_action`, FUN_EQ_THM, COND_RATOR] >>
  qpat_assum `arm_action = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[Abbr `finalR`] >>
  irule ifexp_outcome_zero_suffix_framed_mods >>
  irule_at Any (Q.INST [`t` |-> `t`, `c` |-> `c`, `a` |-> `a`, `b` |-> `b`]
    ifexp_arm_conditional_from_step_refs) >>
  qpat_assum `compile_expr cenv ty (if sel then a else b) se = (av,sea)` (irule_at Any) >>
  qpat_assum `compile_expr _ _ (gas_shadow_expr _) shadow_se = _`
    (irule_at Any) >>
  qpat_assum `expr_vv_sim_full F _ _ _ _ (if sel then a else b) mid` (irule_at Any) >>
  qexistsl [`sx`,`rty`,`aop`,`env`,`c`,`b`,`a`] >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono, arithmeticTheory.LESS_EQ_TRANS] >>
  simp[] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `!e sa sm av op sb es1 u G1 tn1 st0. _` mp_tac >>
      simp[] >> disch_then irule >> simp[] >>
      Cases_on `sel` >> fs[] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qexists_tac `gs` >> first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `arm_action = _` (fn th => REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  conj_tac
  >- (simp[bodyMemoryDefsTheory.return_buf_frame_jump_to] >>
      irule bodyMemoryDefsTheory.return_buf_frame_frame >>
      qexistsl [`cenv`,`s0`,`sa`] >> simp[] >>
      qpat_x_assum `expr_post _ _ _ _ _ c _ _ _ _ _ _ _ z` mp_tac >>
      simp[expr_post_def]) >>
  conj_tac
  >- (irule allocaHistoryTheory.alloca_history_jump >>
      simp[jump_to_def] >> qexists `z` >> simp[]) >>
  conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?v. _) /\ _`
        (qspec_then `H` mp_tac) >>
      simp[] >> strip_tac >>
      `stmt_state_rel H ctx func cenv cx mid z /\
       storage_well_formed_on cx mid (FST H)` by fs[expr_post_def] >>
      simp[ifexp_ghost_inv_at_jump,
           exprLoweringPropsTheory.stmt_state_rel_jump_to]) >>
  simp[jump_to_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- fs[] >>
  suspend "finish"
QED

Resume ifexp_vv_full_root_uniform[finish]:
  qx_genl_tac [`res`,`ee`,`Gf`,`tnf`,`u`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> ?tv v. _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules c)
     cenv cx s0 tn0 (jump_to (if sel then tl else el) z) tn1` by
    (qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules c)
       cenv cx s0 tn0 z tn1` mp_tac >>
     simp[NoAsms, ctor_immutable_kept_def, jump_to_def]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (IfExp t c a b))
     cenv cx s0 tn0 u tnf` by
    (irule ctor_immutable_kept_accesses_mono >>
     qexists `expr_accesses cenv.ce_modules c ++
              expr_accesses cenv.ce_modules (if sel then a else b)` >>
     reverse conj_tac >-
       (irule ctor_immutable_kept_append >>
        qexistsl [`jump_to (if sel then tl else el) z`,`tn1`] >>
        rpt conj_tac >>
        asm_rewrite_tac [] >>
         qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules
             (if sel then a else b)) cenv cx _ tn1 u tnf` mp_tac >>
         simp[jump_to_def]) >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `sel` >>
     simp[vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperTypeCallGraphTheory.int_calls_expr_def,
          listTheory.MEM_APPEND, listTheory.MEM_nub, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
     metis_tac[]) >>
  simp[NoAsms, Abbr `finalQ`] >>
  qpat_assum `res = INL tv` (fn th => rewrite_tac[th]) >>
  qpat_assum `vv = _` (fn th => rewrite_tac[th]) >>
  simp[NoAsms, expr_type_def] >>
  `sea.cs_next_var <= sx.cs_next_var` by
    (qspecl_then [`cenv`,`t`,`lowered_value_type cenv (if sel then a else b)`,`av`,`sea`]
       mp_tac exprLoweringPropsTheory.ci_mono_compile_ifexp_arm >>
     simp[exprLoweringPropsTheory.ci_mono_def]) >>
  `sx.cs_next_var <= sy.cs_next_var /\ sx.cs_next_id <= sy.cs_next_id` by
    (qpat_assum `emit_inst ASSIGN [aop] [rv] sx = ((),sy)`
       (mp_tac o MATCH_MP emitHelperPropsTheory.emit_inst_extends) >> simp[]) >>
  `sa.cs_next_var <= sy.cs_next_var /\ not_fresh_at sy rv` by
    (`sa.cs_next_var <= sy.cs_next_var` by decide_tac >>
     simp[] >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sx` >> simp[]) >>
  `EVERY (\r. IS_SOME (eval_operand r u))
    (if sel then pad_refs (Lit 0w) n trefs else pad_refs (Lit 0w) n erefs)` by
    (simp[ifexp_selected_pad_refs_defined] >>
     Cases_on `sel` >> gvs[eval_operand_def]) >>
  qpat_x_assum `n = MAX _ _` SUBST_ALL_TAC >>
  qpat_x_assum `sb.cs_current_bb = xl` (SUBST_ALL_TAC o SYM) >>
  `MAP FDOM mid.scopes = MAP FDOM es.scopes` by
    (qpat_x_assum `expr_post _ _ _ _ _ c _ _ _ _ _ _ _ z` mp_tac >>
     simp[expr_post_def, locals_kept_def]) >>
  `(if sel then
       if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp)
     else sy = s13 /\ sjmp = s13a)` by
    (Cases_on `sel` >> fs[]) >>
  `(if is_word_type t then tx = sb.cs_current_bb
     else ?sm sm' sm''. sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
       merge_then_edge vs (pad_refs (Lit 0w) (MAX (LENGTH trefs) (LENGTH erefs)) trefs) sm =
         ((),sm') /\ emit_inst JMP [Label sb.cs_current_bb] [] sm' = ((),sm'') /\
       fn_has_code sm sm' func /\ fn_has_code sm' sm'' func)` by
    (Cases_on `is_word_type t` >> fs[] >>
     qexistsl_tac [`sm`,`sm'`,`sm''`] >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM ee.scopes` by
    (qpat_assum `MAP FDOM mid.scopes = MAP FDOM es.scopes` (fn same =>
       qpat_assum `MAP FDOM mid.scopes = MAP FDOM ee.scopes`
         (ACCEPT_TAC o TRANS (SYM same)))) >>
  `!refs. vv_location (if is_word_type t then StackValue t (Var rv)
      else LocatedValue t ((mk_ptr (Var rv) LocMemory) with ptr_refs := refs)) <> SOME LocCode` by
    (gen_tac >> Cases_on `is_word_type t` >> simp[contextTheory.vv_location_def, mk_ptr_def]) >>
  qpat_assum `!refs. vv_location (if _ then _ else _) <> SOME LocCode` (fn loc =>
    simp[NoAsms, expr_type_def,loc] >>
    irule (CONV_RULE (RAND_CONV
      (SIMP_CONV (srw_ss() ++ numSimps.ARITH_ss) [post_value_type_def,expr_type_def,loc]))
      ifexp_arm_finish_vv_family)) >>
  simp[] >>
  conj_tac >- metis_tac[] >>
  qexistsl [`G1`,`cop`,`IfExp t c a b`,`mid`,`if sel then tl else el`,
    `aop`,`sc`,`s13`,`s13a`,`se`,`sx`,`sel`,`sjmp`,`sy`,`sz`,`tn1`,
    `pad_refs (Lit 0w) (MAX (LENGTH trefs) (LENGTH erefs)) erefs`,
    `z`,`tx`,`BoolV sel`] >>
  simp[jump_to_def, expr_type_def, exprSimIfExpTheory.ifexp_pad_refs_lengths] >>
  qx_gen_tac `H` >> strip_tac >>
  `valid_horizon cx st0 H mid.storage_trace` by metis_tac[] >>
  `storage_trace_frame (bind (eval_expr cx c) (read_result cx))` by
    (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (drule_all vyperStorageFootprintTheory.valid_horizon_frame >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> (?v. _) /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> ?tv v. _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx mid z` by
    (qpat_assum `expr_post H _ _ _ _ c _ _ _ _ _ _ _ z`
       (mp_tac o MATCH_MP exprSimWordArgsTheory.expr_post_state) >> simp[]) >>
  gvs[] >>
  qpat_x_assum `z.vs_current_bb = _` (fn th => rewrite_tac[GSYM th]) >>
  simp[GSYM jump_to_def, exprLoweringPropsTheory.stmt_state_rel_jump_to]
QED

Finalise ifexp_vv_full_root_uniform
