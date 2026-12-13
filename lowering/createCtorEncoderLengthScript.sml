Theory createCtorEncoderLength
Ancestors
  bodyFullExtCallDirectEncode bodyFullExtCallDirectRow bodyFullExtCallPosList
  bodyFullExtCallDirectState abiEncodeSnapshotOperandProps abiEncodeValuesMetadata abiEncodeValuesRun
  exprSimHyps assignPlaceOperandFacts exprSafeOperand abiBuiltinAllocation
  abiEncodeArgsCase entryDecodeStaticProps abiDecoderMembers vyperABIRoundtrip
  exprBodyPreProps context emitHelper loweringShapeRules aggregateEvaluatedLayout
  vyperTypeArgFits emitHelperProps exprLowering loweringPosts exprSimWordArgs
  compileEnv contractABI vyperABI vyperValue fragGasOriginPtr
  vyperStorageTrace venomState venomInst list rich_list pair arithmetic
  stateRelProj loweringStateRelDefs bodyPtrDefs logStoreDataOriginPtr
  ghostObservationPtr exprSimProps valueEncodingTyping
Libs pairLib horizonTypeLib

Theorem ctor_encoder_physical_size[local]:
  expr_body_pre ce cx env e es /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME ann ==>
  type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv /\
  type_memory_size tv < 2**64 /\
  (~is_word_type (lowered_value_type ce e) ==> ~is_word_type (expr_type e))
Proof
  strip_tac >>
  `type_memory_bytes ce (lowered_value_type ce e) = type_memory_size tv` by
    metis_tac[expr_sim_inv_memory_size, exprBodyPrePropsTheory.expr_body_pre_static_facts] >>
  drule expr_body_pre_lowered_fits >> strip_tac >>
  `is_word_type (lowered_value_type ce e) = is_word_type (expr_type e)` by
    metis_tac[arg_type_fits_word_type] >>
  asm_rewrite_tac[] >> Cases_on `is_word_type (expr_type e)` >> gvs[]
  >- (`type_memory_bytes ce (lowered_value_type ce e) = 32` by
        metis_tac[word_type_dec_sizes] >> gvs[] >> decide_tac) >>
  drule_all expr_body_pre_copy_ok >> strip_tac >>
  drule (cj 1 abi_args_fits_memory_bytes) >>
  disch_then (qspec_then `ce` mp_tac) >> simp[] >>
  qpat_x_assum `type_memory_size ann < _` mp_tac >> simp[] >> decide_tac
QED

Theorem ctor_positional_row_at[local]:
  extcall_positional_post keep DF lo d ctx func ce cx env [] args svs sa se es s0 G0 tn0
    H (INL vs) ee G tn s ==>
  !i e sv v. i < LENGTH args /\ e = EL i args /\ sv = EL i svs /\ v = EL i vs ==>
  stmt_state_rel H ctx func ce cx ee s /\
  expr_sim_inv_mods ce.ce_modules ce cx env ee /\
  vv_storage_live H cx sv ee s /\
  ?si sm ss vv raw copy.
    compile_expr ce (expr_type e) e si = (vv,sm) /\
    compile_snapshot_vv ce copy (ext_call_arg_value (lowered_value_type ce e) vv) sm = (sv,ss) /\
    local_ptrs_reserved ce si /\ sm.cs_next_var <= se.cs_next_var /\
    sm.cs_next_id <= se.cs_next_id /\ ss.cs_next_var <= se.cs_next_var /\
    ss.cs_next_id <= se.cs_next_id /\
    (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x) /\
    (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at si x) /\
    ((?tag op. sv = StackValue tag op) \/
     (?p. sv = LocatedValue (lowered_value_type ce e) p /\
          ~is_word_type (lowered_value_type ce e) /\ p.ptr_location = LocMemory) \/
     (?p. sv = LocatedValue (lowered_value_type ce e) p /\
          ~is_word_type (lowered_value_type ce e) /\ p.ptr_location <> LocMemory /\
          lowered_value_type ce e = expr_type e /\ sv = vv)) /\
    read_result cx raw ee = (INL v,ee) /\
    vv_holds ce cx (lowered_value_type ce e) raw sv ee s /\
    vv_at ce cx (lowered_value_type ce e) si ss ee raw sv s /\
    ptr_vv_ok cx (lowered_value_type ce e) raw sv ee G tn s /\
    vv_store_bound cx (lowered_value_type ce e) (lowered_value_type ce e) ee raw sv s /\
    ((case sv of StackValue tag op => ~is_word_type (lowered_value_type ce e)
               | LocatedValue tag p => p.ptr_location = LocMemory) ==>
     ptr_buf_ok ce e (vv_operand sv) G s)
Proof
  simp_tac bool_ss [extcall_positional_post_def, sumTheory.INL_11] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `LIST_REL _ (ZIP (args,svs)) vs`
    (qspec_then `i` mp_tac o cj 2 o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  simp[LENGTH_ZIP, EL_ZIP] >>
  disch_then (CONJUNCTS_THEN2
    (qx_choosel_then [`si`,`sm`,`ss`,`vv`,`raw`,`copy`]
       (MAP_EVERY assume_tac o CONJUNCTS))
    (MAP_EVERY assume_tac o CONJUNCTS)) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [`si`,`sm`,`ss`,`vv`,`raw`,`copy`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  Cases_on `EL i svs` >> gvs[vv_operand_def]
QED

Theorem abi_encode_saved_ctor_row_frame:
  extcall_positional_post keep DF lo d ctx func ce cx env [] args svs sa se es s0 G0 tn0
    H (INL vs) ee G tn s /\
  valid_horizon cx st0 H ee.storage_trace /\
  abi_encode_saved_state ctx func ce cx st0 ee DF lo d se s G tn
    shared pbase capacity root dst dst_offset prefix a u Gu tu /\
  i < LENGTH args /\ e = EL i args /\ sv = EL i svs /\ v = EL i vs /\
  ce.ce_is_ctor /\ vv_location sv = SOME LocCode /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tv /\ value_has_type tv v ==>
  (!op. ce.ce_imm_alloca = SOME op ==> eval_operand op u = eval_operand op s) /\
  (!base w.
    (case ce.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) = SOME base /\
    eval_operand (vv_operand sv) s = SOME w ==>
    mem_bytes_at (w2n (base + w)) (type_memory_size tv) u.vs_memory =
      mem_bytes_at (w2n (base + w)) (type_memory_size tv) s.vs_memory /\
    w2n w + type_memory_size tv <= lo /\
    (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
      val_in_memory tv v (w2n (base + w)) mem))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `extcall_positional_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [extcall_positional_post_def, sumTheory.INL_11]) >>
  qpat_assum `LIST_REL _ (ZIP (args,svs)) vs`
    (qspec_then `i` mp_tac o cj 2 o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  simp[LENGTH_ZIP, EL_ZIP] >>
  disch_then (assume_tac o List.last o CONJUNCTS) >>
  qpat_x_assum `abi_encode_saved_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [abi_encode_saved_state_def]) >>
  `immutable_base_zero ce s /\ immutable_base_zero ce u` by
    (conj_tac
     >- (qpat_assum `stmt_state_rel H ctx func ce cx ee s`
           (ACCEPT_TAC o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero)) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> stmt_state_rel _ _ _ ce _ ee u /\ _`
       (qspec_then `H` (drule_then
         (ACCEPT_TAC o MATCH_MP stateRelProjTheory.stmt_state_rel_immutable_base_zero o CONJUNCT1)))) >>
  fs[immutable_base_zero_def] >>
  qx_genl_tac [`imm_base`, `w`] >> strip_tac >>
  `imm_base = 0w` by (Cases_on `ce.ce_imm_alloca` >> fs[]) >>
  qpat_x_assum `imm_base = 0w` SUBST_ALL_TAC >>
  `w2n w + type_memory_size tv <= lo /\
    (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
      val_in_memory tv v (w2n w) mem)` by
    (qpat_assum `vv_location (EL i svs) = SOME LocCode ==> !rt w. _` (fn row =>
       qpat_assum `sv = EL i svs` (fn eq =>
         qpat_assum `vv_location sv = SOME LocCode`
           (mp_tac o Q.SPECL [`tv`, `w`] o MATCH_MP row o REWRITE_RULE [eq]))) >>
     qpat_assum `e = EL i args` (fn eq =>
       qpat_assum `evaluate_type _ (lowered_value_type ce e) = SOME tv`
         (fn ty => simp[REWRITE_RULE [eq] ty]))) >>
  simp_tac (srw_ss()) [wordsTheory.WORD_ADD_0] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule logStoreDataOriginPtrTheory.mem_agree_outside_window >>
      qexists_tac `{j | lo <= j}` >>
      simp[mem_agree_outside_def] >> decide_tac)
  >~ [`type_memory_size tv + w2n w <= lo`] >- decide_tac >>
  qpat_x_assum `v = EL i vs` SUBST_ALL_TAC >>
  `val_wf tv (EL i vs)` by
    metis_tac[valueEncodingTypingTheory.value_has_type_val_wf] >>
  `val_footprint tv (EL i vs) <= type_memory_size tv` by
    (irule LESS_EQ_TRANS >> qexists_tac `val_store_size tv (EL i vs)` >>
     simp[exprSimPropsTheory.val_footprint_le_store_size,
          exprSimPropsTheory.val_store_size_le]) >>
  match_mp_tac (Q.SPECL
    [`tn.t_mem`, `tu.t_mem`, `s.vs_memory`, `u.vs_memory`, `{j | lo <= j}`, `tv`, `EL i vs`, `w2n w`]
    ghostObservationPtrTheory.robust_val_in_memory_exterior_no_new_taint) >>
  simp_tac (srw_ss()) [arithmeticTheory.NOT_LESS_EQUAL] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >>
  FIRST [decide_tac,
    FIRST [rename1 `mem_bytes_at j 1 u.vs_memory = _`,
           rename1 `j IN tn.t_mem`] >>
    qpat_assum `!j. j < lo ==> mem_bytes_at j 1 u.vs_memory = _ /\ _`
      (qspec_then `j` mp_tac) >>
    simp[]]
QED

(* The saved list is evaluated in s; the encoder cursor and destination
   evolve from u. The destination may be anywhere in the output allocation. *)
Theorem ctor_encoder_length_witness:
  body_inv tops ctx ce cx /\
  (!e. MEM e args ==> ?es'. expr_body_pre ce cx env e es') /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    extcall_positional_post keep DF lo d ctx func ce cx env [] args svs sa se es s0 G0 tn0
      H (INL vs) ee G tn s) /\
  (?H. valid_horizon cx st0 H ee.storage_trace) /\
  (!H. dead_lo_ok H (DF H) lo ce cx) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
  (!i. i < LENGTH args ==> ?tv ann.
    evaluate_type (get_tenv cx) (lowered_value_type ce (EL i args)) = SOME tv /\
    evaluate_type (get_tenv cx) (expr_type (EL i args)) = SOME ann /\
    value_has_type tv (EL i vs)) /\
  rows = ZIP (svs,MAP (lowered_value_type ce) args) /\
  ats = vyper_to_abi_types (get_tenv cx) (MAP (lowered_value_type ce) args) /\
  vyper_to_abi_list (get_tenv cx) (MAP (lowered_value_type ce) args) vs = SOME avs /\
  LIST_REL (\row at. abi_embedded_static_size ce.ce_struct_fields (SND row) =
    abi_member_head_size at) rows ats /\
  LIST_REL abi_encoder_layout_valid ats avs /\
  bytes = enc (Tuple ats) (ListV avs) /\ LENGTH bytes <= capacity-dst_offset /\
  abi_encode_saved_state ctx func ce cx st0 ee DF lo d se s G tn
    shared pbase capacity root dst dst_offset prefix st u Gu tu /\
  local_ptrs_reserved ce se /\ fn_inst_ids_distinct func /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at se x) /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\ inst.inst_id = shared /\
  inst.inst_outputs = [root] /\ not_local_ptr ce ee.scopes root /\
  compile_abi_encode_values_to_buf ce (Var dst) rows st = (alen,en) /\
  fn_has_code st en func ==>
  ?z Gz tz.
    (pure_frame ce func ee se u z /\ wb_frame ce ee ee se u z) /\
    abi_encode_saved_state ctx func ce cx st0 ee DF lo d se s G tn
      shared pbase capacity root dst dst_offset prefix en z Gz tz /\
    eval_operand alen z = SOME (n2w (LENGTH bytes)) /\ op_taint tz alen = {} /\
    (!x. alen = Var x ==> not_fresh_at en x) /\
    mem_bytes_at (pbase+dst_offset) (LENGTH bytes) z.vs_memory = bytes /\
    (!j. pbase+dst_offset <= j /\ j < pbase+dst_offset + LENGTH bytes ==> j NOTIN tz.t_mem) /\
    !D. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG) (u,Gu,tu) [] (OK z,Gz,tz)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==> stmt_state_rel H ctx func ce cx ee s` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. _ ==> extcall_positional_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [extcall_positional_post_def, sumTheory.INL_11])) >>
     first_assum ACCEPT_TAC) >>
  irule abi_encode_saved_values_execute_pure >>
  qpat_x_assum `rows = ZIP _` (mk_asm "saved_rows_eq") >>
  qpat_x_assum `ats = vyper_to_abi_types _ _` (mk_asm "saved_types_eq") >>
  rpt conj_tac >> asm_rewrite_tac[]
  >- (qexists_tac `inst` >> asm_rewrite_tac[]) >>
  qexistsl_tac [`ats`,`avs`,`head_lengths ats 0`,`rows`,`st`] >>
  rpt conj_tac >> asm_rewrite_tac[] >>
  asm_x "saved_rows_eq" assume_tac >> asm_x "saved_types_eq" assume_tac >>
  suspend "row"
QED

Resume ctor_encoder_length_witness[row]:
  qx_genl_tac [`ci`,`cr`] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qx_genl_tac [`i`,`a`,`c`,`r`,`Gr`,`tr`,`cursor`,`slot`] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `LENGTH svs = LENGTH args` by
    (qpat_assum `?H. valid_horizon cx st0 H ee.storage_trace`
       (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. _ ==> extcall_positional_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss [extcall_positional_post_def, sumTheory.INL_11])) >>
     first_assum ACCEPT_TAC) >>
  `LENGTH rows = LENGTH args /\ LENGTH ats = LENGTH avs /\ LENGTH vs = LENGTH args` by
    (conj_tac >- simp[LENGTH_ZIP] >>
     drule vyper_to_abi_list_EL >> simp[] >> metis_tac[LIST_REL_LENGTH]) >>
  `i < LENGTH args /\ i < LENGTH ats /\ i < LENGTH vs` by
    metis_tac[LIST_REL_LENGTH] >>
  qabbrev_tac `e = EL i args` >>
  qabbrev_tac `sv = EL i svs` >>
  qabbrev_tac `v = EL i vs` >>
  qabbrev_tac `h = SUM (MAP (abi_embedded_static_size ce.ce_struct_fields o SND) (TAKE i rows))` >>
  qabbrev_tac `off = head_lengths ats 0 + LENGTH (FLAT (abi_tuple_tails (TAKE i ats) (TAKE i avs)))` >>
  `EL i rows = (sv,lowered_value_type ce e) /\
   EL i ats = vyper_to_abi_type (get_tenv cx) (lowered_value_type ce e)` by
    simp[Abbr `sv`, Abbr `e`, EL_ZIP, EL_MAP, vyper_to_abi_types_MAP] >>
  `vyper_to_abi (get_tenv cx) (lowered_value_type ce e) v = SOME (EL i avs)` by
    (drule vyper_to_abi_list_EL >> simp[Abbr `v`, Abbr `e`, EL_MAP]) >>
  `h = LENGTH (FLAT (abi_tuple_heads (head_lengths ats 0) 0 (TAKE i ats) (TAKE i avs))) /\
   head_lengths ats 0 <= off /\ off <= LENGTH bytes /\
   h + abi_member_head_size (EL i ats) <= head_lengths ats 0 /\
   (is_dynamic (EL i ats) ==> off + LENGTH (enc (EL i ats) (EL i avs)) <= LENGTH bytes) /\
   (~is_dynamic (EL i ats) ==> LENGTH (enc (EL i ats) (EL i avs)) = abi_member_head_size (EL i ats)) /\
   abi_encoder_layout_valid (EL i ats) (EL i avs) /\
   LIST_REL abi_encoder_layout_valid (TAKE i ats) (TAKE i avs)` by
    (irule (Q.INST [`rows` |-> `rows`, `sf` |-> `ce.ce_struct_fields`]
       (INST_TYPE [alpha |-> ``:vyper_value``, beta |-> ``:string``, gamma |-> ``:num``]
          abi_encode_values_index_bounds)) >>
     rpt conj_tac >> simp_tac bool_ss [Abbr `off`, Abbr `h`]
     >~ [`LENGTH bytes = _`] >-
       (qpat_assum `bytes = _` (simp_tac bool_ss o single))
     >- first_assum ACCEPT_TAC >>
     (metisTools.METIS_TAC [])) >>
  `off <= capacity-dst_offset /\
   (is_dynamic (EL i ats) ==> off + LENGTH (enc (EL i ats) (EL i avs)) <= capacity-dst_offset)` by
    (conj_tac >- decide_tac >> strip_tac >>
     qpat_assum `is_dynamic _ ==> off + _ <= LENGTH bytes` (drule_then assume_tac) >>
     decide_tac) >>
  `compile_abi_encode_value_rows ce (Var dst) cursor h [(sv,lowered_value_type ce e)] a = ((),c)` by
    (qpat_assum `EL i rows = _` (fn th => rewrite_tac [GSYM th]) >>
     simp_tac bool_ss [Abbr `h`] >> first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func ce cx ee s /\ vv_storage_live H cx sv ee s` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. _ ==> extcall_positional_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _`
       (drule_then assume_tac) >>
     drule_then (qspecl_then [`i`,`e`,`sv`,`v`] mp_tac) ctor_positional_row_at >>
     (impl_tac >- simp[Abbr `e`, Abbr `sv`, Abbr `v`]) >>
     disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "execute_row"
QED

Resume ctor_encoder_length_witness[execute_row]:
  qpat_assum `?H. valid_horizon cx st0 H ee.storage_trace`
    (qx_choose_then `H0` assume_tac) >>
  qpat_assum `!H. _ ==> extcall_positional_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H _ _ _ _ _`
    (qspec_then `H0` (drule_then assume_tac)) >>
  drule_then (qspecl_then [`i`,`e`,`sv`,`v`] mp_tac) ctor_positional_row_at >>
  (impl_tac >- simp[Abbr `e`, Abbr `sv`, Abbr `v`]) >>
  disch_then (CONJUNCTS_THEN2 kall_tac (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 kall_tac (qx_choosel_then [`si`,`sm`,`ss`,`vv`,`raw`,`copy`]
      (MAP_EVERY assume_tac o CONJUNCTS))))) >>
  `contract_inv [(NONE,tops)] [] ctx ce cx /\
   module_body_inv [(NONE,tops)] ce.ce_module tops ce cx` by
    metis_tac[bodySimTheory.body_inv_contract, bodySimTheory.body_inv_module,
              bodyInvCodePropsTheory.body_inv_module_locations] >>
  `expr_sim_inv_mods [(NONE,tops)] ce cx env ee` by
    (drule_then (fn eq =>
       qpat_assum `expr_sim_inv_mods ce.ce_modules _ _ _ _`
         (ACCEPT_TAC o REWRITE_RULE [eq])) bodyInvCodePropsTheory.contract_inv_cenv_modules) >>
  `MEM e args` by simp[Abbr `e`, EL_MEM] >>
  qpat_assum `!e. MEM e args ==> _` (drule_then strip_assume_tac) >>
  qpat_assum `!i. i < LENGTH args ==> ?tv ann. _`
    (qspec_then `i` (drule_then mp_tac)) >>
  qpat_assum `Abbrev (e = _)`
    (rewrite_tac o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (v = _)`
    (rewrite_tac o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  disch_then (qx_choosel_then [`tv`,`ann`] (MAP_EVERY assume_tac o CONJUNCTS)) >>
  drule_all ctor_encoder_physical_size >> strip_tac >>
  `!l. vv_operand sv <> Label l` by
    (drule_all assign_place_operand_not_label >> strip_tac >>
     drule_all abi_snapshot_operand_not_label >> simp[]) >>
  `shared < st.cs_next_id` by
    (qpat_assum `abi_encode_saved_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st _ _ _`
       (strip_assume_tac o REWRITE_RULE [abi_encode_saved_state_def]) >>
     first_assum ACCEPT_TAC) >>
  `ce.ce_is_ctor /\ vv_location sv = SOME LocCode /\
    ~vv_holds (ce with ce_is_ctor := F) cx (lowered_value_type ce e) raw sv ee s ==>
    (!op. ce.ce_imm_alloca = SOME op ==> eval_operand op r = eval_operand op s) /\
    (!base w.
      (case ce.ce_imm_alloca of NONE => SOME 0w | SOME op => eval_operand op s) = SOME base /\
      eval_operand (vv_operand sv) s = SOME w ==>
      mem_bytes_at (w2n (base+w)) (type_memory_size tv) r.vs_memory =
        mem_bytes_at (w2n (base+w)) (type_memory_size tv) s.vs_memory /\
      w2n w + type_memory_size tv <= lo /\
      (!mem. mem_agree_outside tr.t_mem r.vs_memory mem ==>
        val_in_memory tv v (w2n (base+w)) mem))` by
    (strip_tac >> irule (Q.INST [`i` |-> `i`, `e` |-> `e`] abi_encode_saved_ctor_row_frame) >>
     first_assum (irule_at (Pat `abi_encode_saved_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     first_assum (irule_at (Pat `extcall_positional_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
     simp[Abbr `e`, Abbr `sv`, Abbr `v`] >>
     qexists_tac `i` >> simp[]) >>
  mp_tac (Q.INST [`su` |-> `a`, `u` |-> `r`, `Gu` |-> `Gr`, `tu` |-> `tr`,
    `en` |-> `c`, `ty` |-> `lowered_value_type ce e`, `saved` |-> `sv`,
    `hl` |-> `head_lengths ats 0`, `loc` |-> `st.cs_next_id`,
    `cursor_inst` |-> `ci`, `cursor_var` |-> `cr`,
    `at` |-> `EL i ats`, `av` |-> `EL i avs`, `mods` |-> `[(NONE,tops)]`,
    `exps` |-> `[]`] abi_encode_saved_row_open_pure) >>
  impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY (qexists_tac `H0` >> first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [Abbr `e`, Abbr `v`, Abbr `sv`, Abbr `off`] >>
     first_assum (ACCEPT_TAC o SIMP_RULE bool_ss [Abbr `e`, Abbr `v`, Abbr `sv`, Abbr `off`])) >>
  disch_then (qx_choosel_then [`z`, `Gz`, `tz`] strip_assume_tac) >>
  qexistsl_tac [`z`, `Gz`, `tz`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise ctor_encoder_length_witness
