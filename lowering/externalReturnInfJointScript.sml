Theory externalReturnInfJoint
Ancestors
  contextRawReachable[qualified,ignore_grammar] bodyPtrMakeArrayEmission
  venomInstProps fragExecMem emitHelper rich_list loweringHalt stateRelProj
  bodyFullHashKeccakFixed[qualified,ignore_grammar] loweringStateRelDefs[qualified,ignore_grammar]
  externalReturnRawJoint nonreentrantExit bodyFullIfExpReach[qualified,ignore_grammar]
  abiEncoderWindowJoint abiEncoderWindowSource abiEncoderAdmissible
  abiEncoderWindow abiEncoderWindowContract abiEncoderWindowJointPhases abiEncoderRegisteredEffect
  abiDecoderSingletonTyped[qualified,ignore_grammar] abiEncoderProps
  externalReturnEncoderSites externalReturnSourceWindow
  exprSimAbiEncodeExecFrame[qualified,ignore_grammar] exprSimAbiEncodeSemantic[qualified,ignore_grammar] abiEncodeMaterialize
  valueCopyBytes representationCleanPtr[qualified,ignore_grammar] rawReturnValue
  exprLowering exprLoweringProps exprSimProps exprSimMemDefs exprSimDefs loweringPosts
  venomLayout[qualified,ignore_grammar] context compileEnv stmtLowering stmtLoweringMono
  stmtSimReturn bodyPtrDefs bodySim fragExec
  fragGasOriginPtr fragGasSeqPtr freshWrites ptrDiscipline
  valueEncodingDefs valueEncoding valueEncodingProps vyperMisc vyperValue vyperABI vyperAST vyperTypeSystem vyperTyping
  contractABI abiEncoderRounding venomExecSemantics venomInst venomState venomMemDefs
  abiEncoderAppend[qualified,ignore_grammar] abiEncoderBytes fragGasOriginPtrLoop emitHelperProps abiEncoder stmtSimDefs
  memoryReadProps words list arithmetic finite_map pred_set

Theorem inf_return_source_window[local]:
  is_inf_bytestring_type ret /\ return_type_widens_to (get_tenv cx) (expr_type e) ret /\
  arg_type_fits (lowered_value_type ce e) (expr_type e) /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME ptv /\ value_has_type ptv v /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME atv /\ value_has_type atv v /\
  expr_post H ctx func ce cx e es sa sm s0 mid v op t /\
  expr_store_bound cx (post_value_type ce e) v op t /\
  ptr_val_ok cx (post_value_type ce e) v op G tn t ==>
  ?p w n memsz bs.
    op = Var p /\ eval_operand op t = SOME w /\
    stmt_state_rel H ctx func ce cx mid t /\
    expr_val_at ce cx (expr_type e) sa sm mid v op t /\ ~is_word_type (expr_type e) /\
    ptr_covers G tn p t (32 + LENGTH bs) /\
    mload (w2n w) t = n2w (LENGTH bs) /\
    w2n w + 32 + LENGTH bs <= t.vs_alloca_next /\
    (!i. w2n w <= i /\ i < w2n w + 32 + LENGTH bs ==> i NOTIN tn.t_mem) /\
    vyper_to_abi (get_tenv cx) ret v = SOME (contractABI$BytesV bs) /\
    (vyper_to_abi_type (get_tenv cx) ret = Bytes NONE \/
     vyper_to_abi_type (get_tenv cx) ret = String) /\
    type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [lowered_value_type ce e]) =
      AbiComplex [(AbiBytestring n,32,memsz,T)] /\
    32 + LENGTH bs <= val_footprint atv v /\
    (!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==>
      abi_encoder_window_input (AbiComplex [(AbiBytestring n,32,memsz,T)])
        (Tuple [vyper_to_abi_type (get_tenv cx) ret]) (contractABI$ListV [contractABI$BytesV bs])
        (w2n w) (32 + LENGTH bs) mem)
Proof
  strip_tac >>
  `ret = BaseT BytesInfT \/ ret = BaseT StringInfT` by
    (Cases_on `ret` >> gvs[] >> rename1 `BaseT bt` >> Cases_on `bt` >> gvs[]) >>
  `is_bytestring_type (expr_type e)` by
    (gvs[return_type_widens_to_def,is_bytestring_type_def]) >>
  `post_value_type ce e = expr_type e` by simp[] >>
  gvs[expr_post_def] >>
  `~is_word_type (expr_type e)` by metis_tac[is_bytestring_word_type] >>
  `?w. eval_operand op t = SOME w` by fs[expr_val_rel_def] >>
  `?bs. raw_return_bytes v = SOME bs` by
    (drule_all bytestring_type_value >> strip_tac >> Cases_on `v` >>
     gvs[value_has_type_def,raw_return_bytes_def]) >>
  `?p. op = Var p /\ ptr_covers G tn p t (32 + LENGTH bs) /\
    (!i. w2n w <= i /\ i < w2n w + 32 + LENGTH bs ==> i NOTIN tn.t_mem)` by
    (drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)
       representationCleanPtrTheory.expr_val_at_raw_return_resources >>
     disch_then (qspecl_then [`expr_type e`,`sa`,`sm`,`v`,`op`,`atv`,`w`,`G`,`tn`,`LENGTH bs`] mp_tac) >>
     impl_tac >- (drule_all bytestring_type_value >> strip_tac >>
       Cases_on `v` >> gvs[value_has_type_def,raw_return_bytes_def]) >>
     strip_tac >> qexists_tac `src` >> simp[] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `w2n w + val_footprint atv v <= t.vs_alloca_next` by
    (qpat_assum `expr_store_bound _ _ _ _ _`
       (mp_tac o Q.SPECL [`atv`,`w`] o REWRITE_RULE [expr_store_bound_def]) >>
     mp_tac (Q.SPECL [`atv`,`v`] val_footprint_le_store_size) >>
     drule_all bytestring_type_value >> strip_tac >> Cases_on `v` >>
     gvs[value_has_type_def,val_footprint_def,raw_return_bytes_def,val_store_size_def] >> decide_tac) >>
  `!mem. mem_agree_outside tn.t_mem t.vs_memory mem ==> val_in_memory atv v (w2n w) mem` by
    (fs[ptr_val_ok_def,ptr_mem_ok_def] >> rpt strip_tac >> metis_tac[]) >>
  `?b. lowered_value_type ce e = BaseT b /\
       ((?n. b = BytesT (Dynamic n)) \/ (?n. b = StringT n))` by
    (drule_all arg_type_fits_bytestring_source >> strip_tac >>
     Cases_on `lowered_value_type ce e` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >> gvs[is_bytestring_type_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >> gvs[is_bytestring_type_def]) >>
  map_every (fn pat => qpat_assum pat mp_tac)
    [`expr_val_at _ _ _ _ _ _ _ _ _`,`stmt_state_rel _ _ _ _ _ _ _`,`~is_word_type _`,
     `!mem. mem_agree_outside _ _ _ ==> val_in_memory _ _ _ _`,
     `w2n w + val_footprint atv v <= _`,`op = Var p`,`ptr_covers _ _ _ _ _`,
     `eval_operand op t = SOME w`,`!i. _ ==> i NOTIN tn.t_mem`,
     `raw_return_bytes v = SOME bs`,`evaluate_type _ (expr_type e) = _`,
     `evaluate_type _ (lowered_value_type ce e) = _`,`value_has_type ptv v`,
     `value_has_type atv v`,`return_type_widens_to _ _ _`,`arg_type_fits _ _`] >>
  qpat_assum `ret = _` mp_tac >> qpat_assum `lowered_value_type ce e = _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  rpt strip_tac >> gvs[return_type_widens_to_def,evaluate_type_def,arg_type_fits_def] >>
  Cases_on `v` >>
  gvs[value_has_type_def,raw_return_bytes_def,val_footprint_def,
      type_to_abi_enc_info_def,is_abi_dynamic_def,abi_embedded_static_size_def,
      type_memory_bytes_def,vyper_to_abi_base_def,string_to_bytes_def] >>
  `mem_agree_outside tn.t_mem t.vs_memory t.vs_memory` by simp[mem_agree_outside_def] >>
  qpat_assum `!mem. mem_agree_outside _ _ _ ==> _`
    (fn th => drule_then assume_tac th) >>
  fs[val_in_memory_def,mem_word_at_eq_mload] >> rpt strip_tac >>
  PURE_ONCE_REWRITE_TAC [GSYM (Q.SPECL [`32`,`LENGTH (xs:'a list)`] ADD_COMM)] >>
  (match_mp_tac abi_encoder_window_singleton_bytes ORELSE
   match_mp_tac (PURE_REWRITE_RULE [LENGTH_MAP]
     (Q.INST [`bs` |-> `MAP (n2w_o_ORD) s`] abi_encoder_window_singleton_bytes))) >>
  qpat_assum `!mem. mem_agree_outside _ _ _ ==> _`
    (qspec_then `mem` mp_tac) >>
  `n2w_o_ORD = (n2w o ORD):char -> word8` by simp[FUN_EQ_THM,n2w_o_ORD_def] >>
  simp[has_type_def] >>
  mp_tac (PURE_REWRITE_RULE [contractABITheory.ceil32_def]
    (CONJUNCT1 (Q.INST [`cnt` |-> `n`] abi_encoder_ceil32_bounds))) >> decide_tac
QED

Triviality inf_return_encoder_fmp:
  abi_encode_exec_frame fn s t ==>
    t.vs_fmp = s.vs_fmp /\ t.vs_call_ctx = s.vs_call_ctx
Proof
  simp[exprSimAbiEncodeExecFrameTheory.abi_encode_exec_frame_def]
QED

Theorem inf_return_encoded_halt[local]:
  window_strong_result ctx func st en out ct av (w2n p) s t /\
  abi_encode_exec_frame func s t /\
  not_fresh_at st dp /\ eval_operand (Var dp) s = SOME p /\
  ptr_covers G' tn' dp t (LENGTH (contractABI$enc ct av)) /\
  ctx_has_dalloca ctx /\ allocas_below_fmp s /\
  s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  w2n s.vs_initial_fmp <= w2n p /\
  w2n p + LENGTH (contractABI$enc ct av) <= w2n s.vs_fmp /\
  op_taint tn' out = {} /\
  (!i. w2n p <= i /\ i < w2n p + LENGTH (contractABI$enc ct av) ==> i NOTIN tn'.t_mem) /\
  tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
  emit_inst RETURN [Var dp;out] [] en = ((),sb) /\ fn_has_code en sb func ==>
  ?ss.
    ss.vs_returndata = contractABI$enc ct av /\
    ss.vs_accounts = s.vs_accounts /\ ss.vs_transient = s.vs_transient /\
    ss.vs_immutables = s.vs_immutables /\ ss.vs_logs = s.vs_logs /\
    ss.vs_requests = s.vs_requests /\ ss.vs_pending_deletions = s.vs_pending_deletions /\
    ss.vs_call_ctx = s.vs_call_ctx /\
    !D explicit PG. stor_taint_ok_at D tn s ==>
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (t,G',tn') [] (Halt ss,G',tn')
Proof
  strip_tac >>
  drule window_strong_result_public >> strip_tac >>
  drule abi_encoder_window_result_resources >> strip_tac >>
  drule abi_encoder_window_result_output >> strip_tac >>
  drule abi_encoder_window_result_control >> strip_tac >>
  drule abi_encoder_window_result_effect >> strip_tac >>
  drule window_strong_result_growth >> strip_tac >>
  drule inf_return_encoder_fmp >> strip_tac >>
  drule exprSimAbiEncodeExecFrameTheory.abi_encode_exec_frame_semantic >>
  PURE_REWRITE_TAC [exprSimAbiEncodeSemanticTheory.abi_encode_semantic_obs_fields] >> strip_tac >>
  `allocas_below_fmp t` by
    (mp_tac (Q.INST [`func` |-> `func`,`ctx` |-> `ctx`,`s` |-> `s`,`t` |-> `t`]
        (SPEC_ALL window_exec_frame_alloca_budget)) >> simp[]) >>
  `!i r. FLOOKUP s.vs_allocas i = SOME r ==> FLOOKUP t.vs_allocas i = SOME r` by
    metis_tac[abi_encoder_registered_effect_allocated] >>
  `allocas_from lo t` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`allocas_from lo s`,`lo <= s.vs_alloca_next`,`window_alloca_growth s t`,
       `!i r. FLOOKUP s.vs_allocas i = SOME r ==> _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp_tac bool_ss [allocas_from_def,window_alloca_growth_def] >>
     rpt strip_tac >> Cases_on `FLOOKUP s.vs_allocas aid` >>
     metis_tac[optionTheory.SOME_11,LESS_EQ_TRANS]) >>
  `eval_operand (Var dp) t = SOME p` by
    (fs[eval_operand_def] >> drule_all abi_encoder_window_result_vars >> simp[]) >>
  `LENGTH (contractABI$enc ct av) < dimword (:256)` by
    (qpat_assum `w2n p + LENGTH _ <= w2n s.vs_fmp` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n s.vs_fmp` >> simp[wordsTheory.w2n_lt] >> decide_tac) >>
  `read_memory (w2n p) (LENGTH (contractABI$enc ct av)) t = contractABI$enc ct av` by
    simp[read_memory_eq_mem_bytes_at] >>
  `t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
   t.vs_logs = s.vs_logs /\ t.vs_requests = s.vs_requests /\
   t.vs_pending_deletions = s.vs_pending_deletions /\ t.vs_call_ctx = s.vs_call_ctx` by
     fs[abi_encoder_registered_effect_def] >>
  qexists_tac `halt_state (set_returndata (contractABI$enc ct av) t)` >>
  rpt conj_tac >> FIRST [simp[halt_state_def,set_returndata_def] >> NO_TAC, ALL_TAC] >>
  rpt strip_tac >>
  irule external_inf_return_halt_origin >> fs[stor_taint_ok_at_def] >>
  qexistsl_tac [`dp`,`sb`,`out`,`p`,`en`] >> simp[]
QED


Theorem inf_return_encode[local]:
  compile_abi_encode_to_buf (Var dp) (Var src) (AbiComplex [(AbiBytestring n,32,memsz,T)]) st = (out,en) /\
  emit_inst RETURN [Var dp;out] [] en = ((),sb) /\
  fn_has_code st sb func /\ fn_inst_ids_distinct func /\
  not_fresh_at st dp /\ not_fresh_at st src /\ local_ptrs_reserved ce st /\
  stmt_state_rel H ctx func ce cx mid a /\
  expr_val_at ce cx ty sa sm mid v (Var src) a /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ ~is_word_type ty /\
  eval_operand (Var src) a = SOME w /\ 32 + LENGTH bs <= val_footprint tv v /\
  sm.cs_next_id <= st.cs_next_id /\ a.vs_allocas = s.vs_allocas /\
  eval_operand (Var dp) s = SOME p /\ eval_operand (Var src) s = SOME w /\
  ptr_covers G tn dp s (64 + contractABI$ceil32 (LENGTH bs)) /\
  ptr_covers G tn src s (32 + LENGTH bs) /\
  (!i. w2n w <= i /\ i < w2n w + 32 + LENGTH bs ==> i NOTIN tn.t_mem) /\
  (ct = Bytes NONE \/ ct = String) /\
  abi_encoder_window_input (AbiComplex [(AbiBytestring n,32,memsz,T)])
    (Tuple [ct]) (contractABI$ListV [contractABI$BytesV bs]) (w2n w) (32+LENGTH bs) s.vs_memory /\
  w2n w + 32 + LENGTH bs <= s.vs_alloca_next /\
  ctx_has_dalloca ctx /\ allocas_below_fmp s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_inv s /\ alloca_room ctx func s /\
  s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp /\
  w2n s.vs_initial_fmp <= w2n p /\ w2n p + 64 + contractABI$ceil32 (LENGTH bs) <= w2n s.vs_fmp /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?ss Gf tf.
    ss.vs_returndata = contractABI$enc (Tuple [ct]) (contractABI$ListV [contractABI$BytesV bs]) /\
    ss.vs_accounts = s.vs_accounts /\ ss.vs_transient = s.vs_transient /\
    ss.vs_immutables = s.vs_immutables /\ ss.vs_logs = s.vs_logs /\
    ss.vs_requests = s.vs_requests /\ ss.vs_pending_deletions = s.vs_pending_deletions /\
    ss.vs_call_ctx = s.vs_call_ctx /\
    !D. stor_taint_ok_at D tn s ==>
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (Halt ss,Gf,tf)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_has_code st en func /\ fn_has_code en sb func` by
    (irule fn_has_code_split >> simp[] >>
     metis_tac[abiEncoderAppendTheory.cs_extends_abi_encode,cs_extends_emit_inst]) >>
  `is_dynamic ct` by (qpat_assum `ct = _ \/ _` mp_tac >> strip_tac >> simp[is_dynamic_def]) >>
  `LENGTH (enc (Tuple [ct]) (ListV [BytesV bs])) = 64 + contractABI$ceil32 (LENGTH bs)` by
    (drule abiDecoderSingletonTypedTheory.canonical_dynamic_singleton_encoding >>
     disch_then (qspec_then `BytesV bs` assume_tac) >>
     `LENGTH (enc ct (BytesV bs)) = 32 + contractABI$ceil32 (LENGTH bs)` by
       metis_tac[abi_encoder_bytes_encoding] >>
     qpat_assum `enc (Tuple _) _ = _` (fn h => PURE_REWRITE_TAC [h,listTheory.LENGTH_APPEND]) >>
     qpat_assum `LENGTH (enc ct _) = _` (fn h => PURE_REWRITE_TAC [h]) >> simp[]) >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input (AbiComplex [(AbiBytestring n,32,memsz,T)])
      (Tuple [ct]) (ListV [BytesV bs]) (w2n w) (32+LENGTH bs) mem` by
    (rpt strip_tac >> irule abi_encoder_window_input_bytewise >> goal_assum (drule_at Any) >>
     fs[mem_agree_outside_def] >> rpt strip_tac >> irule EQ_SYM >> first_assum irule >>
     first_assum irule >> decide_tac) >>
  `!inst b sz. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_id IN frag_ids st en /\ FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
    sz = 32 /\ regions_disjoint (w2n w,32+LENGTH bs) (b,sz)` by
    (rpt gen_tac >> strip_tac >>
     drule_all (Q.INST [`scopes` |-> `mid.scopes`] encoder_function_alloca_nonlocal) >>
     disch_then (qspec_then `mid` (CONJUNCTS_THEN2 ASSUME_TAC (qx_choose_then `q` strip_assume_tac))) >>
     conj_tac
     >- (qpat_assum `stmt_state_rel _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [stmt_state_rel_def]) >>
         map_every (fn pat => qpat_assum pat mp_tac)
           [`MEM inst (fn_insts func)`,`inst.inst_opcode = ALLOCA`,`inst.inst_operands = _`,
            `FLOOKUP s.vs_allocas _ = _`,`a.vs_allocas = _`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
         first_x_assum (qspecl_then [`inst`,`32w`,`b`,`sz`] mp_tac) >>
         asm_simp_tac (srw_ss()) [wordsTheory.dimword_def,fcpLib.INDEX_CONV ``dimindex (:256)``]) >>
     `sm.cs_next_id <= inst.inst_id` by (fs[frag_ids_def] >> decide_tac) >>
     `FLOOKUP a.vs_allocas inst.inst_id = SOME (b,sz)` by simp[] >>
     drule_all expression_source_window_disjoint >> simp[]) >>
  `s.vs_alloca_next <= w2n p` by decide_tac >>
  mp_tac (Q.INST [`maxlen` |-> `n`,`win_dst` |-> `Var dp`,`win_src` |-> `Var src`,`win_sb` |-> `w2n (w:bytes32)`,`d` |-> `w2n (p:bytes32)`,
     `G` |-> `G`,`tn` |-> `tn`,`ctx` |-> `ctx`,`func` |-> `func`,`ct` |-> `ct`,
     `s` |-> `s`,`lo` |-> `lo`,`explicit` |-> `explicit`,`PG` |-> `PG`]
    (Q.INST [`dst` |-> `win_dst`,`src` |-> `win_src`,`sb` |-> `win_sb`]
       (SPEC_ALL compile_abi_encode_to_buf_dynamic_singleton_bytes_joint))) >>
  impl_tac
  >- (asm_rewrite_tac[abi_encoder_admissible_def,wordsTheory.n2w_w2n] >>
      `op_taint tn (Var dp) = {} /\ op_taint tn (Var src) = {}` by
        (conj_tac >> first_assum (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [ptr_covers_def])) >>
      qpat_assum `allocas_below_fmp s` (strip_assume_tac o REWRITE_RULE [allocas_below_fmp_def]) >>
      `!x. Var src = Var x \/ Var dp = Var x ==> not_fresh_at st x` by
        (map_every (fn pat => qpat_assum pat mp_tac) [`not_fresh_at st dp`,`not_fresh_at st src`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
      asm_rewrite_tac[ADD_ASSOC] >> rpt strip_tac >>
      FIRST [first_assum ACCEPT_TAC,
        simp_tac bool_ss [regions_disjoint_def] >> disj2_tac >> disj2_tac >> disj1_tac >>
        irule LESS_EQ_TRANS >> qexists_tac `s.vs_alloca_next` >> asm_rewrite_tac[] >> NO_TAC,
        first_assum (irule_at Any) >> simp_tac bool_ss [],
        res_tac >> simp_tac bool_ss [regions_disjoint_def] >> decide_tac]) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tf`] strip_assume_tac) >>
  drule (Q.INST [`dp` |-> `dp`,`G'` |-> `Gf`,`tn` |-> `tn`,`tn'` |-> `tf`,
      `lo` |-> `lo`,`sb` |-> `sb`] inf_return_encoded_halt) >>
  disch_then (qspecl_then [`tn`,`tf`,`sb`,`lo`,`dp`,`Gf`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[ADD_ASSOC] >> qpat_x_assum `!x. Var dp = Var x ==> _` (qspec_then `dp` mp_tac) >> asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `ss` strip_assume_tac) >>
  qexistsl_tac [`ss`,`Gf`,`tf`] >> asm_rewrite_tac[] >> rpt strip_tac >>
  irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gf`,`t`,`tf`] >> simp[]
QED

Theorem inf_return_buffer_suffix[local]:
  compile_external_inf_return (Var src) (AbiComplex [(AbiBytestring n,32,memsz,T)]) st = ((),sb) /\
  fn_has_code st sb func /\ fn_inst_ids_distinct func /\ MEM func ctx.ctx_functions /\
  not_fresh_at st src /\ local_ptrs_reserved ce st /\ sm.cs_next_id <= st.cs_next_id /\
  (!fn i u. frag_reachable ctx func s0 fn i u ==> dalloca_fmp_headroom i u) /\
  gas_origin_ptr_path F (D0,lo,explicit,ctx,func,PG) (s0,G0,tn0) marks (OK s,G,tn) /\
  stmt_state_rel H ctx func ce cx mid a /\ expr_val_at ce cx ty sa sm mid v (Var src) a /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ ~is_word_type ty /\
  eval_operand (Var src) a = SOME w /\ 32 + LENGTH bs <= val_footprint tv v /\
  a.vs_allocas = s.vs_allocas /\ eval_operand (Var src) s = SOME w /\
  mload (w2n w) s = n2w (LENGTH bs) /\ w2n w + 32 + LENGTH bs <= s.vs_alloca_next /\
  ptr_covers G tn src s (32 + LENGTH bs) /\
  (!i. w2n w <= i /\ i < w2n w + 32 + LENGTH bs ==> i NOTIN tn.t_mem) /\
  (ct = Bytes NONE \/ ct = String) /\
  abi_encoder_window_input (AbiComplex [(AbiBytestring n,32,memsz,T)])
    (Tuple [ct]) (contractABI$ListV [contractABI$BytesV bs]) (w2n w) (32+LENGTH bs) s.vs_memory /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_inv s /\ alloca_room ctx func s /\
  fmp_room ctx func s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?ss Gf tf.
    ss.vs_returndata = contractABI$enc (Tuple [ct]) (contractABI$ListV [contractABI$BytesV bs]) /\
    ss.vs_accounts = s.vs_accounts /\ ss.vs_transient = s.vs_transient /\
    ss.vs_immutables = s.vs_immutables /\ ss.vs_logs = s.vs_logs /\
    ss.vs_requests = s.vs_requests /\ ss.vs_pending_deletions = s.vs_pending_deletions /\
    ss.vs_call_ctx = s.vs_call_ctx /\
    !D. stor_taint_ok_at D tn s ==>
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (Halt ss,Gf,tf)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `compile_external_inf_return _ _ _ = _` mp_tac >>
  PURE_REWRITE_TAC [compile_external_inf_return_def,comp_bind_def,comp_ignore_bind_def] >>
  Cases_on `compile_bytestring_rounded_len (Var src) st` >>
  PairCases_on `q` >> simp[] >>
  Cases_on `emit_op LT [q1;q0] r` >> rename1 `emit_op LT _ _ = (wrapped,b)` >> simp[] >>
  Cases_on `emit_op ISZERO [wrapped] b` >> rename1 `emit_op ISZERO _ _ = (ok,c)` >> simp[] >>
  Cases_on `emit_void ASSERT [ok] c` >> rename1 `emit_void ASSERT _ _ = (unit,z)` >> Cases_on `unit` >> simp[] >>
  Cases_on `compile_safe_add q1 (Lit 32w) (BaseT (UintT 256)) z` >>
  rename1 `compile_safe_add q1 _ _ _ = (payload,b1)` >> simp[] >>
  Cases_on `compile_safe_add (Lit 32w) payload (BaseT (UintT 256)) b1` >>
  rename1 `compile_safe_add (Lit 32w) _ _ _ = (szop,s6)` >> simp[] >>
  Cases_on `compile_alloc_dynamic szop s6` >> rename1 `compile_alloc_dynamic szop s6 = (buf,ready)` >>
  simp[] >> Cases_on `compile_abi_encode_to_buf buf (Var src) (AbiComplex [(AbiBytestring n,32,memsz,T)]) ready` >>
  simp[comp_bind_def,comp_ignore_bind_def,pairTheory.ELIM_UNCURRY,LET_THM] >> strip_tac >>
  rename1 `compile_abi_encode_to_buf buf _ _ ready = (out,en)` >>
  `ci_mono st ready` by
    (rpt (qpat_x_assum `compile_abi_encode_to_buf _ _ _ _ = _` kall_tac) >>
     gvs[compile_bytestring_rounded_len_def,compile_safe_add_def,type_bits_def,is_signed_type_def,
         compile_alloc_dynamic_def,emit_op_def,emit_void_def,comp_bind_def,comp_ignore_bind_def,
         comp_return_def,fresh_id_def,fresh_var_def,emit_def] >>
     simp[cs_extends_def,ci_mono_def,rich_listTheory.IS_PREFIX_APPEND]) >>
  `fn_has_code st ready func /\ fn_has_code ready sb func` by
    (irule fn_has_code_split >> simp[] >>
     conj_tac >- fs[ci_mono_def] >>
     irule cs_extends_trans >> qexists_tac `en` >>
     conj_tac >- (drule abiEncoderAppendTheory.cs_extends_abi_encode >> simp[]) >>
     drule cs_extends_emit_inst >> simp[]) >>
  `!i u. frag_reachable ctx func s func i u /\ i.inst_opcode = DALLOCA ==>
     dalloca_fmp_headroom i u` by
    (rpt strip_tac >> first_assum irule >> qexists_tac `func` >>
     drule contextRawReachableTheory.frag_reachable_trans >>
     disch_then (qspecl_then [`func`,`s0`] irule) >>
     drule gas_origin_ptr_path_projections >> strip_tac >>
     drule bodyFullIfExpReachTheory.ifexp_ptr_path_reachable >>
     disch_then (fn th => qx_gen_tac `entry` >> strip_tac >> qspecl_then [`s`,`entry`] irule th) >>
     reverse conj_tac >- (conj_tac >- REFL_TAC >> first_assum ACCEPT_TAC) >>
     qpat_assum `compile_bytestring_rounded_len _ _ = _` mp_tac >>
     simp_tac bool_ss [compile_bytestring_rounded_len_def,comp_bind_def,comp_return_def] >>
     Cases_on `emit_op MLOAD [Var src] st` >> rename1 `emit_op MLOAD _ _ = (x,ma)` >>
     strip_tac >>
     `cs_extends ma ready` by
       (qpat_x_assum `emit_op MLOAD _ _ = _` kall_tac >>
        gvs[compile_safe_add_def,type_bits_def,is_signed_type_def,compile_alloc_dynamic_def,
            emit_op_def,emit_void_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
            fresh_id_def,fresh_var_def,emit_def] >>
        simp[cs_extends_def,rich_listTheory.IS_PREFIX_APPEND]) >>
     `fn_has_code st ma func /\ fn_has_code ma ready func` by
       (irule fn_has_code_split >> simp[] >> metis_tac[ci_mono_emit_op,ci_mono_def,pairTheory.SND]) >>
     drule_all emit_op_fetch_boundary >> disch_then (qx_choosel_then [`tmp`,`bb`] strip_assume_tac) >>
     qexists_tac `bb` >> asm_rewrite_tac[] >> simp[mk_inst_def]) >>
  drule_all external_inf_return_buffer_origin >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choosel_then [`u`,`Gu`,`tu`,`dp`] strip_assume_tac)) >>
  qpat_x_assum `buf = Var dp` SUBST_ALL_TAC >>
  `!mem. mem_agree_outside {} u.vs_memory mem ==>
    abi_encoder_window_input (AbiComplex [(AbiBytestring n,32,memsz,T)])
      (Tuple [ct]) (ListV [BytesV bs]) (w2n w) (32+LENGTH bs) mem` by
    (rpt strip_tac >> irule abi_encoder_window_input_bytewise >> qexists_tac `s.vs_memory` >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `mem_agree_outside _ _ _` mp_tac >>
     qpat_assum `u.vs_memory = _` SUBST1_TAC >> POP_ASSUM_LIST (K ALL_TAC) >> simp_tac bool_ss [mem_agree_outside_def,pred_setTheory.NOT_IN_EMPTY] >> metis_tac[]) >>
  `local_ptrs_reserved ce ready /\ sm.cs_next_id <= ready.cs_next_id` by
    (fs[ci_mono_def] >> metis_tac[local_ptrs_reserved_next_var,LESS_EQ_TRANS]) >>
  `lo <= u.vs_alloca_next /\ w2n w + 32 + LENGTH bs <= u.vs_alloca_next /\
    w2n u.vs_initial_fmp <= w2n s.vs_fmp` by simp[] >>
  `a.vs_allocas = u.vs_allocas` by simp[] >>
  drule inf_return_encode >>
  disch_then (qspecl_then [`w`,`v`,`ty`,`tv`,`tu`,`sm`,`sb`,`sa`,`u`,`s.vs_fmp`,
    `mid`,`lo`,`func`,`explicit`,`cx`,`ctx`,`ct`,`ce`,`bs`,`a`,`PG`,`H`,`Gu`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`ss`,`Gf`,`tf`] strip_assume_tac) >>
  qexistsl_tac [`ss`,`Gf`,`tf`] >> conj_tac >- simp[] >> asm_rewrite_tac[] >> rpt strip_tac >>
  irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gu`,`u`,`tu`] >>
  asm_rewrite_tac[] >> first_assum irule >> fs[stor_taint_ok_at_def]
QED

Theorem compile_external_inf_return_unlock_joint:
  (if nr then compile_nonreentrant_unlock nkey ut iv else comp_return ()) sm = ((),su) /\
  compile_external_inf_return op
    (type_to_abi_enc_info ce.ce_struct_fields ce (TupleT [lowered_value_type ce e])) su = ((),sb) /\
  (nr /\ ~iv ==> ut /\ ~t.vs_call_ctx.cc_static) /\
  is_inf_bytestring_type ret /\ return_type_widens_to (get_tenv cx) (expr_type e) ret /\
  arg_type_fits (lowered_value_type ce e) (expr_type e) /\
  evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME ptv /\ value_has_type ptv v /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME atv /\ value_has_type atv v /\
  evaluate_type (get_tenv cx) ret = SOME dtv /\ value_has_type dtv v /\
  expr_post H ctx func ce cx e es sa sm s0 mid v op t /\
  expr_store_bound cx (post_value_type ce e) v op t /\
  ptr_val_ok cx (post_value_type ce e) v op G tn t /\
  local_ptrs_reserved ce sm /\ (!p. op = Var p ==> not_fresh_at sm p) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\ MEM func ctx.ctx_functions /\
  (!fn i s. frag_reachable ctx func s0 fn i s ==> dalloca_fmp_headroom i s) /\
  gas_origin_ptr_path F (D0,lo,explicit,ctx,func,PG) (s0,G0,tn0) marks (OK t,G,tn) /\
  stor_taint_ok_at D0 tn t /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
  ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
  t.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?ss Gf tf av.
    vyper_to_abi (get_tenv cx) ret v = SOME av /\
    ss.vs_returndata = contractABI$enc
      (Tuple [vyper_to_abi_type (get_tenv cx) ret]) (contractABI$ListV [av]) /\
    ss.vs_accounts = t.vs_accounts /\
    ss.vs_transient =
      (if nr /\ ~iv then (tstore (n2w nkey) 0w t).vs_transient else t.vs_transient) /\
    ss.vs_immutables = t.vs_immutables /\ ss.vs_logs = t.vs_logs /\
    ss.vs_requests = t.vs_requests /\ ss.vs_pending_deletions = t.vs_pending_deletions /\
    ss.vs_call_ctx = t.vs_call_ctx /\
    !H'. dead_lo_ok H' (DF H') lo ce cx /\ stor_taint_ok_at (DF H') tn t ==>
       gas_origin_ptr_path F (DF H',lo,explicit,ctx,func,PG)
          (t,G,tn) [] (Halt ss,Gf,tf)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all inf_return_source_window >>
  disch_then (qx_choosel_then [`src`,`w`,`n`,`memsz`,`bs`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `op = Var src` SUBST_ALL_TAC >>
  qpat_x_assum `type_to_abi_enc_info _ _ _ = _` SUBST_ALL_TAC >>
  `(if nr then compile_nonreentrant_unlock nkey T iv else comp_return ()) sm = ((),su)` by
    (qpat_x_assum `(if nr then _ else _) _ = _` mp_tac >> Cases_on `nr` >> Cases_on `iv` >>
     simp[compile_nonreentrant_unlock_def]) >>
  `su = if nr /\ ~iv then
       sm with <|cs_current_insts := sm.cs_current_insts ++
         [mk_inst sm.cs_next_id TSTORE [Lit (n2w nkey); Lit 0w] []];
         cs_next_id := sm.cs_next_id + 1|>
     else sm` by (match_mp_tac (Q.INST [`ut` |-> `T`] (SPEC_ALL optional_unlock_code)) >> asm_rewrite_tac[]) >>
  `cs_extends sm su /\ su.cs_next_var = sm.cs_next_var /\ sm.cs_next_id <= su.cs_next_id` by
    (qpat_assum `su = _` SUBST1_TAC >> Cases_on `nr /\ ~iv` >>
     simp[cs_extends_refl] >> irule cs_extends_same_block >> simp[rich_listTheory.IS_PREFIX_APPEND]) >>
  `cs_extends su sb` by
    (qpat_x_assum `su = if _ then _ else _` kall_tac >> qsuff_tac `ci_mono su (SND (compile_external_inf_return (Var src)
       (AbiComplex [(AbiBytestring n,32,memsz,T)]) su))` >- simp[ci_mono_def] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[compile_external_inf_return_def,compile_bytestring_rounded_len_def,
          compile_alloc_dynamic_def,compile_safe_add_def,type_bits_def,is_signed_type_def,
          comp_bind_assoc,pairTheory.ELIM_UNCURRY,LET_THM] >>
     rpt (FIRST [match_mp_tac ci_mono_bind,match_mp_tac ci_mono_ignore_bind,
          MATCH_ACCEPT_TAC ci_mono_emit_op,MATCH_ACCEPT_TAC ci_mono_emit_void,
          MATCH_ACCEPT_TAC ci_mono_emit_inst,MATCH_ACCEPT_TAC ci_mono_comp_return,
          MATCH_ACCEPT_TAC (CONJUNCT1 (CONJUNCT2 ci_mono_compile_abi_encode))] >>
          rpt conj_tac >> rpt gen_tac >> BETA_TAC)) >>
  `fn_has_code sm su func /\ fn_has_code su sb func` by
    (match_mp_tac (Q.SPECL [`sm`,`su`,`sb`,`func`] fn_has_code_split) >> simp[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp t) /\ alloca_inv t /\
   alloca_room ctx func t /\ fmp_room ctx func t` by
    (drule bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >>
     fs[stmt_state_rel_def]) >>
  mp_tac (Q.INST [`st` |-> `sm`,`st'` |-> `su`,`s` |-> `t`,`lo` |-> `lo`]
      (SPEC_ALL optional_transient_unlock_paths_joint)) >>
  impl_tac >- (asm_rewrite_tac[] >> strip_tac >> res_tac) >>
  disch_then (qx_choosel_then [`u`,`tu`] strip_assume_tac) >>
  drule optional_unlock_state >> strip_tac >>
  `u.vs_immutables = t.vs_immutables /\ u.vs_initial_fmp = t.vs_initial_fmp /\
   u.vs_fmp = t.vs_fmp /\ u.vs_call_ctx = t.vs_call_ctx` by
    (qpat_assum `u = _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `nr /\ ~iv` >> simp[tstore_def]) >>
  `local_ptrs_reserved ce su /\ not_fresh_at su src` by
    (conj_tac >- (irule local_ptrs_reserved_next_var >> qexists_tac `sm` >> simp[]) >>
     simp[loweringStateRelDefsTheory.not_fresh_at_def] >> fs[loweringStateRelDefsTheory.not_fresh_at_def]) >>
  `gas_origin_ptr_path F (D0,lo,explicit,ctx,func,PG) (s0,G0,tn0) marks (OK u,G,tu)` by
    (drule gas_origin_ptr_path_append >>
     disch_then (qspecl_then [`t`,`G`,`tn`,`[]`,`OK u`,`G`,`tu`] mp_tac) >> simp[]) >>
  `mload (w2n w) u = n2w (LENGTH bs) /\ w2n w + 32 + LENGTH bs <= u.vs_alloca_next /\
   allocas_from lo u /\ lo <= u.vs_alloca_next /\ alloca_inv u /\
   alloca_room ctx func u /\ fmp_room ctx func u /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (asm_rewrite_tac[mload_def,read_memory_def,allocas_from_def,allocas_below_fmp_def,alloca_room_def,
        fmp_room_def,pending_alloca_size_def] >>
     fs[mload_def,read_memory_def,allocas_from_def,allocas_below_fmp_def,alloca_room_def,
        fmp_room_def,pending_alloca_size_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ptr_covers G tu src u (32+LENGTH bs)` by
    (qpat_assum `ptr_covers G tn _ _ _` mp_tac >>
     qpat_assum `!op. eval_operand op u = _` (mp_tac o Q.SPEC `Var src`) >>
     qpat_assum `!op. op_taint tu op = _` (mp_tac o Q.SPEC `Var src`) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[ptr_covers_def,eval_operand_def]) >>
  `!i. w2n w <= i /\ i < w2n w + 32 + LENGTH bs ==> i NOTIN tu.t_mem` by
    (qpat_assum `tu.t_mem = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `abi_encoder_window_input (AbiComplex [(AbiBytestring n,32,memsz,T)])
     (Tuple [vyper_to_abi_type (get_tenv cx) ret]) (ListV [BytesV bs])
     (w2n w) (32 + LENGTH bs) u.vs_memory` by
    (qpat_assum `!mem. _ ==> abi_encoder_window_input _ _ _ _ _ _` irule >>
     simp[mem_agree_outside_def]) >>
  `eval_operand (Var src) u = SOME w /\ t.vs_allocas = u.vs_allocas` by simp[] >>
  drule_all inf_return_buffer_suffix >>
  disch_then (qx_choosel_then [`ss`,`Gf`,`tf`] strip_assume_tac) >>
  qexistsl_tac [`ss`,`Gf`,`tf`,`contractABI$BytesV bs`] >> asm_rewrite_tac[] >>
  gen_tac >> strip_tac >>
  `stor_taint_ok_at (DF H') tu u` by
    (irule optional_transient_unlock_stor_taint >> conj_tac >> goal_assum (drule_at Any) >>
     qexistsl_tac [`iv`,`LENGTH su.cs_current_insts`,`nkey`,`nr`] >> asm_rewrite_tac[]) >>
  irule gas_origin_ptr_path_trans >> qexistsl_tac [`G`,`u`,`tu`] >> simp[]
QED
