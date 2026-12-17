(* The bounded dynamic-array count load and its decode-stop route. *)
Theory abiDecodeRejectArrayCountLoad
Ancestors
  abiMalformedRecursiveInterface abiMalformedNavigation abiDecoderReentry
  abiDecoderBytesBound abiDecodePtrMemberFrame exprSimAccounts stateRelProj
  allocaSiteResource fragGasOriginPtr loweringStateRelDefs ptrDiscipline
  venomState abiDecoderContract abiDecoderDynarrayMemoryPrefix
  abiDecoderDynarrayBound abiDecoderGuards abiDecoderGuard abiDecoderRange
  ptrSafeRun decodeAbortDefs decodeStopReach decodeAbortBlock fragGasOrigin fragExec
  venomExecProps unitShapeDefs decoderNavigationPtr stateFrame
  venomExecSemantics venomInst compileEnv
  emitHelper emitHelperProps bodyPtrDefs exprLoweringProps reasonCopySourcePtr finite_map words arithmetic list rich_list

(* These closed premises are discharged by the corresponding local cuts in
   FirstFailure. Keeping them as premises avoids importing the consumer. *)
val bytes_head_cut = ``
  !PG st pos hi head sh func s p L G tn ctx lo.
    abi_decode_bytes_head pos hi st = (head,sh) /\ hi <> Lit 0w /\
    fn_has_code st sh func /\
    EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts st sh) /\
    eval_operand pos s = SOME (n2w p) /\ eval_operand hi s = SOME (n2w L) /\
    abi_decoder_operand_live st.cs_next_var pos /\ abi_decoder_operand_live st.cs_next_var hi /\
    p < dimword(:256) /\ L < dimword(:256) /\
    op_prov G pos = NONE /\ op_taint tn pos = {} /\
    op_prov G hi = NONE /\ op_taint tn hi = {} /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
    s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts ==>
    (?u G' tn'.
       u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
       u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
       (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
         (s,G,tn) [] (Abort Revert_abort u,G',tn'))) \/
    (p+32 <= L /\ ?u G' tn'.
       u = s with <| vs_vars := u.vs_vars; vs_inst_idx := LENGTH sh.cs_current_insts |> /\
       (!x. not_fresh_at st x ==> lookup_var x u = lookup_var x s /\
          FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
       (!op w. abi_decoder_operand_live st.cs_next_var op /\ eval_operand op s = SOME w ==>
          eval_operand op u = SOME w /\ op_prov G' op = op_prov G op /\ op_taint tn' op = op_taint tn op) /\
       eval_operand head u = SOME (n2w (p+32)) /\
       abi_decoder_operand_live sh.cs_next_var head /\
       op_prov G' head = NONE /\ op_taint tn' head = {} /\ tn'.t_mem = tn.t_mem /\
       (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
         (s,G,tn) [] (OK u,G',tn')))``;

val scalar_load_cut = ``
  !PG source pos st addr sa value sb func G tn s B L p ctx lo.
    emit_op ADD [Var source;pos] st = (Var addr,sa) /\
    emit_op MLOAD [Var addr] sa = (value,sb) /\
    fn_has_code st sa func /\ fn_has_code sa sb func /\
    abi_decode_ptr_window G tn s source (n2w B) L /\
    eval_operand pos s = SOME (n2w p) /\
    op_prov G pos = NONE /\ op_taint tn pos = {} /\
    p+32 <= L /\ B+L < dimword(:256) /\ B+p+32 <= s.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
    ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts ==>
    ?loaded HG th.
      eval_operand value loaded = SOME (abi_decode_load MLOAD (n2w (B+p):bytes32) s) /\
      op_prov HG value = NONE /\ op_taint th value = {} /\
      allocas_from lo loaded /\ (ctx_has_dalloca ctx ==> allocas_below_fmp loaded) /\
      ~loaded.vs_halted /\
      loaded.vs_current_bb = sb.cs_current_bb /\
      loaded.vs_inst_idx = LENGTH sb.cs_current_insts /\
      loaded.vs_accounts = s.vs_accounts /\ loaded.vs_transient = s.vs_transient /\
      loaded.vs_call_ctx = s.vs_call_ctx /\ loaded.vs_immutables = s.vs_immutables /\
      loaded.vs_memory = s.vs_memory /\ loaded.vs_labels = s.vs_labels /\
      (!x. not_fresh_at st x ==> lookup_var x loaded = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)) /\
      (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK loaded,HG,th))``;

Theorem malformed_dynarray_head_load_outcome:
  ^bytes_head_cut ==> ^scalar_load_cut ==>
  abi_decode_bytes_head pos hi st = (head,sh) /\
  emit_op ADD [Var source;pos] sh = (Var addr,sa) /\
  emit_op MLOAD [Var addr] sa = (cnt,sl) /\
  fn_has_code st sh func /\ fn_has_code sh sa func /\ fn_has_code sa sl func /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts st sh) /\
  st.cs_next_var <= sh.cs_next_var /\
  abi_malformed_entry H0 ctx func cenv cx es st sites dstid live
    (Var source) hi pos dst B L xs p d outsz s /\
  abi_decode_ptr_window G tn s source (n2w B) L /\
  op_prov G pos = NONE /\ op_taint tn pos = {} /\
  op_prov G hi = NONE /\ op_taint tn hi = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  (?u H z.
     u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
     u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
     (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort u,H,z))) \/
  (p+32 <= L /\ w2n (mload (B+p) s) = abi_head_word (DROP p xs) /\
   EVERY (abi_decoder_operand_live sl.cs_next_var) [head;cnt;hi] /\
   ?v H z.
     eval_operand head v = SOME (n2w (p+32)) /\
     eval_operand cnt v = SOME (mload (B+p) s) /\
     eval_operand hi v = SOME (n2w L) /\
     op_prov H head = NONE /\ op_taint z head = {} /\
     op_prov H cnt = NONE /\ op_taint z cnt = {} /\
     op_prov H hi = NONE /\ op_taint z hi = {} /\
     allocas_from lo v /\ (ctx_has_dalloca ctx ==> allocas_below_fmp v) /\ ~v.vs_halted /\
     v.vs_current_bb = sl.cs_current_bb /\ v.vs_inst_idx = LENGTH sl.cs_current_insts /\
     v.vs_accounts = s.vs_accounts /\ v.vs_transient = s.vs_transient /\
     v.vs_call_ctx = s.vs_call_ctx /\ v.vs_immutables = s.vs_immutables /\
     (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK v,H,z)))
Proof
  disch_then (mk_asm "head_cut") >> disch_then (mk_asm "load_cut") >>
  strip_tac >>
  imp_res_tac abi_decode_bytes_head_fragment_shape >>
  fs[abi_malformed_entry_def, abi_malformed_allocated_window_def] >>
  `L < dimword(:256)` by decide_tac >>
  asm_x "head_cut" drule_all >>
  disch_then (qspec_then `PG`
    (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) STRIP_ASSUME_TAC)) >>
  rename1 `r = s with <|vs_vars := r.vs_vars; vs_inst_idx := _|>` >>
  `r.vs_labels = s.vs_labels /\ r.vs_memory = s.vs_memory /\
   r.vs_allocas = s.vs_allocas /\ r.vs_alloca_next = s.vs_alloca_next /\
   ~r.vs_halted /\ r.vs_current_bb = sh.cs_current_bb /\
   r.vs_inst_idx = LENGTH sh.cs_current_insts /\
   r.vs_accounts = s.vs_accounts /\ r.vs_transient = s.vs_transient /\
   r.vs_call_ctx = s.vs_call_ctx /\ r.vs_immutables = s.vs_immutables` by
    (qpat_assum `r = s with <|vs_vars := _; vs_inst_idx := _|>`
      (once_rewrite_tac o single) >> simp[]) >>
  `not_fresh_at st source` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  `abi_decode_ptr_window G' tn' r source (n2w B) L` by
    (irule abi_decode_ptr_window_frame >> metis_tac[]) >>
  `allocas_from lo r` by
    (simp[allocas_from_def] >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE[allocas_from_def])) >>
  `B+p+32 <= r.vs_alloca_next` by
    (drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
     drule_all alloca_site_registered_below >> decide_tac) >>
  `eval_operand pos r = SOME (n2w p) /\ op_prov G' pos = NONE /\ op_taint tn' pos = {}` by
    metis_tac[] >>
  `eval_operand hi r = SOME (n2w L) /\ op_prov G' hi = NONE /\ op_taint tn' hi = {} /\
   abi_decoder_operand_live sh.cs_next_var hi` by
    metis_tac[abi_decoder_operand_live_mono] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by
    (qpat_assum `r = s with <|vs_vars := _; vs_inst_idx := _|>` SUBST1_TAC >>
     simp[allocas_below_fmp_def] >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s`
       (ACCEPT_TAC o SRULE [allocas_below_fmp_def])) >>
  asm_x "load_cut" drule_all >> disch_then (qspec_then `PG` strip_assume_tac) >>
  `!op. abi_decoder_operand_live sh.cs_next_var op ==>
    eval_operand op loaded = eval_operand op r /\
    op_prov HG op = op_prov G' op /\ op_taint th op = op_taint tn' op` by
    (gen_tac >> Cases_on `op` >>
     simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def,
          eval_operand_def, op_prov_def, op_taint_def] >> metis_tac[op_taint_def]) >>
  `sh.cs_next_var <= sl.cs_next_var` by
    metis_tac[emit_op_extends_next_var, arithmeticTheory.LESS_EQ_TRANS] >>
  `abi_decoder_operand_live sl.cs_next_var head /\
   abi_decoder_operand_live sl.cs_next_var cnt /\
   abi_decoder_operand_live sl.cs_next_var hi` by
    (simp[] >> metis_tac[abi_decoder_operand_live_mono, abi_decoder_operand_live_emit]) >>
  `B+p < dimword(:256)` by decide_tac >>
  `abi_decode_load MLOAD (n2w (B+p):bytes32) r = mload (B+p) s` by
    simp[abi_decode_load_def, w2n_n2w, LESS_MOD, mload_def] >>
  `abi_decode_load MLOAD (n2w (B+p):bytes32) s = n2w (abi_head_word (DROP p xs)) /\
   abi_head_word (DROP p xs) < dimword(:256)` by
    (irule abi_checked_offset_load >> qexists_tac `L` >> simp[abi_decode_source_def]) >>
  `w2n (n2w (B+p):bytes32) = B+p` by metis_tac[w2n_n2w, LESS_MOD] >>
  `w2n (mload (B+p) s) = abi_head_word (DROP p xs)` by
    gvs[abi_decode_load_def, w2n_n2w, LESS_MOD] >>
  disj2_tac >> simp[] >> qexistsl_tac [`loaded`, `HG`, `th`] >> simp[] >>
  `eval_operand head loaded = SOME (n2w (p+32)) /\
   eval_operand hi loaded = SOME (n2w L) /\
   op_prov HG head = NONE /\ op_taint th head = {} /\
   op_prov HG hi = NONE /\ op_taint th hi = {}` by metis_tac[] >>
  simp[] >> rpt gen_tac >> metis_tac[gas_origin_ptr_path_append, APPEND_NIL]
QED

val dynarray_load_check_code = ``[
  mk_inst load_id MLOAD [Var src] [count_var];
  mk_inst clamp_id GT [Var count_var; Lit (n2w max_count)] [over];
  mk_inst len_ok_id ISZERO [Var over] [len_ok];
  mk_inst len_assert_id ASSERT [Var len_ok] [];
  mk_inst data_id MUL [Var count_var; Lit (n2w stride)] [payload];
  mk_inst avail_id ADD [Var payload; Lit 32w] [avail];
  mk_inst end_id ADD [Var src; Var avail] [endp];
  mk_inst past_id GT [Var endp; Var hi] [past];
  mk_inst end_ok_id ISZERO [Var past] [end_ok];
  mk_inst end_assert_id ASSERT [Var end_ok] []]``

Theorem abi_decode_dynarray_absolute_prefix_code[local]:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) ==>
  ?load_id clamp_id len_ok_id len_assert_id data_id avail_id end_id past_id
       end_ok_id end_assert_id count_var over len_ok payload avail endp past end_ok.
    addr = Var src /\ load_id = sa.cs_next_id /\
    count_var = STRING #"%" (toString sa.cs_next_var) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++ ^dynarray_load_check_code /\
    ALL_DISTINCT [src; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
    ALL_DISTINCT [hi; count_var; over; len_ok; payload; avail; endp; past; end_ok]
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [abi_decode_dynarray_memory_prefix_trace,
    compile_abi_dec_addr_zero, abi_decode_dynarray_memory_end_guard_eq,
    abi_decode_dynarray_end_guard_def, abi_decode_dynarray_end_def,
    abi_decode_count_guard_def, abi_decode_le_guard_def, comp_bind_def,
    comp_ignore_bind_def, comp_return_def, emit_op_def, emit_void_def,
    fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[] >>
  map_every (fn n => qexists_tac `sa.cs_next_id + ^(numSyntax.term_of_int n)`)
    [1,2,3,4,5,6,7,8,9] >>
  map_every (fn n => qexists_tac
    `STRING #"%" (toString (sa.cs_next_var + ^(numSyntax.term_of_int n)))`)
    [1,2,3,4,5,6,7] >>
  qpat_x_assum `abi_decoder_operand_live _ (Var src)` mp_tac >>
  qpat_x_assum `abi_decoder_operand_live _ (Var hi)` mp_tac >>
  simp[abiDecoderReentryTheory.abi_decoder_operand_live_def,
       abiDecoderReentryTheory.abi_decoder_older_vars_def,
       ALL_DISTINCT, ASCIInumbersTheory.toString_inj]
QED

Theorem abi_decode_dynarray_read_window_anchored[local]:
  insts = pre ++ ^dynarray_load_check_code ++ rest /\
  ALL_DISTINCT [src; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  ALL_DISTINCT [hi; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  anchored_before insts (LENGTH pre) (LENGTH pre+7) hi ==>
  read_window_anchored insts (LENGTH pre) (LENGTH pre+9)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `anchored_before insts (LENGTH pre) (LENGTH pre+6) src` by
    (irule (cj 1 anchored_before_rules) >>
     qexistsl_tac [`LENGTH pre`, `LENGTH pre`] >>
     qpat_x_assum `insts = _` SUBST_ALL_TAC >>
     simp[relationTheory.RTC_REFL, EL_APPEND_EQN, mk_inst_def] >>
     disch_then (qx_choose_then `i` (map_every assume_tac o CONJUNCTS) o
       REWRITE_RULE [writes_between_def]) >>
     fs[MIN_DEF, MAX_DEF] >>
     `i = LENGTH pre \/ i = LENGTH pre+1 \/ i = LENGTH pre+2 \/
       i = LENGTH pre+3 \/ i = LENGTH pre+4 \/ i = LENGTH pre+5` by decide_tac >>
     gvs[EL_APPEND_EQN, mk_inst_def]) >>
  qpat_x_assum `insts = _` SUBST_ALL_TAC >>
  simp[read_window_anchored_def, EL_APPEND_EQN, mk_inst_def] >>
  qx_gen_tac `p` >> strip_tac >>
  `p = LENGTH pre+1 \/ p = LENGTH pre+2 \/ p = LENGTH pre+3 \/
    p = LENGTH pre+4 \/ p = LENGTH pre+5 \/ p = LENGTH pre+6 \/
    p = LENGTH pre+7 \/ p = LENGTH pre+8 \/ p = LENGTH pre+9` by decide_tac >>
  gvs[EL_APPEND_EQN, mk_inst_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  rpt strip_tac >> gvs[] >>
  disj1_tac >>
  FIRST [qexists_tac `LENGTH pre` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+1` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+2` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+4` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+5` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+6` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+7` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+8` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC]
QED

Theorem abi_decode_dynarray_read_reject_check[local]:
  ALL_DISTINCT [src; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  ALL_DISTINCT [hi; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  lookup_var src t = SOME (n2w p) /\ lookup_var hi t = SOME (n2w h) /\
  lookup_var count_var t = SOME len /\
  h < dimword (:256) /\ max_count < dimword (:256) /\
  p+32+max_count*stride < dimword (:256) /\
  (max_count < w2n len \/ h < p+32+w2n len*stride) ==>
  pure_decode_run (TL ^dynarray_load_check_code) t
Proof
  simp[ALL_DISTINCT, lookup_var_def] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `w2n len <= max_count` >-
    (`w2n len * stride <= max_count * stride` by simp[LE_MULT_RCANCEL] >>
     `p + (w2n len * stride + 32) < dimword (:256)` by decide_tac >>
     `w2n (n2w p + (len * n2w stride + 32w):bytes32) > h` by
       (`len * n2w stride = (n2w (w2n len * stride):bytes32)` by
          metis_tac[word_mul_n2w, n2w_w2n] >>
        simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac) >>
     RULE_ASSUM_TAC (CONV_RULE (TRY_CONV (RAND_CONV SYM_CONV))) >>
     rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
       [Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
        operand_only_opcode_def, mk_inst_def, step_inst_base_opcode_eqs,
        exec_pure1_def, exec_pure2_def, eval_operand_def, lookup_var_def,
        update_var_def, FLOOKUP_UPDATE, FUPDATE_LIST_THM, bool_to_word_def])) >>
     gvs[FLOOKUP_UPDATE, AllCaseEqs()]) >>
  `w2n len > max_count` by decide_tac >>
  RULE_ASSUM_TAC (CONV_RULE (TRY_CONV (RAND_CONV SYM_CONV))) >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
    [Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
     operand_only_opcode_def, mk_inst_def, step_inst_base_opcode_eqs,
     exec_pure1_def, exec_pure2_def, eval_operand_def, lookup_var_def,
     update_var_def, FLOOKUP_UPDATE, FUPDATE_LIST_THM, bool_to_word_def]))
QED

Theorem abi_decode_dynarray_short_head_stop[local]:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
  bb.bb_instructions = pre ++ ^dynarray_load_check_code ++ rest /\
  s.vs_inst_idx = LENGTH pre /\
  ALL_DISTINCT [src; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  ALL_DISTINCT [hi; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  anchored_before bb.bb_instructions (LENGTH pre) (LENGTH pre+7) hi /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off <= cap /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_count < dimword (:256) /\ max_count*stride < 2 ** 254 /\ hi_off < src_off+32 /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `read_window_anchored bb.bb_instructions (LENGTH pre) (LENGTH pre+9)` by
    metis_tac[abi_decode_dynarray_read_window_anchored] >>
  `LENGTH pre < LENGTH bb.bb_instructions /\
    EL (LENGTH pre) bb.bb_instructions = mk_inst load_id MLOAD [Var src] [count_var]` by
    simp[EL_APPEND_EQN] >>
  `TAKE 9 (DROP (SUC (LENGTH pre)) bb.bb_instructions) = TL ^dynarray_load_check_code` by
    (qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     PURE_ONCE_REWRITE_TAC [rich_listTheory.DROP_SUC] >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
     simp[]) >>
  `!t p h. h < p+32 /\ h < dimword (:256) /\ max_count < dimword (:256) /\
  p+32+max_count*stride < dimword (:256) /\
       lookup_var src t = SOME (n2w p) /\ lookup_var hi t = SOME (n2w h) ==>
      ?u. step_inst_base (mk_inst load_id MLOAD [Var src] [count_var]) t = OK u /\
        !v. pure_decode_run (TL ^dynarray_load_check_code)
         (update_var count_var v u with vs_inst_idx := SUC t.vs_inst_idx)` by
    (rpt strip_tac >>
     qexists_tac `update_var count_var (mload (w2n (n2w p : bytes32)) t) t` >>
     conj_tac >-
       simp[step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def, eval_operand_def] >>
     gen_tac >> irule abi_decode_dynarray_read_reject_check >>
     asm_rewrite_tac [] >> qexistsl_tac [`h`, `v`, `p`] >>
     fs[ALL_DISTINCT, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     disj2_tac >> decide_tac) >>
  `b+hi_off < dimword (:256) /\ b+src_off+32+max_count*stride < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `?u. step_inst_base (mk_inst load_id MLOAD [Var src] [count_var]) s = OK u /\
       !v. pure_decode_run (TL ^dynarray_load_check_code)
         (update_var count_var v u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (first_x_assum (qspecl_then [`s`, `b+src_off`, `b+hi_off`] mp_tac) >> simp[]) >>
  qpat_x_assum `bb.bb_instructions = _` kall_tac >>
  simp_tac bool_ss [decode_stop_def, in_decode_abort_prefix_def,
    decode_abort_prefix_at_def, decode_prefix_reloc_ok_def] >>
  asm_simp_tac (srw_ss()) [mk_inst_def] >>
  conj_tac >-
    (qexistsl_tac [`LENGTH pre+9`, `u`] >> fs[mk_inst_def] >>
     gen_tac >> qpat_x_assum `!v. pure_decode_run _ _` (qspec_then `v` mp_tac) >>
     simp[]) >>
  map_every qx_gen_tac [`reloc`, `t`] >> strip_tac >>

  `reloc src = reloc hi` by
    (qpat_assum `!u v b sz. _ ==> reloc u = reloc v`
       (qspecl_then [`src`, `hi`, `b`, `cap`] mp_tac) >> simp[]) >>
  `reloc hi+cap < 2 ** 254` by
    (qpat_assum `!v b sz. FLOOKUP G v = SOME (b,sz) ==> _ /\ _`
       (qspecl_then [`hi`, `b`, `cap`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (mp_tac o CONJUNCT2) >>
     qpat_assum `b + cap < _` mp_tac >>
     simp_tac (srw_ss()) [] >> decide_tac) >>
  `reloc hi+hi_off < dimword (:256) /\
    reloc hi+src_off+32+max_count*stride < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `lookup_var src t = SOME (n2w (reloc hi+src_off)) /\
    lookup_var hi t = SOME (n2w (reloc hi+hi_off))` by
    (qpat_assum `!v. ~retpc_var func v /\ _ ==> _` (fn th =>
       map_every (fn nm => mp_tac (Q.SPEC nm th)) [`src`, `hi`]) >>
     asm_simp_tac (srw_ss()) [reloc_var_val_def] >>
     PURE_REWRITE_TAC [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC,
       WORD_ADD_SUB_SYM, WORD_SUB_REFL, WORD_ADD_0] >> simp[WORD_ADD_COMM]) >>
  qpat_assum `!t p h. _ ==> _`
    (qspecl_then [`t`, `reloc hi+src_off`, `reloc hi+hi_off`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `moved` strip_assume_tac) >>
  qexistsl_tac [`LENGTH pre+9`, `moved`] >>
  fs[mk_inst_def]
QED


Theorem malformed_dynarray_short_head_outcome:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hi) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off <= cap /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_count < dimword (:256) /\ max_count*stride < 2 ** 254 /\ hi_off < src_off+32 /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\
  (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM src i.inst_outputs) /\
  (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM hi i.inst_outputs) /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  decode_stop G tn func s /\
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_dynarray_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`, `avail_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `count_var`, `over`, `len_ok`,
     `payload`, `avail`, `endp`, `past`, `end_ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `fn_has_code sa sb func`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
  asm_rewrite_tac [IS_PREFIX_APPEND] >>
  disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `suffix` assume_tac))) >>
  `bb.bb_instructions = sa.cs_current_insts ++ ^dynarray_load_check_code ++ suffix` by
    simp[APPEND_ASSOC] >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  qpat_x_assum `!bb. lookup_block _ _ = SOME bb ==> _`
    (drule_then assume_tac) >>
  `!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb` by
    (rpt strip_tac >>
     `lookup_block s.vs_current_bb func.fn_blocks = SOME blk` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  `!v. (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM v i.inst_outputs) ==>
       ~retpc_var func v` by
    (gen_tac >> strip_tac >> strip_tac >>
     qpat_assum `retpc_shape_ok func`
       (mp_tac o Q.SPECL [`i`,`v`] o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
     simp[]) >>
  `~retpc_var func src /\ ~retpc_var func hi` by
    (conj_tac >> first_x_assum irule >> metis_tac[]) >>
  `anchored_before bb.bb_instructions (LENGTH sa.cs_current_insts)
     (LENGTH sa.cs_current_insts+7) hi` by
    (qpat_assum `s.vs_inst_idx = _` (fn idx =>
       qpat_assum `anchored_before bb.bb_instructions _ _ hi`
         (ACCEPT_TAC o REWRITE_RULE [idx]))) >>
  `decode_stop G tn func s` by (drule_all abi_decode_dynarray_short_head_stop >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  drule_all decode_stop_at_block >> strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`, `fuel` |-> `0`]
    decode_abort_prefix_block_replay) >> simp[] >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run 0 ctx func PG G tn s` >>
  rename1 `ghost_run 0 ctx func PG G tn s = (H,z)` >>
  `post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
   post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  qexistsl_tac [`post`,`H`,`z`] >> simp[] >>
  rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
  qexists_tac `0` >> simp[]
QED

Theorem abi_decode_dynarray_stop_after_count:
  code = TL ^dynarray_load_check_code /\
  ALL_DISTINCT [src; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  ALL_DISTINCT [hi; count_var; over; len_ok; payload; avail; endp; past; end_ok] /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
  DROP s.vs_inst_idx bb.bb_instructions = code ++ rest /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\
  FLOOKUP G count_var = NONE /\ 0 < cap /\
  src_off <= cap /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_count < dimword (:256) /\ max_count*stride < 2 ** 254 /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\ lookup_var count_var s = SOME n /\
  (max_count < w2n n \/ hi_off < src_off+32+w2n n*stride) /\
  ~retpc_var func src /\ ~retpc_var func hi /\ ~retpc_var func count_var /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  op_taint tn (Var count_var) = {} ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `b+hi_off < dimword (:256) /\
   b+src_off+32+max_count*stride < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `pure_decode_run code s` by
    (qpat_assum `code = _` SUBST1_TAC >>
     irule abi_decode_dynarray_read_reject_check >>
     asm_rewrite_tac [] >>
     qexistsl_tac [`b+hi_off`, `n`, `b+src_off`] >>
     simp[] >> decide_tac) >>
  `decode_abort_prefix_at bb s` by
    (irule pure_decode_run_abort_prefix_at >>
     qpat_assum `DROP _ _ = _ ++ _` (pure_once_rewrite_tac o single) >>
     metis_tac[pure_decode_run_append]) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3])` by
    (strip_tac >>
     `EL s.vs_inst_idx bb.bb_instructions =
        mk_inst clamp_id GT [Var count_var; Lit (n2w max_count)] [over]` by
       (qpat_x_assum `DROP _ _ = _ ++ _` mp_tac >>
        simp[Once rich_listTheory.DROP_CONS_EL]) >>
     fs[mk_inst_def]) >>
  simp[decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def] >>
  map_every qx_gen_tac [`reloc`, `t`] >> strip_tac >>
  `reloc src = reloc hi` by
    (qpat_assum `!u v b sz. _ ==> reloc u = reloc v`
       (qspecl_then [`src`, `hi`, `b`, `cap`] mp_tac) >> simp[]) >>
  `reloc hi+cap < 2 ** 254` by
    (qpat_assum `!v b sz. FLOOKUP G v = SOME (b,sz) ==> _ /\ _`
       (qspecl_then [`hi`, `b`, `cap`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (mp_tac o CONJUNCT2) >>
     qpat_assum `b + cap < _` mp_tac >>
     simp_tac (srw_ss()) [] >> decide_tac) >>
  `reloc hi+hi_off < dimword (:256) /\
   reloc hi+src_off+32+max_count*stride < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `lookup_var src t = SOME (n2w (reloc hi+src_off)) /\
   lookup_var hi t = SOME (n2w (reloc hi+hi_off)) /\
   lookup_var count_var t = SOME n` by
    (qpat_assum `!v. ~retpc_var func v /\ _ ==> _` (fn th =>
       map_every (fn nm => mp_tac (Q.SPEC nm th)) [`src`, `hi`, `count_var`]) >>
     asm_simp_tac (srw_ss()) [reloc_var_val_def] >>
     PURE_REWRITE_TAC [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC,
       WORD_ADD_SUB_SYM, WORD_SUB_REFL, WORD_ADD_0] >> simp[WORD_ADD_COMM]) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      ((EL s.vs_inst_idx bb.bb_instructions).inst_opcode = MLOAD \/
       (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = ILOAD \/
       (EL s.vs_inst_idx bb.bb_instructions).inst_opcode = SHA3))` by fs[] >>
  `pure_decode_run code t` by
    (qpat_assum `code = _` SUBST1_TAC >>
     irule abi_decode_dynarray_read_reject_check >>
     asm_rewrite_tac [] >>
     qexistsl_tac [`reloc hi+hi_off`, `n`, `reloc hi+src_off`] >>
     simp[] >> decide_tac) >>
  `pure_decode_run (code ++ rest) t` by metis_tac[pure_decode_run_append] >>
  qpat_assum `~(s.vs_inst_idx < LENGTH _ /\ _)`
    (fn nonread => qpat_assum `DROP _ _ = code ++ rest`
      (fn suffix => simp_tac bool_ss [nonread, suffix])) >>
  qpat_assum `code = _` (fn eq =>
    qpat_assum `pure_decode_run (code ++ rest) t` (ACCEPT_TAC o SRULE [eq]))
QED

Theorem malformed_dynarray_readable_head_revert:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off+32 <= hi_off /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_count < dimword (:256) /\ max_count*stride < 2 ** 254 /\
  abi_decode_ptr_window G tn s src (n2w (b+src_off)) (hi_off-src_off) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\ b+src_off+32 <= s.vs_alloca_next /\
  (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM src i.inst_outputs) /\
  (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM hi i.inst_outputs) /\
  op_taint tn (Var hi) = {} /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  n = w2n (mload (b+src_off) s) /\
  (max_count < n \/ hi_off < src_off+32+n*stride) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_dynarray_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`, `avail_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `count_var`, `over`, `len_ok`,
     `payload`, `avail`, `endp`, `past`, `end_ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  `?v sl. emit_op MLOAD [Var src] sa = (v,sl)` by metis_tac[pairTheory.PAIR] >>
  drule emitted_insts_emit_op >> strip_tac >>
  `v = Var count_var` by simp[] >>
  `sl.cs_current_bb = sa.cs_current_bb` by metis_tac[emit_op_same_blocks, same_blocks_def] >>
  `?bb suffix. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
      bb.bb_instructions = sa.cs_current_insts ++ ^dynarray_load_check_code ++ suffix` by
    (qpat_assum `fn_has_code sa sb func`
       (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
     simp[IS_PREFIX_APPEND, APPEND_ASSOC] >> metis_tac[]) >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  `cs_extends sa sl /\ cs_extends sl sb` by
    (conj_tac >- metis_tac[emit_op_extends_next_var] >>
     irule cs_extends_same_block >> imp_res_tac emit_op_same_blocks >> fs[inst_extends_def, same_blocks_def, IS_PREFIX_APPEND, APPEND_ASSOC]) >>
  `fn_has_code sa sl func` by metis_tac[fn_has_code_split] >>
  `b+src_off < dimword (:256) /\ src_off <= cap` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `lookup_var src s = SOME (n2w (b+src_off)) /\ ptr_covers G tn src s 32 /\
   op_taint tn (Var src) = {} /\
   (!i. w2n (n2w (b+src_off):bytes32) <= i /\
        i < w2n (n2w (b+src_off):bytes32) + 32 ==> i NOTIN tn.t_mem)` by
    (qpat_assum `abi_decode_ptr_window _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [abi_decode_ptr_window_def]) >>
     simp[] >> rpt conj_tac
     >- (irule ptr_covers_mono >> qexists_tac `hi_off-src_off` >> simp[])
     >- fs[ptr_covers_def]
     >> rpt strip_tac >> qpat_assum `!i. _ ==> i NOTIN tn.t_mem` irule >> decide_tac) >>
  `not_fresh_at sa src /\ not_fresh_at sa hi` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  qabbrev_tac `u = update_var count_var (mload (b+src_off) s) s` >>
  `run_inst_seq (emitted_insts sa sl) s = OK u` by
    simp[Abbr `u`, run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
      exec_read1_def, eval_operand_def, w2n_n2w, LESS_MOD] >>
  drule_all emit_mload_clean_endpoint_ptr_origin_core_exact_frame >>
  disch_then (qspecl_then [`ARB`, `cx`, `ctx`, `PG`, `ARB`]
    (qx_choosel_then [`H0`, `tn0`] (map_every assume_tac o CONJUNCTS))) >>
  qabbrev_tac `t = u with vs_inst_idx := LENGTH sl.cs_current_insts` >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,H0,tn0)` by
    (rpt gen_tac >> simp[Abbr `t`, NoAsms] >>
     qpat_assum `!D lower explicit ctx' func. _ ==> gas_origin_ptr_path _ _ _ _`
       (qspecl_then [`D`, `lo`, `explicit`, `ctx`, `func`] mp_tac) >>
     simp[w2n_n2w, LESS_MOD]) >>
  suspend "after_load"
QED

Resume malformed_dynarray_readable_head_revert[after_load]:
  `lookup_block t.vs_current_bb func.fn_blocks = SOME bb` by
    (simp_tac (srw_ss()) [Abbr `t`, Abbr `u`, update_var_def] >>
     qpat_assum `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` ACCEPT_TAC) >>
  `t.vs_inst_idx = SUC (LENGTH sa.cs_current_insts)` by
    simp[Abbr `t`, ADD1] >>
  `DROP t.vs_inst_idx bb.bb_instructions = TL ^dynarray_load_check_code ++ suffix` by
    (qpat_assum `t.vs_inst_idx = _` (pure_once_rewrite_tac o single) >>
     qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     PURE_REWRITE_TAC [rich_listTheory.DROP_SUC, GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
     simp[]) >>
  `!blk. MEM blk func.fn_blocks /\ blk.bb_label = t.vs_current_bb ==> blk = bb` by
    (rpt strip_tac >>
     `lookup_block t.vs_current_bb func.fn_blocks = SOME blk` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  `!v i. MEM i (fn_insts func) /\ MEM v i.inst_outputs /\
       ~MEM i.inst_opcode [RETPC_PARAM; ASSIGN; PHI] ==> ~retpc_var func v` by
    (map_every qx_gen_tac [`arg`,`opinst`] >> strip_tac >> strip_tac >>
     qpat_assum `retpc_shape_ok func`
       (mp_tac o Q.SPECL [`opinst`,`arg`] o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >> fs[]) >>
  `~retpc_var func src /\ ~retpc_var func hi` by
    (conj_tac >> qpat_assum `!v i. MEM i (fn_insts func) /\ _ ==> ~retpc_var func v` irule
     >- (qpat_assum `?i. MEM i (fn_insts func) /\ _ /\ MEM src i.inst_outputs`
           (qx_choose_then `producer` strip_assume_tac) >>
         qexists_tac `producer` >> simp[])
     >> qpat_assum `?i. MEM i (fn_insts func) /\ _ /\ MEM hi i.inst_outputs`
          (qx_choose_then `producer` strip_assume_tac) >>
     qexists_tac `producer` >> simp[]) >>
  `~retpc_var func count_var` by
    (first_x_assum irule >>
     qexists_tac `mk_inst load_id MLOAD [Var src] [count_var]` >>
     simp[mk_inst_def] >>
     irule lookup_block_fn_insts >>
     qexistsl_tac [`bb`, `s.vs_current_bb`] >> simp[MEM_APPEND, mk_inst_def]) >>
  `lookup_var src t = SOME (n2w (b+src_off)) /\ lookup_var hi t = SOME (n2w (b+hi_off)) /\
   FLOOKUP H0 src = SOME (b,cap) /\ FLOOKUP H0 hi = SOME (b,cap) /\
   op_taint tn0 (Var src) = {} /\ op_taint tn0 (Var hi) = {}` by
    (simp[Abbr `t`, lookup_var_def] >> fs[GSYM lookup_var_def] >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (fn th => map_every (fn x => mp_tac (Q.SPEC x th)) [`src`,`hi`]) >> simp[]) >>
  `lookup_var count_var t = SOME (mload (b+src_off) s) /\
   FLOOKUP H0 count_var = NONE /\ op_taint tn0 (Var count_var) = {}` by
    (qpat_assum `v = Var count_var` SUBST_ALL_TAC >> fs[Abbr `t`, Abbr `u`, op_prov_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `decode_stop H0 tn0 func t` by
    (mp_tac (Q.INST [`code` |-> `TL ^dynarray_load_check_code`,
       `n` |-> `mload (b+src_off) s`, `rest` |-> `suffix`,
       `s` |-> `t`, `G` |-> `H0`, `tn` |-> `tn0`]
       abi_decode_dynarray_stop_after_count) >> simp[] >> disch_then irule >>
     qpat_assum `n = w2n _` SUBST_ALL_TAC >>
     qpat_assum `max_count < w2n _ \/ _` mp_tac >>
     simp_tac bool_ss [AC MULT_COMM MULT_ASSOC, AC ADD_COMM ADD_ASSOC]) >>
  `~t.vs_halted /\ allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
   t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
   t.vs_call_ctx = s.vs_call_ctx /\ t.vs_immutables = s.vs_immutables` by
    (simp[Abbr `t`, Abbr `u`, update_var_def, allocas_from_def, allocas_below_fmp_def] >>
     fs[allocas_from_def, allocas_below_fmp_def]) >>
  drule_all decode_stop_at_block >> strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`, `fuel` |-> `0`, `s` |-> `t`]
    decode_abort_prefix_block_replay) >> simp[] >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run 0 ctx func PG H0 tn0 t` >>
  rename1 `ghost_run 0 ctx func PG H0 tn0 t = (H,z)` >>
  `post.vs_accounts = t.vs_accounts /\ post.vs_transient = t.vs_transient /\
   post.vs_call_ctx = t.vs_call_ctx /\ post.vs_immutables = t.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,func,PG)
     (t,H0,tn0) [] (Abort Revert_abort post,H,z)` by
    (rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
     qexists_tac `0` >> simp[]) >>
  qexistsl_tac [`post`,`H`,`z`] >> simp[] >>
  rpt gen_tac >> metis_tac[gas_origin_ptr_path_append, APPEND_NIL]
QED
Finalise malformed_dynarray_readable_head_revert
