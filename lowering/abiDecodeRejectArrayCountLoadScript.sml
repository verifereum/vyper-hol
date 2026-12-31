(* The bounded dynamic-array count load and its decode-stop route. *)
Theory abiDecodeRejectArrayCountLoad
Ancestors
  abiMalformedRecursiveInterface abiMalformedNavigation abiDecoderReentry
  abiDecoderBytesBound abiDecodePtrMemberFrame exprSimAccounts stateRelProj
  allocaSiteResource fragGasOriginPtr loweringStateRelDefs ptrDiscipline
  venomState abiDecoderContract abiDecoderDynarrayMemoryPrefix
  abiDecoderDynarrayBound abiDecoderGuards abiDecoderGuard abiDecoderRange
  ptrSafeRun decodeAbortDefs decodeStopReach decodeAbortBlock fragGasOrigin fragExec
  fragGasSeqAbort fragGasMode fragGasPath fragGasPathPtr venomInstProofs
  venomExecProps unitShapeDefs decoderNavigationPtr stateFrame
  venomExecSemantics venomInst compileEnv
  emitHelper emitHelperProps bodyPtrDefs exprLoweringProps reasonCopySourcePtr finite_map words arithmetic list rich_list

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

Theorem abi_decode_dynarray_absolute_prefix_code:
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

Theorem abi_decode_dynarray_absolute_anchor_code:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  lookup_block sa.cs_current_bb func.fn_blocks = SOME bb ==>
  (?rest. bb.bb_instructions = sa.cs_current_insts ++ rest) /\
  MEM (Var src) (EL (LENGTH sa.cs_current_insts) bb.bb_instructions).inst_operands /\
  ~writes_between bb.bb_instructions hi
    (LENGTH sa.cs_current_insts) (LENGTH sa.cs_current_insts+7)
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
  simp[IS_PREFIX_APPEND] >>
  disch_then (qx_choose_then `suffix` assume_tac) >>
  `bb.bb_instructions = sa.cs_current_insts ++ (^dynarray_load_check_code ++ (suffix))` by
    simp[APPEND_ASSOC] >>
  simp[EL_APPEND_EQN, mk_inst_def] >>
  strip_tac >>
  qpat_x_assum `writes_between _ _ _ _`
    (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  `i = LENGTH sa.cs_current_insts \/
   i = LENGTH sa.cs_current_insts+1 \/
   i = LENGTH sa.cs_current_insts+2 \/
   i = LENGTH sa.cs_current_insts+3 \/
   i = LENGTH sa.cs_current_insts+4 \/
   i = LENGTH sa.cs_current_insts+5 \/
   i = LENGTH sa.cs_current_insts+6` by decide_tac >>
  gvs[EL_APPEND_EQN, mk_inst_def, ALL_DISTINCT]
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
  `!i. LENGTH pre <= i /\ i < LENGTH pre + 10 ==>
     EL i insts = EL (i - LENGTH pre) ^dynarray_load_check_code` by
    simp[EL_APPEND_EQN] >>
  `LENGTH pre + 9 < LENGTH insts` by simp[] >>
  qpat_x_assum `insts = _` kall_tac >>
  simp[read_window_anchored_def, mk_inst_def] >>
  qx_gen_tac `p` >> strip_tac >>
  `p = LENGTH pre+1 \/ p = LENGTH pre+2 \/ p = LENGTH pre+3 \/
    p = LENGTH pre+4 \/ p = LENGTH pre+5 \/ p = LENGTH pre+6 \/
    p = LENGTH pre+7 \/ p = LENGTH pre+8 \/ p = LENGTH pre+9` by decide_tac >>
  pop_assum (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  qpat_assum `!i. _ ==> EL i insts = _` (fn th => simp_tac (srw_ss()) [th]) >>
  simp_tac (srw_ss()) [mk_inst_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  rpt strip_tac >> simp[] >> disj1_tac
  >~ [`_ < LENGTH pre+1`] >- (qexists_tac `LENGTH pre` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+2`] >- (qexists_tac `LENGTH pre+1` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+3`] >- (qexists_tac `LENGTH pre+2` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+4`] >- (qexists_tac `LENGTH pre` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+5`] >- (qexists_tac `LENGTH pre+4` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+6`] >- (qexists_tac `LENGTH pre+5` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+7`] >- (qexists_tac `LENGTH pre+6` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+8`] >- (qexists_tac `LENGTH pre+7` >> simp[mk_inst_def])
  >~ [`_ < LENGTH pre+9`] >- (qexists_tac `LENGTH pre+8` >> simp[mk_inst_def])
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

(* Only the instructions through the failing assertion affect the result. *)
Theorem abi_decode_dynarray_memory_prefix_revert_observed:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var src s = SOME (n2w p) /\ lookup_var hi s = SOME (n2w h) /\
  h < dimword (:256) /\ max_count < dimword (:256) /\
  p+32+max_count*stride < dimword (:256) /\
  (max_count < w2n (mload p s) \/ h < p+32+w2n (mload p s)*stride) /\
  fn_has_code sa sb func /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (Abort Revert_abort post,H,z) ==>
  !obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort post)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_dynarray_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`, `avail_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `count_var`, `over`, `len_ok`,
     `payload`, `avail`, `endp`, `past`, `end_ok`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `u = update_var count_var (mload p s) s` >>
  `p < dimword (:256)` by decide_tac >>
  `step_inst_base (mk_inst load_id MLOAD [Var src] [count_var]) s = OK u` by
    simp[Abbr `u`, step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def,
         eval_operand_def, w2n_n2w] >>
  qabbrev_tac `t = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `count_var <> src /\ count_var <> hi` by
    (qpat_x_assum `ALL_DISTINCT (_::_)` mp_tac >>
     qpat_x_assum `ALL_DISTINCT (_::_)` mp_tac >>
     simp[ALL_DISTINCT, EQ_SYM_EQ]) >>
  qpat_x_assum `count_var = STRING _ _` (K ALL_TAC) >>
  `pure_decode_run (TL ^dynarray_load_check_code) t` by
    (irule abi_decode_dynarray_read_reject_check >>
     asm_simp_tac bool_ss [] >>
     qexistsl_tac [`h`,`mload p s`,`p`] >>
     fs[Abbr `t`, Abbr `u`, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `~t.vs_halted /\ t.vs_current_bb = s.vs_current_bb` by
    simp[Abbr `t`, Abbr `u`, update_var_def] >>
  `t.vs_inst_idx = SUC s.vs_inst_idx` by simp[Abbr `t`] >>
  drule_all pure_decode_run_zero_path >>
  disch_then (qx_choose_then `raw_post` assume_tac) >>
  `!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort raw_post)` by
    (gen_tac >> disch_then (assume_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
     `?bb. lookup_block s.vs_current_bb obs.fn_blocks = SOME bb /\
        isPREFIX ^dynarray_load_check_code (DROP s.vs_inst_idx bb.bb_instructions)` by
       (qpat_x_assum `?bb. lookup_block _ _ = _ /\ _`
          (qx_choose_then `bb` strip_assume_tac) >>
        qexists_tac `bb` >>
        qpat_x_assum `isPREFIX _ _` (qx_choose_then `rest` assume_tac o
          REWRITE_RULE [IS_PREFIX_APPEND]) >>
        conj_tac >-
          (qpat_assum `sb.cs_current_bb = _` (fn th =>
             RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th])) >> simp[]) >>
        asm_simp_tac bool_ss [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, IS_PREFIX_APPEND] >>
        qexists_tac `rest` >> REFL_TAC) >>
     drule instruction_prefix_cursor >> strip_tac >>
     `gas_path ctx obs t 0 (Abort Revert_abort raw_post)` by
       (first_x_assum (qspecl_then [`ctx`,`obs`,`bb`] mp_tac) >>
        qpat_assum `_.vs_current_bb = _.vs_current_bb` (fn th => PURE_REWRITE_TAC [th]) >>
        qpat_assum `_.vs_inst_idx = SUC _.vs_inst_idx` (fn th => PURE_REWRITE_TAC [th]) >>
        PURE_REWRITE_TAC [TL] >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
        DISCH_THEN ACCEPT_TAC) >>
     mp_tac (Q.SPECL [`F`,`ctx`,`obs`,`s`,`bb`,
       `mk_inst load_id MLOAD [Var src] [count_var]`,`u`,`0`,`Abort Revert_abort raw_post`]
       gas_marked_path_step) >>
     qunabbrev_tac `t` >>
     asm_simp_tac bool_ss [gas_marked_path_def] >>
     simp[mk_inst_def, is_terminator_def]) >>
  `gas_path ctx func s 0 (Abort Revert_abort post)` by
    (drule gas_origin_ptr_path_projections >> simp[] >> metis_tac[gas_path_ptr_erase]) >>
  `gas_path ctx func s 0 (Abort Revert_abort raw_post)` by simp[] >>
  `?fuel. run_from fuel ctx func s = Abort Revert_abort post` by
    metis_tac[gas_path_exit, exit_result_def] >>
  rename1 `run_from fuel ctx func s = Abort Revert_abort post` >>
  `?other. run_from other ctx func s = Abort Revert_abort raw_post` by
    metis_tac[gas_path_exit, exit_result_def] >>
  rename1 `run_from other ctx func s = Abort Revert_abort raw_post` >>
  `run_from (fuel+other) ctx func s = Abort Revert_abort post` by
    (irule gas_run_from_fuel_mono >> simp[] >> qexists_tac `fuel` >> simp[]) >>
  `run_from (fuel+other) ctx func s = Abort Revert_abort raw_post` by
    (irule gas_run_from_fuel_mono >> simp[] >> qexists_tac `other` >> simp[]) >>
  `raw_post = post` by metis_tac[exec_result_11] >>
  qpat_x_assum `raw_post = post` SUBST_ALL_TAC >> first_assum ACCEPT_TAC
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


Theorem malformed_dynarray_short_head_outcome_mode:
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
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  decode_stop G tn func s /\
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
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
  Cases_on `ghost_run retaint 0 ctx func PG G tn s` >>
  rename1 `ghost_run retaint 0 ctx func PG G tn s = (H,z)` >>
  `post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
   post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  qexistsl_tac [`post`,`H`,`z`] >> simp[] >>
  rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
  qexists_tac `0` >> simp[]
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
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  decode_stop G tn func s /\
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_dynarray_short_head_outcome_mode))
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

Theorem malformed_dynarray_readable_head_revert_mode:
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
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var hi) = {} /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  n = w2n (mload (b+src_off) s) /\
  (max_count < n \/ hi_off < src_off+32+n*stride) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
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
  drule_all emit_mload_clean_endpoint_ptr_origin_core_exact_frame_mode >>
  disch_then (qspecl_then [`retaint`, `ARB`, `cx`, `ctx`, `PG`, `ARB`]
    (qx_choosel_then [`H0`, `tn0`] (map_every assume_tac o CONJUNCTS))) >>
  qabbrev_tac `t = u with vs_inst_idx := LENGTH sl.cs_current_insts` >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,H0,tn0)` by
    (rpt gen_tac >> simp[Abbr `t`, NoAsms] >>
     qpat_assum `!D lower explicit ctx' func. _ ==> gas_origin_ptr_path retaint _ _ _ _`
       (qspecl_then [`D`, `lo`, `explicit`, `ctx`, `func`] mp_tac) >>
     simp[w2n_n2w, LESS_MOD]) >>
  suspend "after_load"
QED

Resume malformed_dynarray_readable_head_revert_mode[after_load]:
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
  Cases_on `ghost_run retaint 0 ctx func PG H0 tn0 t` >>
  rename1 `ghost_run retaint 0 ctx func PG H0 tn0 t = (H,z)` >>
  `post.vs_accounts = t.vs_accounts /\ post.vs_transient = t.vs_transient /\
   post.vs_call_ctx = t.vs_call_ctx /\ post.vs_immutables = t.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
     (t,H0,tn0) [] (Abort Revert_abort post,H,z)` by
    (rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
     qexists_tac `0` >> simp[]) >>
  qexistsl_tac [`post`,`H`,`z`] >> simp[] >>
  rpt gen_tac >> metis_tac[gas_origin_ptr_path_append, APPEND_NIL]
QED
Finalise malformed_dynarray_readable_head_revert_mode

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
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var hi) = {} /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  n = w2n (mload (b+src_off) s) /\
  (max_count < n \/ hi_off < src_off+32+n*stride) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_dynarray_readable_head_revert_mode)
QED

Theorem malformed_dynarray_head_load_outcome_mode:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ hi_off < src_off+32 ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hi) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off <= hi_off /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_count < dimword (:256) /\ max_count*stride < 2 ** 254 /\
  abi_decode_ptr_window G tn s src (n2w (b+src_off)) (hi_off-src_off) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\ b+hi_off <= s.vs_alloca_next /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var hi) = {} /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  n = w2n (mload (b+src_off) s) ==>
  (?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))) \/
  (src_off+32 <= hi_off /\ n <= max_count /\ src_off+32+n*stride <= hi_off)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `src_off <= cap` by decide_tac >>
  Cases_on `src_off+32 <= hi_off` >| [all_tac,
    (disj1_tac >>
     `op_taint tn (Var src) = {} /\ lookup_var src s = SOME (n2w (b+src_off))` by
       (fs[abi_decode_ptr_window_def, ptr_covers_def] >> metis_tac[optionTheory.SOME_11]) >>
     `hi_off < src_off+32` by decide_tac >>
     `!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
       anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hi` by
       metis_tac[] >>
     drule_all malformed_dynarray_short_head_outcome_mode >> strip_tac >> metis_tac[])] >>
  Cases_on `n <= max_count /\ src_off+32+n*stride <= hi_off` >- simp[] >>
  disj1_tac >>
  `b+src_off+32 <= s.vs_alloca_next` by decide_tac >>
  mp_tac (SPEC_ALL malformed_dynarray_readable_head_revert_mode) >>
  impl_tac >-
    (asm_simp_tac bool_ss [] >>
     qpat_assum `n = w2n (mload (b+src_off) s)` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     decide_tac) >>
  simp_tac bool_ss []
QED

Theorem malformed_dynarray_head_load_outcome:
  abi_decode_dynarray_memory_prefix (Var src) (Lit 0w) (Var hi)
    max_count stride sa = (addr,sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ hi_off < src_off+32 ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hi) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off <= hi_off /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_count < dimword (:256) /\ max_count*stride < 2 ** 254 /\
  abi_decode_ptr_window G tn s src (n2w (b+src_off)) (hi_off-src_off) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\ b+hi_off <= s.vs_alloca_next /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var hi) = {} /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  n = w2n (mload (b+src_off) s) ==>
  (?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))) \/
  (src_off+32 <= hi_off /\ n <= max_count /\ src_off+32+n*stride <= hi_off)
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_dynarray_head_load_outcome_mode)
QED
