Theory bodyFullAbiDecodeFiniteCasesObserved
Ancestors bodyPtrBopScalarSeq[qualified,ignore_grammar]
  bodyFullAbiDecodeFiniteObserved
  bodyFullAbiDecodeInputOrigin calldataOverwritePtr
  assignTuplePtrStoreWord exprSimProps emitHelperProps
  fragGasSeqPtr exprLoweringProps venomInst venomExecSemantics pred_set words
  bodyFullAbiDecodeDecoderFrame bodyFullAbiDecodeLeafCases stateRelProj
  stateFrame wordLoadStorePtr bodyPtrDefs compileEnv loweringStateRelDefs
  venomState finite_map list rich_list valueEncodingProps exprSimCopy
  abiDecodePtrMemberFrame bodyFullAbiDecodeRelativeLoadExact
  fragExec fragGasPath fragGasOriginPtrLoop loweringShapeRules
  abiDecoderReentry abiDecoderCoherence abiDecodeRanges abiEncoder
  exprLowering builtinAbi freshWrites venomMemDefs combin pair
  bodyFullAbiDecodeGuardReadObserved abiDecodePtrBytesMember
  abiDecoderBytestringCases abiDecoderBytesRuntime
  emitHelper ptrDiscipline bodyFullAbiDecodeOwnedWordStoreObserved
  abiBoundedBytesExecution varsExt appendStorageStageTransportPtr
  bodyFullAbiDecodeScalarObserved fragGasOriginPtr forPtrAllocationFrame
  bodyFullAbiDecodeOwnedCopyEffect abiEncoderWindowLeaves[qualified]
  bodyFullAbiDecodeArrayBulkWindow[qualified]
  bodyFullAbiDecodeOwnedStateProps
  abiMalformedEntryProps[qualified,ignore_grammar]
  abiDecodeValidBytesTail abiDecodeValidBytesPruned[qualified]
  abiDecoderGuard[qualified] abiDecoderBytesFrame[qualified]
  abiDecoderBytesLoadFirstTail[qualified] abiDecoderContract[qualified]
  revertReasonPrefixPtr[qualified] exprSimConcatStore[qualified]
  assignTuplePtrLoadStep[qualified] bodyFullUnwrapSlotPost[qualified]
  stmtReasonMemory[qualified] assignTuplePtrCopyLen[qualified] bodyFullAbiDecodeAge[qualified]
  fragGasOriginPtr decodeAbortDefs venomExecProps
Libs bodyFullAbiDecodeRuntimeLoopSyntaxLib

val input_origin = ``\s.
  ((?aid ib isz. aid < output_id /\
     FLOOKUP s.vs_allocas aid = SOME (ib,isz) /\ ib <= w2n (input_word:256 word) /\
     w2n input_word + LENGTH (input_bytes:word8 list) <= ib + isz) \/
   (?name ib isz. local_region ce es.scopes s name ib isz /\
     ib <= w2n input_word /\ w2n input_word + LENGTH input_bytes <= ib + isz))``;

val guarded_observed_post = ``\live protected start finish s G tn tv d.
  ?r G' tn'.
    (!H. V H ==> gas_origin_ptr_path F
      (DF H,lo,explicit,ctx,fn,PG) (s,G,tn) [] (r,G',tn')) /\
    (!obs. fn_has_code start finish obs ==> gas_path ctx obs s 0 r) /\
    ((?t. r = OK t /\ ~t.vs_halted /\
       t.vs_current_bb = finish.cs_current_bb /\
       t.vs_inst_idx = LENGTH finish.cs_current_insts /\
       (^owned_decoder_state) live protected finish t G' tn' /\
       (!x. not_fresh_at start x ==>
         lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
       (^input_origin) t /\
       (!i. output_base <= i /\ i < output_base+output_cap /\ i IN tn'.t_mem ==>
         i IN tn.t_mem) /\
       (!i. i < lo ==> mem_bytes_at i 1 t.vs_memory =
          mem_bytes_at i 1 s.vs_memory /\
          (i IN tn'.t_mem ==> i IN tn.t_mem)) /\
       (!v. value_has_type tv v /\ val_wf tv v /\ val_in_memory tv v d t.vs_memory ==>
         !mem. mem_agree_outside tn'.t_mem t.vs_memory mem ==>
           val_in_memory tv v d mem)) \/
     (?t. r = Abort Revert_abort t))``;

Theorem bytes_tail_opcodes[local]:
  abi_decode_bytes_memory_tail dst src sa = ((),sb) ==>
  EVERY (\i. MEM i.inst_opcode [MLOAD;ADD;NOT;AND;MSTORE;MCOPY]) (emitted_insts sa sb)
Proof
  simp[abiDecoderBytesPhasesTheory.abi_decode_bytes_memory_tail_def, comp_bind_def, comp_ignore_bind_def,
    emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def, comp_return_def] >>
  disch_then (SUBST1_TAC o SYM) >>
  simp_tac (srw_ss()) [emitted_insts_def] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[mk_inst_def]
QED

Theorem bytes_tail_nonmemory_frame[local]:
  EVERY (\i. MEM i.inst_opcode [MLOAD;ADD;NOT;AND;MSTORE;MCOPY]) (emitted_insts sa sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK raw ==>
  (raw with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s
Proof
  strip_tac >>
  mp_tac (BETA_RULE (Q.SPECL [`emitted_insts sa sb`,`s`,`raw`]
    (Q.ISPEC `\t:venom_state. t with <|vs_vars := FEMPTY; vs_memory := []|>`
      run_inst_seq_preserves_field))) >>
  impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> strip_tac >>
      qpat_assum `EVERY _ (emitted_insts sa sb)`
        (drule_then mp_tac o REWRITE_RULE [EVERY_MEM]) >>
      simp_tac (srw_ss()) [] >> strip_tac >>
      gvs[step_inst_base_opcode_eqs, exec_pure1_def, exec_pure2_def,
          exec_read1_def, exec_write2_def, update_var_def, mstore_def,
          mcopy_def, write_memory_with_expansion_def, AllCaseEqs()]) >>
  simp[venom_state_component_equality]
QED

Theorem abi_decode_bytes_case_observed_conditional:
  !dst src opc base_op hi n env sf ty tv live protected start finish s G tn d.
    (^guarded_to_buf_entry) dst src opc base_op hi (DecBytestring n)
      env sf ty tv live protected start finish s G tn d /\
    EVERY (\(a,bytes). output_base <= a /\ a+LENGTH bytes <= output_base+output_cap)
      protected /\ (^input_origin) s ==>
    (^guarded_observed_post) live protected start finish s G tn tv d
Proof
  rpt gen_tac >>
  qabbrev_tac `OS = (^owned_decoder_state) live protected` >>
  qabbrev_tac `IO = (^input_origin)` >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `type_memory_size tv = 32+32*((n+31) DIV 32)` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`DecBytestring n = type_to_abi_dec_info sf ce ty`,
        `abi_decoder_coherent ce env sf ty tv`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule abi_decoder_bytestring_cases >> disch_then (qspec_then `n` mp_tac) >>
     simp[] >> strip_tac >>
     gvs[valueEncodingTheory.type_memory_size_def,vfmConstantsTheory.word_size_def]) >>
  rename1 `fn_has_code start fin fn` >>
  qpat_x_assum `?p. dst = Var p /\ _` (qx_choose_then `dstv` strip_assume_tac) >>
  qpat_x_assum `?sp hp a e b cap. src = Var sp /\ hi = Var hp /\ _`
    (qx_choosel_then [`sv`,`hv`,`a`,`e`,`ib`,`isz`]
      (map_every assume_tac o CONJUNCTS)) >>
  map_every (fn pat => qpat_x_assum pat SUBST_ALL_TAC)
    [`dst = Var dstv`, `src = Var sv`, `hi = Var hv`, `base_op = Lit 0w`, `opc = MLOAD`] >>
  qpat_x_assum `?off h. eval_operand (Var sv) s = SOME (n2w (w2n input_word+off)) /\ _`
    (qx_choosel_then [`off`,`h`] (map_every assume_tac o CONJUNCTS)) >>
  `w2n input_word+h < dimword (:256) /\ e < dimword (:256)` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`h <= LENGTH input_bytes`, `e <= w2n input_word+LENGTH input_bytes`,
        `w2n input_word+LENGTH input_bytes < dimword (:256)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `w2n input_word+off = a /\ w2n input_word+h = e` by
    (conj_tac
     >- (Q.UNDISCH_TAC `eval_operand (Var sv) s = SOME (n2w a)` >>
         asm_simp_tac bool_ss [optionTheory.SOME_11, n2w_11, LESS_MOD]) >>
     Q.UNDISCH_TAC `eval_operand (Var hv) s = SOME (n2w e)` >>
     asm_simp_tac bool_ss [optionTheory.SOME_11, n2w_11, LESS_MOD]) >>
  `lookup_var sv s = SOME (n2w a) /\ lookup_var hv s = SOME (n2w e) /\
   FLOOKUP G hv = SOME (ib,isz) /\ op_taint tn (Var hv) = {}` by
    fs[eval_operand_def, abi_decode_end_operand_def, op_prov_def] >>
  `Var hv <> Lit 0w` by simp[] >>
  drule_all abi_decode_bytes_member_phases >>
  simp_tac (srw_ss()) [abiDecoderRangeTheory.compile_abi_dec_addr_zero] >>
  disch_then (qx_choosel_then [`cnt`,`sl`,`sc`,`sg`] (map_every assume_tac o CONJUNCTS)) >>
  `cs_extends start sl /\ cs_extends sl sc /\ cs_extends sc sg /\ cs_extends sg fin` by
    (rpt conj_tac >> irule cs_extends_same_block >>
     fs[same_blocks_def,inst_extends_def,IS_PREFIX_APPEND]) >>
  `cs_extends sl fin /\ cs_extends sc fin /\ cs_extends start sg` by
    metis_tac[cs_extends_trans] >>
  `fin.cs_current_bb = start.cs_current_bb` by fs[same_blocks_def] >>
  `allocas_from lo s /\ output_base+output_cap < 2 ** 254` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\ _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac
     >- (qpat_assum `ghost_inv_at (DF H0) lo delta ce cx es G tn s`
           (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [ghost_inv_at_def]) >>
         first_assum ACCEPT_TAC) >>
     qpat_assum `stmt_state_rel H0 ctx fn ce cx es s` (fn rel =>
       qpat_assum `FLOOKUP s.vs_allocas output_id = SOME (output_base,output_cap)`
         (fn site => ACCEPT_TAC (MATCH_MP
           (SPEC_ALL abiMalformedEntryPropsTheory.abi_decode_source_alloca_bound)
           (CONJ rel site))))) >>
  `n < 2 ** 254 /\ n+31 < dimword (:256) /\ a+32+n < dimword (:256)` by
    (mp_tac (Q.INST [`c` |-> `n`] abi_decode_bytes_round_bounds) >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`d+type_memory_size tv <= output_base+output_cap`,
        `type_memory_size tv = 32+32*((n+31) DIV 32)`,
        `output_base+output_cap < 2 ** 254`, `a <= ib+isz`, `ib+isz < 2 ** 254`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac (srw_ss()) [dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  Q.SUBGOAL_THEN `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
    assume_tac >-
    (qpat_assum `fn_has_code start fin fn`
       (mp_tac o CONJUNCT2 o PURE_REWRITE_RULE [fn_has_code_def]) >>
     disch_then (qx_choose_then `bb` strip_assume_tac) >>
     qexists `bb` >>
     qpat_assum `s.vs_current_bb = start.cs_current_bb` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `fin.cs_current_bb = start.cs_current_bb`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  Cases_on `h < off+32`
  >- suspend "short" >>
  suspend "loaded"
QED

Resume abi_decode_bytes_case_observed_conditional[short]:
  `e < a+32` by decide_tac >>
  `a = ib+(a-ib) /\ e = ib+(e-ib) /\
   a-ib <= isz /\ e-ib <= isz /\ e-ib < a-ib+32` by decide_tac >>
  `!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
     (!blk. MEM blk fn.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
     anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) hv` by
    (rpt gen_tac >> disch_tac >> conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!blk. MEM blk fn.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> _`
           (qspec_then `blk` mp_tac) >>
         impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
         qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` (fn eq =>
           disch_then (ACCEPT_TAC o SYM o PURE_REWRITE_RULE [eq, optionTheory.SOME_11]))) >>
     qpat_assum `(?m. DecBytestring n = DecBytestring m) ==> _` mp_tac >>
     simp[]) >>
  `decode_stop G tn fn s` by
    (mp_tac (Q.INST [`src_off` |-> `a-ib`, `hi_off` |-> `e-ib`,
       `dst` |-> `dstv`, `src` |-> `sv`, `hi` |-> `hv`, `max_len` |-> `n`,
       `sa` |-> `start`, `sb` |-> `fin`, `func` |-> `fn`, `b` |-> `ib`, `cap` |-> `isz`]
       abi_decode_bytes_absolute_short_stop) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
          map_every (fn eq => qpat_assum eq (PURE_ONCE_REWRITE_TAC o single o SYM))
            [`a = ib+(a-ib)`, `e = ib+(e-ib)`] >>
          first_assum ACCEPT_TAC]) >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
    (qx_choose_then `bb` assume_tac) >>
  drule_all gas_origin_ptr_path_decode_stop >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choosel_then [`stop_post`,`Gz`,`Tz`] (map_every assume_tac o CONJUNCTS))) >>
  qexistsl [`Abort Revert_abort stop_post`,`Gz`,`Tz`] >>
  conj_tac >- (gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) [] (Abort Revert_abort stop_post,Gz,Tz)`
        (qspec_then `ARB` assume_tac) >>
      Q.SUBGOAL_THEN `n < w2n (mload a s) \/ e < a+32+w2n (mload a s)`
        assume_tac >- decide_tac >>
      mp_tac (Q.INST [`dst` |-> `dstv`, `src` |-> `sv`, `hi` |-> `hv`,
         `max_len` |-> `n`, `sa` |-> `start`, `sb` |-> `fin`, `func` |-> `fn`,
         `p` |-> `a`, `h` |-> `e`, `post` |-> `stop_post`, `Gf` |-> `Gz`,
         `z` |-> `Tz`, `D` |-> `ARB`] abi_decode_bytes_absolute_revert_observed) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disj2_tac >> qexists `stop_post` >> REFL_TAC
QED

Resume abi_decode_bytes_case_observed_conditional[loaded]:
  `a+32 <= e /\ a+32 <= s.vs_alloca_next /\ a < dimword (:256)` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`w2n input_word+LENGTH input_bytes <= s.vs_alloca_next`,
       `~(h < off+32)`, `w2n input_word+off = a`, `w2n input_word+h = e`,
       `e <= w2n input_word+LENGTH input_bytes`, `e < dimword (:256)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `w2n (n2w a : 256 word) = a` by simp[w2n_n2w] >>
  `!i. a <= i /\ i < e ==> i NOTIN tn.t_mem` by
    (qpat_assum `abi_decode_ptr_window G tn s input input_word (LENGTH input_bytes)`
       (assume_tac o CONJUNCT2 o CONJUNCT2 o PURE_REWRITE_RULE [abi_decode_ptr_window_def]) >>
     gen_tac >> disch_tac >>
     qpat_assum `!i. w2n input_word <= i /\ i < _ ==> i NOTIN _` MATCH_MP_TAC >>
     decide_tac) >>
  `abi_decode_ptr_window G tn s sv (n2w a) 32` by
    (asm_simp_tac bool_ss [abi_decode_ptr_window_def, ptr_covers_def] >>
     conj_tac
     >- (qexistsl [`n2w a`,`ib`,`isz`] >> asm_simp_tac bool_ss [] >> decide_tac) >>
     gen_tac >> disch_tac >>
     qpat_assum `!i. a <= i /\ i < e ==> i NOTIN _` MATCH_MP_TAC >>
     decide_tac) >>
  `fn_has_code start sl fn /\ fn_has_code sl fin fn` by
    (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x)` by
    (conj_tac >> rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `origin` >> simp[]) >>
  `not_fresh_at start input` by
    fs[calldataDynOwnedTheory.calldata_operand_live_not_fresh] >>
  mp_tac (BETA_RULE (Q.INST [`addr` |-> `n2w a`, `src` |-> `sv`,
     `sa` |-> `start`, `sb` |-> `sl`, `v` |-> `cnt`]
     abi_decode_bytes_absolute_load_joint)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`cv`,`loaded`,`Gl`,`Tl`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `cnt = Var cv` SUBST_ALL_TAC >>
  suspend "count"
QED

Resume abi_decode_bytes_case_observed_conditional[count]:
  `ctx_has_dalloca ctx ==> allocas_below_fmp loaded` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es loaded /\ _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (ACCEPT_TAC o
       MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)) >>
  `start.cs_next_var <= sl.cs_next_var` by
    (drule loweringShapeRulesTheory.emit_op_facts >> simp[]) >>
  `(!x. not_fresh_at start x ==> not_fresh_at sl x) /\ local_ptrs_reserved ce sl` by
    (conj_tac
     >- (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
         qexists_tac `start` >> simp[]) >>
     irule local_ptrs_reserved_next_var >>
     qexists_tac `start` >> simp[]) >>
  `not_fresh_at sl input /\
   (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sl x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sl x)` by
    (rpt conj_tac >> rpt strip_tac >>
     qpat_assum `!x. not_fresh_at start x ==> not_fresh_at sl x` MATCH_MP_TAC >>
     simp[]) >>
  `fn_has_code sl sc fn /\ fn_has_code sc fin fn` by
    (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `n < dimword (:256)` by
    (qpat_assum `a+32+n < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  qabbrev_tac `c = w2n (mload a s)` >>
  `c < dimword (:256) /\ eval_operand (Var cv) loaded = SOME (n2w c)` by
    (conj_tac >- simp_tac bool_ss [Abbr `c`, w2n_lt] >>
     simp_tac bool_ss [Abbr `c`, n2w_w2n] >>
     qpat_assum `eval_operand (Var cv) loaded = SOME (mload _ s)`
       (ACCEPT_TAC o PURE_REWRITE_RULE
         [ASSUME ``w2n (n2w a : 256 word) = a``])) >>
  Cases_on `c <= n /\ a+32+c <= e`
  >- suspend "pass" >>
  Cases_on `n < c`
  >- suspend "count_revert" >>
  suspend "end_revert"
QED

val bytes_count_path_tac =
  mp_tac (BETA_RULE (Q.INST [`cnt` |-> `Var cv`, `sa` |-> `sl`, `sb` |-> `sc`,
     `s` |-> `loaded`, `G` |-> `Gl`, `tn` |-> `Tl`]
     abi_decode_bytes_count_joint_observed)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [calldataDynOwnedTheory.calldata_operand_live_not_fresh] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN (qx_choosel_then [`result`,`Gr`,`Tr`]
    (map_every assume_tac o CONJUNCTS)));

val bytes_count_revert_tac =
  qexistsl [`Abort Revert_abort result`,`Gr`,`Tr`] >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      MATCH_MP_TAC (Q.INST [`s1` |-> `loaded`, `G1` |-> `Gl`, `tn1` |-> `Tl`]
        gas_origin_ptr_path_trans) >>
      conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      `fn_has_code start sl obs /\ fn_has_code sl fin obs` by
        (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `fn_has_code sl sc obs /\ fn_has_code sc fin obs` by
        (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [ADD_CLAUSES]
        (Q.INST [`n` |-> `0`, `m` |-> `0`, `t` |-> `loaded`] gas_path_then)) >>
      conj_tac >> first_assum (fn th => MATCH_MP_TAC th >> first_assum ACCEPT_TAC)) >>
  disj2_tac >> qexists `result` >> REFL_TAC;

Resume abi_decode_bytes_case_observed_conditional[count_revert]:
  bytes_count_path_tac
  >- (`F` by (qpat_assum `c <= n` mp_tac >> qpat_assum `n < c` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
      first_assum CONTR_TAC) >>
  bytes_count_revert_tac
QED

Resume abi_decode_bytes_case_observed_conditional[pass]:
  reverse bytes_count_path_tac >- bytes_count_revert_tac >>
  qpat_assum `c <= n /\ a+32+c <= e` (assume_tac o CONJUNCT2) >>
  `!x. not_fresh_at start x ==> lookup_var x result = lookup_var x s /\
     FLOOKUP Gr x = FLOOKUP G x /\ op_taint Tr (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     `not_fresh_at sl x` by
       (qpat_assum `!x. not_fresh_at start x ==> not_fresh_at sl x` MATCH_MP_TAC >>
        first_assum ACCEPT_TAC) >>
     qpat_assum `!x. not_fresh_at sl x ==> lookup_var x result = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x loaded = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     simp[]) >>
  `result.vs_memory = s.vs_memory /\ Tr.t_mem = tn.t_mem` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp result` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es result /\ _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (ACCEPT_TAC o
       MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)) >>
  `lookup_var sv result = SOME (n2w a) /\ lookup_var hv result = SOME (n2w e) /\
   FLOOKUP Gr sv = SOME (ib,isz) /\ FLOOKUP Gr hv = SOME (ib,isz) /\
   op_taint Tr (Var sv) = {} /\ op_taint Tr (Var hv) = {}` by
    (qpat_assum `!x. not_fresh_at start x ==> lookup_var x result = _ /\ _`
       (fn th => map_every (mp_tac o (fn x => Q.SPEC x th)) [`sv`,`hv`]) >>
     fs[calldataDynOwnedTheory.calldata_operand_live_not_fresh]) >>
  `eval_operand (Var cv) result = SOME (n2w c) /\ op_prov Gr (Var cv) = NONE /\
    op_taint Tr (Var cv) = {}` by
    (qpat_assum `!x. not_fresh_at sl x ==> lookup_var x result = _ /\ _`
       (qspec_then `cv` mp_tac) >>
     fs[eval_operand_def, op_prov_def]) >>
  `fn_has_code sc sg fn /\ fn_has_code sg fin fn` by
    (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "end_pass"
QED

Resume abi_decode_bytes_case_observed_conditional[end_pass]:
  `sl.cs_next_var <= sc.cs_next_var /\ sl.cs_next_id <= sc.cs_next_id` by
    (qpat_assum `abi_decode_le_guard (Var cv) _ sl = ((),sc)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[abiDecoderGuardTheory.abi_decode_le_guard_def, emit_op_def,
          emit_void_def, fresh_var_def, fresh_id_def, emit_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     strip_tac >> gvs[]) >>
  `!x. not_fresh_at start x ==> not_fresh_at sc x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sl` >>
     asm_simp_tac bool_ss [] >> first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
  `not_fresh_at sc sv /\ not_fresh_at sc hv /\ not_fresh_at sc cv /\
   not_fresh_at sc dstv /\ not_fresh_at sc input` by
    (fs[calldataDynOwnedTheory.calldata_operand_live_not_fresh] >>
     irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sl` >> simp[]) >>
  `a+(e-a) = e /\ 32+c <= e-a` by
    (qpat_assum `a+32+c <= e` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  qabbrev_tac `D0 = <|d_stor := K (K {}); d_trans := K (K {});
      d_imm := K {}; d_ret := K {}|>` >>
  mp_tac (Q.INST [`src` |-> `sv`, `hi` |-> `hv`, `sa` |-> `sc`, `sb` |-> `sg`,
      `s` |-> `result`, `G` |-> `Gr`, `tn` |-> `Tr`, `b` |-> `ib`, `sz` |-> `isz`,
      `k` |-> `e-a`] abiDecodeValidBytesPrunedTheory.allocated_bytes_end) >>
  impl_tac >-
    (asm_simp_tac bool_ss [eval_operand_def, abi_decode_end_operand_def, op_prov_def] >>
     simp[]) >>
  disch_then (qspecl_then [`fn`,`PG`,`D0`]
    (qx_choosel_then [`guarded`,`Gg`,`Tg`] (map_every assume_tac o CONJUNCTS))) >>
  suspend "tail"
QED

Resume abi_decode_bytes_case_observed_conditional[tail]:
  `!x. not_fresh_at sc x ==> not_fresh_at sg x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sc` >> simp[]) >>
  `!x. not_fresh_at start x ==> lookup_var x guarded = lookup_var x s /\
     FLOOKUP Gg x = FLOOKUP G x /\ op_taint Tg (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     qpat_assum `!x. not_fresh_at start x ==> not_fresh_at sc x` (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x result = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     qpat_assum `!x. not_fresh_at sc x ==> lookup_var x guarded = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     simp[]) >>
  `guarded.vs_memory = s.vs_memory /\ guarded.vs_allocas = result.vs_allocas /\
   guarded.vs_alloca_next = result.vs_alloca_next /\ Tg.t_mem = tn.t_mem /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp guarded)` by
    (qpat_assum `guarded = _ with vs_inst_idx := _` (fn eq => once_rewrite_tac [eq]) >>
     conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >- simp[] >>
     conj_tac >- asm_simp_tac bool_ss [] >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp result` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac bool_ss [allocas_below_fmp_def,venom_state_accfupds] >>
     metis_tac[]) >>
  `not_fresh_at start dstv /\ not_fresh_at start sv` by
    fs[calldataDynOwnedTheory.calldata_operand_live_not_fresh] >>
  `lookup_var dstv guarded = SOME (n2w d) /\
   ptr_covers Gg Tg dstv guarded (type_memory_size tv)` by
    (qpat_assum `!x. not_fresh_at start x ==> lookup_var x guarded = _ /\ _`
       (qspec_then `dstv` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac >-
       (qpat_assum `lookup_var dstv guarded = _` (PURE_ONCE_REWRITE_TAC o single) >>
        qpat_assum `eval_operand (Var dstv) s = _`
          (ACCEPT_TAC o REWRITE_RULE [eval_operand_def])) >>
     irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >>
     qpat_assum `ptr_covers G tn dstv s (d-d+type_memory_size tv)`
       (assume_tac o REWRITE_RULE [arithmeticTheory.SUB_EQUAL_0, ADD_CLAUSES]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `abi_decode_ptr_window Gg Tg guarded input input_word (LENGTH input_bytes)` by
    (irule abi_decode_ptr_window_frame >> qexistsl_tac [`G`,`s`,`tn`] >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x guarded = _ /\ _`
       (qspec_then `input` mp_tac) >> asm_simp_tac bool_ss []) >>
  `abi_decode_ptr_window Gg Tg guarded sv (n2w a) (32+c)` by
    (qpat_assum `!x. not_fresh_at start x ==> lookup_var x guarded = _ /\ _`
       (qspec_then `sv` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     asm_simp_tac (srw_ss()) [abi_decode_ptr_window_def, ptr_covers_def] >>
     conj_tac
     >- (qpat_assum `a+32+c <= e` mp_tac >> qpat_assum `e <= ib+isz` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `!i. a <= i /\ i < e ==> i NOTIN tn.t_mem` MATCH_MP_TAC >>
     map_every (fn pat => qpat_assum pat mp_tac)
       [`a+32+c <= e`, `a <= i:num`, `i < a+(32+c)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  suspend "tail_run"
QED

Resume abi_decode_bytes_case_observed_conditional[tail_run]:
  `output_base+output_cap <= guarded.vs_alloca_next` by
    (simp[] >>
     irule allocaSiteResourceTheory.alloca_site_registered_below >>
     conj_tac
     >- (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
         qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es result /\ _`
           (qspec_then `H0` mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (ACCEPT_TAC o MATCH_MP (cj 2 stateRelProjTheory.stmt_state_rel_local_ptrs_alloca) o CONJUNCT1)) >>
     qexists_tac `output_id` >> first_assum ACCEPT_TAC) >>
  `regions_disjoint (w2n (input_word:bytes32)) (LENGTH (input_bytes:word8 list)) d (type_memory_size tv)` by
    (qpat_assum `w2n input_word+LENGTH input_bytes <= d \/ _` mp_tac >>
     simp[regions_disjoint_def]) >>
  `32+contractABI$ceil32 c <= type_memory_size tv` by
    (qpat_assum `type_memory_size tv = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `c <= n` (mp_tac o MATCH_MP abi_decode_bytes_round_capacity) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac bool_ss [contractABITheory.ceil32_def] >> decide_tac) >>
  `d+type_memory_size tv < dimword (:256) /\ d+type_memory_size tv <= guarded.vs_alloca_next /\
   off+32+c <= LENGTH (input_bytes:word8 list) /\ c+31 < dimword (:256)` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`d+type_memory_size tv <= output_base+output_cap`,
        `output_base+output_cap < dimword (:256)`,
        `output_base+output_cap <= guarded.vs_alloca_next`,
        `a+32+c <= e`, `e <= w2n input_word+LENGTH input_bytes`,
        `w2n input_word+off = a`, `c <= n`, `n+31 < dimword (:256)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `mload (w2n (input_word:bytes32)+off) guarded = n2w c` by
    (simp_tac bool_ss [mload_def] >>
     qpat_assum `guarded.vs_memory = s.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `w2n input_word+off = a` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `Abbrev (c = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[NoAsms, GSYM mload_def, w2n_n2w]) >>
  `not_fresh_at sg dstv /\ not_fresh_at sg sv /\ not_fresh_at sg input /\
   w2n (input_word:bytes32)+LENGTH (input_bytes:word8 list) <= guarded.vs_alloca_next` by
    (rpt conj_tac >> FIRST [first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC,
       qpat_assum `guarded.vs_alloca_next = result.vs_alloca_next` (PURE_ONCE_REWRITE_TAC o single) >>
       first_assum ACCEPT_TAC]) >>
  mp_tac (Q.INST [`dst` |-> `dstv`, `ar` |-> `sv`, `srcvar` |-> `input`,
    `cm` |-> `sg`, `en` |-> `fin`, `s` |-> `guarded`, `G` |-> `Gg`, `tn` |-> `Tg`,
    `B` |-> `w2n (input_word:bytes32)`, `p` |-> `off`, `L` |-> `LENGTH (input_bytes:word8 list)`,
    `cap` |-> `type_memory_size tv`, `D` |-> `D0`]
    abi_decode_valid_bytes_memory_tail_certificate) >>
  impl_tac >-
    (asm_simp_tac bool_ss [n2w_w2n] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`done`,`Gf`,`Tf`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "tail_effect"
QED

Resume abi_decode_bytes_case_observed_conditional[tail_effect]:
  `inst_extends sc fin /\ EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sc fin) /\
   run_inst_seq (emitted_insts sc fin) result = OK (done with vs_inst_idx := result.vs_inst_idx) /\
   run_inst_seq_mem_ok (emitted_insts sc fin) result /\
   inst_seq_ptr F D0 0 ctx fn PG Gr Tr (emitted_insts sc fin) result Gf Tf` by
    (MATCH_MP_TAC (Q.INST [`H` |-> `Gg`,`sm` |-> `sg`,`t` |-> `guarded`,`th` |-> `Tg`]
       abiDecodeValidBytesPrunedTheory.allocated_bytes_prefix_append) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `emitted_insts start fin = emitted_insts start sl ++
     emitted_insts sl sc ++ emitted_insts sc fin` by
    (`inst_extends sl fin` by
       (irule inst_extends_trans >> qexists_tac `sc` >> simp[]) >>
     `emitted_insts start fin = emitted_insts start sl ++ emitted_insts sl fin` by
       (irule emitted_insts_append >> PURE_ONCE_REWRITE_TAC [EQ_SYM_EQ] >>
        fs[inst_extends_def]) >>
     `emitted_insts sl fin = emitted_insts sl sc ++ emitted_insts sc fin` by
       (irule emitted_insts_append >> PURE_ONCE_REWRITE_TAC [EQ_SYM_EQ] >>
        fs[inst_extends_def]) >>
     map_every (fn pat => qpat_assum pat (PURE_ONCE_REWRITE_TAC o single))
       [`emitted_insts start fin = _`,`emitted_insts sl fin = _`] >>
     PURE_REWRITE_TAC [APPEND_ASSOC] >> REFL_TAC) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> GAS /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA)
      (emitted_insts sc fin)` by
    (`abi_decode_source_opcode MLOAD` by simp[abiDecoderContractTheory.abi_decode_source_opcode_def] >>
     qpat_assum `compile_abi_decode_to_buf _ _ _ _ _ _ start = ((),fin)`
       (mp_tac o (fn th => MATCH_MP abiDecoderBytesFrameTheory.abi_decoder_bytes_reentry_code
         (CONJ th (ASSUME ``abi_decode_source_opcode MLOAD``)))) >>
     qpat_assum `emitted_insts start fin = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac bool_ss [EVERY_APPEND, EVERY_MEM] >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     qx_gen_tac `inst` >> disch_tac >>
     map_every (fn p => qpat_assum p (qspec_then `inst`
        (mp_tac o (fn th => MATCH_MP th (ASSUME ``MEM inst (emitted_insts sc fin)``)))))
       [`!i. MEM i (emitted_insts sc fin) ==> abi_decoder_reentry_opcode i.inst_opcode`,
        `!i. MEM i (emitted_insts sc fin) ==> ~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[abiDecoderVarSequenceTheory.abi_decoder_reentry_opcode_def] >>
     rpt strip_tac >> gvs[is_alloca_op_def]) >>
  `inst_seq_ptr F D0 lo ctx fn PG Gr Tr (emitted_insts sc fin) result Gf Tf` by
    (irule (fragGasCopySeqLiftPropsTheory.inst_seq_ptr_lower_bound_transport
       |> Q.INST [`lo0` |-> `0`]) >>
     fs[EVERY_CONJ]) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
     (result,Gr,Tr) [] (OK done,Gf,Tf)` by
    (`done = (done with vs_inst_idx := result.vs_inst_idx) with
       vs_inst_idx := LENGTH fin.cs_current_insts` by
       simp[venom_state_component_equality] >>
     `gas_origin_ptr_path F (D0,lo,explicit,ctx,fn,PG)
       (result,Gr,Tr) [] (OK done,Gf,Tf)` by
       (qpat_assum `done = _ with vs_inst_idx := LENGTH fin.cs_current_insts`
          (PURE_ONCE_REWRITE_TAC o single) >>
        MATCH_MP_TAC (Q.INST [`st` |-> `sc`,`st'` |-> `fin`] emitted_origin_ptr_path) >>
        fs[same_blocks_def, EVERY_CONJ] >>
        rpt strip_tac >> irule memSafeRunTheory.dalloca_no_wrap_non_dalloca >>
        qpat_assum `EVERY (\i. i.inst_opcode <> DALLOCA) _`
          (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
     gen_tac >> qunabbrev_tac `D0` >>
     irule fragGasOriginPtrDeadTheory.gas_origin_ptr_path_from_no_dead >>
     first_assum ACCEPT_TAC) >>
  `!obs. fn_has_code sc fin obs ==> gas_path ctx obs result 0 (OK done)` by
    (`done = (done with vs_inst_idx := result.vs_inst_idx) with
       vs_inst_idx := LENGTH fin.cs_current_insts` by
       simp[venom_state_component_equality] >>
     qpat_assum `done = _ with vs_inst_idx := LENGTH fin.cs_current_insts`
       (PURE_ONCE_REWRITE_TAC o single) >>
     MATCH_MP_TAC (Q.INST [`sa` |-> `sc`,`sb` |-> `fin`,
        `code` |-> `emitted_insts sc fin`] abi_decode_finite_success_observed) >>
     fs[same_blocks_def, EVERY_CONJ, LENGTH_NIL, FILTER_EQ_NIL, inst_extends_def]) >>
  suspend "owned"
QED

Resume abi_decode_bytes_case_observed_conditional[owned]:
  `EVERY (\i. MEM i.inst_opcode [MLOAD;ADD;NOT;AND;MSTORE;MCOPY])
      (emitted_insts sg fin)` by
    (qpat_assum `abi_decode_bytes_memory_tail _ _ sg = ((),fin)`
       (ACCEPT_TAC o MATCH_MP bytes_tail_opcodes)) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
               ~is_ext_call_op i.inst_opcode) (emitted_insts sg fin)` by
    (qpat_assum `EVERY (\i. MEM i.inst_opcode _) _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >>
     rpt strip_tac >>
     first_x_assum (drule_then strip_assume_tac) >>
     gvs[is_terminator_def, is_ext_call_op_def]) >>
  Q.SUBGOAL_THEN `a+32+c <= d \/ d+(32+contractABI$ceil32 c) <= a` assume_tac >-
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`regions_disjoint (w2n (input_word:bytes32)) _ _ _`,
       `w2n input_word <= a`, `a+32+c <= e`,
       `e <= w2n input_word+LENGTH input_bytes`, `32+contractABI$ceil32 c <= type_memory_size tv`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> rewrite_tac[regions_disjoint_def] >> decide_tac) >>
  `eval_operand (Var dstv) (drop_fresh sg guarded) = SOME (n2w d) /\
   eval_operand (Var sv) (drop_fresh sg guarded) = SOME (n2w a) /\
   mload a (drop_fresh sg guarded) = n2w c` by
    (asm_simp_tac bool_ss [eval_operand_def, lookup_var_drop_fresh] >>
     qpat_assum `mload (w2n (input_word:bytes32)+off) guarded = n2w c` mp_tac >>
     qpat_assum `w2n (input_word:bytes32)+off = a` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[NoAsms,drop_fresh_def,mload_def]) >>
  `d+(32+contractABI$ceil32 c) < dimword (:256) /\ c+32 < dimword (:256)` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`d+type_memory_size tv < dimword (:256)`, `32+contractABI$ceil32 c <= type_memory_size tv`,
        `a+32+n < dimword (:256)`, `c <= n`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  mp_tac (Q.INST [`st` |-> `sg`,`st'` |-> `fin`,`s` |-> `drop_fresh sg guarded`,
     `dst` |-> `Var dstv`,`addr` |-> `Var sv`,`n` |-> `c`]
     (REWRITE_RULE [GSYM contractABITheory.ceil32_def]
      abiDecoderBytesLoadFirstTailTheory.abi_decode_bytes_load_first_tail_memory)) >>
  impl_tac >-
    (asm_simp_tac bool_ss [fresh_vars_wrt_drop_fresh, arithmeticTheory.LESS_EQ_REFL] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `tail_result` (map_every assume_tac o CONJUNCTS)) >>
  `vars_ext (drop_fresh sg guarded) guarded` by simp[vars_ext_drop_fresh] >>
  `vars_ext tail_result (done with vs_inst_idx := guarded.vs_inst_idx)` by
    (mp_tac (Q.INST [`s` |-> `drop_fresh sg guarded`,`s'` |-> `guarded`,
       `code` |-> `emitted_insts sg fin`,`t` |-> `tail_result`] run_inst_seq_vars_ext_ok) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `raw` strip_assume_tac) >>
     `raw = done with vs_inst_idx := guarded.vs_inst_idx` by
       (map_every (fn pat => qpat_assum pat mp_tac)
          [`run_inst_seq (emitted_insts sg fin) guarded = OK raw`,
           `run_inst_seq (emitted_insts sg fin) guarded = OK (done with vs_inst_idx := _)`] >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
     pop_assum (SUBST_ALL_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `done.vs_memory = tail_result.vs_memory` by
    (qpat_assum `vars_ext tail_result (done with vs_inst_idx := _)`
       (mp_tac o AP_TERM ``\x:venom_state. x.vs_memory`` o CONJUNCT2 o
        PURE_REWRITE_RULE [vars_ext_def]) >> simp[]) >>
  `done.vs_memory = (mcopy d a (32+c)
      (mstore (d+contractABI$ceil32 c) 0w result)).vs_memory` by
    (map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`done.vs_memory = tail_result.vs_memory`,`tail_result.vs_memory = (mcopy _ _ _ _).vs_memory`] >>
     `guarded.vs_memory = result.vs_memory` by asm_simp_tac bool_ss [] >>
     qpat_assum `guarded.vs_memory = result.vs_memory` (fn eq =>
       simp_tac bool_ss [eq,drop_fresh_def,mcopy_def,mstore_def,write_memory_with_expansion_def,
         LET_THM,venom_state_accfupds])) >>
  `done = result with <|vs_vars := done.vs_vars; vs_memory := done.vs_memory;
       vs_inst_idx := LENGTH fin.cs_current_insts|>` by
    (mp_tac (Q.INST [`sa` |-> `sg`,`sb` |-> `fin`,`s` |-> `guarded`,
       `raw` |-> `done with vs_inst_idx := guarded.vs_inst_idx`] bytes_tail_nonmemory_frame) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     qpat_assum `guarded = _ with vs_inst_idx := _` (PURE_ONCE_REWRITE_TAC o single) >>
     asm_simp_tac (srw_ss()) [venom_state_component_equality]) >>
  suspend "frame"
QED

Resume abi_decode_bytes_case_observed_conditional[frame]:
  `!x. not_fresh_at sc x ==> lookup_var x done = lookup_var x result /\
     FLOOKUP Gf x = FLOOKUP Gr x /\ op_taint Tf (Var x) = op_taint Tr (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sc x ==> not_fresh_at sg x` (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at sc x ==> lookup_var x guarded = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     qpat_assum `!x. not_fresh_at sg x ==> not_fresh_at fin x /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     asm_simp_tac bool_ss []) >>
  `!x. not_fresh_at start x ==> lookup_var x done = lookup_var x s /\
     FLOOKUP Gf x = FLOOKUP G x /\ op_taint Tf (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at start x ==> not_fresh_at sc x` (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x result = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
       (drule_then (map_every assume_tac o CONJUNCTS)) >>
     asm_simp_tac bool_ss []) >>
  `!p k. p+k <= d \/ d+type_memory_size tv <= p ==>
     mem_bytes_at p k done.vs_memory = mem_bytes_at p k result.vs_memory` by
    (rpt gen_tac >> disch_tac >>
     MATCH_MP_TAC (Q.SPEC `{i | d <= i /\ i < d+(32+contractABI$ceil32 c)}`
       logStoreDataOriginPtrTheory.mem_agree_outside_window) >>
     conj_tac
     >- (qpat_assum `result.vs_memory = s.vs_memory` (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `guarded.vs_memory = s.vs_memory` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
         first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [] >>
     map_every (fn p => qpat_assum p mp_tac)
       [`32+contractABI$ceil32 c <= type_memory_size tv`,
        `p+k <= d \/ d+type_memory_size tv <= p`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `Tf.t_mem SUBSET Tr.t_mem` by
    (qpat_assum `abi_decode_ptr_window Gf Tf done dstv (n2w d) _`
       (mp_tac o cj 3 o PURE_REWRITE_RULE [abi_decode_ptr_window_def]) >>
     `d < dimword (:256)` by
       (qpat_assum `d+type_memory_size tv < dimword (:256)` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     qpat_assum `d < dimword (:256)` (fn lt =>
       simp_tac (srw_ss()) [w2n_n2w, MATCH_MP arithmeticTheory.LESS_MOD lt, SUBSET_DEF]) >>
     strip_tac >>
     qx_gen_tac `i` >> disch_tac >>
     Cases_on `d <= i /\ i < d+(32+contractABI$ceil32 c)`
     >- (qpat_assum `!i. d <= i /\ i < _ ==> i NOTIN Tf.t_mem`
           (qspec_then `i` mp_tac) >> asm_simp_tac bool_ss []) >>
     qpat_assum `!i. ~(d <= i /\ _) ==> (i IN Tf.t_mem <=> i IN Tg.t_mem)`
       (qspec_then `i` (drule_then mp_tac)) >>
     asm_simp_tac bool_ss []) >>
  `done.vs_allocas = s.vs_allocas /\ allocas_from lo done /\ ~done.vs_halted /\
   done.vs_current_bb = fin.cs_current_bb /\ done.vs_inst_idx = LENGTH fin.cs_current_insts /\
   done.vs_alloca_next = result.vs_alloca_next` by
    (qpat_assum `done = result with <|vs_vars := _; vs_memory := _; vs_inst_idx := _|>`
       (PURE_ONCE_REWRITE_TAC o single) >>
     map_every (fn p => qpat_assum p mp_tac)
       [`result.vs_allocas = loaded.vs_allocas`, `loaded.vs_allocas = s.vs_allocas`,
        `allocas_from lo s`, `~result.vs_halted`, `result.vs_current_bb = sc.cs_current_bb`,
        `same_blocks sc sg`, `same_blocks sg fin`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[allocas_from_def, same_blocks_def, venom_state_accfupds] >>
     rpt strip_tac >> fs[] >> res_tac) >>
  `alloca_history fn done` by
    (MATCH_MP_TAC (Q.INST [`s` |-> `result`,`sa` |-> `sc`,`sb` |-> `fin`]
       abi_decode_no_alloca_endpoint_history_lower) >>
     qpat_assum `inst_extends sc fin` (assume_tac o REWRITE_RULE [inst_extends_def]) >>
     `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sc fin)` by
       (qpat_assum `EVERY (\i. _ /\ _ /\ _) (emitted_insts sc fin)` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> metis_tac[]) >>
     `fin.cs_current_bb = sc.cs_current_bb` by
       (map_every (fn p => qpat_assum p mp_tac) [`same_blocks sc sg`, `same_blocks sg fin`] >>
        simp_tac bool_ss [same_blocks_def] >> strip_tac >> strip_tac >>
        asm_simp_tac bool_ss []) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       qpat_assum `fin.cs_current_insts = sc.cs_current_insts ++ emitted_insts sc fin`
         (fn eq => simp[eq, IS_PREFIX_APPEND]),
       qpat_assum `done = result with <|vs_vars := _; vs_memory := _; vs_inst_idx := _|>`
         (PURE_ONCE_REWRITE_TAC o single) >>
       asm_simp_tac (srw_ss()) [venom_state_accfupds]]) >>
  `local_ptrs_reserved ce sc` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `start` >>
     qpat_assum `start.cs_next_var <= sl.cs_next_var` mp_tac >>
     qpat_assum `sl.cs_next_var <= sc.cs_next_var` mp_tac >>
     simp[] >> decide_tac) >>
  `!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x` by
    (rpt strip_tac >> qpat_assum `!x. not_fresh_at start x ==> not_fresh_at sc x` MATCH_MP_TAC >>
     qpat_assum `!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x`
       (qspecl_then [`x`, `sz`] MATCH_MP_TAC) >> first_assum ACCEPT_TAC) >>
  `!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x` by
    (rpt strip_tac >> qpat_assum `!x. not_fresh_at start x ==> not_fresh_at sc x` MATCH_MP_TAC >>
     qpat_assum `!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x`
       (qspecl_then [`x`, `sz`] MATCH_MP_TAC) >> first_assum ACCEPT_TAC) >>
  `!name b k. local_region ce es.scopes done name b k <=>
             local_region ce es.scopes result name b k` by
    (rpt gen_tac >> irule exprSimCopyTheory.copy_buffer_local_region_frame >>
     qexists_tac `sc` >> simp[] >> rpt strip_tac >>
     qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  suspend "owned_invariants"
QED

Resume abi_decode_bytes_case_observed_conditional[owned_invariants]:
  `lo <= d /\ output_base <= d+contractABI$ceil32 c /\
    d+contractABI$ceil32 c+32 <= output_base+output_cap /\
    d+(32+c) <= output_base+output_cap /\ c <= contractABI$ceil32 c` by
    (map_every (fn p => qpat_assum p mp_tac)
       [`lo <= output_base`, `output_base <= d`,
        `32+contractABI$ceil32 c <= type_memory_size tv`,
        `d+type_memory_size tv <= output_base+output_cap`] >>
     mp_tac (Q.INST [`c` |-> `c`] abi_decode_bytes_round_bounds) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp_tac bool_ss [contractABITheory.ceil32_def] >>
     decide_tac) >>
  `!p. not_fresh_at origin p ==> not_fresh_at sc p` by
    (gen_tac >> disch_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `origin` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!j. j < d \/ d+type_memory_size tv <= j ==> (j IN Tf.t_mem <=> j IN Tr.t_mem)` by
    (rpt strip_tac >>
     `~(d <= j /\ j < d+(32+contractABI$ceil32 c))` by
       (map_every (fn p => qpat_assum p mp_tac)
          [`32+contractABI$ceil32 c <= type_memory_size tv`] >>
        FIRST [qpat_assum `j < d` mp_tac,
               qpat_assum `d+type_memory_size tv <= j` mp_tac] >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     qpat_assum `!i. ~(d <= i /\ _) ==> (i IN Tf.t_mem <=> i IN Tg.t_mem)`
       (qspec_then `j` (drule_then mp_tac)) >>
     asm_simp_tac bool_ss []) >>
  `!name b k. local_region ce es.scopes result name b k ==>
      d+type_memory_size tv <= b \/ b+k <= d` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `!name b k. local_region ce es.scopes result name b k ==>
        output_base+output_cap <= b \/ b+k <= output_base`
       (qspecl_then [`name`,`b`,`k`] (drule_then mp_tac)) >>
     map_every (fn p => qpat_assum p mp_tac)
       [`output_base <= d`, `d+type_memory_size tv <= output_base+output_cap`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `!H. V H ==> stmt_state_rel H ctx fn ce cx es done /\
       ghost_inv_at (DF H) lo delta ce cx es Gf Tf done /\
       ghost_kept_at lo ce es0 origin G0 tn0 s0 Gf Tf` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es result /\ _`
       (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS))) >>
     qabbrev_tac `padded = mstore (d+contractABI$ceil32 c) 0w result` >>
     qabbrev_tac `copied = mcopy d a (32+c) padded` >>
     qpat_assum `?inst. MEM inst (fn_insts fn) /\ _ /\ _ /\ inst.inst_id = output_id`
       (qx_choose_then `site` (map_every assume_tac o CONJUNCTS)) >>
     `FLOOKUP result.vs_allocas site.inst_id = SOME (output_base,output_cap)` by
       asm_simp_tac bool_ss [] >>
     `stor_taint_ok_at (DF H) Tf done` by
       (qpat_assum `ghost_inv_at (DF H) lo delta ce cx es Gr Tr result`
          (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
        qpat_assum `stor_taint_ok_at (DF H) Tr result` mp_tac >>
        qpat_assum `done = result with <|vs_vars := _; vs_memory := _; vs_inst_idx := _|>`
          (PURE_ONCE_REWRITE_TAC o single) >>
        map_every (fn p => qpat_assum p mp_tac)
          [`Tf.t_stor = Tg.t_stor`, `Tf.t_trans = Tg.t_trans`, `Tf.t_imm = Tg.t_imm`,
           `Tg.t_stor = Tr.t_stor`, `Tg.t_trans = Tr.t_trans`, `Tg.t_imm = Tr.t_imm`] >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp[stor_taint_ok_at_def,venom_state_accfupds] >> rpt strip_tac >> fs[]) >>
     `lo <= done.vs_alloca_next` by asm_simp_tac bool_ss [] >>
     `stmt_state_rel H ctx fn ce cx es padded` by
       (qunabbrev_tac `padded` >>
        MATCH_MP_TAC (Q.INST [`s` |-> `result`, `inst` |-> `site`,
           `b` |-> `output_base`, `sz` |-> `output_cap`, `p` |-> `output`]
           revertReasonPrefixPtrTheory.stmt_state_rel_mstore_alloca) >>
        rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_simp_tac bool_ss []]) >>
     `stmt_state_rel H ctx fn ce cx es copied` by
       (qunabbrev_tac `copied` >>
        MATCH_MP_TAC (Q.SPECL [`ctx`,`fn`,`ce`,`cx`,`es`,`padded`,`site`,
           `output_base`,`output_cap`,`d`,`a`,`32+c`] exprSimConcatStoreTheory.alloca_mcopy_state_rel) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        simp[Abbr `padded`,mstore_def,write_memory_with_expansion_def,venom_state_accfupds,
             local_region_def,lookup_var_def] >>
        qpat_assum `!name b k. local_region ce es.scopes result name b k ==>
           output_base+output_cap <= b \/ b+k <= output_base`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [local_region_def,lookup_var_def])) >>
     `state_frame done = state_frame (copied with vs_inst_idx := done.vs_inst_idx)` by
       (`done.vs_memory = copied.vs_memory` by asm_simp_tac bool_ss [Abbr `copied`,Abbr `padded`] >>
        `copied = result with vs_memory := copied.vs_memory` by
          (qpat_assum `Abbrev (copied = _)`
             (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
           qpat_assum `Abbrev (padded = _)`
             (fn th => PURE_ONCE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
           simp_tac (srw_ss()) [mcopy_def,mstore_def,write_memory_with_expansion_def,LET_THM]) >>
        map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
          [`done.vs_inst_idx = LENGTH fin.cs_current_insts`,
           `done = result with <|vs_vars := _; vs_memory := _; vs_inst_idx := _|>`,
           `done.vs_memory = copied.vs_memory`,
           `copied = result with vs_memory := copied.vs_memory`] >>
        simp_tac (srw_ss()) [state_frame_def,venom_state_component_equality]) >>
     conj_tac
     >- (MATCH_MP_TAC (Q.INST [`s` |-> `copied`, `sa` |-> `sc`]
            assignTuplePtrLoadStepTheory.stmt_state_rel_old_vars_frame_ptr) >>
         rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
           gen_tac >> disch_tac >>
           qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
             (drule_then (PURE_ONCE_REWRITE_TAC o single o CONJUNCT1)) >>
           simp_tac (srw_ss()) [Abbr `copied`,Abbr `padded`,mcopy_def,mstore_def,
             write_memory_with_expansion_def,lookup_var_def,LET_THM]]) >>
     conj_tac
     >- (MATCH_MP_TAC (Q.INST [`sa` |-> `sc`, `s` |-> `result`, `G` |-> `Gr`, `tn` |-> `Tr`,
             `func` |-> `fn`, `start` |-> `d`, `nb` |-> `type_memory_size tv`,
             `D` |-> `DF H`, `lo` |-> `lo`, `cenv` |-> `ce`,
             `z` |-> `done`, `tf` |-> `Tf`]
          (Q.INST [`d` |-> `delta`,`H` |-> `Gf`]
            bodyFullUnwrapSlotPostTheory.unwrap_slot_copy_ghost_inv_at)) >>
         rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
           qpat_assum `stmt_state_rel H ctx fn ce cx es result`
             (ACCEPT_TAC o CONJUNCT1 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca)]) >>
     MATCH_MP_TAC (Q.INST [`G` |-> `Gr`, `tn` |-> `Tr`]
       bodyFullUnwrapSlotPostTheory.unwrap_slot_copy_ghost_kept_at) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (gen_tac >> disch_tac >>
         qpat_assum `!x. not_fresh_at origin x ==> not_fresh_at sc x` (drule_then assume_tac) >>
         qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
           (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
     qpat_assum `Tf.t_mem SUBSET Tr.t_mem` (mp_tac o REWRITE_RULE [SUBSET_DEF]) >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  suspend "owned_post"
QED

Resume abi_decode_bytes_case_observed_conditional[owned_post]:
  `sc.cs_next_id <= sg.cs_next_id` by
    (qpat_assum `abi_decode_bytes_end_guard (Var sv) (Var cv) (Var hv) sc = ((),sg)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[abiDecoderBytesBoundTheory.abi_decode_bytes_end_guard_def,
          abiDecoderBytesBoundTheory.abi_decode_bytes_end_def,
          abiDecoderGuardTheory.abi_decode_le_guard_def, emit_op_def, emit_void_def,
          fresh_var_def, fresh_id_def, emit_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def] >> disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  `sg.cs_next_id <= fin.cs_next_id /\ sg.cs_next_var <= fin.cs_next_var` by
    (qpat_assum `abi_decode_bytes_memory_tail (Var dstv) (Var sv) sg = ((),fin)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[abiDecoderBytesPhasesTheory.abi_decode_bytes_memory_tail_def, emit_op_def, emit_void_def,
          fresh_var_def, fresh_id_def, emit_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def] >> disch_then (SUBST1_TAC o SYM) >> simp[]) >>
  `sc.cs_next_id <= fin.cs_next_id /\ sc.cs_next_var <= fin.cs_next_var /\
    origin.cs_next_var <= fin.cs_next_var` by
    (map_every (fn p => qpat_assum p mp_tac)
       [`sc.cs_next_id <= sg.cs_next_id`,`sg.cs_next_id <= fin.cs_next_id`,
        `sc.cs_next_var <= sg.cs_next_var`,`sg.cs_next_var <= fin.cs_next_var`,
        `origin.cs_next_var <= sc.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `done.vs_allocas = result.vs_allocas` by
    (qpat_assum `done = result with <|vs_vars := _; vs_memory := _; vs_inst_idx := _|>`
       (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) [venom_state_accfupds]) >>
  `abi_decode_ptr_window Gf Tf done input input_word (LENGTH input_bytes)` by
    (MATCH_MP_TAC (Q.INST [`G` |-> `Gr`, `tn` |-> `Tr`, `s` |-> `result`]
       abi_decode_ptr_window_frame) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac
     >- (qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
           (qspec_then `input` (drule_then (ACCEPT_TAC o CONJUNCT1)))) >>
     conj_tac
     >- (qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
           (qspec_then `input` (drule_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)))) >>
     conj_tac
     >- (qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
           (qspec_then `input` (drule_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)))) >>
     rpt strip_tac >>
     qpat_assum `!j. j < d \/ d+type_memory_size tv <= j ==> _` MATCH_MP_TAC >>
     map_every (fn p => qpat_assum p mp_tac)
       [`w2n (input_word:bytes32)+LENGTH (input_bytes:word8 list) <= d \/ _`,
        `w2n (input_word:bytes32) <= i`, `i < w2n (input_word:bytes32)+LENGTH (input_bytes:word8 list)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `mem_bytes_at (w2n input_word) (LENGTH input_bytes) done.vs_memory = input_bytes` by
    (`mem_bytes_at (w2n input_word) (LENGTH input_bytes) done.vs_memory =
        mem_bytes_at (w2n input_word) (LENGTH input_bytes) result.vs_memory` by
       (first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
     asm_simp_tac bool_ss []) >>
  `lookup_var output done = SOME (n2w output_base) /\ ptr_covers Gf Tf output done output_cap` by
    (qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
       (qspec_then `output` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     conj_tac >- asm_simp_tac bool_ss [] >>
     MATCH_MP_TAC (Q.INST [`G` |-> `Gr`, `tn` |-> `Tr`, `s` |-> `result`]
       assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `EVERY (\(aid,p,b,k,bytes). aid < fin.cs_next_id /\
      FLOOKUP done.vs_allocas aid = SOME (b,k) /\ lookup_var p done = SOME (n2w b) /\
      ptr_covers Gf Tf p done k /\ op_taint Tf (Var p) = {} /\ k = LENGTH bytes /\
      mem_bytes_at b k done.vs_memory = bytes /\ b+k <= done.vs_alloca_next) live` by
    (simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `region` >> disch_tac >>
     PairCases_on `region` >>
     qpat_assum `EVERY (\(aid,p,b,k,bytes). aid < sc.cs_next_id /\ _) live`
       (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) o REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY (\(aid,p,b,k,bytes). _ /\ (b+k <= d \/ d+type_memory_size tv <= b)) live`
       (drule_then (assume_tac o CONJUNCT2 o SIMP_RULE (srw_ss()) []) o REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY (\(aid,p,b,k,bytes). not_fresh_at sc p) live`
       (drule_then (assume_tac o SIMP_RULE (srw_ss()) []) o REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `!x. not_fresh_at sc x ==> lookup_var x done = _ /\ _`
       (qspec_then `region1` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (map_every assume_tac o CONJUNCTS) >>
     simp_tac (srw_ss()) [] >>
     `region0 < fin.cs_next_id` by
       (irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `sc.cs_next_id` >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `mem_bytes_at region2 region3 done.vs_memory = mem_bytes_at region2 region3 result.vs_memory` by
       (first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
     `ptr_covers Gf Tf region1 done region3` by
       (MATCH_MP_TAC (Q.INST [`G` |-> `Gr`, `tn` |-> `Tr`, `s` |-> `result`]
          assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`done.vs_allocas = result.vs_allocas`, `done.vs_alloca_next = result.vs_alloca_next`] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       qpat_assum `lookup_var region1 done = lookup_var region1 result`
         (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC,
       qpat_assum `op_taint Tf (Var region1) = op_taint Tr (Var region1)`
         (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC,
       qpat_assum `mem_bytes_at region2 region3 done.vs_memory = mem_bytes_at region2 region3 result.vs_memory`
         (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC]) >>
  `EVERY (\(p,bytes). mem_bytes_at p (LENGTH bytes) done.vs_memory = bytes) protected` by
    (simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `piece` >> disch_tac >>
     PairCases_on `piece` >>
     qpat_assum `EVERY (\(p,bytes). mem_bytes_at p (LENGTH bytes) result.vs_memory = bytes) protected`
       (drule_then (assume_tac o SIMP_RULE (srw_ss()) []) o REWRITE_RULE [EVERY_MEM]) >>
     qpat_assum `EVERY (\(p,bytes). p+LENGTH bytes <= d \/ d+type_memory_size tv <= p) protected`
       (drule_then (assume_tac o SIMP_RULE (srw_ss()) []) o REWRITE_RULE [EVERY_MEM]) >>
     `mem_bytes_at piece0 (LENGTH piece1) done.vs_memory =
        mem_bytes_at piece0 (LENGTH piece1) result.vs_memory` by
       (first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [] >>
     qpat_assum `mem_bytes_at piece0 (LENGTH piece1) done.vs_memory = _`
       (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC) >>
  `OS fin done Gf Tf` by
    (qpat_assum `Abbrev (OS = _)`
       (PURE_ONCE_REWRITE_TAC o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       qpat_assum `done.vs_alloca_next = result.vs_alloca_next`
         (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC,
       qpat_assum `done.vs_allocas = result.vs_allocas`
         (PURE_ONCE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC,
       irule bodyFullAbiDecodeAgeTheory.abi_decode_live_age_mono >> qexists_tac `sc` >>
       rpt conj_tac >> first_assum ACCEPT_TAC,
       irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sc` >>
       rpt conj_tac >> first_assum ACCEPT_TAC,
       irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `sc.cs_next_id` >>
       rpt conj_tac >> first_assum ACCEPT_TAC,
       rpt gen_tac >> strip_tac >>
       qpat_assum `!name b k. local_region ce es.scopes done name b k <=> _`
         (fn th => rule_assum_tac (PURE_ONCE_REWRITE_RULE [th])) >>
       qpat_assum `!name b k. local_region ce es.scopes result name b k ==>
          output_base+output_cap <= b \/ b+k <= output_base`
         (qspecl_then [`name`,`b`,`k`] MATCH_MP_TAC) >>
       first_assum ACCEPT_TAC]) >>
  suspend "success_post"
QED

Resume abi_decode_bytes_case_observed_conditional[success_post]:
  `IO done` by
    (`!name b k. local_region ce es.scopes done name b k <=>
                  local_region ce es.scopes s name b k` by
       (rpt gen_tac >>
        MATCH_MP_TAC (Q.SPECL [`ce`,`start`,`s`,`done`,`es.scopes`,`name`,`b`,`k`]
          exprSimCopyTheory.copy_buffer_local_region_frame) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        rpt strip_tac >>
        qpat_assum `!x. not_fresh_at start x ==> lookup_var x done = _ /\ _`
          (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
     qpat_assum `IO s` mp_tac >> qunabbrev_tac `IO` >>
     CONV_TAC (REDEPTH_CONV BETA_CONV) >>
     map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`done.vs_allocas = s.vs_allocas`,
        `!name b k. local_region ce es.scopes done name b k <=> local_region ce es.scopes s name b k`] >>
     simp_tac bool_ss []) >>
  `Tf.t_mem SUBSET tn.t_mem` by
    (qpat_assum `Tr.t_mem = tn.t_mem` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     first_assum ACCEPT_TAC) >>
  `!i. i < lo ==> mem_bytes_at i 1 done.vs_memory = mem_bytes_at i 1 s.vs_memory /\
       (i IN Tf.t_mem ==> i IN tn.t_mem)` by
    (gen_tac >> disch_tac >> conj_tac
     >- (qpat_assum `result.vs_memory = s.vs_memory` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
         qpat_assum `!p k. p+k <= d \/ _ ==> mem_bytes_at p k done.vs_memory = _` MATCH_MP_TAC >>
         DISJ1_TAC >>
         map_every (fn p => qpat_assum p mp_tac) [`lo <= d`,`i < lo`] >>
         POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     qpat_assum `Tf.t_mem SUBSET tn.t_mem`
       (qspec_then `i` ACCEPT_TAC o REWRITE_RULE [SUBSET_DEF])) >>
  `mem_word_at d done.vs_memory = n2w c` by
    (map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`done.vs_memory = (mcopy _ _ _ _).vs_memory`] >>
     PURE_REWRITE_TAC [mem_word_at_eq_mload] >>
     simp_tac (srw_ss()) [stmtReasonMemoryTheory.mload_mcopy_same] >>
     Q.SUBGOAL_THEN `d+contractABI$ceil32 c+32 <= a \/ a+32 <= d+contractABI$ceil32 c`
       assume_tac >-
       (map_every (fn p => qpat_assum p mp_tac)
          [`w2n (input_word:bytes32)+LENGTH (input_bytes:word8 list) <= d \/ _`,
           `32+contractABI$ceil32 c <= type_memory_size tv`,
           `w2n (input_word:bytes32)+off = a`,
           `off+32+c <= LENGTH (input_bytes:word8 list)`] >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     qpat_assum `d+contractABI$ceil32 c+32 <= a \/ _`
       (fn disjoint => PURE_ONCE_REWRITE_TAC
         [MATCH_MP (Q.SPECL [`d+contractABI$ceil32 c`,`a`,`0w:bytes32`,`result`]
           stmtReasonMemoryTheory.mload_mstore_apart) disjoint]) >>
     qpat_assum `mload (w2n (input_word:bytes32)+off) guarded = n2w c` mp_tac >>
     qpat_assum `w2n (input_word:bytes32)+off = a` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac bool_ss [GSYM mem_word_at_eq_mload] >> asm_simp_tac bool_ss []) >>
  `!v. value_has_type tv v /\ val_in_memory tv v d done.vs_memory ==>
       val_footprint tv v = 32+c` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`abi_decoder_coherent ce env sf ty tv`, `DecBytestring n = _`,
        `n < dimword (:256)`, `c < dimword (:256)`,
        `mem_word_at d done.vs_memory = n2w c`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> ntac 5 disch_tac >>
     `tv = BaseTV (BytesT (Dynamic n)) \/ tv = BaseTV (StringT n)` by
       metis_tac[abi_decoder_bytestring_cases] >>
     qx_gen_tac `vv` >> Cases_on `vv` >>
     gvs[vyperTypingTheory.value_has_type_def,valueEncodingDefsTheory.val_in_memory_def,
         loweringPostsTheory.val_footprint_def] >>
     strip_tac >> rename1 `LENGTH payload <= n` >>
     `LENGTH payload < dimword (:256)` by decide_tac >>
     gvs[arithmeticTheory.LESS_MOD]) >>
  `!v. value_has_type tv v /\ val_wf tv v /\ val_in_memory tv v d done.vs_memory ==>
       !mem. mem_agree_outside Tf.t_mem done.vs_memory mem ==> val_in_memory tv v d mem` by
    (qx_gen_tac `v` >> strip_tac >> gen_tac >> disch_tac >>
     `val_footprint tv v = 32+c` by
       (first_assum MATCH_MP_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     irule val_in_memory_clean_footprint_ptr >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`Tf.t_mem`,`done.vs_memory`] >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       qpat_assum `val_footprint tv v = 32+c` (PURE_ONCE_REWRITE_TAC o single) >>
       qpat_assum `abi_decode_ptr_window Gf Tf done dstv (n2w d) _`
         (mp_tac o cj 3 o PURE_REWRITE_RULE [abi_decode_ptr_window_def]) >>
       `d < dimword (:256)` by
         (qpat_assum `d+type_memory_size tv < dimword (:256)` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
       qpat_assum `d < dimword (:256)` (fn lt =>
         simp_tac bool_ss [w2n_n2w, MATCH_MP arithmeticTheory.LESS_MOD lt]) >>
       disch_tac >> rpt gen_tac >> disch_tac >>
       first_assum MATCH_MP_TAC >>
       map_every (fn p => qpat_assum p mp_tac)
         [`c <= contractABI$ceil32 c`, `d <= i /\ i < d+(32+c)`] >>
       POP_ASSUM_LIST (K ALL_TAC) >> decide_tac]) >>
  suspend "compose"
QED

Resume abi_decode_bytes_case_observed_conditional[compose]:
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK result,Gr,Tr)` by
    (gen_tac >>
     MATCH_MP_TAC (Q.INST [`s1` |-> `loaded`,`G1` |-> `Gl`,`tn1` |-> `Tl`]
       gas_origin_ptr_path_trans) >>
     conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  qexistsl [`OK done`,`Gf`,`Tf`] >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      MATCH_MP_TAC (Q.INST [`s1` |-> `result`,`G1` |-> `Gr`,`tn1` |-> `Tr`]
        gas_origin_ptr_path_trans) >>
      conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >> disch_tac >>
      `fn_has_code start sl obs /\ fn_has_code sl fin obs` by
        (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `fn_has_code sl sc obs /\ fn_has_code sc fin obs` by
        (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
      MATCH_MP_TAC (SIMP_RULE bool_ss [ADD_CLAUSES]
        (Q.INST [`n` |-> `0`,`m` |-> `0`,`t` |-> `result`] gas_path_then)) >>
      conj_tac
      >- (MATCH_MP_TAC (SIMP_RULE bool_ss [ADD_CLAUSES]
            (Q.INST [`n` |-> `0`,`m` |-> `0`,`t` |-> `loaded`] gas_path_then)) >>
          conj_tac >> first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
      first_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
  DISJ1_TAC >> qexists_tac `done` >>
  qpat_assum `Abbrev (OS = _)`
    (fn ab => rule_assum_tac (PURE_ONCE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] ab])) >>
  rule_assum_tac BETA_RULE >>
  `!i. output_base <= i /\ i < output_base + output_cap /\
       i IN Tf.t_mem ==> i IN tn.t_mem` by
    (rpt strip_tac >> qpat_assum `Tf.t_mem SUBSET tn.t_mem`
      (MATCH_MP_TAC o REWRITE_RULE [SUBSET_DEF]) >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC
QED

Resume abi_decode_bytes_case_observed_conditional[end_revert]:
  `c <= n /\ e < a+32+c /\
   a = ib+(a-ib) /\ e = ib+(e-ib) /\
   a-ib+32 <= e-ib /\ e-ib <= isz /\ e-ib < a-ib+32+c` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`a+32 <= e`, `ib <= a`, `e <= ib+isz`, `~(n < c)`,
       `~(c <= n /\ a+32+c <= e)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `loaded.vs_current_bb = start.cs_current_bb /\
   loaded.vs_current_bb = s.vs_current_bb` by fs[same_blocks_def] >>
  `!bb. MEM bb fn.fn_blocks /\ bb.bb_label = loaded.vs_current_bb ==>
     lookup_block loaded.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `loaded.vs_current_bb = s.vs_current_bb`
       (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  `lookup_var sv loaded = SOME (n2w a) /\ lookup_var hv loaded = SOME (n2w e) /\
   FLOOKUP Gl sv = SOME (ib,isz) /\ FLOOKUP Gl hv = SOME (ib,isz) /\
   op_taint Tl (Var sv) = {} /\ op_taint Tl (Var hv) = {}` by
    (qpat_assum `!x. not_fresh_at start x ==> lookup_var x loaded = _ /\ _`
       (fn th => map_every (mp_tac o (fn x => Q.SPEC x th)) [`sv`,`hv`]) >>
     fs[calldataDynOwnedTheory.calldata_operand_live_not_fresh]) >>
  `lookup_var cv loaded = SOME (n2w c) /\ FLOOKUP Gl cv = NONE` by
    fs[eval_operand_def, op_prov_def] >>
  `~retpc_var fn cv` by
    (drule emitted_insts_emit_op >> strip_tac >>
     `cv = STRING #"%" (toString start.cs_next_var)` by fs[] >>
     `MEM (mk_inst start.cs_next_id MLOAD [Var sv] [cv]) (fn_insts fn)` by
       (qpat_assum `fn_has_code start sl fn`
          (mp_tac o CONJUNCT2 o PURE_REWRITE_RULE [fn_has_code_def]) >>
        simp_tac (srw_ss()) [IS_PREFIX_APPEND] >>
        disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
          (qx_choose_then `suffix` assume_tac))) >>
        irule lookup_block_fn_insts >> qexistsl [`bb`,`sl.cs_current_bb`] >>
        simp[MEM_APPEND]) >>
     qpat_assum `retpc_shape_ok fn`
       (mp_tac o Q.SPECL [`mk_inst start.cs_next_id MLOAD [Var sv] [cv]`,`cv`] o
         cj 3 o PURE_REWRITE_RULE [unitShapeDefsTheory.retpc_shape_ok_def]) >>
     simp[mk_inst_def]) >>
  `decode_stop Gl Tl fn loaded` by
    (mp_tac (Q.INST [`sa` |-> `start`, `sb` |-> `fin`, `sc` |-> `sl`,
       `func` |-> `fn`, `dst` |-> `dstv`, `src` |-> `sv`, `hi` |-> `hv`,
       `cnt` |-> `cv`, `max_len` |-> `n`, `len` |-> `c`, `s` |-> `loaded`,
       `G` |-> `Gl`, `tn` |-> `Tl`, `b` |-> `ib`, `cap` |-> `isz`,
       `src_off` |-> `a-ib`, `hi_off` |-> `e-ib`] abi_decode_bytes_absolute_loaded_stop) >>
     impl_tac >-
       (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
          map_every (fn eq => qpat_assum eq (PURE_ONCE_REWRITE_TAC o single o SYM))
            [`a = ib+(a-ib)`, `e = ib+(e-ib)`] >>
          first_assum ACCEPT_TAC]) >>
     disch_then ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `?bb. lookup_block loaded.vs_current_bb fn.fn_blocks = SOME bb`
    (qx_choose_then `bb` assume_tac) >- fs[] >>
  drule_all (Q.INST [`s` |-> `loaded`, `G` |-> `Gl`, `tn` |-> `Tl`]
     gas_origin_ptr_path_decode_stop) >>
  disch_then (qspecl_then [`explicit`,`PG`]
    (qx_choosel_then [`stop_post`,`Gz`,`Tz`] (map_every assume_tac o CONJUNCTS))) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (Abort Revert_abort stop_post,Gz,Tz)` by
    (gen_tac >>
     MATCH_MP_TAC (Q.INST [`s1` |-> `loaded`, `G1` |-> `Gl`, `tn1` |-> `Tl`]
       gas_origin_ptr_path_trans) >>
     conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  qexistsl [`Abort Revert_abort stop_post`,`Gz`,`Tz`] >>
  conj_tac >- (gen_tac >> disch_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) [] (Abort Revert_abort stop_post,Gz,Tz)`
        (qspec_then `ARB` assume_tac) >>
      Q.SUBGOAL_THEN `n < w2n (mload a s) \/ e < a+32+w2n (mload a s)`
        assume_tac >- (disj2_tac >> qpat_assum `Abbrev (c = _)`
          (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
          first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`dst` |-> `dstv`, `src` |-> `sv`, `hi` |-> `hv`,
         `max_len` |-> `n`, `sa` |-> `start`, `sb` |-> `fin`, `func` |-> `fn`,
         `p` |-> `a`, `h` |-> `e`, `post` |-> `stop_post`, `Gf` |-> `Gz`,
         `z` |-> `Tz`, `D` |-> `ARB`] abi_decode_bytes_absolute_revert_observed) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disj2_tac >> qexists `stop_post` >> REFL_TAC
QED

Finalise abi_decode_bytes_case_observed_conditional
