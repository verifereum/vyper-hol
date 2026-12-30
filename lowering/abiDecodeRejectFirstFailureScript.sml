(* Allocation-backed decoder rejection at the first failed check. *)
Theory abiDecodeRejectFirstFailure
Ancestors
  abiMalformedRecursiveInterface exprSimAbiDecodePrimitiveOwned
  abiCanonicalHeadSize abiBoundedLeafReflection abiDecoderContract
  decoderNavigationPtr abiDecodePtrMemberFrame abiDecodePtrWordJoint
  abiDecodePtrPrims[qualified,ignore_grammar]
  abiDecodeScalarRunSafety[qualified,ignore_grammar]
  abiDecodeRejectIndexedPass[qualified,ignore_grammar]
  abiMalformedEntryProps[qualified,ignore_grammar]
  calldataExactScalarJoint stmtReasonLitFragMemory abiDecoderClampOutcome
  abiDecoderAbortReentry abiDecoderReentry abiDecoderVarSequence
  stateRelProj emitHelperProps exprLoweringProps venomExecSemantics venomState
  venomInst fragGasOriginPtr ptrDiscipline allocasBelowFmpUpdatesProps arithmetic words list
  bodyPtrBopScalarCompile bodyPtrBopScalarSeq abiDecoderRange emitHelper
  loweringStateRelDefs bodyFullBopWordSuccess bodyPtrBopScalarDynamic
  abiBoundedBytesExecution decoderGhostFramePtr fragGasCopyLoop fragGasSeqPtr memSafeRun
  fragGasCopySeqLiftProps
  abiDecoderComplexHead abiDecoderComplexGuard exprSimAbiDecodeCompositePrefix
  exprSimAbiDecodeComplexOutcome
  abiDecodeRejectMemberTable abiDecodeRejectArrayPrefix abiDecodeRejectIndexedGuard
  calldataRecursiveProducers abiDecoderCoherence abiValidAllocatedContract
  exprLowering abiVyperAdmissible vyperABIValid valueEncodingTyping contractABI
  abiMalformedBoundedContract abiDecodeRejectArrayLayout abiDecodeRejectArrayCountLoad
  abiDecodeRejectArraySpan abiDecodeRejectFiniteArray[qualified,ignore_grammar]
  abiDecodePtrBytesMember decodeAbortDefs decodeStopReach decodeAbortBlock fragGasOrigin fragExec
  venomExecProps
  finite_map list rich_list

Theorem malformed_scalar_source_window[local]:
  abi_decoder_coherent ce env sf ty tv /\ assignable_type env ty /\
  type_to_abi_dec_info sf ce ty = DecPrimWord clamp /\
  abi_malformed_allocated_window live B L xs s /\ p + 32 <= L /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) ==>
  bytes = mem_bytes_at (B+p) 32 s.vs_memory /\ type_memory_bytes ce ty = 32
Proof
  strip_tac >> drule_all abi_decode_scalar_source_shape >> strip_tac >>
  fs[abi_malformed_allocated_window_def] >>
  qpat_x_assum `mem_bytes_at B L s.vs_memory = xs` (SUBST1_TAC o SYM) >>
  irule mem_bytes_at_window >> simp[]
QED

Theorem malformed_scalar_rejects_clamp[local]:
  abi_decoder_coherent ce env sf ty tv /\ assignable_type env ty /\
  type_to_abi_dec_info sf ce ty = DecPrimWord clamp /\
  (?av. has_type (vyper_to_abi_type env ty) av) /\
  abi_malformed_allocated_window live B L xs s /\ p + 32 <= L /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
  ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
    abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) ==>
  ~abi_decoder_clamp_valid clamp (abi_decode_load MLOAD (n2w (B+p):bytes32) s)
Proof
  strip_tac >> drule_all malformed_scalar_source_window >> strip_tac >>
  `B+p < dimword(:256)` by (fs[abi_malformed_allocated_window_def] >> decide_tac) >>
  strip_tac >>
  `mem_bytes_at (B+p) 32 (abi_decode_source MLOAD s) = bytes` by
    simp[abi_decode_source_def] >>
  `vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
   abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)` by
    (irule abi_decoder_primitive_memory_reflect >> conj_tac
     >- (qexists `av` >> simp[])
     >- (qexistsl_tac [`ce`, `clamp`, `32`, `MLOAD`, `s`, `B+p`, `sf`, `tv`,
           `abi_decode_load MLOAD (n2w (B+p):bytes32) s`] >> simp[])) >>
  metis_tac[]
QED

(* Only the clamp's scalar temporaries and the revert bookkeeping change. *)
Theorem malformed_clamp_world_frame[local]:
  compile_abi_clamp_basetype value clamp sa = ((),sb) /\
  run_inst_seq (emitted_insts sa sb) s = Abort Revert_abort t ==>
  t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_immutables = s.vs_immutables
Proof
  strip_tac >> drule calldataClampPtrTheory.calldata_clamp_instructions >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  qpat_x_assum `emitted_insts _ _ = _` (fn th => pure_rewrite_tac[th])
  >- simp[run_inst_seq_def]
  >> qpat_x_assum `MEM _ _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[MEM] >> strip_tac >> Cases_on `signed` >>
  simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
       exec_pure1_def, exec_pure2_def, AllCaseEqs(),
       update_var_def, revert_state_def, set_returndata_def] >>
  strip_tac >> gvs[]
QED

Theorem malformed_absolute_word_load_mode[local]:
  emit_op MLOAD [Var source] st = (value,sb) /\
  fn_has_code st sb func /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  p+32 <= L /\ B+L < dimword(:256) /\ B+p+32 <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?loaded HG th.
    eval_operand value loaded = SOME (abi_decode_load MLOAD (n2w (B+p):bytes32) s) /\
    op_prov HG value = NONE /\ op_taint th value = {} /\
    ~loaded.vs_halted /\ loaded.vs_current_bb = sb.cs_current_bb /\
    loaded.vs_inst_idx = LENGTH sb.cs_current_insts /\ allocas_from lo loaded /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp loaded) /\
    loaded.vs_accounts = s.vs_accounts /\ loaded.vs_transient = s.vs_transient /\
    loaded.vs_call_ctx = s.vs_call_ctx /\ loaded.vs_immutables = s.vs_immutables /\
    (!x. not_fresh_at st x ==> lookup_var x loaded = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK loaded,HG,th))
Proof
  strip_tac >>
  `B+p < dimword(:256)` by decide_tac >>
  `lookup_var source s = SOME (n2w (B+p)) /\ ptr_covers G tn source s 32 /\
    (!i. w2n (n2w (B+p):bytes32) <= i /\ i < w2n (n2w (B+p):bytes32)+32 ==>
        i NOTIN tn.t_mem)` by
    (qpat_assum `abi_decode_ptr_window _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [abi_decode_ptr_window_def]) >>
     simp[] >> irule reasonCopySourcePtrTheory.ptr_covers_mono >>
     qexists_tac `L-p` >> simp[]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  rename1 `value = Var loaded_var` >>
  qabbrev_tac `raw = update_var loaded_var (mload (B+p) s) s` >>
  `run_inst_seq (emitted_insts st sb) s = OK raw` by
    simp[Abbr `raw`, run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
         exec_read1_def, eval_operand_def, w2n_n2w] >>
  drule_all emit_mload_clean_endpoint_ptr_origin_core_exact_frame_mode >>
  disch_then (qspecl_then [`retaint`, `ARB`, `cx`, `ctx`, `PG`, `ARB`]
    (qx_choosel_then [`HG`, `th`] (map_every assume_tac o CONJUNCTS))) >>
  qabbrev_tac `loaded = raw with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK loaded,HG,th)` by
    (rpt gen_tac >> simp[Abbr `loaded`, NoAsms] >>
     qpat_assum `!D lower explicit ctx' f. _ ==> gas_origin_ptr_path _ _ _ _ _`
       (qspecl_then [`D`, `lo`, `explicit`, `ctx`, `func`] mp_tac) >>
     simp[w2n_n2w]) >>
  `eval_operand value loaded = SOME (abi_decode_load MLOAD (n2w (B+p):bytes32) s) /\
    ~loaded.vs_halted /\ loaded.vs_current_bb = sb.cs_current_bb /\
    loaded.vs_inst_idx = LENGTH sb.cs_current_insts /\ allocas_from lo loaded /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp loaded) /\
    loaded.vs_accounts = s.vs_accounts /\ loaded.vs_transient = s.vs_transient /\
    loaded.vs_call_ctx = s.vs_call_ctx /\ loaded.vs_immutables = s.vs_immutables` by
    (drule emit_op_same_blocks >> strip_tac >>
     fs[Abbr `loaded`, Abbr `raw`, same_blocks_def, update_var_def,
        eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, abi_decode_load_def,
        mload_def, w2n_n2w, LESS_MOD, allocas_from_def, allocas_below_fmp_def] >>
     metis_tac[]) >>
  qexistsl_tac [`loaded`,`HG`,`th`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  asm_rewrite_tac[] >> simp[Abbr `loaded`,lookup_var_def] >>
  rpt strip_tac >> qpat_assum `!x. not_fresh_at st x ==> lookup_var x raw = _ /\ _`
    (fn th => qpat_assum `not_fresh_at st x`
       (ACCEPT_TAC o REWRITE_RULE [lookup_var_def] o CONJUNCT1 o MATCH_MP th))
QED

Theorem malformed_absolute_word_load[local]:
  emit_op MLOAD [Var source] st = (value,sb) /\
  fn_has_code st sb func /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  p+32 <= L /\ B+L < dimword(:256) /\ B+p+32 <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?loaded HG th.
    eval_operand value loaded = SOME (abi_decode_load MLOAD (n2w (B+p):bytes32) s) /\
    op_prov HG value = NONE /\ op_taint th value = {} /\
    ~loaded.vs_halted /\ loaded.vs_current_bb = sb.cs_current_bb /\
    loaded.vs_inst_idx = LENGTH sb.cs_current_insts /\ allocas_from lo loaded /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp loaded) /\
    loaded.vs_accounts = s.vs_accounts /\ loaded.vs_transient = s.vs_transient /\
    loaded.vs_call_ctx = s.vs_call_ctx /\ loaded.vs_immutables = s.vs_immutables /\
    (!x. not_fresh_at st x ==> lookup_var x loaded = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK loaded,HG,th))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_absolute_word_load_mode)
QED

Theorem malformed_scalar_prefix_abort_mode[local]:
  emit_op MLOAD [Var source] st = (value,sb) /\
  compile_abi_clamp_basetype value clamp sb = ((),sc) /\
  fn_has_code st sb func /\ fn_has_code sb sc func /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  p+32 <= L /\ B+L < dimword(:256) /\ B+p+32 <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  abi_decoder_clamp_wf clamp /\
  ~abi_decoder_clamp_valid clamp (abi_decode_load MLOAD (n2w (B+p):bytes32) s) ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  strip_tac >> drule_all malformed_absolute_word_load_mode >>
  disch_then (qspecl_then [`retaint`, `PG`]
    (qx_choosel_then [`loaded`,`HG`,`th`] (map_every assume_tac o CONJUNCTS))) >>
  `?stopped. run_inst_seq (emitted_insts sb sc) loaded = Abort Revert_abort stopped` by
    (irule abi_decoder_sequence_revert_reentry >>
     `EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sb sc)` by
       (drule calldataClampPtrTheory.calldata_clamp_instructions >> strip_tac >>
        gvs[mk_inst_def, abi_decoder_reentry_opcode_def, MEM] >>
        Cases_on `signed` >> simp[mk_inst_def, abi_decoder_reentry_opcode_def]) >>
     simp[] >>
     `abi_decoder_operand_live sb.cs_next_var value` by metis_tac[abi_decoder_operand_live_emit] >>
     `eval_operand value (abi_decoder_prune_vars sb.cs_next_var loaded) =
      eval_operand value loaded` by (irule abi_decoder_prune_eval >> first_assum ACCEPT_TAC) >>
     CONV_TAC SWAP_EXISTS_CONV >> qexists `sb.cs_next_var` >>
     irule abi_decoder_clamp_revert >>
     simp_tac bool_ss [abi_decoder_prune_fresh] >>
     qexistsl_tac [`clamp`, `value`, `abi_decode_load MLOAD (n2w (B+p):bytes32) s`] >>
     asm_rewrite_tac []) >>
  drule_all malformed_clamp_world_frame >> strip_tac >>
  `?bb. lookup_block loaded.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sb sc) (DROP loaded.vs_inst_idx bb.bb_instructions)` by
    (drule calldataClampPtrTheory.calldata_clamp_instructions >> strip_tac >>
     drule_all fn_has_code_code >> simp[] >> metis_tac[]) >>
  drule_all (Q.INST [`R` |-> `{} : string set`] (SPEC_ALL exact_scalar_clamp_abort_joint_mode)
    |> SIMP_RULE (srw_ss()) []) >>
  disch_then (qspecl_then [`retaint`, `PG`] strip_assume_tac) >>
  qexistsl_tac [`stopped with vs_inst_idx := j`, `H`, `u`] >> simp[] >>
  rpt gen_tac >>
  qpat_x_assum `!D explicit. gas_origin_ptr_path retaint _ (loaded,_,_) _ _`
    (qspecl_then [`D`, `explicit`] mp_tac) >>
  qpat_x_assum `!D explicit. gas_origin_ptr_path retaint _ (s,_,_) _ _`
    (qspecl_then [`D`, `explicit`] mp_tac) >>
  POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[gas_origin_ptr_path_append, APPEND]
QED

Theorem malformed_scalar_prefix_abort[local]:
  emit_op MLOAD [Var source] st = (value,sb) /\
  compile_abi_clamp_basetype value clamp sb = ((),sc) /\
  fn_has_code st sb func /\ fn_has_code sb sc func /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  p+32 <= L /\ B+L < dimword(:256) /\ B+p+32 <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  abi_decoder_clamp_wf clamp /\
  ~abi_decoder_clamp_valid clamp (abi_decode_load MLOAD (n2w (B+p):bytes32) s) ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_scalar_prefix_abort_mode)
QED

(* The final store does not execute on rejection, but its compiler extension
   is needed to locate the preceding cuts in the enclosing function. *)
Theorem malformed_scalar_allocated_abort_mode[local]:
  abi_decoder_coherent ce env sf ty tv /\ abi_decode_bytes_widths env ty /\
  type_to_abi_dec_info sf ce ty = DecPrimWord clamp /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (type_to_abi_dec_info sf ce ty) st = ((),en) /\
  fn_has_code st en func /\
  (?av. has_type (vyper_to_abi_type env ty) av) /\ assignable_type env ty /\
  abi_malformed_entry H0 ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d (type_memory_bytes ce ty) s /\
  p+32 <= L /\ fresh_vars_wrt ceiling s /\ en.cs_next_var <= ceiling.cs_next_var /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
  ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
    abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\ allocas_from lo s ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  strip_tac >>
  `?value sb sc.
     emit_op MLOAD [Var source] st = (value,sb) /\
     compile_abi_clamp_basetype value clamp sb = ((),sc) /\
     fn_has_code st sb func /\ fn_has_code sb sc func` by
    (`compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
        (DecPrimWord clamp) st = ((),en)` by metis_tac[] >>
     drule allocated_word_decode_phases >>
     disch_then (qx_choosel_then [`value`,`sb`,`sc`] (map_every assume_tac o CONJUNCTS)) >>
     `cs_extends sb en` by
       (irule compileEnvTheory.cs_extends_trans >> qexists_tac `sc` >> simp[]) >>
     qexistsl_tac [`Var value`, `sb`, `sc`] >>
     simp[] >> metis_tac[fragExecTheory.fn_has_code_split]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (drule abiMalformedEntryPropsTheory.abi_malformed_entry_allocas_below_fmp >>
     disch_then ACCEPT_TAC) >>
  fs[abi_malformed_entry_def] >>
  drule stmt_state_rel_local_ptrs_alloca >> strip_tac >>
  `B+L < dimword(:256) /\ B+p+32 <= s.vs_alloca_next` by
    (fs[abi_malformed_allocated_window_def] >>
     drule_all allocaSiteResourceTheory.alloca_site_registered_below >> decide_tac) >>
  `~abi_decoder_clamp_valid clamp (abi_decode_load MLOAD (n2w (B+p):bytes32) s)` by
    (irule malformed_scalar_rejects_clamp >>
     metis_tac[]) >>
  drule_all abiDecoderScalarOutcomeTheory.abi_decoder_primitive_clamp_wf >> strip_tac >>
  irule malformed_scalar_prefix_abort_mode >> metis_tac[]
QED

Theorem malformed_scalar_allocated_abort[local]:
  abi_decoder_coherent ce env sf ty tv /\ abi_decode_bytes_widths env ty /\
  type_to_abi_dec_info sf ce ty = DecPrimWord clamp /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (type_to_abi_dec_info sf ce ty) st = ((),en) /\
  fn_has_code st en func /\
  (?av. has_type (vyper_to_abi_type env ty) av) /\ assignable_type env ty /\
  abi_malformed_entry H0 ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) hi (Var source) (Var output) B L xs p d (type_memory_bytes ce ty) s /\
  p+32 <= L /\ fresh_vars_wrt ceiling s /\ en.cs_next_var <= ceiling.cs_next_var /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
  ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
    abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\ allocas_from lo s ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_scalar_allocated_abort_mode)
QED

(* Every guard's temporaries are fresh relative to the selected live variables. *)
Theorem malformed_add_range_scalar_code[local]:
  emit_op ADD [src;delta] st = (e,sa) /\
  compile_abi_decode_range_check src e hi sa = ((),en) /\
  src IN A /\ delta IN A /\ hi IN A /\
  (!x. x IN R ==> not_fresh_at st x) ==>
  ?B. bop_scalar_seq R A (emitted_insts st en) B /\ e IN B
Proof
  strip_tac >>
  `!x. x IN R ==> not_fresh_at sa x` by
    (drule placeMemoryCodeLayoutTheory.emit_op_next_var >>
     metis_tac[freshWritesTheory.not_fresh_at_mono, arithmeticTheory.LESS_EQ_ADD]) >>
  `bop_scalar_seq R A (emitted_insts st sa) (e INSERT A)` by
    (drule bop_scalar_seq_emit_op >> simp[] >> disch_then irule >> simp[]) >>
  `?B. bop_scalar_seq R (e INSERT A) (emitted_insts sa en) B` by
    (drule abiDecodePtrPrimsTheory.abi_decode_range_scalar >> disch_then irule >> simp[]) >>
  `emitted_insts st en = emitted_insts st sa ++ emitted_insts sa en` by
    metis_tac[inst_extends_emit_op, inst_extends_def, emitted_insts_append,
              compile_abi_decode_range_check_shape] >>
  qexists `B` >> simp[] >> conj_tac
  >- (irule bop_scalar_seq_append >> metis_tac[]) >>
  drule bop_scalar_seq_available >> simp[pred_setTheory.SUBSET_DEF]
QED

(* Reflection already decides rejection before the decoder starts copying. *)
Theorem malformed_bytes_loaded_bounds[local]:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecBytestring n /\
  abi_malformed_allocated_window live B L xs s /\
  cv = abi_decode_load MLOAD (n2w (B+p):bytes32) s /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
  ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
    abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) ==>
  w2n cv <= n ==> L < p+32+w2n cv
Proof
  disch_then (MAP_EVERY ASSUME_TAC o CONJUNCTS) >> disch_tac >> spose_not_then assume_tac >>
  `is_dynamic (vyper_to_abi_type env ty)` by
    (drule_all abiDecoderBytestringCasesTheory.abi_decoder_bytestring_cases >>
     strip_tac >> gvs[vyperABITheory.vyper_to_abi_type_def, contractABITheory.is_dynamic_def]) >>
  `mem_bytes_at (B+p) (L-p) (abi_decode_source MLOAD s) = DROP p xs` by
    (simp[abi_decode_source_def] >>
     irule abiMalformedBulkConstructorTheory.abi_malformed_source_suffix >>
     fs[abi_malformed_allocated_window_def]) >>
  `B+L < dimword(:256)` by fs[abi_malformed_allocated_window_def] >>
  `B+p < dimword(:256) /\ 32 + w2n cv <= L-p` by decide_tac >>
  qpat_x_assum `~(vyper_decode_valid_enc _ _ /\ _)` mp_tac >> rewrite_tac[NOT_IMP] >>
  simp[] >> irule abi_decoder_bytestring_memory_reflect >>
  qexistsl_tac [`w2n cv`,`ce`,`n`,`L-p`,`MLOAD`,`s`,`B+p`,`sf`,`tv`] >>
  simp[w2n_lt, n2w_w2n]
QED

(* Scalar guards can only revert at their first assertion that fails. *)
Theorem malformed_guard_abort_world[local]:
  bop_scalar_seq R A code B /\ run_inst_seq code s = Abort Revert_abort t ==>
  t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_immutables = s.vs_immutables
Proof
  strip_tac >> drule_all bop_scalar_seq_abort_prefix >> strip_tac >>
  drule_all bodyPtrBopScalarOutcomeTheory.bop_scalar_seq_runtime_frame >> strip_tac >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  gvs[step_inst_base_opcode_eqs, mk_inst_def, AllCaseEqs(),
      revert_state_def, set_returndata_def] >> strip_tac >> gvs[] >>
  qpat_x_assum `u = s with vs_vars := _` SUBST1_TAC >> simp[]
QED

Theorem malformed_guard_abort_joint_mode[local]:
  bop_scalar_seq R A code B /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
  run_inst_seq code s = Abort Revert_abort t ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  strip_tac >> drule_all malformed_guard_abort_world >> strip_tac >>
  drule_all bop_scalar_seq_abort_prefix >> strip_tac >>
  qabbrev_tac `cut = prefix ++ [mk_inst id opc [op] []]` >>
  `isPREFIX cut (DROP s.vs_inst_idx bb.bb_instructions)` by
    (fs[Abbr `cut`, rich_listTheory.IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
  `run_inst_seq cut s = Abort Revert_abort t` by
    (unabbrev_all_tac >>
     qpat_assum `run_inst_seq prefix s = OK u`
       (fn th => rewrite_tac[MATCH_MP run_inst_seq_append th]) >>
     pure_once_rewrite_tac[run_inst_seq_def] >>
     qpat_assum `step_inst_base _ u = Abort Revert_abort t` (fn th => simp[th])) >>
  `bop_scalar_seq R A cut C` by
    (simp[Abbr `cut`] >> irule bop_scalar_seq_append >>
     goal_assum (drule_at Any) >> irule bop_scalar_seq_assert >> simp[]) >>
  qpat_assum `bop_scalar_seq _ _ cut _`
    (mp_then Any (qspec_then `s` strip_assume_tac) abiDecodeScalarRunSafetyTheory.abi_decode_scalar_run_safe) >>
  `(ctx_has_dalloca ctx ==> !pre i post u'.
      cut = pre ++ i::post /\ run_inst_seq pre s = OK u' ==>
      unitTransformDefs$dalloca_no_wrap i u' /\
      (LENGTH u'.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u'))` by
    (rpt strip_tac >> `MEM i cut` by simp[] >>
     drule_all bodyPtrBopScalarOutcomeTheory.bop_scalar_seq_outputs >>
     disch_then (mp_tac o CONJUNCT1) >> simp[] >> strip_tac >> simp[]) >>
  `?j. !D lower explicit PG G tn H th.
     inst_seq_ptr F D lower ctx func PG G tn cut s H th ==>
     gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort (t with vs_inst_idx := j),H,th)` by
    (`EVERY (\i. i.inst_opcode <> ALLOCA) cut` by fs[EVERY_MEM] >>
     mp_tac (Q.SPECL [`cut`,`s`,`Revert_abort`,`t`,`ctx`,`func`,`bb`]
       run_inst_seq_abort_origin_ptr_uniform) >>
     simp[inst_seq_ptr_non_alloca] >> fs[EVERY_MEM] >> metis_tac[]) >>
  `!D. ?H th. inst_seq_ptr F D 0 ctx func PG G tn cut s H th` by
    (gen_tac >> qunabbrev_tac `cut` >>
     drule_at (Pat `run_inst_seq _ _ = OK _`) bop_scalar_seq_assert_abort_checked >>
     strip_tac >> metis_tac[]) >>
  qpat_assum `!D. ?H th. inst_seq_ptr F D 0 _ _ _ _ _ _ _ H th`
    (qspec_then `ARB:dead` (qx_choose_then `G'` (qx_choose_then `tn'` assume_tac))) >>
  qexistsl_tac [`t with vs_inst_idx := j`, `G'`, `tn'`] >> simp[] >>
  rpt gen_tac >> first_x_assum irule >>
  first_x_assum (qspec_then `D` strip_assume_tac) >>
  `H = G' /\ th = tn'` by metis_tac[inst_seq_ptr_ghost_unique] >> gvs[] >>
  irule (Q.INST [`lo0` |-> `0`] inst_seq_ptr_lower_bound_transport) >>
  fs[EVERY_MEM]
QED

Theorem malformed_guard_abort_joint[local]:
  bop_scalar_seq R A code B /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
  run_inst_seq code s = Abort Revert_abort t ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_guard_abort_joint_mode))
QED

(* A successful scalar guard keeps the frame and advances the actual cursor. *)
Theorem malformed_guard_success_cut_mode[local]:
  bop_scalar_seq R A (emitted_insts sa sb) B /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  fn_has_code sa sb func /\ inst_extends sa sb /\ sb.cs_current_bb = sa.cs_current_bb /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  run_inst_seq (emitted_insts sa sb) s = OK raw ==>
  ?G' tn'.
    raw = s with vs_vars := raw.vs_vars /\
    (!x. x IN R ==> lookup_var x raw = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!op. op IN B ==> op_prov G' op = NONE /\ op_taint tn' op = {}) /\
    tn'.t_mem = tn.t_mem /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (raw with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn'))
Proof
  strip_tac >>
  drule_all bodyPtrBopScalarOutcomeTheory.bop_scalar_seq_runtime_frame >> strip_tac >>
  drule_all bop_scalar_seq_run >>
  disch_then (qspecl_then [`func`, `PG`, `ARB:dead`] strip_assume_tac) >>
  drule abiDecodeScalarRunSafetyTheory.abi_decode_scalar_run_safe >> disch_then (qspec_then `s` strip_assume_tac) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `inst_extends sa sb` (assume_tac o REWRITE_RULE[inst_extends_def]) >>
     drule_all fn_has_code_code >> simp[] >> metis_tac[]) >>
  `LENGTH sb.cs_current_insts = s.vs_inst_idx + LENGTH (emitted_insts sa sb)` by
    fs[inst_extends_def] >>
  qexistsl_tac [`G'`, `tn'`] >> simp[] >> conj_tac
  >- (rpt strip_tac >> fs[lookup_var_def, op_taint_def]) >>
  rpt gen_tac >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn'` by
    (drule_all bop_scalar_seq_run >>
     disch_then (qspecl_then [`func`, `PG`, `D`] strip_assume_tac) >>
     metis_tac[inst_seq_ptr_ghost_unique]) >>
  `(ctx_has_dalloca ctx ==> !pre i post u.
      emitted_insts sa sb = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
      unitTransformDefs$dalloca_no_wrap i u /\
      (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u))` by
    (rpt strip_tac >> `MEM i (emitted_insts sa sb)` by simp[] >>
     drule_all bodyPtrBopScalarOutcomeTheory.bop_scalar_seq_outputs >>
     disch_then (mp_tac o CONJUNCT1) >> simp[] >> strip_tac >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by fs[EVERY_MEM] >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn'` by
    simp[inst_seq_ptr_non_alloca] >>
  drule_all run_inst_seq_origin_ptr_lift >> simp[]
QED

Theorem malformed_guard_success_cut[local]:
  bop_scalar_seq R A (emitted_insts sa sb) B /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  fn_has_code sa sb func /\ inst_extends sa sb /\ sb.cs_current_bb = sa.cs_current_bb /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  run_inst_seq (emitted_insts sa sb) s = OK raw ==>
  ?G' tn'.
    raw = s with vs_vars := raw.vs_vars /\
    (!x. x IN R ==> lookup_var x raw = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!op. op IN B ==> op_prov G' op = NONE /\ op_taint tn' op = {}) /\
    tn'.t_mem = tn.t_mem /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (raw with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn'))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_guard_success_cut_mode))
QED

(* The bounded aggregate guard is an ADD followed by a scalar range check. *)
Theorem malformed_complex_head_guard_cut:
  abi_decode_complex_head_guard pos hi k st = ((),sh) /\ hi <> Lit 0w /\
  eval_operand pos s = SOME (n2w p) /\ eval_operand hi s = SOME (n2w L) /\
  p < dimword(:256) /\ k < dimword(:256) /\ L < dimword(:256) /\
  abi_decoder_operand_live st.cs_next_var pos /\ abi_decoder_operand_live st.cs_next_var hi /\
  op_prov G pos = NONE /\ op_taint tn pos = {} /\
  op_prov G hi = NONE /\ op_taint tn hi = {} /\
  sh.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code st sh func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  if p+k <= L then
    ?u H z.
      u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sh.cs_current_insts|> /\
      fresh_vars_wrt ceiling u /\
      (!x. not_fresh_at st x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)) /\
      z.t_mem = tn.t_mem /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,H,z))
  else
    ?u H z.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort u,H,z))
Proof
  strip_tac >> drule abi_decode_complex_head_guard_prefix_shape >> strip_tac >>
  `?B. bop_scalar_seq {x | not_fresh_at st x} {pos; Lit (n2w k); hi}
      (emitted_insts st sh) B` by
    (Cases_on `emit_op ADD [pos; Lit (n2w k)] st` >>
     gvs[abi_decode_complex_head_guard_def, compileEnvTheory.comp_bind_def] >>
     drule malformed_add_range_scalar_code >> disch_then drule >>
     disch_then (qspecl_then [`{x | not_fresh_at st x}`, `{pos;Lit (n2w k);hi}`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!op. op IN {pos;Lit (n2w k);hi} ==> op_prov G op = NONE /\ op_taint tn op = {}` by
    (simp[] >> rpt strip_tac >> gvs[op_prov_def, op_taint_def]) >>
  Cases_on `p + k <= L` >> simp[]
  >- (drule abi_decoder_complex_guard_reentry >>
      disch_then (qspecl_then [`p`,`ceiling`,`s`] mp_tac) >>
      (impl_tac >- (simp[] >> qexists `L` >> simp[])) >>
      strip_tac >>
      drule_all malformed_guard_success_cut >>
      disch_then (qspec_then `PG` strip_assume_tac) >>
      qexistsl_tac [`actual with vs_inst_idx := LENGTH sh.cs_current_insts`, `G'`, `tn'`] >>
      simp[lookup_var_def, fresh_vars_wrt_def] >>
      qpat_assum `actual = s with vs_vars := _` (fn th => simp[Once th]) >>
      fs[lookup_var_def, fresh_vars_wrt_def]) >>
  `L < p+k` by decide_tac >>
  drule_all abi_decode_complex_head_guard_revert_reentry >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts st sh) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `inst_extends st sh` (assume_tac o REWRITE_RULE[inst_extends_def]) >>
     drule_all fn_has_code_code >> simp[] >> metis_tac[]) >>
  irule malformed_guard_abort_joint >> goal_assum (drule_at Any) >> metis_tac[]
QED

(* The count load is followed by an ordinary scalar <= guard. *)
Theorem malformed_count_guard_split[local]:
  abi_decode_count_guard MLOAD (Var addr) n sa = (cnt,sc) ==>
  ?sb. emit_op MLOAD [Var addr] sa = (cnt,sb) /\
       abi_decode_le_guard cnt (Lit (n2w n)) sb = ((),sc) /\
       cs_extends sa sb /\ cs_extends sb sc /\
       sc.cs_current_bb = sb.cs_current_bb /\ sb.cs_next_var <= sc.cs_next_var /\
       EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sb sc) /\
       (!R. (!x. x IN R ==> not_fresh_at sb x) ==>
         ?A. bop_scalar_seq R {cnt; Lit (n2w n)} (emitted_insts sb sc) A)
Proof
  simp[abiDecoderGuardsTheory.abi_decode_count_guard_def, compileEnvTheory.comp_bind_def,
       compileEnvTheory.comp_ignore_bind_def, compileEnvTheory.comp_return_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  conj_tac
  >- simp[abiDecoderGuardTheory.abi_decode_le_guard_def, compileEnvTheory.comp_bind_def] >>
  conj_tac >- metis_tac[exprSimAccountsTheory.emit_op_extends_next_var] >>
  gvs[emit_op_def, emit_void_def, compileEnvTheory.fresh_var_def,
      compileEnvTheory.fresh_id_def, compileEnvTheory.emit_def,
      compileEnvTheory.comp_bind_def, compileEnvTheory.comp_ignore_bind_def,
      compileEnvTheory.comp_return_def,
      compileEnvTheory.cs_extends_same_block, rich_listTheory.IS_PREFIX_APPEND,
      emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[listTheory.DROP_APPEND2, abi_decoder_reentry_opcode_def,
       bop_scalar_seq_def, mk_inst_def] >>
  fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum drule >> simp[]
QED

(* Run the count comparison at the actual load endpoint.  Pruning is used
   only to select the outcome; the witnesses are on the unpruned run. *)
Theorem malformed_count_compare_cut_mode[local]:
  abi_decode_le_guard cnt (Lit (n2w n)) sa = ((),sb) /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sa sb) /\
  bop_scalar_seq {x | not_fresh_at sa x} {cnt;Lit (n2w n)} (emitted_insts sa sb) A /\
  fn_has_code sa sb func /\ sb.cs_current_bb = sa.cs_current_bb /\
  eval_operand cnt s = SOME cv /\ abi_decoder_operand_live sa.cs_next_var cnt /\
  n < dimword(:256) /\ op_prov G cnt = NONE /\ op_taint tn cnt = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  if w2n cv <= n then
    ?u G' tn'.
      u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
      (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_mem = tn.t_mem /\
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G',tn'))
  else
    ?u G' tn'.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  strip_tac >> drule abiDecoderGuardTheory.abi_decode_le_guard_shape >> strip_tac >>
  `!op. op IN {cnt;Lit (n2w n)} ==> op_prov G op = NONE /\ op_taint tn op = {}` by
    (simp[] >> rpt strip_tac >> gvs[op_prov_def, op_taint_def]) >>
  qabbrev_tac `clean = abi_decoder_prune_vars sa.cs_next_var s` >>
  `eval_operand cnt clean = SOME cv /\ eval_operand (Lit (n2w n)) clean = SOME (n2w n) /\
   fresh_vars_wrt sa clean` by
    simp[Abbr `clean`, abi_decoder_prune_eval, abi_decoder_prune_fresh, eval_operand_def] >>
  `w2n (n2w n:bytes32) = n` by simp[w2n_n2w, LESS_MOD] >>
  Cases_on `w2n cv <= n` >> simp[]
  >- (`?raw. run_inst_seq (emitted_insts sa sb) clean = OK raw` by
        metis_tac[abiDecoderGuardTheory.abi_decode_le_guard_sequence] >>
      `abi_decoder_vars_extend s.vs_vars clean s` by simp[Abbr `clean`, abi_decoder_prune_extension] >>
      drule_all abi_decoder_sequence_vars_extend >> strip_tac >>
      drule_all malformed_guard_success_cut_mode >>
      disch_then (qspecl_then [`retaint`,`PG`] strip_assume_tac) >>
      qexistsl_tac [`v with vs_inst_idx := LENGTH sb.cs_current_insts`, `G'`, `tn'`] >>
      simp[] >> conj_tac
      >- (qpat_x_assum `v = s with vs_vars := _` SUBST1_TAC >> simp[]) >>
      rpt strip_tac >> fs[lookup_var_def]) >>
  `?t. run_inst_seq (emitted_insts sa sb) clean = Abort Revert_abort t` by
    (drule abi_decode_le_guard_reverts >>
     disch_then (qspecl_then [`n2w n`,`cv`,`clean`] mp_tac) >> simp[]) >>
  `?t. run_inst_seq (emitted_insts sa sb) s = Abort Revert_abort t` by
    (qunabbrev_tac `clean` >> metis_tac[abi_decoder_sequence_revert_reentry]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `inst_extends sa sb` (assume_tac o REWRITE_RULE[inst_extends_def]) >>
     drule_all fn_has_code_code >> simp[] >> metis_tac[]) >>
  irule malformed_guard_abort_joint_mode >> simp[] >> metis_tac[]
QED

Theorem malformed_count_compare_cut[local]:
  abi_decode_le_guard cnt (Lit (n2w n)) sa = ((),sb) /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sa sb) /\
  bop_scalar_seq {x | not_fresh_at sa x} {cnt;Lit (n2w n)} (emitted_insts sa sb) A /\
  fn_has_code sa sb func /\ sb.cs_current_bb = sa.cs_current_bb /\
  eval_operand cnt s = SOME cv /\ abi_decoder_operand_live sa.cs_next_var cnt /\
  n < dimword(:256) /\ op_prov G cnt = NONE /\ op_taint tn cnt = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  if w2n cv <= n then
    ?u G' tn'.
      u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
      (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
        FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_mem = tn.t_mem /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G',tn'))
  else
    ?u G' tn'.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_count_compare_cut_mode)
QED

Theorem malformed_decode_stop_abort_mode[local]:
  decode_stop G tn func s /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  strip_tac >>
  qpat_assum `decode_stop _ _ _ _`
    (qx_choose_then `bb` strip_assume_tac o CONJUNCT1 o
     REWRITE_RULE [decode_stop_def,in_decode_abort_prefix_def]) >>
  drule_all decode_stop_at_block >> strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`,`fuel` |-> `0`] decode_abort_prefix_block_replay) >>
  simp[] >> disch_then (qx_choose_then `post` strip_assume_tac) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run retaint 0 ctx func PG G tn s` >>
  rename1 `ghost_run retaint 0 ctx func PG G tn s = (H,z)` >>
  `post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
   post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def,set_returndata_def]) >>
  qexistsl_tac [`post`,`H`,`z`] >> simp[] >>
  rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
  qexists_tac `0` >> simp[]
QED

Theorem malformed_decode_stop_abort[local]:
  decode_stop G tn func s /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_decode_stop_abort_mode))
QED

(* The short head uses the endpoint anchor. A readable head executes MLOAD. *)
Theorem malformed_bytes_allocated_abort_mode[local]:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecBytestring n /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) (Var ep)
    (type_to_abi_dec_info sf ce ty) st = ((),en) /\
  fn_has_code st en func /\
  abi_malformed_entry H0 ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) (Var ep) (Var source) (Var output) B L xs p d (type_memory_bytes ce ty) s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
  ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
    abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) (Var ep) /\
  FLOOKUP G source = SOME (site,site_sz) /\ 0 < site_sz /\ site+site_sz < 2 ** 254 /\
  ~retpc_var func source /\ ~retpc_var func ep /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ p+32 > L ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep) /\
  allocas_from lo s ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (qhdtm_assum `abi_malformed_entry`
      (ACCEPT_TAC o MATCH_MP abiMalformedEntryPropsTheory.abi_malformed_entry_allocas_below_fmp)) >>
  qhdtm_assum `abi_malformed_entry`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [abi_malformed_entry_def,EVERY_DEF]) >>
  `alloca_inv s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `B+L < dimword (:256) /\ B+L <= s.vs_alloca_next` by
    (fs[abi_malformed_allocated_window_def] >>
     drule_all allocaSiteResourceTheory.alloca_site_registered_below >> decide_tac) >>
  `n < 2 ** 254 /\ n < dimword (:256)` by
    (`n <= 32*((n+31) DIV 32)` by
       (`(n+31) MOD 32 < 32` by simp[] >>
        qspec_then `32` mp_tac DIVISION >> simp[] >>
        disch_then (qspec_then `n+31` mp_tac) >> decide_tac) >>
     `type_memory_bytes ce ty <= type_memory_bytes ce ty` by simp[] >>
     drule_all abiMalformedBulkConstructorTheory.abi_malformed_bytestring_capacity >>
     qhdtm_assum `abi_malformed_destination`
       (strip_assume_tac o REWRITE_RULE [abi_malformed_destination_def]) >>
     drule_all abiMalformedEntryPropsTheory.abi_decode_source_alloca_bound >>
     decide_tac) >>
  `compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) (Var ep)
       (DecBytestring n) st = ((),en)` by metis_tac[] >>
  `lookup_var source s = SOME (n2w (B+p)) /\ lookup_var ep s = SOME (n2w (B+L)) /\
   FLOOKUP G ep = SOME (site,site_sz) /\ op_taint tn (Var source) = {} /\
   op_taint tn (Var ep) = {} /\ site <= B+p /\ B+L <= site+site_sz` by
    (fs[abi_decode_ptr_window_def,bodyPtrDefsTheory.ptr_covers_def,abi_decode_end_operand_def,
        op_prov_def,eval_operand_def] >>
     `B+p < dimword (:256)` by decide_tac >>
     gvs[w2n_n2w,LESS_MOD] >> decide_tac) >>
  qabbrev_tac `src_off = B+p-site` >>
  qabbrev_tac `hi_off = B+L-site` >>
  `site+src_off = B+p /\ site+hi_off = B+L /\ src_off <= site_sz /\ hi_off <= site_sz` by
    (fs[Abbr `src_off`,Abbr `hi_off`] >> decide_tac) >>
  `!bb. MEM bb func.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
     lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by
    (rpt strip_tac >> irule MEM_lookup_block >> fs[fn_labels_def]) >>
  Cases_on `p+32 <= L`
  >- (
    `?cnt sl sc. emit_op MLOAD [Var source] st = (cnt,sl) /\
      abi_decode_le_guard cnt (Lit (n2w n)) sl = ((),sc) /\
      fn_has_code st sl func /\ fn_has_code sl sc func /\
      sc.cs_current_bb = sl.cs_current_bb` by
      (drule_all abi_decode_bytes_member_phases >> strip_tac >>
       qpat_x_assum `compile_abi_dec_addr (Lit 0w) _ _ = _`
         (map_every (SUBST_ALL_TAC o SYM) o CONJUNCTS o
          SIMP_RULE (srw_ss()) [compile_abi_dec_addr_zero]) >>
       `cs_extends st c2 /\ cs_extends c2 c3 /\ cs_extends c3 c4 /\ cs_extends c4 en` by
         (rpt conj_tac >> irule compileEnvTheory.cs_extends_same_block >>
          qmatch_abbrev_tac `right.cs_blocks = left.cs_blocks /\ _` >>
          qpat_assum `same_blocks left right`
            (strip_assume_tac o REWRITE_RULE [same_blocks_def]) >>
          qpat_assum `inst_extends left right`
            (assume_tac o REWRITE_RULE [inst_extends_def]) >>
          simp_tac bool_ss [IS_PREFIX_APPEND] >>
          asm_simp_tac bool_ss [] >>
          qexists_tac `emitted_insts left right` >> asm_rewrite_tac[]) >>
       `cs_extends c3 en` by metis_tac[compileEnvTheory.cs_extends_trans] >>
       `cs_extends c2 en` by metis_tac[compileEnvTheory.cs_extends_trans] >>
       qspecl_then [`st`,`c2`,`en`,`func`] mp_tac fn_has_code_split >>
       simp_tac bool_ss [] >> strip_tac >>
       qspecl_then [`c2`,`c3`,`en`,`func`] mp_tac fn_has_code_split >>
       simp_tac bool_ss [] >> strip_tac >>
       qexistsl_tac [`cnt`,`c2`,`c3`] >>
       fs[same_blocks_def]) >>
    `B+p+32 <= s.vs_alloca_next` by decide_tac >>
    drule_all malformed_absolute_word_load_mode >>
    disch_then (qspecl_then [`retaint`, `PG`]
      (qx_choosel_then [`loaded`,`HG`,`th`] (map_every assume_tac o CONJUNCTS))) >>
    qabbrev_tac `cv = abi_decode_load MLOAD (n2w (B+p):bytes32) s` >>
    `cv = abi_decode_load MLOAD (n2w (B+p):bytes32) s` by simp[Abbr `cv`] >>
    `eval_operand cnt loaded = SOME cv` by simp[Abbr `cv`] >>
    `?post H z.
      post.vs_accounts = loaded.vs_accounts /\ post.vs_transient = loaded.vs_transient /\
      post.vs_call_ctx = loaded.vs_call_ctx /\ post.vs_immutables = loaded.vs_immutables /\
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
         (loaded,HG,th) [] (Abort Revert_abort post,H,z))` by
      (Cases_on `w2n cv <= n`
       >- (
        `L < p+32+w2n cv` by
          (drule_all malformed_bytes_loaded_bounds >> disch_then ACCEPT_TAC) >>
        `hi_off < src_off+32+w2n cv /\ src_off+32 <= hi_off` by decide_tac >>
        `not_fresh_at st source /\ not_fresh_at st ep` by
          (qpat_assum `abi_decoder_operand_live st.cs_next_var (Var source)` mp_tac >>
           qpat_assum `abi_decoder_operand_live st.cs_next_var (Var ep)` mp_tac >>
           simp_tac (srw_ss())
             [abi_decoder_operand_live_def,abi_decoder_older_vars_def,not_fresh_at_def]) >>
        `lookup_var source loaded = SOME (n2w (B+p)) /\
         lookup_var ep loaded = SOME (n2w (B+L)) /\
         FLOOKUP HG source = SOME (site,site_sz) /\ FLOOKUP HG ep = SOME (site,site_sz) /\
         op_taint th (Var source) = {} /\ op_taint th (Var ep) = {}` by
          (qpat_assum `!x. not_fresh_at st x ==> _`
             (fn frame => map_every (fn v =>
               qpat_assum `not_fresh_at st ^v`
                 (map_every assume_tac o CONJUNCTS o MATCH_MP frame))
               [``source:string``, ``ep:string``]) >>
           asm_rewrite_tac[]) >>
        drule emitted_insts_emit_op >> strip_tac >>
        rename1 `cnt = Var count_var` >>
        qpat_x_assum `cnt = Var count_var` SUBST_ALL_TAC >>
        `FLOOKUP HG count_var = NONE /\ op_taint th (Var count_var) = {} /\
         lookup_var count_var loaded = SOME (n2w (w2n cv))` by
          (qpat_assum `op_prov HG (Var count_var) = NONE`
             (assume_tac o SIMP_RULE (srw_ss()) [op_prov_def]) >>
           qpat_assum `eval_operand (Var count_var) loaded = SOME cv`
             (assume_tac o REWRITE_RULE [eval_operand_def]) >>
           rewrite_tac[n2w_w2n] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
        `sl.cs_current_bb = st.cs_current_bb` by
          (drule emit_op_same_blocks >> rewrite_tac[same_blocks_def] >>
           strip_tac >> first_assum ACCEPT_TAC) >>
        `loaded.vs_current_bb = s.vs_current_bb` by asm_rewrite_tac[] >>
        `~retpc_var func count_var` by
          (`MEM (mk_inst st.cs_next_id MLOAD [Var source] [count_var]) (fn_insts func)` by
            (qspecl_then [`st`,`sl`,`func`,`[mk_inst st.cs_next_id MLOAD [Var source] [count_var]]`]
               mp_tac fn_has_code_code >>
             asm_rewrite_tac[] >> disch_then (qx_choose_then `bb` (mp_tac o cj 3)) >>
             simp_tac (srw_ss()) []) >>
           qpat_assum `retpc_shape_ok func` (mp_tac o Q.SPECL
             [`mk_inst st.cs_next_id MLOAD [Var source] [count_var]`,`count_var`] o cj 3 o
              REWRITE_RULE [unitShapeDefsTheory.retpc_shape_ok_def]) >>
           asm_simp_tac (srw_ss()) [mk_inst_def]) >>
        `!bb. MEM bb func.fn_blocks /\ bb.bb_label = loaded.vs_current_bb ==>
          lookup_block loaded.vs_current_bb func.fn_blocks = SOME bb` by
          (qpat_assum `loaded.vs_current_bb = s.vs_current_bb`
             (rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
        `decode_stop HG th func loaded` by
          (mp_tac (Q.INST [`dst` |-> `output`,`src` |-> `source`,`hi` |-> `ep`,
             `max_len` |-> `n`,`sa` |-> `st`,`sb` |-> `en`,`sc` |-> `sl`,
             `cnt` |-> `count_var`,`b` |-> `site`,`cap` |-> `site_sz`,
             `len` |-> `w2n (cv:bytes32)`,`s` |-> `loaded`,`G` |-> `HG`,`tn` |-> `th`]
             abi_decode_bytes_absolute_loaded_stop) >>
           impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >> disch_then ACCEPT_TAC) >>
        drule_all malformed_decode_stop_abort_mode >> disch_then (qspecl_then [`retaint`, `PG`] ACCEPT_TAC)) >>
       `abi_decode_count_guard MLOAD (Var source) n st = (cnt,sc)` by
         (rewrite_tac[abi_decode_count_guard_trace] >> qexists_tac `sl` >> asm_rewrite_tac[]) >>
       drule malformed_count_guard_split >> strip_tac >>
       `sb = sl` by metis_tac[pairTheory.PAIR_EQ] >>
       qpat_x_assum `sb = sl` SUBST_ALL_TAC >>
       qpat_assum `!R. _ ==> ?A. _` (qspec_then `{x | not_fresh_at sl x}` mp_tac) >>
       simp_tac (srw_ss()) [] >> strip_tac >>
       `abi_decoder_operand_live sl.cs_next_var cnt` by metis_tac[abi_decoder_operand_live_emit] >>
       drule_all malformed_count_compare_cut_mode >>
       disch_then (qspecl_then [`retaint`, `PG`] mp_tac) >> PURE_ASM_REWRITE_TAC [COND_CLAUSES] >>
       disch_then ACCEPT_TAC) >>
    qexistsl_tac [`post`,`H`,`z`] >> simp[] >> rpt gen_tac >>
    irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
    qexistsl_tac [`HG`,`loaded`,`th`] >> simp[]) >>
  `!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
     (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
     anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep` by
    (gen_tac >> strip_tac >> conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!bb. MEM bb _ /\ _ ==> _` (qspec_then `blk` drule_all) >>
         disch_then (fn th =>
           qpat_assum `lookup_block s.vs_current_bb func.fn_blocks = SOME bb`
             (ACCEPT_TAC o REWRITE_RULE [optionTheory.SOME_11] o TRANS (SYM th)))) >>
     `p+32 > L` by decide_tac >>
     qpat_assum `!bb. lookup_block _ _ = SOME bb /\ _ ==> _` (qspec_then `bb` drule_all) >>
     disch_then ACCEPT_TAC) >>
  `hi_off < src_off+32` by decide_tac >>
  `decode_stop G tn func s` by
    (mp_tac (Q.INST [`dst` |-> `output`,`src` |-> `source`,`hi` |-> `ep`,
       `max_len` |-> `n`,`sa` |-> `st`,`sb` |-> `en`,`b` |-> `site`,`cap` |-> `site_sz`]
       abi_decode_bytes_absolute_short_stop) >> asm_rewrite_tac[]) >>
  drule_all malformed_decode_stop_abort_mode >> disch_then (qspecl_then [`retaint`, `PG`] ACCEPT_TAC)
QED

Theorem malformed_bytes_allocated_abort[local]:
  abi_decoder_coherent ce env sf ty tv /\
  type_to_abi_dec_info sf ce ty = DecBytestring n /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) (Var ep)
    (type_to_abi_dec_info sf ce ty) st = ((),en) /\
  fn_has_code st en func /\
  abi_malformed_entry H0 ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) (Var ep) (Var source) (Var output) B L xs p d (type_memory_bytes ce ty) s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
    else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
  ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
    abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) (Var ep) /\
  FLOOKUP G source = SOME (site,site_sz) /\ 0 < site_sz /\ site+site_sz < 2 ** 254 /\
  ~retpc_var func source /\ ~retpc_var func ep /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ p+32 > L ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep) /\
  allocas_from lo s ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_bytes_allocated_abort_mode)
QED

(* HOL notation for the independently closed success and rejection contracts. *)
val finite_inputs = #1 (boolSyntax.dest_imp
  (concl abiDecodeRejectFiniteArrayTheory.malformed_finite_array_first_failure_joint));
val ordinary_success = #1 (boolSyntax.dest_conj (#2 (boolSyntax.dest_conj finite_inputs)));
val scalar_lift = #1 (boolSyntax.dest_conj
  (#1 (boolSyntax.dest_imp (concl malformed_indexed_guard_revert_joint))));

val coherent_reject = ``\ce env sf ty tv.
  !H0 output b_op hi st en func ctx cenv cx es
   dstid live B L xs b d s ceiling bytes G tn lo PG.
    abi_decoder_coherent ce env sf ty tv /\ abi_decode_bytes_widths env ty /\
    compile_abi_decode_to_buf (Var output) b_op MLOAD (Lit 0w) hi
      (type_to_abi_dec_info sf ce ty) st = ((),en) /\
    fn_has_code st en func /\ fn_inst_ids_distinct func /\
    (?av. has_type (vyper_to_abi_type env ty) av) /\
    assignable_type env ty /\ type_memory_size tv < dimword(:256) /\
    abi_size_bound sf ty < dimword(:256) /\
    abi_malformed_entry H0 ctx func cenv cx es st
      (abi_malformed_scratch_sites st en func) dstid live
      (Lit 0w) hi b_op (Var output) B L xs b d (type_memory_bytes ce ty) s /\
    (case type_to_abi_dec_info sf ce ty of DecPrimWord clamp => b+32 <= L | _ => T) /\
    fresh_vars_wrt ceiling s /\ en.cs_next_var <= ceiling.cs_next_var /\
    ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts /\
    bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP b xs
             else TAKE (static_length (vyper_to_abi_type env ty)) (DROP b xs)) /\
    ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
      abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
    (?src ep. b_op = Var src /\ hi = Var ep /\
      ~retpc_var func src /\ ~retpc_var func ep /\
      abi_decode_ptr_window G tn s src (n2w (B+b)) (L-b) /\
      abi_decode_end_operand G tn b_op hi /\
      (?site site_sz. FLOOKUP G src = SOME (site,site_sz) /\ 0 < site_sz /\ site+site_sz < 2 ** 254) /\
      (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
        (((?n. type_to_abi_dec_info sf ce ty = DecBytestring n) /\ b+32 > L ==>
           anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep) /\
         ((?ei stride msz dyn cap. type_to_abi_dec_info sf ce ty =
            DecDynArray ei stride msz dyn cap) /\ b+32 > L ==>
           anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) ep)))) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort u,G',tn'))``;

(* The residual is the passing branch of the checked prefix, with its count
   opened. Keep the original parent inputs, since the prefix does not give an
   execution entry for the finite loop. *)
val prefix_result = #2 (boolSyntax.dest_imp (concl malformed_dynarray_prefix_or_bulk_joint));
val (_, prefix_pass) = boolSyntax.dest_disj prefix_result;
val (prefix_nonbulk, prefix_tail) = boolSyntax.dest_conj prefix_pass;
val (prefix_head, prefix_count) = boolSyntax.dest_conj prefix_tail;
val (count_var, count_body) = boolSyntax.dest_exists prefix_count;
val passed_count = subst [count_var |-> ``n:num``] count_body;
val (_, array_reject_body) = boolSyntax.strip_forall (rhs (concl (DEPTH_CONV BETA_CONV
  ``(^coherent_reject) ce env sf (ArrayT ty (Dynamic cap)) (ArrayTV tv (Dynamic cap))``)));
val (array_reject_input, array_reject_post) = boolSyntax.dest_imp array_reject_body;
val finite_arm = ``!ce env sf ty tv cap ei stride mem_sz elem_dyn n
  H0 output b_op hi st en func ctx cenv cx es
  dstid live B L xs b d s ceiling bytes G tn lo PG.
    ^ordinary_success /\ ^scalar_lift /\ abi_decoder_coherent ce env sf ty tv /\
    (^coherent_reject) ce env sf ty tv /\ ^array_reject_input /\
    type_to_abi_dec_info sf ce (ArrayT ty (Dynamic cap)) =
      DecDynArray ei stride mem_sz elem_dyn cap /\
    (\p. ^prefix_nonbulk /\ ^prefix_head /\ ^passed_count) b ==>
    ^array_reject_post``;
val _ = if null (free_vars finite_arm) andalso null (free_vars ordinary_success)
        then () else raise Fail "Unclosed rejection contract";

fun at_retaint tm = Term.subst
  [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] tm;

val discharge_reject_window =
  qpat_assum `?src ep. _ = Var src /\ _ = Var ep /\ _ /\ _ /\
    abi_decode_ptr_window _ _ _ src _ _ /\ _ /\ _ /\ (!bb. _ ==> _)`
    (qx_choosel_then [`entry_src`,`entry_ep`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`entry_src`,`entry_ep`] >> rpt conj_tac >> first_assum ACCEPT_TAC;

Theorem abi_malformed_allocated_joint_from_finite_arm_mode:
  ^(at_retaint finite_arm) ==> ^(at_retaint ordinary_success) ==>
  !ce env sf ty tv. (^(at_retaint coherent_reject)) ce env sf ty tv
Proof
  disch_then (mk_asm "finite") >> disch_then (mk_asm "valid") >>
  `!ce env sf ty tv. abi_decoder_coherent ce env sf ty tv ==>
     (^(at_retaint coherent_reject)) ce env sf ty tv` suffices_by
   (BETA_TAC >> disch_then (mk_asm "coherent") >>
    rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
    asm "coherent" drule_all >> simp[]) >>
  asm "valid" assume_tac >>
  `^(at_retaint scalar_lift)` by
    (BETA_TAC >> rpt gen_tac >> MATCH_ACCEPT_TAC malformed_guard_abort_joint_mode) >>
  BETA_TAC >>
  MATCH_MP_TAC
    (BETA_RULE (Q.INST [`P` |-> `^(at_retaint coherent_reject)`] calldata_coherent_induction)) >>
  rpt conj_tac >> rpt gen_tac >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS)
  >- (`(?clamp. type_to_abi_dec_info sf ce (BaseT bt) = DecPrimWord clamp) \/
       (?n. type_to_abi_dec_info sf ce (BaseT bt) = DecBytestring n)` by
        (Cases_on `bt` >> simp[type_to_abi_dec_info_def] >>
         rename1 `BytesT bd` >> Cases_on `bd` >> simp[type_to_abi_dec_info_def])
      >- (rename1 `type_to_abi_dec_info sf ce (BaseT bt) = DecPrimWord cl` >>
          `b+32 <= L` by fs[] >>
          qpat_x_assum `?src ep. b_op = Var src /\ _`
            (qx_choosel_then [`source`,`ep`] (map_every strip_assume_tac o CONJUNCTS)) >>
          qpat_x_assum `b_op = Var source` SUBST_ALL_TAC >>
          mp_tac (Q.INST [`ty` |-> `BaseT bt`, `tv` |-> `BaseTV bt`,
                           `clamp` |-> `cl`, `p` |-> `b`]
            malformed_scalar_allocated_abort_mode) >>
          (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
          disch_then ACCEPT_TAC) >>
      rename1 `type_to_abi_dec_info sf ce (BaseT bt) = DecBytestring len` >>
      qpat_x_assum `?src ep. b_op = Var src /\ _`
        (qx_choosel_then [`source`,`ep`] (map_every strip_assume_tac o CONJUNCTS)) >>
      qpat_x_assum `b_op = Var source` SUBST_ALL_TAC >>
      qpat_x_assum `hi = Var ep` SUBST_ALL_TAC >>
      `!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ b+32 > L ==>
        anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep` by
        (rpt strip_tac >>
         qpat_assum `!bb. lookup_block _ _ = SOME bb ==> _`
           (qspec_then `bb` mp_tac) >> simp[]) >>
      mp_tac (Q.INST [`ty` |-> `BaseT bt`, `tv` |-> `BaseTV bt`,
                       `n` |-> `len`, `p` |-> `b`]
        malformed_bytes_allocated_abort_mode) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then ACCEPT_TAC)
  >- (`?clamp. type_to_abi_dec_info sf ce (FlagT nsid) = DecPrimWord clamp` by
        simp[type_to_abi_dec_info_def] >>
      rename1 `type_to_abi_dec_info sf ce (FlagT nsid) = DecPrimWord cl` >>
      `b+32 <= L` by fs[] >>
      qpat_x_assum `?src ep. b_op = Var src /\ _`
        (qx_choosel_then [`source`,`ep`] (map_every strip_assume_tac o CONJUNCTS)) >>
      qpat_x_assum `b_op = Var source` SUBST_ALL_TAC >>
      mp_tac (Q.INST [`ty` |-> `FlagT nsid`, `tv` |-> `FlagTV n`,
                       `clamp` |-> `cl`, `p` |-> `b`]
        malformed_scalar_allocated_abort_mode) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then ACCEPT_TAC)
  >- (namedCases_on `bound` ["n", "cap"]
      >- (qpat_x_assum `bytes = _` SUBST_ALL_TAC >>
          mp_tac (Q.INST [`par` |-> `ArrayT ty (Fixed n)`, `tv` |-> `ArrayTV tv (Fixed n)`]
            malformed_table_first_failure_joint_mode) >>
          rule_assum_tac (SIMP_RULE bool_ss [GSYM CONJ_ASSOC]) >>
          simp_tac bool_ss [GSYM CONJ_ASSOC] >>
          (impl_tac >-
            (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, discharge_reject_window,
             ntac 2 disj2_tac >> qexistsl_tac [`ty`, `n`, `tv`] >>
             simp_tac bool_ss [] >> first_assum ACCEPT_TAC])) >>
          disch_then ACCEPT_TAC) >>
      `?ei stride mem_sz elem_dyn.
        type_to_abi_dec_info sf ce (ArrayT ty (Dynamic cap)) =
          DecDynArray ei stride mem_sz elem_dyn cap` by
        simp[type_to_abi_dec_info_def] >>
      `bytes = DROP b xs` by
        (qpat_assum `bytes = _` SUBST1_TAC >>
         simp[vyperABITheory.vyper_to_abi_type_def, is_dynamic_def]) >>
      `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
        (qhdtm_assum `abi_malformed_entry`
           (ACCEPT_TAC o MATCH_MP abiMalformedEntryPropsTheory.abi_malformed_entry_allocas_below_fmp)) >>
      qpat_assum `?src ep. b_op = Var src /\ _`
        (qx_choosel_then [`src`,`ep`] (map_every assume_tac o CONJUNCTS)) >>
      qpat_assum `?site site_sz. FLOOKUP G src = SOME (site,site_sz) /\ _`
        (qx_choosel_then [`site`,`site_sz`] (map_every assume_tac o CONJUNCTS)) >>
      `FLOOKUP G ep = SOME (site,site_sz) /\ op_taint tn (Var ep) = {}` by
        (qpat_assum `b_op = Var src` (fn src_eq =>
         qpat_assum `hi = Var ep` (fn hi_eq =>
         qpat_assum `FLOOKUP G src = SOME (site,site_sz)` (fn site_eq =>
         qpat_assum `abi_decode_end_operand G tn b_op hi`
           (ACCEPT_TAC o SIMP_RULE (srw_ss())
             [src_eq,hi_eq,site_eq,abi_decode_end_operand_def,op_prov_def]))))) >>
      qhdtm_assum `abi_malformed_entry`
        (map_every assume_tac o CONJUNCTS o REWRITE_RULE [abi_malformed_entry_def]) >>
      qhdtm_assum `abi_malformed_allocated_window`
        (CONJUNCTS_THEN2 (qx_choose_then `sz` strip_assume_tac) strip_assume_tac o
         REWRITE_RULE [abi_malformed_allocated_window_def]) >>
      `lookup_var ep s = SOME (n2w (B+L)) /\
       abi_decoder_operand_live st.cs_next_var (Var src) /\
       abi_decoder_operand_live st.cs_next_var (Var ep)` by
        (qpat_assum `b_op = Var src` (fn src_eq =>
         qpat_assum `hi = Var ep` (fn hi_eq =>
           qpat_assum `EVERY _ [Lit 0w;hi;b_op;Var output]`
             (map_every assume_tac o CONJUNCTS o REWRITE_RULE [src_eq,hi_eq,EVERY_DEF]) >>
           qpat_assum `eval_operand hi s = SOME _`
             (assume_tac o REWRITE_RULE [hi_eq,eval_operand_def]))) >>
         rpt conj_tac >> first_assum ACCEPT_TAC) >>
      `!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\ b+32 > L ==>
        anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) ep` by
        (gen_tac >> strip_tac >>
         qpat_assum `!bb. lookup_block _ _ = SOME bb ==> _` (qspec_then `bb` drule_all) >>
         disch_then (mp_tac o CONJUNCT2) >>
         impl_tac >- (conj_tac >- (qexistsl_tac [`ei`,`stride`,`mem_sz`,`elem_dyn`,`cap`] >>
                                    first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
      mp_tac (Q.INST [`p` |-> `b`, `hi` |-> `ep`]
        (INST_TYPE [alpha |-> ``:256``] malformed_dynarray_prefix_or_bulk_joint_mode)) >>
      BETA_TAC >>
      (impl_tac >-
        (rpt conj_tac >> FIRST
          [first_assum ACCEPT_TAC,
           qpat_assum `type_to_abi_dec_info _ _ (ArrayT _ (Dynamic _)) = _`
            (fn desc => qpat_assum `b_op = Var src` (fn source_eq =>
              qpat_assum `hi = Var ep` (fn end_eq =>
                qpat_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
                 (ACCEPT_TAC o PURE_REWRITE_RULE [desc,source_eq,end_eq])))),
           qpat_assum `bytes = DROP b xs`
            (fn view => qpat_assum `~(vyper_decode_valid_enc _ bytes /\ _)`
              (ACCEPT_TAC o PURE_REWRITE_RULE [view]))])) >>
      disch_then (DISJ_CASES_THEN2 ACCEPT_TAC
        (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
          (qx_choose_then `n` (MAP_EVERY assume_tac o CONJUNCTS))))) >>
      asm "finite" (mp_tac o BETA_RULE o SPEC_ALL) >>
      rule_assum_tac BETA_RULE >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then ACCEPT_TAC)
  >- (qpat_x_assum `bytes = _` SUBST_ALL_TAC >>
      qpat_x_assum `LIST_REL _ tys tvs`
        (strip_assume_tac o SIMP_RULE bool_ss [LIST_REL_CONJ, SF ETA_ss]) >>
      qpat_assum `LIST_REL (\t v. !H0. _) _ _`
        (strip_assume_tac o REWRITE_RULE [EVERY2_EVERY]) >>
      mp_tac (Q.INST [`par` |-> `TupleT tys`, `tv` |-> `TupleTV tvs`]
        malformed_table_first_failure_joint_mode) >>
      rule_assum_tac (SIMP_RULE bool_ss [GSYM CONJ_ASSOC]) >>
      simp_tac bool_ss [GSYM CONJ_ASSOC] >>
      (impl_tac >-
        (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, discharge_reject_window,
         disj1_tac >> qexistsl_tac [`tys`, `tvs`] >>
         simp_tac bool_ss [] >> rpt conj_tac >> first_assum ACCEPT_TAC])) >>
      disch_then ACCEPT_TAC) >>
  qpat_x_assum `bytes = _` SUBST_ALL_TAC >>
  qpat_x_assum `LIST_REL _ (MAP SND args) tvs`
    (strip_assume_tac o SIMP_RULE bool_ss [LIST_REL_CONJ, SF ETA_ss]) >>
  qpat_assum `LIST_REL (\t v. !H0. _) _ _`
    (strip_assume_tac o REWRITE_RULE [EVERY2_EVERY]) >>
  mp_tac (Q.INST [`par` |-> `StructT nsid`, `tv` |-> `StructTV (ZIP (MAP FST (args:(string # type) list),tvs))`]
    malformed_table_first_failure_joint_mode) >>
  rule_assum_tac (SIMP_RULE bool_ss [GSYM CONJ_ASSOC]) >>
  simp_tac bool_ss [GSYM CONJ_ASSOC] >>
  (impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, discharge_reject_window, disj2_tac >> disj1_tac >>
     qexistsl_tac [`nsid`, `args`, `tvs`] >> simp_tac bool_ss [] >>
     rpt conj_tac >> first_assum ACCEPT_TAC])) >>
  disch_then ACCEPT_TAC
QED

Theorem abi_malformed_allocated_joint_from_finite_arm:
  ^finite_arm ==> ^ordinary_success ==>
  !ce env sf ty tv. (^coherent_reject) ce env sf ty tv
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_malformed_allocated_joint_from_finite_arm_mode)
QED

Theorem abi_malformed_allocated_joint_from_success_mode:
  (!H0 ce env sf ty tv v ctx func cenv cx es st en source hi output
    B L xs p d dstid live ceiling s G tn lo PG.
    abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
      st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s /\
    abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz) /\
    abi_decode_end_operand G tn (Var source) hi /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
        d (type_memory_bytes ce ty) s u /\
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G',tn')) /\
      ptr_covers G' tn' output u (type_memory_bytes ce ty) /\
      abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
      (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
         val_in_memory tv v d mem) /\
      (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
         FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
      (!a. ~(d <= a /\ a < d+type_memory_bytes ce ty) /\
           ~abi_malformed_site_range
              (abi_malformed_scratch_sites st en func) s u a 1 ==>
           (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
      alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next) ==>
  (!H0 ce env sf ty tv ctx func cenv cx es st en hi pos output
    B L xs p d dstid live ceiling s G tn lo PG bytes.
    abi_decoder_coherent ce env sf ty tv /\
    abi_decode_bytes_widths env ty /\
    compile_abi_decode_to_buf (Var output) pos MLOAD (Lit 0w) hi
      (type_to_abi_dec_info sf ce ty) st = ((),en) /\
    fn_has_code st en func /\ fn_inst_ids_distinct func /\
    (?av. has_type (vyper_to_abi_type env ty) av) /\
    assignable_type env ty /\ type_memory_size tv < dimword (:256) /\
    abi_size_bound sf ty < dimword (:256) /\
    abi_malformed_entry H0 ctx func cenv cx es st
      (abi_malformed_scratch_sites st en func) dstid live
      (Lit 0w) hi pos (Var output) B L xs p d (type_memory_bytes ce ty) s /\
    (case type_to_abi_dec_info sf ce ty of DecPrimWord clamp => p+32 <= L | _ => T) /\
    fresh_vars_wrt ceiling s /\ en.cs_next_var <= ceiling.cs_next_var /\
    ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts /\
    bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
      else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
    ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
      abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
    (?src ep. pos = Var src /\ hi = Var ep /\
      ~retpc_var func src /\ ~retpc_var func ep /\
      abi_decode_ptr_window G tn s src (n2w (B+p)) (L-p) /\
      abi_decode_end_operand G tn pos hi /\
      (?site site_sz. FLOOKUP G src = SOME (site,site_sz) /\ 0 < site_sz /\ site+site_sz < 2 ** 254) /\
      (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
        (((?n. type_to_abi_dec_info sf ce ty = DecBytestring n) /\ p+32 > L ==>
           anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep) /\
         ((?ei stride msz dyn cap. type_to_abi_dec_info sf ce ty =
            DecDynArray ei stride msz dyn cap) /\ p+32 > L ==>
           anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) ep)))) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort u,G',tn')))
Proof
  mp_tac abi_malformed_allocated_joint_from_finite_arm_mode >>
  (impl_tac >-
    (BETA_TAC >> rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     mp_tac (BETA_RULE (Q.INST [`maxn` |-> `cap`, `di` |-> `ei`, `memsz` |-> `mem_sz`,
       `dyn` |-> `elem_dyn`, `pos` |-> `b_op`, `p` |-> `b`]
       abiDecodeRejectFiniteArrayTheory.malformed_finite_array_first_failure_joint_mode)) >>
     rule_assum_tac (SIMP_RULE bool_ss [GSYM CONJ_ASSOC]) >>
     simp_tac bool_ss [GSYM CONJ_ASSOC] >>
     (impl_tac >-
       (rpt conj_tac >> FIRST
         [first_assum ACCEPT_TAC,
          discharge_reject_window,
          MATCH_ACCEPT_TAC malformed_guard_abort_joint_mode,
          qpat_assum `type_to_abi_dec_info _ _ (ArrayT _ (Dynamic _)) = _`
            (fn desc => qpat_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
              (ACCEPT_TAC o PURE_REWRITE_RULE [desc])),
          qpat_assum `bytes = _`
            (fn th => let val view = SIMP_RULE (srw_ss())
                [vyperABITheory.vyper_to_abi_type_def, is_dynamic_def] th
              in qpat_assum `~vyper_decode_valid_enc _ bytes \/ _`
                (ACCEPT_TAC o PURE_REWRITE_RULE [view]) end)])) >>
     disch_then ACCEPT_TAC)) >>
  disch_then (mk_asm "induct") >> disch_tac >>
  asm "induct" (mp_tac o BETA_RULE) >>
  (impl_tac >-
    (rule_assum_tac (PURE_REWRITE_RULE [GSYM CONJ_ASSOC]) >>
     PURE_REWRITE_TAC [GSYM CONJ_ASSOC] >> first_assum ACCEPT_TAC)) >>
  disch_then (mk_asm "reject") >> rpt gen_tac >> disch_tac >>
  asm "reject" (qspecl_then [`ce`,`env`,`sf`,`ty`,`tv`] mp_tac) >>
  disch_then (fn th => first_assum (ACCEPT_TAC o MATCH_MP (SPEC_ALL th)))
QED

Theorem abi_malformed_allocated_joint_from_success:
  (!H0 ce env sf ty tv v ctx func cenv cx es st en source hi output
    B L xs p d dstid live ceiling s G tn lo PG.
    abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
      st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s /\
    abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz) /\
    abi_decode_end_operand G tn (Var source) hi /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
        d (type_memory_bytes ce ty) s u /\
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G',tn')) /\
      ptr_covers G' tn' output u (type_memory_bytes ce ty) /\
      abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
      (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
         val_in_memory tv v d mem) /\
      (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
         FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
      (!a. ~(d <= a /\ a < d+type_memory_bytes ce ty) /\
           ~abi_malformed_site_range
              (abi_malformed_scratch_sites st en func) s u a 1 ==>
           (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
      alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next) ==>
  (!H0 ce env sf ty tv ctx func cenv cx es st en hi pos output
    B L xs p d dstid live ceiling s G tn lo PG bytes.
    abi_decoder_coherent ce env sf ty tv /\
    abi_decode_bytes_widths env ty /\
    compile_abi_decode_to_buf (Var output) pos MLOAD (Lit 0w) hi
      (type_to_abi_dec_info sf ce ty) st = ((),en) /\
    fn_has_code st en func /\ fn_inst_ids_distinct func /\
    (?av. has_type (vyper_to_abi_type env ty) av) /\
    assignable_type env ty /\ type_memory_size tv < dimword (:256) /\
    abi_size_bound sf ty < dimword (:256) /\
    abi_malformed_entry H0 ctx func cenv cx es st
      (abi_malformed_scratch_sites st en func) dstid live
      (Lit 0w) hi pos (Var output) B L xs p d (type_memory_bytes ce ty) s /\
    (case type_to_abi_dec_info sf ce ty of DecPrimWord clamp => p+32 <= L | _ => T) /\
    fresh_vars_wrt ceiling s /\ en.cs_next_var <= ceiling.cs_next_var /\
    ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
    s.vs_inst_idx = LENGTH st.cs_current_insts /\
    bytes = (if is_dynamic (vyper_to_abi_type env ty) then DROP p xs
      else TAKE (static_length (vyper_to_abi_type env ty)) (DROP p xs)) /\
    ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
      abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes)) /\
    (?src ep. pos = Var src /\ hi = Var ep /\
      ~retpc_var func src /\ ~retpc_var func ep /\
      abi_decode_ptr_window G tn s src (n2w (B+p)) (L-p) /\
      abi_decode_end_operand G tn pos hi /\
      (?site site_sz. FLOOKUP G src = SOME (site,site_sz) /\ 0 < site_sz /\ site+site_sz < 2 ** 254) /\
      (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
        (((?n. type_to_abi_dec_info sf ce ty = DecBytestring n) /\ p+32 > L ==>
           anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep) /\
         ((?ei stride msz dyn cap. type_to_abi_dec_info sf ce ty =
            DecDynArray ei stride msz dyn cap) /\ p+32 > L ==>
           anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) ep)))) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Abort Revert_abort u,G',tn')))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_malformed_allocated_joint_from_success_mode)
QED
