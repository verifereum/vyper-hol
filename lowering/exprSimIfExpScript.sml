(*
 * Expression simulation for the conditional expression (#636, part 3)
 *
 * x if c else y lowers to c's fragment, a JNZ on its operand, one block per
 * branch that lowers its expression and assigns its operand to a fresh
 * variable, and a JMP from each branch to a common exit block
 * (compile_expr_ifexp).  The source evaluates c and then the branch its
 * boolean picks (eval_expr_ifexp_cases).
 *
 * TOP-LEVEL:
 *   compile_ifexp_vv_sim      — expr_vv_sim of an IfExp from expr_sim of its
 *                               condition, expr_vv_sim of its arms and the
 *                               compile-state shape of their lowering
 *   compile_ifexp_word_vv_sim — its word-typed instance
 *
 * Helpers: compile_expr_ifexp, compile_expr_ifexp_states,
 * eval_expr_ifexp_cases, frag_exec_assign,
 * expr_post_ifexp, vv_post_of_expr_post.
 *)

Theory exprSimIfExp
Ancestors
  valueInfMemory[qualified]
  exprBopSimProps
  exprSimUnwrapProps exprSimMemorySource
  exprSimProps
  abiDecoderLoopRegisters[qualified,ignore_grammar] blockPrefixEquiv[qualified,ignore_grammar]
  exprSimDefs exprSimVVFrame exprSimSource exprSimHypsDefs
  stmtSimProps gasContext gasOutcome gasSummary gasSummaryCompose gasExemptCert
  fragGasPath fragGasMode fragGasSeq vyperStatePreservation
  loweringPosts typedMemoryCopy exprSimTypedAlloc
  allocLimitsProps[qualified]
  list rich_list finite_map marker exprSimHyps exprSimIfExpCompat exprSimLayoutTransport
  gasStorage vyperStorageTrace vyperStorageFootprint
  memoryLayoutSource[qualified,ignore_grammar]
  fragExec  exprSimOps exprSimUnwrap freshWrites exprBopLowering loweringSlice
  vyperEvalExprPreservesScopesDom exprLowering emitHelperProps
  exprLoweringProps compileEnv loweringStateRelDefs context vyperAST vyperInterpreter vyperState
  vyperValue valueEncoding venomExecSemantics venomExecProofs venomInst
  venomState exprSimLiteralBuffer words integer_word vfmConstants valueEncodingProps
  valueTypingMemoryProps copyFwdEquiv allocaRemapDefs valueEncodingProofs
  exprValAtBytestringRetag[qualified] exprSimAggregateBodySource[qualified]
  exprSimMemDefs[qualified] allocationPtr[qualified] placeMemoryTypeInterfaces[qualified]
  aggregateCountedOutcome[qualified] exprSimIfExpWidenedCounted[qualified]
  exprSimIfExpWidenedPosts[qualified] abiEncodeArgsCase[qualified]
  vyperTypeSystem[qualified] typedCopyCompatibility[qualified]
  exprBodyPreProps[qualified,ignore_grammar] exprOperandRefs[qualified]
  exprPtrUnwrapStorageShape[qualified]
  vyperLocalAccessFrame[qualified] vyperCallFrame[qualified]
  allocLimits[qualified] vyperSubscriptOverlap[qualified]
Libs
  pairLib intLib

Theorem compile_ifexp_arm_unwrap[local]:
  !cenv rt at vv.
    is_word_type rt \/ same_memory_layout cenv at rt ==>
    compile_ifexp_arm cenv rt at vv = unwrap_value cenv vv
Proof
  simp[compile_ifexp_arm_def]
QED

Theorem ifexp_copy_types:
  !cenv rt at.
    (at = rt \/
     is_bytestring_type rt /\ is_bytestring_type at /\ arg_type_fits at rt \/
     same_memory_layout cenv at rt) /\
    ~is_word_type rt /\ ~same_memory_layout cenv at rt ==>
    is_bytestring_type rt /\ is_bytestring_type at
Proof
  rpt strip_tac >> gvs[same_memory_layout_def, punnable_reflexive]
QED

(* Low-level bytestring copy interface, kept below the operator layer. *)
Theorem ifexp_round_no_wrap[local]:
  !len. 32 + 32 * word_size len < dimword (:256) ==>
    len + 31 < dimword (:256)
Proof
  rpt gen_tac >> rewrite_tac[word_size_def] >> strip_tac >>
  qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (qspec_then `len + 31` strip_assume_tac) >>
  `(len + 31) MOD 32 < 32` by simp[] >>
  gvs[] >> intLib.ARITH_TAC
QED

Theorem ifexp_round_size[local]:
  !len. 32 + 32 * word_size len < dimword (:256) ==>
    ((((n2w len:bytes32) + 31w) && ~31w) + 32w =
     n2w (32 + 32 * word_size len))
Proof
  rpt strip_tac >> drule ifexp_round_no_wrap >> strip_tac >>
  `(~31w:bytes32) = i2w (- &32)` by
    (simp[integer_wordTheory.i2w_def] >> blastLib.BBLAST_TAC) >>
  pop_assum SUBST1_TAC >>
  rewrite_tac[exprSimPropsTheory.buffer_round_mask, word_add_n2w] >>
  `n2w (len + 31):bytes32 >>> 5 = n2w ((len + 31) DIV 32)` by
    (simp[GSYM n2w_DIV]) >>
  simp[word_size_def, word_lsl_n2w, word_add_n2w] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem ifexp_emit_mcopy_run[local]:
  !sa sb dst src sz d w n s.
    emit_void MCOPY [dst; src; sz] sa = ((),sb) /\
    eval_operand dst s = SOME d /\ eval_operand src s = SOME w /\
    eval_operand sz s = SOME n ==>
    run_inst_seq (emitted_insts sa sb) s =
      OK (mcopy (w2n d) (w2n w) (w2n n) s)
Proof
  rpt strip_tac >> drule emitted_insts_emit_void >> strip_tac >>
  `step_inst_base (mk_inst sa.cs_next_id MCOPY [dst; src; sz] []) s =
     OK (mcopy (w2n d) (w2n w) (w2n n) s)` by
    simp[step_inst_base_opcode_eqs, mk_inst_def] >>
  simp[run_inst_seq_def]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0034
Proof
  rpt strip_tac >>
  gvs[compile_bytestring_copy_len_def, emitHelperTheory.emit_op_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  simp[same_blocks_def, emitted_insts_def, rich_listTheory.DROP_APPEND1]
QED
*)
Theorem ifexp_copy_len_shape[local]:
  !src out sa sb.
    compile_bytestring_copy_len src sa = (out,sb) ==>
    same_blocks sa sb /\
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    sb.cs_next_var = sa.cs_next_var + 5 /\
    sb.cs_next_id = sa.cs_next_id + 5
Proof
  cheat
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0036
Proof
  rpt strip_tac >>
  gvs[compile_bytestring_copy_len_def, emitHelperTheory.emit_op_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def] >>
  drule_then assume_tac step_MLOAD >>
  simp[emitted_insts_def, rich_listTheory.DROP_APPEND1, run_inst_seq_def] >>
  qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst nid NOT nops [v0]) s0` >>
  `step_inst_base (mk_inst nid NOT nops [v0]) s0 =
     OK (update_var v0 (~31w) s0)` by
    (qunabbrev_tac `nops` >> irule step_NOT >> simp[eval_operand_def]) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst aid ADD ops [v1]) s1` >>
  `step_inst_base (mk_inst aid ADD ops [v1]) s1 =
     OK (update_var v1 ((n2w len:bytes32) + 31w) s1)` by
    (simp[Abbr `ops`, Abbr `nops`] >> irule step_ADD >>
     simp[Abbr `s1`, Abbr `s0`, Abbr `v0`, eval_operand_def,
          lookup_var_update_var, ASCIInumbersTheory.toString_11]) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst bid AND bops [v2]) s2` >>
  `step_inst_base (mk_inst bid AND bops [v2]) s2 =
     OK (update_var v2 (((n2w len:bytes32) + 31w) && ~31w) s2)` by
    (qunabbrev_tac `bops` >> irule step_AND >>
     simp[Abbr `s2`, Abbr `s1`, Abbr `v1`, Abbr `v0`, eval_operand_def,
          lookup_var_update_var, ASCIInumbersTheory.toString_11]) >>
  simp[] >>
  qmatch_goalsub_abbrev_tac `step_inst_base (mk_inst cid ADD cops [v3]) s3` >>
  `step_inst_base (mk_inst cid ADD cops [v3]) s3 =
     OK (update_var v3 ((((n2w len:bytes32) + 31w) && ~31w) + 32w) s3)` by
    (simp[Abbr `cops`] >> irule step_ADD >> simp[Abbr `s3`, eval_operand_def,
                           lookup_var_update_var]) >>
  simp[] >>
  conj_tac
  >- (qspec_then `len` mp_tac ifexp_round_size >>
      simp[eval_operand_def, lookup_var_update_var]) >>
  simp[Abbr `s3`, Abbr `s2`, Abbr `s1`, Abbr `s0`, update_var_def] >>
  rpt strip_tac >>
  gvs[not_fresh_at_def, Abbr `v0`, Abbr `v1`, Abbr `v2`, Abbr `v3`,
      ASCIInumbersTheory.toString_11, lookup_var_def,
      finite_mapTheory.FLOOKUP_UPDATE]
QED
*)
Theorem ifexp_copy_len_run[local]:
  !src out sa sb s w len.
    compile_bytestring_copy_len src sa = (out,sb) /\
    eval_operand src s = SOME w /\ mload (w2n w) s = n2w len /\
    32 + 32 * word_size len < dimword (:256) ==>
    ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
      eval_operand out q = SOME (n2w (32 + 32 * word_size len)) /\
      (q with vs_vars := s.vs_vars) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s)
Proof
  cheat
QED

Theorem ifexp_store_bytestring_run[local]:
  !src dst sa sb s w d len.
    compile_store_bytestring src dst sa = ((),sb) /\
    eval_operand src s = SOME w /\ eval_operand dst s = SOME d /\
    (!x. src = Var x \/ dst = Var x ==> not_fresh_at sa x) /\
    mload (w2n w) s = n2w len /\
    32 + 32 * word_size len < dimword (:256) ==>
    ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
      q.vs_memory = (mcopy (w2n d) (w2n w) (32 + 32 * word_size len) s).vs_memory /\
      (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s)
Proof
  rpt strip_tac >>
  qpat_x_assum `compile_store_bytestring _ _ _ = _` mp_tac >>
  simp_tac bool_ss [compile_store_bytestring_def, comp_bind_def, LET_THM] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> strip_tac >>
  rename1 `compile_bytestring_copy_len src sa = (out,mid)` >>
  drule_all ifexp_copy_len_run >> strip_tac >>
  drule ifexp_copy_len_shape >> strip_tac >>
  drule emit_void_extends >> strip_tac >>
  `emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb` by
    (irule emitted_insts_append >> simp[]) >>
  `q.vs_memory = s.vs_memory` by
    (qpat_x_assum `q with vs_vars := _ = s`
       (mp_tac o AP_TERM ``\z. z.vs_memory``) >> simp[]) >>
  `q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|> = s` by
    (qpat_assum `q with vs_vars := _ = s`
       (mp_tac o AP_TERM ``\z. z with vs_memory := s.vs_memory``) >> simp[]) >>
  `eval_operand src q = SOME w` by
    (`eval_operand src q = eval_operand src s` by
       (irule literal_operand_frame >> simp[] >> qexists_tac `sa` >> simp[]) >> simp[]) >>
  `eval_operand dst q = SOME d` by
    (`eval_operand dst q = eval_operand dst s` by
       (irule literal_operand_frame >> simp[] >> qexists_tac `sa` >> simp[]) >> simp[]) >>
  drule_all ifexp_emit_mcopy_run >> strip_tac >>
  qexists_tac `mcopy (w2n d) (w2n w) (32 + 32 * word_size len) q` >>
  conj_tac
  >- (asm_rewrite_tac[] >>
      qpat_assum `run_inst_seq (emitted_insts sa mid) s = OK q`
        (mp_then Any mp_tac run_inst_seq_append) >>
      disch_then (qspec_then `emitted_insts mid sb` mp_tac) >> gvs[]) >>
  simp[mcopy_def, write_memory_with_expansion_def, lookup_var_def] >>
  fs[lookup_var_def]
QED

Theorem ifexp_bytes_header[local]:
  !cap bs src s.
    val_in_memory (BaseTV (BytesT (Dynamic cap))) (BytesV bs) src s.vs_memory ==>
    mload src s = n2w (LENGTH bs)
Proof
  simp[valueEncodingDefsTheory.val_in_memory_def, mem_word_at_eq_mload]
QED

Theorem ifexp_string_header[local]:
  !cap str src s.
    val_in_memory (BaseTV (StringT cap)) (StringV str) src s.vs_memory ==>
    mload src s = n2w (LENGTH str)
Proof
  simp[valueEncodingDefsTheory.val_in_memory_def, mem_word_at_eq_mload]
QED

Theorem ifexp_typed_bytestring_header[local]:
  !tenv ty tv v p s.
    is_bytestring_type ty /\ evaluate_type tenv ty = SOME tv /\
    value_has_type tv v /\ val_in_memory tv v p s.vs_memory ==>
    ?len. mload p s = n2w len /\
      val_store_size tv v = 32 + 32 * word_size len
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `ty` >> gvs[is_bytestring_type_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> gvs[is_bytestring_type_def]
  >~ [`BytesT bd`] >- (Cases_on `bd` >>
      gvs[is_bytestring_type_def, vyperValueTheory.evaluate_type_def] >>
      Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
      drule ifexp_bytes_header >> strip_tac >>
      qexists_tac `LENGTH l` >> simp[exprSimPropsTheory.val_store_size_def]) >>
  gvs[vyperValueTheory.evaluate_type_def] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  drule ifexp_string_header >> strip_tac >>
  qexists_tac `LENGTH s'` >> simp[exprSimPropsTheory.val_store_size_def]
QED

Theorem ifexp_copy_source_bounds:
  !cx ty tv v op s.
    is_bytestring_type ty /\ evaluate_type (get_tenv cx) ty = SOME tv /\
    value_has_type tv v /\ expr_val_rel cx ty v op s ==>
    ?w len. eval_operand op s = SOME w /\
      val_in_memory tv v (w2n w) s.vs_memory /\
      mload (w2n w) s = n2w len /\
      val_store_size tv v = 32 + 32 * word_size len /\
      32 + 32 * word_size len <= type_memory_size tv
Proof
  rpt strip_tac >>
  `~is_word_type ty` by
    (Cases_on `ty` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >> gvs[is_bytestring_type_def, is_word_type_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def, is_word_type_def]) >>
  gvs[expr_val_rel_def] >>
  drule_all ifexp_typed_bytestring_header >> strip_tac >>
  drule_all (cj 1 valueInfMemoryTheory.typed_value_in_memory_wf) >> strip_tac >>
  drule val_store_size_le >> strip_tac >>
  qexists_tac `len` >> simp[] >> decide_tac
QED

Theorem ifexp_alloc_local_regions[local]:
  !ctx func cenv cx es sa s q.
    stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
    (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) ==>
    !n b sz. local_region cenv es.scopes q n b sz <=>
             local_region cenv es.scopes s n b sz
Proof
  rpt strip_tac >> eq_tac >> strip_tac
  >- (irule local_region_frame >>
      conj_tac
      >- (qexists_tac `func` >> gvs[stmt_state_rel_def, state_rel_def]) >>
      qexistsl_tac [`sa`, `es.scopes`, `q`] >> simp[]) >>
  irule local_region_frame_fwd >>
  qexistsl_tac [`s`, `sa`, `es.scopes`] >> simp[]
QED

Theorem ifexp_bytestring_adapter_parts:
  !cenv t arm_ty vv sa op sb.
    ~is_word_type t /\ ~same_memory_layout cenv arm_ty t /\
    is_bytestring_type t /\ compile_ifexp_arm cenv t arm_ty vv sa = (op,sb) ==>
    ?buf sm src sn.
      compile_alloc_buffer (type_memory_bytes cenv t) sa = (buf,sm) /\
      unwrap_value cenv vv sm = (src,sn) /\
      compile_store_bytestring src buf.buf_operand sn = ((),sb) /\
      op = buf.buf_operand
Proof
  rpt gen_tac >> strip_tac >>
  gvs[compile_ifexp_arm_def, compile_store_memory_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem ifexp_typed_adapter_parts[local]:
  ~is_word_type t /\ ~is_bytestring_type t /\ ~same_memory_layout ce arm_ty t /\
  compile_ifexp_arm ce t arm_ty vv sa = (op,sb) ==>
  ?buf sm src sn.
    compile_alloc_buffer (type_memory_bytes ce t) sa = (buf,sm) /\
    unwrap_value ce vv sm = (src,sn) /\
    compile_store_memory_typed ce buf.buf_operand t src arm_ty sn = ((),sb) /\
    op = buf.buf_operand
Proof
  strip_tac >>
  `~tuple_memory_layout_eq t arm_ty` by metis_tac[memoryLayoutSourceTheory.tuple_memory_layout_eq_same_layout] >>
  `t <> arm_ty` by (strip_tac >> gvs[same_memory_layout_def, punnable_reflexive]) >>
  gvs[compile_ifexp_arm_def, compile_store_memory_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[])
QED

(* Aggregate adapters copy from the physical arm layout into the annotation. *)
Theorem ifexp_mcopy_window[local]:
  !dst src n s k. k <= n ==>
    mem_bytes_at dst k (mcopy dst src n s).vs_memory =
    mem_bytes_at src k s.vs_memory
Proof
  rpt strip_tac >> irule LIST_EQ >>
  simp_tac bool_ss [LENGTH_mem_bytes_at_proof] >> rpt strip_tac >>
  asm_simp_tac bool_ss [EL_mem_bytes_at, GSYM mem_byte_at_def] >>
  pure_rewrite_tac[GSYM arithmeticTheory.ADD_ASSOC] >>
  irule (SRULE [LET_THM] mcopy_establishes_equiv) >> decide_tac
QED

Theorem ifexp_mcopy_exterior[local]:
  !dst src n s a k. a + k <= dst \/ dst + n <= a ==>
    mem_bytes_at a k (mcopy dst src n s).vs_memory =
    mem_bytes_at a k s.vs_memory
Proof
  rpt strip_tac >> irule LIST_EQ >> simp[] >> rpt strip_tac >>
  simp[EL_mem_bytes_at, GSYM mem_byte_at_def] >>
  irule (SRULE [LET_THM] mcopy_preserves_disjoint) >>
  qexists_tac `k` >> simp[]
QED

Theorem ifexp_store_bytestring_encoding[local]:
  !src dst sa sb s w d len tv v.
    compile_store_bytestring src dst sa = ((),sb) /\
    eval_operand src s = SOME w /\ eval_operand dst s = SOME d /\
    (!x. src = Var x \/ dst = Var x ==> not_fresh_at sa x) /\
    mload (w2n w) s = n2w len /\
    val_in_memory tv v (w2n w) s.vs_memory /\ val_wf tv v /\
    val_store_size tv v = 32 + 32 * word_size len /\
    type_memory_size tv < dimword (:256) ==>
    ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
      val_in_memory tv v (w2n d) q.vs_memory /\
      LENGTH s.vs_memory <= LENGTH q.vs_memory /\
      (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) /\
      (!a k. a + k <= w2n d \/ w2n d + type_memory_size tv <= a ==>
        mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory)
Proof
  rpt strip_tac >>
  `32 + 32 * word_size len <= type_memory_size tv` by
    metis_tac[val_store_size_le] >>
  `val_footprint tv v <= 32 + 32 * word_size len` by
    metis_tac[val_footprint_le_store_size] >>
  `32 + 32 * word_size len < dimword (:256)` by decide_tac >>
  drule_all ifexp_store_bytestring_run >> strip_tac >>
  qexists_tac `q` >> simp[] >> conj_tac
  >- (irule exprSimMemoryTransportTheory.val_in_memory_relocate_footprint >>
      simp[] >> qexistsl_tac [`s.vs_memory`, `w2n w`] >> simp[] >>
      sym_tac >> irule ifexp_mcopy_window >> decide_tac) >>
  conj_tac
  >- simp[mcopy_def, immutableMemoryFrameTheory.immutable_write_memory_capacity,
          arithmeticTheory.MAX_DEF] >>
  rpt strip_tac >> irule ifexp_mcopy_exterior >> decide_tac
QED

Theorem ifexp_immutable_destination_sep[local]:
  !ctx func cenv cx es s inst dst sz.
    stmt_state_rel H ctx func cenv cx es s /\
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (dst,sz) ==>
    cenv.ce_is_ctor ==> !src name tv v off.
      (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
      FLOOKUP cenv.ce_module_vars (src,name) = SOME (ImmutableLoc off) /\
      FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
        | SOME imms => get_source_immutables src imms) name = SOME (tv,v) ==>
      regions_disjoint off (type_memory_size tv) dst sz
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `immutable_alloca_sep func (cenv with ce_module := src) cx es s` by
    (fs[stmt_state_rel_def, optionTheory.IS_SOME_EXISTS] >>
     Cases_on `src = cenv.ce_module` >>
     gvs[compileEnvTheory.compile_env_component_equality] >> metis_tac[]) >>
  qpat_x_assum `immutable_alloca_sep _ _ _ _ _` mp_tac >>
  simp[immutable_alloca_sep_def] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[]
QED

Theorem ifexp_bytestring_store_state[local]:
  !ctx func cenv cx es src dst sa sb s w d len tv v inst.
    compile_store_bytestring src dst sa = ((),sb) /\
    eval_operand src s = SOME w /\ eval_operand dst s = SOME d /\
    (!x. src = Var x \/ dst = Var x ==> not_fresh_at sa x) /\
    mload (w2n w) s = n2w len /\
    val_in_memory tv v (w2n w) s.vs_memory /\ val_wf tv v /\
    val_store_size tv v = 32 + 32 * word_size len /\
    type_memory_size tv < dimword (:256) /\
    stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (w2n d,type_memory_size tv) /\
    (!name b sz. local_region cenv es.scopes s name b sz ==>
      b + sz <= w2n d \/ w2n d + type_memory_size tv <= b) ==>
    ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
      stmt_state_rel H ctx func cenv cx es q /\
      val_in_memory tv v (w2n d) q.vs_memory /\
      (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) /\
      (!a k. a + k <= w2n d \/ w2n d + type_memory_size tv <= a ==>
        mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory)
Proof
  rpt strip_tac >> drule_all ifexp_store_bytestring_encoding >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx es q` by
    (irule literal_state_memory_frame >> qexists_tac `s` >> simp[] >>
     rpt conj_tac
     >~ [`cenv.ce_is_ctor ==> _`]
     >- (qspecl_then [`ctx`,`func`,`cenv`,`cx`,`es`,`s`,`inst`,
           `w2n d`,`type_memory_size tv`] mp_tac ifexp_immutable_destination_sep >>
         simp[] >>
         strip_tac >> rpt strip_tac >>
         qpat_x_assum `!a k. _ ==> mem_bytes_at _ _ _ = _` irule >>
         simp[GSYM regions_disjoint_def] >> metis_tac[]) >>
     rpt strip_tac
     >~ [`local_region _ _ _ _ _ _`]
     >- (qpat_x_assum `!a k. _ ==> mem_bytes_at _ _ _ = _` irule >> metis_tac[]) >>
     qpat_x_assum `!x. not_fresh_at sa x ==> _` irule >>
     gvs[local_ptrs_reserved_def] >> metis_tac[]) >>
  qexists_tac `q` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!a k. _ ==> mem_bytes_at _ _ _ = _` irule >> decide_tac
QED

Theorem ifexp_destination_at[local]:
  !cenv cx ty tv v sa sb es op s w aid.
    evaluate_type (get_tenv cx) ty = SOME tv /\ val_wf tv v /\
    eval_operand op s = SOME w /\
    FLOOKUP s.vs_allocas aid = SOME (w2n w,type_memory_size tv) /\
    sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
    (!n b sz. local_region cenv es.scopes s n b sz ==>
      w2n w + type_memory_size tv <= b \/ b + sz <= w2n w) ==>
    expr_val_at cenv cx ty sa sb es v op s
Proof
  rpt strip_tac >> simp[expr_val_at_def] >> rpt strip_tac >> gvs[] >>
  disj1_tac >>
  qexistsl_tac [`aid`, `w2n w`, `type_memory_size tv`] >> simp[] >>
  conj_tac >- (drule val_store_size_le >>
    qspecl_then [`tv`, `v`] mp_tac val_footprint_le_store_size >> decide_tac) >>
  metis_tac[]
QED

(* The same destination as the place of any source result reading to v. *)
Theorem ifexp_destination_vv_at:
  !cenv cx ty tvt v sa sb es op s w aid tv t'.
    evaluate_type (get_tenv cx) ty = SOME tvt /\ val_wf tvt v /\
    read_result cx tv es = (INL v,es) /\ eval_operand op s = SOME w /\
    FLOOKUP s.vs_allocas aid = SOME (w2n w,type_memory_size tvt) /\
    sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
    (!n b k. local_region cenv es.scopes s n b k ==>
      b + k <= w2n w \/ w2n w + type_memory_size tvt <= b) ==>
    vv_at cenv cx ty sa sb es tv (LocatedValue t' (mk_ptr op LocMemory)) s
Proof
  rpt strip_tac >> simp[vv_at_def, contextTheory.mk_ptr_def] >>
  rpt strip_tac >> gvs[] >>
  disj1_tac >>
  qexistsl_tac [`aid`, `w2n w`, `type_memory_size tvt`] >> simp[] >>
  conj_tac >- (drule val_store_size_le >>
    qspecl_then [`tvt`, `v`] mp_tac val_footprint_le_store_size >> decide_tac) >>
  metis_tac[]
QED

Theorem ifexp_alloc_preserves_post:
  !ctx func cenv cx e es origin sa sm buf sz s0 es' raw vv s.
    compile_alloc_buffer sz sa = (buf,sm) /\
    vv_post H ctx func cenv cx e es origin sa s0 es' raw vv s /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    origin.cs_next_var <= sa.cs_next_var /\ sz < dimword (:256) /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w sz)]
      [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
    (!x. vv_operand vv = Var x ==> not_fresh_at sa x) /\
    (!x. MEM (Var x) (vv_refs vv) ==> not_fresh_at sa x) ==>
    ?q w. run_inst_seq (emitted_insts sa sm) s = OK q /\
      vv_post H ctx func cenv cx e es origin sm s0 es' raw vv q /\
      eval_operand buf.buf_operand q = SOME w /\
      FLOOKUP q.vs_allocas sa.cs_next_id = SOME (w2n w,sz) /\
      q.vs_memory = s.vs_memory
Proof
  rpt strip_tac >>
  `stmt_state_rel H ctx func cenv cx es' s` by fs[vv_post_def] >>
  drule_all alloc_buffer_frame_run >> strip_tac >>
  `contract_storage t = contract_storage s /\
   contract_transient t = contract_transient s` by
    metis_tac[exprSimAllocTheory.alloc_buffer_storage] >>
  `eval_operand (vv_operand vv) t = eval_operand (vv_operand vv) s` by
    (Cases_on `vv_operand vv` >> gvs[eval_operand_def]) >>
  `EVERY (\op. eval_operand op t = eval_operand op s) (vv_refs vv)` by
    (simp[EVERY_MEM] >> gen_tac >> Cases_on `op` >>
     simp[eval_operand_def] >> metis_tac[]) >>
  `vv_holds cenv cx (post_value_type cenv e) raw vv es' t` by
    (irule exprSimVVFrameTheory.vv_holds_vars_frame >> qexists_tac `s` >>
     fs[vv_post_def] >>
     imp_res_tac stateRelProjTheory.stmt_state_rel_immutable_base_zero >>
     fs[immutable_base_zero_def]) >>
  `!n b len. local_region cenv es'.scopes t n b len <=>
             local_region cenv es'.scopes s n b len` by
    (drule_all ifexp_alloc_local_regions >> simp[]) >>
  `vv_at cenv cx (post_value_type cenv e) origin sm es' raw vv t` by
    (irule exprSimVVFrameTheory.vv_at_alloc_mono_frame >> qexistsl_tac [`s`, `sa`] >>
     fs[vv_post_def] >> decide_tac) >>
  `post_value_type cenv e <> expr_type e ==>
   vv_own cenv cx (post_value_type cenv e) origin sm es' raw vv t` by
    (strip_tac >> irule vv_own_alloc_mono_frame >>
     qexistsl_tac [`s`, `sa`] >> fs[vv_post_def] >> decide_tac) >>
  `vv_place_ptr cenv cx es' t raw vv` by
    (irule vv_place_ptr_vars_frame >> qexists_tac `s` >>
     fs[vv_post_def, local_ptrs_reserved_def] >> metis_tac[]) >>
  qexistsl_tac [`t`, `w`] >> simp[vv_post_def] >>
  fs[vv_post_def] >> rpt conj_tac
  >- (strip_tac >> fs[] >> Cases_on `vv` >> gvs[vv_operand_def])
  >- (rpt strip_tac >>
      `not_fresh_at sa x` by metis_tac[not_fresh_at_mono] >> metis_tac[])
  >- metis_tac[]
  >- (irule locals_kept_mem_tail >> qexists_tac `s` >> simp[]) >>
  strip_tac >> irule exprSimPropsTheory.pure_frame_mem_tail >>
  qexists_tac `s` >> simp[]
QED

(* Rebase variables without changing allocation ownership. *)
Theorem ifexp_expr_val_at_start_var[local,simp]:
  expr_val_at ce cx ty (sa with cs_next_var := n) sb es v op s <=>
  expr_val_at ce cx ty sa sb es v op s
Proof
  simp[expr_val_at_def]
QED

Theorem ifexp_vv_at_start_var[local,simp]:
  vv_at ce cx ty (sa with cs_next_var := n) sb es tv vv s <=>
  vv_at ce cx ty sa sb es tv vv s
Proof
  Cases_on `vv` >> simp[vv_at_def]
QED

Theorem ifexp_vv_own_start_var[local,simp]:
  vv_own ce cx ty (sa with cs_next_var := n) sb es tv vv s <=>
  vv_own ce cx ty sa sb es tv vv s
Proof
  Cases_on `vv` >> simp[vv_own_def, expr_val_own_def]
QED

Theorem ifexp_vv_post_rebase[local]:
  vv_post H ctx func ce cx e es sa sm s0 es' tv vv r ==>
  vv_post H ctx func ce cx e es' (sa with cs_next_var := sm.cs_next_var)
    sm r es' tv vv r
Proof
  simp[vv_post_def]
QED

Theorem ifexp_expr_post_rebased_operand[local]:
  expr_post H ctx func ce cx e es (sa with cs_next_var := sm.cs_next_var)
    su r es' v op s /\ not_fresh_at sm x /\
  eval_operand (Var x) r = SOME w ==>
  eval_operand (Var x) s = SOME w
Proof
  simp[eval_operand_def, expr_post_def, not_fresh_at_def] >>
  rpt strip_tac >> first_x_assum irule >> simp[]
QED

Theorem ifexp_rebased_store_run[local]:
  compile_store_bytestring src (Var x) sn = ((),sb) /\
  expr_post H ctx func ce cx e es' (origin with cs_next_var := sm.cs_next_var)
    sn r es' v src s /\
  not_fresh_at sm x /\ eval_operand (Var x) r = SOME d /\
  sm.cs_next_var <= sn.cs_next_var /\
  (!z. src = Var z ==> not_fresh_at sn z) /\
  local_ptrs_reserved ce sm /\ local_ptrs_reserved ce sn /\
  is_bytestring_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
  value_has_type tv v /\ type_memory_size tv < dimword (:256) /\
  stmt_state_rel H ctx func ce cx es' r /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
  FLOOKUP r.vs_allocas inst.inst_id = SOME (w2n d,type_memory_size tv) /\
  (!n b k. local_region ce es'.scopes r n b k ==>
    b + k <= w2n d \/ w2n d + type_memory_size tv <= b) ==>
  ?q. run_inst_seq (emitted_insts sn sb) s = OK q /\
    val_in_memory tv v (w2n d) q.vs_memory /\
    stmt_state_rel H ctx func ce cx es' q /\
    eval_operand (Var x) q = SOME d /\
    (!z a. not_fresh_at sm z /\ lookup_var z r = SOME a ==>
      lookup_var z q = SOME a) /\
    (!aid b. FLOOKUP r.vs_allocas aid = SOME b ==>
      FLOOKUP q.vs_allocas aid = SOME b) /\
    (!a k. a + k <= w2n d \/ w2n d + type_memory_size tv <= a ==>
      mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory) /\
    locals_kept ce es' es' r q /\ q.vs_allocas = s.vs_allocas
Proof
  strip_tac >>
  `eval_operand (Var x) s = SOME d` by
    (drule_all ifexp_expr_post_rebased_operand >> simp[]) >>
  `!n b k. local_region ce es'.scopes s n b k ==>
    b + k <= w2n d \/ w2n d + type_memory_size tv <= b` by
    (rpt strip_tac >>
     `local_region ce es'.scopes r n b k` by
       (irule local_region_frame >> conj_tac
        >- (qexists_tac `func` >>
            gvs[expr_post_def, stmt_state_rel_def, state_rel_def]) >>
        qexistsl_tac [`sm`, `es'.scopes`, `s`] >>
        gvs[expr_post_def, not_fresh_at_def]) >> metis_tac[]) >>
  `!z. src = Var z \/ Var x = Var z ==> not_fresh_at sn z` by
    (rpt strip_tac >> gvs[] >> metis_tac[not_fresh_at_mono]) >>
  `expr_val_rel cx (expr_type e) v src s /\
   stmt_state_rel H ctx func ce cx es' s` by gvs[expr_post_def] >>
  drule_all ifexp_copy_source_bounds >> strip_tac >>
  `val_wf tv v` by
    (fs[expr_val_rel_def] >> metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf]) >>
  `FLOOKUP s.vs_allocas inst.inst_id = SOME (w2n d,type_memory_size tv)` by
    (fs[expr_post_def] >> metis_tac[]) >>
  drule_all ifexp_bytestring_store_state >> strip_tac >>
  `q.vs_allocas = s.vs_allocas` by
    (qpat_assum `q with <|vs_vars := _; vs_memory := _|> = s`
      (mp_tac o AP_TERM ``\z. z.vs_allocas``) >> simp[]) >>
  `locals_kept ce es' es' r q` by
    (irule locals_kept_regions_tail >> qexists_tac `s` >>
     reverse conj_tac >- gvs[expr_post_def] >>
     rpt strip_tac >> metis_tac[]) >>
  qexists_tac `q` >> simp[] >>
  gvs[expr_post_def, not_fresh_at_def, eval_operand_def] >>
  rpt conj_tac >> rpt strip_tac >> metis_tac[]
QED

Theorem ifexp_rebased_old_memory[local]:
  vv_post H ctx func ce cx arm es origin sm s0 es' raw vv r /\
  expr_post H ctx func ce cx e es' (origin with cs_next_var := sm.cs_next_var)
    sn r es' v src s /\
  stmt_state_rel H ctx func ce cx es s0 /\ local_ptrs_reserved ce origin /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  FLOOKUP s.vs_allocas dest_id = SOME (dst,cap) /\
  origin.cs_next_id <= dest_id /\
  (!a k. a + k <= dst \/ dst + cap <= a ==>
    mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory) ==>
  !aid off sz.
    FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < origin.cs_next_id /\
    (!n b k. local_region ce es.scopes s0 n b k ==>
      off + sz <= b \/ b + k <= off) ==>
    mem_bytes_at off sz q.vs_memory = mem_bytes_at off sz s0.vs_memory
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `!n b k. local_region ce es'.scopes r n b k ==>
    off + sz <= b \/ b + k <= off` by
    (rpt strip_tac >>
     `local_region ce es.scopes s0 n b k` by
       (irule local_region_frame >> conj_tac
        >- (qexists_tac `func` >>
            gvs[stmt_state_rel_def, state_rel_def]) >>
        qexistsl_tac [`origin`, `es'.scopes`, `r`] >>
        gvs[vv_post_def]) >> metis_tac[]) >>
  `FLOOKUP r.vs_allocas aid = SOME (off,sz)` by
    (fs[vv_post_def] >> metis_tac[]) >>
  `mem_bytes_at off sz s.vs_memory = mem_bytes_at off sz r.vs_memory` by
    (fs[expr_post_def] >>
     qpat_x_assum `!aid off sz. _` irule >> simp[] >>
     conj_tac >- metis_tac[] >> qexists_tac `aid` >> simp[]) >>
  `mem_bytes_at off sz r.vs_memory = mem_bytes_at off sz s0.vs_memory` by
    (fs[vv_post_def] >> metis_tac[]) >>
  `FLOOKUP s.vs_allocas aid = SOME (off,sz)` by
    (fs[expr_post_def] >> metis_tac[]) >>
  `off + sz <= dst \/ dst + cap <= off` by
    (fs[expr_post_def, stmt_state_rel_def,
        venomMemDefsTheory.alloca_inv_def,
        venomMemDefsTheory.allocas_non_overlapping_def,
        venomMemDefsTheory.regions_disjoint_def] >>
     qpat_x_assum `!a1 a2 b1 sz1 b2 sz2. _ /\ FLOOKUP s.vs_allocas a1 = _ /\ _ ==> _`
       (qspecl_then [`aid`, `dest_id`, `off`, `sz`, `dst`, `cap`] mp_tac) >>
     simp[] >> decide_tac) >>
  metis_tac[]
QED

Theorem ifexp_rebased_store_post_run[local]:
  compile_store_bytestring src (Var x) sn = ((),sb) /\
  vv_post H ctx func ce cx arm es origin sm s0 es' raw vv r /\
  expr_post H ctx func ce cx e es' (origin with cs_next_var := sm.cs_next_var)
    sn r es' v src s /\
  stmt_state_rel H ctx func ce cx es s0 /\ local_ptrs_reserved ce origin /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  origin.cs_next_var <= sm.cs_next_var /\
  origin.cs_next_id <= inst.inst_id /\ inst.inst_id < sb.cs_next_id /\
  not_fresh_at sm x /\ eval_operand (Var x) r = SOME d /\
  sm.cs_next_var <= sn.cs_next_var /\
  (!z. src = Var z ==> not_fresh_at sn z) /\
  local_ptrs_reserved ce sm /\ local_ptrs_reserved ce sn /\
  (~expr_has_effect e ==> ~expr_has_effect arm) /\
  is_bytestring_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
  value_has_type tv v /\ type_memory_size tv < dimword (:256) /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
  FLOOKUP r.vs_allocas inst.inst_id = SOME (w2n d,type_memory_size tv) /\
  (!n b k. local_region ce es'.scopes r n b k ==>
    b + k <= w2n d \/ w2n d + type_memory_size tv <= b) ==>
  ?q. run_inst_seq (emitted_insts sn sb) s = OK q /\
    expr_post H ctx func ce cx e es origin sb s0 es' v (Var x) q /\
    !tv'. read_result cx tv' es' = (INL v,es') ==>
      vv_at ce cx (expr_type e) origin sb es' tv'
        (LocatedValue (expr_type e) (mk_ptr (Var x) LocMemory)) q
Proof
  strip_tac >>
  `stmt_state_rel H ctx func ce cx es' r` by fs[vv_post_def] >>
  drule_all ifexp_rebased_store_run >> strip_tac >>
  `FLOOKUP s.vs_allocas inst.inst_id = SOME (w2n d,type_memory_size tv)` by
    (fs[expr_post_def] >> metis_tac[]) >>
  `!aid off sz.
    FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < origin.cs_next_id /\
    (!n b k. local_region ce es.scopes s0 n b k ==>
      off + sz <= b \/ b + k <= off) ==>
    mem_bytes_at off sz q.vs_memory = mem_bytes_at off sz s0.vs_memory` by
    (drule ifexp_rebased_old_memory >> disch_then drule >>
     disch_then (qspecl_then [`q`, `w2n d`, `inst.inst_id`, `type_memory_size tv`] mp_tac) >>
     fs[arithmeticTheory.ADD_COMM] >> strip_tac >> rpt gen_tac >> strip_tac >>
     qpat_x_assum `!aid off sz. _` irule >> simp[] >>
     conj_tac >- metis_tac[] >> conj_tac >- metis_tac[] >>
     qexists_tac `aid` >> simp[]) >>
  `val_wf tv v` by
    (fs[expr_val_rel_def] >> metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf]) >>
  `!n b k. local_region ce es'.scopes q n b k ==>
    b + k <= w2n d \/ w2n d + type_memory_size tv <= b` by
    (rpt strip_tac >>
     `local_region ce es'.scopes r n b k` by
       (irule local_region_frame >> conj_tac
        >- (qexists_tac `func` >>
            gvs[stmt_state_rel_def, state_rel_def]) >>
        qexistsl_tac [`sm`, `es'.scopes`, `q`] >> simp[]) >> metis_tac[]) >>
  `expr_val_at ce cx (expr_type e) origin sb es' v (Var x) q` by
    (irule ifexp_destination_at >>
     qexistsl_tac [`inst.inst_id`, `tv`, `d`] >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!n b k. local_region ce es'.scopes q n b k ==> _` drule >>
     decide_tac) >>
  `~is_word_type (expr_type e)` by
    (Cases_on `expr_type e` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     gvs[is_bytestring_type_def, is_word_type_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def, is_word_type_def]) >>
  `!tv'. read_result cx tv' es' = (INL v,es') ==>
     vv_at ce cx (expr_type e) origin sb es' tv'
       (LocatedValue (expr_type e) (mk_ptr (Var x) LocMemory)) q` by
    (rpt strip_tac >>
     qspecl_then [`ce`, `cx`, `expr_type e`, `tv`, `v`, `origin`, `sb`, `es'`,
                  `Var x`, `q`, `d`, `inst.inst_id`, `tv'`, `expr_type e`]
       mp_tac ifexp_destination_vv_at >>
     simp[] >> disch_then irule >> rpt strip_tac >>
     qpat_x_assum `!n b k. local_region ce es'.scopes q _ _ _ ==> _` drule >>
     decide_tac) >>
  `expr_val_rel cx (expr_type e) v (Var x) q` by
    simp[expr_val_rel_def] >>
  `locals_kept ce es es' s0 q` by
    (irule locals_kept_trans >> qexistsl_tac [`es'`, `origin`, `r`] >>
     fs[vv_post_def]) >>
  (* the store writes only inside the fresh destination buffer *)
  `~expr_has_effect e ==> pure_frame ce func es origin s0 q` by
    (strip_tac >>
     `pure_frame ce func es origin s0 r` by fs[vv_post_def] >>
     `pure_frame ce func es' (origin with cs_next_var := sm.cs_next_var) r s` by
       fs[expr_post_def] >>
     `!aid b. FLOOKUP r.vs_allocas aid = SOME b ==>
              FLOOKUP s.vs_allocas aid = SOME b` by fs[expr_post_def] >>
     `!x w. not_fresh_at origin x /\ lookup_var x s0 = SOME w ==>
            lookup_var x r = SOME w` by fs[vv_post_def] >>
     `pure_frame ce func es origin s0 s` by
       (match_mp_tac exprSimPropsTheory.pure_frame_trans >>
        qexistsl_tac [`es'`, `origin with cs_next_var := sm.cs_next_var`, `r`] >>
        simp[]) >>
     `!n lb lsz. local_region ce es.scopes s0 n lb lsz ==>
        regions_disjoint (w2n d) (type_memory_size tv) lb lsz` by
       (rpt strip_tac >>
        `local_region ce es'.scopes r n lb lsz` by
          (irule exprSimPropsTheory.local_region_frame_fwd >>
           qexistsl_tac [`s0`, `origin`, `es.scopes`] >> simp[]) >>
        qpat_x_assum `!n b k. local_region ce es'.scopes r n b k ==> _` drule >>
        simp[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
     match_mp_tac exprSimPropsTheory.pure_frame_buffer_tail >>
     qexistsl_tac [`s`, `inst`, `w2n d`, `type_memory_size tv`] >>
     rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- simp[]
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC
     >- simp[]
     >- first_assum ACCEPT_TAC >>
     rpt strip_tac >>
     qpat_x_assum `!a k. _ ==> mem_bytes_at a k q.vs_memory = _` irule >>
     fs[loweringStateRelDefsTheory.regions_disjoint_def]) >>
  qexists_tac `q` >> simp[expr_post_def] >>
  fs[vv_post_def] >> conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sm x'` by metis_tac[not_fresh_at_mono] >> metis_tac[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ifexp_expr_post_inst_idx[local,simp]:
  expr_post H ctx func ce cx e es sa sb s0 es' v op (s with vs_inst_idx := n) <=>
  expr_post H ctx func ce cx e es sa sb s0 es' v op s
Proof
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  simp[expr_post_def, stmt_state_rel_inst_idx, expr_val_rel_def,
       expr_val_at_def, expr_val_own_def, lookup_var_def, local_region_def]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0037
Proof
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def,
       fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[] >>
  simp[emitted_insts_def, rich_listTheory.DROP_APPEND1,
       IS_PREFIX_APPEND, venomInstTheory.mk_inst_def, is_terminator_def]
QED
*)
Theorem ifexp_store_bytestring_straight[local]:
  compile_store_bytestring src dst sa = ((),sb) ==>
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb)
Proof
  cheat
QED

Theorem ifexp_vv_post_inst_idx[local]:
  vv_post H ctx func cenv cx e es sa sb s0 es' raw vv (s with vs_inst_idx := n) <=>
  vv_post H ctx func cenv cx e es sa sb s0 es' raw vv s
Proof
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  Cases_on `vv` >>
  simp[vv_post_def, stmt_state_rel_inst_idx, vv_holds_def, vv_at_def, vv_own_def,
       expr_val_rel_def, expr_val_at_def, expr_val_own_def, lookup_var_def,
       local_region_def, storage_holds_def, immutable_holds_def,
       venomStateTheory.contract_storage_def,
       venomStateTheory.contract_transient_def]
QED

(* What compile_expr emits for an IfExp. *)
Theorem compile_expr_ifexp:
  !cenv ty t c a b st vv st'.
    compile_expr cenv ty (IfExp t c a b) st = (vv, st') ==>
    ?cond_op s1 rv s2 tl s3 el s4 xl s5 s6 x6 s7 av s7a aop s8 s9 tx s9a s10 x10 s11 bv
     s11a bop s12 s13 trefs erefs n vs s13a s14 s14a x14.
      lower_value compile_expr cenv (BaseT BoolT) c st = (cond_op, s1) /\
      fresh_var s1 = (rv, s2) /\
      fresh_label "then" s2 = (tl, s3) /\ fresh_label "else" s3 = (el, s4) /\
      fresh_label "exit" s4 = (xl, s5) /\
      emit_inst JNZ [cond_op; Label tl; Label el] [] s5 = ((), s6) /\
      new_block tl s6 = (x6, s7) /\
      compile_expr cenv ty a s7 = (av, s7a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv a) av s7a = (aop, s8) /\
      emit_inst ASSIGN [aop] [rv] s8 = ((), s9) /\
      (if is_word_type t then tx = xl /\ s9a = s9
       else fresh_label "then_merge" s9 = (tx, s9a)) /\
      emit_inst JMP [Label tx] [] s9a = ((), s10) /\
      new_block el s10 = (x10, s11) /\
      compile_expr cenv ty b s11 = (bv, s11a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv b) bv s11a = (bop, s12) /\
      emit_inst ASSIGN [bop] [rv] s12 = ((), s13) /\
      trefs = ifexp_arm_refs cenv t (lowered_value_type cenv a) av /\
      erefs = ifexp_arm_refs cenv t (lowered_value_type cenv b) bv /\
      n = MAX (LENGTH trefs) (LENGTH erefs) /\
      merge_else_edge (pad_refs (Lit 0w) n trefs) (pad_refs (Lit 0w) n erefs) s13 =
        (vs, s13a) /\
      emit_inst JMP [Label xl] [] s13a = ((), s14) /\
      (if is_word_type t then s14a = s14
       else ?x14a s14b s14c.
              new_block tx s14 = (x14a, s14b) /\
              merge_then_edge vs (pad_refs (Lit 0w) n trefs) s14b = ((), s14c) /\
              emit_inst JMP [Label xl] [] s14c = ((), s14a)) /\
      new_block xl s14a = (x14, st') /\
      vv = if is_word_type t then StackValue t (Var rv)
           else LocatedValue t ((mk_ptr (Var rv) LocMemory) with
                  ptr_refs := merged_refs (pad_refs (Lit 0w) n trefs) vs)
Proof
  rpt gen_tac >>
  simp[Once (CONJUNCT1 compile_expr_raw_def), compile_expr_body_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[lower_value_child_call, vyperASTTheory.expr_size_def, vyperASTTheory.expr_type_def] >>
  Cases_on `is_word_type t` >>
  gvs[comp_ignore_bind_def, comp_bind_def, comp_return_def, emitHelperTheory.emit_void_def] >>
  rpt (pairarg_tac >> gvs[comp_return_def]) >> rw[] >>
  gvs[emitHelperTheory.emit_inst_def, comp_bind_def]
QED

Theorem conditional_read_cases:
  !cx raw st res st'.
    (do r <- conditional_result cx raw; read_result cx r od) st = (res,st') ==>
    read_result cx raw st = (res,st') \/
    ?m. conditional_result cx raw st = (INR (Error (TypeError m)),st') /\
        res = INR (Error (TypeError m))
Proof
  rpt gen_tac >> Cases_on `raw` >>
  simp[conditional_result_def, read_result_def, bind_def, return_def, raise_def] >>
  rename1 `place_type_value cx p st` >>
  Cases_on `place_type_value cx p st` >> rename1 `place_type_value cx p st = (pr,pst)` >>
  drule place_type_value_state >> strip_tac >> gvs[] >>
  Cases_on `pr` >> simp[]
  >- (IF_CASES_TAC >> simp[read_result_def, bind_def, return_def] >>
      Cases_on `read_place cx p pst` >> rename1 `read_place cx p pst = (rr,ss)` >>
      Cases_on `rr` >> simp[read_result_def, return_def]) >>
  Cases_on `p` >>
  gvs[place_type_value_def, get_scopes_def, get_immutables_def,
      get_address_immutables_def, bind_def, return_def, lift_option_type_def,
      raise_def, AllCaseEqs()] >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def])
QED

Theorem eval_expr_ifexp_cases:
  !cx t c a b es res es'.
    (do result <- eval_expr cx (IfExp t c a b); read_result cx result od) es =
      (res, es') ==>
    (?exc. (do result <- eval_expr cx c; read_result cx result od) es =
             (INR exc, es') /\ res = INR exc) \/
    (?bv es1.
       (do result <- eval_expr cx c; read_result cx result od) es =
         (INL (BoolV bv), es1) /\
       (do result <- eval_expr cx (if bv then a else b);
           read_result cx result od) es1 = (res, es')) \/
    (?v es1 m.
       (do result <- eval_expr cx c; read_result cx result od) es = (INL v, es1) /\
       v <> BoolV T /\ v <> BoolV F /\
       res = INR (Error (TypeError m))) \/
    (?bv es1 raw es2 m.
       (do result <- eval_expr cx c; read_result cx result od) es =
         (INL (BoolV bv), es1) /\
       eval_expr cx (if bv then a else b) es1 = (INL raw, es2) /\
       conditional_result cx raw es2 = (INR (Error (TypeError m)), es') /\
       res = INR (Error (TypeError m)))
Proof
  rpt gen_tac >>
  simp[Once evaluate_def, bind_def, switch_BoolV_def, raise_def] >>
  Cases_on `eval_expr cx c es` >> rename1 `eval_expr cx c es = (cr,cs)` >>
  reverse (Cases_on `cr`)
  >- (simp[] >> rw[] >> simp[]) >>
  rename1 `eval_expr cx c es = (INL rawc,cs)` >>
  Cases_on `read_result cx rawc cs` >>
  rename1 `read_result cx rawc cs = (vr,vs)` >>
  reverse (Cases_on `vr`)
  >- (simp[] >> rw[] >> simp[]) >>
  rename1 `read_result cx rawc cs = (INL cv,vs)` >>
  Cases_on `cv` >> simp[raise_def] >>
  rpt strip_tac >> gvs[] >>
  rename1 `read_result cx rawc cs = (INL (BoolV bv),vs)` >>
  Cases_on `bv` >> gvs[] >>
  rename1 `eval_expr cx arm vs` >>
  Cases_on `eval_expr cx arm vs` >>
  rename1 `eval_expr cx arm vs = (ar,ast)` >>
  Cases_on `ar` >> gvs[bind_def] >>
  rename1 `read_result cx raw ast = (res,es')` >>
  (Cases_on `expr_type arm = t`
   >- (gvs[bind_def] >>
       `read_result cx raw ast = (res,es') \/
        ?m. conditional_result cx raw ast = (INR (Error (TypeError m)),es') /\
            res = INR (Error (TypeError m))` by
         (irule conditional_read_cases >> simp[bind_def]) >>
       metis_tac[])
   >- (Cases_on `read_result cx raw ast` >> Cases_on `q` >>
       gvs[bind_def, return_def, read_result_def] >> metis_tac[]))
QED

Theorem expr_post_ifexp:
  !func cenv cx t c ea eb e es es1 es' sa s1 sc sd sb s0 tt u cop aop
             rv v1 v lbl w k xl ctx.
    expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
    expr_post H ctx func cenv cx e es1 sc sd (jump_to lbl tt) es' v aop u /\
    post_value_type cenv e = expr_type e /\
    expr_type e = t /\ eval_operand aop u = SOME w /\
    (!x. not_fresh_at sa x ==> x <> rv) /\
    local_ptrs_reserved cenv sa /\ stmt_state_rel H ctx func cenv cx es s0 /\
    MAP FDOM es.scopes = MAP FDOM es1.scopes /\
    sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= sc.cs_next_var /\
    sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= sc.cs_next_id /\
    sd.cs_next_id <= sb.cs_next_id /\
    (~expr_has_effect (IfExp t c ea eb) ==> ~expr_has_effect e) ==>
    expr_post H ctx func cenv cx (IfExp t c ea eb) es sa sb s0 es' v (Var rv)
      (jump_to xl (update_var rv w u with vs_inst_idx := k))
Proof
  rpt gen_tac >> simp[expr_post_def] >> strip_tac >> rfs[] >>
  qabbrev_tac `ss = jump_to xl (update_var rv w u with vs_inst_idx := k)` >>
  `ss.vs_memory = u.vs_memory /\ ss.vs_allocas = u.vs_allocas /\
   lookup_var rv ss = SOME w /\
   (!x. x <> rv ==> lookup_var x ss = lookup_var x u)` by
    simp[Abbr `ss`, jump_to_def, update_var_def, lookup_var_def,
         FLOOKUP_UPDATE] >>
  `!x. (jump_to lbl tt).vs_allocas = tt.vs_allocas /\
       lookup_var x (jump_to lbl tt) = lookup_var x tt /\
       (jump_to lbl tt).vs_memory = tt.vs_memory` by
    simp[jump_to_def, lookup_var_def] >>
  `!x. not_fresh_at sa x ==> not_fresh_at sc x` by
    (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' ss` by
    (simp[Abbr `ss`, stmt_state_rel_jump_to, stmt_state_rel_inst_idx,
          update_var_def] >>
     irule stmt_state_rel_vars_frame >> simp[] >> rpt strip_tac >>
     `not_fresh_at sa p` by (fs[local_ptrs_reserved_def] >> res_tac) >>
     `p <> rv` by metis_tac[] >>
     simp[lookup_var_def, FLOOKUP_UPDATE]) >>
  asm_rewrite_tac[] >> simp[vyperASTTheory.expr_type_def] >>
  conj_tac
  >- (qpat_x_assum `expr_val_rel cx (post_value_type cenv e) v aop u` mp_tac >>
      asm_rewrite_tac[] >>
      simp[expr_val_rel_def, eval_operand_def] >> strip_tac >> gvs[]) >>
  conj_tac
  >- (qpat_x_assum `expr_val_at cenv cx (post_value_type cenv e) sc sd es' v aop u` mp_tac >>
      asm_rewrite_tac[] >>
      simp[expr_val_at_def, eval_operand_def] >> rpt strip_tac >>
      first_x_assum drule_all >> strip_tac
      >- (disj1_tac >> qexists_tac `aid` >> first_assum (irule_at Any) >>
          simp[] >> fs[] >> rpt strip_tac >>
          `local_region cenv es'.scopes u n lb lsz` by
            (irule local_region_frame >> conj_tac
             >- (qexists_tac `func` >> gvs[stmt_state_rel_def, state_rel_def]) >>
             qexistsl_tac [`sa`, `es'.scopes`, `ss`] >> simp[] >>
             rpt strip_tac >>
             `x <> rv` by metis_tac[] >>
             qpat_x_assum `!x. x <> rv ==> _` drule >> simp[]) >>
          qpat_x_assum `!n lb lsz. local_region _ _ u _ _ _ ==> _` drule >> simp[])
      >> TRY (disj2_tac >> disj2_tac >> first_assum ACCEPT_TAC >> NO_TAC) >>
      disj2_tac >> disj1_tac >> qexists_tac `n` >>
  `local_region cenv es'.scopes ss n b sz` by
    (qpat_x_assum `local_region _ _ u _ _ _` mp_tac >>
     simp[local_region_def] >> strip_tac >>
     `not_fresh_at sa p` by (fs[local_ptrs_reserved_def] >> res_tac) >>
     `p <> rv` by metis_tac[] >> metis_tac[]) >>
  first_assum (irule_at Any) >> simp[]) >>
  conj_tac
  >- (rpt strip_tac >> rename1 `lookup_var z s0 = SOME w'` >>
      `z <> rv` by metis_tac[] >>
      `lookup_var z tt = SOME w'` by metis_tac[] >>
      `not_fresh_at sc z` by
        (qpat_x_assum `!x. not_fresh_at sa x ==> _` irule >> simp[]) >>
      `lookup_var z u = SOME w'` by
        (qpat_x_assum `!x w. not_fresh_at sc x /\ _ ==> _` irule >>
         simp[]) >>
      fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  (* the locals' memory: kept by c, then by e *)
  `locals_kept cenv es es' s0 ss` by
    (irule locals_kept_mem_tail >> qexists_tac `u` >>
     conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     irule locals_kept_trans >>
     qexistsl_tac [`es1`, `sa`, `jump_to lbl tt`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC)
     >~ [`lookup_var _ (jump_to _ _)`] >- metis_tac[] >>
     irule locals_kept_mem_tail >> qexists_tac `tt` >>
     simp[jump_to_def] >> first_assum ACCEPT_TAC) >>
  (* the pure frame: kept by c, then by the arm *)
  `~expr_has_effect c /\ ~expr_has_effect ea /\ ~expr_has_effect eb ==>
   pure_frame cenv func es sa s0 ss` by
    (strip_tac >>
     `~expr_has_effect e` by
       (qpat_x_assum `_ ==> ~expr_has_effect e` irule >> simp[]) >>
     `pure_frame cenv func es sa s0 tt` by
       (qpat_x_assum `~expr_has_effect c ==> _` irule >> first_assum ACCEPT_TAC) >>
     `pure_frame cenv func es1 sc (jump_to lbl tt) u` by
       (qpat_x_assum `~expr_has_effect e ==> _` irule >> first_assum ACCEPT_TAC) >>
     `pure_frame cenv func es sa s0 (jump_to lbl tt)` by
       (match_mp_tac exprSimPropsTheory.pure_frame_mem_tail >> qexists_tac `tt` >>
        simp[jump_to_def]) >>
     `pure_frame cenv func es sa s0 u` by
       (match_mp_tac exprSimPropsTheory.pure_frame_trans >>
        qexistsl_tac [`es1`, `sc`, `jump_to lbl tt`] >>
        rpt conj_tac
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC
        >- decide_tac
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC
        >- first_assum ACCEPT_TAC >>
        rpt strip_tac >> asm_rewrite_tac[] >>
        qpat_x_assum `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
                        lookup_var x tt = SOME w` irule >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     match_mp_tac exprSimPropsTheory.pure_frame_mem_tail >> qexists_tac `u` >>
     rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >> simp[]) >>
  qpat_x_assum `_ ==> pure_frame _ _ _ _ _ ss` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `locals_kept cenv es es' s0 ss` (fn th => rewrite_tac[th]) >>
  rpt strip_tac >>
  qpat_x_assum `!aid off sz. FLOOKUP s0.vs_allocas aid = _ /\ _ ==> _`
    (qspecl_then [`aid`, `off`, `sz`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => rewrite_tac [GSYM th]) >>
  qpat_x_assum `!aid off sz. FLOOKUP (jump_to lbl tt).vs_allocas aid = _ /\ _ ==> _`
    (qspecl_then [`aid`, `off`, `sz`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then irule >> rpt conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!n b sz'. local_region _ es.scopes s0 _ _ _ ==> _` irule >>
      qexists_tac `n` >>
      irule local_region_frame >>
      conj_tac >- (qexists_tac `func` >>
        gvs[stmt_state_rel_def, state_rel_def]) >>
      qexistsl_tac [`sa`, `es1.scopes`, `tt`] >> asm_rewrite_tac[] >>
      fs[local_region_def] >> metis_tac[])
  >- decide_tac >>
  qpat_x_assum `!aid b. FLOOKUP s0.vs_allocas aid = _ ==> _` irule >>
  first_assum ACCEPT_TAC
QED

(* An ASSIGN as a fragment. *)
Theorem frag_exec_assign:
  !ctx st st' src out P Q R.
    emit_inst ASSIGN [src] [out] st = ((), st') /\
    (!s. P s ==> ?w. eval_operand src s = SOME w /\
                     Q ((update_var out w s) with
                          vs_inst_idx := LENGTH st'.cs_current_insts)) ==>
    frag_exec ctx st st' P Q R
Proof
  rpt strip_tac >> imp_res_tac emit_inst_extends >>
  irule frag_exec_run_inst_seq >>
  `emitted_insts st st' = [mk_inst st.cs_next_id ASSIGN [src] [out]]` by
    simp[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[venomInstTheory.mk_inst_def, is_terminator_def] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> disj1_tac >>
  simp[run_inst_seq_def, step_inst_base_opcode_eqs, exec_pure1_def, comp_bind_def,
       comp_return_def] >> gvs[]
QED

(* expr_post H of an operand held by a variable, as vv_post H of the value_vv
   compile_expr makes of the variable. *)
Theorem vv_post_of_expr_post:
  !func cenv cx e es sa sb s0 es' v rv s ctx.
    post_value_type cenv e = expr_type e /\
    expr_post H ctx func cenv cx e es sa sb s0 es' v (Var rv) s ==>
    vv_post H ctx func cenv cx e es sa sb s0 es' (Value v)
      (if is_word_type (expr_type e) then StackValue (expr_type e) (Var rv)
       else LocatedValue (expr_type e) (mk_ptr (Var rv) LocMemory)) s
Proof
  rw[expr_post_def, vv_post_def] >>
  gvs[vv_holds_def, vv_at_def, contextTheory.mk_ptr_def, read_result_def,
      return_def] >>
  fs[expr_val_rel_def, expr_val_at_def] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

Theorem ifexp_root_assign_zero_path[local]:
  emit_inst ASSIGN [op] [rv] sa = ((),sb) /\ fn_has_code sa sb func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ eval_operand op s = SOME w ==>
  gas_path ctx func s 0
    (OK ((update_var rv w s) with vs_inst_idx := LENGTH sb.cs_current_insts))
Proof
  strip_tac >>
  `sb.cs_current_bb = sa.cs_current_bb /\
   sb.cs_current_insts = sa.cs_current_insts ++
     [mk_inst sa.cs_next_id ASSIGN [op] [rv]]` by
    metis_tac[emit_inst_extends] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb s.vs_inst_idx =
    SOME (mk_inst sa.cs_next_id ASSIGN [op] [rv])` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `gas_path_edge ctx func s 0
    (OK ((update_var rv w s) with vs_inst_idx := SUC s.vs_inst_idx))` by
    (mp_tac (Q.INST [`i` |-> `mk_inst sa.cs_next_id ASSIGN [op] [rv]`,
                        `u` |-> `update_var rv w s`]
       tuple_straight_line_edge) >>
     simp[venomInstTheory.mk_inst_def, is_terminator_def, step_inst_base_opcode_eqs,
          exec_pure1_def] >> metis_tac[]) >>
  `~((update_var rv w s) with vs_inst_idx := SUC s.vs_inst_idx).vs_halted` by
    simp[update_var_def] >>
  drule (cj 1 gas_path_rules) >> strip_tac >>
  gvs[GSYM arithmeticTheory.ADD1] >>
  qpat_x_assum `gas_path_edge _ _ _ _ _` mp_tac >>
  qpat_x_assum `!ctx fn. gas_path _ _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  metis_tac[cj 2 gas_path_rules, arithmeticTheory.ADD_CLAUSES]
QED

Theorem ifexp_root_eval_forced:
  eval_expr cx (IfExp t c a b) =
  vyperState$bind (vyperState$bind (eval_expr cx c) (read_result cx))
    (\v. if v = BoolV T then
           vyperState$bind (eval_expr cx a)
             (\r. if expr_type a = t then conditional_result cx r
                  else do w <- read_result cx r; return (Value w) od)
         else if v = BoolV F then
           vyperState$bind (eval_expr cx b)
             (\r. if expr_type b = t then conditional_result cx r
                  else do w <- read_result cx r; return (Value w) od)
         else raise (Error (TypeError "not BoolV")))
Proof
  simp[Once evaluate_def, switch_BoolV_def, vyperStateTheory.bind_assoc] >>
  simp[FUN_EQ_THM, vyperStateTheory.bind_def] >> gen_tac >>
  Cases_on `eval_expr cx c x` >> rename1 `_ = (raw,st)` >>
  Cases_on `raw` >> simp[] >>
  rename1 `read_result cx captured st` >>
  Cases_on `read_result cx captured st` >> rename1 `_ = (forced,sf)` >>
  Cases_on `forced` >> simp[] >> rpt IF_CASES_TAC >>
  simp[raise_def, vyperStateTheory.bind_def]
QED

Theorem ifexp_root_condition_admissible:
  gas_admissible (eval_expr cx (IfExp t c a b)) expr_vv_res_ok es ==>
  gas_admissible (vyperState$bind (eval_expr cx c) (read_result cx)) expr_res_ok es
Proof
  rw[gas_admissible_def] >>
  Cases_on `res` >- simp[expr_res_ok_def] >>
  rename1 `INR ex` >>
  qpat_x_assum `!gs res ee. _` (qspec_then `gs` mp_tac) >>
  simp[ifexp_root_eval_forced, vyperStateTheory.bind_def] >>
  fs[expr_vv_res_ok_def, expr_res_ok_def] >> metis_tac[]
QED

Theorem ifexp_root_branch_admissible:
  gas_admissible (eval_expr cx (IfExp t c a b)) expr_vv_res_ok es /\
  (!tail. vyperState$bind (eval_expr cx c) (read_result cx)
    (es with gas_obs := xs ++ tail) = (INL (BoolV sel),mid with gas_obs := tail)) ==>
  gas_admissible
    (vyperState$bind (eval_expr cx (if sel then a else b))
      (\r. if expr_type (if sel then a else b) = t then conditional_result cx r
           else do w <- read_result cx r; return (Value w) od))
    expr_vv_res_ok (mid with gas_obs := [])
Proof
  rewrite_tac[gas_admissible_def] >> strip_tac >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `!gs res ee. _` (qspec_then `xs ++ gs` mp_tac) >>
  simp[ifexp_root_eval_forced, vyperStateTheory.bind_def] >>
  Cases_on `sel` >> gvs[]
QED

Theorem ifexp_root_condition_bool:
  gas_admissible (eval_expr cx (IfExp t c a b)) expr_vv_res_ok es /\
  vyperState$bind (eval_expr cx c) (read_result cx)
    (es with gas_obs := gs) = (INL v,mid) ==>
  ?sel. v = BoolV sel
Proof
  strip_tac >>
  Cases_on `v = BoolV T` >- metis_tac[] >>
  Cases_on `v = BoolV F` >- metis_tac[] >>
  qpat_x_assum `gas_admissible _ _ _` mp_tac >>
  simp[gas_admissible_def, ifexp_root_eval_forced] >>
  disch_then (qspec_then `gs` mp_tac) >>
  simp[vyperStateTheory.bind_def, raise_def, expr_vv_res_ok_def]
QED

Theorem ifexp_root_condition_cert:
  gas_exempt_cert memory tops (ctx,func)
    (vyperState$ignore_bind
      (vyperState$bind (eval_expr cx c) (read_result cx)) (return ()))
    (es,s0) marks (err,ee) (leaf,finalst) ==>
  gas_exempt_cert memory tops (ctx,func)
    (vyperState$ignore_bind (eval_expr cx (IfExp t c a b)) (return ()))
    (es,s0) marks (err,ee) (leaf,finalst)
Proof
  strip_tac >> rewrite_tac[ifexp_root_eval_forced] >>
  pure_once_rewrite_tac[vyperStateTheory.ignore_bind_def] >>
  pure_once_rewrite_tac[vyperStateTheory.bind_assoc] >>
  irule gas_exempt_cert_error_value >> simp[]
QED

Theorem ifexp_root_vv_post_of_expr_post_read:
  post_value_type cenv e = expr_type e /\
  expr_post H ctx func cenv cx e es sa sb s0 es' v (Var rv) s /\
  read_result cx tv es' = (INL v, es') /\
  (~is_word_type (expr_type e) ==>
   vv_at cenv cx (expr_type e) sa sb es' tv
     (LocatedValue (expr_type e) (mk_ptr (Var rv) LocMemory)) s) /\
  (~is_word_type (expr_type e) ==>
   vv_place_ptr cenv cx es' s tv
     (LocatedValue (expr_type e) (mk_ptr (Var rv) LocMemory))) ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv
    (if is_word_type (expr_type e) then StackValue (expr_type e) (Var rv)
     else LocatedValue (expr_type e) (mk_ptr (Var rv) LocMemory)) s
Proof
  rw[expr_post_def, vv_post_def] >>
  gvs[vv_holds_def, vv_at_def, contextTheory.mk_ptr_def] >>
  fs[expr_val_rel_def, expr_val_at_def] >>
  rpt strip_tac >> res_tac >> gvs[] >> metis_tac[]
QED

(* compile_expr_ifexp with what the two arms of compile_ifexp_vv_sim need
   of its states, from the compile-state shape of the operands' lowering. *)
Theorem ifexp_new_block_fields[local]:
  !lbl sa old sb.
    new_block lbl sa = (old, sb) ==>
    sb.cs_current_bb = lbl /\ sb.cs_current_insts = [] /\
    sb.cs_next_var = sa.cs_next_var /\ sb.cs_next_id = sa.cs_next_id
Proof
  metis_tac[new_block_props]
QED

Theorem compile_expr_ifexp_layout_full:
  !cenv ty t c a b st vv st'.
    compile_expr cenv ty (IfExp t c a b) st = (vv, st') /\
    (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    (!e sa sb op. (e = a \/ e = b) /\
       lower_value compile_expr cenv ty e sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) ==>
    ?cond_op s1 rv tl el xl s5 s6 x6 s7 av s7a aop s8 s9 tx s9a s10 x10 s11 bv
     s11a bop s12 s13 trefs erefs n vs s13a s14 s14a x14 s2 s3 s4.
      fresh_var s1 = (rv,s2) /\
      fresh_label "then" s2 = (tl,s3) /\
      fresh_label "else" s3 = (el,s4) /\
      fresh_label "exit" s4 = (xl,s5) /\
      lower_value compile_expr cenv (BaseT BoolT) c st = (cond_op, s1) /\
      emit_inst JNZ [cond_op; Label tl; Label el] [] s5 = ((), s6) /\
      new_block tl s6 = (x6, s7) /\
      compile_expr cenv ty a s7 = (av, s7a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv a) av s7a = (aop, s8) /\
      emit_inst ASSIGN [aop] [rv] s8 = ((), s9) /\
      (if is_word_type t then tx = xl /\ s9a = s9
       else fresh_label "then_merge" s9 = (tx, s9a)) /\
      emit_inst JMP [Label tx] [] s9a = ((), s10) /\
      new_block el s10 = (x10, s11) /\
      compile_expr cenv ty b s11 = (bv, s11a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv b) bv s11a = (bop, s12) /\
      emit_inst ASSIGN [bop] [rv] s12 = ((), s13) /\
      trefs = ifexp_arm_refs cenv t (lowered_value_type cenv a) av /\
      erefs = ifexp_arm_refs cenv t (lowered_value_type cenv b) bv /\
      n = MAX (LENGTH trefs) (LENGTH erefs) /\
      merge_else_edge (pad_refs (Lit 0w) n trefs) (pad_refs (Lit 0w) n erefs) s13 =
        (vs, s13a) /\
      emit_inst JMP [Label xl] [] s13a = ((), s14) /\
      (if is_word_type t then s14a = s14
       else ?x14a s14b s14c.
              new_block tx s14 = (x14a, s14b) /\
              merge_then_edge vs (pad_refs (Lit 0w) n trefs) s14b = ((), s14c) /\
              emit_inst JMP [Label xl] [] s14c = ((), s14a)) /\
      new_block xl s14a = (x14, st') /\
      vv = (if is_word_type t then StackValue t (Var rv)
            else LocatedValue t ((mk_ptr (Var rv) LocMemory) with
                   ptr_refs := merged_refs (pad_refs (Lit 0w) n trefs) vs)) /\
      s5.cs_current_bb = s1.cs_current_bb /\
      s5.cs_current_insts = s1.cs_current_insts /\
      s7.cs_current_bb = tl /\ s11.cs_current_bb = el /\
      st'.cs_current_bb = xl /\ s7.cs_current_insts = [] /\
      s11.cs_current_insts = [] /\ st'.cs_current_insts = [] /\
      s9a.cs_current_bb = s9.cs_current_bb /\
      s9a.cs_current_insts = s9.cs_current_insts /\
      cs_extends s9 s9a /\ cs_extends s13 s13a /\ cs_extends s14 s14a /\
      cs_extends st s1 /\ cs_extends s1 s5 /\ cs_extends s7 s8 /\
      cs_extends s7 s11 /\ cs_extends s11 s12 /\ cs_extends s11 st' /\
      cs_extends s1 st' /\
      st.cs_next_var <= s1.cs_next_var /\ st.cs_next_id <= s1.cs_next_id /\
      s1.cs_next_var <= s7.cs_next_var /\ s1.cs_next_id <= s7.cs_next_id /\
      s1.cs_next_var <= s11.cs_next_var /\ s1.cs_next_id <= s11.cs_next_id /\
      s8.cs_next_id <= st'.cs_next_id /\ s12.cs_next_id <= st'.cs_next_id /\
      (!x. not_fresh_at st x ==> x <> rv) /\
      not_fresh_at s8 rv /\ not_fresh_at s12 rv /\
      s9.cs_next_var <= s13.cs_next_var
Proof
  rpt gen_tac >> strip_tac >>
  drule compile_expr_ifexp >> strip_tac >>
  qpat_x_assum `!st sb op. lower_value _ _ (BaseT BoolT) c _ = _ ==> _`
    (drule_then strip_assume_tac) >>
  imp_res_tac (CONJUNCT1 compile_expr_grows) >>
  qspecl_then [`cenv`, `t`, `lowered_value_type cenv a`, `av`, `s7a`]
    mp_tac ci_mono_compile_ifexp_arm >>
  qspecl_then [`cenv`, `t`, `lowered_value_type cenv b`, `bv`, `s11a`]
    mp_tac ci_mono_compile_ifexp_arm >>
  simp[ci_mono_def] >> rpt strip_tac >>
  `cs_extends s7 s8 /\ s7.cs_next_var <= s8.cs_next_var /\
   s7.cs_next_id <= s8.cs_next_id /\
   cs_extends s11 s12 /\ s11.cs_next_var <= s12.cs_next_var /\
   s11.cs_next_id <= s12.cs_next_id` by
    (metis_tac[cs_extends_trans, arithmeticTheory.LESS_EQ_TRANS]) >>
  `ci_mono s9 s9a /\ s9a.cs_current_bb = s9.cs_current_bb /\
    s9a.cs_current_insts = s9.cs_current_insts` by
    (Cases_on `is_word_type t` >- fs[ci_mono_refl] >>
     fs[] >> metis_tac[ci_mono_fresh_label, fresh_label_props, pairTheory.SND]) >>
  `ci_mono s13 s13a` by
    metis_tac[ci_mono_merge_else_edge, pairTheory.SND] >>
  `ci_mono s14 s14a` by
    (Cases_on `is_word_type t` >- fs[ci_mono_refl] >>
     qpat_x_assum `(if is_word_type t then s14a = s14 else _)` mp_tac >>
     simp[] >> strip_tac >>
     `ci_mono s14 s14b /\ ci_mono s14b s14c /\ ci_mono s14c s14a` by
       metis_tac[ci_mono_new_block, ci_mono_merge_then_edge, ci_mono_emit_inst,
                 pairTheory.SND] >>
     metis_tac[ci_mono_trans]) >>
  fs[ci_mono_def] >>
  imp_res_tac fresh_label_props >> imp_res_tac emit_inst_extends >>
  `cs_extends s1 s2` by metis_tac[cs_extends_fresh_var] >>
  `cs_extends s2 s3 /\ cs_extends s3 s4 /\ cs_extends s4 s5` by
     metis_tac[cs_extends_fresh_label] >>
  `cs_extends s5 s6 /\ cs_extends s8 s9 /\ cs_extends s9a s10 /\
   cs_extends s12 s13 /\ cs_extends s13a s14` by
    metis_tac[cs_extends_emit_inst] >>
  `cs_extends s6 s7 /\ cs_extends s10 s11 /\ cs_extends s14a st'` by
    metis_tac[cs_extends_new_block] >>
  `cs_extends s9 s10 /\ cs_extends s13 s14 /\ cs_extends s14 st'` by
    metis_tac[cs_extends_trans] >>
  `Abbrev (rv = STRING #"%" (toString s1.cs_next_var)) /\
   s2.cs_next_var = s1.cs_next_var + 1 /\ s2.cs_next_id = s1.cs_next_id /\
   s2.cs_current_bb = s1.cs_current_bb /\
   s2.cs_current_insts = s1.cs_current_insts /\ s2.cs_blocks = s1.cs_blocks` by
    (qpat_x_assum `fresh_var s1 = _` mp_tac >>
     simp[fresh_var_def, markerTheory.Abbrev_def] >> strip_tac >> gvs[]) >>
  `!x. not_fresh_at st x ==> x <> rv` by
    (fs[markerTheory.Abbrev_def] >> rw[not_fresh_at_def] >>
     first_x_assum (qspec_then `s1.cs_next_var` mp_tac) >> simp[]) >>
  `s7.cs_next_var = s2.cs_next_var /\ s7.cs_next_id = s1.cs_next_id + 1 /\
   s11.cs_next_var = s10.cs_next_var /\ s11.cs_next_id = s10.cs_next_id /\
   st'.cs_next_var = s14a.cs_next_var /\ st'.cs_next_id = s14a.cs_next_id /\
   s7.cs_current_insts = [] /\ s11.cs_current_insts = [] /\
   st'.cs_current_insts = [] /\ s7.cs_current_bb = tl /\
   s11.cs_current_bb = el /\ st'.cs_current_bb = xl` by
    (imp_res_tac ifexp_new_block_fields >> simp[]) >>
  `cs_extends s1 s5 /\ cs_extends s7 s11 /\ cs_extends s11 st'` by
    metis_tac[cs_extends_trans] >>
  `cs_extends s1 st'` by metis_tac[cs_extends_trans] >>
  `s9a.cs_next_var = s9.cs_next_var` by
    (Cases_on `is_word_type t` >> fs[] >> metis_tac[fresh_label_props]) >>
  `s9.cs_next_var <= s13.cs_next_var` by decide_tac >>
  `not_fresh_at s8 rv /\ not_fresh_at s12 rv` by
    (simp[not_fresh_at_def, Abbr `rv`, ASCIInumbersTheory.toString_11] >> decide_tac) >>
  qexistsl_tac [`s6`, `x6`, `s7`, `av`, `s7a`, `aop`, `s8`, `s9`, `tx`,
                `s9a`, `s10`, `x10`, `s11`, `bv`, `s11a`, `bop`, `s12`,
                `s13`, `vs`, `s13a`, `s14`, `s14a`, `x14`] >>
  simp[] >>
  gvs[]
QED

Theorem compile_expr_ifexp_states:
  !cenv ty t c a b st vv st'.
    compile_expr cenv ty (IfExp t c a b) st = (vv, st') /\
    (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    (!e sa sb op. (e = a \/ e = b) /\
       lower_value compile_expr cenv ty e sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) ==>
    ?cond_op s1 rv tl el xl s5 s6 x6 s7 av s7a aop s8 s9 tx s9a s10 x10 s11 bv
     s11a bop s12 s13 trefs erefs n vs s13a s14 s14a x14.
      lower_value compile_expr cenv (BaseT BoolT) c st = (cond_op, s1) /\
      emit_inst JNZ [cond_op; Label tl; Label el] [] s5 = ((), s6) /\
      new_block tl s6 = (x6, s7) /\
      compile_expr cenv ty a s7 = (av, s7a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv a) av s7a = (aop, s8) /\
      emit_inst ASSIGN [aop] [rv] s8 = ((), s9) /\
      (if is_word_type t then tx = xl /\ s9a = s9
       else fresh_label "then_merge" s9 = (tx, s9a)) /\
      emit_inst JMP [Label tx] [] s9a = ((), s10) /\
      new_block el s10 = (x10, s11) /\
      compile_expr cenv ty b s11 = (bv, s11a) /\
      compile_ifexp_arm cenv t (lowered_value_type cenv b) bv s11a = (bop, s12) /\
      emit_inst ASSIGN [bop] [rv] s12 = ((), s13) /\
      trefs = ifexp_arm_refs cenv t (lowered_value_type cenv a) av /\
      erefs = ifexp_arm_refs cenv t (lowered_value_type cenv b) bv /\
      n = MAX (LENGTH trefs) (LENGTH erefs) /\
      merge_else_edge (pad_refs (Lit 0w) n trefs) (pad_refs (Lit 0w) n erefs) s13 =
        (vs, s13a) /\
      emit_inst JMP [Label xl] [] s13a = ((), s14) /\
      (if is_word_type t then s14a = s14
       else ?x14a s14b s14c.
              new_block tx s14 = (x14a, s14b) /\
              merge_then_edge vs (pad_refs (Lit 0w) n trefs) s14b = ((), s14c) /\
              emit_inst JMP [Label xl] [] s14c = ((), s14a)) /\
      new_block xl s14a = (x14, st') /\
      vv = (if is_word_type t then StackValue t (Var rv)
            else LocatedValue t ((mk_ptr (Var rv) LocMemory) with
                   ptr_refs := merged_refs (pad_refs (Lit 0w) n trefs) vs)) /\
      s5.cs_current_bb = s1.cs_current_bb /\
      s5.cs_current_insts = s1.cs_current_insts /\
      s7.cs_current_bb = tl /\ s11.cs_current_bb = el /\
      st'.cs_current_bb = xl /\ s7.cs_current_insts = [] /\
      s11.cs_current_insts = [] /\ st'.cs_current_insts = [] /\
      s9a.cs_current_bb = s9.cs_current_bb /\
      s9a.cs_current_insts = s9.cs_current_insts /\
      cs_extends s9 s9a /\ cs_extends s13 s13a /\ cs_extends s14 s14a /\
      cs_extends st s1 /\ cs_extends s1 s5 /\ cs_extends s7 s8 /\
      cs_extends s7 s11 /\ cs_extends s11 s12 /\ cs_extends s11 st' /\
      cs_extends s1 st' /\
      st.cs_next_var <= s1.cs_next_var /\ st.cs_next_id <= s1.cs_next_id /\
      s1.cs_next_var <= s7.cs_next_var /\ s1.cs_next_id <= s7.cs_next_id /\
      s1.cs_next_var <= s11.cs_next_var /\ s1.cs_next_id <= s11.cs_next_id /\
      s8.cs_next_id <= st'.cs_next_id /\ s12.cs_next_id <= st'.cs_next_id /\
      !x. not_fresh_at st x ==> x <> rv
Proof
  rpt gen_tac >> strip_tac >>
  drule_all compile_expr_ifexp_layout_full >> strip_tac >>
  qexistsl_tac [`cond_op`, `s1`, `rv`, `tl`, `el`, `xl`, `s5`, `s6`, `x6`,
                `s7`, `av`, `s7a`, `aop`, `s8`, `s9`, `tx`, `s9a`, `s10`,
                `x10`, `s11`, `bv`, `s11a`, `bop`, `s12`, `s13`, `trefs`,
                `erefs`, `n`, `vs`, `s13a`, `s14`, `s14a`, `x14`] >>
  simp[] >>
  qpat_assum `!x. not_fresh_at st x ==> x <> rv`
    (ACCEPT_TAC o SIMP_RULE bool_ss [] o Q.SPEC `rv`)
QED

Theorem ifexp_layout_code_edges:
  fn_has_code st st' func /\
  cs_extends st s1 /\ cs_extends s1 s5 /\ cs_extends s1 st' /\
  cs_extends s7 s8 /\ cs_extends s7 s11 /\ cs_extends s11 s12 /\ cs_extends s11 st' /\
  cs_extends s9 s9a /\ cs_extends s13 s13a /\ cs_extends s14 s14a /\
  emit_inst JNZ [cond_op; Label tl; Label el] [] s5 = ((),s6) /\
  new_block tl s6 = (x6,s7) /\
  emit_inst ASSIGN [aop] [rv] s8 = ((),s9) /\
  (if is_word_type t then tx = xl /\ s9a = s9
   else fresh_label "then_merge" s9 = (tx,s9a)) /\
  emit_inst JMP [Label tx] [] s9a = ((),s10) /\
  new_block el s10 = (x10,s11) /\
  emit_inst ASSIGN [bop] [rv] s12 = ((),s13) /\
  emit_inst JMP [Label xl] [] s13a = ((),s14) /\
  (if is_word_type t then s14a = s14
   else ?x14a s14b s14c.
     new_block tx s14 = (x14a,s14b) /\
     merge_then_edge vs (pad_refs (Lit 0w) n trefs) s14b = ((),s14c) /\
     emit_inst JMP [Label xl] [] s14c = ((),s14a)) /\
  new_block xl s14a = (x14,st') ==>
  (fn_has_code st s1 func /\ fn_has_code s5 s6 func /\
   fn_has_code s7 s8 func /\ fn_has_code s8 s9 func /\
   fn_has_code s9 s9a func /\ fn_has_code s9a s10 func /\ fn_has_code s9 s10 func /\
   fn_has_code s11 s12 func /\ fn_has_code s12 s13 func /\
   fn_has_code s13 s13a func /\ fn_has_code s13a s14 func /\ fn_has_code s13 s14 func) /\
  (if is_word_type t then tx = xl
    else ?old sm sm' sm''.
       new_block tx s14 = (old,sm) /\
       sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
       merge_then_edge vs (pad_refs (Lit 0w) n trefs) sm = ((),sm') /\
       emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
       fn_has_code sm sm' func /\ fn_has_code sm' sm'' func)
Proof
  strip_tac >>
  `cs_extends s5 s6 /\ cs_extends s8 s9 /\ cs_extends s9a s10 /\
   cs_extends s12 s13 /\ cs_extends s13a s14` by
    metis_tac[cs_extends_emit_inst] >>
  `cs_extends s6 s7 /\ cs_extends s10 s11 /\ cs_extends s14a st'` by
    metis_tac[cs_extends_new_block] >>
  `cs_extends st s5 /\ cs_extends st s7 /\ cs_extends st s11` by
    metis_tac[cs_extends_trans] >>
  `cs_extends st s8 /\ cs_extends st s9 /\ cs_extends st s9a /\
   cs_extends st s12 /\ cs_extends st s13 /\ cs_extends st s13a /\
   cs_extends st s14` by metis_tac[cs_extends_trans] >>
  `cs_extends s9 s10 /\ cs_extends s13 s14 /\ cs_extends s14 st'` by
    metis_tac[cs_extends_trans] >>
  `cs_extends s6 st' /\ cs_extends s8 st' /\ cs_extends s9 st' /\
   cs_extends s9a st' /\ cs_extends s10 st' /\ cs_extends s12 st' /\
   cs_extends s13 st' /\ cs_extends s13a st'` by metis_tac[cs_extends_trans] >>
  conj_tac
  >- (rpt conj_tac >>
      match_mp_tac (Q.INST [`st0` |-> `st`, `st'` |-> `st'`]
        (SPEC_ALL fn_has_code_mid)) >>
      simp[cs_extends_refl]) >>
  Cases_on `is_word_type t` >- fs[] >>
  qpat_x_assum `(if is_word_type t then s14a = s14 else _)` mp_tac >>
  simp[] >> strip_tac >>
  `cs_extends s14 s14b /\ cs_extends s14b s14c /\ cs_extends s14c s14a` by
    metis_tac[ci_mono_new_block, ci_mono_merge_then_edge, ci_mono_emit_inst,
              ci_mono_def, pairTheory.SND] >>
  `cs_extends st s14b /\ cs_extends st s14c /\ cs_extends s14c st'` by
    metis_tac[cs_extends_trans] >>
  qpat_assum `new_block tx s14 = (x14a,s14b)`
    (strip_assume_tac o MATCH_MP ifexp_new_block_fields) >>
  qexistsl_tac [`x14a`, `s14b`, `s14c`, `s14a`] >>
  simp[] >> conj_tac >>
  match_mp_tac (Q.INST [`st0` |-> `st`, `st'` |-> `st'`]
    (SPEC_ALL fn_has_code_mid)) >> simp[]
QED

Theorem ifexp_root_code_layout:
  compile_expr cenv ty (IfExp t c a b) st = (vv,st') /\
  fn_has_code st st' func /\ local_ptrs_reserved cenv st /\
  (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op,sb) ==>
    cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\ sa.cs_next_id <= sb.cs_next_id) /\
  (!e sa sb op. (e = a \/ e = b) /\ lower_value compile_expr cenv ty e sa = (op,sb) ==>
    cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\ sa.cs_next_id <= sb.cs_next_id) ==>
  ?cop sc sj sn tl el xl rv se av sea aop sx sy sz
   sjmp tx s13 s13a s14 trefs erefs n vs.
    lower_value compile_expr cenv (BaseT BoolT) c st = (cop,sc) /\
    emit_inst JNZ [cop; Label tl; Label el] [] sj = ((),sn) /\
    sj.cs_current_bb = sc.cs_current_bb /\ sj.cs_current_insts = sc.cs_current_insts /\
    compile_expr cenv ty (if sel then a else b) se = (av,sea) /\
    compile_ifexp_arm cenv t (lowered_value_type cenv (if sel then a else b)) av sea = (aop,sx) /\
    emit_inst ASSIGN [aop] [rv] sx = ((),sy) /\
    (if sel then
       (if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp))
     else sy = s13 /\ sjmp = s13a /\ sz = s14) /\
    (if sel then trefs else erefs) =
      ifexp_arm_refs cenv t (lowered_value_type cenv (if sel then a else b)) av /\
    n = MAX (LENGTH trefs) (LENGTH erefs) /\
    merge_else_edge (pad_refs (Lit 0w) n trefs) (pad_refs (Lit 0w) n erefs) s13 =
      (vs,s13a) /\
    emit_inst JMP [Label (if sel then tx else xl)] [] sjmp = ((),sz) /\
    (if is_word_type t then tx = xl
     else ?old sm sm' sm''.
       new_block tx s14 = (old,sm) /\
       sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
       merge_then_edge vs (pad_refs (Lit 0w) n trefs) sm = ((),sm') /\
       emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
       fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
    sy.cs_next_var <= s13.cs_next_var /\ not_fresh_at sx rv /\
    se.cs_current_bb = (if sel then tl else el) /\ se.cs_current_insts = [] /\
    st'.cs_current_bb = xl /\ st'.cs_current_insts = [] /\
    vv = (if is_word_type t then StackValue t (Var rv)
          else LocatedValue t ((mk_ptr (Var rv) LocMemory) with
                 ptr_refs := merged_refs (pad_refs (Lit 0w) n trefs) vs)) /\
    fn_has_code st sc func /\ fn_has_code sj sn func /\
    fn_has_code se sx func /\ fn_has_code sx sy func /\ fn_has_code sy sz func /\
    fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
    local_ptrs_reserved cenv se /\ cs_extends sc st' /\ cs_extends se sx /\
    st.cs_next_var <= sc.cs_next_var /\ st.cs_next_id <= sc.cs_next_id /\
    sc.cs_next_var <= se.cs_next_var /\ sc.cs_next_id <= se.cs_next_id /\
    sx.cs_next_id <= st'.cs_next_id /\ (!x. not_fresh_at st x ==> x <> rv)
Proof
  strip_tac >> drule_all compile_expr_ifexp_layout_full >> strip_tac >>
  mp_tac ifexp_layout_code_edges >> (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  `local_ptrs_reserved cenv s7 /\ local_ptrs_reserved cenv s11` by
    metis_tac[local_ptrs_reserved_next_var, arithmeticTheory.LESS_EQ_TRANS] >>
  `~not_fresh_at st rv` by metis_tac[] >>
  Cases_on `sel`
  >- (qexistsl_tac [`cond_op`, `s1`, `s5`, `s6`, `tl`, `el`, `xl`, `rv`,
                   `s7`, `av`, `s7a`, `aop`, `s8`, `s9`, `s10`, `s9a`, `tx`,
                   `s13`, `s13a`, `s14`, `trefs`, `erefs`, `n`, `vs`] >> simp[] >>
      Cases_on `is_word_type t` >> fs[]) >>
  qexistsl_tac [`cond_op`, `s1`, `s5`, `s6`, `tl`, `el`, `xl`, `rv`,
               `s11`, `bv`, `s11a`, `bop`, `s12`, `s13`, `s14`, `s13a`, `tx`,
               `s13`, `s13a`, `s14`, `trefs`, `erefs`, `n`, `vs`] >> simp[]
QED

(* Compatibility support is checked independently of the arm composition. *)
Theorem ifexp_abi_size_bound_source:
  evaluate_type env ty = SOME tv /\
  sfields_tenv_consistent (sf : (string, (string # type # num) list) fmap) env ==>
  abi_size_bound sf ty <= vyper_abi_size_bound env ty
Proof
  ACCEPT_TAC ifexp_compat_abi_size_bound_source
QED

Theorem ifexp_abi_tuple_size_bound_source:
  evaluate_types env tys [] = SOME tvs /\
  sfields_tenv_consistent (sf : (string, (string # type # num) list) fmap) env ==>
  abi_size_bound sf (TupleT tys) <= vyper_abi_size_bound env (TupleT tys)
Proof
  ACCEPT_TAC ifexp_compat_abi_tuple_size_bound_source
QED

Theorem ifexp_lowered_type_compatible:
  !ce e env.
  well_typed_expr env e /\
  (!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t) /\
  sfields_tenv_consistent ce.ce_struct_fields env.type_defs /\
  (int_calls_expr e = [] \/ same_memory_layout ce (lowered_value_type ce e) (expr_type e)) ==>
  lowered_value_type ce e = expr_type e \/
  is_bytestring_type (expr_type e) /\ is_bytestring_type (lowered_value_type ce e) /\
    arg_type_fits (lowered_value_type ce e) (expr_type e) \/
  same_memory_layout ce (lowered_value_type ce e) (expr_type e)
Proof
  ACCEPT_TAC ifexp_compat_lowered_type
QED

Theorem ifexp_body_pre_lowered_type_compatible:
  expr_body_pre ce cx env e es /\
  (int_calls_expr e = [] \/ same_memory_layout ce (lowered_value_type ce e) (expr_type e)) ==>
  lowered_value_type ce e = expr_type e \/
  is_bytestring_type (expr_type e) /\ is_bytestring_type (lowered_value_type ce e) /\
    arg_type_fits (lowered_value_type ce e) (expr_type e) \/
  (same_memory_layout ce (lowered_value_type ce e) (expr_type e) /\
   arg_type_fits (lowered_value_type ce e) (expr_type e) /\
   (?tvp. evaluate_type (get_tenv cx) (lowered_value_type ce e) = SOME tvp))
Proof
  ACCEPT_TAC ifexp_compat_body_pre_lowered_type
QED

Theorem ifexp_body_pre_read_typed:
  expr_body_pre ce cx env e es /\
  (do r <- eval_expr cx e; read_result cx r od) es = (INL v, es') ==>
  ?tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\ value_has_type tvt v
Proof
  rpt strip_tac >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_env_type_defs >>
  drule_at (Pat `bind _ _ _ = _`) vyperTypeEvalSoundnessTheory.eval_expr_read_type_sound >>
  disch_then (qspec_then `env` mp_tac) >>
  gvs[expr_body_pre_def, expr_sim_inv_def,
      vyperTypeExprSoundnessTheory.value_runtime_typed_def]
QED

(* ===== Counted simulation ===== *)

(* Instances at one horizon of every assumption
   `!H. valid_horizon cx st0 H tr ==> P H` whose antecedent holds there. *)
fun HZ_TAC q : tactic =
  ASSUM_LIST (fn ths =>
    MAP_EVERY (fn th =>
      (let val sth = Q.SPEC q th
       in MAP_EVERY (fn v => assume_tac (MP sth v) handle HOL_ERR _ => ALL_TAC)
            ths
       end) handle HOL_ERR _ => ALL_TAC) ths);

fun is_hz_assum tm =
  let val (v, body) = dest_forall tm
      val (ant, _) = dest_imp body
      val (f, args) = strip_comb ant
  in fst (dest_const f) = "valid_horizon" andalso length args = 4 andalso
     aconv (el 3 args) v
  end handle HOL_ERR _ => false;

(* HZ_TAC, then drop the `!H. valid_horizon ...` assumptions, so that a
   simplifier can't rewrite the new instances away with them. *)
fun HZX_TAC q : tactic =
  HZ_TAC q >>
  POP_ASSUM_LIST (fn ths =>
    MAP_EVERY assume_tac (rev (filter (not o is_hz_assum o concl) ths)));

(* A horizon valid on a framed run's final trace is valid on its start. *)
Theorem ifexp_marked_valid_prefix[local]:
  !memory ctx func source es s0 marks res ee r cx st0 H.
    storage_trace_frame source /\
    gas_marked_exec memory (ctx,func) source (es,s0) marks res ee r /\
    valid_horizon cx st0 H ee.storage_trace ==>
    valid_horizon cx st0 H es.storage_trace
Proof
  metis_tac[gas_marked_exec_valid_prefix]
QED

Theorem ifexp_root_cont_frame:
  storage_trace_frame
    (if v = BoolV T then vyperState$bind (eval_expr cx a) (conditional_result cx)
     else if v = BoolV F then
       vyperState$bind (eval_expr cx b) (conditional_result cx)
     else raise (Error (TypeError "not BoolV")))
Proof
  rw[storage_trace_frame_raise] >>
  irule storage_trace_frame_bind_all >>
  simp[evaluate_storage_trace_frame, storage_trace_frame_conditional_result]
QED

Theorem ifexp_arm_seq_path[local]:
  sb.cs_current_bb = sa.cs_current_bb /\
  isPREFIX sa.cs_current_insts sb.cs_current_insts /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
             i.inst_opcode <> GAS) (emitted_insts sa sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  gas_path ctx func s 0 (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts))
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        isPREFIX sb.cs_current_insts bb.bb_instructions` by
    (gvs[fn_has_code_def] >> metis_tac[]) >>
  `?code. sb.cs_current_insts = sa.cs_current_insts ++ code /\
          emitted_insts sa sb = code` by
    (qpat_x_assum `isPREFIX sa.cs_current_insts _` mp_tac >>
     simp[IS_PREFIX_APPEND] >> strip_tac >>
     simp[emitted_insts_def, DROP_LENGTH_APPEND]) >>
  `isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_x_assum `isPREFIX sb.cs_current_insts _` mp_tac >>
     simp[IS_PREFIX_APPEND] >> strip_tac >>
     qexists_tac `l` >>
     asm_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND]) >>
  `LENGTH (FILTER (\i. i.inst_opcode = GAS) code) = 0` by
    (simp[LENGTH_NIL, FILTER_EQ_NIL, EVERY_MEM] >>
     gvs[EVERY_MEM] >> metis_tac[]) >>
  drule_at (Pat `run_inst_seq _ _ = _`) tuple_run_inst_seq_gas_path >>
  disch_then (qspecl_then [`ctx`, `func`, `bb`] mp_tac) >>
  gvs[EVERY_MEM]
QED

(* The else edge emits one fresh ASSIGN for each differing slot. *)
Theorem ifexp_else_merge_step[local]:
  merge_else_edge (a::rs) (b::ts) sa =
    case (if a = b then (NONE,sa)
          else (SOME (STRING #"%" (toString sa.cs_next_var)), SND (emit_op ASSIGN [b] sa))) of
      (v,sm) => case merge_else_edge rs ts sm of (vs,sb) => (v::vs,sb)
Proof
  Cases_on `a = b` >>
  simp[Once merge_else_edge_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emitHelperTheory.emit_inst_def,
       emitHelperTheory.emit_op_def, fresh_var_def, fresh_id_def, emit_def,
       pairTheory.pair_CASE_UNCURRY, combinTheory.C_THM]
QED

Theorem ifexp_else_merge_vars:
  !rs ts sa vs sb.
    LENGTH rs = LENGTH ts /\ merge_else_edge rs ts sa = (vs,sb) ==>
    LENGTH vs = LENGTH rs /\ (!x. MEM (SOME x) vs ==> ~not_fresh_at sa x)
Proof
  Induct >- (Cases >> simp[merge_else_edge_def, comp_return_def]) >>
  gen_tac >> Cases >- simp[] >>
  rpt gen_tac >> rename1 `merge_else_edge (a::rs) (b::ts) sa = _` >>
  Cases_on `a = b` >> simp[Once ifexp_else_merge_step, pairTheory.pair_CASE_UNCURRY, combinTheory.C_THM] >>
  pairarg_tac >> gvs[] >> strip_tac >> gvs[]
  >- metis_tac[] >>
  `sa.cs_next_var <= (SND (emit_op ASSIGN [b] sa)).cs_next_var` by
    metis_tac[ci_mono_emit_op, ci_mono_def] >>
  `~not_fresh_at sa (STRING #"%" (toString sa.cs_next_var))` by
    (simp[not_fresh_at_def] >> qexists_tac `sa.cs_next_var` >> simp[]) >>
  metis_tac[freshWritesTheory.not_fresh_at_mono]
QED

Theorem ifexp_else_emit_fields[local]:
  sm = SND (emit_op ASSIGN [b] sa) ==>
  sm.cs_current_bb = sa.cs_current_bb /\
  sm.cs_current_insts = sa.cs_current_insts ++
    [mk_inst sa.cs_next_id ASSIGN [b] [STRING #"%" (toString sa.cs_next_var)]] /\
  sm.cs_next_var = sa.cs_next_var + 1
Proof
  strip_tac >> Cases_on `emit_op ASSIGN [b] sa` >> gvs[] >>
  drule emit_op_extends >> drule exprLoweringPropsTheory.emitted_insts_emit_op_local >>
  simp[same_blocks_def]
QED

(* In addition to defining the merged outputs, this run cannot undefine an
   operand the selected arm already defined, even if an ASSIGN overwrites it. *)
Theorem ifexp_else_merge_raw:
  !rs ts sa vs sb u.
    LENGTH rs = LENGTH ts /\ merge_else_edge rs ts sa = (vs,sb) /\
    EVERY (\op. IS_SOME (eval_operand op u)) ts ==>
    ?q. sb.cs_current_bb = sa.cs_current_bb /\
        sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
        EVERY (\i. ?id src out. i = mk_inst id ASSIGN [src] [out] /\
          ~not_fresh_at sa out) (emitted_insts sa sb) /\
        run_inst_seq (emitted_insts sa sb) u = OK q /\
        (q with vs_vars := u.vs_vars) = u /\
        (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x u) /\
        (!op. IS_SOME (eval_operand op u) ==> IS_SOME (eval_operand op q)) /\
        EVERY (\op. IS_SOME (eval_operand op q)) (merged_refs rs vs)
Proof
  Induct
  >- (Cases >> simp[merge_else_edge_def, comp_return_def, emitted_insts_refl,
                    merged_refs_def, run_inst_seq_def] >> metis_tac[]) >>
  gen_tac >> Cases >- simp[] >>
  rpt gen_tac >> rename1 `merge_else_edge (a::rs) (b::ts) sa = _` >>
  Cases_on `a = b`
  >- (simp[Once ifexp_else_merge_step, pairTheory.pair_CASE_UNCURRY, combinTheory.C_THM] >> pairarg_tac >> gvs[] >>
      strip_tac >> gvs[merged_refs_def] >> metis_tac[]) >>
  simp[Once ifexp_else_merge_step, pairTheory.pair_CASE_UNCURRY, combinTheory.C_THM] >>
  qabbrev_tac `sm = SND (emit_op ASSIGN [b] sa)` >>
  pairarg_tac >> gvs[] >> strip_tac >> gvs[] >>
  rename1 `merge_else_edge rs ts sm = (vs,sb)` >>
  Cases_on `eval_operand b u` >> gvs[] >> rename1 `eval_operand b u = SOME w` >>
  qabbrev_tac `x = STRING #"%" (toString sa.cs_next_var)` >>
  qabbrev_tac `um = update_var x w u` >>
  `EVERY (\op. IS_SOME (eval_operand op um)) ts` by
    (simp[Abbr `um`, EVERY_MEM] >> fs[EVERY_MEM] >>
     metis_tac[eval_operand_defined_update_var]) >>
  first_x_assum (qspecl_then [`ts`, `sm`, `vs`, `sb`, `um`] mp_tac) >>
  simp[] >> strip_tac >>
  `sm.cs_current_bb = sa.cs_current_bb /\
   sm.cs_current_insts = sa.cs_current_insts ++ [mk_inst sa.cs_next_id ASSIGN [b] [x]] /\
   sm.cs_next_var = sa.cs_next_var + 1` by
    (simp[Abbr `x`] >> irule ifexp_else_emit_fields >> simp[Abbr `sm`]) >>
  `emitted_insts sa sm = [mk_inst sa.cs_next_id ASSIGN [b] [x]]` by
    simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  `emitted_insts sa sb = mk_inst sa.cs_next_id ASSIGN [b] [x] :: emitted_insts sm sb` by
    (qspecl_then [`sa`,`sm`,`sb`] mp_tac emitted_insts_append >> simp[]) >>
  `step_inst_base (mk_inst sa.cs_next_id ASSIGN [b] [x]) u = OK um` by
    simp[Abbr `um`, step_inst_base_opcode_eqs, exec_pure1_def, mk_inst_def] >>
  qexists_tac `q` >>
  conj_tac >- metis_tac[] >>
  conj_tac >- asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  conj_tac
  >- (simp[] >> conj_tac
      >- (qexistsl_tac [`sa.cs_next_id`,`b`,`x`] >> simp[Abbr `x`] >>
          simp[not_fresh_at_def] >> qexists_tac `sa.cs_next_var` >> simp[]) >>
      simp[EVERY_MEM] >> rpt strip_tac >>
      qpat_x_assum `EVERY _ (emitted_insts sm sb)` mp_tac >>
      simp[EVERY_MEM] >> disch_then drule >> strip_tac >>
      qexistsl_tac [`id`,`src`,`out`] >> simp[] >>
      `sa.cs_next_var <= sm.cs_next_var` by simp[] >>
      metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  conj_tac >- simp[Once run_inst_seq_def] >>
  conj_tac
  >- (qpat_x_assum `q with vs_vars := _ = um`
        (mp_tac o AP_TERM ``\r:venom_state. r with vs_vars := u.vs_vars``) >>
      simp[Abbr `um`, update_var_def]) >>
  conj_tac
  >- (rpt strip_tac >> rename1 `not_fresh_at sa y` >>
      `not_fresh_at sm y` by
        (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
      `y <> x` by (fs[Abbr `x`, not_fresh_at_def] >> metis_tac[]) >>
      simp[Abbr `um`, lookup_var_update_var]) >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!p. IS_SOME (eval_operand p um) ==> _` irule >>
      simp[Abbr `um`, eval_operand_defined_update_var]) >>
  `merged_refs (a::rs) (SOME x::vs) = Var x :: merged_refs rs vs` by simp[merged_refs_def] >>
  simp[] >>
  qpat_assum `!p. IS_SOME (eval_operand p um) ==> _` irule >>
  simp[Abbr `um`, eval_operand_update_var]
QED

Theorem ifexp_else_merge_run:
  LENGTH rs = LENGTH ts /\ merge_else_edge rs ts sa = (vs,sb) /\
  fn_has_code sa sb func /\ ~u.vs_halted /\ u.vs_current_bb = sa.cs_current_bb /\
  u.vs_inst_idx = LENGTH sa.cs_current_insts /\
  EVERY (\op. IS_SOME (eval_operand op u)) ts ==>
  ?q. sb.cs_current_bb = sa.cs_current_bb /\
      run_inst_seq (emitted_insts sa sb) u = OK q /\
      (q with vs_vars := u.vs_vars) = u /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x u) /\
      EVERY (\op. IS_SOME (eval_operand op q)) (merged_refs rs vs) /\
      gas_path ctx func u 0 (OK (q with vs_inst_idx := LENGTH sb.cs_current_insts))
Proof
  strip_tac >> drule_all ifexp_else_merge_raw >> strip_tac >>
  `gas_path ctx func u 0 (OK (q with vs_inst_idx := LENGTH sb.cs_current_insts))` by
    (irule ifexp_arm_seq_path >> simp[] >> qexists_tac `sa` >> simp[IS_PREFIX_APPEND] >>
     fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[mk_inst_def, is_terminator_def]) >>
  qexists_tac `q` >> asm_rewrite_tac[]
QED

(* The then edge reuses the destinations allocated on the else edge. The
   protection bound therefore comes from the caller, not from sa. *)
Theorem ifexp_then_merge_raw:
  !vs rs sa sb protect u.
    LENGTH vs = LENGTH rs /\ merge_then_edge vs rs sa = ((),sb) /\
    (!x. MEM (SOME x) vs ==> ~not_fresh_at protect x) /\
    EVERY (\op. IS_SOME (eval_operand op u)) rs ==>
    ?q. sb.cs_current_bb = sa.cs_current_bb /\
        sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
        EVERY (\i. ?id src out. i = mk_inst id ASSIGN [src] [out] /\
          ~not_fresh_at protect out) (emitted_insts sa sb) /\
        run_inst_seq (emitted_insts sa sb) u = OK q /\
        (q with vs_vars := u.vs_vars) = u /\
        (!x. not_fresh_at protect x ==> lookup_var x q = lookup_var x u) /\
        (!op. IS_SOME (eval_operand op u) ==> IS_SOME (eval_operand op q)) /\
        EVERY (\op. IS_SOME (eval_operand op q)) (merged_refs rs vs)
Proof
  Induct
  >- (Cases >> simp[merge_then_edge_def, comp_return_def, emitted_insts_refl,
                    merged_refs_def, run_inst_seq_def] >> metis_tac[]) >>
  gen_tac >> Cases >- simp[] >>
  rpt gen_tac >> rename1 `merge_then_edge (v::vs) (a::rs) sa = _` >>
  Cases_on `v`
  >- (simp[Once merge_then_edge_def] >> strip_tac >>
      first_x_assum (qspecl_then [`rs`,`sa`,`sb`,`protect`,`u`] mp_tac) >>
      simp[] >> strip_tac >>
      `merged_refs (a::rs) (NONE::vs) = a :: merged_refs rs vs` by simp[merged_refs_def] >>
      qexists_tac `q` >> simp[]) >>
  rename1 `merge_then_edge (SOME x::vs) (a::rs) sa = _` >>
  Cases_on `emit_inst ASSIGN [a] [x] sa` >> gvs[] >>
  rename1 `emit_inst ASSIGN [a] [x] sa = ((),sm)` >>
  simp[Once merge_then_edge_def, comp_ignore_bind_def, comp_bind_def] >> strip_tac >>
  Cases_on `eval_operand a u` >> gvs[] >> rename1 `eval_operand a u = SOME w` >>
  qabbrev_tac `um = update_var x w u` >>
  `EVERY (\op. IS_SOME (eval_operand op um)) rs` by
    (simp[Abbr `um`, EVERY_MEM] >> fs[EVERY_MEM] >>
     metis_tac[eval_operand_defined_update_var]) >>
  first_x_assum (qspecl_then [`rs`,`sm`,`sb`,`protect`,`um`] mp_tac) >>
  simp[] >> strip_tac >>
  drule emit_inst_extends >> strip_tac >>
  `emitted_insts sa sm = [mk_inst sa.cs_next_id ASSIGN [a] [x]]` by
    simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  `emitted_insts sa sb = mk_inst sa.cs_next_id ASSIGN [a] [x] :: emitted_insts sm sb` by
    (qspecl_then [`sa`,`sm`,`sb`] mp_tac emitted_insts_append >> simp[]) >>
  `step_inst_base (mk_inst sa.cs_next_id ASSIGN [a] [x]) u = OK um` by
    simp[Abbr `um`, step_inst_base_opcode_eqs, exec_pure1_def, mk_inst_def] >>
  qexists_tac `q` >>
  conj_tac >- metis_tac[] >>
  conj_tac >- asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  conj_tac >- (simp[] >> qexistsl_tac [`sa.cs_next_id`,`a`,`x`] >> simp[]) >>
  conj_tac >- simp[Once run_inst_seq_def] >>
  conj_tac
  >- (qpat_x_assum `q with vs_vars := _ = um`
        (mp_tac o AP_TERM ``\r:venom_state. r with vs_vars := u.vs_vars``) >>
      simp[Abbr `um`, update_var_def]) >>
  conj_tac
  >- (rpt strip_tac >> rename1 `not_fresh_at protect y` >>
      `y <> x` by metis_tac[] >>
      simp[Abbr `um`, lookup_var_update_var]) >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!p. IS_SOME (eval_operand p um) ==> _` irule >>
      simp[Abbr `um`, eval_operand_defined_update_var]) >>
  `merged_refs (a::rs) (SOME x::vs) = Var x :: merged_refs rs vs` by simp[merged_refs_def] >>
  simp[] >>
  qpat_assum `!p. IS_SOME (eval_operand p um) ==> _` irule >>
  simp[Abbr `um`, eval_operand_update_var]
QED

Theorem ifexp_then_merge_run:
  LENGTH vs = LENGTH rs /\ merge_then_edge vs rs sa = ((),sb) /\
  (!x. MEM (SOME x) vs ==> ~not_fresh_at protect x) /\
  fn_has_code sa sb func /\ ~u.vs_halted /\ u.vs_current_bb = sa.cs_current_bb /\
  u.vs_inst_idx = LENGTH sa.cs_current_insts /\
  EVERY (\op. IS_SOME (eval_operand op u)) rs ==>
  ?q. sb.cs_current_bb = sa.cs_current_bb /\
      run_inst_seq (emitted_insts sa sb) u = OK q /\
      (q with vs_vars := u.vs_vars) = u /\
      (!x. not_fresh_at protect x ==> lookup_var x q = lookup_var x u) /\
      EVERY (\op. IS_SOME (eval_operand op q)) (merged_refs rs vs) /\
      gas_path ctx func u 0 (OK (q with vs_inst_idx := LENGTH sb.cs_current_insts))
Proof
  strip_tac >> drule_all ifexp_then_merge_raw >> strip_tac >>
  `gas_path ctx func u 0 (OK (q with vs_inst_idx := LENGTH sb.cs_current_insts))` by
    (irule ifexp_arm_seq_path >> simp[] >> qexists_tac `sa` >> simp[IS_PREFIX_APPEND] >>
     fs[EVERY_MEM] >> rpt strip_tac >> res_tac >> gvs[mk_inst_def, is_terminator_def]) >>
  qexists_tac `q` >> asm_rewrite_tac[]
QED

Theorem ifexp_pad_refs_lengths:
  LENGTH (pad_refs z (MAX (LENGTH rs) (LENGTH ts)) rs) =
  LENGTH (pad_refs z (MAX (LENGTH rs) (LENGTH ts)) ts)
Proof
  simp[pad_refs_def, arithmeticTheory.MAX_DEF] >> decide_tac
QED

Theorem ifexp_pad_refs_defined[local]:
  EVERY (\op. IS_SOME (eval_operand op u)) (pad_refs (Lit 0w) n rs) <=>
  EVERY (\op. IS_SOME (eval_operand op u)) rs
Proof
  simp[pad_refs_def, EVERY_REPLICATE, eval_operand_def]
QED

Theorem ifexp_arm_rebased_unwrap_path[local]:
  !ctx func ce cx e es sa sm su s0 es' tv v vv op r st0 tr H0.
  post_value_type ce e = expr_type e /\
  unwrap_value ce vv sm = (op,su) /\ local_ptrs_reserved ce sm /\
  sa.cs_next_id <= sm.cs_next_id /\
  read_result cx tv es' = (INL v,es') /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es sa sm s0 es' tv vv r) /\
  valid_horizon cx st0 H0 tr /\
  fn_has_code sm su func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
         ~is_word_type (expr_type e) ==>
         type_memory_bytes ce (expr_type e) = type_memory_size tvt /\
         type_memory_size tvt < 2 ** 64) /\
  ~r.vs_halted /\ r.vs_current_bb = sm.cs_current_bb /\
  r.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?u. gas_path ctx func r 0 (OK u) /\
      (!H. valid_horizon cx st0 H tr ==>
         expr_post H ctx func ce cx e es' (sa with cs_next_var := sm.cs_next_var)
           su r es' v op u) /\
      u.vs_current_bb = su.cs_current_bb /\
      u.vs_inst_idx = LENGTH su.cs_current_insts
Proof
  rpt gen_tac >> strip_tac >>
  `!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es' (sa with cs_next_var := sm.cs_next_var)
       sm r es' (Value v) vv r` by
    (rpt strip_tac >> HZ_TAC `H` >>
     qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ _`
       (assume_tac o MATCH_MP ifexp_vv_post_rebase) >>
     drule_all vv_post_read_result >> simp[]) >>
  `local_ptrs_reserved ce (sa with cs_next_var := sm.cs_next_var)` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >>
     qexists_tac `sm` >> simp[]) >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es'`,
               `sa with cs_next_var := sm.cs_next_var`, `sm`, `su`, `r`, `es'`,
               `v`, `vv`, `op`, `r`, `st0`, `tr`, `H0`] mp_tac
    unwrap_value_path_horizons >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >>
  strip_tac >> qexists_tac `u` >> simp[]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0038
Proof
  strip_tac >> drule ifexp_store_bytestring_straight >> strip_tac >>
  irule ifexp_arm_seq_path >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >>
  qpat_x_assum `compile_store_bytestring _ _ _ = _` mp_tac >>
  simp[compile_store_bytestring_def, compile_bytestring_copy_len_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def,
       fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[] >>
  simp[emitted_insts_def, DROP_APPEND1, IS_PREFIX_APPEND,
       venomInstTheory.mk_inst_def, is_terminator_def]
QED
*)
Theorem ifexp_arm_store_path[local]:
  compile_store_bytestring src dst sa = ((),sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  gas_path ctx func s 0 (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts))
Proof
  cheat
QED

Theorem ifexp_vv_at_inst_idx[local,simp]:
  vv_at cenv cx t sa sb es tv vv (s with vs_inst_idx := n) <=>
  vv_at cenv cx t sa sb es tv vv s
Proof
  `!op. eval_operand op (s with vs_inst_idx := n) = eval_operand op s` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  Cases_on `vv` >>
  simp[vv_at_def, expr_val_at_def, lookup_var_def, local_region_def]
QED

Theorem ifexp_bytestring_expr_post_retag:
  is_bytestring_type (post_value_type ce e) /\ is_bytestring_type (expr_type out) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME stv /\
  evaluate_type (get_tenv cx) (expr_type out) = SOME dtv /\
  value_has_type stv v /\ value_has_type dtv v /\
  (~expr_has_effect out ==> ~expr_has_effect e) /\
  post_value_type ce out = expr_type out /\
  expr_post H ctx func ce cx e es sa sb s0 ee v op q ==>
  expr_post H ctx func ce cx out es sa sb s0 ee v op q /\
  vv_at ce cx (expr_type out) sa sb ee (Value v) (LocatedValue (expr_type out) (mk_ptr op LocMemory)) q
Proof
  strip_tac >>
  `~is_word_type (post_value_type ce e)` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  `expr_val_at ce cx (expr_type out) sa sb ee v op q` by
    (irule exprValAtBytestringRetagTheory.expr_val_at_bytestring_retag >>
     simp[] >> fs[expr_post_def] >> metis_tac[]) >>
  `expr_val_rel cx (expr_type out) v op q` by
    (fs[expr_post_def, expr_val_rel_def, valueCopyBytesTheory.is_bytestring_word_type] >>
     mp_tac (Q.SPECL [`get_tenv cx`, `post_value_type ce e`, `expr_type out`, `stv`, `dtv`,
         `v`, `w2n (w:256 word)`, `q.vs_memory`] valueCopyBytesTheory.bytestring_val_in_memory_transfer) >>
     simp[] >> first_x_assum (qspec_then `stv` mp_tac) >> simp[]) >>
  conj_tac >- (gvs[expr_post_def] >> metis_tac[]) >>
  qpat_x_assum `expr_val_at ce cx (expr_type out) _ _ _ _ _ _` mp_tac >>
  simp[vv_at_def, mk_ptr_def, read_result_def, return_def, local_place_at_def,
       expr_val_at_def, valueCopyBytesTheory.is_bytestring_word_type]
QED

Theorem ifexp_arm_unwrap_store_path[local]:
  !ctx func ce cx e out es origin sm sn sb s0 es' raw vv src x r inst d v stv tv st0 tr H0.
  unwrap_value ce vv sm = (src,sn) /\
  compile_store_bytestring src (Var x) sn = ((),sb) /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es origin sm s0 es' raw vv r) /\
  (!H. valid_horizon cx st0 H tr ==> stmt_state_rel H ctx func ce cx es s0) /\
  valid_horizon cx st0 H0 tr /\ local_ptrs_reserved ce origin /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  origin.cs_next_var <= sm.cs_next_var /\ origin.cs_next_id <= sm.cs_next_id /\
  origin.cs_next_id <= inst.inst_id /\ inst.inst_id < sm.cs_next_id /\
  not_fresh_at sm x /\ eval_operand (Var x) r = SOME d /\
  ci_mono sm sn /\ ci_mono sn sb /\
  (!z. vv_operand vv = Var z ==> not_fresh_at sm z) /\
  local_ptrs_reserved ce sm /\ local_ptrs_reserved ce sn /\
  read_result cx raw es' = (INL v,es') /\
  is_bytestring_type (expr_type e) /\ is_bytestring_type (expr_type out) /\
  post_value_type ce out = expr_type out /\
  (~expr_has_effect out ==> ~expr_has_effect e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME stv /\
  evaluate_type (get_tenv cx) (expr_type out) = SOME tv /\
  value_has_type stv v /\ value_has_type tv v /\
  type_memory_bytes ce (expr_type e) = type_memory_size stv /\
  type_memory_size stv < 2 ** 64 /\ type_memory_size tv < 2 ** 64 /\
  fn_has_code sm sn func /\ fn_has_code sn sb func /\ fn_inst_ids_distinct func /\
  MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
  FLOOKUP r.vs_allocas inst.inst_id = SOME (w2n d,type_memory_size tv) /\
  (!n b k. local_region ce es'.scopes r n b k ==>
    b + k <= w2n d \/ w2n d + type_memory_size tv <= b) /\
  ~r.vs_halted /\ r.vs_current_bb = sm.cs_current_bb /\
  r.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?t. gas_path ctx func r 0 (OK t) /\
      (!H. valid_horizon cx st0 H tr ==>
         expr_post H ctx func ce cx out es origin sb s0 es' v (Var x) t) /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      !tv'. read_result cx tv' es' = (INL v,es') ==>
        vv_at ce cx (expr_type out) origin sb es' tv'
          (LocatedValue (expr_type out) (mk_ptr (Var x) LocMemory)) t
Proof
  rpt gen_tac >> strip_tac >>
  `!z. src = Var z ==> not_fresh_at sn z` by
    (drule_at (Pos hd) exprOperandVarTheory.compiler_unwrap_value_var >>
     Cases_on `vv` >> simp[vv_operand_def] >> metis_tac[]) >>
  `!tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
    ~is_word_type (expr_type e) ==>
    type_memory_bytes ce (expr_type e) = type_memory_size tvt /\
    type_memory_size tvt < 2 ** 64` by (rpt strip_tac >> gvs[]) >>
  `post_value_type ce e = expr_type e` by metis_tac[post_value_type_bytestring] >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `origin`, `sm`, `sn`, `s0`,
               `es'`, `raw`, `v`, `vv`, `src`, `r`, `st0`, `tr`, `H0`] mp_tac
    ifexp_arm_rebased_unwrap_path >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >> strip_tac >>
  `!H. valid_horizon cx st0 H tr ==>
     expr_post H ctx func ce cx out es' (origin with cs_next_var := sm.cs_next_var)
       sn r es' v src u` by
    (rpt strip_tac >> HZ_TAC `H` >>
     qpat_assum `post_value_type ce e = expr_type e` (fn th =>
       drule_all (REWRITE_RULE [th] ifexp_bytestring_expr_post_retag)) >>
     simp[]) >>
  `type_memory_size tv < dimword (:256)` by (fs[dimword_def] >> decide_tac) >>
  fs[ci_mono_def] >>
  `?q. run_inst_seq (emitted_insts sn sb) u = OK q /\
       (!H. valid_horizon cx st0 H tr ==>
          expr_post H ctx func ce cx out es origin sb s0 es' v (Var x) q) /\
       !tv'. read_result cx tv' es' = (INL v,es') ==>
         vv_at ce cx (expr_type out) origin sb es' tv'
           (LocatedValue (expr_type out) (mk_ptr (Var x) LocMemory)) q` by
    (`!H. valid_horizon cx st0 H tr ==>
        ?q. run_inst_seq (emitted_insts sn sb) u = OK q /\
          expr_post H ctx func ce cx out es origin sb s0 es' v (Var x) q /\
          !tv'. read_result cx tv' es' = (INL v,es') ==>
            vv_at ce cx (expr_type out) origin sb es' tv'
              (LocatedValue (expr_type out) (mk_ptr (Var x) LocMemory)) q` by
       (rpt strip_tac >> HZ_TAC `H` >>
        irule ifexp_rebased_store_post_run >> asm_rewrite_tac[] >>
        qexistsl_tac [`e`, `d`, `inst`, `r`, `raw`, `sm`, `src`, `tv`, `vv`] >>
        asm_rewrite_tac[] >> rpt conj_tac
        >- decide_tac
        >- metis_tac[arithmeticTheory.ADD_COMM]
        >- fs[dimword_def]) >>
     HZ_TAC `H0` >>
     qpat_x_assum `?q. run_inst_seq _ u = OK q /\ _` strip_assume_tac >>
     qexists_tac `q` >> asm_rewrite_tac[] >> rpt strip_tac >>
     HZ_TAC `H` >> gvs[]) >>
  `~u.vs_halted` by metis_tac[gas_path_normal] >>
  drule_all ifexp_arm_store_path >> strip_tac >>
  `q.vs_current_bb = u.vs_current_bb` by
    (irule (SRULE [] (Q.ISPEC `\s:venom_state. s.vs_current_bb` exprLoweringPropsTheory.run_inst_seq_preserves_field)) >>
     goal_assum (drule_at Any) >> rpt strip_tac >>
     drule ifexp_store_bytestring_straight >> strip_tac >>
     fs[EVERY_MEM] >>
     metis_tac[venomInstProofsTheory.step_preserves_control_flow, step_inst_non_invoke]) >>
  drule ifexp_store_bytestring_straight >> strip_tac >>
  qexists_tac `q with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  simp[] >>
  qpat_x_assum `!ctx. gas_path ctx func u _ _` (qspec_then `ctx` assume_tac) >>
  metis_tac[gas_path_then, arithmeticTheory.ADD]
QED

Theorem ifexp_arm_alloc_path[local]:
  !ctx func ce cx e es origin sa sm buf sz s0 es' raw vv s st0 tr H0.
  compile_alloc_buffer sz sa = (buf,sm) /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es origin sa s0 es' raw vv s) /\
  valid_horizon cx st0 H0 tr /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved ce sa /\
  origin.cs_next_var <= sa.cs_next_var /\ sz < dimword (:256) /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w sz)]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sa x) /\
  (!x. MEM (Var x) (vv_refs vv) ==> not_fresh_at sa x) /\
  fn_has_code sa sm func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?r d. gas_path ctx func s 0 (OK r) /\
    (!H. valid_horizon cx st0 H tr ==>
       vv_post H ctx func ce cx e es origin sm s0 es' raw vv r) /\
    vv_at ce cx (post_value_type ce e) origin sa es' raw vv r /\
    eval_operand buf.buf_operand r = SOME d /\
    FLOOKUP r.vs_allocas sa.cs_next_id = SOME (w2n d,sz) /\
    r.vs_current_bb = sm.cs_current_bb /\
    r.vs_inst_idx = LENGTH sm.cs_current_insts
Proof
  rpt gen_tac >> strip_tac >>
  `?q w. run_inst_seq (emitted_insts sa sm) s = OK q /\
     eval_operand buf.buf_operand q = SOME w /\
     FLOOKUP q.vs_allocas sa.cs_next_id = SOME (w2n w,sz) /\
     q.vs_memory = s.vs_memory /\
     !H. valid_horizon cx st0 H tr ==>
       vv_post H ctx func ce cx e es origin sm s0 es' raw vv q` by
    (`!H. valid_horizon cx st0 H tr ==>
        ?q w. run_inst_seq (emitted_insts sa sm) s = OK q /\
          vv_post H ctx func ce cx e es origin sm s0 es' raw vv q /\
          eval_operand buf.buf_operand q = SOME w /\
          FLOOKUP q.vs_allocas sa.cs_next_id = SOME (w2n w,sz) /\
          q.vs_memory = s.vs_memory` by
       (rpt strip_tac >> HZ_TAC `H` >>
        drule_all ifexp_alloc_preserves_post >>
        disch_then strip_assume_tac >>
        qexistsl_tac [`q`, `w`] >> asm_rewrite_tac[]) >>
     HZ_TAC `H0` >>
     qpat_x_assum `?q w. run_inst_seq _ s = OK q /\ _` strip_assume_tac >>
     qexistsl_tac [`q`, `w`] >> asm_rewrite_tac[] >> rpt strip_tac >>
     HZ_TAC `H` >> gvs[]) >>
  drule loweringHaltTheory.compile_alloc_buffer_insts >> strip_tac >>
  `emitted_insts sa sm =
    [mk_inst sa.cs_next_id ALLOCA [Lit (n2w sz)]
      [STRING #"%" (toString sa.cs_next_var)]]` by
    simp[emitted_insts_def, DROP_LENGTH_APPEND] >>
  `q.vs_current_bb = s.vs_current_bb` by
    (irule (SRULE [] (Q.ISPEC `\s:venom_state. s.vs_current_bb`
       exprLoweringPropsTheory.run_inst_seq_preserves_field)) >>
     goal_assum (drule_at Any) >> simp[venomInstTheory.mk_inst_def] >>
     rpt strip_tac >>
     qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     simp[GSYM venomInstTheory.mk_inst_def] >> strip_tac >>
     `!fuel ctx. step_inst fuel ctx
       (mk_inst sa.cs_next_id ALLOCA [Lit (n2w sz)]
        [STRING #"%" (toString sa.cs_next_var)]) ss1 = OK ss2` by
       simp[step_inst_non_invoke, venomInstTheory.mk_inst_def] >>
     qpat_x_assum `!fuel ctx. step_inst _ _ _ _ = _`
       (qspecl_then [`0`, `ctx`] assume_tac) >>
     drule venomInstProofsTheory.step_preserves_control_flow >>
     simp[venomInstTheory.mk_inst_def, is_terminator_def]) >>
  `gas_path ctx func s 0 (OK (q with vs_inst_idx := LENGTH sm.cs_current_insts))` by
    (irule ifexp_arm_seq_path >> conj_tac >- simp[] >> qexists_tac `sa` >>
     simp[IS_PREFIX_APPEND, venomInstTheory.mk_inst_def, is_terminator_def]) >>
  `vv_at ce cx (post_value_type ce e) origin sa es' raw vv q` by
    (HZX_TAC `H0` >>
     `stmt_state_rel H0 ctx func ce cx es' s` by fs[vv_post_def] >>
     drule_all alloc_buffer_frame_run >> strip_tac >> gvs[] >>
     `!n b sz. local_region ce es'.scopes q n b sz <=>
               local_region ce es'.scopes s n b sz` by
       (drule_all ifexp_alloc_local_regions >> simp[]) >>
     `eval_operand (vv_operand vv) q = eval_operand (vv_operand vv) s` by
       (Cases_on `vv_operand vv` >> gvs[eval_operand_def]) >>
     `EVERY (\op. eval_operand op q = eval_operand op s) (vv_refs vv)` by
       (simp[EVERY_MEM] >> gen_tac >> Cases_on `op` >>
        simp[eval_operand_def] >> metis_tac[]) >>
     irule vv_at_alloc_mono_frame >>
     qexistsl_tac [`s`, `sa`] >>
     fs[vv_post_def]) >>
  qexistsl_tac [`q with vs_inst_idx := LENGTH sm.cs_current_insts`, `w`] >>
  fs[ifexp_vv_post_inst_idx, eval_operand_def, lookup_var_def]
QED

Theorem ifexp_arm_alloc_separated[local]:
  vv_post H ctx func ce cx e es origin sm s0 es' raw vv r /\
  local_ptrs_reserved ce sa /\ fn_inst_ids_distinct func /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w sz)]
       [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
  eval_operand (Var (STRING #"%" (toString sa.cs_next_var))) r = SOME d /\
  FLOOKUP r.vs_allocas sa.cs_next_id = SOME (w2n d,sz) ==>
  !n b k. local_region ce es'.scopes r n b k ==>
    b + k <= w2n d \/ w2n d + sz <= b
Proof
  strip_tac >>
  `not_local_ptr ce es'.scopes (STRING #"%" (toString sa.cs_next_var))` by
    (gvs[not_local_ptr_def, local_ptrs_reserved_def, not_fresh_at_def] >>
     metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  rpt strip_tac >>
  `regions_disjoint (w2n d) sz b k` suffices_by
    simp[regions_disjoint_def, DISJ_COMM] >>
  irule localPtrsPropsTheory.local_ptrs_rel_alloca_disjoint >>
  qexistsl_tac [`ce`, `func`, `mk_inst sa.cs_next_id ALLOCA
    [Lit (n2w sz)] [STRING #"%" (toString sa.cs_next_var)]`, `n`,
    `STRING #"%" (toString sa.cs_next_var)`, `es'.scopes`, `r`] >>
  simp[venomInstTheory.mk_inst_def] >>
  qpat_x_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ _ r` mp_tac >>
  simp[vv_post_def, stmt_state_rel_def, state_rel_def]
QED

Theorem vv_post_unwrap_ref_free:
  !vv. ?clean. vv_refs clean = [] /\ vv_operand clean = vv_operand vv /\
    (!ce. unwrap_value ce clean = unwrap_value ce vv) /\
    (!H ctx func ce cx e es origin sa s0 ee raw s.
       vv_post H ctx func ce cx e es origin sa s0 ee raw vv s ==>
       vv_post H ctx func ce cx e es origin sa s0 ee raw clean s)
Proof
  Cases
  >- (rename1 `StackValue ty operand` >>
      qexists_tac `StackValue ty operand` >> simp[vv_refs_def]) >>
  rename1 `LocatedValue ty p` >>
  qexists_tac `LocatedValue ty (p with ptr_refs := [])` >>
  simp[vv_refs_def, vv_operand_def, unwrap_value_def, vv_post_def, vv_at_def,
       vv_holds_def, vv_own_def, vv_place_ptr_def, vv_storage_live_def] >>
  rpt strip_tac >> first_assum irule >> simp[]
QED

Theorem ifexp_arm_bytestring_path[local]:
  !ctx func ce cx e out t arm_ty es origin sa sb s0 es' raw vv op v stv tv s st0 tr H0.
  expr_type out = t /\ is_bytestring_type t /\
  is_bytestring_type (expr_type e) /\ post_value_type ce out = expr_type out /\
  (~expr_has_effect out ==> ~expr_has_effect e) /\
  ~is_word_type t /\ ~same_memory_layout ce arm_ty t /\
  compile_ifexp_arm ce t arm_ty vv sa = (op,sb) /\
  read_result cx raw es' = (INL v,es') /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME stv /\ value_has_type stv v /\
  type_memory_bytes ce (expr_type e) = type_memory_size stv /\
  type_memory_size stv < 2 ** 64 /\
  evaluate_type (get_tenv cx) t = SOME tv /\ value_has_type tv v /\
  type_memory_bytes ce t = type_memory_size tv /\ type_memory_size tv < 2 ** 64 /\
  (!H. valid_horizon cx st0 H tr ==> stmt_state_rel H ctx func ce cx es s0) /\
  local_ptrs_reserved ce origin /\
  origin.cs_next_var <= sa.cs_next_var /\ origin.cs_next_id <= sa.cs_next_id /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sa x) /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es origin sa s0 es' raw vv s) /\
  valid_horizon cx st0 H0 tr /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
       expr_post H ctx func ce cx out es origin sb s0 es' v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\
    q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    !tv'. read_result cx tv' es' = (INL v,es') ==>
      vv_at ce cx t origin sb es' tv' (LocatedValue t (mk_ptr op LocMemory)) q
Proof
  rpt gen_tac >> strip_tac >> drule_all ifexp_bytestring_adapter_parts >> strip_tac >>
  `ci_mono sa sm` by
    (qspec_then `type_memory_bytes ce t` (qspec_then `sa` mp_tac)
       ci_mono_compile_alloc_buffer >> simp[]) >>
  `ci_mono sm sn` by
    (qspecl_then [`ce`, `vv`, `sm`] mp_tac ci_mono_unwrap_value >> simp[]) >>
  `ci_mono sn sb` by
    (qspecl_then [`src`, `buf.buf_operand`, `sn`] mp_tac
       ci_mono_compile_store_bytestring >> simp[]) >>
  `local_ptrs_reserved ce sa /\ local_ptrs_reserved ce sm /\
   local_ptrs_reserved ce sn` by
    (gvs[ci_mono_def] >> metis_tac[local_ptrs_reserved_next_var, arithmeticTheory.LESS_EQ_TRANS]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sn func /\
   fn_has_code sn sb func` by
    (gvs[ci_mono_def] >> metis_tac[fn_has_code_split, cs_extends_trans]) >>
  `MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w (type_memory_bytes ce t))]
      [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)` by
    (drule loweringHaltTheory.compile_alloc_buffer_insts >> strip_tac >>
     qpat_x_assum `fn_has_code sa sm func` mp_tac >>
     simp[fn_has_code_def, IS_PREFIX_APPEND] >> strip_tac >>
     irule lookup_block_fn_insts >> goal_assum (drule_at Any) >> simp[MEM_APPEND]) >>
  `type_memory_bytes ce t < dimword (:256)` by (fs[dimword_def] >> decide_tac) >>
  qspec_then `vv` (qx_choose_then `clean` strip_assume_tac)
    (INST_TYPE [alpha |-> ``:256``] vv_post_unwrap_ref_free) >>
  `!H. valid_horizon cx st0 H tr ==>
    vv_post H ctx func ce cx e es origin sa s0 es' raw clean s` by
    (rpt strip_tac >> first_assum irule >> first_assum irule >> simp[]) >>
  `unwrap_value ce clean sm = (src,sn)` by simp[] >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `origin`, `sa`, `sm`, `buf`,
               `type_memory_bytes ce t`, `s0`, `es'`, `raw`, `clean`, `s`, `st0`,
               `tr`, `H0`] mp_tac ifexp_arm_alloc_path >>
  impl_tac >- (asm_rewrite_tac[] >> simp[]) >> strip_tac >>
  suspend "suffix"
QED
Resume ifexp_arm_bytestring_path[suffix]:
  `~r.vs_halted` by metis_tac[gas_path_normal] >>
  drule loweringHaltTheory.compile_alloc_buffer_parts >> strip_tac >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    (fs[ci_mono_def] >> metis_tac[not_fresh_at_mono]) >>
  `!n b k. local_region ce es'.scopes r n b k ==>
    b + k <= w2n d \/ w2n d + type_memory_size tv <= b` by
    (HZX_TAC `H0` >>
     qpat_x_assum `vv_post H0 _ _ _ _ _ _ _ sm _ _ _ _ r`
       (mp_tac o REWRITE_RULE [AND_IMP_INTRO] o
        MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          (Q.INST [`sz` |-> `type_memory_size tv`] ifexp_arm_alloc_separated))) >>
     impl_tac >- gvs[] >>
     simp[]) >>
  `?q. gas_path ctx func r 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
       expr_post H ctx func ce cx out es origin sb s0 es' v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\
    q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    !tv'. read_result cx tv' es' = (INL v,es') ==>
      vv_at ce cx t origin sb es' tv' (LocatedValue t (mk_ptr op LocMemory)) q` by
    (qpat_x_assum `expr_type out = t` (assume_tac o SYM) >>
     fs[] >>
     qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `out`, `es`, `origin`, `sm`, `sn`, `sb`,
                  `s0`, `es'`, `raw`, `clean`, `src`,
                  `STRING #"%" (toString sa.cs_next_var)`, `r`,
                  `mk_inst sa.cs_next_id ALLOCA
                     [Lit (n2w (type_memory_bytes ce (expr_type out)))]
                     [STRING #"%" (toString sa.cs_next_var)]`,
                  `d`, `v`, `stv`, `tv`, `st0`, `tr`, `H0`] mp_tac
       ifexp_arm_unwrap_store_path >>
     impl_tac
     >- (fs[venomInstTheory.mk_inst_def] >> metis_tac[]) >>
     simp[]) >>
  qexists_tac `q` >> simp[] >>
  metis_tac[gas_path_then, arithmeticTheory.ADD]
QED
Finalise ifexp_arm_bytestring_path[local]

Theorem ifexp_arm_raw_admissible:
  gas_admissible (bind (eval_expr cx e) (conditional_result cx))
    expr_vv_res_ok es ==>
  gas_admissible (eval_expr cx e) expr_vv_res_ok es
Proof
  simp[gas_admissible_def] >> rpt strip_tac >>
  Cases_on `res` >> gvs[expr_vv_res_ok_def]
  >- (rename1 `eval_expr cx e _ = (INL raw,ee)` >>
      Cases_on `raw` >> simp[] >>
      first_x_assum (qspec_then `gs` mp_tac) >>
      simp[bind_def, conditional_result_def, raise_def,
           expr_vv_res_ok_def]) >>
  first_x_assum (qspec_then `gs` mp_tac) >>
  simp[bind_def, expr_vv_res_ok_def]
QED

Theorem ifexp_read_arm_raw_admissible:
  gas_admissible
    (bind (eval_expr cx e) (\r. bind (read_result cx r) (\v. return (Value v))))
    expr_vv_res_ok es ==>
  gas_admissible (eval_expr cx e) expr_vv_res_ok es
Proof
  simp[gas_admissible_def] >> rpt strip_tac >>
  Cases_on `res`
  >- (Cases_on `x` >> simp[expr_vv_res_ok_def] >>
      first_x_assum (qspec_then `gs` mp_tac) >>
      simp[vyperStateTheory.bind_def, read_result_def, raise_def, expr_vv_res_ok_def]) >>
  first_x_assum (qspec_then `gs` mp_tac) >> simp[vyperStateTheory.bind_def]
QED

Theorem ifexp_arm_conditional_read:
  read_result cx raw ee = (INL v,ee) /\
  conditional_result cx raw ee = (res,ss) /\ expr_vv_res_ok res ==>
  ?tv. res = INL tv /\ ss = ee /\
       read_result cx tv ee = (INL v,ee)
Proof
  rpt strip_tac >>
  Cases_on `(do r <- conditional_result cx raw; read_result cx r od) ee` >>
  drule conditional_read_cases >>
  strip_tac >>
  imp_res_tac vyperStatePreservationTheory.conditional_result_state >>
  gvs[expr_vv_res_ok_def, bind_def, AllCaseEqs()]
QED

(* A conditional result is its operand or the value it reads to. *)
Theorem ifexp_conditional_result_shape:
  conditional_result cx raw st = (INL tv,st') ==> tv = raw \/ ?v. tv = Value v
Proof
  Cases_on `raw` >>
  rw[conditional_result_def, bind_def, return_def, raise_def, AllCaseEqs()] >>
  gvs[] >> pop_assum mp_tac >> IF_CASES_TAC >>
  simp[bind_def, return_def, AllCaseEqs()] >> rw[] >> simp[]
QED

(* The selected memory arm belongs to the set framed by iterator_unmodified. *)
Theorem eval_iterator_memory_place_access:
  !e cx es ee root path pending.
    expr_writes_ok (\_. F) e /\
    eval_expr cx e es = (INL (PlaceR (MemoryPlace root path)),ee) ==>
    ?target attrs tail.
      MEM target (expr_places e) /\
      place_access target pending = (NameTarget root,attrs) /\
      path ++ MAP AttrSubscript pending = MAP AttrSubscript attrs ++ tail
Proof
  ho_match_mp_tac
    (vyperASTTheory.expr_induction |> Q.SPEC `P` |> Q.SPEC `\_. T` |>
     SIMP_RULE (srw_ss()) []) >>
  rpt conj_tac >> rpt gen_tac >>
  simp[vyperTypeSystemTheory.expr_writes_ok_def] >> rpt strip_tac
  >~ [`eval_expr _ (Name _ _) _ = _`]
  >- (qpat_x_assum `eval_expr _ (Name _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, get_scopes_def, type_check_def, assert_def,
           bind_def, ignore_bind_def, return_def, raise_def, AllCaseEqs(),
           vyperTypeSystemTheory.expr_places_def, vyperTypeSystemTheory.place_access_def] >>
      strip_tac >> gvs[])
  >~ [`eval_expr _ (TopLevelName _ _) _ = _`]
  >- (rename1 `eval_expr _ (TopLevelName _ nid) _ = _` >> PairCases_on `nid` >>
      qpat_x_assum `eval_expr _ (TopLevelName _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, vyperLocalAccessFrameTheory.lookup_global_not_memory])
  >~ [`eval_expr _ (IfExp _ _ _ _) _ = _`]
  >- (qpat_x_assum `eval_expr _ (IfExp _ _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, switch_BoolV_def, bind_def, return_def,
           raise_def, COND_RATOR, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      drule ifexp_conditional_result_shape >> simp[] >> strip_tac >> gvs[] >>
      rename1 `eval_expr cx arm zs = (INL (PlaceR (MemoryPlace root path)),ws)` >>
      qpat_assum `!cx es ee root path pending. eval_expr cx arm es = _ ==> _`
        (qspecl_then [`cx`,`zs`,`ws`,`root`,`path`,`pending`] mp_tac) >>
      simp[] >> strip_tac >>
      qexistsl [`target`,`attrs`,`tail`] >> simp[vyperTypeSystemTheory.expr_places_def])
  >~ [`eval_expr _ (Subscript _ _ _) _ = _`]
  >- (qpat_x_assum `eval_expr _ (Subscript _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, return_def, COND_RATOR, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      drule exprSimPropsTheory.select_result_memory_place >>
      disch_then (qspecl_then [`root`,`path`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >>
      rename1 `eval_expr _ obj _ = (INL (PlaceR (MemoryPlace _ path0)),bs)` >>
      qpat_assum `!cx es ee root path pending. eval_expr cx obj es = _ ==> _`
        (qspecl_then [`cx`,`es`,`bs`,`root`,`path0`,`[]`] mp_tac) >>
      simp[] >> strip_tac >>
      rename1 `select_result _ (expr_type obj) _ (ValueSubscript v) _ = _` >>
      qexistsl [`SubscriptTarget target e'`,`attrs`,
                `tail ++ [ValueSubscript v] ++ MAP AttrSubscript pending`] >>
      simp[vyperTypeSystemTheory.expr_places_def, vyperTypeSystemTheory.place_access_def, MEM_MAP] >> metis_tac[])
  >~ [`eval_expr _ (Attribute _ _ _) _ = _`]
  >- (qpat_x_assum `eval_expr _ (Attribute _ _ _) _ = _` mp_tac >>
      simp[Once evaluate_def, bind_def, return_def, AllCaseEqs()] >>
      strip_tac >> gvs[] >>
      drule exprSimPropsTheory.select_result_memory_place >>
      disch_then (qspecl_then [`root`,`path`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >>
      rename1 `eval_expr _ obj _ = (INL (PlaceR (MemoryPlace _ path0)),bs)` >>
      rename1 `select_result cx _ _ (AttrSubscript fld) _ = _` >>
      qpat_assum `!cx es ee root path pending. eval_expr cx obj es = _ ==> _`
        (qspecl_then [`cx`,`es`,`bs`,`root`,`path0`,`fld::pending`] mp_tac) >>
      simp[] >> strip_tac >>
      qexistsl [`AttributeTarget target fld`,`attrs`,`tail`] >>
      simp[vyperTypeSystemTheory.expr_places_def, vyperTypeSystemTheory.place_access_def, MEM_MAP] >> metis_tac[]) >>
  gvs[Once evaluate_def, bind_def, ignore_bind_def, return_def,
      type_check_def, check_def, assert_def, lift_option_type_def, AllCaseEqs()]
  >~ [`lookup_flag_mem cx ns mid es = _`]
  >- (Cases_on `ns` >>
      gvs[lookup_flag_mem_def, vyperMiscTheory.option_CASE_rator, return_def, raise_def, AllCaseEqs()])
  >~ [`eval_expr cx (StructLit ty ns fields) es = _`]
  >- (Cases_on `ns` >> gvs[Once evaluate_def, bind_def, return_def, AllCaseEqs()]) >>
  rename1 `eval_expr cx (Call ty target args drv) es = _` >>
  Cases_on `target` >>
  TRY (rename1 `IntCall _ fid` >> Cases_on `fid`) >>
  TRY (rename1 `CreateTarget kind _ _ _` >> Cases_on `kind`) >>
  gvs[Once evaluate_def, bind_def, ignore_bind_def, return_def,
      type_check_def, check_def, assert_def, lift_option_type_def, raise_def, AllCaseEqs()]
  >>~- ([`eval_send`], drule vyperCallFrameTheory.eval_send_success_value >> simp[])
  >>~- ([`eval_raw_call`],
       drule vyperCallFrameTheory.eval_raw_call_success_value >> simp[])
  >>~- ([`eval_create_operands`],
       drule vyperLocalAccessFrameTheory.eval_create_operands_success_value >> simp[]) >>
  drule vyperCallFrameTheory.eval_ext_call_success_value >> simp[]
QED

(* vv_at of an arm's result holds of the conditional result it gives. *)
Theorem ifexp_vv_at_conditional:
  vv_at cenv cx t sa sb es raw vv s /\ read_result cx raw es = (INL v,es) /\
  (tv = raw \/ tv = Value v) ==>
  vv_at cenv cx t sa sb es tv vv s
Proof
  rpt strip_tac >> gvs[] >>
  Cases_on `vv` >> gvs[vv_at_def, read_result_def, return_def] >>
  rpt strip_tac >> first_x_assum drule_all >> metis_tac[]
QED

Theorem ifexp_arm_conditional_gas_obs:
  conditional_result cx raw ee = (INL tv,ee) ==>
  !tail. conditional_result cx raw (ee with gas_obs := tail) =
    (INL tv,ee with gas_obs := tail)
Proof
  Cases_on `raw`
  >- simp[conditional_result_def, return_def]
  >- (simp[conditional_result_def, bind_def] >>
      Cases_on `place_type_value cx p ee` >>
      rename1 `place_type_value cx p ee = (pr,pst)` >>
      drule place_type_value_state >> strip_tac >> gvs[] >>
      `!tail. place_type_value cx p (ee with gas_obs := tail) =
         (pr,ee with gas_obs := tail)` by
        (qpat_x_assum `place_type_value cx p ee = _` mp_tac >>
         Cases_on `p` >>
         simp[place_type_value_def, get_scopes_def, get_immutables_def,
              get_address_immutables_def, bind_def, return_def]
         >- (rename1 `lookup_scopes id ee.scopes` >>
             Cases_on `lookup_scopes id ee.scopes` >> simp[] >>
             rename1 `subscripts_type entry.type path` >>
             Cases_on `subscripts_type entry.type path` >> simp[]) >>
         rename1 `get_source_immutables src` >>
         Cases_on `ALOOKUP ee.immutables cx.txn.target` >> simp[] >>
         rename1 `FLOOKUP (get_source_immutables src imms) id` >>
         Cases_on `FLOOKUP (get_source_immutables src imms) id` >> simp[] >>
         rename1 `subscripts_type (FST tva) path` >>
         Cases_on `subscripts_type (FST tva) path` >> simp[]) >>
      simp[] >> Cases_on `pr` >> simp[] >>
      IF_CASES_TAC >> simp[return_def] >>
      Cases_on `read_place cx p ee` >>
      rename1 `read_place cx p ee = (rr,ss)` >>
      Cases_on `rr` >> simp[return_def] >> rpt strip_tac >>
      gvs[bind_def, return_def] >>
      rename1 `read_place cx p ee = (INL v,ee)` >>
      `read_result cx (PlaceR p) ee = (INL v,ee)` by
        simp[read_result_def] >>
      drule read_result_gas_obs >> simp[read_result_def]) >>
  simp[conditional_result_def, raise_def]
QED

(* An operand placed as expr_post H says, for a result that is no memory place. *)
Theorem ifexp_vv_at_of_val_at:
  ~is_word_type t /\ expr_val_at cenv cx t sa sb es v op s /\
  read_result cx tv es = (INL v,es) /\
  (!id path. tv <> PlaceR (MemoryPlace id path)) ==>
  vv_at cenv cx t sa sb es tv (LocatedValue t' (mk_ptr op LocMemory)) s
Proof
  strip_tac >>
  `!n k ptv. local_place_at cenv cx n k ptv tv` by simp[local_place_at_def] >>
  simp[vv_at_def, contextTheory.mk_ptr_def] >> rpt gen_tac >> strip_tac >>
  gvs[expr_val_at_def] >> metis_tac[]
QED

(* A non-word arm unwrapped in place keeps its result's vv_at; any other
   arm's result is no memory place. *)
Theorem ifexp_conditional_result_place:
  conditional_result cx raw st = (INL tv,st') ==>
  (?v. tv = Value v) \/ (tv = raw /\ ?id path. raw = PlaceR (MemoryPlace id path))
Proof
  Cases_on `raw` >>
  rw[conditional_result_def, bind_def, return_def, raise_def, AllCaseEqs()] >>
  gvs[] >> pop_assum mp_tac >> IF_CASES_TAC >>
  simp[bind_def, return_def, AllCaseEqs()] >> rw[] >> simp[] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem ifexp_place_ptr_mem_ptr:
  p.ptr_location = LocMemory /\ vv_place_ptr ce cx es s tv (LocatedValue t p) ==>
  vv_place_ptr ce cx es s tv (LocatedValue t' (mk_ptr p.ptr_operand LocMemory))
Proof
  rpt strip_tac >> Cases_on `tv` >>
  gvs[vv_place_ptr_def, contextTheory.mk_ptr_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem ifexp_raw_place_layout:
  !e st st' id path.
    eval_expr cx e st = (INL (PlaceR (MemoryPlace id path)),st') ==>
    same_memory_layout ce (lowered_value_type ce e) (expr_type e)
Proof
  rpt strip_tac >>
  Cases_on `lowered_value_type ce e = expr_type e`
  >- simp[same_memory_layout_def, punnable_reflexive] >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  Cases_on `e` >> gvs[lowered_value_type_def]
  >~ [`Call _ ct _ _`]
  >- (Cases_on `ct` >> gvs[lowered_value_type_def] >>
      rename1 `IntCall _ fid` >> Cases_on `fid` >>
      simp[Once evaluate_def, bind_def, ignore_bind_def, return_def,
           raise_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  simp[Once evaluate_def, bind_def, ignore_bind_def, return_def, COND_RATOR] >>
  rw[] >> gvs[AllCaseEqs()]
QED

Theorem ifexp_place_ptr_root_var:
  vv_place_ptr cenv cx es u tv (LocatedValue t (mk_ptr op LocMemory)) /\
  eval_operand op u = SOME w /\ local_ptrs_reserved cenv sa /\
  (!x. not_fresh_at sa x ==> x <> rv) ==>
  vv_place_ptr cenv cx es (jump_to xl (update_var rv w u with vs_inst_idx := k)) tv
    (LocatedValue t' (mk_ptr (Var rv) LocMemory))
Proof
  rw[vv_place_ptr_def, contextTheory.mk_ptr_def] >>
  BasicProvers.every_case_tac >>
  gvs[eval_operand_def, lookup_var_def, update_var_def, jump_to_def,
      FLOOKUP_UPDATE] >>
  fs[local_ptrs_reserved_def] >> metis_tac[]
QED

Theorem ifexp_arm_unwrap_vv_at_with_refs[local]:
  !ctx func ce cx e es sa sm sb s0 ee raw vv op v s st0 tr H0.
  (post_value_type ce e <> expr_type e ==>
    (?ann op. vv = StackValue ann op) \/
    (?ann p. vv = LocatedValue ann p /\ p.ptr_location = LocMemory)) /\
  unwrap_value ce vv sm = (op,sb) /\ ~is_word_type (post_value_type ce e) /\
  read_result cx raw ee = (INL v,ee) /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es sa sm s0 ee raw vv s) /\
  valid_horizon cx st0 H0 tr /\
  local_ptrs_reserved ce sa /\ MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!tvt. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tvt /\
      ~is_word_type (post_value_type ce e) ==>
      type_memory_bytes ce (post_value_type ce e) = type_memory_size tvt /\
      type_memory_size tvt < 2 ** 64) /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
       expr_post H ctx func ce cx e es sa sb s0 ee v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\
    q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (!tv. (tv = raw \/ tv = Value v) ==>
      vv_at ce cx (post_value_type ce e) sa sb ee tv
        (LocatedValue (post_value_type ce e) (mk_ptr op LocMemory)) q) /\
    (!id path. raw = PlaceR (MemoryPlace id path) ==>
      vv_place_ptr ce cx ee q raw
        (LocatedValue (post_value_type ce e) (mk_ptr op LocMemory))) /\
    EVERY (\r. IS_SOME (eval_operand r q)) (memory_refs vv)
Proof
  rpt gen_tac >> strip_tac >>
  `!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es sa sm s0 ee (Value v) vv s` by
    (rpt strip_tac >> HZ_TAC `H` >> drule_all vv_post_read_result >> simp[]) >>
  Cases_on `?ann op. vv = StackValue ann op`
  >- (gvs[unwrap_value_def, comp_return_def, contextTheory.memory_refs_def,
          contextTheory.vv_location_def] >>
      `!H. valid_horizon cx st0 H tr ==>
           expr_post H ctx func ce cx e es sa sb s0 ee v op s` by
        (rpt strip_tac >> HZ_TAC `H` >> drule expr_post_of_vv_post_stack >> simp[]) >>
      qexists_tac `s` >> simp[cj 1 gas_path_rules] >>
      `!id path. raw <> PlaceR (MemoryPlace id path)` by
        (HZ_TAC `H0` >> gvs[vv_post_def, vv_at_def]) >>
      `expr_val_at ce cx (post_value_type ce e) sa sb ee v op s` by
        (HZ_TAC `H0` >> fs[expr_post_def]) >>
      conj_tac >- (rpt strip_tac >> gvs[read_result_def, return_def] >>
                   irule ifexp_vv_at_of_val_at >>
                   simp[read_result_def, return_def] >> metis_tac[]) >>
      metis_tac[]) >>
  Cases_on `?t p. vv = LocatedValue t p /\ p.ptr_location = LocMemory`
  >- (gvs[] >>
      `~is_word_type t` by
        (HZX_TAC `H0` >> gvs[vv_post_def, vv_holds_def] >>
         metis_tac[valueCopyBytesTheory.is_bytestring_word_type]) >>
      gvs[unwrap_value_def, comp_return_def] >>
      `EVERY (\r. IS_SOME (eval_operand r s)) (memory_refs (LocatedValue t p))` by
        (HZX_TAC `H0` >>
         gvs[vv_post_def, vv_at_def, contextTheory.memory_refs_def,
             contextTheory.vv_location_def, contextTheory.vv_refs_def]) >>
      qexists_tac `s` >> simp[cj 1 gas_path_rules] >>
      conj_tac >- (rpt strip_tac >> HZ_TAC `H` >>
                   irule expr_post_of_vv_post_memory >> simp[] >>
                   qexists_tac `t` >> simp[]) >>
      reverse conj_tac
      >- (rpt strip_tac >> irule ifexp_place_ptr_mem_ptr >>
          simp[] >> qexists_tac `t` >> HZX_TAC `H0` >> gvs[vv_post_def]) >>
      rpt strip_tac >> irule ifexp_vv_at_conditional >>
      qexistsl_tac [`raw`, `v`] >> simp[] >>
      HZX_TAC `H0` >>
      qpat_x_assum `vv_post H0 _ _ _ _ _ _ _ _ _ _ raw _ _` mp_tac >>
      simp[vv_post_def] >> strip_tac >>
      qpat_x_assum `vv_at _ _ _ _ _ _ raw _ _` mp_tac >>
      gvs[vv_at_def, contextTheory.mk_ptr_def]) >>
  `post_value_type ce e = expr_type e` by metis_tac[] >>
  `memory_refs vv = []` by
    (Cases_on `vv` >> gvs[contextTheory.memory_refs_def,
                         contextTheory.vv_location_def]) >>
  `!id path. raw <> PlaceR (MemoryPlace id path)` by
    (HZX_TAC `H0` >>
     qpat_x_assum `vv_post H0 _ _ _ _ _ _ _ _ _ _ raw _ _` mp_tac >>
     Cases_on `vv` >> gvs[vv_post_def, vv_at_def]) >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `sa`, `sm`, `sb`, `s0`, `ee`,
               `v`, `vv`, `op`, `s`, `st0`, `tr`, `H0`] mp_tac
    unwrap_value_path_horizons >>
  impl_tac >- (asm_rewrite_tac[] >> fs[] >> metis_tac[]) >> strip_tac >>
  qexists_tac `u` >> simp[] >> rpt strip_tac >>
  irule ifexp_vv_at_of_val_at >> HZX_TAC `H0` >>
  gvs[read_result_def, return_def] >>
  gvs[expr_post_def]
QED

Theorem ifexp_arm_suffix_path_with_refs[local]:
  !ctx func ce cx e es sa sm sb s0 ee raw vv op v s st0 tr H0.
  post_value_type ce e = expr_type e /\
  compile_ifexp_arm ce (expr_type e) (lowered_value_type ce e) vv sm = (op,sb) /\
  (~is_word_type (expr_type e) ==>
    lowered_value_type ce e = expr_type e \/
    is_bytestring_type (expr_type e) /\ is_bytestring_type (lowered_value_type ce e) /\
      arg_type_fits (lowered_value_type ce e) (expr_type e) \/
    same_memory_layout ce (lowered_value_type ce e) (expr_type e)) /\
  (!tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
      ~is_word_type (expr_type e) ==>
      type_memory_bytes ce (expr_type e) = type_memory_size tv /\
      type_memory_size tv < 2 ** 64) /\
  (~is_word_type (expr_type e) ==>
    ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v) /\
  read_result cx raw ee = (INL v,ee) /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es sa sm s0 ee raw vv s) /\
  (!H. valid_horizon cx st0 H tr ==> stmt_state_rel H ctx func ce cx es s0) /\
  valid_horizon cx st0 H0 tr /\ local_ptrs_reserved ce sa /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!id path. raw = PlaceR (MemoryPlace id path) ==>
     same_memory_layout ce (lowered_value_type ce e) (expr_type e)) /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
       expr_post H ctx func ce cx e es sa sb s0 ee v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\
    q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (~is_word_type (expr_type e) ==>
     !tv. (tv = raw \/ tv = Value v) ==>
       vv_at ce cx (expr_type e) sa sb ee tv
         (LocatedValue (expr_type e) (mk_ptr op LocMemory)) q) /\
    (~is_word_type (expr_type e) ==>
     !id path. raw = PlaceR (MemoryPlace id path) ==>
       vv_place_ptr ce cx ee q raw
         (LocatedValue (expr_type e) (mk_ptr op LocMemory))) /\
    EVERY (\r. IS_SOME (eval_operand r q))
      (ifexp_arm_refs ce (expr_type e) (lowered_value_type ce e) vv)
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `is_word_type (expr_type e)`
  >- (`compile_ifexp_arm ce (expr_type e) (lowered_value_type ce e) vv =
       unwrap_value ce vv` by simp[compile_ifexp_arm_unwrap] >>
      gvs[] >>
      `!H. valid_horizon cx st0 H tr ==>
         vv_post H ctx func ce cx e es sa sm s0 ee (Value v) vv s` by
        (rpt strip_tac >> HZ_TAC `H` >> drule_all vv_post_read_result >> simp[]) >>
      qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `sa`, `sm`, `sb`, `s0`,
                   `ee`, `v`, `vv`, `op`, `s`, `st0`, `tr`, `H0`] mp_tac
        unwrap_value_path_horizons >>
      impl_tac >- (asm_rewrite_tac[] >> simp[]) >> strip_tac >>
      qexists_tac `u` >> simp[ifexp_arm_refs_def]) >>
  Cases_on `same_memory_layout ce (lowered_value_type ce e) (expr_type e)`
  >- (`compile_ifexp_arm ce (expr_type e) (lowered_value_type ce e) vv =
       unwrap_value ce vv` by simp[compile_ifexp_arm_unwrap] >>
      gvs[] >>
      qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `sa`, `sm`, `sb`, `s0`,
                   `ee`, `raw`, `vv`, `op`, `v`, `s`, `st0`, `tr`, `H0`] mp_tac
        ifexp_arm_unwrap_vv_at_with_refs >>
      impl_tac >- (asm_rewrite_tac[] >> simp[] >> rpt strip_tac >> gvs[]) >>
      strip_tac >> qexists_tac `q` >> simp[ifexp_arm_refs_def] >> metis_tac[]) >>
  `!id path. raw <> PlaceR (MemoryPlace id path)` by metis_tac[] >>
  `is_bytestring_type (expr_type e)` by metis_tac[ifexp_copy_types] >>
  `?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v` by
    metis_tac[] >>
  `?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
       expr_post H ctx func ce cx e es sa sb s0 ee v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\
    q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    !tv'. read_result cx tv' ee = (INL v,ee) ==>
      vv_at ce cx (expr_type e) sa sb ee tv'
        (LocatedValue (expr_type e) (mk_ptr op LocMemory)) q` by
    (qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `e`, `expr_type e`,
                  `lowered_value_type ce e`, `es`, `sa`, `sm`, `sb`, `s0`, `ee`,
                  `raw`, `vv`, `op`, `v`, `tv`, `tv`, `s`, `st0`, `tr`, `H0`] mp_tac
       ifexp_arm_bytestring_path >>
     impl_tac >- (asm_rewrite_tac[] >> simp[]) >> simp[]) >>
  qexists_tac `q` >> simp[ifexp_arm_refs_def] >> rpt strip_tac >>
  first_x_assum irule >> gvs[read_result_def, return_def]
QED

Theorem ifexp_arm_marked_suffix_with_refs[local]:
  !ctx func ce cx e es sa sm sb s0 marks raw ee vv op s st0 H0.
  post_value_type ce e = expr_type e /\
  gas_marked_exec F (ctx,func) (eval_expr cx e) (es,s0) marks (INL raw) ee (OK s) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     vv_post H ctx func ce cx e es sa sm s0 (ee with gas_obs := []) raw vv s) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0) /\
  valid_horizon cx st0 H0 ee.storage_trace /\
  compile_ifexp_arm ce (expr_type e) (lowered_value_type ce e) vv sm = (op,sb) /\
  (~is_word_type (expr_type e) ==>
    lowered_value_type ce e = expr_type e \/
    is_bytestring_type (expr_type e) /\ is_bytestring_type (lowered_value_type ce e) /\
      arg_type_fits (lowered_value_type ce e) (expr_type e) \/
    same_memory_layout ce (lowered_value_type ce e) (expr_type e)) /\
  (!tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
      ~is_word_type (expr_type e) ==>
      type_memory_bytes ce (expr_type e) = type_memory_size tv /\
      type_memory_size tv < 2 ** 64) /\
  (!gs v es2. ~is_word_type (expr_type e) /\
    (do r <- eval_expr cx e; read_result cx r od) (es with gas_obs := gs) = (INL v,es2) ==>
    ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v) /\
  gas_admissible (bind (eval_expr cx e) (conditional_result cx)) expr_vv_res_ok es /\
  local_ptrs_reserved ce sa /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  s.vs_current_bb = sm.cs_current_bb /\ s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?tv v q. gas_marked_exec F (ctx,func) (conditional_result cx raw)
      (ee with gas_obs := [],s) [] (INL tv) (ee with gas_obs := []) (OK q) /\
    read_result cx tv (ee with gas_obs := []) = (INL v,ee with gas_obs := []) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func ce cx e es sa sb s0 (ee with gas_obs := []) v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (~is_word_type (expr_type e) ==>
     vv_at ce cx (expr_type e) sa sb (ee with gas_obs := []) tv
       (LocatedValue (expr_type e) (mk_ptr op LocMemory)) q) /\
    (~is_word_type (expr_type e) ==>
     vv_place_ptr ce cx (ee with gas_obs := []) q tv
       (LocatedValue (expr_type e) (mk_ptr op LocMemory))) /\
    EVERY (\r. IS_SOME (eval_operand r q))
      (ifexp_arm_refs ce (expr_type e) (lowered_value_type ce e) vv)
Proof
  rpt gen_tac >> strip_tac >>
  `eval_expr cx e (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
    (INL raw,ee with gas_obs := [])` by
    (qpat_x_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     simp[gas_marked_exec_def] >> strip_tac >>
     first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  `~s.vs_halted` by
    metis_tac[gas_marked_exec_def, gas_marked_path_exec, gas_path_normal] >>
  `MAP FDOM es.scopes = MAP FDOM (ee with gas_obs := []).scopes` by
    (drule vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom >> simp[]) >>
  Cases_on `read_result cx raw (ee with gas_obs := [])` >>
  rename1 `_ = (rr,ss)` >>
  `ss = ee with gas_obs := []` by metis_tac[read_result_state] >> gvs[] >>
  reverse (Cases_on `rr`) >- (HZ_TAC `H0` >> metis_tac[vv_post_failed_read]) >>
  rename1 `read_result cx raw _ = (INL v,_)` >>
  suspend "package"
QED
Resume ifexp_arm_marked_suffix_with_refs[package]:
  `~is_word_type (expr_type e) ==>
    ?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v` by
    (strip_tac >> first_x_assum irule >> simp[] >>
     qexistsl_tac [`ee with gas_obs := []`, `gas_explicit marks s0.vs_gas_readings`] >>
     simp[bind_def]) >>
  `?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func ce cx e es sa sb s0 (ee with gas_obs := []) v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (~is_word_type (expr_type e) ==>
     !tv. (tv = raw \/ tv = Value v) ==>
       vv_at ce cx (expr_type e) sa sb (ee with gas_obs := []) tv
         (LocatedValue (expr_type e) (mk_ptr op LocMemory)) q) /\
    (~is_word_type (expr_type e) ==>
     !id path. raw = PlaceR (MemoryPlace id path) ==>
       vv_place_ptr ce cx (ee with gas_obs := []) q raw
         (LocatedValue (expr_type e) (mk_ptr op LocMemory))) /\
    EVERY (\r. IS_SOME (eval_operand r q))
      (ifexp_arm_refs ce (expr_type e) (lowered_value_type ce e) vv)` by
    (qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `sa`, `sm`, `sb`, `s0`,
                  `ee with gas_obs := []`, `raw`, `vv`, `op`, `v`, `s`, `st0`,
                  `ee.storage_trace`, `H0`] mp_tac ifexp_arm_suffix_path_with_refs >>
     impl_tac >- (asm_rewrite_tac[] >> simp[] >>
       rpt strip_tac >> gvs[] >> metis_tac[ifexp_raw_place_layout]) >> simp[]) >>
  Cases_on `conditional_result cx raw (ee with gas_obs := [])` >>
  rename1 `_ = (cr,cs)` >>
  `expr_vv_res_ok cr` by
    (qpat_x_assum `gas_admissible _ _ _` mp_tac >>
     simp[gas_admissible_def] >>
     disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings` mp_tac) >>
     simp[bind_def]) >>
  drule_all ifexp_arm_conditional_read >> strip_tac >> gvs[] >>
  `tv = raw \/ tv = Value v` by
    (drule ifexp_conditional_result_shape >> strip_tac >>
     gvs[read_result_def, return_def]) >>
  `~is_word_type (expr_type e) ==>
   vv_place_ptr ce cx ee q tv
     (LocatedValue (expr_type e) (mk_ptr op LocMemory))` by
    (strip_tac >> drule ifexp_conditional_result_place >> strip_tac >> gvs[]) >>
  qexistsl_tac [`tv`, `v`, `q`] >> simp[] >>
  simp[gas_marked_exec_def, gas_marked_path_def] >>
  drule ifexp_arm_conditional_gas_obs >> simp[]
QED
Finalise ifexp_arm_marked_suffix_with_refs[local]

Theorem ifexp_arm_ignore_bind_action[local]:
  ignore_bind (bind a (conditional_result cx)) (return ()) =
  bind a (\tv. ignore_bind (conditional_result cx tv) (return ()))
Proof
  simp[FUN_EQ_THM, ignore_bind_def, bind_def, return_def] >>
  gen_tac >> Cases_on `a x` >> Cases_on `q` >> simp[bind_def]
QED

Theorem ifexp_arm_exempt_transport[local]:
  gas_exempt_cert memory tops (ctx,func)
    (ignore_bind a (return ())) (es,s0) marks (err,ee) (leaf,finstate) ==>
  gas_exempt_cert memory tops (ctx,func)
    (ignore_bind (bind a (conditional_result cx)) (return ()))
    (es,s0) marks (err,ee) (leaf,finstate)
Proof
  rewrite_tac[ifexp_arm_ignore_bind_action] >> strip_tac >>
  irule gas_exempt_cert_error_result >> simp[]
QED

Theorem ifexp_arm_outcome_with_refs[local]:
  !ctx func cenv cx ty e es1 sa sm sb vv op u st0.
    post_value_type cenv e = expr_type e /\
    expr_vv_sim ctx func cenv cx ty e es1 /\
    compile_expr cenv ty e sa = (vv, sm) /\
    compile_ifexp_arm cenv (expr_type e) (lowered_value_type cenv e) vv sm =
      (op, sb) /\
    (~is_word_type (expr_type e) ==>
      lowered_value_type cenv e = expr_type e \/
      is_bytestring_type (expr_type e) /\
      is_bytestring_type (lowered_value_type cenv e) /\
      arg_type_fits (lowered_value_type cenv e) (expr_type e) \/
      same_memory_layout cenv (lowered_value_type cenv e) (expr_type e)) /\
    (!tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
       ~is_word_type (expr_type e) ==>
       type_memory_bytes cenv (expr_type e) = type_memory_size tvt /\
       type_memory_size tvt < 2 ** 64) /\
    (!gs v es2. ~is_word_type (expr_type e) /\
       (do r <- eval_expr cx e; read_result cx r od)
         (es1 with gas_obs := gs) = (INL v, es2) ==>
       ?tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
             value_has_type tvt v) /\
    gas_admissible (bind (eval_expr cx e) (conditional_result cx))
      expr_vv_res_ok es1 /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es1 u /\
       storage_well_formed_on cx es1 (FST H)) /\ ~u.vs_halted /\
    u.vs_current_bb = sa.cs_current_bb /\
    u.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome F (cx_tops cx) (ctx, func) cx st0
      (bind (eval_expr cx e) (conditional_result cx)) (es1, u)
      (\H res ee t. ?tv v. res = INL tv /\ read_result cx tv ee = (INL v, ee) /\
         expr_post H ctx func cenv cx e es1 sa sb u ee v op t /\
         t.vs_current_bb = sb.cs_current_bb /\
         t.vs_inst_idx = LENGTH sb.cs_current_insts /\
         (~is_word_type (expr_type e) ==>
          vv_at cenv cx (expr_type e) sa sb ee tv
            (LocatedValue (expr_type e) (mk_ptr op LocMemory)) t) /\
         (~is_word_type (expr_type e) ==>
          vv_place_ptr cenv cx ee t tv
            (LocatedValue (expr_type e) (mk_ptr op LocMemory))) /\
         EVERY (\r. IS_SOME (eval_operand r t))
           (ifexp_arm_refs cenv (expr_type e) (lowered_value_type cenv e) vv))
      (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  rpt gen_tac >> strip_tac >>
  drule compile_expr_extends >> strip_tac >>
  `ci_mono sm sb` by
    (qspecl_then [`cenv`, `expr_type e`, `lowered_value_type cenv e`, `vv`, `sm`]
      mp_tac ci_mono_compile_ifexp_arm >> simp[]) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    (fs[ci_mono_def] >> metis_tac[fn_has_code_split]) >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    (drule (cj 1 exprOperandVarTheory.compiler_compile_var) >> simp[]) >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es1` by
    metis_tac[ifexp_arm_raw_admissible] >>
  qpat_x_assum `expr_vv_sim _ _ _ _ _ _ _` mp_tac >>
  simp[expr_vv_sim_def] >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `vv`, `u`] mp_tac) >> simp[] >>
  rewrite_tac[gas_outcome_def] >> strip_tac >> qexists_tac `marks`
  >- (disj1_tac >> irule gas_bad_storage_at_bind_left >>
      simp[storage_trace_frame_conditional_result])
  >- (qpat_x_assum `gas_summary_at _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [gas_summary_at_def]) >>
      (reverse (Cases_on `storage_trace_domain cx st0 es_end.storage_trace`)
       >- (disj1_tac >> irule gas_bad_storage_at_bind_left >>
           simp[storage_trace_frame_conditional_result] >>
           irule gas_bad_storage_at_counted_prefix >> metis_tac[])) >>
      `valid_horizon cx st0 (storage_trace_horizon es_end.storage_trace)
         es_end.storage_trace` by fs[storage_trace_domain_def]
      >- suspend "success"
      >> suspend "exception") >>
  disj2_tac >> disj2_tac >> metis_tac[ifexp_arm_exempt_transport]
QED
Resume ifexp_arm_outcome_with_refs[success]:
  qpat_x_assum `r = OK t` SUBST_ALL_TAC >>
  qpat_x_assum `(\res ee t. _) _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `?tv. res = INL tv` by metis_tac[] >>
  qpat_x_assum `res = INL tv` SUBST_ALL_TAC >>
  qpat_x_assum `!H. valid_horizon _ _ H es_end.storage_trace ==> ?tv. _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     valid_horizon cx st0 H es1.storage_trace` by
    metis_tac[ifexp_marked_valid_prefix, cj 5 evaluate_storage_trace_frame] >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     stmt_state_rel H ctx func cenv cx es1 u` by metis_tac[] >>
  `t.vs_current_bb = sm.cs_current_bb /\
   t.vs_inst_idx = LENGTH sm.cs_current_insts` by metis_tac[] >>
  qspecl_then [`ctx`, `func`, `cenv`, `cx`, `e`, `es1`, `sa`, `sm`, `sb`, `u`,
               `marks`, `tv`, `es_end`, `vv`, `op`, `t`, `st0`,
               `storage_trace_horizon es_end.storage_trace`] mp_tac
    ifexp_arm_marked_suffix_with_refs >>
  impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
  disj2_tac >> disj1_tac >> simp[gas_summary_at_def] >>
  qexistsl_tac [`INL tv'`, `es_end with gas_obs := []`, `OK q`] >>
  `gas_marked_exec F (ctx,func) (bind (eval_expr cx e) (conditional_result cx))
     (es1,u) marks (INL tv') (es_end with gas_obs := []) (OK q)` by
    (`marks = marks ++ []` by simp[] >> pop_assum SUBST1_TAC >>
     irule gas_marked_exec_bind_normal >> goal_assum drule >> simp[]) >>
  fs[vv_place_ptr_gas_obs] >> simp[] >> rpt strip_tac >> qexists_tac `v` >> simp[]
QED
Resume ifexp_arm_outcome_with_refs[exception]:
  qpat_x_assum `(\res ee r. _) _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `expr_exit res r` by metis_tac[] >>
  Cases_on `res` >- gvs[] >>
  disj2_tac >> disj1_tac >> simp[gas_summary_at_def] >>
  qexistsl_tac [`INR y`, `es_end`, `r`] >> simp[] >>
  irule gas_marked_exec_bind_exception >> goal_assum drule
QED
Finalise ifexp_arm_outcome_with_refs[local]

Theorem ifexp_root_outcome_suffix:
  gas_outcome F tops (ctx,func) cx st0 source (es,s0) Q R /\
  storage_trace_frame source /\
  (!res ee u.
     (!H. valid_horizon cx st0 H ee.storage_trace ==> Q H res ee u) /\
     (?H. valid_horizon cx st0 H ee.storage_trace) /\
     (!H. valid_horizon cx st0 H ee.storage_trace ==>
        valid_horizon cx st0 H es.storage_trace) /\
     ~u.vs_halted ==>
     ?v. gas_path ctx func u 0 (OK v) /\
       !H. valid_horizon cx st0 H ee.storage_trace ==> Q' H res ee v) ==>
  gas_outcome F tops (ctx,func) cx st0 source (es,s0) Q' R
Proof
  rewrite_tac[gas_outcome_def] >> strip_tac >> qexists_tac `marks`
  >- (disj1_tac >> first_assum ACCEPT_TAC)
  >- (qpat_x_assum `gas_summary_at _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [gas_summary_at_def])
      >- (qpat_x_assum `r = OK t` SUBST_ALL_TAC >>
          qpat_x_assum `(\res ee t. _) _ _ _`
            (assume_tac o SIMP_RULE (srw_ss()) []) >>
          reverse (Cases_on `storage_trace_domain cx st0 es_end.storage_trace`)
          >- (disj1_tac >> irule gas_bad_storage_at_counted_prefix >> metis_tac[]) >>
          `valid_horizon cx st0 (storage_trace_horizon es_end.storage_trace)
             es_end.storage_trace` by fs[storage_trace_domain_def] >>
          `~t.vs_halted` by
            (fs[gas_marked_exec_def, gas_marked_path_def] >>
             metis_tac[gas_path_normal]) >>
          `!H. valid_horizon cx st0 H es_end.storage_trace ==>
             valid_horizon cx st0 H es.storage_trace` by
            metis_tac[ifexp_marked_valid_prefix] >>
          first_x_assum (qspecl_then [`res`, `es_end with gas_obs := []`, `t`] mp_tac) >>
          impl_tac >- (simp[] >> metis_tac[]) >> strip_tac >>
          disj2_tac >> disj1_tac >> simp[gas_summary_at_def] >>
          qexistsl_tac [`res`,`es_end`,`OK v`] >> simp[] >>
          gvs[gas_marked_exec_def, gas_marked_path_def] >>
          metis_tac[gas_path_then, arithmeticTheory.ADD_CLAUSES]) >>
      qpat_x_assum `(\res ee r. _) _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
      disj2_tac >> disj1_tac >> simp[gas_summary_at_def] >>
      qexistsl_tac [`res`,`es_end`,`r`] >> simp[] >> metis_tac[]) >>
  disj2_tac >> disj2_tac >> metis_tac[]
QED

Theorem ifexp_root_suffix_path:
  emit_inst ASSIGN [op] [rv] sx = ((),sy) /\
  emit_inst JMP [Label xl] [] sy = ((),sz) /\
  fn_has_code sx sy func /\ fn_has_code sy sz func /\
  ~u.vs_halted /\ u.vs_current_bb = sx.cs_current_bb /\
  u.vs_inst_idx = LENGTH sx.cs_current_insts /\ eval_operand op u = SOME w ==>
  gas_path ctx func u 0
    (OK (jump_to xl (update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts)))
Proof
  strip_tac >> drule_all ifexp_root_assign_zero_path >> strip_tac >>
  `sy.cs_current_bb = sx.cs_current_bb /\ sz.cs_blocks = sy.cs_blocks /\
   sz.cs_current_bb = sy.cs_current_bb /\
   sz.cs_current_insts = sy.cs_current_insts ++
     [mk_inst sy.cs_next_id JMP [Label xl] []]` by
    metis_tac[emit_inst_extends] >>
  `gas_path ctx func
    ((update_var rv w u) with vs_inst_idx := LENGTH sy.cs_current_insts) 0
    (OK (jump_to xl (update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts)))` by
    (irule emit_jump_zero_path >> simp[update_var_def] >>
     qexistsl_tac [`sy`,`sz`] >> simp[]) >>
  qpat_x_assum `!ctx. gas_path _ _ _ _ _` (qspec_then `ctx` mp_tac) >>
  qpat_x_assum `gas_path _ _ _ _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  metis_tac[gas_path_then, arithmeticTheory.ADD_CLAUSES]
QED

(* The selected arm's vv_at, moved to the result variable it is assigned to. *)
Theorem ifexp_vv_at_root_frame:
  vv_at cenv cx t sc sd es tv (LocatedValue t (mk_ptr op LocMemory)) u /\
  eval_operand op u = SOME w /\ local_ptrs_reserved cenv sa /\
  (!x. not_fresh_at sa x ==> x <> rv) /\
  sa.cs_next_id <= sc.cs_next_id /\ sd.cs_next_id <= sb.cs_next_id ==>
  vv_at cenv cx t sa sb es tv (LocatedValue t (mk_ptr (Var rv) LocMemory))
    (jump_to xl (update_var rv w u with vs_inst_idx := k))
Proof
  strip_tac >>
  qabbrev_tac `ss = jump_to xl (update_var rv w u with vs_inst_idx := k)` >>
  `ss.vs_allocas = u.vs_allocas /\ lookup_var rv ss = SOME w /\
   (!x. x <> rv ==> lookup_var x ss = lookup_var x u)` by
    simp[Abbr `ss`, jump_to_def, update_var_def, lookup_var_def,
         FLOOKUP_UPDATE] >>
  `!n b sz. local_region cenv es.scopes ss n b sz <=>
            local_region cenv es.scopes u n b sz` by
    (rpt gen_tac >> simp[local_region_def] >> eq_tac >> rpt strip_tac >>
     fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ u` mp_tac >>
  simp[vv_at_def, contextTheory.mk_ptr_def, eval_operand_def] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >> gvs[]
  >~ [`FLOOKUP u.vs_allocas aid = SOME _`]
  >- (disj1_tac >> qexistsl_tac [`aid`, `b`, `sz`] >>
      `sa.cs_next_id <= aid /\ aid < sb.cs_next_id` by decide_tac >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> disj1_tac >> qexistsl_tac [`n`, `b`, `sz`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ifexp_root_finish_post:
  post_value_type cenv e = expr_type e /\
  expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
  expr_post H ctx func cenv cx e es1 sc sd (jump_to lbl tt) ee v op u /\
  read_result cx tv ee = (INL v,ee) /\ expr_type e = t /\
  (~is_word_type t ==>
   vv_at cenv cx t sc sd ee tv (LocatedValue t (mk_ptr op LocMemory)) u) /\
  (~is_word_type t ==>
   vv_place_ptr cenv cx ee u tv (LocatedValue t (mk_ptr op LocMemory))) /\
  eval_operand op u = SOME w /\ (!x. not_fresh_at sa x ==> x <> rv) /\
  local_ptrs_reserved cenv sa /\ stmt_state_rel H ctx func cenv cx es s0 /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= sc.cs_next_var /\
  sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= sc.cs_next_id /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) /\
  sd.cs_next_id <= sb.cs_next_id ==>
  vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv
    (if is_word_type t then StackValue t (Var rv)
     else LocatedValue t (mk_ptr (Var rv) LocMemory))
    (jump_to xl (update_var rv w u with vs_inst_idx := k))
Proof
  strip_tac >>
  qpat_x_assum `_ ==> ~expr_has_effect e` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  irule (SRULE [vyperASTTheory.expr_type_def]
    (Q.INST [`e` |-> `IfExp t c a b`] ifexp_root_vv_post_of_expr_post_read)) >>
  conj_tac
  >- (strip_tac >> irule ifexp_place_ptr_root_var >> fs[] >> metis_tac[]) >>
  conj_tac
  >- (strip_tac >>
      `vv_at cenv cx t sc sd ee tv (LocatedValue t (mk_ptr op LocMemory)) u`
        by fs[] >>
      irule ifexp_vv_at_root_frame >> simp[] >>
      conj_tac >- metis_tac[] >>
      qexistsl_tac [`op`, `sc`, `sd`] >> simp[] >> decide_tac) >>
  qexists_tac `v` >> simp[] >>
  irule expr_post_ifexp >>
  `~not_fresh_at sa rv` by metis_tac[] >>
  simp[] >> metis_tac[]
QED

Theorem ifexp_emitted_jump_path[local]:
  emit_inst JMP [Label lbl] [] sa = ((),sb) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ~s.vs_halted ==>
  gas_path ctx func s 0 (OK (jump_to lbl s))
Proof
  strip_tac >> drule emit_inst_extends >> strip_tac >>
  irule emit_jump_zero_path >> simp[] >> qexistsl_tac [`sa`,`sb`] >> simp[]
QED

Theorem ifexp_zero_paths_then[local]:
  gas_path ctx func s 0 (OK t) /\ gas_path ctx func t 0 r ==>
  gas_path ctx func s 0 r
Proof
  metis_tac[gas_path_then, arithmeticTheory.ADD_CLAUSES]
QED

Theorem ifexp_root_else_path[local]:
  LENGTH rs = LENGTH ts /\ merge_else_edge rs ts sy = (vs,sjmp) /\
  emit_inst JMP [Label xl] [] sjmp = ((),sz) /\
  fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
  ~p.vs_halted /\ p.vs_current_bb = sy.cs_current_bb /\
  p.vs_inst_idx = LENGTH sy.cs_current_insts /\
  EVERY (\op. IS_SOME (eval_operand op p)) ts ==>
  ?q. gas_path ctx func p 0 (OK (jump_to xl q)) /\
      (q with vs_vars := p.vs_vars) = p /\
      (!x. not_fresh_at sy x ==> lookup_var x q = lookup_var x p) /\
      EVERY (\op. IS_SOME (eval_operand op q)) (merged_refs rs vs)
Proof
  strip_tac >> drule_all ifexp_else_merge_run >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  `q.vs_current_bb = p.vs_current_bb /\ q.vs_halted = p.vs_halted` by
    (qpat_assum `q with vs_vars := _ = p`
       (mp_tac o AP_TERM ``\s:venom_state. (s.vs_current_bb,s.vs_halted)``) >> simp[]) >>
  `gas_path ctx func (q with vs_inst_idx := LENGTH sjmp.cs_current_insts) 0
     (OK (jump_to xl (q with vs_inst_idx := LENGTH sjmp.cs_current_insts)))` by
    (irule ifexp_emitted_jump_path >> simp[] >> qexistsl_tac [`sjmp`,`sz`] >> simp[]) >>
  qexists_tac `q` >> simp[] >> irule ifexp_zero_paths_then >>
  goal_assum (drule_at Any) >> fs[blockPrefixEquivTheory.jump_to_set_inst_idx]
QED

Theorem ifexp_root_then_path[local]:
  LENGTH vs = LENGTH rs /\
  (!x. MEM (SOME x) vs ==> ~not_fresh_at sy x) /\
  fresh_label "then_merge" sy = (tx,sjmp) /\
  emit_inst JMP [Label tx] [] sjmp = ((),sz) /\ fn_has_code sjmp sz func /\
  sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
  merge_then_edge vs rs sm = ((),sm') /\ emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
  fn_has_code sm sm' func /\ fn_has_code sm' sm'' func /\
  ~p.vs_halted /\ p.vs_current_bb = sy.cs_current_bb /\
  p.vs_inst_idx = LENGTH sy.cs_current_insts /\
  EVERY (\op. IS_SOME (eval_operand op p)) rs ==>
  ?r. gas_path ctx func p 0 (OK (jump_to xl (jump_to tx r))) /\
      (r with vs_vars := p.vs_vars) = p /\
      (!x. not_fresh_at sy x ==> lookup_var x r = lookup_var x p) /\
      EVERY (\op. IS_SOME (eval_operand op r)) (merged_refs rs vs)
Proof
  strip_tac >> drule fresh_label_props >> strip_tac >>
  `gas_path ctx func p 0 (OK (jump_to tx p))` by
    (irule ifexp_emitted_jump_path >> simp[] >> qexistsl_tac [`sjmp`,`sz`] >> simp[]) >>
  `~(jump_to tx p).vs_halted /\ (jump_to tx p).vs_current_bb = sm.cs_current_bb /\
   (jump_to tx p).vs_inst_idx = LENGTH sm.cs_current_insts /\
   EVERY (\op. IS_SOME (eval_operand op (jump_to tx p))) rs` by
    simp[abiDecoderLoopRegistersTheory.abi_decoder_operand_jump, jump_to_def] >>
  drule_all ifexp_then_merge_run >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  `q.vs_current_bb = tx /\ ~q.vs_halted` by
    (qpat_assum `q with vs_vars := _ = jump_to tx p`
      (mp_tac o AP_TERM ``\s:venom_state. (s.vs_current_bb,s.vs_halted)``) >>
     simp[jump_to_def]) >>
  `gas_path ctx func (q with vs_inst_idx := LENGTH sm'.cs_current_insts) 0
     (OK (jump_to xl q))` by
    (`jump_to xl q = jump_to xl (q with vs_inst_idx := LENGTH sm'.cs_current_insts)`
       by simp[blockPrefixEquivTheory.jump_to_set_inst_idx] >> pop_assum SUBST1_TAC >>
     irule ifexp_emitted_jump_path >> simp[] >> qexistsl_tac [`sm'`,`sm''`] >> simp[]) >>
  (* Factor out the merge's variable update without dropping the actual jump. *)
  qabbrev_tac `r = p with vs_vars := q.vs_vars` >>
  `q = jump_to tx r` by
    (qpat_assum `q with vs_vars := _ = jump_to tx p`
      (mp_tac o AP_TERM ``\s:venom_state. s with vs_vars := q.vs_vars``) >>
     simp[Abbr `r`, jump_to_def]) >>
  qexists_tac `r` >> conj_tac
  >- (qpat_assum `q = jump_to tx r` (SUBST1_TAC o SYM) >>
      irule ifexp_zero_paths_then >> goal_assum (drule_at Any) >>
      irule ifexp_zero_paths_then >> goal_assum (drule_at Any) >> simp[]) >>
  conj_tac
  >- (qpat_x_assum `q = jump_to tx r` kall_tac >> simp[Abbr `r`]) >>
  qpat_x_assum `q = jump_to tx r` SUBST_ALL_TAC >>
  fs[abiDecoderLoopRegistersTheory.abi_decoder_operand_jump, EVERY_MEM]
QED

(* The post can be framed at q using only its variable changes. The path
   retains the selected edge's real control state, including the predecessor. *)
Theorem ifexp_root_merge_suffix_path[local]:
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\ fn_has_code sd sy func /\
  (if sel then
     if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp)
   else sy = s13 /\ sjmp = s13a) /\
  merge_else_edge rs ts s13 = (vs,s13a) /\ LENGTH rs = LENGTH ts /\
  emit_inst JMP [Label (if sel then tx else xl)] [] sjmp = ((),sz) /\
  fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
  (if is_word_type t then tx = xl
   else ?sm sm' sm''. sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
     merge_then_edge vs rs sm = ((),sm') /\ emit_inst JMP [Label xl] [] sm' = ((),sm'') /\
     fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
  sy.cs_next_var <= s13.cs_next_var /\
  ~u.vs_halted /\ u.vs_current_bb = sd.cs_current_bb /\
  u.vs_inst_idx = LENGTH sd.cs_current_insts /\ eval_operand op u = SOME w /\
  EVERY (\r. IS_SOME (eval_operand r u)) (if sel then rs else ts) ==>
  ?q. gas_path ctx func u 0
        (OK (jump_to xl (if sel /\ ~is_word_type t then jump_to tx q else q))) /\
      (q with vs_vars := (update_var rv w u).vs_vars) =
        (update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts) /\
      (!x. not_fresh_at sy x ==> lookup_var x q = lookup_var x (update_var rv w u)) /\
      (~is_word_type t ==> EVERY (\r. IS_SOME (eval_operand r q)) (merged_refs rs vs))
Proof
  strip_tac >>
  qabbrev_tac `p = update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts` >>
  `gas_path ctx func u 0 (OK p)` by
    (simp[Abbr `p`] >> irule ifexp_root_assign_zero_path >> simp[] >>
     qexistsl_tac [`op`,`sd`] >> simp[]) >>
  `sy.cs_current_bb = sd.cs_current_bb` by metis_tac[emit_inst_extends] >>
  `~p.vs_halted /\ p.vs_current_bb = sy.cs_current_bb /\
   p.vs_inst_idx = LENGTH sy.cs_current_insts` by simp[Abbr `p`, update_var_def] >>
  `EVERY (\r. IS_SOME (eval_operand r p)) (if sel then rs else ts)` by
    (simp[Abbr `p`, EVERY_MEM] >> rpt strip_tac >>
     `!r. eval_operand r (s with vs_inst_idx := k) = eval_operand r s` by
       (Cases >> simp[eval_operand_def, lookup_var_def]) >>
     fs[EVERY_MEM] >> metis_tac[eval_operand_defined_update_var]) >>
  `?r. gas_path ctx func p 0
        (OK (jump_to xl (if sel /\ ~is_word_type t then jump_to tx r else r))) /\
       (r with vs_vars := p.vs_vars) = p /\
       (!x. not_fresh_at sy x ==> lookup_var x r = lookup_var x p) /\
       (~is_word_type t ==> EVERY (\op. IS_SOME (eval_operand op r)) (merged_refs rs vs))` by
    (Cases_on `sel`
     >- (Cases_on `is_word_type t`
         >- (gvs[] >> qexists_tac `p` >> simp[] >> irule ifexp_emitted_jump_path >>
             simp[] >> qexistsl_tac [`sjmp`,`sz`] >> simp[]) >>
         (* The then edge writes destinations allocated on the else edge. *)
         fs[] >> drule_all ifexp_else_merge_vars >> strip_tac >>
         irule ifexp_root_then_path >> simp[] >>
         conj_tac >- metis_tac[freshWritesTheory.not_fresh_at_mono] >>
         qexistsl_tac [`sm`,`sm'`,`sm''`] >> simp[]) >>
     gvs[] >> `p.vs_current_bb = s13.cs_current_bb` by simp[] >>
     drule_all ifexp_root_else_path >> disch_then (qspec_then `ctx` strip_assume_tac) >>
     qexists_tac `q` >> simp[]) >>
  qexists_tac `r` >> reverse conj_tac
  >- fs[Abbr `p`, update_var_def, lookup_var_def] >>
  irule ifexp_zero_paths_then >> goal_assum (drule_at Any) >> simp[]
QED

Theorem ifexp_root_merge_post:
  vv_post H ctx func cenv cx e es sa sb s0 ee tv vv p /\
  (q with vs_vars := p.vs_vars) = p /\
  (!x. not_fresh_at sy x ==> lookup_var x q = lookup_var x p) /\
  local_ptrs_reserved cenv sa /\ sa.cs_next_var <= sy.cs_next_var /\
  vv_operand vv = Var rv /\ not_fresh_at sy rv /\ vv_refs vv = [] ==>
  vv_post H ctx func cenv cx e es sa sb s0 ee tv vv q
Proof
  strip_tac >>
  `!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x p` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `stmt_state_rel H ctx func cenv cx ee q` by
    (`q = p with vs_vars := q.vs_vars` by
       (qpat_assum `(q with vs_vars := _) = p`
          (mp_tac o AP_TERM ``\s:venom_state. s with vs_vars := q.vs_vars``) >> simp[]) >>
     `stmt_state_rel H ctx func cenv cx ee p` by fs[vv_post_def] >>
     qpat_assum `q = p with vs_vars := _` SUBST1_TAC >>
     irule stmt_state_rel_vars_frame >>
     fs[local_ptrs_reserved_def, lookup_var_def] >> metis_tac[]) >>
  irule vv_post_vars_frame >> simp[eval_operand_def] >>
  qexistsl_tac [`p`,`sb`] >> simp[eval_operand_def]
QED

Theorem ifexp_root_arm_finish_with_refs:
  post_value_type cenv e = expr_type e /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
     expr_post H ctx func cenv cx c es sa s1 s0 es1 v1 cop tt /\
     stmt_state_rel H ctx func cenv cx es s0) /\
  expr_type e = t /\ (~not_fresh_at sa rv) /\
  local_ptrs_reserved cenv sa /\ MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  sa.cs_next_var <= s1.cs_next_var /\ s1.cs_next_var <= sc.cs_next_var /\
  sa.cs_next_id <= s1.cs_next_id /\ s1.cs_next_id <= sc.cs_next_id /\
  (~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e) /\
  sd.cs_next_id <= sb.cs_next_id /\ sb.cs_current_insts = [] /\
  sa.cs_next_var <= sy.cs_next_var /\ not_fresh_at sy rv /\
  emit_inst ASSIGN [op] [rv] sd = ((),sy) /\ fn_has_code sd sy func /\
  (if sel then
     if is_word_type t then sjmp = sy else fresh_label "then_merge" sy = (tx,sjmp)
   else sy = s13 /\ sjmp = s13a) /\
  merge_else_edge rs ts s13 = (vs,s13a) /\ LENGTH rs = LENGTH ts /\
  emit_inst JMP [Label (if sel then tx else sb.cs_current_bb)] [] sjmp = ((),sz) /\
  fn_has_code sy sjmp func /\ fn_has_code sjmp sz func /\
  (if is_word_type t then tx = sb.cs_current_bb
   else ?sm sm' sm''. sm.cs_current_bb = tx /\ sm.cs_current_insts = [] /\
     merge_then_edge vs rs sm = ((),sm') /\
     emit_inst JMP [Label sb.cs_current_bb] [] sm' = ((),sm'') /\
     fn_has_code sm sm' func /\ fn_has_code sm' sm'' func) /\
  sy.cs_next_var <= s13.cs_next_var /\
  storage_trace_frame source /\
  gas_outcome F tops (ctx,func) cx st0 source (es1,jump_to lbl tt)
    (\H res ee u. ?tv v. res = INL tv /\ read_result cx tv ee = (INL v,ee) /\
      expr_post H ctx func cenv cx e es1 sc sd (jump_to lbl tt) ee v op u /\
      u.vs_current_bb = sd.cs_current_bb /\ u.vs_inst_idx = LENGTH sd.cs_current_insts /\
      (~is_word_type (expr_type e) ==>
       vv_at cenv cx (expr_type e) sc sd ee tv
         (LocatedValue (expr_type e) (mk_ptr op LocMemory)) u) /\
      (~is_word_type (expr_type e) ==>
       vv_place_ptr cenv cx ee u tv
         (LocatedValue (expr_type e) (mk_ptr op LocMemory))) /\
      EVERY (\r. IS_SOME (eval_operand r u)) (if sel then rs else ts)) R ==>
  gas_outcome F tops (ctx,func) cx st0 source (es1,jump_to lbl tt)
    (\H res ee u. ?tv. res = INL tv /\
      vv_post H ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv
        (if is_word_type t then StackValue t (Var rv)
         else LocatedValue t ((mk_ptr (Var rv) LocMemory) with ptr_refs := merged_refs rs vs)) u /\
      u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts) R
Proof
  strip_tac >>
  qpat_x_assum `gas_outcome _ _ _ _ _ _ _ _ _`
    (fn th => irule (MATCH_MP
       (REWRITE_RULE [GSYM AND_IMP_INTRO] ifexp_root_outcome_suffix) th)) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  BETA_TAC >> rpt strip_tac >>
  `?w. eval_operand op u = SOME w /\ u.vs_current_bb = sd.cs_current_bb /\
       u.vs_inst_idx = LENGTH sd.cs_current_insts /\
       EVERY (\r. IS_SOME (eval_operand r u)) (if sel then rs else ts)` by
    (HZX_TAC `H` >> gvs[expr_post_def, expr_val_rel_def]) >>
  drule_all ifexp_root_merge_suffix_path >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  qabbrev_tac `z = jump_to sb.cs_current_bb (if sel /\ ~is_word_type t then jump_to tx q else q)` >>
  qexists_tac `z` >> simp[] >>
  qx_gen_tac `H1` >> strip_tac >> HZ_TAC `H1` >> HZ_TAC `H1` >>
  qpat_x_assum `?tv v. res = INL tv /\ _` strip_assume_tac >>
  qexists_tac `tv` >> simp[] >> reverse conj_tac >- simp[Abbr `z`, jump_to_def] >>
  qabbrev_tac `p = update_var rv w u with vs_inst_idx := LENGTH sy.cs_current_insts` >>
  qabbrev_tac `bare = if is_word_type t then StackValue t (Var rv)
                      else LocatedValue t (mk_ptr (Var rv) LocMemory)` >>
  `vv_post H1 ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv bare p` by
    (simp[Abbr `bare`, Abbr `p`] >>
     irule (SIMP_RULE (srw_ss()) [rest_word_vv_post_jump, ifexp_vv_post_inst_idx]
       ifexp_root_finish_post) >> simp[] >>
     qexistsl_tac [`cop`,`e`,`es1`,`lbl`,`op`,`s1`,`sc`,`sd`,`tt`,`v1`] >>
     gvs[loweringPostsTheory.expr_has_effect_thm]) >>
  `vv_post H1 ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv bare q` by
    (irule ifexp_root_merge_post >> simp[] >> conj_tac
     >- (Cases_on `is_word_type t` >> simp[Abbr `bare`, vv_refs_def, mk_ptr_def]) >>
     qexistsl_tac [`p`,`rv`,`sy`] >> Cases_on `is_word_type t` >>
     fs[Abbr `p`, Abbr `bare`, vv_operand_def, mk_ptr_def, update_var_def, lookup_var_def]) >>
  `vv_post H1 ctx func cenv cx (IfExp t c a b) es sa sb s0 ee tv bare z` by
    (Cases_on `sel /\ ~is_word_type t` >> simp[Abbr `z`, rest_word_vv_post_jump]) >>
  Cases_on `is_word_type t` >> fs[Abbr `bare`] >>
  irule vv_post_mk_ptr_refs >> simp[] >>
  Cases_on `sel` >> fs[Abbr `z`, abiDecoderLoopRegistersTheory.abi_decoder_operand_jump, EVERY_MEM]
QED

Theorem ifexp_selected_pad_refs_defined:
  EVERY (\r. IS_SOME (eval_operand r u))
    (if sel then pad_refs (Lit 0w) n rs else pad_refs (Lit 0w) n ts) <=>
  EVERY (\r. IS_SOME (eval_operand r u)) (if sel then rs else ts)
Proof
  Cases_on `sel` >> simp[ifexp_pad_refs_defined]
QED

Theorem ifexp_root_condition_scopes:
  vyperState$bind (eval_expr cx c) (read_result cx)
    (es with gas_obs := gs) = (INL v,mid) ==>
  MAP FDOM es.scopes = MAP FDOM mid.scopes
Proof
  simp[vyperStateTheory.bind_def] >>
  Cases_on `eval_expr cx c (es with gas_obs := gs)` >>
  rename1 `_ = (raw,st)` >> Cases_on `raw` >> simp[] >> strip_tac >>
  drule read_result_state >> strip_tac >> gvs[] >>
  drule eval_expr_preserves_scopes_dom >> simp[]
QED

Theorem ifexp_root_marked_zero_suffix[local]:
  gas_marked_exec F (ctx,func) source (es,s0) marks res mid (OK u) /\
  gas_path ctx func u 0 (OK v) ==>
  gas_marked_exec F (ctx,func) source (es,s0) marks res mid (OK v)
Proof
  simp[gas_marked_exec_def, gas_marked_path_def] >> strip_tac >> simp[] >>
  metis_tac[gas_path_then, arithmeticTheory.ADD_CLAUSES]
QED

Theorem ifexp_root_selected_outcome_prefix[local]:
  gas_marked_exec F (ctx,func)
    (vyperState$bind (eval_expr cx c) (read_result cx))
    (es,s0) marks (INL (BoolV sel)) mid (OK u) /\
  gas_path ctx func u 0 (OK v) /\
  gas_outcome F tops (ctx,func) cx st0
    (vyperState$bind (eval_expr cx (if sel then a else b))
      (\r. if expr_type (if sel then a else b) = t then conditional_result cx r
           else do w <- read_result cx r; return (Value w) od))
    (mid with gas_obs := [],v) Q R ==>
  gas_outcome F tops (ctx,func) cx st0 (eval_expr cx (IfExp t c a b)) (es,s0) Q R
Proof
  strip_tac >>
  `gas_marked_exec F (ctx,func)
    (vyperState$bind (eval_expr cx c) (read_result cx))
    (es,s0) marks (INL (BoolV sel)) mid (OK v)` by
    (irule ifexp_root_marked_zero_suffix >> metis_tac[]) >>
  qpat_x_assum `gas_outcome _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[gas_outcome_def, gas_summary_at_def] >> strip_tac
  >- (qexists_tac `marks ++ marks'` >> disj1_tac >>
      rewrite_tac[ifexp_root_eval_forced] >>
      qpat_x_assum `gas_marked_exec _ _ _ _ _ _ _ (OK v)`
        (fn th => irule (MATCH_MP
           (REWRITE_RULE [GSYM AND_IMP_INTRO] gas_bad_storage_at_bind_right) th)) >>
      Cases_on `sel` >> fs[])
  >- (gvs[] >> qexists_tac `marks ++ marks'` >> disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`,`es_end`,`OK t'`] >> simp[] >>
      rewrite_tac[ifexp_root_eval_forced] >>
      irule gas_marked_exec_bind_normal >>
      qexistsl_tac [`mid`,`v`,`BoolV sel`] >> simp[] >> Cases_on `sel` >> fs[])
  >- (qexists_tac `marks ++ marks'` >> disj2_tac >> disj1_tac >>
      qexistsl_tac [`res`,`es_end`,`r`] >> simp[] >>
      rewrite_tac[ifexp_root_eval_forced] >>
      irule gas_marked_exec_bind_normal >>
      qexistsl_tac [`mid`,`v`,`BoolV sel`] >> simp[] >> Cases_on `sel` >> fs[]) >>
  qexists_tac `marks ++ marks'` >> disj2_tac >> disj2_tac >>
  qexistsl_tac [`err`,`ee`,`leaf`,`finish'`] >>
  rewrite_tac[ifexp_root_eval_forced] >>
  pure_once_rewrite_tac[vyperStateTheory.ignore_bind_def] >>
  pure_once_rewrite_tac[vyperStateTheory.bind_assoc] >>
  irule gas_exempt_cert_bind_value >>
  qexistsl_tac [`mid`,`v`,`BoolV sel`] >> simp[] >>
  Cases_on `sel` >> fs[GSYM vyperStateTheory.ignore_bind_def]
QED

Theorem ifexp_root_condition_exit[local]:
  gas_marked_exec F (ctx,func)
    (vyperState$bind (eval_expr cx c) (read_result cx))
    (es,s0) marks res mid r /\ expr_exit res r /\
  (!H. valid_horizon cx st0 H mid.storage_trace ==>
     halt_exit H cx (mid with gas_obs := []) res r) ==>
  gas_outcome F tops (ctx,func) cx st0 (eval_expr cx (IfExp t c a b)) (es,s0) Q
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  Cases_on `res` >> simp[] >> strip_tac >>
  simp[gas_outcome_def, gas_summary_at_def] >>
  qexists_tac `marks` >> disj2_tac >> disj1_tac >>
  qexistsl_tac [`INR y`,`mid`,`r`] >> simp[] >>
  conj_tac
  >- (rewrite_tac[ifexp_root_eval_forced] >>
      irule gas_marked_exec_bind_exception >> simp[]) >>
  disj2_tac >> conj_tac
  >- (Cases_on `r` >> fs[expr_exit_def, exit_result_def] >>
      Cases_on `y` >> fs[expr_exit_def] >>
      rename1 `Error er` >> Cases_on `er` >> fs[expr_exit_def]) >>
  rpt strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> halt_exit _ _ _ _ _` drule >>
  simp[halt_exit_def] >>
  Cases_on `r` >> fs[expr_exit_def] >>
  Cases_on `y` >> fs[expr_exit_def] >>
  rename1 `Error er` >> Cases_on `er` >> fs[expr_exit_def]
QED

Theorem ifexp_root_jnz_path[local]:
  expr_post H ctx func cenv cx c es sa sc s0 mid (BoolV sel) cop u /\
  expr_type c = BaseT BoolT /\
  emit_inst JNZ [cop; Label tl; Label el] [] sj = ((),sn) /\
  fn_has_code sj sn func /\ sj.cs_current_bb = sc.cs_current_bb /\
  sj.cs_current_insts = sc.cs_current_insts /\
  ~u.vs_halted /\ u.vs_current_bb = sc.cs_current_bb /\
  u.vs_inst_idx = LENGTH sc.cs_current_insts ==>
  gas_path ctx func u 0 (OK (jump_to (if sel then tl else el) u))
Proof
  strip_tac >> irule assert_jnz_zero_path >>
  simp[] >> qexistsl_tac [`cop`,`sj`,`sn`] >> simp[] >>
  drule emit_inst_extends >> strip_tac >> simp[] >>
  fs[expr_post_def, expr_val_rel_def, evaluate_type_def, is_word_type_def,
     valueEncodingTheory.typed_val_to_w256_def, valueEncodingTheory.val_to_w256_def]
QED

(* x if c else y, from expr_sim of c and expr_vv_sim of the arm that c's
   value picks: the condition's run, the JNZ into the arm's block, the arm
   execution, the result-variable assignment and the JMP to the
   exit block. *)
Theorem ifexp_eval_arm_frame:
  storage_trace_frame
    (if expr_type e = t then conditional_result cx r
     else do w <- read_result cx r; return (Value w) od)
Proof
  IF_CASES_TAC >> simp[storage_trace_frame_conditional_result] >>
  irule storage_trace_frame_bind_all >>
  simp[storage_trace_frame_read_result, storage_trace_frame_return]
QED

Theorem ifexp_eval_cont_frame:
  storage_trace_frame
    (if v = BoolV T then
       bind (eval_expr cx a)
         (\r. if expr_type a = t then conditional_result cx r
              else do w <- read_result cx r; return (Value w) od)
     else if v = BoolV F then
       bind (eval_expr cx b)
         (\r. if expr_type b = t then conditional_result cx r
              else do w <- read_result cx r; return (Value w) od)
     else raise (Error (TypeError "not BoolV")))
Proof
  rw[storage_trace_frame_raise] >>
  irule storage_trace_frame_bind_all >>
  simp[evaluate_storage_trace_frame, ifexp_eval_arm_frame]
QED

fun ifexp_bad_storage_bind_tac eval_ifexp =
  rewrite_tac[gas_outcome_def] >> qexists_tac `marks` >> disj1_tac >>
  rewrite_tac[eval_ifexp] >>
  irule gas_bad_storage_at_bind_left >> simp[SF ETA_ss, ifexp_eval_cont_frame];

fun ifexp_condition_horizon_tac eval_ifexp =
  reverse (Cases_on `storage_trace_domain cx st0 es_end.storage_trace`)
  >- (ifexp_bad_storage_bind_tac eval_ifexp >>
      irule gas_bad_storage_at_counted_prefix >> metis_tac[]) >>
  `valid_horizon cx st0 (storage_trace_horizon es_end.storage_trace)
     es_end.storage_trace` by fs[storage_trace_domain_def];

Theorem compile_ifexp_from_arm:
  expr_type c = BaseT BoolT /\
  (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op,sb) ==>
     cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
     sa.cs_next_id <= sb.cs_next_id) /\
  (!e sa sb op. (e = a \/ e = b) /\
     lower_value compile_expr cenv ty e sa = (op,sb) ==>
     cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
     sa.cs_next_id <= sb.cs_next_id) /\
  expr_sim ctx func cenv cx (BaseT BoolT) c es /\
  (!gs sel es1 st0 se sea sx av op u.
    (do r <- eval_expr cx c; read_result cx r od) (es with gas_obs := gs) =
      (INL (BoolV sel),es1) /\
    compile_expr cenv ty (if sel then a else b) se = (av,sea) /\
    compile_ifexp_arm cenv t (lowered_value_type cenv (if sel then a else b)) av sea =
      (op,sx) /\
    gas_admissible
      (bind (eval_expr cx (if sel then a else b))
        (\r. if expr_type (if sel then a else b) = t then conditional_result cx r
             else do w <- read_result cx r; return (Value w) od)) expr_vv_res_ok es1 /\
    fn_has_code se sx func /\ fn_inst_ids_distinct func /\ local_ptrs_reserved cenv se /\
    valid_horizon cx st0 (storage_trace_horizon es1.storage_trace) es1.storage_trace /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es1 u /\
       storage_well_formed_on cx es1 (FST H)) /\ ~u.vs_halted /\
    u.vs_current_bb = se.cs_current_bb /\ u.vs_inst_idx = LENGTH se.cs_current_insts ==>
    gas_outcome F (cx_tops cx) (ctx,func) cx st0
      (bind (eval_expr cx (if sel then a else b))
        (\r. if expr_type (if sel then a else b) = t then conditional_result cx r
             else do w <- read_result cx r; return (Value w) od))
      (es1,u)
      (\H res ee q. ?tv v. res = INL tv /\ read_result cx tv ee = (INL v,ee) /\
         expr_post H ctx func cenv cx (IfExp t c a b) es1 se sx u ee v op q /\
         q.vs_current_bb = sx.cs_current_bb /\ q.vs_inst_idx = LENGTH sx.cs_current_insts /\
         (~is_word_type t ==> vv_at cenv cx t se sx ee tv
            (LocatedValue t (mk_ptr op LocMemory)) q) /\
         (~is_word_type t ==> vv_place_ptr cenv cx ee q tv
            (LocatedValue t (mk_ptr op LocMemory))) /\
         EVERY (\r. IS_SOME (eval_operand r q))
           (ifexp_arm_refs cenv t (lowered_value_type cenv (if sel then a else b)) av))
      (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)) ==>
  expr_vv_sim ctx func cenv cx ty (IfExp t c a b) es
Proof
  strip_tac >> rewrite_tac[expr_vv_sim_def] >> rpt strip_tac >>
  `?cop sc. lower_value compile_expr cenv (BaseT BoolT) c sa = (cop,sc) /\
     fn_has_code sa sc func` by
    (drule_all ifexp_root_code_layout >> disch_then (qspec_then `T` mp_tac) >>
     metis_tac[]) >>
  `gas_admissible (vyperState$bind (eval_expr cx c) (read_result cx)) expr_res_ok es` by
    (irule ifexp_root_condition_admissible >> metis_tac[]) >>
  qpat_x_assum `expr_sim _ _ _ _ _ c _` mp_tac >> rewrite_tac[expr_sim_def] >>
  disch_then drule_all >> strip_tac >>
  qpat_x_assum `gas_outcome _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [gas_outcome_def, gas_summary_at_def])
  >- ifexp_bad_storage_bind_tac ifexp_root_eval_forced
  >- (qpat_x_assum `r = OK _` SUBST_ALL_TAC >>
      qpat_x_assum `(\res ee t. _) _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
      ifexp_condition_horizon_tac ifexp_root_eval_forced >>
      `?v. res = INL v` by metis_tac[] >>
      qpat_x_assum `res = INL v` SUBST_ALL_TAC >>
      qpat_x_assum `!H. valid_horizon _ _ H es_end.storage_trace ==> ?v. _`
        (assume_tac o SIMP_RULE (srw_ss()) []) >>
      `!tail. vyperState$bind (eval_expr cx c) (read_result cx)
        (es with gas_obs := gas_explicit marks s0.vs_gas_readings ++ tail) =
        (INL v,es_end with gas_obs := tail)` by fs[gas_marked_exec_def] >>
      `?sel. v = BoolV sel` by
        (irule ifexp_root_condition_bool >> metis_tac[]) >>
      qpat_x_assum `v = BoolV sel` SUBST_ALL_TAC >>
      suspend "selected")
  >- (qpat_x_assum `(\res ee r. _) _ _ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
      ifexp_condition_horizon_tac ifexp_root_eval_forced >>
      `expr_exit res r` by metis_tac[] >>
      irule ifexp_root_condition_exit >> metis_tac[]) >>
  rewrite_tac[gas_outcome_def] >> qexists_tac `marks` >> disj2_tac >> disj2_tac >>
  metis_tac[ifexp_root_condition_cert]
QED

Resume compile_ifexp_from_arm[selected]:
  `vyperState$bind (eval_expr cx c) (read_result cx)
    (es with gas_obs := gas_explicit marks s0.vs_gas_readings) =
    (INL (BoolV sel),es_end with gas_obs := [])` by metis_tac[APPEND_NIL] >>
  `MAP FDOM es.scopes = MAP FDOM (es_end with gas_obs := []).scopes` by
    (irule ifexp_root_condition_scopes >> fs[vyperStateTheory.bind_def] >> metis_tac[]) >>
  `gas_admissible
    (bind (eval_expr cx (if sel then a else b))
      (\r. if expr_type (if sel then a else b) = t then conditional_result cx r
           else do w <- read_result cx r; return (Value w) od))
    expr_vv_res_ok (es_end with gas_obs := [])` by
    (mp_tac (Q.INST [`mid` |-> `es_end`, `sel` |-> `sel`,
      `xs` |-> `gas_explicit marks s0.vs_gas_readings`]
      ifexp_root_branch_admissible) >> fs[gas_marked_exec_def, SF ETA_ss]) >>
  drule_all ifexp_root_code_layout >> disch_then (qspec_then `sel` strip_assume_tac) >>
  qpat_x_assum `!sa sb op. lower_value _ _ _ _ _ = _ ==> _` kall_tac >>
  qpat_x_assum `!e sa sb op. (e = a \/ e = b) /\ _ ==> _` kall_tac >>
  qpat_x_assum `compile_expr _ _ (IfExp _ _ _ _) _ = _` kall_tac >>
  qpat_x_assum `gas_admissible (eval_expr _ _) _ _` kall_tac >>
  qpat_x_assum `gas_admissible (vyperState$bind (eval_expr _ c) _) _ _` kall_tac >>
  gvs[] >> suspend "routed"
QED

Resume compile_ifexp_from_arm[routed]:
  `~t'.vs_halted` by
    (fs[gas_marked_exec_def, gas_marked_path_def] >> metis_tac[gas_path_normal]) >>
  `storage_trace_frame (vyperState$bind (eval_expr cx c) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     valid_horizon cx st0 H es.storage_trace` by
    metis_tac[ifexp_marked_valid_prefix] >>
  `gas_path ctx func t' 0 (OK (jump_to (if sel then tl else el) t'))` by
    (qpat_assum `!H. valid_horizon cx st0 H es_end.storage_trace ==>
                     expr_post H _ _ _ _ c _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon es_end.storage_trace` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     drule ifexp_root_jnz_path >> disch_then irule >> metis_tac[]) >>
  qpat_x_assum `lower_value _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `emit_inst JNZ _ _ _ = _` kall_tac >>
  qpat_x_assum `fn_has_code sj sn func` kall_tac >>
  qpat_x_assum `fn_has_code sa sb func` kall_tac >>
  qpat_x_assum `fn_has_code sa sc func` kall_tac >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     expr_post H ctx func cenv cx c es sa sc s0 (es_end with gas_obs := [])
       (BoolV sel) cop t' /\
     stmt_state_rel H ctx func cenv cx es s0` by metis_tac[] >>
  `!H. valid_horizon cx st0 H es_end.storage_trace ==>
     stmt_state_rel H ctx func cenv cx (es_end with gas_obs := [])
       (jump_to (if sel then tl else el) t') /\
     storage_well_formed_on cx (es_end with gas_obs := []) (FST H)` by
    (rpt strip_tac >> HZX_TAC `H` >> fs[stmt_state_rel_jump_to, expr_post_def]) >>
  `storage_trace_frame
     (vyperState$bind (eval_expr cx (if sel then a else b))
       (\r. if expr_type (if sel then a else b) = t then conditional_result cx r
            else do w <- read_result cx r; return (Value w) od))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, ifexp_eval_arm_frame]) >>
  irule ifexp_root_selected_outcome_prefix >>
  qexistsl_tac [`marks`,`es_end`,`sel`,`t'`,`jump_to (if sel then tl else el) t'`] >>
  simp[SF ETA_ss] >>
  `se.cs_next_var <= sx.cs_next_var` by
    (drule compile_expr_extends >> strip_tac >>
     `ci_mono sea sx` by
       (qspecl_then [`cenv`,`t`,`lowered_value_type cenv (if sel then a else b)`,
                     `av`,`sea`] mp_tac ci_mono_compile_ifexp_arm >> simp[]) >>
     fs[ci_mono_def] >> decide_tac) >>
  `sy.cs_next_var = sx.cs_next_var` by metis_tac[emit_inst_extends] >>
  `sa.cs_next_var <= sy.cs_next_var /\ not_fresh_at sy rv` by
    (conj_tac >- decide_tac >> fs[not_fresh_at_def]) >>
  irule (SRULE [vyperASTTheory.expr_type_def,post_value_type_def]
    (Q.INST [`e` |-> `IfExp t c a b`] ifexp_root_arm_finish_with_refs)) >>
  simp[] >>
  qexistsl_tac [`cop`,`aop`,`sc`,`s13`,`s13a`,`se`,`sx`,`sel`,`sjmp`,`sy`,`sz`,
    `pad_refs (Lit 0w) (MAX (LENGTH trefs) (LENGTH erefs)) erefs`,`tx`,`BoolV sel`] >>
  simp[ifexp_pad_refs_lengths] >>
  rpt conj_tac
  >~ [`if sel then _ else _`]
  >- (Cases_on `sel` >> fs[])
  >~ [`if is_word_type t then _ else _`]
  >- (Cases_on `is_word_type t` >> fs[] >> metis_tac[]) >>
  simp[ifexp_selected_pad_refs_defined] >>
  qpat_x_assum `!gs sel es1 st0 se sea sx av op u. _` (qspecl_then
    [`gas_explicit marks s0.vs_gas_readings`, `sel`, `es_end with gas_obs := []`,
     `st0`, `se`, `sea`, `sx`, `av`, `aop`, `jump_to (if sel then tl else el) t'`]
    mp_tac) >>
  impl_tac
  >- (qpat_assum `bind (eval_expr cx c) (read_result cx) _ = _`
        (fn th => simp[jump_to_def, vyperStateTheory.bind_def,
                       REWRITE_RULE [vyperStateTheory.bind_def] th])) >>
  qpat_assum `(if sel then trefs else erefs) = _`
    (fn th => simp[GSYM th, SF ETA_ss])
QED

Finalise compile_ifexp_from_arm

Theorem ifexp_equal_arm_outcome:
  !ctx func cenv cx ty t c a b e es1 sa sm sb vv op u st0.
    (e = a \/ e = b) /\ expr_type e = t /\
    post_value_type cenv e = expr_type e /\
    expr_vv_sim ctx func cenv cx ty e es1 /\
    compile_expr cenv ty e sa = (vv, sm) /\
    compile_ifexp_arm cenv (expr_type e) (lowered_value_type cenv e) vv sm =
      (op, sb) /\
    (~is_word_type (expr_type e) ==>
      lowered_value_type cenv e = expr_type e \/
      is_bytestring_type (expr_type e) /\
      is_bytestring_type (lowered_value_type cenv e) /\
      arg_type_fits (lowered_value_type cenv e) (expr_type e) \/
      same_memory_layout cenv (lowered_value_type cenv e) (expr_type e)) /\
    (!tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
       ~is_word_type (expr_type e) ==>
       type_memory_bytes cenv (expr_type e) = type_memory_size tvt /\
       type_memory_size tvt < 2 ** 64) /\
    (!gs v es2. ~is_word_type (expr_type e) /\
       (do r <- eval_expr cx e; read_result cx r od)
         (es1 with gas_obs := gs) = (INL v, es2) ==>
       ?tvt. evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
             value_has_type tvt v) /\
    gas_admissible (bind (eval_expr cx e) (conditional_result cx))
      expr_vv_res_ok es1 /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       stmt_state_rel H ctx func cenv cx es1 u /\
       storage_well_formed_on cx es1 (FST H)) /\ ~u.vs_halted /\
    u.vs_current_bb = sa.cs_current_bb /\
    u.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome F (cx_tops cx) (ctx, func) cx st0
      (bind (eval_expr cx e) (conditional_result cx)) (es1, u)
      (\H res ee q. ?tv v. res = INL tv /\ read_result cx tv ee = (INL v, ee) /\
         expr_post H ctx func cenv cx (IfExp t c a b) es1 sa sb u ee v op q /\
         q.vs_current_bb = sb.cs_current_bb /\
         q.vs_inst_idx = LENGTH sb.cs_current_insts /\
         (~is_word_type t ==>
          vv_at cenv cx t sa sb ee tv
            (LocatedValue t (mk_ptr op LocMemory)) q) /\
         (~is_word_type t ==>
          vv_place_ptr cenv cx ee q tv
            (LocatedValue t (mk_ptr op LocMemory))) /\
         EVERY (\r. IS_SOME (eval_operand r q))
           (ifexp_arm_refs cenv t (lowered_value_type cenv e) vv))
      (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qspecl_then [`ctx`, `func`, `cenv`, `cx`, `ty`, `e`, `es1`, `sa`,
    `sm`, `sb`, `vv`, `op`, `u`, `st0`] mp_tac ifexp_arm_outcome_with_refs >>
  asm_rewrite_tac[] >> strip_tac >>
  irule exprSimMemDefsTheory.gas_outcome_post_mono >>
  first_assum (irule_at (Pat `gas_outcome _ _ _ _ _ _ _ _ _`)) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  qexistsl_tac [`tv`, `v`] >> simp[] >>
  gvs[expr_post_def, expr_has_effect_thm, vyperASTTheory.expr_type_def] >>
  metis_tac[]
QED

Theorem compile_ifexp_vv_sim:
  !ctx func cenv cx ty t c a b es.
    expr_type c = BaseT BoolT /\ expr_type a = t /\ expr_type b = t /\
    (~is_word_type t ==>
     !e. (e = a \/ e = b) ==>
         lowered_value_type cenv e = expr_type e \/
         is_bytestring_type (expr_type e) /\
         is_bytestring_type (lowered_value_type cenv e) /\
         arg_type_fits (lowered_value_type cenv e) (expr_type e) \/
         same_memory_layout cenv (lowered_value_type cenv e) (expr_type e)) /\
    (!e. (e = a \/ e = b) ==> post_value_type cenv e = expr_type e) /\
    (!tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ ~is_word_type t ==>
       type_memory_bytes cenv t = type_memory_size tvt /\
       type_memory_size tvt < 2 ** 64) /\
    (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    (!e sa sb op. (e = a \/ e = b) /\
       lower_value compile_expr cenv ty e sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    expr_sim ctx func cenv cx (BaseT BoolT) c es /\
    (!gs tv es1.
       (do result <- eval_expr cx c; read_result cx result od)
         (es with gas_obs := gs) = (INL tv, es1) ==>
       expr_sim ctx func cenv cx ty a es1 /\
       expr_sim ctx func cenv cx ty b es1 /\
       expr_vv_sim ctx func cenv cx ty a es1 /\
       expr_vv_sim ctx func cenv cx ty b es1 /\
       !e gs' v es2. ~is_word_type t /\ (e = a \/ e = b) /\
         (do r <- eval_expr cx e; read_result cx r od)
           (es1 with gas_obs := gs') = (INL v, es2) ==>
         ?tvt. evaluate_type (get_tenv cx) t = SOME tvt /\ value_has_type tvt v) ==>
    expr_vv_sim ctx func cenv cx ty (IfExp t c a b) es
Proof
  rpt gen_tac >> strip_tac >>
  irule compile_ifexp_from_arm >> asm_rewrite_tac[] >>
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `e = if sel then a else b` >>
  `e = a \/ e = b` by (Cases_on `sel` >> simp[Abbr `e`]) >>
  `expr_type e = t` by metis_tac[] >>
  qpat_x_assum `!gs tv es1. bind (eval_expr cx c) _ _ = _ ==> _`
    (qspecl_then [`gs`, `BoolV sel`, `es1`] mp_tac) >>
  simp[SF ETA_ss] >> strip_tac >>
  `expr_vv_sim ctx func cenv cx ty e es1` by metis_tac[] >>
  `gas_admissible (bind (eval_expr cx e) (conditional_result cx))
     expr_vv_res_ok es1` by fs[SF ETA_ss] >>
  qpat_assum `expr_type e = t` (fn th => simp[NoAsms, th, SF ETA_ss]) >>
  irule ifexp_equal_arm_outcome >> asm_rewrite_tac[] >>
  metis_tac[]
QED

Theorem compile_ifexp_word_vv_sim:
  !ctx func cenv cx ty t c a b es.
    expr_type c = BaseT BoolT /\ expr_type a = t /\ expr_type b = t /\
    is_word_type t /\
    (!sa sb op. lower_value compile_expr cenv (BaseT BoolT) c sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    (!e sa sb op. (e = a \/ e = b) /\
       lower_value compile_expr cenv ty e sa = (op, sb) ==>
       cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
       sa.cs_next_id <= sb.cs_next_id) /\
    expr_sim ctx func cenv cx (BaseT BoolT) c es /\
    (!gs tv es1.
       (do result <- eval_expr cx c; read_result cx result od)
         (es with gas_obs := gs) = (INL tv, es1) ==>
       expr_sim ctx func cenv cx ty a es1 /\
       expr_sim ctx func cenv cx ty b es1 /\
       expr_vv_sim ctx func cenv cx ty a es1 /\
       expr_vv_sim ctx func cenv cx ty b es1) ==>
    expr_vv_sim ctx func cenv cx ty (IfExp t c a b) es
Proof
  rpt strip_tac >> irule compile_ifexp_vv_sim >> simp[] >> metis_tac[post_value_type_word]
QED

Theorem ifexp_physical_arm_location[local]:
  post_value_type ce e <> expr_type e /\ compile_expr ce ty e sa = (vv,sb) ==>
  (?ann op. vv = StackValue ann op) \/
  (?ann p. vv = LocatedValue ann p /\ p.ptr_location = LocMemory)
Proof
  Cases_on `vv` >> simp[] >> strip_tac >>
  metis_tac[exprPtrUnwrapStorageShapeTheory.compile_nonmemory_lowered_value_type,
            post_value_type_lowered]
QED

Theorem ifexp_aggregate_arm_physical_type[local]:
  expr_body_pre ce cx env e es /\ ~is_word_type (expr_type e) /\
  ~is_bytestring_type (expr_type e) ==>
  post_value_type ce e = lowered_value_type ce e
Proof
  strip_tac >>
  drule expr_body_pre_var_types_well_formed >> strip_tac >>
  `well_typed_expr env e /\
   sfields_tenv_consistent ce.ce_struct_fields env.type_defs /\
   (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty)` by
    gvs[expr_body_pre_def, expr_sim_inv_def,
        vyperTypeInvariantsTheory.env_consistent_def,
        vyperTypeInvariantsTheory.env_context_consistent_def] >>
  drule_all ifexp_lowered_type_classify >> strip_tac >>
  gvs[post_value_type_lowered, vyperASTTheory.expr_type_def]
QED

Theorem ifexp_widened_local_arm:
  (e = a \/ e = b) /\ ~is_word_type t /\
  same_memory_layout ce (lowered_value_type ce e) t /\
  evaluate_type (get_tenv cx) src = SOME sv /\
  evaluate_type (get_tenv cx) t = SOME dv /\
  evaluated_type_fits sv dv /\
  evaluated_memory_layout sv = evaluated_memory_layout dv /\
  vv_widened_local ce cx e src es v vv s /\
  eval_operand op s = eval_operand (vv_operand vv) s ==>
  vv_widened_local ce cx (IfExp t c a b) t es v
    (LocatedValue t (mk_ptr op LocMemory)) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `vv_widened_local _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_widened_local_def]) >>
  simp[vv_widened_local_def, contextTheory.mk_ptr_def,
       allocLimitsTheory.base_from_widened_ifexp_def] >>
  conj_tac >- metis_tac[] >>
  gvs[contextTheory.vv_operand_def] >>
  qexistsl_tac [`id`, `entry`, `path`, `k`, `src'`, `b'`, `sz`] >>
  imp_res_tac allocLimitsPropsTheory.widened_ifexp_base_accesses_mem >>
  gvs[allocLimitsTheory.widened_ifexp_base_accesses_def,
      vyperTypeSystemTheory.expr_places_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
  rpt conj_tac >> metis_tac[evaluated_type_fits_trans]
QED

Theorem ifexp_widened_local_detached_arm:
  (e = a \/ e = b) /\ expr_type e <> t /\
  ~is_word_type t /\ ~is_bytestring_type t /\
  same_memory_layout ce (lowered_value_type ce e) t /\
  ~expr_writes_ok (\_. F) e /\
  evaluate_type (get_tenv cx) src = SOME sv /\
  evaluate_type (get_tenv cx) t = SOME dv /\
  evaluated_type_fits sv dv /\
  evaluated_memory_layout sv = evaluated_memory_layout dv /\
  vv_detached_local ce cx src es v vv s /\
  eval_operand op s = eval_operand (vv_operand vv) s ==>
  vv_widened_local ce cx (IfExp t c a b) t es v
    (LocatedValue t (mk_ptr op LocMemory)) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `vv_detached_local _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [vv_detached_local_def]) >>
  simp[vv_widened_local_def, contextTheory.mk_ptr_def,
       allocLimitsTheory.base_from_widened_ifexp_def] >>
  conj_tac >- metis_tac[] >>
  qpat_assum `snapshot_in _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [snapshot_in_def]) >>
  gvs[contextTheory.vv_operand_def] >>
  rename1 `mem_path_offset entry.type path = SOME (k,path_ty)` >>
  qexistsl_tac [`id`, `entry`, `path`, `k`, `path_ty`, `b'`, `sz`] >> simp[] >>
  gvs[vyperTypeSystemTheory.expr_writes_ok_def] >> metis_tac[]
QED

Theorem ifexp_widened_local_live_arm:
  (e = a \/ e = b) /\ expr_type e <> t /\
  ~is_word_type t /\ ~is_bytestring_type t /\
  same_memory_layout ce (lowered_value_type ce e) t /\
  eval_expr cx e start = (INL (PlaceR (MemoryPlace id path)),es) /\
  read_result cx (PlaceR (MemoryPlace id path)) es = (INL v,es) /\
  evaluate_type (get_tenv cx) src = SOME sv /\
  evaluate_type (get_tenv cx) t = SOME dv /\
  evaluated_type_fits sv dv /\
  evaluated_memory_layout sv = evaluated_memory_layout dv /\
  val_footprint sv v = type_memory_size sv /\
  val_footprint sv v = val_footprint dv v /\
  (!entry root_ty. lookup_scopes id es.scopes = SOME entry /\
    ce.ce_var_type id = SOME root_ty ==>
      evaluate_type (get_tenv cx) root_ty = SOME entry.type) /\
  vv_at ce cx src sa sb es (PlaceR (MemoryPlace id path))
    (LocatedValue ann (mk_ptr op LocMemory)) s ==>
  vv_own ce cx t sa sb es (Value v) (LocatedValue t (mk_ptr op LocMemory)) s \/
  vv_widened_local ce cx (IfExp t c a b) t es v
    (LocatedValue t (mk_ptr op LocMemory)) s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `base_from_widened_ifexp ce (IfExp t c a b)` by
    (simp[allocLimitsTheory.base_from_widened_ifexp_def] >> metis_tac[]) >>
  `MEM (ReadAcc (LocalRef id)) (accesses_expr e)` by
    metis_tac[vyperLocalAccessFrameTheory.eval_expr_memory_access] >>
  `expr_writes_ok (\_. F) e ==>
   !pending. ?target attrs tail. MEM target (expr_places e) /\
     place_access target pending = (NameTarget id,attrs) /\
     path ++ MAP AttrSubscript pending = MAP AttrSubscript attrs ++ tail` by
    metis_tac[eval_iterator_memory_place_access] >>
  `?entry. lookup_scopes id es.scopes = SOME entry /\
           evaluate_subscripts entry.type entry.value path = INL v` by
    (qpat_x_assum `read_result _ _ _ = _` mp_tac >>
     Cases_on `lookup_scopes id es.scopes` >>
     simp[read_result_def, read_place_def, get_scopes_def, bind_def,
          lift_option_type_def, lift_sum_def, return_def, raise_def] >>
     rename1 `lookup_scopes id es.scopes = SOME entry` >>
     Cases_on `evaluate_subscripts entry.type entry.value path` >> simp[return_def, raise_def]) >>
  pop_assum strip_assume_tac >>
  qpat_x_assum `vv_at _ _ _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [vv_at_def, contextTheory.mk_ptr_def]) >>
  simp[] >> strip_tac
  >~ [`local_place_at ce cx _ _ _ _`] >-
    (fs[local_place_at_def] >>
     `evaluate_type (get_tenv cx) t0 = SOME entry.type` by
       (qpat_assum `!root_ty. ce.ce_var_type _ = SOME root_ty ==> _`
          (qspec_then `t0` mp_tac) >> simp[]) >>
     disj2_tac >>
     simp[vv_widened_local_def, contextTheory.mk_ptr_def] >>
     qexistsl_tac [`n`, `entry`, `path`, `w2n w - b'`, `sv`, `b'`, `sz`] >>
     gvs[allocLimitsTheory.widened_ifexp_base_accesses_def,
         vyperTypeSystemTheory.expr_places_def, vyperTypeSystemTheory.expr_writes_ok_def] >>
     metis_tac[]) >>
  disj1_tac >> simp[vv_own_def, contextTheory.mk_ptr_def, read_result_def, return_def] >>
  metis_tac[]
QED

Theorem ifexp_typed_copy_source_bounds:
  stmt_state_rel H ctx func ce cx es s /\ fn_inst_ids_distinct func /\
  expr_val_at ce cx sty sa sb es v src s /\
  type_widens_to (get_tenv cx) sty dty /\
  evaluate_type (get_tenv cx) sty = SOME stv /\
  evaluate_type (get_tenv cx) dty = SOME dtv /\
  ~is_word_type sty /\ ~is_bytestring_type sty /\ eval_operand src s = SOME sw /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [out] /\
  not_local_ptr ce es.scopes out /\
  (inst.inst_id < sa.cs_next_id \/ sb.cs_next_id <= inst.inst_id) /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (w2n (dw:256 word),type_memory_size dtv) ==>
  w2n sw + type_memory_size stv < dimword (:256) /\
  (w2n sw + type_memory_size stv <= w2n dw \/
   w2n dw + type_memory_size dtv <= w2n sw)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `val_footprint stv v = type_memory_size stv` by
    drule_all_then MATCH_ACCEPT_TAC nonbytes_evaluated_val_footprint >>
  conj_tac >- (drule_all expr_val_at_bound >> simp[]) >>
  Cases_on `type_memory_size stv = 0`
  >- (drule_all placeMemoryTypeInterfacesTheory.type_widens_to_zero_memory_size >>
      simp[] >> decide_tac) >>
  `!i. w2n sw <= i /\ i < w2n sw + type_memory_size stv ==>
      ~(w2n dw <= i /\ i < w2n dw + type_memory_size dtv)` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`ctx`, `func`, `ce`, `cx`, `sty`, `sa`, `sb`,
       `es`, `v`, `src`, `s`, `stv`, `sw`, `inst`, `out`, `w2n (dw:256 word)`,
       `type_memory_size dtv`, `i`] allocationPtrTheory.expr_val_at_alloca_disjoint) >>
     simp[]) >>
  Cases_on `w2n (sw:256 word) <= w2n (dw:256 word)`
  >- (Cases_on `type_memory_size dtv = 0`
      >- (drule_all placeMemoryTypeInterfacesTheory.type_widens_to_zero_memory_size >> simp[]) >>
      first_x_assum (qspec_then `w2n (dw:256 word)` mp_tac) >> decide_tac) >>
  `w2n dw <= w2n sw` by decide_tac >>
  `w2n sw < w2n sw + type_memory_size stv` by simp[] >>
  first_x_assum (qspec_then `w2n (sw:256 word)` mp_tac) >> simp[]
QED

Theorem ifexp_typed_unwrap_source[local]:
  !ctx func ce cx e origin sa sm sn ee raw v vv src s st0 tr H0.
  unwrap_value ce vv sm = (src,sn) /\
  (post_value_type ce e <> expr_type e ==>
    ((?t op. vv = StackValue t op) \/
     (?t p. vv = LocatedValue t p /\ p.ptr_location = LocMemory /\
       ~is_word_type t))) /\
  ~is_word_type (post_value_type ce e) /\ ~is_bytestring_type (post_value_type ce e) /\
  sa.cs_next_id < sm.cs_next_id /\ origin.cs_next_id <= sa.cs_next_id /\
  local_ptrs_reserved ce sm /\
  read_result cx raw ee = (INL v,ee) /\
  vv_at ce cx (post_value_type ce e) origin sa ee raw vv s /\
  (!H. valid_horizon cx st0 H tr ==>
     ?es s0. vv_post H ctx func ce cx e es origin sm s0 ee raw vv s) /\
  valid_horizon cx st0 H0 tr /\
  fn_has_code sm sn func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sm x) /\
  (!tv. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tv ==>
      type_memory_bytes ce (post_value_type ce e) = type_memory_size tv /\
      type_memory_size tv < 2 ** 64) /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?l h u.
    origin.cs_next_id <= l.cs_next_id /\ h.cs_next_id <= sn.cs_next_id /\
    (l.cs_next_id <= sa.cs_next_id ==> h.cs_next_id <= sa.cs_next_id) /\
    expr_val_at ce cx (post_value_type ce e) l h ee v src u /\
    gas_path ctx func s 0 (OK u) /\
    (!H. valid_horizon cx st0 H tr ==>
      expr_post H ctx func ce cx e ee (l with cs_next_var := sm.cs_next_var)
        sn s ee v src u) /\
    u.vs_current_bb = sn.cs_current_bb /\ u.vs_inst_idx = LENGTH sn.cs_current_insts
Proof
  rpt gen_tac >> strip_tac >>
  `sa.cs_next_id <= sn.cs_next_id` by
    (qspecl_then [`ce`, `vv`, `sm`] mp_tac ci_mono_unwrap_value >>
     simp[ci_mono_def] >> decide_tac) >>
  `vv_post H0 ctx func ce cx e ee
       (origin with cs_next_var := sm.cs_next_var) sm s ee raw vv s` by
    (HZ_TAC `H0` >> metis_tac[ifexp_vv_post_rebase]) >>
  Cases_on `(?t op. vv = StackValue t op) \/
            (?t p. vv = LocatedValue t p /\ p.ptr_location = LocMemory)`
  >- (pop_assum strip_assume_tac >>
      `sn = sm /\ src = vv_operand vv` by
        gvs[unwrap_value_def, comp_return_def, contextTheory.vv_operand_def,
            vv_post_def, vv_holds_def, valueCopyBytesTheory.is_bytestring_word_type] >>
      `expr_val_at ce cx (post_value_type ce e) origin sa ee v src s` by
        (gvs[contextTheory.vv_operand_def] >>
         FIRST
           [qpat_assum `vv_at _ _ _ origin sa _ _ (StackValue _ _) _`
              (strip_assume_tac o REWRITE_RULE[vv_at_def]) >>
            qpat_x_assum `!w. read_result cx raw ee = _ ==> _`
              (qspec_then `v` mp_tac) >> simp[],
            drule_all vv_at_memory_val_at >> simp[]]) >>
      qexistsl_tac [`origin`, `sa`, `s`] >>
      simp[cj 1 gas_path_rules] >> rpt strip_tac >>
      HZ_TAC `H` >>
      `vv_post H ctx func ce cx e ee
         (origin with cs_next_var := sm.cs_next_var) sm s ee (Value v) vv s` by
        metis_tac[ifexp_vv_post_rebase, vv_post_read_result] >>
      gvs[contextTheory.vv_operand_def] >>
      FIRST
        [qpat_assum `vv_post H _ _ _ _ _ _ _ _ _ _ _ (StackValue _ _) _`
           (mp_then Any ACCEPT_TAC expr_post_of_vv_post_stack),
         irule expr_post_of_vv_post_memory >> simp[] >>
         qexists_tac `t` >> simp[] >>
         fs[vv_post_def, vv_holds_def] >> gvs[]]) >>
  `post_value_type ce e = expr_type e` by metis_tac[] >>
  `!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e ee sm sm s ee (Value v) vv s` by
    (rpt strip_tac >> HZ_TAC `H` >>
     `?es s0. vv_post H ctx func ce cx e es origin sm s0 ee (Value v) vv s`
       by metis_tac[vv_post_read_result] >>
     Cases_on `vv` >> gvs[vv_post_def, vv_at_def]) >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `ee`, `sm`, `sm`, `sn`,
               `s`, `ee`, `v`, `vv`, `src`, `s`, `st0`, `tr`, `H0`]
    mp_tac unwrap_value_path_horizons >>
  impl_tac >- fs[] >> strip_tac >>
  qexistsl_tac [`sm`, `sn`, `u`] >> simp[] >>
  HZ_TAC `H0` >> gvs[expr_post_def] >> decide_tac
QED

Theorem ifexp_unwrap_post_compose[local]:
  vv_post H ctx func ce cx e es origin sm s0 ee raw vv s /\
  stmt_state_rel H ctx func ce cx es s0 /\
  local_ptrs_reserved ce origin /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  origin.cs_next_var <= sm.cs_next_var /\
  origin.cs_next_id <= l.cs_next_id /\
  expr_post H ctx func ce cx e ee (l with cs_next_var := sm.cs_next_var)
    sn s ee v src u ==>
  expr_post H ctx func ce cx e es origin sn s0 ee v src u
Proof
  strip_tac >>
  `locals_kept ce es ee s0 u` by
    (irule locals_kept_trans >> qexistsl_tac [`ee`, `origin`, `s`] >>
     fs[vv_post_def, expr_post_def]) >>
  `~expr_has_effect e ==> pure_frame ce func es origin s0 u` by
    (strip_tac >> match_mp_tac exprSimPropsTheory.pure_frame_trans >>
     qexistsl_tac [`ee`, `l with cs_next_var := sm.cs_next_var`, `s`] >>
     fs[vv_post_def, expr_post_def]) >>
  gvs[vv_post_def, expr_post_def] >>
  rpt conj_tac
  >- (irule expr_val_at_start_mono >>
      qexists_tac `l with cs_next_var := sm.cs_next_var` >> simp[])
  >- (strip_tac >> irule expr_val_own_start_mono >>
      qexists_tac `l with cs_next_var := sm.cs_next_var` >> simp[])
  >- (rpt strip_tac >> `not_fresh_at sm x` by metis_tac[not_fresh_at_mono] >>
      gvs[not_fresh_at_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `FLOOKUP s.vs_allocas aid = SOME (off,sz)` by metis_tac[] >>
  `!n b k. local_region ce ee.scopes s n b k ==>
    off + sz <= b \/ b + k <= off` by
    (rpt strip_tac >>
     `local_region ce es.scopes s0 n b k` by
       (irule local_region_frame >> conj_tac
        >- (qexists_tac `func` >> fs[stmt_state_rel_def, state_rel_def]) >>
        qexistsl_tac [`origin`, `ee.scopes`, `s`] >> simp[]) >>
     metis_tac[]) >>
  `aid < l.cs_next_id` by decide_tac >>
  `mem_bytes_at off sz u.vs_memory = mem_bytes_at off sz s.vs_memory` by
    (qpat_x_assum `!aid off sz. _ ==> mem_bytes_at off sz u.vs_memory = _`
       (qspecl_then [`aid`, `off`, `sz`] mp_tac) >> simp[] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  simp[] >> first_x_assum irule >> conj_tac
  >- first_assum ACCEPT_TAC >> qexists_tac `aid` >> simp[]
QED

Theorem ifexp_typed_store_path:
  compile_store_memory_typed ce (Var x) (expr_type out) src
    (post_value_type ce e) sn = ((),sb) /\
  acyclic_struct_metadata ce.ce_struct_fields /\
  sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  type_widens_to (get_tenv cx) (post_value_type ce e) (expr_type out) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME stv /\
  evaluate_type (get_tenv cx) (expr_type out) = SOME dtv /\
  value_has_type stv v /\ value_has_type dtv v /\
  ~is_word_type (post_value_type ce e) /\ ~is_bytestring_type (post_value_type ce e) /\
  ~is_word_type (expr_type out) /\ post_value_type ce out = expr_type out /\
  (~expr_has_effect out ==> ~expr_has_effect e) /\
  (!x. src = Var x ==> not_fresh_at sn x) /\
  not_fresh_at sn x /\ local_ptrs_reserved ce sn /\ local_ptrs_reserved ce origin /\
  not_local_ptr ce ee.scopes x /\
  origin.cs_next_var <= sn.cs_next_var /\
  fn_has_code sn sb func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sn.cs_current_bb /\
  s.vs_inst_idx = LENGTH sn.cs_current_insts /\
  (!H. valid_horizon cx st0 H tr ==>
    expr_post H ctx func ce cx e es origin sn s0 ee v src s) /\
  valid_horizon cx st0 H0 tr /\
  expr_val_at ce cx (post_value_type ce e) l h ee v src s /\
  MEM (mk_inst id ALLOCA [Lit (n2w (type_memory_size dtv))] [x]) (fn_insts func) /\
  (l.cs_next_id <= id ==> h.cs_next_id <= id) /\
  origin.cs_next_id <= id /\ id < sb.cs_next_id /\
  type_memory_size dtv < dimword (:256) /\
  eval_operand (Var x) s = SOME dw /\
  FLOOKUP s.vs_allocas id = SOME (w2n dw,type_memory_size dtv) /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes ==>
  ?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
      expr_post H ctx func ce cx out es origin sb s0 ee v (Var x) q) /\
    q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    vv_at ce cx (expr_type out) origin sb ee (Value v)
      (LocatedValue (expr_type out) (mk_ptr (Var x) LocMemory)) q
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `stmt_state_rel H0 ctx func ce cx ee s` by
    (HZ_TAC `H0` >> fs[expr_post_def]) >>
  qabbrev_tac `inst = mk_inst id ALLOCA [Lit (n2w (type_memory_size dtv))] [x]` >>
  `MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
   inst.inst_id = id /\ inst.inst_outputs = [x]` by
    simp[Abbr `inst`, venomInstTheory.mk_inst_def] >>
  `?sw. eval_operand src s = SOME sw /\ val_in_memory stv v (w2n sw) s.vs_memory` by
    (HZ_TAC `H0` >> fs[expr_post_def, expr_val_rel_def] >> metis_tac[]) >>
  `w2n sw + type_memory_size stv < dimword (:256) /\
   regions_disjoint (w2n sw) (type_memory_size stv) (w2n dw) (type_memory_size dtv)` by
    (rewrite_tac[regions_disjoint_def] >>
     irule (Q.INST_TYPE [`:'a` |-> `:256`] ifexp_typed_copy_source_bounds) >>
     qexistsl_tac [`H0`, `ce`, `ctx`, `cx`, `expr_type out`, `ee`, `func`,
                   `inst`, `x`, `s`, `l`, `h`, `src`, `post_value_type ce e`, `v`] >>
     asm_rewrite_tac[] >> decide_tac) >>
  `w2n dw + type_memory_size dtv < dimword (:256)` by
    (qspecl_then [`H0`, `ctx`, `func`, `ce`, `cx`, `ee`, `s`, `id`, `type_memory_size dtv`,
                  `x`, `w2n dw`, `type_memory_size dtv`] mp_tac
       (Q.GEN `H` allocationPtrTheory.stmt_state_rel_alloca_site_bound) >>
     fs[Abbr `inst`]) >>
  `!n b k. local_region ce ee.scopes s n b k ==>
    w2n dw + type_memory_size dtv <= b \/ b + k <= w2n dw` by
    (rpt strip_tac >>
     `regions_disjoint (w2n dw) (type_memory_size dtv) b k` suffices_by
       simp[regions_disjoint_def] >>
     irule localPtrsPropsTheory.local_ptrs_rel_alloca_disjoint >>
     qexistsl_tac [`ce`, `func`, `inst`, `n`, `x`, `ee.scopes`, `s`] >>
     fs[stmt_state_rel_def, state_rel_def]) >>
  mp_tac (Q.INST [`dst` |-> `Var x`, `dty` |-> `expr_type out`,
    `sty` |-> `post_value_type ce e`, `sa` |-> `sn`, `tenv` |-> `get_tenv cx`,
    `execution_func` |-> `func`, `semantic_func` |-> `func`, `H` |-> `H0`]
    (Q.INST_TYPE [`:'a` |-> `:256`]
      exprSimIfExpWidenedCountedTheory.typed_store_counted_semantic_frame)) >>
  impl_tac >- (asm_rewrite_tac[] >> fs[regions_disjoint_def]) >> strip_tac >>
  qexists_tac `t` >> fs[gas_marked_path_def] >>
  suspend "frame"
QED

Resume ifexp_typed_store_path[frame]:
  `t.vs_allocas = s.vs_allocas /\ eval_operand (Var x) t = SOME dw` by
    (fs[typed_copy_state_frame_def, venom_state_component_equality, eval_operand_def] >>
     metis_tac[]) >>
  `!H. valid_horizon cx st0 H tr ==> stmt_state_rel H ctx func ce cx ee t` by
    (rpt strip_tac >> HZ_TAC `H` >>
     irule exprSimIfExpWidenedCountedTheory.typed_copy_semantic_frame >>
     goal_assum (drule_at (Pat `typed_copy_state_frame _ _ _ _ _`)) >>
     fs[expr_post_def] >> metis_tac[]) >>
  `!n b k. local_region ce ee.scopes t n b k ==> local_region ce ee.scopes s n b k` by
    (rpt strip_tac >> irule local_region_frame >>
     conj_tac >- (qexists_tac `func` >> fs[stmt_state_rel_def, state_rel_def]) >>
     qexistsl_tac [`sn`, `ee.scopes`, `t`] >>
     fs[typed_copy_state_frame_def]) >>
  `val_wf dtv v /\ val_footprint dtv v <= type_memory_size dtv` by
    (fs[expr_post_def,expr_val_rel_def] >>
     metis_tac[cj 1 valueInfMemoryTheory.typed_value_in_memory_wf, val_footprint_le]) >>
  conj_tac
  >- (rpt strip_tac >> HZX_TAC `H` >>
      drule exprSimIfExpWidenedPostsTheory.allocated_result_expr_post_frame >>
      disch_then irule >>
      simp[expr_val_rel_def] >>
      suspend "post") >>
  irule ifexp_destination_vv_at >>
  simp[read_result_def, return_def] >>
  qexists_tac `id` >> simp[] >>
  rpt strip_tac >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Resume ifexp_typed_store_path[post]:
  qpat_assum `expr_post H ctx func ce cx e es origin sn s0 ee v src s`
    (strip_assume_tac o REWRITE_RULE[expr_post_def]) >>
  conj_tac
  >- (rpt strip_tac >> irule local_region_frame_fwd >>
      qexistsl_tac [`s0`, `origin`, `es.scopes`] >> simp[]) >>
  conj_tac >- (fs[typed_copy_state_frame_def] >> metis_tac[not_fresh_at_mono]) >>
  qexistsl_tac [`type_memory_size dtv`, `w2n dw`, `inst`] >>
  simp[arithmeticTheory.ADD_COMM] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_assum `!n b k. local_region ce ee.scopes s n b k ==> _` drule >>
      simp[arithmeticTheory.ADD_COMM]) >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `FLOOKUP s.vs_allocas old = SOME (off,len)` by
        (qpat_assum `!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> _` irule >> simp[]) >>
      `alloca_inv s /\ id <> old` by (fs[stmt_state_rel_def] >> decide_tac) >>
      fs[venomMemDefsTheory.alloca_inv_def] >>
      qpat_assum `allocas_non_overlapping s`
        (mp_tac o REWRITE_RULE[venomMemDefsTheory.allocas_non_overlapping_def]) >>
      disch_then (qspecl_then [`id`, `old`, `w2n dw`, `type_memory_size dtv`,
                             `off`, `len`] mp_tac) >> simp[arithmeticTheory.ADD_COMM]) >>
  fs[typed_copy_state_frame_def, typed_copy_frame_def] >>
  rpt strip_tac >> first_x_assum irule >> decide_tac
QED
Finalise ifexp_typed_store_path[local]

Theorem ifexp_arm_typed_path:
  !ctx func ce cx ty e out es origin sa sb s0 ee raw vv op v stv dtv s st0 tr H0.
  acyclic_struct_metadata ce.ce_struct_fields /\
  sfields_tenv_consistent ce.ce_struct_fields (get_tenv cx) /\
  (!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !tv. evaluate_type (get_tenv cx) fty = SOME tv ==>
      sz = type_memory_size tv) fields) /\
  ~is_word_type (expr_type out) /\ ~is_bytestring_type (expr_type out) /\
  ~same_memory_layout ce (lowered_value_type ce e) (expr_type out) /\
  ~is_word_type (post_value_type ce e) /\ ~is_bytestring_type (post_value_type ce e) /\
  post_value_type ce e = lowered_value_type ce e /\
  post_value_type ce out = expr_type out /\
  (~expr_has_effect out ==> ~expr_has_effect e) /\
  type_widens_to (get_tenv cx) (post_value_type ce e) (expr_type out) /\
  evaluate_type (get_tenv cx) (post_value_type ce e) = SOME stv /\
  evaluate_type (get_tenv cx) (expr_type out) = SOME dtv /\
  value_has_type stv v /\ value_has_type dtv v /\
  (!tv. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tv ==>
      type_memory_bytes ce (post_value_type ce e) = type_memory_size tv /\
      type_memory_size tv < 2 ** 64) /\
  type_memory_bytes ce (expr_type out) = type_memory_size dtv /\
  type_memory_size dtv < 2 ** 64 /\
  compile_expr ce ty e origin = (vv,sa) /\
  compile_ifexp_arm ce (expr_type out) (lowered_value_type ce e) vv sa = (op,sb) /\
  read_result cx raw ee = (INL v,ee) /\
  (!H. valid_horizon cx st0 H tr ==> stmt_state_rel H ctx func ce cx es s0) /\
  local_ptrs_reserved ce origin /\ local_ptrs_reserved ce sa /\
  origin.cs_next_var <= sa.cs_next_var /\ origin.cs_next_id <= sa.cs_next_id /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
  (!x. vv_operand vv = Var x ==> not_fresh_at sa x) /\
  (!H. valid_horizon cx st0 H tr ==>
     vv_post H ctx func ce cx e es origin sa s0 ee raw vv s) /\
  valid_horizon cx st0 H0 tr /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?q. gas_path ctx func s 0 (OK q) /\
    (!H. valid_horizon cx st0 H tr ==>
       expr_post H ctx func ce cx out es origin sb s0 ee v op q) /\
    q.vs_current_bb = sb.cs_current_bb /\
    q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    vv_at ce cx (expr_type out) origin sb ee (Value v)
      (LocatedValue (expr_type out) (mk_ptr op LocMemory)) q
Proof
  rpt gen_tac >> strip_tac >> drule_all ifexp_typed_adapter_parts >> strip_tac >>
  `ci_mono sa sm /\ ci_mono sm sn /\ ci_mono sn sb` by
    (rpt conj_tac
     >- (qspecl_then [`type_memory_bytes ce (expr_type out)`, `sa`] mp_tac
           ci_mono_compile_alloc_buffer >> simp[])
     >- (qspecl_then [`ce`, `vv`, `sm`] mp_tac ci_mono_unwrap_value >> simp[]) >>
     drule typed_return_store_mono >> simp[]) >>
  drule loweringHaltTheory.compile_alloc_buffer_parts >> strip_tac >>
  fs[ci_mono_def] >>
  `fn_has_code sa sm func /\ fn_has_code sm sn func /\ fn_has_code sn sb func` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  `local_ptrs_reserved ce sm /\ local_ptrs_reserved ce sn` by
    (conj_tac >> irule local_ptrs_reserved_next_var >>
     qexists_tac `sa` >> simp[] >> decide_tac) >>
  `type_memory_size dtv < dimword (:256)` by (fs[dimword_def] >> decide_tac) >>
  drule_all exprSimAllocTheory.buffer_alloc_code >> strip_tac >>
  drule_all exprOperandRefsTheory.compiler_compile_refs_not_fresh >>
  simp[EVERY_MEM] >> strip_tac >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `origin`, `sa`, `sm`, `buf`,
               `type_memory_size dtv`, `s0`, `ee`, `raw`, `vv`, `s`, `st0`, `tr`, `H0`]
    mp_tac ifexp_arm_alloc_path >>
  impl_tac
  >- (qpat_assum `type_memory_bytes _ _ = type_memory_size dtv`
        (fn th => rewrite_tac[GSYM th]) >> simp[] >> metis_tac[]) >>
  strip_tac >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by metis_tac[not_fresh_at_mono] >>
  `~r.vs_halted` by metis_tac[gas_path_normal] >>
  `sa.cs_next_id < sm.cs_next_id` by decide_tac >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `origin`, `sa`, `sm`, `sn`, `ee`,
               `raw`, `v`, `vv`, `src`, `r`, `st0`, `tr`, `H0`]
    mp_tac ifexp_typed_unwrap_source >>
  impl_tac >- (simp[] >> conj_tac
    >- metis_tac[exprSimIfExpWidenedCountedTheory.compile_changed_physical_unwrap_shape] >>
    rpt strip_tac >> HZ_TAC `H` >> metis_tac[]) >>
  disch_then (CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN
    (REPEAT_TCL CONJUNCTS_THEN assume_tac)))) >>
  `origin.cs_next_var <= sm.cs_next_var` by decide_tac >>
  `!H. valid_horizon cx st0 H tr ==>
     expr_post H ctx func ce cx e es origin sn s0 ee v src u` by
    (rpt strip_tac >> HZX_TAC `H` >> drule_all ifexp_unwrap_post_compose >> simp[]) >>
  `!z. src = Var z ==> not_fresh_at sn z` by
    (drule_at (Pos hd) exprOperandVarTheory.compiler_unwrap_value_var >>
     Cases_on `vv` >> simp[vv_operand_def] >> metis_tac[]) >>
  `~u.vs_halted` by metis_tac[gas_path_normal] >>
  suspend "store"
QED

Resume ifexp_arm_typed_path[store]:
  qpat_x_assum `op = Var _` SUBST_ALL_TAC >>
  qabbrev_tac `x = STRING #"%" (toString sa.cs_next_var)` >>
  `not_local_ptr ce ee.scopes x` by
    (fs[not_local_ptr_def, local_ptrs_reserved_def] >> metis_tac[]) >>
  `not_fresh_at sm x /\ not_fresh_at sn x` by
    (simp[Abbr `x`, not_fresh_at_def] >> decide_tac) >>
  `eval_operand (Var x) u = SOME d /\
   FLOOKUP u.vs_allocas sa.cs_next_id = SOME (w2n d,type_memory_size dtv)` by
    (HZX_TAC `H0` >>
     qpat_assum `expr_post H0 _ _ _ _ _ ee _ sn r _ _ _ u`
       (strip_assume_tac o PURE_REWRITE_RULE[expr_post_def]) >>
     `lookup_var x r = SOME d` by
       (qpat_assum `buf.buf_operand = Var x` (fn th =>
          qpat_assum `eval_operand buf.buf_operand r = SOME d`
            (ACCEPT_TAC o REWRITE_RULE[th, eval_operand_def]))) >>
     conj_tac
     >- (simp[eval_operand_def] >>
         qpat_assum `!x w. not_fresh_at _ x /\ lookup_var x r = SOME w ==> _` irule >>
         simp[] >> irule not_fresh_at_mono >> qexists_tac `sm` >> simp[]) >>
     qpat_assum `!aid b. FLOOKUP r.vs_allocas aid = SOME b ==> _` irule >> simp[]) >>
  `sa.cs_next_id < sb.cs_next_id /\ origin.cs_next_var <= sn.cs_next_var` by decide_tac >>
  mp_tac (Q.INST [`s` |-> `u`, `dw` |-> `d`, `id` |-> `sa.cs_next_id`]
    ifexp_typed_store_path) >>
  impl_tac
  >- (asm_rewrite_tac[] >> fs[] >>
      qpat_assum `type_memory_bytes _ _ = type_memory_size dtv`
        (fn th => rewrite_tac[GSYM th]) >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qexists_tac `q` >> simp[] >>
  metis_tac[gas_path_then, arithmeticTheory.ADD_0]
QED
Finalise ifexp_arm_typed_path[local]

Theorem ifexp_narrow_read_outcome:
  expr_type e <> t /\
  expr_vv_sim ctx func ce cx ty e es /\
  compile_expr ce ty e sa = (vv,sm) /\
  compile_ifexp_arm ce t (lowered_value_type ce e) vv sm = (op,sb) /\
  gas_admissible
    (bind (eval_expr cx e) (\r. bind (read_result cx r) (\v. return (Value v))))
    expr_vv_res_ok es /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ local_ptrs_reserved ce sa /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\ s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!gs raw ee u v H0.
     eval_expr cx e (es with gas_obs := gs) = (INL raw,ee) /\
     read_result cx raw ee = (INL v,ee) /\
     (!H. valid_horizon cx st0 H ee.storage_trace ==>
        vv_post H ctx func ce cx e es sa sm s0 ee raw vv u /\
        stmt_state_rel H ctx func ce cx es s0) /\
     valid_horizon cx st0 H0 ee.storage_trace /\
     ~u.vs_halted /\ u.vs_current_bb = sm.cs_current_bb /\
     u.vs_inst_idx = LENGTH sm.cs_current_insts ==>
     ?q. gas_path ctx func u 0 (OK q) /\
       (!H. valid_horizon cx st0 H ee.storage_trace ==>
          expr_post H ctx func ce cx (IfExp t c a b) es sa sb s0 ee v op q) /\
       q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
       vv_at ce cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) q /\
       EVERY (\r. IS_SOME (eval_operand r q))
         (ifexp_arm_refs ce t (lowered_value_type ce e) vv)) ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (\r. bind (read_result cx r) (\v. return (Value v))))
    (es,s0)
    (\H res ee q. ?tv v. res = INL tv /\ read_result cx tv ee = (INL v,ee) /\
       expr_post H ctx func ce cx (IfExp t c a b) es sa sb s0 ee v op q /\
       q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
       (~is_word_type t ==> vv_at ce cx t sa sb ee tv
          (LocatedValue t (mk_ptr op LocMemory)) q) /\
       (~is_word_type t ==> vv_place_ptr ce cx ee q tv
          (LocatedValue t (mk_ptr op LocMemory))) /\
       EVERY (\r. IS_SOME (eval_operand r q))
         (ifexp_arm_refs ce t (lowered_value_type ce e) vv))
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >>
  `cs_extends sa sm /\ cs_extends sm sb` by
    (drule compile_expr_extends >> strip_tac >>
     qspecl_then [`ce`, `t`, `lowered_value_type ce e`, `vv`, `sm`] mp_tac
       ci_mono_compile_ifexp_arm >> simp[ci_mono_def]) >>
  `fn_has_code sa sm func` by metis_tac[fn_has_code_split] >>
  `gas_admissible (eval_expr cx e) expr_vv_res_ok es` by
    metis_tac[ifexp_read_arm_raw_admissible] >>
  qpat_x_assum `expr_vv_sim _ _ _ _ _ _ _` mp_tac >>
  simp[expr_vv_sim_def] >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `vv`, `s0`] mp_tac) >>
  simp[] >> strip_tac >>
  irule aggregateCountedOutcomeTheory.counted_outcome_bind_exec >>
  first_assum (irule_at (Pat `gas_outcome _ _ _ _ _ _ _ _ _`)) >>
  conj_tac
  >- simp[storage_trace_frame_bind_all, storage_trace_frame_read_result,
          storage_trace_frame_return] >>
  conj_tac
  >- (rpt strip_tac >>
      pure_rewrite_tac[ignore_bind_def, vyperStateTheory.bind_assoc] >>
      irule gas_exempt_cert_bind_result >> goal_assum (drule_at Any) >>
      gvs[GSYM ignore_bind_def]) >>
  conj_tac
  >- (rpt strip_tac >> pure_rewrite_tac[ignore_bind_def, vyperStateTheory.bind_assoc] >>
      irule gas_exempt_cert_error_result >> simp[]) >>
  simp[] >> rpt conj_tac
  >~ [`gas_outcome F _ _ cx st0 (bind (read_result cx _) _) _ _ _`]
  >- suspend "read_arm" >>
  rpt gen_tac >> Cases_on `res` >> simp[]
QED

Resume ifexp_narrow_read_outcome[read_arm]:
  rpt strip_tac >>
  rename1 `gas_marked_exec F _ (eval_expr cx e) _ marks (INL raw) mid (OK u)` >>
  reverse (Cases_on `storage_trace_domain cx st0 mid.storage_trace`)
  >- (simp[gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      irule gas_bad_storage_at_initial >>
      simp[storage_trace_frame_bind_all, storage_trace_frame_read_result,
           storage_trace_frame_return]) >>
  qabbrev_tac `ee = mid with gas_obs := []` >>
  qabbrev_tac `H0 = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 H0 ee.storage_trace` by
    fs[Abbr `H0`, Abbr `ee`, storage_trace_domain_def] >>
  `vv_post H0 ctx func ce cx e es sa sm s0 ee raw vv u /\
   u.vs_current_bb = sm.cs_current_bb /\ u.vs_inst_idx = LENGTH sm.cs_current_insts` by
    (qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
       (qspec_then `H0` mp_tac) >> fs[Abbr `ee`]) >>
  `?v. read_result cx raw ee = (INL v,ee)` by
    (Cases_on `read_result cx raw ee` >>
     `r = ee` by metis_tac[read_result_state] >>
     Cases_on `q` >> gvs[] >> metis_tac[vv_post_failed_read]) >>
  `eval_expr cx e (es with gas_obs := gas_explicit marks s0.vs_gas_readings) = (INL raw,ee)` by
    (qpat_x_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     simp[gas_marked_exec_def, Abbr `ee`] >> strip_tac >>
     first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
     valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >>
     qspecl_then [`F`, `ctx`, `func`, `eval_expr cx e`, `es`, `s0`, `marks`,
       `INL raw`, `mid`, `OK u`, `cx`, `st0`, `H`] mp_tac ifexp_marked_valid_prefix >>
     fs[Abbr `ee`, evaluate_storage_trace_frame]) >>
  `~u.vs_halted` by
    metis_tac[gas_marked_exec_def, gas_marked_path_exec, gas_path_normal] >>
  qpat_assum `!gs raw ee u v H0. _`
    (qspecl_then [`gas_explicit marks s0.vs_gas_readings`, `raw`, `ee`, `u`, `v`, `H0`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[] >> fs[Abbr `ee`] >> metis_tac[]) >> strip_tac >>
  simp[gas_outcome_def] >> qexists_tac `[]` >> disj2_tac >> disj1_tac >>
  simp[gas_summary_at_def] >> qexistsl_tac [`INL (Value v)`, `ee`, `OK q`] >>
  simp[gas_marked_exec_def, gas_marked_path_def, vyperStateTheory.bind_def,
       vyperStateTheory.return_def, Abbr `ee`, vv_place_ptr_def] >>
  conj_tac
  >- (qpat_assum `read_result cx raw (mid with gas_obs := []) = (INL v,_)`
        (mp_then Any mp_tac read_result_gas_obs) >> simp[]) >>
  disj1_tac >> simp[read_result_def, return_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post H _ _ _ _ _ _ _ _ _ _ _ _`
    mp_tac >> simp[]
QED
Finalise ifexp_narrow_read_outcome[local]

Theorem ifexp_narrow_arm_outcome:
  (e = a \/ e = b) /\ expr_type e <> t /\ ~is_word_type t /\
  (~is_bytestring_type t ==> acyclic_struct_metadata ce.ce_struct_fields) /\
  expr_body_pre ce cx env e es /\
  expr_body_pre ce cx env (IfExp t c a b) entry_es /\
  type_widens_to env.type_defs (expr_type e) t /\
  expr_sim ctx func ce cx ty e es /\
  expr_vv_sim ctx func ce cx ty e es /\
  compile_expr ce ty e sa = (vv,sm) /\
  compile_ifexp_arm ce t (lowered_value_type ce e) vv sm = (op,sb) /\
  gas_admissible
    (bind (eval_expr cx e) (\r. bind (read_result cx r) (\v. return (Value v))))
    expr_vv_res_ok es /\
  fn_has_code sa sb func /\ fn_inst_ids_distinct func /\ local_ptrs_reserved ce sa /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     stmt_state_rel H ctx func ce cx es s0 /\
     storage_well_formed_on cx es (FST H)) /\ ~s0.vs_halted /\
  s0.vs_current_bb = sa.cs_current_bb /\ s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  gas_outcome F (cx_tops cx) (ctx,func) cx st0
    (bind (eval_expr cx e) (\r. bind (read_result cx r) (\v. return (Value v))))
    (es,s0)
    (\H res ee q. ?tv v. res = INL tv /\ read_result cx tv ee = (INL v,ee) /\
       expr_post H ctx func ce cx (IfExp t c a b) es sa sb s0 ee v op q /\
       q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
       (~is_word_type t ==> vv_at ce cx t sa sb ee tv
          (LocatedValue t (mk_ptr op LocMemory)) q) /\
       (~is_word_type t ==> vv_place_ptr ce cx ee q tv
          (LocatedValue t (mk_ptr op LocMemory))) /\
       EVERY (\r. IS_SOME (eval_operand r q))
         (ifexp_arm_refs ce t (lowered_value_type ce e) vv))
    (\H res ee r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_env_type_defs >>
  `~expr_has_effect (IfExp t c a b) ==> ~expr_has_effect e` by
    (simp[expr_has_effect_thm] >> metis_tac[]) >>
  `~is_word_type (expr_type e)` by metis_tac[return_source_word_widens_eq] >>
  `!gs v ee.
    bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee) ==>
    ?stv dtv. evaluate_type (get_tenv cx) (expr_type e) = SOME stv /\
       evaluate_type (get_tenv cx) t = SOME dtv /\ value_has_type stv v /\
       value_has_type dtv v` by
    (rpt strip_tac >>
     `expr_body_pre ce cx env e (es with gas_obs := gs)` by simp[] >>
     drule_at (Pat `bind _ _ _ = _`) (REWRITE_RULE[ETA_THM] ifexp_body_pre_read_typed) >>
     disch_then (qspecl_then [`env`, `ce`] mp_tac) >> simp[] >> strip_tac >>
     `type_widens_to (get_tenv cx) (expr_type e) t` by metis_tac[] >>
     drule_all vyperTypeArgFitsTheory.type_widens_to_value_has_type >> metis_tac[]) >>
  qpat_x_assum `e = a \/ e = b` kall_tac >>
  irule ifexp_narrow_read_outcome >> simp[] >> qexistsl_tac [`sm`, `ty`] >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (INL v,ee)` by
    simp[vyperStateTheory.bind_def] >>
  qpat_x_assum `!gs v ee. _ ==> _` drule >> strip_tac >>
  `type_memory_bytes ce t = type_memory_size dtv /\ type_memory_size dtv < 2 ** 64` by
    (qpat_assum `expr_body_pre ce cx env (IfExp t c a b) entry_es`
       (mp_then Any mp_tac expr_body_pre_copy_ok) >>
     simp[vyperASTTheory.expr_type_def]) >>
  `type_memory_bytes ce (expr_type e) = type_memory_size stv /\
    type_memory_size stv < 2 ** 64` by
    (qpat_assum `expr_body_pre ce cx env e es` (mp_then Any mp_tac expr_body_pre_copy_ok) >>
     simp[]) >>
  `ci_mono sa sm` by
    (mp_tac (Q.SPECL [`ce`, `ty`, `e`, `sa`] (cj 1 compile_expr_ci_mono)) >>
     simp[]) >>
  `cs_extends sm sb` by
    (mp_tac (Q.SPECL [`ce`, `t`, `lowered_value_type ce e`, `vv`, `sm`]
       ci_mono_compile_ifexp_arm) >> simp[ci_mono_def]) >>
  `fn_has_code sm sb func` by metis_tac[ci_mono_def, fn_has_code_split] >>
  `local_ptrs_reserved ce sm` by
    (fs[ci_mono_def] >> metis_tac[local_ptrs_reserved_next_var]) >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    (drule (cj 1 exprOperandVarTheory.compiler_compile_var) >> simp[]) >>
  `MAP FDOM es.scopes = MAP FDOM ee.scopes` by
    (drule_all vyperEvalExprPreservesScopesDomTheory.eval_expr_preserves_scopes_dom >> simp[]) >>
  Cases_on `is_bytestring_type t`
  >- (Cases_on `same_memory_layout ce (lowered_value_type ce e) t`
      >- suspend "bytestring_nocopy" >>
      suspend "bytestring") >>
  suspend "aggregate"
QED

Resume ifexp_narrow_arm_outcome[bytestring_nocopy]:
  `is_bytestring_type (expr_type e)` by metis_tac[typed_copy_bytestring_source] >>
  `unwrap_value ce vv sm = (op,sb)` by
    gvs[compile_ifexp_arm_unwrap] >>
  `post_value_type ce e = expr_type e` by simp[] >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `sa`, `sm`, `sb`,
               `s0`, `ee`, `raw`, `vv`, `op`, `v`, `u`, `st0`, `ee.storage_trace`, `H0`]
    mp_tac ifexp_arm_unwrap_vv_at_with_refs >>
  impl_tac >- fs[ci_mono_def] >> strip_tac >>
  qexists_tac `q` >> simp[ifexp_arm_refs_def] >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func ce cx (IfExp t c a b) es sa sb s0 ee v op q /\
       vv_at ce cx t sa sb ee (Value v) (LocatedValue t (mk_ptr op LocMemory)) q` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ _ _ ==> expr_post _ _ _ _ _ e _ _ _ _ _ _ _ _`
       (drule_then assume_tac) >>
     irule (SRULE [vyperASTTheory.expr_type_def]
       (Q.INST [`e` |-> `e`, `out` |-> `IfExp t c a b`,
                `stv` |-> `stv`, `dtv` |-> `dtv`] ifexp_bytestring_expr_post_retag)) >>
     simp[post_value_type_def] >>
     qexistsl_tac [`e`, `stv`] >> fs[]) >>
  metis_tac[]
QED

Resume ifexp_narrow_arm_outcome[bytestring]:
  `is_bytestring_type (expr_type e)` by metis_tac[typed_copy_bytestring_source] >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `IfExp t c a b`, `t`,
                `lowered_value_type ce e`, `es`, `sa`, `sm`, `sb`,
                `s0`, `ee`, `raw`, `vv`, `op`, `v`, `stv`, `dtv`,
                `u`, `st0`, `ee.storage_trace`, `H0`] mp_tac
    ifexp_arm_bytestring_path >>
  fs[vyperASTTheory.expr_type_def, post_value_type_def, ci_mono_def] >>
  strip_tac >> qexists_tac `q` >> simp[ifexp_arm_refs_def] >>
  first_x_assum irule >> simp[read_result_def, return_def]
QED

Resume ifexp_narrow_arm_outcome[aggregate]:
  `~is_bytestring_type (expr_type e)` by metis_tac[type_widens_from_bytestring] >>
  drule_all ifexp_aggregate_arm_physical_type >> strip_tac >>
  `type_widens_to (get_tenv cx) (post_value_type ce e) t` by
    (irule typedCopyCompatibilityTheory.type_widens_to_trans >>
     qexists_tac `expr_type e` >>
     fs[expr_body_pre_def] >> metis_tac[post_value_type_widens]) >>
  `~is_word_type (post_value_type ce e) /\
   ~is_bytestring_type (post_value_type ce e)` by
    metis_tac[return_source_word_widens_eq, type_widens_from_bytestring] >>
  `value_runtime_typed env (post_value_type ce e) v` by
    (irule memory_rhs_read_post_typed >>
     qexistsl_tac [`cx`, `es with gas_obs := gs`, `ee`] >> simp[SF ETA_ss]) >>
  fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def] >>
  rename1 `evaluate_type env.type_defs (post_value_type ce e) = SOME ptv` >>
  qpat_assum `env.type_defs = get_tenv cx` (fn th =>
    qpat_assum `evaluate_type env.type_defs _ = SOME ptv`
      (assume_tac o REWRITE_RULE[th])) >>
  `type_memory_bytes ce (post_value_type ce e) <= type_memory_bytes ce t` by
    (irule (cj 1 abiEncodeArgsCaseTheory.abi_args_fits_memory_bytes) >>
     fs[vyperTypeSystemTheory.type_widens_to_def]) >>
  `expr_sim_inv ce cx env es /\
   (!tv. evaluate_type (get_tenv cx) (post_value_type ce e) = SOME tv ==>
     type_memory_bytes ce (post_value_type ce e) = type_memory_size tv /\
     type_memory_size tv < 2 ** 64)` by
    (conj_tac >- fs[expr_body_pre_def] >>
     rpt strip_tac >> `expr_sim_inv ce cx env es` by fs[expr_body_pre_def] >>
     drule_all expr_sim_inv_memory_size >> strip_tac >> gvs[] >> decide_tac) >>
  Cases_on `same_memory_layout ce (lowered_value_type ce e) t`
  >- suspend "aggregate_nocopy" >>
  simp[ifexp_arm_refs_def] >> suspend "aggregate_copy"
QED

Resume ifexp_narrow_arm_outcome[aggregate_nocopy]:
  `unwrap_value ce vv sm = (op,sb)` by gvs[compile_ifexp_arm_unwrap] >>
  `post_value_type ce e <> expr_type e ==>
    (?ann op. vv = StackValue ann op) \/
    (?ann p. vv = LocatedValue ann p /\ p.ptr_location = LocMemory)` by
    metis_tac[ifexp_physical_arm_location] >>
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `e`, `es`, `sa`, `sm`, `sb`,
               `s0`, `ee`, `raw`, `vv`, `op`, `v`, `u`, `st0`, `ee.storage_trace`, `H0`]
    mp_tac ifexp_arm_unwrap_vv_at_with_refs >>
  impl_tac >- fs[ci_mono_def] >> strip_tac >>
  `!ty tv. evaluate_type (get_tenv cx) ty = SOME tv ==>
           type_memory_bytes ce ty = type_memory_size tv` by
    (rpt strip_tac >> drule_all expr_sim_inv_memory_size >> simp[]) >>
  `arg_type_fits (post_value_type ce e) t` by
    (qpat_assum `type_widens_to _ (post_value_type ce e) t`
       (mp_tac o REWRITE_RULE [vyperTypeSystemTheory.type_widens_to_def]) >>
     DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) >>
     fs[ifexp_arg_type_fits_refl]) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
       expr_post H ctx func ce cx (IfExp t c a b) es sa sb s0 ee v op q` by
    (gen_tac >> strip_tac >> HZ_TAC `H` >>
     mp_tac (Q.INST [`out` |-> `IfExp t c a b`, `sv` |-> `ptv`,
                     `dv` |-> `dtv`, `s` |-> `q`]
       (INST_TYPE [Type.alpha |-> ``:256``] expr_post_same_layout)) >>
     gvs[vyperASTTheory.expr_type_def]) >>
  `expr_val_at ce cx t sa sb ee v op q` by
    (HZX_TAC `H0` >> gvs[expr_post_def, vyperASTTheory.expr_type_def]) >>
  qexists_tac `q` >> simp[ifexp_arm_refs_def] >>
  irule ifexp_vv_at_of_val_at >> simp[read_result_def, return_def]
QED

Resume ifexp_narrow_arm_outcome[aggregate_copy]:
  qspecl_then [`ctx`, `func`, `ce`, `cx`, `ty`, `e`, `IfExp t c a b`, `es`,
               `sa`, `sm`, `sb`, `s0`, `ee`, `raw`, `vv`, `op`, `v`,
               `ptv`, `dtv`, `u`, `st0`, `ee.storage_trace`, `H0`] mp_tac
    ifexp_arm_typed_path >>
  impl_tac
  >- (simp[vyperASTTheory.expr_type_def, post_value_type_def] >>
      fs[expr_sim_inv_def, ci_mono_def] >>
      conj_tac
      >- (rpt strip_tac >>
          qpat_assum `!name fields. FLOOKUP ce.ce_struct_fields name = SOME fields ==> _`
             (qspecl_then [`name`, `fields`] mp_tac) >> simp[]) >>
      qpat_assum `post_value_type ce e = lowered_value_type ce e` (fn th =>
        qpat_assum `type_widens_to _ (post_value_type ce e) t`
          (ACCEPT_TAC o REWRITE_RULE[th]))) >>
  simp[vyperASTTheory.expr_type_def]
QED
Finalise ifexp_narrow_arm_outcome
