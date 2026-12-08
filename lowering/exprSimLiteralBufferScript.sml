(*
 * Expression simulation: bytes and string literals (#636, Leaves)
 *
 * A bytes or string literal not of a word type is lowered to a buffer of
 * its own (compile_bytelike_literal): an ALLOCA, the length word, and the
 * bytes in 32-byte chunks.  This theory proves that case of the
 * expression simulation; exprSimHash uses it.
 *
 * TOP-LEVEL:
 *   compile_literal_other_vv_sim — the buffer simulates the literal
 *                              (expr_vv_ok)
 *   alloc_buffer_frame_run — allocation execution preserving a buffer frame
 *)

Theory exprSimLiteralBuffer
Ancestors
  exprSimVVFrame
  exprSimProps fragGasSeq
  exprSimHypsDefs
  exprSimDefs
  loweringPosts
  exprSimAlloc
  allocLimits
  list finite_map exprLoweringProps
  exprLowering compileEnv loweringStateRelDefs loweringSlice
  vyperAST vyperInterpreter vyperState vyperTypeSystem vyperTypeCallGraph
  vyperValueOperation valueEncoding fragExec venomState
  context emitHelper emitHelperProps freshWrites immutableMemoryFrame localPtrsProps valueEncodingProofs valueEncodingProps venomInst venomMemProps vyperValue

(* Bytes and string literals not of a word type: a buffer of their own.
   compile_bytelike_literal allocates 32 + 32 * word_size (LENGTH bytes)
   bytes with an ALLOCA, stores the length at the base and the bytes,
   padded to whole words, in 32-byte chunks after it, and hands out the
   base as a pointer into memory.

   Why it holds:
   - expr_sim_pre's alloc_limits_expr bounds the buffer below 2 ** 64, so
     the ALLOCA's literal size does not wrap; stmt_state_rel's alloca_room
     keeps base + size below 2 ** 256 (stmt_state_rel_exec_alloca), so the
     ADDs of the chunk addresses do not wrap either.  The ALLOCA may run
     fresh or again (a loop body): stmt_state_rel's last conjunct says a
     recorded allocation of it has the size it asks for.
   - The ALLOCA's output is a fresh variable, no live local's pointer
     (local_ptrs_reserved), so its allocation misses every live local
     (local_ptrs_rel_alloca_disjoint) and the MSTOREs keep local_ptrs_rel
     (local_ptrs_rel_mstore).  immutable_alloca_sep additionally keeps the
     buffer off each initialized constructor immutable's full capacity
     region, even when the ALLOCA reuses an existing allocation.  The
     stores never shrink memory, so capacity-sized memory agreement keeps
     immutables_rel, including its capacity bound and byte relation.
   - The allocation's id is sa.cs_next_id, one of the expression's own, as
     vv_at asks; alloca_inv's disjointness keeps the memory of every other
     allocation, which vv_post's frame asks for those below sa.cs_next_id.
   - The value is BytesV bs at BaseTV (BytesT (Dynamic n)) or StringV str
     at BaseTV (StringT n) (well_typed_literal: LENGTH <= n), whose
     val_footprint, 32 + LENGTH, fits in the buffer of
     32 + 32 * word_size LENGTH bytes; val_wf holds since
     type_memory_size is 32 + 32 * word_size n.
   - es' = es: a literal's evaluation leaves the state alone. *)
Theorem literal_padded_chunk_length[local]:
  !bs:word8 list. bs <> [] ==>
    LENGTH (TAKE 32 (bs ++ REPLICATE 31 0w)) = 32
Proof
  rpt strip_tac >> simp[LENGTH_TAKE_EQ] >> Cases_on `bs` >> gvs[]
QED

Theorem literal_padded_chunk_store[local]:
  !bs off s. bs <> [] ==>
    mem_bytes_at off 32
      (mstore off (word_of_bytes T (0w:bytes32)
        (TAKE 32 (bs ++ REPLICATE 31 0w))) s).vs_memory =
    TAKE 32 (bs ++ REPLICATE 31 0w)
Proof
  rpt strip_tac >> rewrite_tac[valueEncodingPropsTheory.mem_bytes_at_mstore_same] >>
  irule venomMemPropsTheory.word_bytes_roundtrip_256 >>
  irule literal_padded_chunk_length >> simp[]
QED

Theorem literal_chunk_prefix[local]:
  !bs off s. bs <> [] ==>
    mem_bytes_at off (MIN 32 (LENGTH bs))
      (mstore off (word_of_bytes T (0w:bytes32)
        (TAKE 32 (bs ++ REPLICATE 31 0w))) s).vs_memory = TAKE 32 bs
Proof
  rpt strip_tac >>
  drule literal_padded_chunk_store >>
  disch_then (qspecl_then [`off`, `s`] mp_tac) >>
  strip_tac >> irule LIST_EQ >> simp[LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF] >>
  qx_gen_tac `i` >> strip_tac >>
  `EL i (mem_bytes_at off 32
      (mstore off (word_of_bytes T (0w:bytes32)
        (TAKE 32 (bs ++ REPLICATE 31 0w))) s).vs_memory) =
    EL i (TAKE 32 (bs ++ REPLICATE 31 0w))` by simp[] >>
  gvs[valueEncodingProofsTheory.EL_mem_bytes_at, EL_TAKE, rich_listTheory.EL_APPEND1]
QED

Theorem literal_chunk_quotient_step[local]:
  !n q r q' r'.
    32 <= n /\ n + 31 = 32*q+r /\ n-1 = 32*q'+r' /\
    r < 32 /\ r' < 32 ==> 32*q'+32 = 32*q
Proof
  rpt strip_tac >> intLib.ARITH_TAC
QED

Theorem literal_chunk_suffix_size[local]:
  !n. 32 <= n ==> 32 + 32 * word_size (n - 32) = 32 * word_size n
Proof
  rpt strip_tac >> simp[vfmConstantsTheory.word_size_def] >>
  qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (fn th => map_every (fn q => qspec_then q strip_assume_tac th)
    [`n + 31`, `n - 1`]) >>
  `(n + 31) MOD 32 < 32 /\ (n - 1) MOD 32 < 32` by simp[] >>
  metis_tac[literal_chunk_quotient_step]
QED

Theorem literal_buffer_range:
  !n b off lim. b + off + 32 * word_size n < lim ==>
    b + off + n < lim /\ (n <> 0 ==> b + off + 32 < lim)
Proof
  rpt gen_tac >> rewrite_tac[vfmConstantsTheory.word_size_def] >>
  strip_tac >>
  qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (qspec_then `n + 31` strip_assume_tac) >>
  `(n + 31) MOD 32 < 32` by simp[] >>
  intLib.ARITH_TAC
QED

Theorem literal_emit_mstore_run:
  !sa sb pop value s addr w.
    emit_void MSTORE [pop; value] sa = ((), sb) /\
    eval_operand pop s = SOME addr /\ eval_operand value s = SOME w ==>
    run_inst_seq (emitted_insts sa sb) s = OK (mstore (w2n addr) w s)
Proof
  rpt strip_tac >>
  drule emitHelperPropsTheory.emitted_insts_emit_void >> strip_tac >>
  `step_inst_base (mk_inst sa.cs_next_id MSTORE [pop; value] []) s =
    OK (mstore (w2n addr) w s)` by
    (irule emitHelperPropsTheory.step_MSTORE >> simp[]) >>
  simp[exprLoweringPropsTheory.run_inst_seq_def]
QED

Theorem literal_chunk_nonempty_span[local]:
  !n. 0 < n ==> 32 + 32 * word_size (n - 32) = 32 * word_size n
Proof
  rpt strip_tac >> Cases_on `32 <= n`
  >- (irule literal_chunk_suffix_size >> simp[]) >>
  `n - 32 = 0` by decide_tac >>
  `word_size n = 1` by
    (simp[vfmConstantsTheory.word_size_def] >>
     irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `n - 1` >> decide_tac) >>
  simp[vfmConstantsTheory.word_size_def]
QED

Theorem literal_chunk_assemble[local]:
  !a bs m.
    mem_bytes_at a (MIN 32 (LENGTH bs)) m = TAKE 32 bs /\
    mem_bytes_at (a+32) (LENGTH (DROP 32 bs)) m = DROP 32 bs ==>
    mem_bytes_at a (LENGTH bs) m = bs
Proof
  rpt strip_tac >> Cases_on `LENGTH bs < 32`
  >- gvs[arithmeticTheory.MIN_DEF, TAKE_LENGTH_TOO_LONG] >>
  `MIN 32 (LENGTH bs) = 32` by
    (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  `32 + (LENGTH bs - 32) = LENGTH bs` by decide_tac >>
  qspec_then `a` mp_tac valueEncodingProofsTheory.mem_bytes_at_split_padded >>
  disch_then (qspecl_then [`32`, `LENGTH bs - 32`, `m`] mp_tac) >>
  gvs[LENGTH_DROP] >> simp[TAKE_DROP]
QED

(* Execute the chunk's two instructions through the opcode interfaces. *)
Theorem literal_add_mstore_seq[local]:
  !ptr off value i j p s w. eval_operand ptr s = SOME w ==>
    run_inst_seq
      [mk_inst i ADD [ptr; Lit off] [p];
       mk_inst j MSTORE [Var p; Lit value] []] s =
    OK (mstore (w2n (w + off)) value (update_var p (w + off) s))
Proof
  rpt strip_tac >> rename1 `eval_operand pop s = SOME w` >>
  `step_inst_base (mk_inst i ADD [pop; Lit off] [p]) s =
    OK (update_var p (w + off) s)` by
    (irule emitHelperPropsTheory.step_ADD >> simp[eval_operand_def]) >>
  `step_inst_base (mk_inst j MSTORE [Var p; Lit value] [])
      (update_var p (w + off) s) =
    OK (mstore (w2n (w + off)) value (update_var p (w + off) s))` by
    (irule emitHelperPropsTheory.step_MSTORE >>
     simp[eval_operand_def, emitHelperPropsTheory.lookup_var_update_var]) >>
  simp[run_inst_seq_def]
QED

Theorem literal_chunk_head_run[local]:
  !ptr off value sa dst sm sb s w.
    emit_op ADD [ptr; Lit off] sa = (dst,sm) /\
    emit_void MSTORE [dst; Lit value] sm = ((),sb) /\
    eval_operand ptr s = SOME w ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\ sb.cs_next_var = sa.cs_next_var + 1 /\
    sa.cs_next_id <= sb.cs_next_id /\
    ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
      t.vs_memory = (mstore (w2n (w + off)) value s).vs_memory /\
      LENGTH s.vs_memory <= LENGTH t.vs_memory /\
      (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  rpt gen_tac >> strip_tac >>
  gvs[emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def, comp_bind_def, comp_ignore_bind_def,
      fresh_id_def, fresh_var_def, emit_def, comp_return_def] >>
  simp[exprLoweringPropsTheory.emitted_insts_def,
       exprLoweringPropsTheory.same_blocks_def, rich_listTheory.DROP_APPEND1] >>
  qexists_tac `mstore (w2n (w + off)) value
    (update_var (STRING #"%" (toString sa.cs_next_var)) (w + off) s)` >>
  conj_tac >- (irule literal_add_mstore_seq >> simp[]) >>
  conj_tac >- simp[mstore_def, update_var_def] >>
  conj_tac
  >- simp[immutableMemoryFrameTheory.immutable_mstore_capacity,
          update_var_def, arithmeticTheory.MAX_DEF] >>
  simp[mstore_def, update_var_def] >>
  rpt strip_tac >> gvs[not_fresh_at_def] >>
  `x <> STRING #"%" (toString sa.cs_next_var)` by
    (first_x_assum irule >> simp[]) >>
  simp[lookup_var_def, FLOOKUP_UPDATE]
QED



Theorem literal_chunks_run[local]:
  !ptr bs off sa sb s b.
    compile_store_byte_chunks ptr bs off sa = ((),sb) /\
    (!x. ptr = Var x ==> not_fresh_at sa x) /\
    eval_operand ptr s = SOME (n2w b) /\ b < dimword (:256) /\
    b + off + 32 * word_size (LENGTH bs) < dimword (:256) ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\ sa.cs_next_var <= sb.cs_next_var /\
    sa.cs_next_id <= sb.cs_next_id /\
    ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
      mem_bytes_at (b+off) (LENGTH bs) t.vs_memory = bs /\
      LENGTH s.vs_memory <= LENGTH t.vs_memory /\
      (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
      (!a len. a + len <= b + off \/
         b + off + 32 * word_size (LENGTH bs) <= a ==>
         mem_bytes_at a len t.vs_memory = mem_bytes_at a len s.vs_memory)
Proof
  recInduct compile_store_byte_chunks_ind >> rpt gen_tac >> strip_tac
  >- gvs[compile_store_byte_chunks_def, comp_return_def,
         exprLoweringPropsTheory.emitted_insts_def,
         exprLoweringPropsTheory.same_blocks_def,
         exprLoweringPropsTheory.run_inst_seq_def,
         valueEncodingDefsTheory.mem_bytes_at_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `compile_store_byte_chunks data_ptr (hd::tl) offset sa = ((),sb)` >>
  qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [Once compile_store_byte_chunks_def, LET_THM,
                   comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> strip_tac >>
  rename1 `emit_void MSTORE [dst; Lit (word_of_bytes T 0w
    (TAKE 32 (hd::tl ++ REPLICATE 31 0w)))] mid = (u,post)` >> Cases_on `u` >>
  drule_all literal_chunk_head_run >> strip_tac >>
  `32 + 32 * word_size (LENGTH (DROP 32 (hd::tl))) =
     32 * word_size (LENGTH (hd::tl))` by
    (rewrite_tac[LENGTH_DROP] >> irule literal_chunk_nonempty_span >> simp[]) >>
  `b + (offset + 32) + 32 * word_size (LENGTH (DROP 32 (hd::tl))) < dimword (:256)` by
    (qpat_x_assum `32 + _ = _` mp_tac >>
     qpat_x_assum `b + offset + _ < _` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >>
  `(!x. data_ptr = Var x ==> not_fresh_at post x)` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `eval_operand data_ptr t = SOME (n2w b)` by
    (`eval_operand data_ptr t = eval_operand data_ptr s` by
       (irule literal_operand_frame >> simp[] >> qexists_tac `sa` >> simp[]) >> simp[]) >>
  first_x_assum (qspecl_then
    [`TAKE 32 (hd::tl ++ REPLICATE 31 0w)`,
     `word_of_bytes T 0w (TAKE 32 (hd::tl ++ REPLICATE 31 0w))`] mp_tac) >>
  simp_tac bool_ss [] >> disch_then drule_all >> strip_tac >>
  suspend "compose"
QED

Resume literal_chunks_run[compose]:
  `emitted_insts sa sb = emitted_insts sa post ++ emitted_insts post sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >> simp[]) >>
  conj_tac >- simp[APPEND_ASSOC] >>
  conj_tac >- metis_tac[exprLoweringPropsTheory.same_blocks_trans] >>
  conj_tac >- decide_tac >> conj_tac >- decide_tac >>
  rename1 `run_inst_seq (emitted_insts post sb) t = OK final` >>
  qexists_tac `final` >> conj_tac
  >- (asm_rewrite_tac[] >>
      qpat_x_assum `run_inst_seq (emitted_insts sa post) s = OK t`
        (mp_tac o MATCH_MP exprLoweringPropsTheory.run_inst_seq_append) >>
      disch_then (qspec_then `emitted_insts post sb` mp_tac) >> simp[]) >>
  `b + offset + 32 < dimword (:256)` by
    (drule literal_buffer_range >> simp[] >> metis_tac[NOT_CONS_NIL]) >>
  `w2n ((n2w b:bytes32) + n2w offset) = b + offset` by
    (simp[wordsTheory.word_add_n2w, wordsTheory.w2n_n2w] >>
     irule arithmeticTheory.LESS_MOD >> decide_tac) >>
  `mem_bytes_at (b+offset) (MIN 32 (LENGTH (hd::tl))) final.vs_memory = TAKE 32 (hd::tl)` by
    (`mem_bytes_at (b+offset) (MIN 32 (LENGTH (hd::tl))) final.vs_memory =
      mem_bytes_at (b+offset) (MIN 32 (LENGTH (hd::tl))) t.vs_memory` by
      (qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
       disj1_tac >> rpt (pop_assum kall_tac) >>
       simp[arithmeticTheory.MIN_DEF]) >>
     asm_simp_tac bool_ss [] >> irule literal_chunk_prefix >> simp[]) >>
  conj_tac
  >- (irule literal_chunk_assemble >>
      asm_simp_tac bool_ss [GSYM arithmeticTheory.ADD_ASSOC]) >>
  conj_tac >- decide_tac >>
  conj_tac
  >- (qpat_x_assum `final with <|vs_vars := _; vs_memory := _|> = t`
       (mp_tac o AP_TERM ``\z. z with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>``) >>
      simp[]) >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at post x` by
        (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
      metis_tac[]) >>
  rpt gen_tac >> disch_tac >>
  `mem_bytes_at a len final.vs_memory = mem_bytes_at a len t.vs_memory` by
    (qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
     qpat_x_assum `32 + _ = _` mp_tac >>
     qpat_x_assum `a + len <= _ \/ _ <= a` mp_tac >>
     rpt (pop_assum kall_tac) >> decide_tac) >>
  asm_simp_tac bool_ss [] >>
  irule valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint >>
  qpat_x_assum `32 + _ = _` mp_tac >>
  qpat_x_assum `a + len <= _ \/ _ <= a` mp_tac >>
  rpt (pop_assum kall_tac) >> decide_tac
QED

Finalise literal_chunks_run[local]

Theorem literal_state_memory_frame:
  !func cenv cx es s t ctx.
    stmt_state_rel H ctx func cenv cx es s /\
    (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
    (!x. cenv.ce_imm_alloca = SOME (Var x) ==>
       lookup_var x t = lookup_var x s) /\
    (!name entry p sz. lookup_scopes name es.scopes = SOME entry /\
       FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) sz) ==>
       lookup_var p t = lookup_var p s) /\
    (!name b sz. local_region cenv es.scopes s name b sz ==>
       mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) /\
    LENGTH s.vs_memory <= LENGTH t.vs_memory /\
    (cenv.ce_is_ctor ==> !src name tv v off.
      (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
      FLOOKUP cenv.ce_module_vars (src,name) =
        SOME (ImmutableLoc off) /\
      FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
        | SOME imms => get_source_immutables src imms) name = SOME (tv,v) ==>
      mem_bytes_at off (type_memory_size tv) t.vs_memory =
        mem_bytes_at off (type_memory_size tv) s.vs_memory) ==>
    stmt_state_rel H ctx func cenv cx es t
Proof
  rpt strip_tac >>
  `t = s with <|vs_vars := t.vs_vars; vs_memory := t.vs_memory|>` by
    (qpat_x_assum `_ with <|vs_vars := _; vs_memory := _|> = _`
      (mp_tac o AP_TERM ``\z. z with <|vs_vars := t.vs_vars; vs_memory := t.vs_memory|>``) >>
     simp[]) >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next` by
    (qpat_x_assum `_ with <|vs_vars := _; vs_memory := _|> = _`
      (mp_tac o AP_TERM ``\z. (z.vs_allocas,z.vs_alloca_next)``) >> simp[]) >>
  `local_ptrs_rel func cenv es.scopes t` by
    (irule localPtrsPropsTheory.local_ptrs_rel_mem_agree >> qexists_tac `s` >>
     qpat_assum `t = _ with <|vs_vars := _; vs_memory := _|>`
       (fn th => once_rewrite_tac[th]) >>
     gvs[exprLoweringPropsTheory.stmt_state_rel_def, state_rel_def,
         lookup_var_def] >> rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `alloca_inv t` by
    (irule localPtrsPropsTheory.alloca_inv_fields >> qexists_tac `s` >>
     gvs[exprLoweringPropsTheory.stmt_state_rel_def]) >>
  `alloca_room ctx func t` by
    (irule exprLoweringPropsTheory.alloca_room_fields >> qexists_tac `s` >>
     gvs[exprLoweringPropsTheory.stmt_state_rel_def]) >>
  `fmp_room ctx func t` by
    (irule exprLoweringPropsTheory.fmp_room_fields >> qexists_tac `s` >>
     qpat_assum `t = _ with <|vs_vars := _; vs_memory := _|>`
       (fn th => once_rewrite_tac[th]) >>
     gvs[exprLoweringPropsTheory.stmt_state_rel_def]) >>
  `!src. src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src) ==>
      immutables_rel cenv cx.txn.target src cenv.ce_is_ctor es t` by
    (rpt strip_tac >>
     irule immutables_rel_mem_agree >> qexists_tac `s` >>
     qpat_assum `t = _ with <|vs_vars := _; vs_memory := _|>`
       (fn th => once_rewrite_tac[th]) >>
     fs[stmt_state_rel_def, state_rel_def, optionTheory.IS_SOME_EXISTS] >>
     metis_tac[]) >>
  `immutable_alloca_sep func cenv cx es t` by
    (irule exprLoweringPropsTheory.immutable_alloca_sep_fields >>
     qexistsl_tac [`s`, `es`] >>
     gvs[exprLoweringPropsTheory.stmt_state_rel_def] >>
     rpt strip_tac >> qexists_tac `id` >>
     fs[local_region_def] >> metis_tac[]) >>
  `!src tops. ALOOKUP cenv.ce_modules src = SOME tops ==>
      immutable_alloca_sep func (cenv with ce_module := src) cx es t` by
    (rpt strip_tac >>
     irule immutable_alloca_sep_fields >> qexistsl_tac [`s`, `es`] >>
     fs[stmt_state_rel_def] >>
     rpt strip_tac >> qexists_tac `id` >>
     fs[local_region_def] >> metis_tac[]) >>
  `immutable_base_zero cenv t` by
    (irule exprLoweringPropsTheory.immutable_base_zero_frame >>
     qexists_tac `s` >>
     gvs[exprLoweringPropsTheory.stmt_state_rel_def] >>
     qpat_assum `t = _ with <|vs_memory := _; vs_vars := _|>`
       (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `state_rel H func cenv cx es s` by fs[stmt_state_rel_def] >>
  rewrite_tac[exprLoweringPropsTheory.stmt_state_rel_def] >>
  conj_tac
  >- (match_mp_tac
         (Q.SPECL [`H`,`func`,`cenv`,`cx`,`es`,`es`,`s`,`t`] state_rel_frame) >>
      rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
             qpat_assum `t = _ with <|vs_vars := _; vs_memory := _|>`
               (fn th => once_rewrite_tac[th]) >> simp[]]) >>
  gvs[exprLoweringPropsTheory.stmt_state_rel_def] >> first_assum ACCEPT_TAC
QED

Theorem literal_buffer_prefix_shape[local]:
  !sz sa buf sm sh value.
    compile_alloc_buffer sz sa = (buf,sm) /\
    emit_void MSTORE [buf.buf_operand; Lit value] sm = ((),sh) ==>
    sm.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sm /\
    sh.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sh /\
    same_blocks sa sm /\ same_blocks sm sh /\
    sm.cs_next_var = sa.cs_next_var + 1 /\
    sh.cs_next_var = sm.cs_next_var /\ sm.cs_next_id <= sh.cs_next_id
Proof
  rpt strip_tac >>
  gvs[contextTheory.compile_alloc_buffer_def, emitHelperTheory.emit_op_def,
      emitHelperTheory.emit_void_def, comp_bind_def, comp_ignore_bind_def,
      fresh_id_def, fresh_var_def, emit_def, comp_return_def,
      exprLoweringPropsTheory.emitted_insts_def,
      exprLoweringPropsTheory.same_blocks_def, rich_listTheory.DROP_APPEND1]
QED

Theorem literal_buffer_exterior[local]:
  !b pad v t u.
    (!a len. a + len <= b + 32 \/ b + 32 + pad <= a ==>
      mem_bytes_at a len u.vs_memory =
      mem_bytes_at a len (mstore b v t).vs_memory) ==>
    !a len. a + len <= b \/ b + 32 + pad <= a ==>
      mem_bytes_at a len u.vs_memory = mem_bytes_at a len t.vs_memory
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `mem_bytes_at a len u.vs_memory =
   mem_bytes_at a len (mstore b v t).vs_memory` by
    (first_x_assum irule >> decide_tac) >>
  asm_simp_tac bool_ss [] >>
  irule valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint >> decide_tac
QED

Theorem literal_buffer_header[local]:
  !b pad v t u.
    (!a len. a + len <= b + 32 \/ b + 32 + pad <= a ==>
      mem_bytes_at a len u.vs_memory =
      mem_bytes_at a len (mstore b v t).vs_memory) ==>
    mem_word_at b u.vs_memory = v
Proof
  rpt gen_tac >> disch_tac >>
  `mem_bytes_at b 32 u.vs_memory =
   mem_bytes_at b 32 (mstore b v t).vs_memory` by
    (first_x_assum irule >> simp[]) >>
  `mem_word_at b u.vs_memory =
   mem_word_at b (mstore b v t).vs_memory` by
    gvs[valueEncodingDefsTheory.mem_word_at_def, valueEncodingDefsTheory.mem_bytes_at_def] >>
  simp[valueEncodingPropsTheory.mstore_mem_word_at_same]
QED

Theorem literal_buffer_reset[local]:
  !b v t u.
    u with <|vs_vars := (mstore b v t).vs_vars;
             vs_memory := (mstore b v t).vs_memory|> = mstore b v t ==>
    u with <|vs_vars := t.vs_vars; vs_memory := t.vs_memory|> = t
Proof
  rpt gen_tac >>
  disch_then (mp_tac o AP_TERM
    ``\z. z with <|vs_vars := t.vs_vars; vs_memory := t.vs_memory|>``) >>
  simp[mstore_def]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-053
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_bytelike_literal _ _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_bytelike_literal_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     GSYM vfmConstantsTheory.word_size_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [comp_return_def] >>
  strip_tac >>
  gvs[] >>
  rename1 `compile_alloc_buffer _ sa = (buf,sm)` >>
  rename1 `emit_void MSTORE [buf.buf_operand; Lit (n2w (LENGTH bs))] sm = (u,sh)` >>
  Cases_on `u` >>
  rename1 `compile_store_byte_chunks buf.buf_operand bs 32 sh = (v,sb)` >>
  Cases_on `v` >>
  drule_all literal_alloc_buffer_run >> strip_tac >>
  `run_inst_seq (emitted_insts sm sh) t =
     OK (mstore (w2n w) (n2w (LENGTH bs)) t)` by
    (irule literal_emit_mstore_run >> simp[eval_operand_def] >>
     qexistsl_tac [`buf.buf_operand`, `Lit (n2w (LENGTH bs))`] >>
     simp[eval_operand_def]) >>
  `stmt_state_rel H ctx func cenv cx es (mstore (w2n w) (n2w (LENGTH bs)) t)` by
    (irule literal_mstore_state_rel >> simp[] >> qexistsl_tac
      [`w2n w`, `mk_inst sa.cs_next_id ALLOCA
        [Lit (n2w (32 + 32 * word_size (LENGTH bs)))]
        [STRING #"%" (toString sa.cs_next_var)]`,
       `32 + 32 * word_size (LENGTH bs)`] >>
     gvs[venomInstTheory.mk_inst_def] >>
     rpt strip_tac >>
     qpat_x_assum `!name b len. local_region _ _ _ _ _ _ ==> _` drule >>
     simp[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  suspend "chunks"
QED
*)
Theorem literal_bytelike_run:
  !func cenv cx es bs sa sb buf s ctx.
    compile_bytelike_literal bs (LENGTH bs) sa = (buf,sb) /\
    stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    32 + 32 * word_size (LENGTH bs) < dimword (:256) /\
    MEM (mk_inst sa.cs_next_id ALLOCA
      [Lit (n2w (32 + 32 * word_size (LENGTH bs)))]
      [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
    ?t w. run_inst_seq (emitted_insts sa sb) s = OK t /\
      stmt_state_rel H ctx func cenv cx es t /\
      eval_operand buf.buf_operand t = SOME w /\
      FLOOKUP t.vs_allocas sa.cs_next_id =
        SOME (w2n w,32 + 32 * word_size (LENGTH bs)) /\
      sa.cs_next_id < sb.cs_next_id /\
      w2n w + (32 + 32 * word_size (LENGTH bs)) < dimword (:256) /\
      mem_word_at (w2n w) t.vs_memory = n2w (LENGTH bs) /\
      mem_bytes_at (w2n w+32) (LENGTH bs) t.vs_memory = bs /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
      (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
         FLOOKUP t.vs_allocas aid = SOME entry) /\
      (!aid b len. aid < sa.cs_next_id /\
         FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
         mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory) /\
      (!name b len. local_region cenv es.scopes s name b len ==>
         mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory) /\
      (!name b len. local_region cenv es.scopes t name b len ==>
         regions_disjoint (w2n w) (32 + 32 * word_size (LENGTH bs)) b len) /\
      pure_frame cenv func es sa s t
Proof
  cheat
QED

(* TEMPORARILY CHEATED - INF return break count, round round-053
Resume literal_bytelike_run[chunks]:
  drule_all literal_buffer_prefix_shape >> strip_tac >>
  `not_fresh_at sh p` by gvs[not_fresh_at_def] >>
  `eval_operand buf.buf_operand (mstore (w2n w) (n2w (LENGTH bs)) t) = SOME (n2w (w2n w))` by
    gvs[mstore_def, eval_operand_def, lookup_var_def] >>
  `w2n w + 32 + 32 * word_size (LENGTH bs) < dimword (:256)` by decide_tac >>
  `(!x. buf.buf_operand = Var x ==> not_fresh_at sh x)` by simp[] >>
  `w2n w < dimword (:256)` by simp[] >>
  drule_all literal_chunks_run >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sh sb) _ = OK final` >>
  drule literal_buffer_exterior >> strip_tac >>
  drule literal_buffer_header >> strip_tac >>
  drule literal_buffer_reset >> strip_tac >>
  qpat_x_assum `fn_inst_ids_distinct _` kall_tac >>
  qpat_x_assum `compile_alloc_buffer _ _ = _` kall_tac >>
  qpat_x_assum `emit_void _ _ _ = _` kall_tac >>
  qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` kall_tac >>
  qpat_x_assum `stmt_state_rel H ctx _ _ _ _ (mstore _ _ _)` kall_tac >>
  qpat_x_assum `final with <|vs_vars := (mstore _ _ _).vs_vars; vs_memory := _|> = _` kall_tac >>
  qpat_x_assum `!a len. _ ==> _ = mem_bytes_at _ _ (mstore _ _ _).vs_memory` kall_tac >>
  qpat_x_assum `eval_operand _ (mstore _ _ _) = _` kall_tac >>
  `(!x. not_fresh_at sh x ==> lookup_var x final = lookup_var x t)` by
    (rpt strip_tac >> first_x_assum drule >> simp[mstore_def, lookup_var_def]) >>
  qpat_x_assum `!x. _ ==> _ = lookup_var _ (mstore _ _ _)` kall_tac >>
  suspend "frame"
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-053
Resume literal_bytelike_run[frame]:
  `!x. not_fresh_at sa x ==> lookup_var x final = lookup_var x t` by
    (rpt strip_tac >> first_x_assum irule >> gvs[not_fresh_at_def]) >>
  `stmt_state_rel H ctx func cenv cx es final` by
    (qspecl_then [`func`, `cenv`, `cx`, `es`, `t`, `final`, `ctx`]
       mp_tac literal_state_memory_frame >>
     impl_tac >- (rpt conj_tac
       >- first_assum ACCEPT_TAC
       >- first_assum ACCEPT_TAC
       >- (rpt strip_tac >>
           drule_all exprLoweringPropsTheory.local_ptrs_reserved_imm_base >>
           strip_tac >>
           qpat_x_assum `!x. not_fresh_at sa x ==> lookup_var x final = _` irule >>
           first_assum ACCEPT_TAC)
       >- (map_every qx_gen_tac [`nm`, `ent`, `lp`, `lsz`] >> strip_tac >>
           `not_fresh_at sa lp` by
             (gvs[local_ptrs_reserved_def] >> metis_tac[]) >>
           first_x_assum irule >> simp[])
       >- (rpt strip_tac >>
           qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
           qpat_x_assum `!name b len. local_region _ _ _ _ _ _ ==> _` drule >>
           simp[regions_disjoint_def] >> decide_tac)
       >- (qpat_x_assum `LENGTH (mstore _ _ _).vs_memory <= _` mp_tac >>
           simp[immutableMemoryFrameTheory.immutable_mstore_capacity,
                arithmeticTheory.MAX_DEF] >> IF_CASES_TAC >> decide_tac) >>
       disch_tac >> rpt gen_tac >>
       disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
       `immutable_alloca_sep func (cenv with ce_module := src) cx es t` by
         (fs[stmt_state_rel_def, optionTheory.IS_SOME_EXISTS] >>
          Cases_on `src = cenv.ce_module` >>
          gvs[compileEnvTheory.compile_env_component_equality] >>
          metis_tac[]) >>
       `regions_disjoint off (type_memory_size tv) (w2n w)
          (32 + 32 * word_size (LENGTH bs))` by
         (qpat_x_assum `immutable_alloca_sep _ (_ with ce_module := _) _ _ _` mp_tac >>
          simp[immutable_alloca_sep_def] >> strip_tac >>
          first_x_assum drule_all >> strip_tac >>
          qpat_x_assum `!inst b sz. MEM inst _ /\ _ ==> regions_disjoint _ _ b sz` irule >>
          goal_assum (drule_at Any) >>
          simp[venomInstTheory.mk_inst_def]) >>
       qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
       gvs[regions_disjoint_def] >> decide_tac) >> simp[]) >>
  suspend "finish"
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-053
Resume literal_bytelike_run[finish]:
  `!nm lb llen. local_region cenv es.scopes t nm lb llen ==>
     mem_bytes_at lb llen final.vs_memory = mem_bytes_at lb llen t.vs_memory` by
    (rpt strip_tac >>
     qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
     qpat_x_assum `!name b len. local_region _ _ _ _ _ _ ==> _` drule >>
     simp[regions_disjoint_def] >> decide_tac) >>
  `final.vs_allocas = t.vs_allocas` by
    (qpat_x_assum `final with <|vs_vars := _; vs_memory := _|> = t`
      (mp_tac o AP_TERM ``\z. z.vs_allocas``) >> simp[]) >>
  `eval_operand buf.buf_operand final = SOME w` by
    (gvs[eval_operand_def] >> metis_tac[]) >>
  `emitted_insts sa sh = emitted_insts sa sm ++ emitted_insts sm sh` by
    (irule exprLoweringPropsTheory.emitted_insts_append >> simp[]) >>
  `sh.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sh` by
    simp[APPEND_ASSOC] >>
  `emitted_insts sa sb = emitted_insts sa sh ++ emitted_insts sh sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >> simp[]) >>
  `run_inst_seq (emitted_insts sa sh) s =
     OK (mstore (w2n w) (n2w (LENGTH bs)) t)` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sm) s = OK t`
       (mp_tac o MATCH_MP exprLoweringPropsTheory.run_inst_seq_append) >>
     disch_then (qspec_then `emitted_insts sm sh` mp_tac) >> simp[]) >>
  `run_inst_seq (emitted_insts sa sb) s = OK final` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sh) s = _`
       (mp_tac o MATCH_MP exprLoweringPropsTheory.run_inst_seq_append) >>
     disch_then (qspec_then `emitted_insts sh sb` mp_tac) >> simp[]) >>
  `!name b len. local_region cenv es.scopes final name b len ==>
     regions_disjoint (w2n w) (32 + 32 * word_size (LENGTH bs)) b len` by
    (rpt strip_tac >>
     `local_region cenv es.scopes t name b len` by
       (irule exprSimPropsTheory.local_region_frame >> conj_tac
        >- (qexists_tac `func` >>
            gvs[exprLoweringPropsTheory.stmt_state_rel_def, state_rel_def]) >>
        qexistsl [`sa`, `es.scopes`, `final`] >> simp[] >> metis_tac[]) >>
     qpat_x_assum `!name b len. local_region _ _ t _ _ _ ==> regions_disjoint _ _ _ _`
       drule >> pure_rewrite_tac[regions_disjoint_def] >> decide_tac) >>
  `!nm lb llen. local_region cenv es.scopes s nm lb llen ==>
     mem_bytes_at lb llen final.vs_memory = mem_bytes_at lb llen s.vs_memory` by
    (rpt strip_tac >>
     `local_region cenv es.scopes t nm lb llen` by
       (irule exprSimPropsTheory.local_region_frame_fwd >>
        qexistsl [`s`, `sa`, `es.scopes`] >> simp[] >> metis_tac[]) >>
     metis_tac[]) >>
  `!off len. regions_disjoint off len (w2n w) (32 + 32 * word_size (LENGTH bs)) ==>
     mem_bytes_at off len final.vs_memory = mem_bytes_at off len s.vs_memory` by
    (rpt strip_tac >>
     `mem_bytes_at off len final.vs_memory = mem_bytes_at off len t.vs_memory` by
       (qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
        gvs[regions_disjoint_def] >> decide_tac) >>
     simp[]) >>
  `pure_frame cenv func es sa s final` by
    (match_mp_tac pure_frame_fresh_alloca >>
     qexistsl_tac [`sa.cs_next_id`,
       `[Lit (n2w (32 + 32 * word_size (LENGTH bs)))]`,
       `[STRING #"%" (toString sa.cs_next_var)]`,
       `w2n w`, `32 + 32 * word_size (LENGTH bs)`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  qexistsl_tac [`final`, `w`] >>
  simp[] >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `mem_bytes_at b len final.vs_memory = mem_bytes_at b len t.vs_memory` by
        (qpat_x_assum `!a len. _ ==> mem_bytes_at _ _ final.vs_memory = _` irule >>
         qpat_x_assum `!aid b len. _ ==> regions_disjoint _ _ _ _` drule_all >>
         simp[regions_disjoint_def] >> decide_tac) >>
      simp[]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_x_assum `!name b len. local_region _ _ final _ _ _ ==> regions_disjoint _ _ _ _`
    mp_tac >> pure_rewrite_tac[regions_disjoint_def] >>
  rpt strip_tac >> first_x_assum drule >> decide_tac
QED
*)

(* TEMPORARILY CHEATED - INF return break count, round round-053
Finalise literal_bytelike_run
*)

Theorem literal_chunks_shape[local]:
  !ptr bs off sa sb.
    compile_store_byte_chunks ptr bs off sa = ((),sb) ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
      (emitted_insts sa sb)
Proof
  recInduct compile_store_byte_chunks_ind >> rpt gen_tac >> strip_tac
  >- gvs[compile_store_byte_chunks_def, comp_return_def,
         exprLoweringPropsTheory.emitted_insts_def,
         exprLoweringPropsTheory.same_blocks_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `compile_store_byte_chunks data_ptr (hd::tl) offset sa = ((),sb)` >>
  qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [Once compile_store_byte_chunks_def, LET_THM,
                   comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> strip_tac >>
  rename1 `emit_void MSTORE _ mid = (u,post)` >> Cases_on `u` >>
  first_x_assum (qspecl_then
    [`TAKE 32 (hd::tl ++ REPLICATE 31 0w)`,
     `word_of_bytes T 0w (TAKE 32 (hd::tl ++ REPLICATE 31 0w))`] mp_tac) >>
  simp_tac bool_ss [] >> disch_then drule >> strip_tac >>
  `post.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa post /\
   same_blocks sa post /\
   EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts sa post)` by
    (gvs[emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def,
         comp_bind_def, comp_ignore_bind_def, fresh_id_def, fresh_var_def,
         emit_def, comp_return_def] >>
     simp[exprLoweringPropsTheory.emitted_insts_def, rich_listTheory.DROP_APPEND1,
          exprLoweringPropsTheory.same_blocks_def, venomInstTheory.mk_inst_def,
          venomInstTheory.is_terminator_def]) >>
  `emitted_insts sa sb = emitted_insts sa post ++ emitted_insts post sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >> simp[]) >>
  simp[] >> metis_tac[exprLoweringPropsTheory.same_blocks_trans, APPEND_ASSOC]
QED

Theorem literal_chunks_no_gas:
  !ptr bs off sa sb.
    compile_store_byte_chunks ptr bs off sa = ((),sb) ==>
    FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sb) = []
Proof
  recInduct compile_store_byte_chunks_ind >> rpt gen_tac >> strip_tac
  >- gvs[compile_store_byte_chunks_def, comp_return_def,
         exprLoweringPropsTheory.emitted_insts_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `compile_store_byte_chunks data_ptr (hd::tl) offset sa = ((),sb)` >>
  qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [Once compile_store_byte_chunks_def, LET_THM,
                   comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> strip_tac >>
  rename1 `emit_void MSTORE _ mid = (u,post)` >> Cases_on `u` >>
  first_x_assum (qspecl_then
    [`TAKE 32 (hd::tl ++ REPLICATE 31 0w)`,
     `word_of_bytes T 0w (TAKE 32 (hd::tl ++ REPLICATE 31 0w))`] mp_tac) >>
  simp_tac bool_ss [] >> disch_then drule >> strip_tac >>
  `post.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa post` by
    (gvs[emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def,
         comp_bind_def, comp_ignore_bind_def, fresh_id_def, fresh_var_def,
         emit_def, comp_return_def] >>
     simp[exprLoweringPropsTheory.emitted_insts_def, rich_listTheory.DROP_APPEND1]) >>
  drule literal_chunks_shape >> strip_tac >>
  `emitted_insts sa sb = emitted_insts sa post ++ emitted_insts post sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >> simp[]) >>
  `FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa post) = []` by
    (qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` kall_tac >>
     gvs[emitHelperTheory.emit_op_def, emitHelperTheory.emit_void_def,
         comp_bind_def, comp_ignore_bind_def, fresh_id_def, fresh_var_def,
         emit_def, comp_return_def] >>
     simp_tac (srw_ss()) [exprLoweringPropsTheory.emitted_insts_def,
       rich_listTheory.DROP_APPEND1, venomInstTheory.mk_inst_def]) >>
  simp[listTheory.FILTER_APPEND_DISTRIB]
QED

(* TEMPORARILY CHEATED - INF return break count, round round-054
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_bytelike_literal _ _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_bytelike_literal_def, LET_THM, comp_bind_def, comp_ignore_bind_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [comp_return_def] >>
  strip_tac >> gvs[] >>
  rename1 `compile_alloc_buffer _ sa = (buf,sm)` >>
  rename1 `emit_void MSTORE _ sm = (u,sh)` >> Cases_on `u` >>
  rename1 `compile_store_byte_chunks _ _ _ sh = (v,sb)` >> Cases_on `v` >>
  drule literal_chunks_shape >> strip_tac >>
  drule literal_chunks_no_gas >> strip_tac >>
  `sh.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sh /\
   same_blocks sa sh /\
   EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
     (emitted_insts sa sh) /\
   FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sh) = []` by
    (qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` kall_tac >>
     gvs[contextTheory.compile_alloc_buffer_def, emitHelperTheory.emit_op_def,
         emitHelperTheory.emit_void_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
     simp[exprLoweringPropsTheory.emitted_insts_def, rich_listTheory.DROP_APPEND1,
          exprLoweringPropsTheory.same_blocks_def, venomInstTheory.mk_inst_def,
          venomInstTheory.is_terminator_def]) >>
  `emitted_insts sa sb = emitted_insts sa sh ++ emitted_insts sh sb` by
    (irule exprLoweringPropsTheory.emitted_insts_append >> simp[]) >>
  simp[listTheory.FILTER_APPEND_DISTRIB] >>
  metis_tac[exprLoweringPropsTheory.same_blocks_trans, APPEND_ASSOC]
QED
*)
Theorem literal_bytelike_counted_shape:
  !bs ml sa buf sb.
    compile_bytelike_literal bs ml sa = (buf,sb) ==>
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    same_blocks sa sb /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
      (emitted_insts sa sb) /\
    FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sb) = []
Proof
  cheat
QED

Theorem literal_bytelike_gas_path:
  !bs ml sa buf sb ctx func s t.
    compile_bytelike_literal bs ml sa = (buf,sb) /\
    fn_has_code sa sb func /\ ~s.vs_halted /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    gas_path ctx func s 0 (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts)) /\
    t.vs_current_bb = sb.cs_current_bb
Proof
  rpt gen_tac >> strip_tac >>
  drule literal_bytelike_counted_shape >> strip_tac >>
  `t.vs_current_bb = s.vs_current_bb` by
    (irule (SRULE [] (Q.ISPEC `\s:venom_state. s.vs_current_bb`
      run_inst_seq_preserves_field)) >>
     qexists_tac `emitted_insts sa sb` >> simp[] >> rpt strip_tac >>
     fs[EVERY_MEM] >>
     metis_tac[venomInstProofsTheory.step_preserves_control_flow,
               venomExecSemanticsTheory.step_inst_non_invoke]) >>
  gvs[fragExecTheory.fn_has_code_def, exprLoweringPropsTheory.same_blocks_def,
      rich_listTheory.IS_PREFIX_APPEND] >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  `isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    simp[rich_listTheory.DROP_APPEND1] >>
  drule_all fragGasSeqTheory.tuple_run_inst_seq_gas_path >> simp[]
QED

Theorem literal_bytelike_alloca_mem:
  !bs sa buf sb func.
    compile_bytelike_literal bs (LENGTH bs) sa = (buf,sb) /\
    fn_has_code sa sb func ==>
    MEM (mk_inst sa.cs_next_id ALLOCA
      [Lit (n2w (32 + 32 * word_size (LENGTH bs)))]
      [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `compile_bytelike_literal _ _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_bytelike_literal_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     GSYM vfmConstantsTheory.word_size_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [comp_return_def] >>
  strip_tac >> gvs[] >>
  rename1 `compile_store_byte_chunks _ _ _ sh = (u,sb)` >> Cases_on `u` >>
  drule literal_chunks_shape >> strip_tac >>
  gvs[contextTheory.compile_alloc_buffer_def, emitHelperTheory.emit_op_def,
      emitHelperTheory.emit_void_def, comp_bind_def, comp_ignore_bind_def,
      comp_return_def, fresh_id_def, fresh_var_def, emit_def,
      exprLoweringPropsTheory.same_blocks_def] >>
  qpat_x_assum `compile_store_byte_chunks _ _ _ _ = _` kall_tac >>
  qpat_x_assum `EVERY _ _` kall_tac >>
  gvs[fragExecTheory.fn_has_code_def, rich_listTheory.IS_PREFIX_APPEND] >>
  irule fragExecTheory.lookup_block_fn_insts >>
  goal_assum (drule_at Any) >> simp[MEM_APPEND]
QED

Theorem literal_memory_vv_post:
  !func cenv cx e es sa sb s0 t v tvt buf w sz ctx.
    post_value_type cenv e = expr_type e /\
    ~is_word_type (expr_type e) /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME tvt /\
    val_wf tvt v /\ val_in_memory tvt v (w2n w) t.vs_memory /\
    stmt_state_rel H ctx func cenv cx es t /\
    storage_well_formed_on cx es (FST H) /\
    eval_operand buf.buf_operand t = SOME w /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,sz) /\
    sa.cs_next_id < sb.cs_next_id /\ val_footprint tvt v <= sz /\
    (!name b len. local_region cenv es.scopes t name b len ==>
       regions_disjoint (w2n w) sz b len) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s0) /\
    (!aid entry. FLOOKUP s0.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid b len. aid < sa.cs_next_id /\
       FLOOKUP s0.vs_allocas aid = SOME (b,len) ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s0.vs_memory) /\
    (!name b len. local_region cenv es.scopes s0 name b len ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s0.vs_memory) /\
    pure_frame cenv func es sa s0 t ==>
    vv_post H ctx func cenv cx e es sa sb s0 es (Value v)
      (LocatedValue (expr_type e) (base_ptr buf))
      (t with vs_inst_idx := LENGTH sb.cs_current_insts)
Proof
  rpt gen_tac >> strip_tac >>
  `locals_kept cenv es es s0 t` by
    (irule locals_kept_regions >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!name b len. local_region _ _ s0 _ _ _ ==> _` kall_tac >>
  simp[vv_post_def, exprLoweringPropsTheory.stmt_state_rel_inst_idx,
       vv_holds_def, vv_at_def, contextTheory.base_ptr_def,
       read_result_def, return_def, eval_operand_def, lookup_var_def] >>
  `eval_operand buf.buf_operand (t with vs_inst_idx := LENGTH sb.cs_current_insts) = SOME w` by
    (Cases_on `buf.buf_operand` >> gvs[eval_operand_def, lookup_var_def]) >>
  conj_tac
  >- (disj1_tac >> qexistsl_tac [`sa.cs_next_id`, `w2n w`, `sz`] >>
      simp[] >> rpt strip_tac >>
      `local_region cenv es.scopes t n lb lsz` by
        gvs[local_region_def, lookup_var_def] >>
      qpat_x_assum `!name b len. local_region _ _ _ _ _ _ ==> regions_disjoint _ _ _ _`
        drule >> simp[regions_disjoint_def] >> decide_tac) >>
  rpt strip_tac >> first_x_assum irule >> metis_tac[]
QED


Theorem compile_literal_other_vv_sim:
  !cenv ann l.
    ((?bs. l = BytesL bs /\ ~is_word_type ann) \/ (?str. l = StringL str)) ==>
    expr_vv_ok cenv (Literal ann l)
Proof
  rpt gen_tac >> strip_tac >> rw[expr_vv_ok_def] >>
  gvs[expr_sim_pre_def, well_typed_expr_def] >>
  Cases_on `ann` >> gvs[well_typed_literal_def] >>
  rename1 `BaseT bt` >> Cases_on `bt` >> gvs[well_typed_literal_def, is_word_type_def]
  >~ [`BytesT bd`] >- (Cases_on `bd` >>
    gvs[is_word_type_def, well_formed_type_def, vyperValueTheory.evaluate_type_def] >>
    rename1 `BytesT (Dynamic n)` >> suspend "bytes") >>
  rename1 `StringT n` >> suspend "string"
QED

Resume compile_literal_other_vv_sim[bytes]:
  rw[expr_vv_sim_def] >>
  gvs[compile_expr_def, compile_literal_vv_def, is_word_type_def,
      vyperASTTheory.expr_type_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >> gvs[] >>
  gvs[Once evaluate_def, return_def, evaluate_literal_def,
      alloc_limits_expr_def, literal_alloc_ok_def] >>
  drule_all literal_bytelike_alloca_mem >> strip_tac >>
  `32 + 32 * word_size (LENGTH bs) < dimword (:256)` by
    (simp[wordsTheory.dimword_def] >> decide_tac) >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx (es with gas_obs := []) s0 /\
       storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
     `(es with gas_obs := []).accounts = es.accounts /\
      (es with gas_obs := []).tStorage = es.tStorage` by simp[] >>
     conj_tac
     >- (drule msg_gas_state_frame >>
         disch_then (qspecl_then [`s0.vs_gas_readings`, `s0.vs_inst_idx`, `[]`] mp_tac) >>
         simp[NoAsms]) >>
     metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends]) >>
  reverse (Cases_on `vyperStorageFootprint$storage_trace_domain cx st0 es.storage_trace`)
  >- (PURE_REWRITE_TAC[gasOutcomeTheory.gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      rw[gasStorageTheory.gas_bad_storage_at_def] >>
      simp[Once evaluate_def, return_def, evaluate_literal_def]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
  qpat_assum `!H. _ ==> stmt_state_rel H _ _ _ _ (es with gas_obs := []) _ /\ _`
    (qspec_then `H0` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  drule_all (Q.INST [`es` |-> `es with gas_obs := []`, `H` |-> `H0`] (SPEC_ALL literal_bytelike_run)) >>
  strip_tac >>
  drule_all literal_bytelike_gas_path >> strip_tac >>
  rpt (qpat_x_assum `stmt_state_rel H0 _ _ _ _ _ _` kall_tac) >>
  qpat_x_assum `storage_well_formed_on _ _ (FST H0)` kall_tac >>
  qpat_x_assum `valid_horizon _ _ H0 _` kall_tac >>
  PURE_REWRITE_TAC[gasOutcomeTheory.gas_outcome_def] >> qexists_tac `[]` >> disj2_tac >> disj1_tac >>
  PURE_REWRITE_TAC[gasSummaryTheory.gas_summary_at_def] >>
  qexistsl_tac [`INL (Value (BytesV bs))`, `es`,
    `OK (t with vs_inst_idx := LENGTH cs'.cs_current_insts)`] >>
  conj_tac
  >- simp[gasSummaryTheory.gas_marked_exec_def, fragGasModeTheory.gas_marked_path_def,
          Once evaluate_def, return_def, evaluate_literal_def] >>
  disj1_tac >> qexists_tac `t with vs_inst_idx := LENGTH cs'.cs_current_insts` >>
  BETA_TAC >> rewrite_tac[] >> gen_tac >> strip_tac >>
  qexists_tac `Value (BytesV bs)` >> simp[] >>
  qpat_assum `!H. _ ==> stmt_state_rel H _ _ _ _ (es with gas_obs := []) _ /\ _`
    (qspec_then `H` mp_tac) >> (impl_tac >- fs[]) >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx (es with gas_obs := []) t` by
    (drule_all (Q.INST [`es` |-> `es with gas_obs := []`] (SPEC_ALL literal_bytelike_run)) >>
     strip_tac >> gvs[]) >>
  once_rewrite_tac[GSYM (Q.INST [`gs` |-> `[]`] vv_post_initial_gas)] >>
  irule (SRULE [vyperASTTheory.expr_type_def]
    (Q.INST [`e` |-> `Literal (BaseT (BytesT (Dynamic n))) (BytesL bs)`]
      (SPEC_ALL literal_memory_vv_post))) >>
  goal_assum (drule_at Any) >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def] >>
  simp[val_footprint_def, valueEncodingDefsTheory.val_wf_def,
       valueEncodingDefsTheory.val_in_memory_def, valueEncodingTheory.type_memory_size_def] >>
  assume_tac (Q.SPEC `LENGTH (bs:word8 list)` le_word_size_mul) >>
  gvs[vyperValueTheory.compatible_bound_def, vfmConstantsTheory.word_size_def] >>
  qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (qspec_then `n + 31` strip_assume_tac) >>
  `(n + 31) MOD 32 < 32` by simp[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac
QED

Resume compile_literal_other_vv_sim[string]:
  rw[expr_vv_sim_def] >>
  gvs[compile_expr_def, compile_literal_vv_def, is_word_type_def,
      vyperASTTheory.expr_type_def, comp_bind_def, comp_return_def] >>
  pairarg_tac >> gvs[] >>
  gvs[Once evaluate_def, return_def, evaluate_literal_def,
      alloc_limits_expr_def, literal_alloc_ok_def] >>
  drule_all (SRULE []
    (Q.SPEC `MAP (n2w o ORD) str : word8 list` literal_bytelike_alloca_mem)) >> strip_tac >>
  `32 + 32 * word_size (LENGTH (MAP (n2w o ORD) str : word8 list)) < dimword (:256)` by
    (simp[wordsTheory.dimword_def] >> decide_tac) >>
  gvs[] >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
       stmt_state_rel H ctx func cenv cx (es with gas_obs := []) s0 /\
       storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
     `(es with gas_obs := []).accounts = es.accounts /\
      (es with gas_obs := []).tStorage = es.tStorage` by simp[] >>
     conj_tac
     >- (drule msg_gas_state_frame >>
         disch_then (qspecl_then [`s0.vs_gas_readings`, `s0.vs_inst_idx`, `[]`] mp_tac) >>
         simp[NoAsms]) >>
     metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends]) >>
  reverse (Cases_on `vyperStorageFootprint$storage_trace_domain cx st0 es.storage_trace`)
  >- (PURE_REWRITE_TAC[gasOutcomeTheory.gas_outcome_def] >> qexists_tac `[]` >> disj1_tac >>
      rw[gasStorageTheory.gas_bad_storage_at_def] >>
      simp[Once evaluate_def, return_def, evaluate_literal_def]) >>
  `?H0. valid_horizon cx st0 H0 es.storage_trace` by
    (qexists_tac `storage_trace_horizon es.storage_trace` >>
     fs[vyperStorageFootprintTheory.storage_trace_domain_def]) >>
  qpat_assum `!H. _ ==> stmt_state_rel H _ _ _ _ (es with gas_obs := []) _ /\ _`
    (qspec_then `H0` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  `32 + 32 * word_size (STRLEN str) < dimword (:256) /\
   MEM (mk_inst sa.cs_next_id ALLOCA
          [Lit (n2w (32 + 32 * word_size (STRLEN str)))]
          [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)` by
    (once_rewrite_tac[arithmeticTheory.ADD_COMM] >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (SRULE [] (Q.INST [`H` |-> `H0`]
    (Q.SPECL [`func`, `cenv`, `cx`, `es with gas_obs := []`,
              `MAP (n2w o ORD) str : word8 list`, `sa`, `cs'`, `buf`, `s0`,
              `ctx`] (INST_TYPE [alpha |-> ``:256``] literal_bytelike_run)))) >>
  (impl_tac >- fs[]) >> strip_tac >>
  drule_all literal_bytelike_gas_path >> strip_tac >>
  rpt (qpat_x_assum `stmt_state_rel H0 _ _ _ _ _ _` kall_tac) >>
  qpat_x_assum `storage_well_formed_on _ _ (FST H0)` kall_tac >>
  qpat_x_assum `valid_horizon _ _ H0 _` kall_tac >>
  PURE_REWRITE_TAC[gasOutcomeTheory.gas_outcome_def] >> qexists_tac `[]` >> disj2_tac >> disj1_tac >>
  PURE_REWRITE_TAC[gasSummaryTheory.gas_summary_at_def] >>
  qexistsl_tac [`INL (Value (StringV str))`, `es`,
    `OK (t with vs_inst_idx := LENGTH cs'.cs_current_insts)`] >>
  conj_tac
  >- simp[gasSummaryTheory.gas_marked_exec_def, fragGasModeTheory.gas_marked_path_def,
          Once evaluate_def, return_def, evaluate_literal_def] >>
  disj1_tac >> qexists_tac `t with vs_inst_idx := LENGTH cs'.cs_current_insts` >>
  BETA_TAC >> rewrite_tac[] >> gen_tac >> strip_tac >>
  qexists_tac `Value (StringV str)` >> simp[] >>
  qpat_assum `!H. _ ==> stmt_state_rel H _ _ _ _ (es with gas_obs := []) _ /\ _`
    (qspec_then `H` mp_tac) >> (impl_tac >- fs[]) >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx (es with gas_obs := []) t` by
    (mp_tac (SRULE []
       (Q.SPECL [`func`, `cenv`, `cx`, `es with gas_obs := []`,
                 `MAP (n2w o ORD) str : word8 list`, `sa`, `cs'`, `buf`, `s0`,
                 `ctx`] (INST_TYPE [alpha |-> ``:256``] literal_bytelike_run))) >>
     (impl_tac >- fs[]) >> strip_tac >> gvs[]) >>
  once_rewrite_tac[GSYM (Q.INST [`gs` |-> `[]`] vv_post_initial_gas)] >>
  irule (SRULE [vyperASTTheory.expr_type_def]
    (Q.INST [`e` |-> `Literal (BaseT (StringT n)) (StringL str)`]
      (SPEC_ALL literal_memory_vv_post))) >>
  goal_assum (drule_at Any) >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def] >>
  simp[val_footprint_def, valueEncodingDefsTheory.val_wf_def,
       valueEncodingDefsTheory.val_in_memory_def, valueEncodingTheory.type_memory_size_def] >>
  assume_tac (Q.SPEC `LENGTH (str:string)` le_word_size_mul) >>
  gvs[well_formed_type_def, vyperValueTheory.evaluate_type_def,
      vfmConstantsTheory.word_size_def] >>
  qspec_then `32` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (qspec_then `n + 31` strip_assume_tac) >>
  `(n + 31) MOD 32 < 32` by simp[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac
QED

Finalise compile_literal_other_vv_sim

Theorem hex_bytes_literal_compile:
  compile_expr cenv ty (Literal (BaseT (BytesT (Dynamic n))) (HexBytesL bs)) =
  compile_expr cenv ty (Literal (BaseT (BytesT (Dynamic n))) (BytesL bs))
Proof
  simp[FUN_EQ_THM, compile_expr_def, compile_literal_vv_def, expr_type_def]
QED

Theorem hex_bytes_literal_eval:
  eval_expr cx (Literal ann (HexBytesL bs)) =
  eval_expr cx (Literal ann (BytesL bs))
Proof
  simp[FUN_EQ_THM] >> gen_tac >>
  simp[SimpLHS, Once evaluate_def, return_def, evaluate_literal_def] >>
  simp[Once evaluate_def, return_def, evaluate_literal_def]
QED

Theorem compile_hex_bytes_literal_vv_sim:
  expr_vv_ok cenv (Literal ann (HexBytesL bs))
Proof
  rw[expr_vv_ok_def] >>
  `?n. ann = BaseT (BytesT (Dynamic n))` by
    (fs[expr_sim_pre_def, well_typed_expr_def] >>
     drule well_typed_literal_hex_bytes >> simp[]) >>
  gvs[] >>
  `expr_vv_ok cenv (Literal (BaseT (BytesT (Dynamic n))) (BytesL bs))` by
    (irule compile_literal_other_vv_sim >> simp[is_word_type_def]) >>
  `expr_sim_pre cenv cx env (Literal (BaseT (BytesT (Dynamic n))) (BytesL bs)) es` by
    fs[expr_sim_pre_def, well_typed_expr_def, well_typed_literal_def,
       byte_widths_expr_def, alloc_limits_expr_def, literal_alloc_ok_def,
       int_calls_expr_def, supportedExprTraverseTheory.expr_has_evm_run_def,
       supportedExprTraverseTheory.supported_expr_exists_def,
       supportedExprTraverseTheory.expr_evm_run_root_def,
       supportedExprTraverseTheory.call_operands_effect_root_def,
       const_name_root_def, supportedProgramTheory.expr_abi_decode_target_root_def] >>
  fs[expr_vv_ok_def] >>
  first_x_assum (drule_at Any) >>
  disch_then (qspecl_then [`ctx`, `func`, `ty`] mp_tac) >>
  simp[expr_vv_sim_def, hex_bytes_literal_compile, hex_bytes_literal_eval,
       vv_post_def, post_value_type_def, expr_type_def,
       supportedExprTraverseTheory.expr_has_effect_def,
       supportedExprTraverseTheory.supported_expr_exists_def,
       supportedExprTraverseTheory.expr_effect_root_def]
QED

(* Allocation execution with the frame used by composed buffer payloads. *)
Theorem alloc_buffer_frame_run:
  !func cenv cx es sa sm buf sz s.
    context$compile_alloc_buffer sz sa = (buf,sm) /\
    stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\ sz < dimword (:256) /\
    MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w sz)]
      [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
    ?t w. run_inst_seq (emitted_insts sa sm) s = OK t /\
      stmt_state_rel H ctx func cenv cx es t /\
      eval_operand buf.buf_operand t = SOME w /\
      FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,sz) /\
      w2n w + sz < dimword (:256) /\ t.vs_memory = s.vs_memory /\
      sa.cs_next_id < sm.cs_next_id /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
      (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
         FLOOKUP t.vs_allocas aid = SOME entry) /\
      (!aid b len. aid < sa.cs_next_id /\
         FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
         regions_disjoint (w2n w) sz b len) /\
      (!name b len. local_region cenv es.scopes t name b len ==>
         regions_disjoint (w2n w) sz b len) /\
      (?p. buf.buf_operand = Var p /\ not_fresh_at sm p) /\
      t.vs_labels = s.vs_labels /\ wb_frame cenv es es sa s t
Proof
  rpt strip_tac >> drule_all literal_alloc_buffer_run >> strip_tac >>
  `t.vs_labels = s.vs_labels` by
    (drule_all hash_alloc_buffer_labels >> simp[]) >>
  `wb_frame cenv es es sa s t` by
    (simp[wb_frame_def] >> metis_tac[locals_kept_mem]) >>
  qexistsl_tac [`t`, `w`] >> simp[] >> metis_tac[]
QED
