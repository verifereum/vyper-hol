Theory bodyFullAbiDecodeArrayPrepare
Ancestors
  abiDecodeValidBytesPruned abiDecodeRejectArrayCountLoad abiDecoderDynarrayMemoryPrefix
  abiDecoderArrayHeader abiDecoderRange abiDecoderReentry abiDecodePtrMemberFrame
  abiDecoderPrimitiveArrayMemoryInit externalEntryShape
  bodyFullAbiDecodeOwnedStateProps[qualified,ignore_grammar]
  bodyFullAbiDecodeLoopHeaderExact bodyFullAbiDecodeOwnedWordStoreObserved
  bodyFullAbiDecodeRelativeLoadExact[qualified,ignore_grammar]
  bodyFullAbiDecodeInputOrigin bodyFullAbiDecodeFiniteObserved
  abiEncoderChildContext abiDecodeStaticProps allocaSiteResource
  decoderGhostFramePtr reasonCopySourcePtr fragGasOriginPtrLoop
  bodyPtrDefs fragExec fragGasOriginPtr fragGasPath exprLoweringProps
  emitHelperProps compileEnv emitHelper abiEncoder venomInst venomState
  words finite_map ptrDiscipline freshWrites stateFrame loweringShapeRules
  valueEncodingProps venomMemProps loweringStateRelDefs list rich_list arithmetic

Theorem array_prepare_trace[local]:
  abi_decode_dynarray_memory_prefix src (Lit 0w) hi maxn stride
    start = (addr,guard_st) /\
  abi_decode_array_header dst addr MLOAD guard_st = (cnt,header_st) ==>
  ?reload_st.
    addr = src /\
    emit_op MLOAD [src] guard_st = (cnt,reload_st) /\
    emit_void MSTORE [dst;cnt] reload_st = ((),header_st) /\
    cs_extends start guard_st /\
    cs_extends guard_st reload_st /\ cs_extends reload_st header_st /\
    (!obs. fn_has_code start header_st obs ==>
      fn_has_code start guard_st obs /\ fn_has_code guard_st reload_st obs /\
      fn_has_code reload_st header_st obs)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  `addr = src` by
    (qpat_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _` mp_tac >>
     simp[abi_decode_dynarray_memory_prefix_trace, compile_abi_dec_addr_zero] >>
     strip_tac >> simp[]) >>
  qpat_x_assum `addr = src` SUBST_ALL_TAC >>
  simp[abi_decode_array_header_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rename1 `emit_op MLOAD [src] guard_st = (cnt,reload_st)` >>
  rename1 `emit_void MSTORE [dst;cnt] reload_st = ((),header_st)` >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  `cs_extends start guard_st` by (irule abi_encoder_straight_extends >> simp[]) >>
  `cs_extends guard_st reload_st /\ cs_extends reload_st header_st` by
    (conj_tac >-
       (qspecl_then [`MLOAD`, `[src]`, `guard_st`, `K T`]
         mp_tac externalEntryShapeTheory.emit_op_labels >> simp[]) >>
     qspecl_then [`MSTORE`, `[dst;cnt]`, `reload_st`, `K T`]
       mp_tac externalEntryShapeTheory.emit_void_labels >> simp[]) >>
  asm_simp_tac bool_ss [] >>
  qx_gen_tac `obs` >> strip_tac >>
  `cs_extends guard_st header_st` by
    (irule cs_extends_trans >> qexists_tac `reload_st` >> simp[]) >>
  mp_tac (Q.SPECL [`start`, `guard_st`, `header_st`, `obs`] fn_has_code_split) >>
  simp[] >> strip_tac >>
  mp_tac (Q.SPECL [`guard_st`, `reload_st`, `header_st`, `obs`] fn_has_code_split) >>
  simp[]
QED

val owned_decoder_state = ``\st s G tn.
  alloca_history fn s /\ lo <= s.vs_alloca_next /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  abi_decode_ptr_window G tn s input input_word (LENGTH input_bytes) /\
  mem_bytes_at (w2n input_word) (LENGTH input_bytes) s.vs_memory = input_bytes /\
  w2n input_word + LENGTH input_bytes <= s.vs_alloca_next /\
  FLOOKUP s.vs_allocas output_id = SOME (output_base,output_cap) /\
  lookup_var output s = SOME (n2w output_base) /\
  ptr_covers G tn output s output_cap /\
  output_base + output_cap < dimword (:256) /\
  (!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
      aid < origin.cs_next_id ==> off+sz <= s.vs_alloca_next) /\
  (!name b sz. local_region ce es0.scopes s0 name b sz ==>
      b+sz <= s.vs_alloca_next) /\
  EVERY (\(aid,p,b,k,bytes).
    aid < st.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (b,k) /\
    lookup_var p s = SOME (n2w b) /\ ptr_covers G tn p s k /\
    op_taint tn (Var p) = {} /\ k = LENGTH bytes /\
    mem_bytes_at b k s.vs_memory = bytes /\ b+k <= s.vs_alloca_next) live /\
  EVERY (\(a,bytes). mem_bytes_at a (LENGTH bytes) s.vs_memory = bytes) protected /\
  (!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\
    ghost_inv_at (DF H) lo delta ce cx es G tn s /\
    ghost_kept_at lo ce es0 origin G0 tn0 s0 G tn) /\
  (?inst. MEM inst (fn_insts fn) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_outputs = [output] /\ inst.inst_id = output_id) /\
  not_local_ptr ce es.scopes output /\ lo <= output_base /\
  (!name b k. local_region ce es.scopes s name b k ==>
    output_base+output_cap <= b \/ b+k <= output_base) /\
  output_id < st.cs_next_id /\ not_fresh_at st output /\
  origin.cs_next_var <= st.cs_next_var /\
  EVERY (\(aid:num,p:string,b:num,k:num,bytes:word8 list). not_fresh_at st p) live``;

val prepare_origin = ``\s.
  ((?aid ib isz. aid < output_id /\
      FLOOKUP s.vs_allocas aid = SOME (ib,isz) /\ ib <= w2n (input_word:256 word) /\
      w2n input_word + LENGTH (input_bytes:word8 list) <= ib + isz) \/
   (?name ib isz. local_region ce es.scopes s name ib isz /\
      ib <= w2n input_word /\ w2n input_word + LENGTH input_bytes <= ib + isz))``;

val prepare_resources = ``\st s G tn.
  local_ptrs_reserved ce st /\
  lookup_var dst s = SOME (n2w d) /\
  ptr_covers G tn dst s (type_memory_size (ArrayTV tv (Dynamic maxn))) /\
  FLOOKUP G dst = SOME (output_base,output_cap) /\
  eval_operand src s = SOME (n2w (w2n (input_word:256 word)+off)) /\
  eval_operand hi s = SOME (n2w (w2n input_word+h)) /\
  (?sp hp b cap. src = Var sp /\ hi = Var hp /\
    ~retpc_var fn sp /\ ~retpc_var fn hp /\
    FLOOKUP G input = SOME (b,cap) /\ FLOOKUP G sp = SOME (b,cap) /\
    0 < cap /\ b+cap < 2 ** 254 /\
    b <= w2n input_word+off /\ w2n input_word+off <= b+cap /\
    b <= w2n input_word+h /\ w2n input_word+h <= b+cap) /\
  abi_decode_end_operand G tn src hi /\ op_taint tn src = {} /\
  op_taint tn (Var dst) = {} /\ op_taint tn (Var input) = {} /\
  abi_decoder_operand_live st.cs_next_var src /\
  abi_decoder_operand_live st.cs_next_var hi /\
  not_fresh_at st dst /\ not_fresh_at st input``;

Theorem array_prepare_observe_revert[local]:
  abi_decode_dynarray_memory_prefix (Var sp) (Lit 0w) (Var hp) maxn stride
    start = (addr,guard_st) /\
  abi_decoder_operand_live start.cs_next_var (Var sp) /\
  abi_decoder_operand_live start.cs_next_var (Var hp) /\
  ~s.vs_halted /\ s.vs_current_bb = start.cs_current_bb /\
  s.vs_inst_idx = LENGTH start.cs_current_insts /\
  lookup_var sp s = SOME (n2w p) /\ lookup_var hp s = SOME (n2w e) /\
  e < dimword (:256) /\ maxn < dimword (:256) /\ p+32+maxn*stride < dimword (:256) /\
  (maxn < w2n (mload p s) \/ e < p+32+w2n (mload p s)*stride) /\
  (!obs. fn_has_code start header_st obs ==> fn_has_code start guard_st obs) /\
  fn_has_code start header_st fn /\
  (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) [] (Abort Revert_abort post,Gf,tnf)) ==>
  !obs. fn_has_code start header_st obs ==> gas_path ctx obs s 0 (Abort Revert_abort post)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `fn_has_code start guard_st fn` by simp[] >>
  qpat_assum `!D explicit. gas_origin_ptr_path F _ _ _ _`
    (qspecl_then [`ARB`,`ARB`] assume_tac) >>
  mp_tac (Q.INST [`src` |-> `sp`, `hi` |-> `hp`, `sa` |-> `start`,
    `sb` |-> `guard_st`, `max_count` |-> `maxn`, `h` |-> `e`,
    `func` |-> `fn`, `D` |-> `ARB`, `explicit` |-> `ARB`,
    `H` |-> `Gf`, `z` |-> `tnf`] abi_decode_dynarray_memory_prefix_revert_observed) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (fn th => gen_tac >> strip_tac >> irule th) >> simp[]
QED

val array_prepare_revert_tac =
  mp_tac (Q.INST [`addr` |-> `Var sp`, `p` |-> `B+off`, `e` |-> `B+h`]
    array_prepare_observe_revert) >>
  impl_tac >- asm_simp_tac bool_ss [] >> disch_then ACCEPT_TAC

Theorem abi_decode_array_prepare_width_joint:
  abi_decode_dynarray_memory_prefix src (Lit 0w) hi maxn stride
    start = (addr,guard_st) /\
  abi_decode_array_header (Var dst) addr MLOAD guard_st = (cnt,header_st) /\
  fn_has_code start header_st fn /\ fn_inst_ids_distinct fn /\
  maxn < dimword (:256) /\ maxn*stride < 2 ** 254 /\
  ALL_DISTINCT (fn_labels fn) /\ retpc_shape_ok fn /\
  (!bb v. h < off+32 /\ hi = Var v /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) v) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (?H. V H) /\ h <= LENGTH input_bytes /\
  w2n input_word + LENGTH input_bytes < dimword (:256) /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  ~s.vs_halted /\ s.vs_current_bb = start.cs_current_bb /\
  s.vs_inst_idx = LENGTH start.cs_current_insts /\
  (^prepare_resources) start s G tn /\ (^owned_decoder_state) start s G tn /\
  output_base <= d /\ d+type_memory_size (ArrayTV tv (Dynamic maxn)) <= output_base+output_cap /\
  (w2n input_word+LENGTH input_bytes <= d \/
    d+type_memory_size (ArrayTV tv (Dynamic maxn)) <= w2n input_word) /\
  EVERY (\(aid,q,b,k,bytes). b+k <= d \/
    d+type_memory_size (ArrayTV tv (Dynamic maxn)) <= b) live /\
  EVERY (\(b,bytes). b+LENGTH bytes <= d \/
    d+type_memory_size (ArrayTV tv (Dynamic maxn)) <= b) protected /\
  EVERY (\(b,bytes). output_base <= b /\ b+LENGTH bytes <= output_base+output_cap) protected /\
  (^prepare_origin) s ==>
  ?r Gf tnf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (r,Gf,tnf)) /\
    (!obs. fn_has_code start header_st obs ==> gas_path ctx obs s 0 r) /\
    ((?t. r = Abort Revert_abort t) \/
     (?t n cvar. r = OK t /\ cnt = Var cvar /\ n <= maxn /\
       off+32+n*stride <= h /\ off+32+n*stride <= LENGTH input_bytes /\
       ~t.vs_halted /\ t.vs_current_bb = header_st.cs_current_bb /\
       t.vs_inst_idx = LENGTH header_st.cs_current_insts /\ allocas_from lo t /\
       (^prepare_resources) header_st t Gf tnf /\
       (^owned_decoder_state) header_st t Gf tnf /\ (^prepare_origin) t /\
       EVERY (\(b,bytes). output_base <= b /\ b+LENGTH bytes <= output_base+output_cap) protected /\
       eval_operand cnt t = SOME (n2w n) /\ op_prov Gf cnt = NONE /\
       op_taint tnf cnt = {} /\ not_fresh_at header_st cvar /\
       mem_word_at d t.vs_memory = n2w n /\
       mem_word_at (w2n input_word + off) t.vs_memory = n2w n /\
       (!i. d <= i /\ i < d+32 ==> i NOTIN tnf.t_mem) /\
       (!x. not_fresh_at start x ==> lookup_var x t = lookup_var x s /\
          FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
       (!i. i < lo ==> mem_bytes_at i 1 t.vs_memory =
          mem_bytes_at i 1 s.vs_memory /\
          (i IN tnf.t_mem ==> i IN tn.t_mem)) /\
       (!i. output_base <= i /\ i < output_base+output_cap /\ i IN tnf.t_mem ==>
          i IN tn.t_mem)))
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all array_prepare_trace >>
  disch_then (qx_choose_then `reload_st` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `addr = src` SUBST_ALL_TAC >>
  qpat_x_assum `?sp hp b cap. src = Var sp /\ _`
    (qx_choosel_then [`sp`,`hp`,`ib`,`isz`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `src = Var sp` SUBST_ALL_TAC >>
  qpat_x_assum `hi = Var hp` SUBST_ALL_TAC >>
  qabbrev_tac `B = w2n (input_word:256 word)` >>
  `B+off < dimword (:256) /\ B+h < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `lookup_var sp s = SOME (n2w (B+off)) /\ lookup_var hp s = SOME (n2w (B+h))` by
    fs[eval_operand_def] >>
  `FLOOKUP G hp = SOME (ib,isz) /\ op_taint tn (Var hp) = {}` by
    fs[abi_decode_end_operand_def, op_prov_def] >>
  `allocas_from lo s` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\ _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (mp_tac o CONJUNCT1 o CONJUNCT2) >>
     rewrite_tac[ghost_inv_at_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `alloca_inv s` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\ _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (ACCEPT_TAC o CONJUNCT2 o
       MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o CONJUNCT1)) >>
  `fn_has_code start guard_st fn /\ fn_has_code guard_st reload_st fn /\
    fn_has_code reload_st header_st fn` by simp[] >>
  `B+off+32+maxn*stride < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  qabbrev_tac `p = B+off-ib` >>
  qabbrev_tac `e = B+h-ib` >>
  `ib+p = B+off /\ ib+e = B+h /\ p <= isz /\ e <= isz` by
    (simp[Abbr `p`, Abbr `e`] >> decide_tac) >>
  `!obs. fn_has_code start header_st obs ==> fn_has_code start guard_st obs` by simp[] >>
  Cases_on `h < off+32` >- suspend "short" >>
  `B+off+(h-off) = B+h` by decide_tac >>
  `abi_decode_ptr_window G tn s sp (n2w (B+off)) (h-off)` by
    (qpat_assum `abi_decode_ptr_window G tn s input _ _`
       (mp_tac o REWRITE_RULE [abi_decode_ptr_window_def]) >>
     simp[abi_decode_ptr_window_def, ptr_covers_def, w2n_n2w] >>
     strip_tac >> rpt strip_tac >>
     qpat_assum `!i. B <= i /\ _ ==> _` irule >> decide_tac) >>
  qabbrev_tac `n = w2n (mload (B+off) s)` >>
  Cases_on `maxn < n \/ h < off+32+n*stride` >- suspend "revert" >>
  `n <= maxn /\ off+32+n*stride <= h /\ B+h <= s.vs_alloca_next` by decide_tac >>
  `not_fresh_at start sp /\ not_fresh_at start hp` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  `?b sz. FLOOKUP G sp = SOME (b,sz) /\ 0 < sz` by
    (qexistsl_tac [`ib`,`isz`] >> simp[]) >>
  mp_tac (Q.INST [`sa` |-> `start`, `sb` |-> `guard_st`,
                  `func` |-> `fn`, `source` |-> `sp`, `hi` |-> `Var hp`,
                  `addr` |-> `Var sp`, `p` |-> `off`, `L` |-> `h`]
           abi_decode_dynarray_absolute_prefix_run) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> simp[Abbr `n`]) >>
  disch_then (qx_choosel_then [`g`,`Gg`,`tng`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "reload"
QED

Resume abi_decode_array_prepare_width_joint[short]:
  `e < p+32` by decide_tac >>
  `!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) hp` by
    (rpt strip_tac >> first_x_assum irule >> simp[]) >>
  mp_tac (Q.INST [`sa` |-> `start`, `sb` |-> `guard_st`, `func` |-> `fn`,
    `src` |-> `sp`, `hi` |-> `hp`, `src_off` |-> `p`, `hi_off` |-> `e`,
    `b` |-> `ib`, `cap` |-> `isz`, `max_count` |-> `maxn`,
    `addr` |-> `Var sp`] malformed_dynarray_short_head_outcome) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (CONJUNCTS_THEN2 kall_tac
    (qx_choosel_then [`post`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS))) >>
  Q.SUBGOAL_THEN
    `maxn < w2n (mload (B+off) s) \/ B+h < B+off+32+w2n (mload (B+off) s)*stride`
    assume_tac >- decide_tac >>
  `!obs. fn_has_code start header_st obs ==> gas_path ctx obs s 0 (Abort Revert_abort post)` by
    array_prepare_revert_tac >>
  qexistsl_tac [`Abort Revert_abort post`,`Gf`,`tnf`] >>
  conj_tac >- (gen_tac >> first_assum (irule o SPEC_ALL)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj1_tac >> qexists_tac `post` >> REFL_TAC
QED

Resume abi_decode_array_prepare_width_joint[revert]:
  `p+32 <= e /\ ib+p+32 <= s.vs_alloca_next /\ e-p = h-off` by decide_tac >>
  Q.SUBGOAL_THEN `maxn < n \/ e < p+32+n*stride` assume_tac >- decide_tac >>
  mp_tac (Q.INST [`sa` |-> `start`, `sb` |-> `guard_st`, `func` |-> `fn`,
    `src` |-> `sp`, `hi` |-> `hp`, `src_off` |-> `p`, `hi_off` |-> `e`,
    `b` |-> `ib`, `cap` |-> `isz`, `max_count` |-> `maxn`,
    `addr` |-> `Var sp`] malformed_dynarray_readable_head_revert) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> simp[Abbr `n`]) >>
  disch_then (qx_choosel_then [`post`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  Q.SUBGOAL_THEN
    `maxn < w2n (mload (B+off) s) \/ B+h < B+off+32+w2n (mload (B+off) s)*stride`
    assume_tac >-
    (qunabbrev_tac `n` >> decide_tac) >>
  `!obs. fn_has_code start header_st obs ==> gas_path ctx obs s 0 (Abort Revert_abort post)` by
    array_prepare_revert_tac >>
  qexistsl_tac [`Abort Revert_abort post`,`Gf`,`tnf`] >>
  conj_tac >- (gen_tac >> first_assum (irule o SPEC_ALL)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj1_tac >> qexists_tac `post` >> REFL_TAC
QED

Resume abi_decode_array_prepare_width_joint[reload]:
  qabbrev_tac `u = g with vs_inst_idx := LENGTH guard_st.cs_current_insts` >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  drule abi_decode_memory_prefix_shape >> strip_tac >>
  qpat_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _`
    (mp_tac o MATCH_MP allocated_dynarray_prefix_opcodes) >>
  simp_tac bool_ss [EVERY_CONJ] >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
   ~u.vs_halted /\ u.vs_current_bb = guard_st.cs_current_bb /\
   u.vs_inst_idx = LENGTH guard_st.cs_current_insts /\
   u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next /\
   u.vs_memory = s.vs_memory /\ allocas_from lo u` by
    (simp[Abbr `u`] >>
     qpat_assum `g = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     fs[state_frame_def, allocas_from_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qunabbrev_tac `u` >>
     qpat_assum `g = s with vs_vars := _` (fn th => pure_once_rewrite_tac [th]) >>
     pure_rewrite_tac [allocas_below_fmp_def, venom_state_accfupds] >>
     qpat_assum `ctx_has_dalloca _ ==> allocas_below_fmp _`
       (ACCEPT_TAC o REWRITE_RULE [allocas_below_fmp_def])) >>
  qpat_x_assum `g = s with vs_vars := _` (K ALL_TAC) >>
  `!x. not_fresh_at start x ==> lookup_var x u = lookup_var x s /\
       FLOOKUP Gg x = FLOOKUP G x /\ op_taint tng (Var x) = op_taint tn (Var x)` by
    fs[Abbr `u`, lookup_var_def] >>
  `alloca_history fn u` by
    (irule bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_no_alloca_endpoint_history_lower >>
     qexistsl_tac [`s`,`start`,`guard_st`] >> simp[] >>
     fs[inst_extends_def, IS_PREFIX_APPEND]) >>
  `(!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x)` by
    (conj_tac >> rpt strip_tac >> irule not_fresh_at_mono >>
     qexists_tac `origin` >> simp[]) >>
  Q_TAC (fn tm => SUBGOAL_THEN (rhs (concl (DEPTH_CONV BETA_CONV tm))) assume_tac)
    `(^owned_decoder_state) guard_st u Gg tng` >-
    (mp_tac (BETA_RULE (Q.INST [`sa` |-> `start`,`sb` |-> `guard_st`,
      `t` |-> `u`,`G'` |-> `Gg`,`tn'` |-> `tng`]
      bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_owned_scalar_frame_with_history_lower)) >>
     impl_tac >- (qunabbrev_tac `B` >> asm_simp_tac bool_ss [] >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `!obs. fn_has_code start guard_st obs ==> gas_path ctx obs s 0 (OK u)` by
    (rpt strip_tac >> simp[Abbr `u`] >>
     irule abi_decode_finite_success_observed >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`emitted_insts start guard_st`,`start`] >>
     fs[EVERY_CONJ, LENGTH_NIL, FILTER_EQ_NIL, inst_extends_def]) >>
  `abi_decode_ptr_window Gg tng u sp (n2w (B+off)) 32` by
    (Q.UNDISCH_TAC `abi_decode_ptr_window Gg tng g sp (n2w (B+off)) (h-off)` >>
     simp[abi_decode_ptr_window_def, Abbr `u`, lookup_var_def] >>
     strip_tac >-
       (irule reasonCopySourcePtrTheory.ptr_covers_mono >>
        qexists_tac `h-off` >> asm_simp_tac bool_ss [] >> decide_tac) >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `(!x. not_fresh_at start x ==> not_fresh_at guard_st x) /\
   local_ptrs_reserved ce guard_st` by
    (conj_tac >- (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `start` >> simp[]) >>
     irule local_ptrs_reserved_next_var >> qexists_tac `start` >> simp[]) >>
  `not_fresh_at guard_st input /\
   (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at guard_st x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at guard_st x)` by simp[] >>
  `?cv. cnt = Var cv` by metis_tac[emitted_insts_emit_op] >>
  qpat_x_assum `cnt = Var cv` SUBST_ALL_TAC >>
  `B+off+32 <= u.vs_alloca_next` by (simp[] >> decide_tac) >>
  qpat_assum `abi_decode_ptr_window Gg tng u sp _ 32`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [abi_decode_ptr_window_def]) >>
  mp_tac (BETA_RULE (Q.INST [`sa` |-> `guard_st`, `sb` |-> `reload_st`,
    `s` |-> `u`, `G` |-> `Gg`, `tn` |-> `tng`, `counter` |-> `sp`,
    `out` |-> `cv`, `a` |-> `n2w (B+off)`] abi_decode_loop_counter_load_exact)) >>
  impl_tac >- (asm_rewrite_tac[] >> simp[w2n_n2w]) >>
  disch_then (qx_choosel_then [`loaded`,`Gw`,`tnw`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "store"
QED

val array_prepare_shrink_store_tac =
  strip_tac >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> irule LESS_EQ_TRANS >> qexists_tac `d+width` >>
  asm_simp_tac bool_ss [LE_ADD_LCANCEL]

Resume abi_decode_array_prepare_width_joint[store]:
  qpat_assum `emit_op MLOAD [Var sp] guard_st = (Var cv,reload_st)`
    (mp_then Any (qx_choose_then `out` (map_every assume_tac o CONJUNCTS)) emit_op_facts) >>
  `out = cv` by fs[] >> qpat_x_assum `out = cv` SUBST_ALL_TAC >>
  `(!x. not_fresh_at start x ==> not_fresh_at reload_st x) /\
    local_ptrs_reserved ce reload_st` by
    (conj_tac >- (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `start` >> simp[]) >>
     irule local_ptrs_reserved_next_var >> qexists_tac `start` >> simp[]) >>
  `(!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at reload_st x) /\
    (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at reload_st x)` by simp[] >>
  `!x. not_fresh_at start x ==> lookup_var x loaded = lookup_var x s /\
       FLOOKUP Gw x = FLOOKUP G x /\ op_taint tnw (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> simp[]) >>
  `output_base+output_cap <= s.vs_alloca_next` by
    (irule allocaSiteResourceTheory.alloca_site_registered_below >>
     conj_tac >- first_assum ACCEPT_TAC >> qexists_tac `output_id` >> simp[]) >>
  `32 <= type_memory_size (ArrayTV tv (Dynamic maxn))` by
    simp[valueEncodingTheory.type_memory_size_def] >>
  `d+32 <= output_base+output_cap /\ d+32 <= loaded.vs_alloca_next /\
   d < dimword (:256) /\ w2n (n2w d:256 word) = d` by (simp[] >> decide_tac) >>
  `lookup_var dst loaded = SOME (n2w d) /\ ptr_covers Gw tnw dst loaded 32` by
    (conj_tac >- simp[] >>
     irule reasonCopySourcePtrTheory.ptr_covers_mono >>
     qexists_tac `type_memory_size (ArrayTV tv (Dynamic maxn))` >> simp[] >>
     irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> simp[]) >>
  `eval_operand (Var cv) loaded = SOME (n2w n)` by
    fs[Abbr `n`, GSYM mem_word_at_eq_mload, w2n_n2w] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp loaded` by
    (Q.UNDISCH_TAC `ctx_has_dalloca ctx ==> allocas_below_fmp u` >>
     asm_simp_tac bool_ss [allocas_below_fmp_def] >> tautLib.TAUT_TAC) >>
  Q.SUBGOAL_THEN `(B + LENGTH input_bytes <= d \/ d+32 <= B) /\
    EVERY (\(aid,p,b,k,bytes). b+k <= d \/ d+32 <= b) live /\
    EVERY (\(b,bytes). b+LENGTH bytes <= d \/ d+32 <= b) protected`
    (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >-
    (qabbrev_tac `width = type_memory_size (ArrayTV tv (Dynamic maxn))` >>
     conj_tac >-
       (Q.UNDISCH_TAC `B+LENGTH input_bytes <= d \/
          d+width <= B` >> array_prepare_shrink_store_tac) >>
     conj_tac
     >- (irule EVERY_MONOTONIC >>
         qexists_tac `\(aid,q,b,k,bytes). b+k <= d \/ d+width <= b` >>
         conj_tac >-
           (qx_gen_tac `slot` >> PairCases_on `slot` >>
            simp_tac bool_ss [pairTheory.UNCURRY] >> array_prepare_shrink_store_tac) >>
         first_assum ACCEPT_TAC)
     >> (irule EVERY_MONOTONIC >>
         qexists_tac `\(b,bytes). b+LENGTH bytes <= d \/ d+width <= b` >>
         conj_tac >-
           (Cases >> simp_tac bool_ss [pairTheory.UNCURRY] >> array_prepare_shrink_store_tac) >>
         first_assum ACCEPT_TAC)) >>
  Q_TAC (fn tm => SUBGOAL_THEN (rhs (concl (DEPTH_CONV BETA_CONV tm))) assume_tac)
    `(^prepare_origin) loaded` >-
    (irule abi_decode_input_origin_transport >> qexistsl_tac [`s`,`start`] >>
     simp[Abbr `B`]) >>
  mp_tac (BETA_RULE (Q.INST [`sa` |-> `reload_st`, `sb` |-> `header_st`,
    `s` |-> `loaded`, `G` |-> `Gw`, `tn` |-> `tnw`, `value` |-> `Var cv`,
    `dw` |-> `n2w d`, `w` |-> `n2w n`] abi_decode_owned_word_store_observed_exact)) >>
  impl_tac >-
    (qunabbrev_tac `B` >>
     Q.UNDISCH_TAC `w2n (n2w d:256 word) = d` >>
     disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`t`,`Gf`,`tnf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`OK t`,`Gf`,`tnf`] >>
  conj_tac >-
    (gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gg`,`u`,`tng`] >>
     conj_tac >- simp[Abbr `u`, IgnAsm `t = _`] >>
     irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gw`,`loaded`,`tnw`] >>
     simp[IgnAsm `t = _`]) >>
  conj_tac >-
    (qx_gen_tac `obs` >> strip_tac >>
     `fn_has_code start guard_st obs /\ fn_has_code guard_st reload_st obs /\
       fn_has_code reload_st header_st obs` by simp[] >>
     irule (SRULE [] (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_then)) >>
     qexists_tac `u` >> conj_tac >- simp[] >>
     irule (SRULE [] (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_then)) >>
     qexists_tac `loaded` >> simp[IgnAsm `t = _`]) >>
  disj2_tac >> qexistsl_tac [`t`,`n`,`cv`] >>
  suspend "finish"
QED

Resume abi_decode_array_prepare_width_joint[finish]:
  `!x. not_fresh_at start x ==> lookup_var x t = lookup_var x s /\
       FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> simp[IgnAsm `t = _`]) >>
  `header_st.cs_next_var = reload_st.cs_next_var` by
    (drule emitted_insts_emit_void >> simp[]) >>
  `start.cs_next_var <= header_st.cs_next_var` by simp[] >>
  `(!x. not_fresh_at start x ==> not_fresh_at header_st x) /\
    local_ptrs_reserved ce header_st` by
    (conj_tac >- (rpt strip_tac >> irule not_fresh_at_mono >> qexists_tac `start` >> simp[]) >>
     irule local_ptrs_reserved_next_var >> qexists_tac `start` >> simp[]) >>
  `abi_decoder_operand_live header_st.cs_next_var (Var sp) /\
    abi_decoder_operand_live header_st.cs_next_var (Var hp)` by
    (conj_tac >> irule abi_decoder_operand_live_mono >> qexists_tac `start.cs_next_var` >> simp[]) >>
  `not_fresh_at header_st cv` by
    (irule not_fresh_at_mono >> qexists_tac `reload_st` >> simp[]) >>
  `eval_operand (Var cv) t = SOME (n2w n) /\ op_prov Gf (Var cv) = NONE /\
    op_taint tnf (Var cv) = {}` by
    (qpat_assum `!x. not_fresh_at reload_st x ==> lookup_var x t = _ /\ _`
       (qspec_then `cv` mp_tac) >>
     Q.UNDISCH_TAC `eval_operand (Var cv) loaded = SOME (n2w n)` >>
     Q.UNDISCH_TAC `op_prov Gw (Var cv) = NONE` >>
     PURE_REWRITE_TAC [eval_operand_def, op_prov_def] >>
     asm_simp_tac bool_ss [] >> tautLib.TAUT_TAC) >>
  `ptr_covers Gf tnf dst t (type_memory_size (ArrayTV tv (Dynamic maxn)))` by
    (irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     qexistsl_tac [`G`,`s`,`tn`] >> simp[IgnAsm `t = _`]) >>
  `allocas_from lo t` by
    (qpat_assum `_ = mstore _ _ _ with vs_inst_idx := _` SUBST1_TAC >>
     Q.UNDISCH_TAC `allocas_from lo s` >>
     asm_simp_tac bool_ss [allocas_from_def, mstore_def, LET_THM, venom_state_accfupds]) >>
  `mem_word_at d t.vs_memory = n2w n` by
    (qpat_assum `t = _` SUBST1_TAC >> simp[mstore_mem_word_at_same]) >>
  `off+32 <= LENGTH input_bytes` by
    (irule LESS_EQ_TRANS >> qexists_tac `h` >> asm_simp_tac bool_ss [] >>
     irule LESS_EQ_TRANS >> qexists_tac `off+32+n*stride` >> simp[]) >>
  `mem_word_at (B+off) t.vs_memory = n2w n` by
    (qpat_assum `t = _` SUBST1_TAC >> PURE_REWRITE_TAC [venom_state_accfupds] >>
     Q.UNDISCH_TAC `w2n (n2w d:256 word) = d` >>
     disch_then (fn th => PURE_REWRITE_TAC [th]) >>
     Q.SUBGOAL_THEN `B+off+32 <= d \/ d+32 <= B+off` assume_tac >-
       (Q.UNDISCH_TAC `B+LENGTH input_bytes <= d \/ d+32 <= B` >>
        strip_tac >-
          (disj1_tac >> irule LESS_EQ_TRANS >> qexists_tac `B+LENGTH input_bytes` >>
           asm_simp_tac bool_ss [GSYM ADD_ASSOC, LE_ADD_LCANCEL]) >>
        disj2_tac >> irule LESS_EQ_TRANS >> qexists_tac `B` >> simp[]) >>
     qspecl_then [`B+off`,`d`,`n2w n`,`loaded`] mp_tac mstore_mem_word_at_disjoint >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then SUBST1_TAC >> qunabbrev_tac `n` >>
     PURE_REWRITE_TAC [GSYM mem_word_at_eq_mload, n2w_w2n] >> asm_simp_tac bool_ss []) >>
  `tnf.t_mem SUBSET tn.t_mem` by fs[] >>
  `!i. i < lo ==> mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory /\
       (i IN tnf.t_mem ==> i IN tn.t_mem)` by
    (rpt strip_tac
     >- (`i+1 <= d` by
           (irule LESS_EQ_TRANS >> qexists_tac `output_base` >>
            asm_simp_tac bool_ss [] >>
            irule LESS_EQ_TRANS >> qexists_tac `lo` >>
            asm_simp_tac bool_ss [GSYM ADD1, GSYM LESS_EQ]) >>
         qpat_assum `t = _` SUBST1_TAC >>
         simp[mstore_mem_bytes_at_disjoint])
     >> fs[pred_setTheory.SUBSET_DEF]) >>
  `b = ib /\ sz = isz` by
    (Q.UNDISCH_TAC `FLOOKUP G sp = SOME (b,sz)` >>
     asm_simp_tac bool_ss [optionTheory.SOME_11, pairTheory.PAIR_EQ]) >>
  `off+32+n*stride <= LENGTH input_bytes` by
    (irule LESS_EQ_TRANS >> qexists_tac `h` >> asm_simp_tac bool_ss []) >>
  BETA_TAC >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `t = mstore _ _ _ with vs_inst_idx := _`
    (fn th => RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th]) >> PURE_ONCE_REWRITE_TAC [th]) >>
  Q.UNDISCH_TAC `w2n (n2w d:256 word) = d` >>
  disch_then (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th, venom_state_accfupds]) >>
    PURE_REWRITE_TAC [th]) >>
  qunabbrev_tac `B` >>
  qpat_x_assum `Gf = Gw` SUBST_ALL_TAC >>
  asm_simp_tac bool_ss [venom_state_accfupds, eval_operand_def,
    abi_decode_end_operand_def, op_prov_def, operand_case_def, pred_setTheory.IN_DIFF] >>
  rpt strip_tac >> asm_simp_tac bool_ss []
  >~ [`?x. P x`] >-
    (qexistsl_tac [`sp`, `hp`, `ib`, `isz`] >> asm_simp_tac bool_ss [])
  >> first_assum (fn th => drule_all th >> disch_then ACCEPT_TAC)
QED

Finalise abi_decode_array_prepare_width_joint
