Theory abiEncoderWindowJoint
Ancestors
  abiEncodeValuesPhases[qualified,ignore_grammar]
  exprSimAbiEncodeSemantic[qualified,ignore_grammar]
  abiEncoderInputFrame gasOriginPtrLabels[qualified,ignore_grammar]
  abiEncoderMemory abiEncoderChildContext abiEncoderAddressReach abiEncoderMemberCode abiEncoderComplexPrefix
  exprSimAbiEncodeFramedBuiltin[qualified,ignore_grammar] abiEncoderWindowArray[qualified,ignore_grammar]
  abiDecoderSingletonTyped[qualified,ignore_grammar] abiEncoderInput
  abiEncoderProps[qualified,ignore_grammar]
  fragGasOriginPtrLoop[qualified,ignore_grammar]
  abiEncoderWindowJointPhases
  abiEncoderWindowComplex abiEncoderWindowStructuralMembers abiEncoderWindowMembers
  abiEncoderWindowChild abiEncoderWindowPhase
  abiEncoderRegisteredEffect
  abiEncoderBufferFrame abiEncoderInput abiCanonicalWindows valueEncodingDefs
  abiEncoderComplexCode abiEncoderMemberCode abiEncoderChildCode
  exprSimAbiEncodeExecFrame
  robustCopyTransportPtr
  stmtAppendStorageRunPtr venomInstProofs
  fragExecMem ptrSafeRun instIdxIndep emitHelper
  unitTransformDefs memSafeRun decoderGhostFramePtr
  exprSimAbiEncodeFramedArrayBody
  fragGasOriginPtr fragExecPtr ptrDiscipline
  emitHelperProps freshWrites compileEnv
  abiEncoderWindowJointComplex abiEncoderWindowJointArray abiEncoderWindowJointLeaves abiEncoderAdmissible
  abiEncoderWindowArrayLayout pair
  exprSimAbiEncodeFramedLeaves abiBytesEncoderJointGhost
  abiEncoderWindowBytesMem abiEncoderWindowBytes abiEncoderWindowSequence
  abiEncoderWindowContract abiEncoderWindow abiEncoderRounding abiEncoderBytes
  abiBytestringCode representationCleanPtr reasonCopySourcePtr
  fragGasSeqPtr bodyPtrDefs ptrSafetyTransport ghostPcTransportPtr
  exprLoweringProps loweringStateRelDefs memoryReadProps valueEncodingProps
  fragExec venomExecSemantics venomMemDefs venomState venomInst contractABI
  words list rich_list arithmetic finite_map pred_set

Theorem compile_abi_encode_to_buf_bytes_window_joint:
  compile_abi_encode_to_buf dst src (AbiBytestring maxlen) st = (out,en) /\
  abi_encoder_admissible (AbiBytestring maxlen) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input (AbiBytestring maxlen) at av sb cap mem) /\
  eval_operand src s = SOME (n2w sb) /\
  eval_operand dst s = SOME (n2w d) /\
  op_taint tn src = {} /\ op_taint tn dst = {} /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at st x) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (0 < cap ==>
    sb + cap <= s.vs_alloca_next /\
    venomMemDefs$regions_disjoint (sb,cap) (d,LENGTH (contractABI$enc at av)) /\
    ?p. src = Var p /\ ptr_covers G tn p s cap) /\
  (d + LENGTH (contractABI$enc at av) <= s.vs_alloca_next \/
    (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= d /\
     d + LENGTH (contractABI$enc at av) <= w2n s.vs_fmp)) /\
  (0 < LENGTH (contractABI$enc at av) ==>
    ?p. dst = Var p /\
      ptr_covers G tn p s (LENGTH (contractABI$enc at av))) /\
  (!inst b sz.
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_id IN frag_ids st en /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
    sz = 32 /\
    (0 < cap ==> venomMemDefs$regions_disjoint (sb,cap) (b,sz)) /\
    venomMemDefs$regions_disjoint (d,LENGTH (contractABI$enc at av)) (b,sz)) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_strong_result ctx func st en out at av d s t /\
    abi_encode_exec_frame func s t /\
    op_taint tn' out = {} /\
    (!x. out = Var x ==> not_fresh_at en x) /\
    (!i. d <= i /\ i < d + LENGTH (contractABI$enc at av) ==>
      i NOTIN tn'.t_mem) /\
    (!x. not_fresh_at st x ==>
      FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. (i < d \/ d + LENGTH (contractABI$enc at av) <= i) /\
      (!id b sz. id IN window_alloca_sites func (frag_ids st en) /\
        FLOOKUP t.vs_allocas id = SOME (b,sz) ==> i < b \/ b + sz <= i) ==>
      (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `abi_encoder_window_input (AbiBytestring maxlen) at av sb cap s.vs_memory` by
    (first_x_assum irule >> simp[mem_agree_outside_def]) >>
  qpat_assum `abi_encoder_window_input _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [abi_encoder_window_bytes_iff]) >>
  qpat_x_assum `av = BytesV bs` SUBST_ALL_TAC >>
  `LENGTH (enc at (BytesV bs)) = 32+contractABI$ceil32 (LENGTH bs)` by
    metis_tac[abi_encoder_bytes_encoding] >>
  `0 < cap /\ 0 < LENGTH (enc at (BytesV bs))` by decide_tac >>
  `sb+cap <= s.vs_alloca_next /\
   regions_disjoint (sb,cap) (d,LENGTH (enc at (BytesV bs))) /\
   (?sp. src = Var sp /\ ptr_covers G tn sp s cap) /\
   (?dp. dst = Var dp /\ ptr_covers G tn dp s (LENGTH (enc at (BytesV bs))))` by
    metis_tac[] >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    mem_word_at sb mem = n2w (LENGTH bs) /\
    mem_bytes_at (sb+32) (LENGTH bs) mem = bs` by
    (gen_tac >> strip_tac >>
     qpat_assum `!mem. _ ==> abi_encoder_window_input _ _ _ _ _ mem`
       (qspec_then `mem` mp_tac) >>
     qpat_assum `mem_agree_outside tn.t_mem s.vs_memory mem` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     gvs[abi_encoder_window_bytes_iff]) >>
  `!i. sb <= i /\ i < sb+32 ==> i NOTIN tn.t_mem` by
    (mp_tac (Q.SPECL [`tn.t_mem`, `s.vs_memory`, `sb`,
       `n2w (LENGTH (bs:8 word list)):256 word`] robust_mem_word_at_clean) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  `!i. sb+32 <= i /\ i < sb+32+LENGTH bs ==> i NOTIN tn.t_mem` by
    (mp_tac (Q.SPECL [`tn.t_mem`, `s.vs_memory`, `sb+32`,
       `LENGTH (bs:8 word list)`, `bs:8 word list`] robust_mem_bytes_at_clean) >>
     impl_tac >- metis_tac[] >> simp[]) >>
  `!i. sb <= i /\ i < sb+32+LENGTH bs ==> i NOTIN tn.t_mem` by
    (rpt strip_tac >> Cases_on `i < sb+32` >> metis_tac[NOT_LESS]) >>
  `s.vs_alloca_next < dimword (:256)` by metis_tac[alloca_room_next_lt] >>
  `LENGTH bs <= contractABI$ceil32 (LENGTH bs)` by
    metis_tac[abi_encoder_ceil32_bounds] >>
  `w2n s.vs_fmp < dimword (:256)` by simp[w2n_lt] >>
  `d + LENGTH (enc at (BytesV bs)) < dimword (:256)` by
    (qpat_assum `_ \/ _` mp_tac >> decide_tac) >>
  `sb < dimword (:256) /\ d < dimword (:256) /\
   LENGTH bs+31 < dimword (:256) /\
   d+contractABI$ceil32 (LENGTH bs) < dimword (:256) /\
   32+LENGTH bs < dimword (:256) /\
   sb+32+LENGTH bs <= s.vs_alloca_next /\
   sb+32+LENGTH bs < dimword (:256) /\
   d+32+contractABI$ceil32 (LENGTH bs) < dimword (:256)` by decide_tac >>
  `mload sb s = n2w (LENGTH bs) /\ read_memory (sb+32) (LENGTH bs) s = bs` by
    metis_tac[mem_word_at_eq_mload, read_memory_eq_mem_bytes_at] >>
  `regions_disjoint (sb,32+LENGTH bs) (d,32+contractABI$ceil32 (LENGTH bs))` by
    (qpat_assum `regions_disjoint (sb,cap) _` mp_tac >>
     qpat_assum `LENGTH (enc at (BytesV bs)) = _` mp_tac >>
     qpat_assum `32+LENGTH bs <= cap` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     qpat_assum `LENGTH (enc at (BytesV bs)) = _`
       (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
     fs[regions_disjoint_def, Excl "enc_def"] >> decide_tac) >>
  `d + 32 + contractABI$ceil32 (LENGTH bs) <= s.vs_alloca_next \/
   (ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= d /\
    d + 32 + contractABI$ceil32 (LENGTH bs) <= w2n s.vs_fmp)` by
    (qpat_assum `_ \/ _` mp_tac >>
     qpat_assum `LENGTH (enc at (BytesV bs)) = _` (fn th => pure_rewrite_tac[th]) >>
     decide_tac) >>
  mp_tac (Q.INST [`st'` |-> `en`, `av` |-> `BytesV (bs:8 word list)`]
    (SPEC_ALL abi_encode_framed_bytes_endpoint)) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >> strip_tac >>
  rename1 `window_seq st en s raw` >>
  `run_inst_seq (emitted_insts st en) s = OK raw` by
    (qpat_assum `window_seq st en s raw` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp_tac bool_ss [window_seq_def]) >>
  qpat_x_assum `src = Var sp` SUBST_ALL_TAC >>
  qpat_x_assum `dst = Var dp` SUBST_ALL_TAC >>
  `ptr_covers G tn sp s (32+LENGTH bs)` by
    (irule reasonCopySourcePtrTheory.ptr_covers_mono >>
     qexists_tac `cap` >> asm_rewrite_tac[]) >>
  `ptr_covers G tn dp s (32+contractABI$ceil32 (LENGTH bs))` by metis_tac[] >>
  `not_fresh_at st sp /\ not_fresh_at st dp` by metis_tac[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s /\ _`
      (fn th => ACCEPT_TAC (DISCH (fst (dest_imp (concl th)))
        (CONJUNCT1 (UNDISCH th)))) >>
  `w2n (n2w sb : 256 word) = sb /\ w2n (n2w d : 256 word) = d` by
    simp[w2n_n2w, LESS_MOD] >>
  mp_tac (Q.INST [`dst` |-> `Var dp`, `src` |-> `Var sp`,
    `cnt` |-> `LENGTH (bs:8 word list)`, `db` |-> `d`, `sb` |-> `sb`,
    `ctx` |-> `ctx:venom_context`, `final` |-> `en`] (SPEC_ALL window_bytes_mem_checks)) >>
  (impl_tac >- (asm_rewrite_tac[] >> metis_tac[])) >>
  disch_then (assume_tac o CONJUNCT2) >>
  mp_tac (Q.INST [`src` |-> `sp:string`, `dst` |-> `dp:string`,
    `p` |-> `(n2w sb : 256 word)`, `q` |-> `(n2w d : 256 word)`]
    (SPEC_ALL bytes_encoder_joint_ghosts)) >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  drule compile_abi_bytestring_code >> strip_tac >>
  `!x. out = Var x ==> not_fresh_at en x` by
    (qpat_assum `out = Var (EL 8 _)` mp_tac >>
     qpat_assum `en.cs_next_var = st.cs_next_var+9` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[compiler_var_names_EL, not_fresh_at_def]) >>
  `FILTER (\i. i.inst_opcode = GAS) (emitted_insts st en) = []` by
    (qpat_assum `emitted_insts st en = _` (fn th => rewrite_tac[th]) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac (bool_ss ++ numSimps.REDUCE_ss)
       [bytestring_encoder_insts_def, listTheory.FILTER,
        emitHelperPropsTheory.mk_inst_opcode,
        venomInstTheory.opcode_EQ_opcode, venomInstTheory.opcode2num_thm]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st en)` by
    (qpat_assum `emitted_insts st en = _` (fn th => rewrite_tac[th]) >>
     MATCH_ACCEPT_TAC bytestring_encoder_straight) >>
  `s.vs_inst_idx + LENGTH (emitted_insts st en) = LENGTH en.cs_current_insts` by
    (qpat_assum `en.cs_current_insts = st.cs_current_insts ++ _` mp_tac >>
     qpat_assum `s.vs_inst_idx = LENGTH st.cs_current_insts` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[LENGTH_APPEND]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts st en) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `fn_has_code st en func` mp_tac >>
     qpat_assum `same_blocks st en` mp_tac >>
     qpat_assum `en.cs_current_insts = st.cs_current_insts ++ _` mp_tac >>
     qpat_assum `s.vs_current_bb = st.cs_current_bb` mp_tac >>
     qpat_assum `s.vs_inst_idx = LENGTH st.cs_current_insts` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac bool_ss [fn_has_code_def, same_blocks_def, IS_PREFIX_APPEND] >>
     rpt strip_tac >> qexists_tac `bb` >>
     asm_rewrite_tac[] >> metis_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND]) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (s,G,tn) []
    (OK (raw with vs_inst_idx := LENGTH en.cs_current_insts),G',tn')` by
    (gen_tac >>
     qpat_assum `!D. inst_seq_ptr F D _ _ _ _ _ _ _ _ _ _`
       (qspec_then `D` assume_tac) >>
     mp_tac (Q.SPECL [`emitted_insts st en`, `s`, `raw`, `G`, `tn`,
       `G'`, `tn'`, `ctx`, `func`, `bb`] (Q.INST [`retaint` |-> `F`] run_inst_seq_gas_origin_ptr_path_mem_safe)) >>
     (impl_tac >- asm_rewrite_tac[]) >>
     qpat_assum `FILTER _ (emitted_insts st en) = []` mp_tac >>
     qpat_assum `s.vs_inst_idx + LENGTH (emitted_insts st en) = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> metis_tac[MAP]) >>
  qexistsl_tac [`raw with vs_inst_idx := LENGTH en.cs_current_insts`, `G'`, `tn'`] >>
  asm_rewrite_tac[] >> rpt strip_tac >> metis_tac[ADD_ASSOC]
QED


val _ = BasicProvers.temp_setsimpset
  (simpLib.set_cond_depth 2 (BasicProvers.srw_ss()));

Theorem window_singleton_cursor[local]:
  emit_op ALLOCA [Lit 32w] st = (cursor,mid) /\
  emit_void MSTORE [cursor;Lit 32w] mid = ((),en) /\
  fn_has_code st en func /\ alloca_inv s /\ alloca_room ctx func s /\
  (!b sz. FLOOKUP s.vs_allocas st.cs_next_id = SOME (b,sz) ==>
    sz = 32 /\ venomMemDefs$regions_disjoint (sb,cap) (b,sz)) /\
  sb + cap <= s.vs_alloca_next /\
  eval_operand (Var src) s = SOME (n2w sb) /\ eval_operand (Var dst) s = SOME (n2w d) /\
  ptr_covers G tn src s cap /\ ptr_covers G tn dst s bound /\
  not_fresh_at st src /\ not_fresh_at st dst /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input ei ct av sb cap mem) /\
  ctx_has_dalloca ctx /\ allocas_below_fmp s /\
  s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?u slot p Gu tu.
    window_phase ctx func st en {st.cs_next_id} [] s u /\
    abi_encode_exec_frame func s u /\
    cursor = Var p /\ not_fresh_at en p /\
    eval_operand cursor u = SOME (n2w slot) /\
    FLOOKUP u.vs_allocas st.cs_next_id = SOME (slot,32) /\
    slot + 32 <= u.vs_alloca_next /\ mem_word_at slot u.vs_memory = 32w /\
    (!i. slot <= i /\ i < slot + 32 ==> i NOTIN tu.t_mem) /\
    ptr_covers Gu tu p u 32 /\
    eval_operand (Var src) u = SOME (n2w sb) /\ eval_operand (Var dst) u = SOME (n2w d) /\
    ptr_covers Gu tu src u cap /\ ptr_covers Gu tu dst u bound /\
    (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
      abi_encoder_window_input ei ct av sb cap mem) /\
    allocas_from lo u /\ lo <= u.vs_alloca_next /\
    tu.t_stor = tn.t_stor /\ tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,Gu,tu)
Proof
  strip_tac >>
  `!b sz. FLOOKUP s.vs_allocas st.cs_next_id = SOME (b,sz) ==> sz = 32` by metis_tac[] >>
  `eval_operand (Lit 32w) s = SOME (32w:bytes32) /\ op_taint tn (Lit 32w) = {} /\
   (!x. Lit 32w = Var x ==> not_fresh_at st x)` by simp[eval_operand_def,op_taint_def] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp)` by simp[] >>
  drule_all window_cursor_init_joint >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`]
    (qx_choose_then `u` (qx_choose_then `slot` (qx_choose_then `p`
      (qx_choose_then `Gu` (qx_choose_then `tu` strip_assume_tac)))))) >>
  `abi_encoder_registered_effect {st.cs_next_id} [] s u /\ window_alloca_growth s u` by
    metis_tac[window_phase_effect,window_phase_resources] >>
  `regions_disjoint (sb,cap) (slot,32)` by
    (irule window_alloca_growth_protected >>
     qexistsl_tac [`st.cs_next_id`,`{st.cs_next_id}`,`s`,`u`] >>
     simp[] >> metis_tac[abi_encoder_registered_effect_allocated]) >>
  `mem_bytes_at sb cap u.vs_memory = mem_bytes_at sb cap s.vs_memory` by
    (irule window_alloca_growth_frame >> asm_rewrite_tac[] >> qexistsl_tac [`{st.cs_next_id}`,`[]`] >>
     simp[] >> metis_tac[]) >>
  `p = STRING #"%" (toString st.cs_next_var)` by
    (drule emitted_insts_emit_op >> simp[]) >>
  `!x. not_fresh_at st x ==> p <> x` by
    (rpt strip_tac >> fs[not_fresh_at_def] >> metis_tac[LESS_EQ_REFL]) >>
  `!x. not_fresh_at st x ==>
    FLOOKUP Gu x = FLOOKUP G x /\ op_taint tu (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> `p <> x` by metis_tac[] >>
     qpat_x_assum `p = STRING _ _` kall_tac >>
     simp[op_taint_def,FLOOKUP_UPDATE]) >>
  `!x w. not_fresh_at st x /\ lookup_var x s = SOME w ==> lookup_var x u = SOME w` by
    metis_tac[window_phase_vars] >>
  `ptr_covers Gu tu src u cap /\ ptr_covers Gu tu dst u bound` by
    (fs[ptr_covers_def] >> metis_tac[]) >>
  `eval_operand (Var src) u = SOME (n2w sb) /\ eval_operand (Var dst) u = SOME (n2w d)` by
    metis_tac[eval_operand_def] >>
  qexistsl_tac [`u`,`slot`,`p`,`Gu`,`tu`] >> asm_rewrite_tac[] >>
  conj_tac >- simp[] >>
  `!i. i < cap ==> (sb+i IN tu.t_mem <=> sb+i IN tn.t_mem)` by
    (rpt strip_tac >> fs[regions_disjoint_def] >>
     `~(slot <= sb+i /\ sb+i < slot+32)` by decide_tac >> simp[]) >>
  rpt strip_tac >>
  qspecl_then [`tn.t_mem`,`tu.t_mem`,`s.vs_memory`,`u.vs_memory`,`sb`,`sb`,`cap`,`mem`]
    mp_tac copied_window_agree_witness >>
  (impl_tac >- asm_rewrite_tac[]) >> strip_tac >>
  irule abi_encoder_window_input_mem_agree >> goal_assum (drule_at Any) >>
  first_assum irule >> first_assum ACCEPT_TAC
QED

Theorem window_singleton_addresses[local]:
  emit_op ADD [Var src;Lit 0w] st = (child,mid) /\
  abi_encode_child_prefix (Var dst) 0 (Var dp) mid = (ops,en) /\
  fn_has_code st mid func /\ fn_has_code mid en func /\
  eval_operand (Var src) s = SOME (n2w sb) /\ eval_operand (Var dst) s = SOME (n2w d) /\
  eval_operand (Var dp) s = SOME (n2w slot) /\
  not_fresh_at st dst /\ not_fresh_at st dp /\
  ptr_covers G tn src s cap /\ ptr_covers G tn dst s (32+n) /\ ptr_covers G tn dp s 32 /\
  sb + cap <= s.vs_alloca_next /\ slot + 32 <= s.vs_alloca_next /\
  mem_word_at slot s.vs_memory = 32w /\
  (!i. slot <= i /\ i < slot + 32 ==> i NOTIN tn.t_mem) /\
  alloca_inv s /\ alloca_room ctx func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ctx_has_dalloca ctx /\ allocas_below_fmp s /\ w2n s.vs_initial_fmp <= d /\
  d + (32+n) <= w2n s.vs_fmp /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn' sp hp cp.
    window_phase ctx func st en {} [] s t /\ abi_encode_exec_frame func s t /\
    child = Var sp /\ FST ops = Var hp /\ SND (SND ops) = Var cp /\
    eval_operand child t = SOME (n2w sb) /\
    eval_operand (FST ops) t = SOME (n2w d) /\
    eval_operand (FST (SND ops)) t = SOME 32w /\
    eval_operand (SND (SND ops)) t = SOME (n2w (d+32)) /\
    (!x. child = Var x \/ FST ops = Var x \/ FST (SND ops) = Var x \/
      SND (SND ops) = Var x \/ Var dp = Var x ==> not_fresh_at en x) /\
    op_taint tn' (FST (SND ops)) = {} /\
    ptr_covers G' tn' sp t cap /\ ptr_covers G' tn' hp t 32 /\
    ptr_covers G' tn' cp t n /\ ptr_covers G' tn' dp t 32 /\
    t.vs_memory = s.vs_memory /\ allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
       ptr_covers G' tn' p t k) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
    tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  `0+cap <= cap` by simp[] >>
  drule_all (Q.INST [`off` |-> `0`,`n` |-> `cap`,`PG` |-> `PG`,`explicit` |-> `explicit`]
    abiEncodeValuesPhasesTheory.abi_encode_values_head_address) >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `sp` (qx_choose_then `u`
    (qx_choose_then `Gu` (qx_choose_then `tu` strip_assume_tac))))) >>
  drule_all window_phase_resources >> strip_tac >>
  drule_all window_phase_control >> strip_tac >>
  `!x w. not_fresh_at st x /\ lookup_var x s = SOME w ==> lookup_var x u = SOME w` by
    metis_tac[window_phase_vars] >>
  `eval_operand (Var dst) u = SOME (n2w d) /\ eval_operand (Var dp) u = SOME (n2w slot) /\
    ptr_covers Gu tu dst u (32+n) /\ ptr_covers Gu tu dp u 32` by
    (fs[eval_operand_def,ptr_covers_def] >> metis_tac[]) >>
  `st.cs_next_var <= mid.cs_next_var /\ mid.cs_next_var <= en.cs_next_var` by
    (drule emitted_insts_emit_op >> drule abi_encode_child_prefix_shape >> simp[]) >>
  `not_fresh_at mid dst /\ not_fresh_at mid dp` by metis_tac[not_fresh_at_mono] >>
  `allocas_from lo u` by
    (fs[allocas_from_def,window_phase_def,abi_encoder_registered_effect_def] >> metis_tac[]) >>
  `s.vs_alloca_next <= u.vs_alloca_next` by fs[window_alloca_growth_def] >>
  `lo <= u.vs_alloca_next /\ slot + 32 <= u.vs_alloca_next` by decide_tac >>
  `!i. slot <= i /\ i < slot + 32 ==> i NOTIN tu.t_mem` by metis_tac[] >>
  `0 + 32 <= 32+n /\ 32 <= 32+n /\ mem_word_at slot u.vs_memory = n2w 32` by simp[] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
   (d+(32+n) <= u.vs_alloca_next \/ (ctx_has_dalloca ctx /\
     w2n u.vs_initial_fmp <= d /\ d+(32+n) <= w2n u.vs_fmp))` by
    (fs[abi_encode_exec_frame_def,exprSimAbiEncodeSemanticTheory.abi_encode_semantic_obs_fields,
        allocas_below_fmp_def,window_phase_def,abi_encoder_registered_effect_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`off` |-> `32`,`st` |-> `mid`,`s` |-> `u`,`G` |-> `Gu`,
    `tn` |-> `tu`,`ho` |-> `0`,`bound` |-> `32+n`] window_child_prefix_joint) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `t` (qx_choose_then `Gv` (qx_choose_then `tv`
    (qx_choose_then `hp` (qx_choose_then `childp` strip_assume_tac))))) >>
  `window_phase ctx func st en {} [] s t` by
    (irule window_phase_chain >> qexistsl_tac [`{}`,`[]`,`mid`,`{}`,`[]`,`u`] >> simp[]) >>
  `abi_encode_exec_frame func s t` by metis_tac[abi_encode_exec_frame_trans] >>
  `ptr_covers Gv tv sp t cap /\ ptr_covers Gv tv dp t 32` by
    (fs[ptr_covers_def] >> metis_tac[window_phase_vars]) >>
  `eval_operand (Var sp) t = SOME (n2w sb)` by
    (irule window_phase_operand >> qexistsl_tac [`ctx`,`en`,`func`,`{}`,`[]`,`u`,`mid`] >> simp[] >> gvs[]) >>
  `!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
     ptr_covers Gv tv p t k` by
    (rpt strip_tac >> irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     goal_assum (drule_at Any) >>
     `not_fresh_at mid p` by (irule not_fresh_at_mono >> qexists_tac `st` >> simp[]) >>
     `lookup_var p t = SOME w` by metis_tac[window_phase_vars] >>
     simp[]) >>
  qexistsl_tac [`t`,`Gv`,`tv`,`sp`,`hp`,`childp`] >> fs[] >>
  rpt conj_tac >>
  FIRST [simp[] >> NO_TAC,
    (qpat_assum `ptr_covers Gv tv childp t _` mp_tac >> simp[]) >> NO_TAC,
    (gen_tac >> strip_tac >>
     FIRST [irule not_fresh_at_mono >> qexists_tac `mid` >> fs[] >> NO_TAC,
            qpat_assum `!x. _ ==> not_fresh_at en x` irule >> fs[]]) >> NO_TAC,
    gen_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
    qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]]
QED

Theorem window_singleton_payload[local]:
  compile_abi_encode_to_buf (Var cpv) (Var sp) (AbiBytestring maxlen) st = (len,en) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input (AbiBytestring maxlen) ct (BytesV bs) sb cap mem) /\
  eval_operand (Var sp) s = SOME (n2w sb) /\ eval_operand (Var cpv) s = SOME (n2w (d+32)) /\
  eval_operand (Var hd) s = SOME (n2w d) /\ eval_operand (Var dp) s = SOME (n2w slot) /\
  eval_operand offset s = SOME 32w /\ op_taint tn offset = {} /\
  (!x. Var sp = Var x \/ Var cpv = Var x \/ Var hd = Var x \/ Var dp = Var x \/
    offset = Var x ==> not_fresh_at st x) /\
  ptr_covers G tn sp s cap /\ ptr_covers G tn cpv s (LENGTH (enc ct (BytesV bs))) /\
  ptr_covers G tn hd s 32 /\ ptr_covers G tn dp s 32 /\
  FLOOKUP s.vs_allocas site = SOME (slot,32) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  alloca_inv s /\ alloca_room ctx func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ctx_has_dalloca ctx /\ allocas_below_fmp s /\
  s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp /\
  w2n s.vs_initial_fmp <= d /\ d+32+LENGTH (enc ct (BytesV bs)) <= w2n s.vs_fmp /\
  sb + cap <= s.vs_alloca_next /\
  (!i b sz. i IN window_alloca_sites func (frag_ids st en) /\
    FLOOKUP s.vs_allocas i = SOME (b,sz) ==>
    sz = 32 /\ venomMemDefs$regions_disjoint (sb,cap) (b,sz)) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_phase ctx func st en (window_alloca_sites func (frag_ids st en))
      [(d+32,LENGTH (enc ct (BytesV bs)))] s t /\ abi_encode_exec_frame func s t /\
    eval_operand (Var hd) t = SOME (n2w d) /\ eval_operand (Var dp) t = SOME (n2w slot) /\
    eval_operand offset t = SOME 32w /\ op_taint tn' offset = {} /\
    eval_operand len t = SOME (n2w (LENGTH (enc ct (BytesV bs)))) /\ op_taint tn' len = {} /\
    (!x. Var hd = Var x \/ Var dp = Var x \/ offset = Var x \/
      len = Var x ==> not_fresh_at en x) /\
    ptr_covers G' tn' hd t 32 /\ ptr_covers G' tn' dp t 32 /\
    FLOOKUP t.vs_allocas site = SOME (slot,32) /\
    (!i b sz. i IN window_alloca_sites func (frag_ids st en) /\
      FLOOKUP t.vs_allocas i = SOME (b,sz) ==> sz=32) /\
    mem_bytes_at (d+32) (LENGTH (enc ct (BytesV bs))) t.vs_memory = enc ct (BytesV bs) /\
    (!i. d+32 <= i /\ i < d+32+LENGTH (enc ct (BytesV bs)) ==> i NOTIN tn'.t_mem) /\
    allocas_from lo t /\ lo <= t.vs_alloca_next /\
    (!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
       ptr_covers G' tn' p t k) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  `s.vs_alloca_next <= w2n s.vs_initial_fmp` by decide_tac >>
  `op_taint tn (Var sp) = {} /\ op_taint tn (Var cpv) = {}` by fs[ptr_covers_def] >>
  mp_tac (Q.INST [`sb` |-> `sb`,`d` |-> `d+32`,`out` |-> `len`,`at` |-> `ct`,
    `av` |-> `BytesV (bs:8 word list)`,`src` |-> `Var sp`,`dst` |-> `Var cpv`]
    compile_abi_encode_to_buf_bytes_window_joint) >>
  (impl_tac >-
    (asm_rewrite_tac[abi_encoder_admissible_def] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, (simp[] >> metis_tac[]) >> NO_TAC,
       (fs[regions_disjoint_def] >> decide_tac),
       (rpt gen_tac >> strip_tac >>
        `sz=32 /\ regions_disjoint (sb,cap) (b,sz)` by
          (qpat_assum `!i b sz. i IN _ /\ _ ==> _` (qspecl_then [`inst.inst_id`,`b`,`sz`] mp_tac) >>
           simp[window_alloca_sites_def] >> metis_tac[]) >>
        `b+sz <= w2n s.vs_initial_fmp` by (fs[allocas_below_fmp_def] >> metis_tac[]) >>
        asm_rewrite_tac[] >> simp[regions_disjoint_def])])) >>
  disch_then (qx_choose_then `t` (qx_choose_then `Gv` (qx_choose_then `tv` strip_assume_tac))) >>
  drule window_phase_strong_result >> strip_tac >>
  `!i b sz. i IN window_alloca_sites func (frag_ids st en) /\
      FLOOKUP t.vs_allocas i = SOME (b,sz) ==> sz=32` by
    (qpat_assum `window_strong_result _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [window_strong_result_def])) >>
  drule window_strong_result_public >> disch_then (strip_assume_tac o MATCH_MP abi_encoder_window_result_output) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by
    (qpat_assum `!D. gas_origin_ptr_path _ _ _ _ _` (assume_tac o SPEC_ALL) >>
     drule gasOriginPtrLabelsTheory.member_origin_allocas_from >> simp[]) >>
  `FLOOKUP t.vs_allocas site = SOME (slot,32)` by
    metis_tac[window_phase_effect,abi_encoder_registered_effect_allocated] >>
  `!x. not_fresh_at st x ==> not_fresh_at en x` by
    (drule compile_abi_bytestring_code >> strip_tac >> rpt strip_tac >>
     irule not_fresh_at_mono >> qexists_tac `st` >> simp[]) >>
  `!p. not_fresh_at st p /\ ptr_covers G tn p s 32 ==> ptr_covers Gv tv p t 32` by
    (rpt strip_tac >> fs[ptr_covers_def] >> metis_tac[window_phase_vars]) >>
  `!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
     ptr_covers Gv tv p t k` by
    (rpt strip_tac >> irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     goal_assum (drule_at Any) >>
     `lookup_var p t = SOME w` by metis_tac[window_phase_vars] >> simp[]) >>
  `!op w. (!x. op = Var x ==> not_fresh_at st x) /\ eval_operand op s = SOME w ==>
    eval_operand op t = SOME w` by
    (rpt strip_tac >> irule window_phase_operand >> qexistsl_tac
       [`ctx`,`en`,`func`,`window_alloca_sites func (frag_ids st en)`,
        `[(d+32,LENGTH (enc ct (BytesV bs)))]`,`s`,`st`] >> simp[]) >>
  `op_taint tv offset = {}` by (Cases_on `offset` >> fs[op_taint_def] >> metis_tac[]) >>
  qexistsl_tac [`t`,`Gv`,`tv`] >> asm_rewrite_tac[] >> rpt conj_tac >>
  metis_tac[]
QED

Theorem window_singleton_finish[local]:
  abi_encode_child_suffix (Var hptr) (Var dp) offset len st = (ignored,mid) /\
  emit_op MLOAD [Var dp] mid = (out,en) /\
  fn_has_code st mid func /\ fn_has_code mid en func /\
  eval_operand (Var hptr) s = SOME (n2w d) /\ eval_operand (Var dp) s = SOME (n2w slot) /\
  eval_operand offset s = SOME 32w /\ eval_operand len s = SOME (n2w (LENGTH payload)) /\
  (!x. Var hptr = Var x \/ Var dp = Var x \/ offset = Var x \/
    len = Var x ==> not_fresh_at st x) /\
  ptr_covers G tn hptr s 32 /\ ptr_covers G tn dp s 32 /\
  op_taint tn offset = {} /\ op_taint tn len = {} /\
  FLOOKUP s.vs_allocas site = SOME (slot,32) /\
  ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= d /\
  d+32+LENGTH payload <= w2n s.vs_fmp /\
  alloca_inv s /\ alloca_room ctx func s /\ allocas_below_fmp s /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  mem_bytes_at (d+32) (LENGTH payload) s.vs_memory = payload /\
  (!i. d+32 <= i /\ i < d+32+LENGTH payload ==> i NOTIN tn.t_mem) ==>
  ?t G' tn'.
    window_phase ctx func st en {site} [(d,32)] s t /\ abi_encode_exec_frame func s t /\
    eval_operand out t = SOME (n2w (32 + LENGTH payload)) /\
    (!x. out = Var x ==> not_fresh_at en x) /\ op_taint tn' out = {} /\
    mem_bytes_at d (32+LENGTH payload) t.vs_memory = word_to_bytes (32w:bytes32) T ++ payload /\
    (!i. d <= i /\ i < d+32+LENGTH payload ==> i NOTIN tn'.t_mem) /\
    (!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
       ptr_covers G' tn' p t k) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  `slot+32 <= w2n s.vs_initial_fmp` by (fs[allocas_below_fmp_def] >> metis_tac[]) >>
  `slot+32 <= s.vs_alloca_next` by
    (fs[alloca_inv_def,alloca_next_valid_def] >> metis_tac[]) >>
  `regions_disjoint (d,32) (slot,32)` by simp[regions_disjoint_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  mp_tac (Q.INST [`head` |-> `hptr`,`h` |-> `d`,`off` |-> `32`,`n` |-> `LENGTH (payload:8 word list)`,
    `out` |-> `ignored`,`en` |-> `mid`] window_child_suffix_joint) >>
  (impl_tac >- (asm_rewrite_tac[] >> decide_tac)) >>
  disch_then (qx_choose_then `u` (qx_choose_then `Gu` (qx_choose_then `tu` strip_assume_tac))) >>
  drule window_phase_resources >> strip_tac >> drule window_phase_control >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (fs[allocas_below_fmp_def,window_phase_def,abi_encoder_registered_effect_def,
        abi_encode_exec_frame_def,exprSimAbiEncodeSemanticTheory.abi_encode_semantic_obs_fields] >>
     rpt strip_tac >> Cases_on `aid=site` >> gvs[] >> metis_tac[]) >>
  `slot+32 <= u.vs_alloca_next` by (fs[window_alloca_growth_def] >> decide_tac) >>
  `ptr_covers Gu tu dp u 32 /\ eval_operand (Var dp) u = SOME (n2w slot)` by
    (`not_fresh_at st dp` by metis_tac[] >>
     fs[ptr_covers_def,eval_operand_def] >> metis_tac[window_phase_vars]) >>
  `!i. slot <= i /\ i < slot+32 ==> i NOTIN tu.t_mem` by simp[] >>
  drule_all abiEncodeValuesPhasesTheory.abi_encode_values_cursor_load >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `t`
    (qx_choose_then `Gv` (qx_choose_then `tv` strip_assume_tac)))) >>
  `window_phase ctx func st en {site} [(d,32)] s t` by
    (drule abi_encode_child_suffix_shape >> strip_tac >> irule window_phase_chain >>
     qexistsl_tac [`{site}`,`[(d,32)]`,`mid`,`{}`,`[]`,`u`] >> simp[]) >>
  `mem_bytes_at (d+32) (LENGTH payload) u.vs_memory = payload` by
    (asm_rewrite_tac[] >> simp[mstore_mem_bytes_at_disjoint]) >>
  `abi_encode_exec_frame func s t` by metis_tac[abi_encode_exec_frame_trans] >>
  `!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
     ptr_covers Gv tv p t k` by
    (rpt strip_tac >> irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     goal_assum (drule_at Any) >>
     `not_fresh_at mid p` by
       (drule abi_encode_child_suffix_shape >> strip_tac >>
        irule not_fresh_at_mono >> qexists_tac `st` >> simp[]) >>
     `lookup_var p t = SOME w` by metis_tac[window_phase_vars] >>
     simp[]) >>
  qexistsl_tac [`t`,`Gv`,`tv`] >> asm_rewrite_tac[] >>
  rpt conj_tac
  >- (once_rewrite_tac[abi_encoder_mem_split] >>
      qpat_assum `t.vs_memory = _` SUBST1_TAC >>
      rewrite_tac[abi_encoder_word_window] >> rpt AP_TERM_TAC >>
      metis_tac[])
  >- (simp[] >> rpt strip_tac >> Cases_on `i < d+32` >> simp[] >> fs[] >> metis_tac[NOT_LESS]) >>
  gen_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]
QED

Theorem window_singleton_member[local]:
  emit_op ADD [Var src;Lit 0w] st = (child,a) /\
  abi_encode_child_prefix (Var dst) 0 (Var dp) a = (ops,b) /\
  compile_abi_encode_to_buf (SND (SND ops)) child (AbiBytestring maxlen) b = (len,c) /\
  abi_encode_child_suffix (FST ops) (Var dp) (FST (SND ops)) len c = (ignored,mid) /\
  emit_op MLOAD [Var dp] mid = (out,en) /\
  fn_has_code st a func /\ fn_has_code a b func /\ fn_has_code b c func /\
  fn_has_code c mid func /\ fn_has_code mid en func /\ fn_inst_ids_distinct func /\
  eval_operand (Var src) s = SOME (n2w sb) /\ eval_operand (Var dst) s = SOME (n2w d) /\
  eval_operand (Var dp) s = SOME (n2w slot) /\
  not_fresh_at st dst /\ not_fresh_at st dp /\
  ptr_covers G tn src s cap /\ ptr_covers G tn dst s (32+LENGTH (enc ct (BytesV bs))) /\
  ptr_covers G tn dp s 32 /\ FLOOKUP s.vs_allocas site = SOME (slot,32) /\
  sb + cap <= s.vs_alloca_next /\ slot + 32 <= s.vs_alloca_next /\
  mem_word_at slot s.vs_memory = 32w /\
  (!i. slot <= i /\ i < slot + 32 ==> i NOTIN tn.t_mem) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input (AbiBytestring maxlen) ct (BytesV bs) sb cap mem) /\
  (!i r sz. i IN ids /\ FLOOKUP s.vs_allocas i = SOME (r,sz) ==>
    sz = 32 /\ venomMemDefs$regions_disjoint (sb,cap) (r,sz)) /\
  site IN ids /\ window_alloca_sites func (frag_ids b c) SUBSET ids /\
  alloca_inv s /\ alloca_room ctx func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ctx_has_dalloca ctx /\ allocas_below_fmp s /\ w2n s.vs_initial_fmp <= d /\
  s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp /\
  d + (32+LENGTH (enc ct (BytesV bs))) <= w2n s.vs_fmp /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_phase ctx func st en ids [(d,32+LENGTH (enc ct (BytesV bs)))] s t /\
    abi_encode_exec_frame func s t /\
    eval_operand out t = SOME (n2w (32+LENGTH (enc ct (BytesV bs)))) /\
    (!x. out = Var x ==> not_fresh_at en x) /\ op_taint tn' out = {} /\
    mem_bytes_at d (32+LENGTH (enc ct (BytesV bs))) t.vs_memory =
      word_to_bytes (32w:bytes32) T ++ enc ct (BytesV bs) /\
    (!i. d <= i /\ i < d+(32+LENGTH (enc ct (BytesV bs))) ==> i NOTIN tn'.t_mem) /\
    (!i r sz. i IN ids /\ FLOOKUP t.vs_allocas i = SOME (r,sz) ==> sz = 32) /\
    (!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
       ptr_covers G' tn' p t k) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  drule_all window_singleton_addresses >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `u` (qx_choose_then `Gu`
    (qx_choose_then `tu` (qx_choose_then `sp` (qx_choose_then `hp`
      (qx_choose_then `childp` strip_assume_tac))))))) >>
  drule window_phase_resources >> strip_tac >> drule window_phase_control >> strip_tac >>
  `u.vs_allocas = s.vs_allocas` by
    (drule window_phase_effect >> simp[abi_encoder_registered_effect_def,FLOOKUP_EXT] >> metis_tac[]) >>
  `s.vs_alloca_next <= u.vs_alloca_next` by fs[window_alloca_growth_def] >>
  `sb + cap <= u.vs_alloca_next` by decide_tac >>
  `allocas_below_fmp u /\ w2n u.vs_initial_fmp <= d /\
   u.vs_alloca_next + pending_alloca_size func u <= w2n u.vs_initial_fmp /\
   d+32+LENGTH (enc ct (BytesV bs)) <= w2n u.vs_fmp` by
    (fs[allocas_below_fmp_def,abi_encode_exec_frame_def,
        exprSimAbiEncodeSemanticTheory.abi_encode_semantic_obs_fields] >> metis_tac[]) >>
  `!i r sz. i IN window_alloca_sites func (frag_ids b c) /\
    FLOOKUP u.vs_allocas i = SOME (r,sz) ==> sz = 32 /\ regions_disjoint (sb,cap) (r,sz)` by
    (fs[SUBSET_DEF] >> metis_tac[]) >>
  `FLOOKUP u.vs_allocas site = SOME (slot,32)` by simp[] >>
  `!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
    abi_encoder_window_input (AbiBytestring maxlen) ct (BytesV bs) sb cap mem` by simp[] >>
  `!x. Var sp = Var x \/ Var childp = Var x \/ Var hp = Var x \/ Var dp = Var x \/
    FST (SND ops) = Var x ==> not_fresh_at b x` by metis_tac[] >>
  `eval_operand (Var dp) u = SOME (n2w slot)` by
    (irule window_phase_operand >> goal_assum (drule_at Any) >> simp[]) >>
  qpat_x_assum `child = Var sp` SUBST_ALL_TAC >>
  qpat_x_assum `FST ops = Var hp` SUBST_ALL_TAC >>
  qpat_x_assum `SND (SND ops) = Var childp` SUBST_ALL_TAC >>
  drule_all window_singleton_payload >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `v`
    (qx_choose_then `Gv` (qx_choose_then `tv` strip_assume_tac)))) >>
  qpat_assum `window_phase ctx func b c _ _ u v` (fn th =>
    map_every (strip_assume_tac o C MATCH_MP th) [window_phase_resources, window_phase_control]) >>
  `abi_encode_exec_frame func s v` by metis_tac[abi_encode_exec_frame_trans] >>
  `allocas_below_fmp v` by
    (mp_tac (Q.INST [`t` |-> `v`] window_exec_frame_alloca_budget) >> asm_rewrite_tac[] >> simp[]) >>
  `w2n v.vs_initial_fmp <= d /\ d+32+LENGTH (enc ct (BytesV bs)) <= w2n v.vs_fmp` by
    (qpat_assum `abi_encode_exec_frame func s v` (strip_assume_tac o REWRITE_RULE
      [abi_encode_exec_frame_def,exprSimAbiEncodeSemanticTheory.abi_encode_semantic_obs_fields]) >>
     simp[] >> decide_tac) >>
  drule_all window_singleton_finish >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `t`
    (qx_choose_then `Gend` (qx_choose_then `ttn` strip_assume_tac)))) >>
  `st.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var` by
    (qpat_assum `emit_op ADD _ _ = _` (mp_tac o MATCH_MP emitted_insts_emit_op) >>
     drule abi_encode_child_prefix_shape >> drule compile_abi_bytestring_code >>
     rpt strip_tac >> decide_tac) >>
  `window_phase ctx func st c ids [(d,32+LENGTH (enc ct (BytesV bs)))] s v` by
    (irule window_phase_chain >> qexistsl_tac [`{}`,`[]`,`b`,
      `window_alloca_sites func (frag_ids b c)`,`[(d+32,LENGTH (enc ct (BytesV bs)))]`,`u`] >>
     asm_rewrite_tac[EMPTY_SUBSET,listTheory.EVERY_DEF] >> simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> rpt strip_tac >> decide_tac) >>
  `window_phase ctx func st en ids [(d,32+LENGTH (enc ct (BytesV bs)))] s t` by
    (irule window_phase_chain >>
     qexistsl_tac [`ids`,`[(d,32+LENGTH (enc ct (BytesV bs)))]`,`c`,`{site}`,`[(d,32)]`,`v`] >>
     `{site} SUBSET ids` by simp[] >> asm_rewrite_tac[SUBSET_REFL,listTheory.EVERY_DEF] >> simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> rpt strip_tac >> decide_tac) >>
  `!i r sz. i IN ids /\ FLOOKUP v.vs_allocas i = SOME (r,sz) ==> sz=32` by
    (qpat_assum `window_phase ctx func b c _ _ u v` (assume_tac o MATCH_MP window_phase_effect) >>
     mp_tac (Q.INST [`R` |-> `ids`,`ids` |-> `window_alloca_sites func (frag_ids b c)`,
       `outs` |-> `[(d+32,LENGTH (enc ct (BytesV bs)))]`,`s` |-> `u`,`t` |-> `v`]
       window_registered_sizes_transport) >>
     (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       qpat_assum `!i r sz. i IN ids /\ FLOOKUP s.vs_allocas i = SOME (r,sz) ==> _` mp_tac >>
       qpat_assum `u.vs_allocas = s.vs_allocas` SUBST1_TAC >>
       POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]])) >>
     disch_then ACCEPT_TAC) >>
  `!i r sz. i IN ids /\ FLOOKUP t.vs_allocas i = SOME (r,sz) ==> sz=32` by
    (qpat_assum `window_phase ctx func c en _ _ v t`
       (strip_assume_tac o REWRITE_RULE [abi_encoder_registered_effect_def] o MATCH_MP window_phase_effect) >>
     rpt gen_tac >> Cases_on `i=site` >> simp[] >> metis_tac[]) >>
  `abi_encode_exec_frame func s t` by metis_tac[abi_encode_exec_frame_trans] >>
  `!p k w. not_fresh_at st p /\ lookup_var p s = SOME w /\ ptr_covers G tn p s k ==>
     ptr_covers Gend ttn p t k` by
    (rpt strip_tac >>
     `not_fresh_at b p /\ not_fresh_at c p` by metis_tac[not_fresh_at_mono] >>
     `lookup_var p u = SOME w /\ lookup_var p v = SOME w` by metis_tac[window_phase_vars] >>
     map_every (fn pat => qpat_assum pat (qspecl_then [`p`,`k`,`w`] mp_tac))
       [`!x k w. _ ==> ptr_covers Gend ttn x t k`, `!x k w. _ ==> ptr_covers Gv tv x v k`,
        `!x k w. _ ==> ptr_covers Gu tu x u k`] >> simp[]) >>
  qexistsl_tac [`t`,`Gend`,`ttn`] >> asm_rewrite_tac[ADD_ASSOC] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
    (rpt strip_tac >> first_assum irule >> decide_tac) >> NO_TAC, ALL_TAC] >>
  gen_tac >> irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gu`,`u`,`tu`] >> asm_rewrite_tac[] >>
  irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gv`,`v`,`tv`] >> simp[]
QED

Theorem window_singleton_trace[local]:
  compile_abi_encode_to_buf dst src (AbiComplex [(AbiBytestring maxlen,32,memsz,T)]) st = (out,en) /\
  fn_has_code st en func ==>
  ?cursor allocated ready child a ops b len c ignored mid.
    emit_op ALLOCA [Lit 32w] st = (cursor,allocated) /\
    emit_void MSTORE [cursor;Lit 32w] allocated = ((),ready) /\
    emit_op ADD [src;Lit 0w] ready = (child,a) /\
    abi_encode_child_prefix dst 0 cursor a = (ops,b) /\
    compile_abi_encode_to_buf (SND (SND ops)) child (AbiBytestring maxlen) b = (len,c) /\
    abi_encode_child_suffix (FST ops) cursor (FST (SND ops)) len c = (ignored,mid) /\
    emit_op MLOAD [cursor] mid = (out,en) /\
    fn_has_code st ready func /\ fn_has_code ready a func /\ fn_has_code a b func /\
    fn_has_code b c func /\ fn_has_code c mid func /\ fn_has_code mid en func /\
    st.cs_next_var <= ready.cs_next_var /\
    st.cs_next_id IN window_alloca_sites func (frag_ids st en) /\
    window_alloca_sites func (frag_ids b c) SUBSET window_alloca_sites func (frag_ids st en)
Proof
  strip_tac >>
  `EXISTS (\(_,_,_,dyn). dyn) [(AbiBytestring maxlen,32,memsz,T)]` by simp[] >>
  drule_all abi_encoder_complex_dynamic_trace >>
  disch_then (qx_choose_then `cursor` (qx_choose_then `ready`
    (qx_choose_then `ignored` (qx_choose_then `mid` strip_assume_tac)))) >>
  `?allocated. emit_op ALLOCA [Lit 32w] st = (cursor,allocated) /\
    emit_void MSTORE [cursor;Lit 32w] allocated = ((),ready)` by
    (qpat_assum `abi_encode_complex_prefix _ st = _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[abi_encode_complex_prefix_def,contextTheory.compile_alloc_buffer_def,
       comp_bind_def,comp_ignore_bind_def,comp_return_def,LET_THM] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >>
     Cases_on `emit_op ALLOCA [Lit 32w] st` >> gvs[] >> goal_assum (drule_at Any) >> simp[]) >>
  drule abi_encoder_members_bounds >> strip_tac >>
  drule abi_encoder_complex_prefix_shape >> strip_tac >>
  qpat_assum `emit_op MLOAD _ mid = _` (strip_assume_tac o MATCH_MP abi_encoder_emit_address_shape) >>
  `cs_extends st ready` by
    (irule cs_extends_same_block >> fs[inst_extends_def,rich_listTheory.IS_PREFIX_APPEND]) >>
  `fn_has_code st ready func /\ fn_has_code ready mid func /\ fn_has_code mid en func` by
    (`cs_extends ready en` by (irule cs_extends_trans >> qexists_tac `mid` >> simp[]) >>
     drule_all (Q.SPECL [`st`,`ready`,`en`,`func`] fn_has_code_split) >> strip_tac >>
     conj_tac >- first_assum ACCEPT_TAC >> irule fn_has_code_split >> simp[]) >>
  drule_all abi_encoder_member_cons_context >>
  disch_then (qx_choose_then `child` (qx_choose_then `a`
    (qx_choose_then `ignored2` (qx_choose_then `mid2` strip_assume_tac)))) >>
  qpat_x_assum `compile_abi_encode_complex_elems _ _ [] _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [Once abiEncoderTheory.compile_abi_encode_child_def,
    comp_return_def,pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `mid2 = mid` SUBST_ALL_TAC >>
  drule_all abi_encoder_dynamic_child_context >>
  disch_then (qx_choose_then `ops` (qx_choose_then `b`
    (qx_choose_then `len` (qx_choose_then `c` strip_assume_tac)))) >>
  `fn_has_code st allocated func` by
    (qpat_assum `emit_op ALLOCA _ _ = _` mp_tac >> qpat_assum `emit_void _ _ _ = _` mp_tac >>
     qpat_assum `fn_has_code st ready func` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     rpt disch_tac >> metis_tac[ci_mono_emit_op,ci_mono_emit_void,SND,ci_mono_def,fn_has_code_split]) >>
  qpat_assum `emit_op ALLOCA _ _ = _` (strip_assume_tac o MATCH_MP emitted_insts_emit_op) >>
  qpat_assum `emit_op MLOAD _ _ = _` (strip_assume_tac o MATCH_MP emitted_insts_emit_op) >>
  qpat_x_assum `Lit 0w = ignored` (SUBST_ALL_TAC o SYM) >>
  qexistsl_tac [`cursor`,`allocated`,`ready`,`child`,`a`,`ops`,`b`,`len`,`c`,`ignored2`,`mid`] >>
  asm_rewrite_tac[] >> simp[] >> rpt conj_tac >>
  TRY decide_tac
  >- (irule abiEncoderWindowArrayTheory.window_array_alloca_site >>
      rpt conj_tac >> TRY decide_tac >> qexists_tac `STRING #"%" (toString st.cs_next_var)` >>
      irule exprSimAbiEncodeFramedBuiltinTheory.abi_encode_emitted_instruction_member >>
      qexistsl_tac [`allocated`,`st`] >> asm_rewrite_tac[] >> simp[]) >>
  irule window_alloca_sites_mono >> simp[SUBSET_DEF,abiEncoderPropsTheory.frag_ids_def] >> decide_tac
QED

Theorem compile_abi_encode_to_buf_dynamic_singleton_bytes_joint:
  compile_abi_encode_to_buf dst src (AbiComplex [(AbiBytestring maxlen,32,memsz,T)]) st = (out,en) /\
  abi_encoder_admissible (AbiComplex [(AbiBytestring maxlen,32,memsz,T)]) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input (AbiComplex [(AbiBytestring maxlen,32,memsz,T)]) (Tuple [ct]) (ListV [BytesV bs]) sb (32 + LENGTH bs) mem) /\
  eval_operand src s = SOME (n2w sb) /\
  eval_operand dst s = SOME (n2w d) /\
  op_taint tn src = {} /\ op_taint tn dst = {} /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at st x) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (0 < 32 + LENGTH bs ==>
    sb + (32 + LENGTH bs) <= s.vs_alloca_next /\
    venomMemDefs$regions_disjoint (sb,32 + LENGTH bs) (d,LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs]))) /\
    ?p. src = Var p /\ ptr_covers G tn p s (32 + LENGTH bs)) /\
  ctx_has_dalloca ctx /\ w2n s.vs_initial_fmp <= d /\
  d + LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs])) <= w2n s.vs_fmp /\
  (0 < LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs])) ==>
    ?p. dst = Var p /\
      ptr_covers G tn p s (LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs])))) /\
  (!inst b sz.
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_id IN frag_ids st en /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
    sz = 32 /\
    (0 < 32 + LENGTH bs ==> venomMemDefs$regions_disjoint (sb,32 + LENGTH bs) (b,sz)) /\
    venomMemDefs$regions_disjoint (d,LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs]))) (b,sz)) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_strong_result ctx func st en out (Tuple [ct]) (ListV [BytesV bs]) d s t /\
    abi_encode_exec_frame func s t /\
    op_taint tn' out = {} /\
    (!x. out = Var x ==> not_fresh_at en x) /\
    (!i. d <= i /\ i < d + LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs])) ==>
      i NOTIN tn'.t_mem) /\
    (!p. dst = Var p ==> ptr_covers G' tn' p t
      (LENGTH (contractABI$enc (Tuple [ct]) (ListV [BytesV bs])))) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input (AbiBytestring maxlen) ct (BytesV bs) sb (32+LENGTH bs) mem` by
    (gen_tac >> disch_tac >>
     qpat_assum `!mem. _ ==> abi_encoder_window_input (AbiComplex _) _ _ _ _ _`
       (mp_tac o Q.SPEC `mem`) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     simp_tac (srw_ss()) [abi_encoder_window_complex_iff,abi_encoder_tuple_type_def] >>
     simp_tac (srw_ss()) [abi_encoder_member_span_def] >> rpt strip_tac >>
     irule abi_encoder_window_input_capacity >> goal_assum (drule_at Any) >> simp[]) >>
  `is_dynamic ct` by
    (qpat_x_assum `!mem. _ ==> abi_encoder_window_input (AbiComplex _) _ _ _ _ _`
       (mp_tac o Q.SPEC `s.vs_memory`) >>
     simp_tac (srw_ss()) [mem_agree_outside_def,abi_encoder_window_complex_iff,abi_encoder_tuple_type_def]) >>
  drule abiDecoderSingletonTypedTheory.canonical_dynamic_singleton_encoding >>
  disch_then (qspec_then `BytesV bs` assume_tac) >>
  `LENGTH (enc (Tuple [ct]) (ListV [BytesV bs])) = 32 + LENGTH (enc ct (BytesV bs))` by
    (asm_rewrite_tac[listTheory.LENGTH_APPEND] >> simp[]) >>
  qpat_x_assum `LENGTH (enc (Tuple _) _) = _` (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  `0 < 32+LENGTH bs /\ 0 < 32+LENGTH (enc ct (BytesV bs))` by decide_tac >>
  qpat_x_assum `ctx_has_dalloca ctx ==> _` mp_tac >>
  qpat_x_assum `0 < 32 + LENGTH bs ==> _` mp_tac >>
  qpat_x_assum `0 < 32 + LENGTH (enc ct _) ==> _` mp_tac >>
  ntac 3 ((impl_tac >- first_assum ACCEPT_TAC) >> strip_tac) >>
  drule_all window_singleton_trace >>
  disch_then (qx_choose_then `cursor` (qx_choose_then `allocated` (qx_choose_then `ready`
    (qx_choose_then `child` (qx_choose_then `a` (qx_choose_then `ops` (qx_choose_then `b`
    (qx_choose_then `len` (qx_choose_then `c` (qx_choose_then `ignored`
      (qx_choose_then `mid` strip_assume_tac))))))))))) >>
  `!i r sz. i IN window_alloca_sites func (frag_ids st en) /\
    FLOOKUP s.vs_allocas i = SOME (r,sz) ==>
    sz=32 /\ regions_disjoint (sb,32+LENGTH bs) (r,sz)` by
    (qpat_assum `!inst b sz. MEM inst _ /\ _ ==> _` mp_tac >>
     simp[window_alloca_sites_def] >> metis_tac[]) >>
  qpat_x_assum `src = Var _` SUBST_ALL_TAC >> qpat_x_assum `dst = Var _` SUBST_ALL_TAC >>
  rename1 `eval_operand (Var srcp) s = SOME (n2w sb)` >>
  rename1 `eval_operand (Var dstp) s = SOME (n2w d)` >>
  `not_fresh_at st srcp /\ not_fresh_at st dstp` by simp[] >>
  `!r sz. FLOOKUP s.vs_allocas st.cs_next_id = SOME (r,sz) ==>
    sz = 32 /\ regions_disjoint (sb,32+LENGTH bs) (r,sz)` by metis_tac[] >>
  drule_all (Q.INST [`ei` |-> `AbiBytestring maxlen`] window_singleton_cursor) >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `u` (qx_choose_then `slot`
    (qx_choose_then `dp` (qx_choose_then `Gu` (qx_choose_then `tu` strip_assume_tac)))))) >>
  drule window_phase_resources >> strip_tac >> drule window_phase_control >> strip_tac >>
  qpat_x_assum `cursor = Var dp` SUBST_ALL_TAC >>
  `not_fresh_at ready dstp` by (irule not_fresh_at_mono >> qexists_tac `st` >> simp[]) >>
  `abi_encoder_registered_effect {st.cs_next_id} [] s u` by metis_tac[window_phase_effect] >>
  `!i r. FLOOKUP s.vs_allocas i = SOME r ==> FLOOKUP u.vs_allocas i = SOME r` by
    metis_tac[abi_encoder_registered_effect_allocated] >>
  `!i r sz. i IN window_alloca_sites func (frag_ids st en) /\
    FLOOKUP u.vs_allocas i = SOME (r,sz) ==>
    sz=32 /\ regions_disjoint (sb,32+LENGTH bs) (r,sz)` by
    (qpat_assum `!i r sz. i IN window_alloca_sites _ _ /\ FLOOKUP s.vs_allocas i = SOME (r,sz) ==> _` mp_tac >>
     qpat_assum `abi_encoder_registered_effect {st.cs_next_id} [] s u` mp_tac >>
     qpat_assum `FLOOKUP u.vs_allocas st.cs_next_id = _` mp_tac >>
     qpat_assum `window_alloca_growth s u` mp_tac >>
     qpat_assum `sb + _ <= s.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     rpt disch_tac >>
     `!i. i NOTIN {st.cs_next_id} ==> FLOOKUP u.vs_allocas i = FLOOKUP s.vs_allocas i` by
       fs[abi_encoder_registered_effect_def] >>
     `!i r. FLOOKUP s.vs_allocas i = SOME r ==> FLOOKUP u.vs_allocas i = SOME r` by
       fs[abi_encoder_registered_effect_def] >>
     `!i r sz. i IN window_alloca_sites func (frag_ids st en) /\ FLOOKUP u.vs_allocas i = SOME (r,sz)
       ==> regions_disjoint (sb,32+LENGTH bs) (r,sz)` by
       (match_mp_tac (Q.INST [`s` |-> `s`] window_alloca_growth_protected) >>
        rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
     rpt gen_tac >> strip_tac >> conj_tac >- (Cases_on `i=st.cs_next_id` >> gvs[] >> metis_tac[]) >>
     metis_tac[]) >>
  `sb+(32+LENGTH bs) <= u.vs_alloca_next` by metis_tac[window_alloca_growth_frontier] >>
  `allocas_below_fmp u /\ u.vs_alloca_next + pending_alloca_size func u <= w2n u.vs_initial_fmp` by
    (mp_tac (Q.INST [`t` |-> `u`] window_exec_frame_alloca_budget) >>
     asm_rewrite_tac[] >> simp[]) >>
  `w2n u.vs_initial_fmp <= d /\ d + (32+LENGTH (enc ct (BytesV bs))) <= w2n u.vs_fmp` by
    (qpat_assum `abi_encode_exec_frame func s u` (strip_assume_tac o REWRITE_RULE
      [abi_encode_exec_frame_def,exprSimAbiEncodeSemanticTheory.abi_encode_semantic_obs_fields]) >>
     asm_rewrite_tac[]) >>
  drule_all (Q.INST [`site` |-> `st.cs_next_id`,`st` |-> `ready`] window_singleton_member) >>
  disch_then (qspecl_then [`explicit`,`PG`] (qx_choose_then `t`
    (qx_choose_then `Gend` (qx_choose_then `ttn` strip_assume_tac)))) >>
  `window_phase ctx func st en (window_alloca_sites func (frag_ids st en))
    [(d,32+LENGTH (enc ct (BytesV bs)))] s t` by
    (irule window_phase_chain >>
     qexistsl_tac [`{st.cs_next_id}`,`[]`,`ready`,`window_alloca_sites func (frag_ids st en)`,
       `[(d,32+LENGTH (enc ct (BytesV bs)))]`,`u`] >>
     `{st.cs_next_id} SUBSET window_alloca_sites func (frag_ids st en)` by simp[] >>
     asm_rewrite_tac[SUBSET_REFL,listTheory.EVERY_DEF]) >>
  `abi_encode_exec_frame func s t` by metis_tac[abi_encode_exec_frame_trans] >>
  `window_strong_result ctx func st en out (Tuple [ct]) (ListV [BytesV bs]) d s t` by
    (irule window_complex_phase_result >>
     asm_rewrite_tac[listTheory.LENGTH_APPEND] >> simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `ptr_covers Gend ttn dstp t (32 + LENGTH (enc ct (BytesV bs)))` by
    (qpat_assum `!p k w. not_fresh_at ready p /\ _ ==> _`
      (qspecl_then [`dstp`,`32 + LENGTH (enc ct (BytesV bs))`,`n2w d`] mp_tac) >>
     impl_tac >- (asm_rewrite_tac[] >> simp[GSYM eval_operand_def]) >>
     disch_then ACCEPT_TAC) >>
  qexistsl_tac [`t`,`Gend`,`ttn`] >>
  asm_rewrite_tac[listTheory.LENGTH_APPEND] >> simp_tac (srw_ss()) [] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, gen_tac >>
    irule fragGasOriginPtrLoopTheory.gas_origin_ptr_path_trans >>
    qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]]
QED

Theorem compile_abi_encode_to_buf_window_joint:
  compile_abi_encode_to_buf dst src ei st = (out,en) /\
  abi_encoder_admissible ei /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input ei at av sb cap mem) /\
  eval_operand src s = SOME (n2w sb) /\
  eval_operand dst s = SOME (n2w d) /\
  op_taint tn src = {} /\ op_taint tn dst = {} /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at st x) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (0 < cap ==>
    sb + cap <= s.vs_alloca_next /\
    venomMemDefs$regions_disjoint (sb,cap) (d,LENGTH (contractABI$enc at av)) /\
    ?p. src = Var p /\ ptr_covers G tn p s cap) /\
  d + LENGTH (contractABI$enc at av) <= s.vs_alloca_next /\
  (0 < LENGTH (contractABI$enc at av) ==>
    ?p. dst = Var p /\
      ptr_covers G tn p s (LENGTH (contractABI$enc at av))) /\
  (!inst b sz.
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_id IN frag_ids st en /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
    sz = 32 /\
    (0 < cap ==> venomMemDefs$regions_disjoint (sb,cap) (b,sz)) /\
    venomMemDefs$regions_disjoint (d,LENGTH (contractABI$enc at av)) (b,sz)) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_strong_result ctx func st en out at av d s t /\
    abi_encode_exec_frame func s t /\
    op_taint tn' out = {} /\
    (!x. out = Var x ==> not_fresh_at en x) /\
    (!i. d <= i /\ i < d + LENGTH (contractABI$enc at av) ==>
      i NOTIN tn'.t_mem) /\
    (!x. not_fresh_at st x ==>
      FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. (i < d \/ d + LENGTH (contractABI$enc at av) <= i) /\
      (!id b sz. id IN window_alloca_sites func (frag_ids st en) /\
        FLOOKUP t.vs_allocas id = SOME (b,sz) ==> i < b \/ b + sz <= i) ==>
      (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  (qsuff_tac `(!ei. abi_encoder_admissible ei ==>
!dst src st out en ctx func s at av sb cap d G tn lo explicit PG.
  compile_abi_encode_to_buf dst src ei st = (out,en) /\
  abi_encoder_admissible ei /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input ei at av sb cap mem) /\
  eval_operand src s = SOME (n2w sb) /\
  eval_operand dst s = SOME (n2w d) /\
  op_taint tn src = {} /\ op_taint tn dst = {} /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at st x) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (0 < cap ==>
    sb + cap <= s.vs_alloca_next /\
    venomMemDefs$regions_disjoint (sb,cap) (d,LENGTH (contractABI$enc at av)) /\
    ?p. src = Var p /\ ptr_covers G tn p s cap) /\
  d + LENGTH (contractABI$enc at av) <= s.vs_alloca_next /\
  (0 < LENGTH (contractABI$enc at av) ==>
    ?p. dst = Var p /\
      ptr_covers G tn p s (LENGTH (contractABI$enc at av))) /\
  (!inst b sz.
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_id IN frag_ids st en /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
    sz = 32 /\
    (0 < cap ==> venomMemDefs$regions_disjoint (sb,cap) (b,sz)) /\
    venomMemDefs$regions_disjoint (d,LENGTH (contractABI$enc at av)) (b,sz)) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_strong_result ctx func st en out at av d s t /\
    abi_encode_exec_frame func s t /\
    op_taint tn' out = {} /\
    (!x. out = Var x ==> not_fresh_at en x) /\
    (!i. d <= i /\ i < d + LENGTH (contractABI$enc at av) ==>
      i NOTIN tn'.t_mem) /\
    (!x. not_fresh_at st x ==>
      FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. (i < d \/ d + LENGTH (contractABI$enc at av) <= i) /\
      (!id b sz. id IN window_alloca_sites func (frag_ids st en) /\
        FLOOKUP t.vs_allocas id = SOME (b,sz) ==> i < b \/ b + sz <= i) ==>
      (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')) /\
(!infos. abi_encoder_members_admissible infos ==>
 EVERY (\(ei,_,_,_).
!dst src st out en ctx func s at av sb cap d G tn lo explicit PG.
  compile_abi_encode_to_buf dst src ei st = (out,en) /\
  abi_encoder_admissible ei /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    abi_encoder_window_input ei at av sb cap mem) /\
  eval_operand src s = SOME (n2w sb) /\
  eval_operand dst s = SOME (n2w d) /\
  op_taint tn src = {} /\ op_taint tn dst = {} /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at st x) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  alloca_inv s /\ alloca_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (0 < cap ==>
    sb + cap <= s.vs_alloca_next /\
    venomMemDefs$regions_disjoint (sb,cap) (d,LENGTH (contractABI$enc at av)) /\
    ?p. src = Var p /\ ptr_covers G tn p s cap) /\
  d + LENGTH (contractABI$enc at av) <= s.vs_alloca_next /\
  (0 < LENGTH (contractABI$enc at av) ==>
    ?p. dst = Var p /\
      ptr_covers G tn p s (LENGTH (contractABI$enc at av))) /\
  (!inst b sz.
    MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_id IN frag_ids st en /\
    FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
    sz = 32 /\
    (0 < cap ==> venomMemDefs$regions_disjoint (sb,cap) (b,sz)) /\
    venomMemDefs$regions_disjoint (d,LENGTH (contractABI$enc at av)) (b,sz)) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?t G' tn'.
    window_strong_result ctx func st en out at av d s t /\
    abi_encode_exec_frame func s t /\
    op_taint tn' out = {} /\
    (!x. out = Var x ==> not_fresh_at en x) /\
    (!i. d <= i /\ i < d + LENGTH (contractABI$enc at av) ==>
      i NOTIN tn'.t_mem) /\
    (!x. not_fresh_at st x ==>
      FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!i. (i < d \/ d + LENGTH (contractABI$enc at av) <= i) /\
      (!id b sz. id IN window_alloca_sites func (frag_ids st en) /\
        FLOOKUP t.vs_allocas id = SOME (b,sz) ==> i < b \/ b + sz <= i) ==>
      (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')) infos)`
   >- (strip_tac >> strip_tac >>
       qpat_x_assum `!ei. abi_encoder_admissible ei ==> _`
         (qspec_then `ei` mp_tac) >>
       asm_rewrite_tac[] >>
       disch_then (qspecl_then [`dst`, `src`, `st`, `out`, `en`, `ctx`,
         `func`, `s`, `at`, `av`, `sb`, `cap`, `d`, `G`, `tn`, `lo`,
         `explicit`, `PG`] mp_tac) >> asm_rewrite_tac[])) >>
  ho_match_mp_tac abi_encoder_admissible_ind >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >~ [`EVERY _ []`]
  >- simp_tac bool_ss [EVERY_DEF]
  >~ [`EVERY _ (_::_)`]
  >- (qpat_assum `abi_encoder_members_admissible (_::_)`
        (strip_assume_tac o PURE_REWRITE_RULE [abi_encoder_admissible_def]) >>
      pure_once_rewrite_tac [EVERY_DEF] >>
      CONV_TAC (DEPTH_CONV PairRules.PBETA_CONV) >> conj_tac
      >- (qpat_assum `abi_encoder_admissible ei ==> _`
          (fn th => qpat_assum `abi_encoder_admissible ei`
            (fn ad => ACCEPT_TAC (MP th ad)))) >>
      qpat_assum `abi_encoder_members_admissible infos ==> _`
        (fn th => qpat_assum `abi_encoder_members_admissible infos`
          (fn ad => ACCEPT_TAC (CONV_RULE
            (DEPTH_CONV PairRules.PBETA_CONV) (MP th ad)))))
  >~ [`compile_abi_encode_to_buf dst src AbiPrimWord st = (out,en)`]
  >- (`ctx_has_dalloca ctx ==> allocas_below_fmp s` by
       qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s /\ _`
         (fn th => ACCEPT_TAC (DISCH (fst (dest_imp (concl th)))
           (CONJUNCT1 (UNDISCH th)))) >>
       irule (SIMP_RULE bool_ss [abi_encoder_admissible_def]
        compile_abi_encode_to_buf_word_window_joint) >>
       asm_rewrite_tac[] >>
       qexistsl_tac [`cap`, `dst`, `sb`, `src`] >> asm_rewrite_tac[])
  >~ [`compile_abi_encode_to_buf dst src (AbiCopy sz) st = (out,en)`]
  >- (`ctx_has_dalloca ctx ==> allocas_below_fmp s` by
       qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s /\ _`
         (fn th => ACCEPT_TAC (DISCH (fst (dest_imp (concl th)))
           (CONJUNCT1 (UNDISCH th)))) >>
       irule (SIMP_RULE bool_ss [abi_encoder_admissible_def]
        compile_abi_encode_to_buf_copy_window_joint) >>
       asm_rewrite_tac[] >>
       qexistsl_tac [`cap`, `dst`, `sb`, `src`, `sz`] >> asm_rewrite_tac[])
  >~ [`compile_abi_encode_to_buf dst src (AbiBytestring maxlen) st = (out,en)`]
  >- (irule compile_abi_encode_to_buf_bytes_window_joint >>
      asm_rewrite_tac[] >>
      qexistsl_tac [`cap`, `dst`, `maxlen`, `sb`, `src`] >> asm_rewrite_tac[])
  >~ [`compile_abi_encode_to_buf dst src (AbiDynArray _ _ _ _) st = (out,en)`]
  >-     (qpat_assum `!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==> abi_encoder_window_input _ _ _ _ _ mem`
       (qspec_then `s.vs_memory` mp_tac) >>
     simp_tac bool_ss [mem_agree_outside_def] >> strip_tac >>
     `?ty avs. at = Array NONE ty /\ av = ListV avs /\ 32 <= cap` by
       (qpat_assum `abi_encoder_window_input (AbiDynArray _ _ _ _) _ _ _ _ _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp_tac bool_ss [abi_encoder_window_array_iff] >> metis_tac[]) >>
     qpat_x_assum `at = Array NONE ty` SUBST_ALL_TAC >>
     qpat_x_assum `av = ListV avs` SUBST_ALL_TAC >>
     `0 < cap` by decide_tac >>
     `0 < LENGTH (enc (Array NONE ty) (ListV avs))` by
       (qpat_assum `abi_encoder_window_input (AbiDynArray _ _ _ _) _ _ _ _ _`
          (mp_then Any mp_tac window_array_layout) >>
        POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >> asm_rewrite_tac[] >> decide_tac) >>
     `abi_encoder_window_pre ctx func st en dst src
        (AbiDynArray ei abi_sz mem_sz dyn) (Array NONE ty) (ListV avs) sb cap d s /\
      (?p. src = Var p /\ ptr_covers G tn p s cap) /\
      (?p. dst = Var p /\ ptr_covers G tn p s
        (LENGTH (enc (Array NONE ty) (ListV avs))))` by
       (qpat_x_assum `abi_encoder_admissible ei ==> _` kall_tac >>
        asm_rewrite_tac[abi_encoder_window_pre_def] >> metis_tac[]) >>
     `abi_encoder_admissible ei` by
       (qpat_assum `abi_encoder_admissible (AbiDynArray _ _ _ _)` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp_tac bool_ss [abi_encoder_admissible_def] >> metis_tac[]) >>
     qpat_x_assum `abi_encoder_admissible ei ==> _`
       (fn ih => qpat_assum `abi_encoder_admissible ei`
         (fn ad => assume_tac (MP ih ad))) >>
     mp_tac (Q.INST [`ei` |-> `ei`, `asz` |-> `abi_sz`,
       `msz` |-> `mem_sz`, `active` |-> `dyn`, `cap` |-> `cap`,
       `dst` |-> `dst`, `sb` |-> `sb`, `src` |-> `src`,
       `st` |-> `st`, `en` |-> `en`, `out` |-> `out`,
       `ctx` |-> `ctx`, `func` |-> `func`, `s` |-> `s`,
       `at` |-> `Array NONE ty`, `av` |-> `ListV avs`, `d` |-> `d`,
       `G` |-> `G`, `tn` |-> `tn`, `lo` |-> `lo`,
       `explicit` |-> `explicit`, `PG` |-> `PG`]
       (SPEC_ALL compile_abi_encode_to_buf_array_window_joint)) >>
     (impl_tac >-
       (conj_tac >- first_assum MATCH_ACCEPT_TAC >>
        qpat_x_assum `!dst src st out en ctx func s at av sb cap d G tn lo explicit PG. _`
          kall_tac >>
        asm_rewrite_tac[] >> metis_tac[])) >>
     disch_then MATCH_ACCEPT_TAC)
  >> suspend "complex_constructor"
QED

Resume compile_abi_encode_to_buf_window_joint[complex_constructor]:
  `abi_encoder_members_admissible infos` by
    (qpat_assum `abi_encoder_admissible (AbiComplex infos)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp_tac bool_ss [abi_encoder_admissible_def]) >>
  qpat_x_assum `abi_encoder_members_admissible infos ==> _`
    (fn ih => qpat_assum `abi_encoder_members_admissible infos`
      (fn ad => assume_tac (CONV_RULE
        (DEPTH_CONV PairRules.PBETA_CONV)
        (PURE_REWRITE_RULE [EVERY_MEM, pairTheory.FORALL_PROD] (MP ih ad))))) >>
  suspend "complex_provider"
QED

Resume compile_abi_encode_to_buf_window_joint[complex_provider]:
  mp_tac (Q.INST [`infos` |-> `infos`]
    (SPEC_ALL compile_abi_encode_to_buf_complex_window_joint)) >>
  (impl_tac >-
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!e. MEM e infos ==> _`
       (qspec_then `(ei,az,ms,dyn)` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [pairTheory.FST])) >>
  disch_then (qspecl_then [`dst`,`src`,`st`,`out`,`en`,`ctx`,`func`,
    `s`,`at`,`av`,`sb`,`cap`,`d`,`G`,`tn`,`lo`,`explicit`,`PG`] mp_tac) >>
  impl_tac
  >- (qpat_x_assum `!e. MEM e infos ==> _` kall_tac >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then MATCH_ACCEPT_TAC
QED

Finalise compile_abi_encode_to_buf_window_joint
