(* Compose the guard, count store and packed copy on one decoder execution. *)
Theory abiDecodeValidBulk
Ancestors
  vyperTyping valueInfMemory
  abiDecodeValidBulkRun abiDecodeValidArrayHeader abiDecodeValidBulkPayload
  abiDecodeValidBytesPruned abiDecoderRange
  abiDecoderArrayLoopInit abiDecoderDynarrayMemoryPrefix abiDecoderPrimitiveArrayMemoryInit abiDecoderBulk
  abiDecoderDynarrayPrefix
  abiDecoderContract abiEncoder abiDecoderComposition bodyPtrBopHashSuffix
  abiDecoderBulkExecute abiValidAllocatedContract abiValidAllocatedObservations
  abiDecodePtrMemberFrame decoderArraySetupPtr
  decoderGhostFramePtr freshWrites
  stateRelProj entrySinkExtraction entryDecoderHistoryFrame ctorAbiActualWorld
  exprPtrCleanBufferPost valueEncodingTyping valueEncodingProps
  abiDecoderReentry abiMalformedSiteFrame abiMalformedRecursiveInterface
  fragExec fragGasOriginPtr instIdxIndep ghostPcTransportPtr
  fragGasSeqPtrContext[qualified]
  exprLoweringProps emitHelperProps allocaHistory compileEnv
  bodyPtrDefs ptrDiscipline venomExecSemantics venomInst venomMemDefs venomState
  list rich_list arithmetic finite_map pred_set words valueEncoding valueEncodingDefs
  bodyFullHashKeccakFixed

Theorem bulk_decode_actual_cuts[local]:
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (DecDynArray ei abi_sz mem_sz F maxn) st = ((),en) /\
  ~dec_info_needs_clamp ei /\ hi <> Lit 0w /\ fn_has_code st en func /\
  run_inst_seq (emitted_insts st en) s = OK actual ==>
  ?addr c1 cnt c2 r1 r2.
    abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn abi_sz st = (addr,c1) /\
    abi_decode_array_header (Var output) addr MLOAD c1 = (cnt,c2) /\
    abi_decode_bulk_payload (Var output) (Var source) cnt mem_sz MLOAD (Lit 0w) c2 = ((),en) /\
    fn_has_code st c1 func /\ fn_has_code c1 c2 func /\ fn_has_code c2 en func /\
    c1.cs_current_bb = st.cs_current_bb /\ c2.cs_current_bb = st.cs_current_bb /\
    en.cs_current_bb = st.cs_current_bb /\ isPREFIX st.cs_current_insts en.cs_current_insts /\
    st.cs_next_var <= c1.cs_next_var /\ c1.cs_next_var <= c2.cs_next_var /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
      (emitted_insts c1 c2) /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 en) /\
    EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts c1 c2) /\
    run_inst_seq (emitted_insts st c1) s = OK r1 /\
    run_inst_seq (emitted_insts c1 c2) r1 = OK r2 /\
    run_inst_seq (emitted_insts c2 en) r2 = OK actual
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decoder_bulk_allocation_shape >> strip_tac >>
  `?addr c1 cnt c2.
    abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn abi_sz st = (addr,c1) /\
    abi_decode_array_header (Var output) addr MLOAD c1 = (cnt,c2) /\
    abi_decode_bulk_payload (Var output) (Var source) cnt mem_sz MLOAD (Lit 0w) c2 = ((),en)` by
    (qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
     asm_simp_tac bool_ss [abi_decode_bulk_phases, abi_decode_bulk_body_def,
       comp_bind_def, LET_THM] >>
     pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[]) >>
  pop_assum strip_assume_tac >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  drule abi_decode_memory_prefix_shape >> strip_tac >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  `inst_extends c2 en /\ same_blocks c2 en` by
    (qpat_x_assum `abi_decode_bulk_payload _ _ _ _ _ _ _ = _` mp_tac >>
     simp[abi_decode_bulk_payload_def, abiDecoderRangeTheory.compile_abi_dec_addr_zero,
          abi_decode_copy_opcode_def, comp_bind_def] >>
     pairarg_tac >> strip_tac >> gvs[] >>
     rpt (pairarg_tac >> gvs[]) >>
     imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
     imp_res_tac emit_op_same_blocks >> imp_res_tac emit_void_same_blocks >>
     conj_tac >- metis_tac[inst_extends_trans] >> fs[same_blocks_def]) >>
  `cs_extends st c1 /\ cs_extends c1 c2 /\ cs_extends c2 en` by
    (simp[cs_extends_def, same_blocks_def, inst_extends_def] >>
     fs[same_blocks_def, inst_extends_def]) >>
  `fn_has_code st c1 func /\ fn_has_code c1 c2 func /\ fn_has_code c2 en func` by
    metis_tac[cs_extends_trans, fn_has_code_split] >>
  `emitted_insts st en = emitted_insts st c1 ++ emitted_insts c1 c2 ++ emitted_insts c2 en` by
    (`inst_extends st c2` by metis_tac[inst_extends_trans] >>
     metis_tac[emitted_insts_append, inst_extends_def, APPEND_ASSOC]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 en) /\
   EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts c1 c2)` by
    (qpat_assum `EVERY (\i. _ /\ _ /\ _) (emitted_insts st en)` mp_tac >>
     qpat_assum `EVERY (\i. abi_decoder_reentry_opcode _) (emitted_insts st en)` mp_tac >>
     qpat_assum `emitted_insts st en = _` (fn th =>
       simp_tac bool_ss [th, EVERY_APPEND]) >> (simp[EVERY_MEM])) >>
  qpat_x_assum `run_inst_seq (emitted_insts st en) s = OK actual` mp_tac >>
  asm_simp_tac bool_ss [bop_run_inst_seq_append_ok] >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK first` >>
  rename1 `run_inst_seq (emitted_insts c1 c2) first = OK second` >>
  `inst_extends st en` by metis_tac[inst_extends_trans] >>
  `isPREFIX st.cs_current_insts en.cs_current_insts` by
    (qpat_x_assum `inst_extends st en` (SUBST1_TAC o REWRITE_RULE [inst_extends_def]) >>
     simp[NoAsms]) >>
  `en.cs_current_bb = st.cs_current_bb` by
    ((qpat_assum `same_blocks c2 en` mp_tac >> simp[same_blocks_def] >> (gvs[same_blocks_def]))) >>
  qexistsl [`addr`,`c1`,`cnt`,`c2`,`first`,`second`] >> simp[] >> fs[EVERY_MEM]
QED

(* Boundary facts for the two allocated buffers, independently of their ghosts. *)
Theorem bulk_decode_buffer_bounds[local]:
  alloca_inv s /\ abi_malformed_allocated_window live B L xs s /\
  abi_malformed_destination func cenv scopes dstid d cap s /\ live <> dstid ==>
  B+L < dimword (:256) /\ B+L <= s.vs_alloca_next /\
  d+cap <= s.vs_alloca_next /\ (B+L <= d \/ d+cap <= B)
Proof
  simp[abi_malformed_allocated_window_def, abi_malformed_destination_def,
       alloca_inv_def, allocas_non_overlapping_def, alloca_next_valid_def] >>
  strip_tac >>
  `B + cap' <= s.vs_alloca_next /\ b + sz <= s.vs_alloca_next /\
   (B+cap' <= b \/ b+sz <= B)` by metis_tac[] >> decide_tac
QED

(* The register and memory behavior at the guard/header boundary is independent
   of the outer entry relation or the value returned by decoding. *)
Theorem bulk_decode_header_ghosts_mode[local]:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride st = (addr,c1) /\
  abi_decode_array_header (Var output) addr MLOAD c1 = (cnt,c2) /\
  run_inst_seq (emitted_insts st c1) s = OK r1 /\
  run_inst_seq (emitted_insts c1 c2) r1 = OK r2 /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts c1 c2) /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts c1 c2) /\
  fn_has_code st c1 func /\ fn_has_code c1 c2 func /\
  c1.cs_current_bb = st.cs_current_bb /\ c2.cs_current_bb = st.cs_current_bb /\
  st.cs_next_var <= c1.cs_next_var /\ c1.cs_next_var <= c2.cs_next_var /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ hi <> Lit 0w /\
  not_fresh_at st source /\ not_fresh_at st output /\
  (!x. hi = Var x ==> not_fresh_at st x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\ ptr_covers G tn output s cap /\
  lookup_var output s = SOME (n2w d) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var source) hi /\ allocas_from lo s /\
  maxn < dimword (:256) /\
  p < dimword (:256) /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next /\
  w2n (mload (B+p) s) <= maxn /\ p+32+w2n (mload (B+p) s)*stride <= L /\
  32 <= cap /\ d+cap < dimword (:256) /\ d+cap <= s.vs_alloca_next /\
  (B+L <= d \/ d+cap <= B) ==>
  ?G2 tn2.
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (r2 with vs_inst_idx := LENGTH c2.cs_current_insts),G2,tn2)) /\
    ~(r2 with vs_inst_idx := LENGTH c2.cs_current_insts).vs_halted /\
    (r2 with vs_inst_idx := LENGTH c2.cs_current_insts).vs_current_bb = c2.cs_current_bb /\
    (r2 with vs_inst_idx := LENGTH c2.cs_current_insts).vs_alloca_next = s.vs_alloca_next /\
    allocas_from lo (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) /\
    lookup_var output (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) = SOME (n2w d) /\
    ptr_covers G2 tn2 output (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) cap /\
    abi_decode_ptr_window G2 tn2 (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) source (n2w (B+p)) (L-p)
      /\
    eval_operand cnt (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) = SOME (mload (B+p) s) /\
    op_prov G2 cnt = NONE /\ op_taint tn2 cnt = {} /\
    w2n (mload (B+p) s) <= maxn /\ p+32+w2n (mload (B+p) s)*stride <= L /\
    (!x. not_fresh_at st x ==> FLOOKUP G2 x = FLOOKUP G x /\
       op_taint tn2 (Var x) = op_taint tn (Var x)) /\
    tn2.t_mem = tn.t_mem DIFF {x | d <= x /\ x < d+32} /\
    tn2.t_stor = tn.t_stor /\ tn2.t_trans = tn.t_trans /\ tn2.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `p+32 <= L` by decide_tac >>
  mp_tac (Q.INST [`sa` |-> `st`, `sb` |-> `c1`, `u` |-> `r1`,
    `n` |-> `w2n (mload (B+p) s)`] abi_decode_dynarray_absolute_prefix_success_mode) >>
  impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qx_choosel_then [`G1`,`tn1`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `addr = Var source` SUBST_ALL_TAC >>
  `abi_decode_ptr_window G1 tn1 r1 source (n2w (B+p)) 32` by
    (qpat_assum `abi_decode_ptr_window G1 tn1 r1 source _ _`
       (mp_tac o REWRITE_RULE [abi_decode_ptr_window_def]) >>
     simp_tac bool_ss [abi_decode_ptr_window_def] >> strip_tac >>
     conj_tac >-
       (irule reasonCopySourcePtrTheory.ptr_covers_mono >> qexists_tac `L-p` >> simp[] >> decide_tac) >>
     gen_tac >> disch_tac >>
     qpat_assum `!i. _ /\ _ ==> i NOTIN tn1.t_mem` irule >> decide_tac) >>
  qabbrev_tac `s1 = r1 with vs_inst_idx := LENGTH c1.cs_current_insts` >>
  qabbrev_tac `u2 = r2 with vs_inst_idx := LENGTH c1.cs_current_insts` >>
  `run_inst_seq (emitted_insts c1 c2) s1 = OK u2` by
    (`EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c1 c2)` by fs[EVERY_MEM] >>
     simp[Abbr `s1`, Abbr `u2`, run_inst_seq_inst_idx, exec_result_map_def]) >>
  `~s1.vs_halted /\ s1.vs_current_bb = c1.cs_current_bb /\
   s1.vs_inst_idx = LENGTH c1.cs_current_insts /\ s1.vs_alloca_next = s.vs_alloca_next /\
   s1.vs_labels = s.vs_labels /\ mload (B+p) s1 = mload (B+p) s` by
    (qpat_assum `r1 = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     simp[Abbr `s1`, mload_def] >>
     qpat_assum `r1 = s with vs_vars := _` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `abi_decode_ptr_window G1 tn1 s1 source (n2w (B+p)) 32 /\
   abi_decode_ptr_window G1 tn1 s1 source (n2w (B+p)) (L-p) /\ allocas_from lo s1` by
    (fs[Abbr `s1`, abi_decode_ptr_window_def, lookup_var_def, allocas_from_def] >> (metis_tac[Abbr `s1`, abi_decode_ptr_window_def, lookup_var_def, allocas_from_def])) >>
  `lookup_var output s1 = SOME (n2w d) /\ ptr_covers G1 tn1 output s1 cap` by
    (qpat_assum `!x. not_fresh_at st x ==> _` (qspec_then `output` mp_tac) >>
     (impl_tac >- simp[]) >>
     disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
     >- (simp[Abbr `s1`, lookup_var_def] >> metis_tac[lookup_var_def]) >>
     irule ptr_covers_frame >> qexistsl [`G`,`s`,`tn`] >>
     simp[Abbr `s1`, lookup_var_def] >> metis_tac[lookup_var_def]) >>
  `not_fresh_at c1 output /\ not_fresh_at c1 source` by
    metis_tac[not_fresh_at_mono] >>
  `B+p < dimword (:256) /\ B+p+32 < dimword (:256) /\
   B+p+32 <= s1.vs_alloca_next` by decide_tac >>
  `d+cap <= s1.vs_alloca_next` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s1` by
    (`allocas_below_fmp s1 <=> allocas_below_fmp s` by
       (qunabbrev_tac `s1` >>
        qpat_assum `r1 = s with vs_vars := _` SUBST1_TAC >>
        simp[ptrDisciplineTheory.allocas_below_fmp_def]) >>
     simp[]) >>
  drule_all abi_decode_array_header_success_joint_mode >>
  disch_then (qspecl_then [`retaint`, `PG`] (qx_choose_then `G2` (qx_choose_then `tn2`
    (map_every assume_tac o CONJUNCTS o SRULE [])))) >>
  `r2.vs_halted = r1.vs_halted /\ r2.vs_current_bb = r1.vs_current_bb` by
    metis_tac[run_inst_seq_preserves_entry_control] >>
  `u2.vs_labels = s1.vs_labels` by
    (drule_all abi_valid_allocated_sequence_static >> simp[Abbr `u2`, Abbr `s1`]) >>
  `abi_decode_ptr_window G2 tn2 u2 source (n2w (B+p)) (L-p)` by
    (irule abi_decode_ptr_window_frame >> qexistsl [`G1`,`s1`,`tn1`] >>
     qpat_assum `!x. not_fresh_at c1 x ==> _` (qspec_then `source` mp_tac) >>
     simp[w2n_n2w, IN_DIFF] >> decide_tac) >>
  qexistsl [`G2`,`tn2`] >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (r2 with vs_inst_idx := LENGTH c2.cs_current_insts),G2,tn2)` by
    (rpt gen_tac >>
     `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK s1,G1,tn1)` by
       simp[Abbr `s1`] >>
     `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s1,G1,tn1) []
        (OK (r2 with vs_inst_idx := LENGTH c2.cs_current_insts),G2,tn2)` by
       (simp[Abbr `u2`] >> (gvs[])) >>
     metis_tac[gas_origin_ptr_path_append, APPEND]) >>
  `lookup_var output u2 = SOME (n2w d)` by
    (qpat_assum `!x. not_fresh_at c1 x ==> _` (qspec_then `output` mp_tac) >> simp[]) >>
  `!x. not_fresh_at st x ==> FLOOKUP G2 x = FLOOKUP G x /\
      op_taint tn2 (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> `not_fresh_at c1 x` by metis_tac[not_fresh_at_mono] >>
     metis_tac[]) >>
  gvs[Abbr `u2`, Abbr `s1`, lookup_var_def, eval_op_inst_idx,
      allocas_from_def, abi_decode_ptr_window_def] >> first_assum ACCEPT_TAC
QED

Theorem bulk_decode_header_ghosts[local]:
  abi_decode_dynarray_memory_prefix (Var source) (Lit 0w) hi maxn stride st = (addr,c1) /\
  abi_decode_array_header (Var output) addr MLOAD c1 = (cnt,c2) /\
  run_inst_seq (emitted_insts st c1) s = OK r1 /\
  run_inst_seq (emitted_insts c1 c2) r1 = OK r2 /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts c1 c2) /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts c1 c2) /\
  fn_has_code st c1 func /\ fn_has_code c1 c2 func /\
  c1.cs_current_bb = st.cs_current_bb /\ c2.cs_current_bb = st.cs_current_bb /\
  st.cs_next_var <= c1.cs_next_var /\ c1.cs_next_var <= c2.cs_next_var /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ hi <> Lit 0w /\
  not_fresh_at st source /\ not_fresh_at st output /\
  (!x. hi = Var x ==> not_fresh_at st x) /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\ ptr_covers G tn output s cap /\
  lookup_var output s = SOME (n2w d) /\
  eval_operand hi s = SOME (n2w (B+L)) /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var source) hi /\ allocas_from lo s /\
  maxn < dimword (:256) /\
  p < dimword (:256) /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next /\
  w2n (mload (B+p) s) <= maxn /\ p+32+w2n (mload (B+p) s)*stride <= L /\
  32 <= cap /\ d+cap < dimword (:256) /\ d+cap <= s.vs_alloca_next /\
  (B+L <= d \/ d+cap <= B) ==>
  ?G2 tn2.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (r2 with vs_inst_idx := LENGTH c2.cs_current_insts),G2,tn2)) /\
    ~(r2 with vs_inst_idx := LENGTH c2.cs_current_insts).vs_halted /\
    (r2 with vs_inst_idx := LENGTH c2.cs_current_insts).vs_current_bb = c2.cs_current_bb /\
    (r2 with vs_inst_idx := LENGTH c2.cs_current_insts).vs_alloca_next = s.vs_alloca_next /\
    allocas_from lo (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) /\
    lookup_var output (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) = SOME (n2w d) /\
    ptr_covers G2 tn2 output (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) cap /\
    abi_decode_ptr_window G2 tn2 (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) source (n2w (B+p)) (L-p)
      /\
    eval_operand cnt (r2 with vs_inst_idx := LENGTH c2.cs_current_insts) = SOME (mload (B+p) s) /\
    op_prov G2 cnt = NONE /\ op_taint tn2 cnt = {} /\
    w2n (mload (B+p) s) <= maxn /\ p+32+w2n (mload (B+p) s)*stride <= L /\
    (!x. not_fresh_at st x ==> FLOOKUP G2 x = FLOOKUP G x /\
       op_taint tn2 (Var x) = op_taint tn (Var x)) /\
    tn2.t_mem = tn.t_mem DIFF {x | d <= x /\ x < d+32} /\
    tn2.t_stor = tn.t_stor /\ tn2.t_trans = tn.t_trans /\ tn2.t_imm = tn.t_imm
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] bulk_decode_header_ghosts_mode)
QED

Theorem abi_valid_allocated_joint_bulk_mode:
  type_to_abi_dec_info sf ce (ArrayT ty (Dynamic maxn)) =
    DecDynArray ei abi_sz mem_sz F maxn /\ ~dec_info_needs_clamp ei ==>
  !v ctx func cenv cx es st en source hi output B L xs p d dstid live ceiling s H0.
  abi_valid_allocated_entry H0 ce env sf (ArrayT ty (Dynamic maxn))
    (ArrayTV tv (Dynamic maxn)) v ctx func cenv cx es st en (Lit 0w) hi
    (Var source) (Var output) B L xs p d dstid live ceiling s ==>
  !G tn PG lo.
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s (type_memory_bytes ce (ArrayT ty (Dynamic maxn))) /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?u G' tn'.
    abi_valid_allocated_post (ArrayTV tv (Dynamic maxn)) v ctx func cenv cx es st en
      ceiling dstid d (type_memory_bytes ce (ArrayT ty (Dynamic maxn))) s u /\
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,G',tn')) /\
    ptr_covers G' tn' output u (type_memory_bytes ce (ArrayT ty (Dynamic maxn))) /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
      val_in_memory (ArrayTV tv (Dynamic maxn)) v d mem) /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!a. ~(d <= a /\ a < d+type_memory_bytes ce (ArrayT ty (Dynamic maxn))) /\
      ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u a 1 ==>
      (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
    alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next
Proof
  strip_tac >> rpt gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_valid_allocated_bulk_reach_run >>
  disch_then (qx_choose_then `actual` (map_every assume_tac o CONJUNCTS)) >>
  drule_all abi_valid_allocated_bulk_count >>
  disch_then (qx_choose_then `vs` (map_every assume_tac o CONJUNCTS)) >>
  qhdtm_assum `abi_valid_allocated_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_entry_def]) >>
  `DecDynArray ei abi_sz mem_sz F maxn = type_to_abi_dec_info sf ce (ArrayT ty (Dynamic maxn))` by simp[] >>
  drule_all abi_decoder_bulk_metadata >> strip_tac >>
  `compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
     (DecDynArray ei abi_sz mem_sz F maxn) st = ((),en)` by fs[] >>
  `hi <> Lit 0w` by fs[abi_malformed_entry_def] >>
  drule_all bulk_decode_actual_cuts >>
  disch_then (qx_choose_then `addr` (qx_choose_then `c1` (qx_choose_then `cnt`
    (qx_choose_then `c2` (qx_choose_then `r1` (qx_choose_then `r2`
      (map_every assume_tac o CONJUNCTS))))))) >>
  qabbrev_tac `cap = type_memory_bytes ce (ArrayT ty (Dynamic maxn))` >>
  qhdtm_assum `abi_malformed_entry`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_malformed_entry_def]) >>
  `alloca_inv s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  drule_all bulk_decode_buffer_bounds >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `lookup_var output s = SOME (n2w d)` by fs[eval_operand_def] >>
  `not_fresh_at st source /\ not_fresh_at st output /\
   (!x. hi = Var x ==> not_fresh_at st x)` by
    (qpat_assum `EVERY (abi_decoder_operand_live st.cs_next_var) _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `hi` >>
     simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, loweringStateRelDefsTheory.not_fresh_at_def]) >>
  `maxn*abi_sz < dimword (:256) /\ 32 <= cap` by
    (`abi_sz = mem_sz` by simp[] >>
     qpat_assum `d+cap < dimword (:256)` mp_tac >>
     qpat_assum `cap = _ + _` (fn th => pure_rewrite_tac[th]) >>
     simp[] >> decide_tac) >>
  `LENGTH vs < dimword (:256)` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `maxn` >> simp[]) >>
  `w2n (mload (B+p) s) <= maxn /\ p+32+w2n (mload (B+p) s)*abi_sz <= L` by
    (qpat_assum `mload (B+p) s = _` SUBST1_TAC >>
     qpat_assum `abi_sz = _` SUBST_ALL_TAC >>
     asm_simp_tac bool_ss [w2n_n2w, LESS_MOD]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (qhdtm_assum `stmt_state_rel`
       (ACCEPT_TAC o MATCH_MP (SPEC_ALL bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp))) >>
  `p < dimword (:256)` by decide_tac >>
  mp_tac (Q.INST [`stride` |-> `type_memory_size tv`, `PG` |-> `PG`] bulk_decode_header_ghosts_mode) >>
  impl_tac >- gvs[AC ADD_ASSOC ADD_COMM] >>
  disch_then (qx_choosel_then [`G2`,`tn2`]
    (map_every assume_tac o CONJUNCTS o BETA_RULE o PURE_REWRITE_RULE [LET_THM])) >>
  qabbrev_tac `s2 = r2 with vs_inst_idx := LENGTH c2.cs_current_insts` >>
  qabbrev_tac `t = actual with vs_inst_idx := LENGTH c2.cs_current_insts` >>
  `s2.vs_inst_idx = LENGTH c2.cs_current_insts /\
   run_inst_seq (emitted_insts c2 en) s2 = OK t` by
    simp[Abbr `s2`, Abbr `t`, run_inst_seq_inst_idx, exec_result_map_def] >>
  `not_fresh_at c2 source /\ not_fresh_at c2 output` by
    (`st.cs_next_var <= c2.cs_next_var` by
       (irule LESS_EQ_TRANS >> qexists_tac `c1.cs_next_var` >> simp[]) >>
     metis_tac[not_fresh_at_mono]) >>
  `LENGTH vs * mem_sz <= maxn * mem_sz` by simp[LE_MULT_RCANCEL] >>
  `B+p+32 < dimword (:256) /\ d+32 < dimword (:256) /\
   LENGTH vs * mem_sz < dimword (:256) /\
   B+L <= s2.vs_alloca_next /\ d+cap <= s2.vs_alloca_next /\
   p+32+LENGTH vs*mem_sz <= L /\ 32+LENGTH vs*mem_sz <= cap` by
    (`p+32+LENGTH vs*mem_sz <= L` by
       (qpat_assum `p + 32 + w2n (mload (B+p) s)*abi_sz <= L` mp_tac >>
        gvs[w2n_n2w]) >>
     `maxn * mem_sz < dimword (:256)` by
       (qpat_assum `maxn * abi_sz < dimword (:256)` mp_tac >> gvs[]) >>
     qpat_assum `s2.vs_alloca_next = s.vs_alloca_next` (fn th => rewrite_tac[th]) >>
     qpat_assum `mem_sz = type_memory_size tv` SUBST_ALL_TAC >>
     qpat_assum `B+L <= s.vs_alloca_next` mp_tac >>
     qpat_assum `d+cap <= s.vs_alloca_next` mp_tac >>
     qpat_assum `B+L < dimword (:256)` mp_tac >>
     qpat_assum `d+cap < dimword (:256)` mp_tac >>
     qpat_assum `p+32+LENGTH vs*type_memory_size tv <= L` mp_tac >>
     qpat_assum `maxn*type_memory_size tv < dimword (:256)` mp_tac >>
     qpat_assum `LENGTH vs*type_memory_size tv <= maxn*type_memory_size tv` mp_tac >>
     qpat_assum `cap = 32+maxn*type_memory_size tv` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `eval_operand cnt s2 = SOME (n2w (LENGTH vs))` by simp[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s2` by
    (strip_tac >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` (drule_then assume_tac) >>
     `allocas_below_fmp s2 <=> allocas_below_fmp r2` by
       simp[Abbr `s2`, allocas_below_fmp_def] >>
     PURE_ASM_REWRITE_TAC [] >>
     `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
     `inst_extends st c1 /\ inst_extends c1 c2` by
       (conj_tac >- (drule abi_decode_dynarray_memory_prefix_shape >> simp[]) >>
        drule_all abi_decode_array_header_shape >> simp[]) >>
     `inst_extends c2 en` by
       (qpat_x_assum `abi_decode_bulk_payload _ _ _ _ _ _ _ = _` mp_tac >>
        simp[abi_decode_bulk_payload_def, abiDecoderRangeTheory.compile_abi_dec_addr_zero,
             abi_decode_copy_opcode_def, comp_bind_def] >>
        pairarg_tac >> strip_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
        imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
        metis_tac[inst_extends_trans]) >>
     `emitted_insts st en = (emitted_insts st c1 ++ emitted_insts c1 c2) ++
          emitted_insts c2 en` by
       (`inst_extends st c2` by metis_tac[inst_extends_trans] >>
        metis_tac[emitted_insts_append, inst_extends_def, APPEND_ASSOC]) >>
     `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
        ~is_alloca_op i.inst_opcode /\ i.inst_opcode <> SETFMP /\
        i.inst_opcode <> DALLOCA) (emitted_insts st c1 ++ emitted_insts c1 c2)` by
       (drule_all abi_decoder_bulk_allocation_shape >>
        qpat_assum `emitted_insts st en = _`
          (fn th => simp_tac bool_ss [th, EVERY_APPEND]) >>
        pure_rewrite_tac[EVERY_MEM] >> rpt strip_tac >> res_tac >>
        fs[MEM_APPEND, abiDecoderVarSequenceTheory.abi_decoder_reentry_opcode_def] >>
        res_tac >> gvs[]) >>
     irule fragGasSeqPtrContextTheory.run_inst_seq_allocas_below_fmp >>
     qexistsl_tac [`emitted_insts st c1 ++ emitted_insts c1 c2`, `s`] >>
     simp[bop_run_inst_seq_append_ok] >> qexists_tac `r1` >> simp[]) >>
  drule_all abi_decode_bulk_payload_success_joint_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choose_then `G3` (qx_choose_then `tn3`
    (map_every assume_tac o CONJUNCTS)))) >>
  qabbrev_tac `u = actual with vs_inst_idx := LENGTH en.cs_current_insts` >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
    (s,G,tn) [] (OK u,G3,tn3)` by
    (rpt gen_tac >>
     `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK s2,G2,tn2)` by simp[] >>
     `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s2,G2,tn2) [] (OK u,G3,tn3)` by
       gvs[Abbr `t`, Abbr `u`] >>
     metis_tac[gas_origin_ptr_path_append, APPEND]) >>
  `!i. d <= i /\ i < d+32+LENGTH vs*mem_sz ==> i NOTIN tn3.t_mem` by
    (qpat_assum `tn3.t_mem = _` (fn th => pure_once_rewrite_tac [th]) >>
     qpat_assum `tn2.t_mem = _` (fn th => pure_once_rewrite_tac [th]) >>
     simp[NoAsms, IN_DIFF] >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `!mem. mem_agree_outside tn3.t_mem u.vs_memory mem ==>
    val_in_memory (ArrayTV tv (Dynamic maxn)) v d mem` by
    (`val_in_memory (ArrayTV tv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) d u.vs_memory` by
       fs[abi_valid_allocated_post_def, val_in_memory_dynarray] >>
     `val_wf (ArrayTV tv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs))` by
       (qpat_assum `val_in_memory _ _ _ _`
          (mp_then (Pos (el 2)) mp_tac (cj 1 typed_value_in_memory_wf)) >>
        simp[value_has_type_def]) >>
     rpt strip_tac >>
     `val_in_memory (ArrayTV tv (Dynamic (LENGTH vs))) (ArrayV (DynArrayV vs)) d mem` by
       (irule clean_window_value_robust >> conj_tac >- first_assum ACCEPT_TAC >>
        qexistsl [`tn3.t_mem`,`u.vs_memory`,`32+LENGTH vs*mem_sz`] >>
        conj_tac >-
          (rpt gen_tac >> disch_tac >>
           qpat_assum `!i. _ ==> i NOTIN tn3.t_mem` irule >>
           qpat_assum `d <= i /\ i < _` mp_tac >> pure_rewrite_tac[ADD_ASSOC] >> simp[NoAsms]) >>
        conj_tac >-
          (qpat_assum `mem_sz = type_memory_size tv` (fn th => rewrite_tac[th]) >>
           once_rewrite_tac[type_memory_size_def] >> simp[NoAsms]) >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     fs[val_in_memory_dynarray]) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decoder_bulk_allocation_shape >> strip_tac >>
  drule_all abi_valid_allocated_sequence_static >> strip_tac >>
  drule_all ctor_actual_sequence_world >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts st en)` by fs[EVERY_MEM] >>
  `alloca_history func u` by
    (simp[Abbr `u`] >> irule entry_straight_line_alloca_history >>
     conj_tac >- first_assum ACCEPT_TAC >> qexistsl [`s`,`st`] >> simp[]) >>
  `!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
    FLOOKUP G3 x = FLOOKUP G x /\ op_taint tn3 (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     `not_fresh_at st x` by fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, loweringStateRelDefsTheory.not_fresh_at_def] >>
     `st.cs_next_var <= c2.cs_next_var` by
       (irule LESS_EQ_TRANS >> qexists_tac `c1.cs_next_var` >> simp[]) >>
     `not_fresh_at c2 x` by metis_tac[not_fresh_at_mono] >> metis_tac[]) >>
  `ptr_covers G3 tn3 output u cap /\
   abi_decode_ptr_window G3 tn3 u source (n2w (B+p)) (L-p) /\ allocas_from lo u` by
    (qpat_assum `ptr_covers G3 tn3 output t cap` mp_tac >>
     qpat_assum `abi_decode_ptr_window G3 tn3 t source _ _` mp_tac >>
     qpat_assum `allocas_from lo t` mp_tac >>
     simp[NoAsms, Abbr `t`, Abbr `u`, abi_decode_ptr_window_def, lookup_var_def,
          allocas_from_def] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `!a. ~(d <= a /\ a < d+cap) ==> (a IN tn3.t_mem <=> a IN tn.t_mem)` by
    (qx_gen_tac `a` >> disch_tac >>
     `d+32+LENGTH vs*mem_sz <= d+cap` by
       (pure_rewrite_tac [GSYM ADD_ASSOC, LE_ADD_LCANCEL] >> first_assum ACCEPT_TAC) >>
     `d+32 <= d+cap` by
       (pure_rewrite_tac [LE_ADD_LCANCEL] >> first_assum ACCEPT_TAC) >>
     `d <= d+32` by simp[] >>
     `~(d <= a /\ a < d+32) /\ ~(d+32 <= a /\ a < d+32+LENGTH vs*mem_sz)` by
       (conj_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
        qpat_assum `~(d <= a /\ a < d+cap)` irule >>
        metis_tac[LESS_LESS_EQ_TRANS, LESS_EQ_TRANS]) >>
     qpat_assum `tn3.t_mem = _` (fn th => pure_once_rewrite_tac [th]) >>
     qpat_assum `tn2.t_mem = _` (fn th => pure_once_rewrite_tac [th]) >>
     simp[IN_DIFF]) >>
  qexistsl [`u`,`G3`,`tn3`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[Abbr `u`]
QED

Theorem abi_valid_allocated_joint_bulk:
  type_to_abi_dec_info sf ce (ArrayT ty (Dynamic maxn)) =
    DecDynArray ei abi_sz mem_sz F maxn /\ ~dec_info_needs_clamp ei ==>
  !v ctx func cenv cx es st en source hi output B L xs p d dstid live ceiling s H0.
  abi_valid_allocated_entry H0 ce env sf (ArrayT ty (Dynamic maxn))
    (ArrayTV tv (Dynamic maxn)) v ctx func cenv cx es st en (Lit 0w) hi
    (Var source) (Var output) B L xs p d dstid live ceiling s ==>
  !G tn PG lo.
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  ptr_covers G tn output s (type_memory_bytes ce (ArrayT ty (Dynamic maxn))) /\
  (?base sz. FLOOKUP G source = SOME (base,sz) /\ 0 < sz) /\
  abi_decode_end_operand G tn (Var source) hi /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
  ?u G' tn'.
    abi_valid_allocated_post (ArrayTV tv (Dynamic maxn)) v ctx func cenv cx es st en
      ceiling dstid d (type_memory_bytes ce (ArrayT ty (Dynamic maxn))) s u /\
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,G',tn')) /\
    ptr_covers G' tn' output u (type_memory_bytes ce (ArrayT ty (Dynamic maxn))) /\
    abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
    (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
      val_in_memory (ArrayTV tv (Dynamic maxn)) v d mem) /\
    (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!a. ~(d <= a /\ a < d+type_memory_bytes ce (ArrayT ty (Dynamic maxn))) /\
      ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u a 1 ==>
      (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
    alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_valid_allocated_joint_bulk_mode)
QED
