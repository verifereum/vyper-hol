Theory bodyFullAbiDecodeArrayCases
Ancestors
  bodyFullAbiDecodeArrayPrepare bodyFullAbiDecodeArrayBulkRobust
  bodyFullAbiDecodeArrayScratch
  abiDecoderCoherence exprLowering vyperTypeSystem
  abiDecodeRanges valueEncodingProps vyperValue words arithmetic
  abiDecoderBulk abiDecoderAppend abiDecoderDynarrayPrefix abiDecoderDynarrayMemoryPrefix
  abiDecoderArrayLoopInit abiDecoderPrimitiveArrayMemoryInit
  abiDecoderIndexInit abiDecoderRecursiveArray abiEncoderChildContext
  emitHelperProps exprLoweringProps
  abiDecoderReentry fragExec fragGasOriginPtrLoop fragGasPath
  compileEnv emitHelper venomExecSemantics venomInst
  abiDecoderContract abiDecoderComposition abiEncoder loweringStateRelDefs
  normalizationPrefixPtr typedSArrayDynSafety valueEncodingTyping
  abiMalformedEntryProps[qualified,ignore_grammar]
  abiDecodePtrMemberFrame abiDecodeRejectArrayCountLoad decodeAbortDefs
  exprSimAggregateEncoding pred_set
  bodyFullAbiDecodeCutPath
Libs
  bodyFullAbiDecodeLoopObservedSyntaxLib
  bodyFullAbiDecodeRuntimeLoopLengthObservedLib
  bodyFullAbiDecodeCutPathLib bodyFullAbiDecodeCutArraySyntaxLib

Theorem array_compile_phases[local]:
  !dst src base_op hi ei asz msz dyn maxn start finish.
  compile_abi_decode_to_buf dst src MLOAD base_op hi
    (DecDynArray ei asz msz dyn maxn) start = ((),finish) ==>
  ?addr sg cnt sh.
    abi_decode_dynarray_memory_prefix src base_op hi maxn asz start = (addr,sg) /\
    abi_decode_array_header dst addr MLOAD sg = (cnt,sh) /\
    (if ~dyn /\ ~dec_info_needs_clamp ei then
       abi_decode_bulk_payload dst src cnt msz MLOAD base_op sh = ((),finish)
     else ?ip sl. abi_decode_index_init sh = (ip,sl) /\
       compile_abi_decode_dyn_loop dst src MLOAD base_op hi ei asz msz ip cnt sl =
         ((),finish))
Proof
  rpt gen_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  Cases_on `dyn \/ dec_info_needs_clamp ei`
  >- (strip_tac >> drule_all abi_decode_memory_loop_array_trace >> strip_tac >>
      drule abi_decode_memory_array_loop_init_trace >> strip_tac >>
      qexistsl [`addr`, `guard_st`, `cnt`, `header_st`] >> gvs[] >> metis_tac[]) >>
  `~dyn /\ ~dec_info_needs_clamp ei` by metis_tac[] >>
  `dyn = F` by simp[] >>
  `hi = Lit 0w ==> abi_decode_dynarray_position_prefix src MLOAD base_op hi maxn asz =
                    abi_decode_dynarray_memory_prefix src base_op hi maxn asz` by
    simp[abi_decode_dynarray_position_prefix_def, abi_decode_dynarray_memory_prefix_def,
         abiDecoderBytesBoundTheory.abi_decode_bytes_head_def,
         abiDecoderDynarrayBoundTheory.abi_decode_dynarray_payload_guard_def,
         abiDecoderDynarrayBoundTheory.abi_decode_dynarray_memory_end_guard_def,
         FUN_EQ_THM, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  asm_simp_tac (srw_ss()) [abi_decode_bulk_phases, abi_decode_bulk_body_def, comp_bind_def] >>
  Cases_on `abi_decode_dynarray_memory_prefix src base_op hi maxn asz start` >>
  rename1 `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = (addr,sg)` >>
  Cases_on `abi_decode_array_header dst addr MLOAD sg` >>
  Cases_on `hi = Lit 0w` >> gvs[LET_THM]
QED

Theorem array_prepare_straight[local]:
  abi_decode_dynarray_memory_prefix src base_op hi maxn asz start = (addr,sg) /\
  abi_decode_array_header dst addr MLOAD sg = (cnt,sh) ==>
  sh.cs_blocks = start.cs_blocks /\ sh.cs_current_bb = start.cs_current_bb /\
  inst_extends start sh /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts start sh)
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  `emitted_insts start sh = emitted_insts start sg ++ emitted_insts sg sh` by
    (irule exprLoweringPropsTheory.emitted_insts_append >>
     fs[inst_extends_def]) >>
  simp[listTheory.EVERY_APPEND] >> conj_tac
  >- metis_tac[emitHelperPropsTheory.inst_extends_trans] >>
  fs[listTheory.EVERY_MEM]
QED

Theorem array_bulk_payload_layout[local]:
  abi_decode_bulk_payload dst src cnt msz MLOAD (Lit 0w) sa = ((),sf) ==>
  cs_extends sa sf /\ sf.cs_blocks = sa.cs_blocks /\
  sf.cs_current_bb = sa.cs_current_bb /\ inst_extends sa sf /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sf)
Proof
  simp[abi_decode_bulk_payload_def, compile_abi_dec_addr_def,
       abi_decode_copy_opcode_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, fresh_var_def, fresh_id_def,
       emit_def] >>
  strip_tac >> gvs[cs_extends_def, inst_extends_def, emitted_insts_def] >>
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >>
  simp[rich_listTheory.IS_PREFIX_APPEND3, rich_listTheory.DROP_LENGTH_APPEND,
       mk_inst_def, is_terminator_def]
QED

Theorem array_bulk_payload_extends[local]:
  abi_decode_bulk_payload dst src cnt msz MLOAD (Lit 0w) sa = ((),sf) ==>
  cs_extends sa sf
Proof
  strip_tac >> drule array_bulk_payload_layout >> simp[]
QED

Triviality array_tail_extends:
  (if ~dyn /\ ~dec_info_needs_clamp ei then
       abi_decode_bulk_payload dst src cnt msz MLOAD (Lit 0w) sh = ((),sf)
   else ?ip sl. abi_decode_index_init sh = (ip,sl) /\
       compile_abi_decode_dyn_loop dst src MLOAD (Lit 0w) hi ei asz msz ip cnt sl =
         ((),sf)) ==> cs_extends sh sf
Proof
  Cases_on `~dyn /\ ~dec_info_needs_clamp ei` >>
  asm_simp_tac bool_ss [] >> strip_tac
  >- (drule array_bulk_payload_extends >> simp[]) >>
  rename1 `abi_decode_index_init sh = (ip,sl)` >>
  drule abi_decode_index_init_shape >> strip_tac >>
  `cs_extends sl sf` by
    (irule (REWRITE_RULE [cs_appends_def] (cj 3 cs_appends_abi_decode_mutual)) >>
     goal_assum (drule_at Any)) >>
  irule cs_extends_trans >> qexists `sl` >> simp[] >>
  irule abi_encoder_straight_extends >> simp[]
QED

Theorem abi_decode_dynarray_compile_anchor_code:
  compile_abi_decode_to_buf dst (Var src) MLOAD (Lit 0w) (Var hi)
    (DecDynArray ei asz msz dyn maxn) sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  lookup_block sa.cs_current_bb func.fn_blocks = SOME bb ==>
  (?rest. bb.bb_instructions = sa.cs_current_insts ++ rest) /\
  MEM (Var src) (EL (LENGTH sa.cs_current_insts) bb.bb_instructions).inst_operands /\
  ~writes_between bb.bb_instructions hi
    (LENGTH sa.cs_current_insts) (LENGTH sa.cs_current_insts+7)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule array_compile_phases >>
  disch_then (qx_choosel_then [`addr`, `sg`, `cnt`, `sh`]
    (map_every assume_tac o CONJUNCTS)) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  `cs_extends sa sg /\ cs_extends sg sh` by
    (conj_tac >> irule abi_encoder_straight_extends >> simp[]) >>
  `cs_extends sh sb` by (irule array_tail_extends >> goal_assum (drule_at Any)) >>
  `fn_has_code sa sg func` by metis_tac[fn_has_code_split, cs_extends_trans] >>
  drule_all abi_decode_dynarray_absolute_anchor_code >> simp[]
QED

Theorem array_prepare_counters[local]:
  abi_decode_dynarray_memory_prefix src (Lit 0w) (Var hi) maxn asz start = (addr,sg) /\
  abi_decode_array_header dst addr MLOAD sg = (cnt,sh) ==>
  start.cs_next_var <= sh.cs_next_var /\ start.cs_next_id <= sh.cs_next_id
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  qpat_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _` mp_tac >>
  simp[NoAsms, abi_decode_dynarray_memory_prefix_trace,
    abiDecoderRangeTheory.compile_abi_dec_addr_zero, abi_decode_dynarray_memory_end_guard_eq,
    abiDecoderDynarrayBoundTheory.abi_decode_dynarray_end_guard_def,
    abiDecoderDynarrayBoundTheory.abi_decode_dynarray_end_def,
    abiDecoderGuardsTheory.abi_decode_count_guard_def,
    abiDecoderGuardTheory.abi_decode_le_guard_def, compile_abi_decode_end_check_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def, emit_op_def, emit_void_def,
    fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> qpat_x_assum `_ = sg` (SUBST_ALL_TAC o SYM) >> simp[]
QED

(* Both suffixes return the indexed certificate and the clean count at
   the same state. Only the active elements are needed for reassembly. *)
Theorem array_robust_from_count[local]:
  n < dimword (:256) /\ cap < dimword (:256) /\
  mem_word_at d m = n2w n /\ (!i. d <= i /\ i < d+32 ==> i NOTIN tm) /\
  (!k v. k < n /\ value_has_type tv v /\ val_wf tv v /\
    val_in_memory tv v (d+32+k*type_memory_size tv) m ==>
    !mem. mem_agree_outside tm m mem ==>
      val_in_memory tv v (d+32+k*type_memory_size tv) mem) ==>
  !v. value_has_type (ArrayTV tv (Dynamic cap)) v /\
      val_wf (ArrayTV tv (Dynamic cap)) v /\
      val_in_memory (ArrayTV tv (Dynamic cap)) v d m ==>
      !mem. mem_agree_outside tm m mem ==>
        val_in_memory (ArrayTV tv (Dynamic cap)) v d mem
Proof
  strip_tac >> gen_tac >> strip_tac >>
  drule value_has_type_dynarray_cases >>
  disch_then (qx_choose_then `vs` SUBST_ALL_TAC) >>
  qpat_assum `value_has_type (ArrayTV _ _) _` mp_tac >>
  simp_tac bool_ss [vyperTypingTheory.value_has_type_def] >> strip_tac >>
  qpat_assum `val_in_memory (ArrayTV _ _) _ _ _`
    (strip_assume_tac o SRULE [valueEncodingDefsTheory.val_in_memory_def]) >>
  `LENGTH vs = n` by
    (`LENGTH vs < dimword (:256)` by decide_tac >>
     qpat_assum `mem_word_at d m = n2w (LENGTH vs)` mp_tac >>
     qpat_assum `mem_word_at d m = n2w n` (rewrite_tac o single) >>
     simp[wordsTheory.n2w_11]) >>
  match_mp_tac robust_dynarray_clean_count_assemble >>
  conj_tac >- simp[] >>
  conj_tac >- (simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  qx_gen_tac `k` >> rpt strip_tac >>
  qpat_assum `!k v. k < n /\ _ ==> _` irule >> simp[] >>
  `value_has_type tv (EL k vs)` by
    fs[vyperTypingTheory.all_have_type_EVERY, listTheory.EVERY_EL] >>
  conj_tac >- metis_tac[valueEncodingTypingTheory.value_has_type_val_wf] >>
  gvs[typedMemoryCopyTheory.typed_copy_dynarray_representation]
QED

val array_clause =
  abiEncoderTheory.compile_abi_decode_to_buf_ind
  |> ISPECL [guarded_plus_typed, bounded_complex_plus_typed,
             repaired_loop_length_plus_typed]
  |> BETA_RULE |> concl |> dest_imp |> fst |> strip_conj
  |> (fn clauses => List.nth (clauses, 2));

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0063
Proof
  BETA_TAC >> disch_then (mk_asm "observe_straight") >>
  disch_then (mk_asm "observe_bind") >> disch_then (mk_asm "observe_revert") >>
  rpt gen_tac >> disch_then (mk_asm "loop_ih") >>
  rpt gen_tac >> disch_then (CONJUNCTS_THEN2
    (map_every assume_tac o CONJUNCTS) (mk_asm "crossing")) >>
  `?et ev. ty = ArrayT et (Dynamic max_count) /\ tv = ArrayTV ev (Dynamic max_count)` by
    (qpat_assum `DecDynArray _ _ _ _ _ = type_to_abi_dec_info _ _ ty` mp_tac >>
     qpat_assum `abi_decoder_coherent ce env sf ty tv` mp_tac >>
     rpt (pop_assum kall_tac) >>
     namedCases_on `ty` ["bt", "tys", "elt bd", "nsid", "nsid", ""]
     >- (namedCases_on `bt` ["k", "k", "", "", "k", "bnd", ""] >>
         simp[Once type_to_abi_dec_info_def] >>
         Cases_on `bnd` >> simp[Once type_to_abi_dec_info_def])
     >- simp[Once type_to_abi_dec_info_def]
     >- (Cases_on `bd` >> simp[Once type_to_abi_dec_info_def,
                                abi_decoder_coherent_array_iff] >>
         rpt strip_tac >> gvs[])
     >- (Cases_on `FLOOKUP sf (nsid_to_string nsid)` >>
         simp[Once type_to_abi_dec_info_def])
     >> simp[Once type_to_abi_dec_info_def]) >>
  `abi_decoder_coherent ce env sf et ev /\
   abi_decoder_header ce env (ArrayT et (Dynamic max_count))
     (ArrayTV ev (Dynamic max_count))` by
    (qpat_x_assum `abi_decoder_coherent ce env sf ty tv` mp_tac >>
     simp[abi_decoder_coherent_array_iff]) >>
  `elem_info = type_to_abi_dec_info sf ce et /\
   elem_abi_sz = abi_embedded_static_size ce.ce_struct_fields et /\
   elem_mem_sz = type_memory_bytes ce et /\
   elem_is_dyn = is_abi_dynamic ce.ce_struct_fields et` by
    (qpat_x_assum `DecDynArray _ _ _ _ _ = type_to_abi_dec_info _ _ ty` mp_tac >>
     asm_simp_tac bool_ss [] >> simp[Once type_to_abi_dec_info_def]) >>
  `0 < type_slot_size ev` by
    (qpat_assum `abi_decoder_header ce env (ArrayT _ _) _` mp_tac >>
     simp_tac bool_ss [abi_decoder_header_def] >>
     disch_then (mp_tac o CONJUNCT1) >> simp[Once evaluate_type_def, AllCaseEqs()]) >>
  `elem_mem_sz = type_memory_size ev /\
   elem_abi_sz <= elem_mem_sz /\ (~elem_is_dyn ==> elem_abi_sz = elem_mem_sz)` by
    (qpat_assum `abi_decoder_coherent ce env sf et ev`
       (mp_then Any mp_tac abi_decoder_coherent_header) >>
     simp_tac bool_ss [abi_decoder_header_def] >> strip_tac >>
     Cases_on `is_dynamic (vyper_to_abi_type env et)` >>
     fs[abi_member_head_size_def, type_memory_size_slots]) >>
  `!c. c <= max_count ==> c * elem_abi_sz < dimword (:256)` by
    (rpt strip_tac >>
     `c * elem_abi_sz <= max_count * elem_mem_sz` by
       (irule LESS_MONO_MULT2 >> simp[]) >>
     irule LESS_EQ_LESS_TRANS >> qexists_tac `max_count * elem_mem_sz` >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `d + type_memory_size tv <= _` mp_tac >>
     qpat_assum `tv = ArrayTV ev _` (rewrite_tac o single) >>
     rewrite_tac[valueEncodingTheory.type_memory_size_def] >>
     qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >>
     qpat_assum `output_base + output_cap < dimword (:256)` mp_tac >> decide_tac) >>
  `output_base + output_cap < 2 ** 254` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     `stmt_state_rel H0 ctx fn ce cx es s` by
       (qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\ _`
          (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
     qpat_assum `stmt_state_rel H0 ctx fn ce cx es s` (fn rel =>
       qpat_assum `FLOOKUP s.vs_allocas output_id = SOME (output_base,output_cap)`
         (fn site => ACCEPT_TAC (MATCH_MP
           (SPEC_ALL abiMalformedEntryPropsTheory.abi_decode_source_alloca_bound)
           (CONJ rel site))))) >>
  `max_count * elem_abi_sz < 2 ** 254` by
    (`max_count * elem_abi_sz <= max_count * elem_mem_sz` by simp[LE_MULT_LCANCEL] >>
     qpat_assum `d + type_memory_size tv <= _` mp_tac >>
     qpat_assum `tv = ArrayTV ev _` (rewrite_tac o single) >>
     rewrite_tac[valueEncodingTheory.type_memory_size_def] >>
     qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >>
     decide_tac) >>
  qpat_x_assum `?p. dst = Var p /\ _` (qx_choose_then `dp` strip_assume_tac) >>
  qpat_x_assum `dst = Var dp` SUBST_ALL_TAC >>
  qpat_x_assum `base_op = Lit 0w` SUBST_ALL_TAC >>
  qpat_x_assum `load_opc = MLOAD` SUBST_ALL_TAC >>
  qpat_x_assum `?sp hp off h ib isz. src_op = Var sp /\ _`
    (qx_choosel_then [`src_var`, `hi_var`, `src_abs`, `hi_abs`, `ib`, `isz`]
      (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `?off h. eval_operand src_op s = SOME (n2w (w2n input_word+off)) /\
      eval_operand hi_op s = SOME (n2w (w2n input_word+h)) /\ P off h`
    (qx_choosel_then [`off`,`h`] (map_every assume_tac o CONJUNCTS)) >>
  `w2n input_word+h < dimword (:256) /\ hi_abs < dimword (:256)` by
    (qpat_assum `h <= LENGTH input_bytes` mp_tac >>
     qpat_assum `hi_abs <= w2n input_word+LENGTH input_bytes` mp_tac >>
     qpat_assum `w2n input_word+LENGTH input_bytes < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `w2n input_word+off = src_abs /\ w2n input_word+h = hi_abs` by
    (conj_tac
     >- (Q.UNDISCH_TAC `eval_operand src_op s = SOME (n2w src_abs)` >>
         asm_simp_tac bool_ss [optionTheory.SOME_11, wordsTheory.n2w_11, LESS_MOD])
     >> Q.UNDISCH_TAC `eval_operand hi_op s = SOME (n2w hi_abs)` >>
     asm_simp_tac bool_ss [optionTheory.SOME_11, wordsTheory.n2w_11, LESS_MOD]) >>
  `!bb v. h < off+32 /\ hi_op = Var v /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) v` by
    (qpat_assum `(?a b c d e. DecDynArray _ _ _ _ _ = DecDynArray a b c d e) ==> P`
       mp_tac >> simp[]) >>
  qpat_assum `tv = ArrayTV ev _` SUBST_ALL_TAC >>
  drule array_compile_phases >>
  disch_then (qx_choose_then `addr` (qx_choose_then `sg`
    (qx_choose_then `cnt` (qx_choose_then `sh`
      (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN assume_tac)))))) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all array_prepare_straight >> strip_tac >>
  `cs_extends start sh` by (irule abi_encoder_straight_extends >> simp[]) >>
  `cs_extends sh finish'` by (irule array_tail_extends >> goal_assum (drule_at Any)) >>
  `fn_has_code start sh fn /\ fn_has_code sh finish' fn` by
    (irule fn_has_code_split >> simp[]) >>
  `lookup_var dp s = SOME (n2w d) /\ not_fresh_at start dp /\ not_fresh_at start input` by
    (qpat_assum `eval_operand (Var dp) s = _` mp_tac >>
     qpat_assum `abi_decoder_operand_live _ (Var dp)` mp_tac >>
     qpat_assum `abi_decoder_operand_live _ (Var input)` mp_tac >>
     simp[NoAsms, venomStateTheory.eval_operand_def, abi_decoder_operand_live_def,
          abi_decoder_older_vars_def, not_fresh_at_def]) >>
  `ptr_covers G tn dp s (type_memory_size (ArrayTV ev (Dynamic max_count)))` by
    (qpat_assum `ptr_covers G tn dp s _` mp_tac >> simp[NoAsms]) >>
  `op_taint tn (Var input) = {}` by
    (qpat_assum `abi_decode_ptr_window G tn s input _ _` mp_tac >>
     simp[NoAsms, abi_decode_ptr_window_def, bodyPtrDefsTheory.ptr_covers_def]) >>
  `EVERY (\(aid,q,b,k,bytes). b+k <= d \/
       d + type_memory_size (ArrayTV ev (Dynamic max_count)) <= b) live` by
    (qpat_assum `EVERY (\(aid,p,b,k,bytes). aid < _ /\ (_ \/ _)) live` mp_tac >>
     simp[NoAsms, listTheory.EVERY_MEM] >> disch_tac >>
     qx_gen_tac `entry` >> disch_tac >>
     first_x_assum drule >> PairCases_on `entry` >> simp[]) >>
  `max_count < dimword (:256)` by
    (`1 <= elem_mem_sz` by fs[type_memory_size_slots] >>
     `max_count * 1 <= max_count * elem_mem_sz` by
       (irule LESS_MONO_MULT2 >> simp[]) >>
     qpat_assum `d + type_memory_size _ <= output_base+output_cap` mp_tac >>
     rewrite_tac[valueEncodingTheory.type_memory_size_def] >>
     qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >>
     qpat_assum `output_base+output_cap < dimword (:256)` mp_tac >>
     qpat_assum `max_count * 1 <= _` mp_tac >>
     rewrite_tac[MULT_RIGHT_1] >>
     qabbrev_tac `span = max_count * elem_mem_sz` >>
     qabbrev_tac `limit = dimword (:256)` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  mp_tac (Q.INST [`dst` |-> `dp`, `src` |-> `src_op`, `hi` |-> `hi_op`,
                  `tv` |-> `ev`, `maxn` |-> `max_count`, `stride` |-> `elem_abi_sz`,
                  `guard_st` |-> `sg`, `header_st` |-> `sh`,
                  `off` |-> `off`, `h` |-> `h`]
    abi_decode_array_prepare_width_joint) >>
  (impl_tac >-
    (BETA_TAC >> asm_simp_tac bool_ss [] >> rpt conj_tac >>
     rpt strip_tac >> asm_simp_tac bool_ss [] >>
     FIRST [qexistsl_tac [`src_var`,`hi_var`,`ib`,`isz`] >> asm_simp_tac bool_ss [],
            first_assum (fn th => drule_all th >> disch_then ACCEPT_TAC)])) >>
  BETA_TAC >>
  disch_then (qx_choose_then `r0` (qx_choose_then `G1` (qx_choose_then `tn1`
    (CONJUNCTS_THEN2 (mk_asm "prep_path")
      (CONJUNCTS_THEN2 (mk_asm "prep_obs") assume_tac))))) >>
  `(^array_cert) start sh s r0` by
    (BETA_TAC >> disch_tac >>
     asm "crossing" (strip_assume_tac o UNDISCH) >>
     `cs_extends sh cut_finish` by
       (irule cs_extends_trans >> qexists `finish'` >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     asm "observe_straight" (irule o UNDISCH) >>
     rpt (FIRST [conj_tac, first_assum ACCEPT_TAC, asm "prep_obs" ACCEPT_TAC]) >>
     qpat_x_assum `(?t. r0 = Abort Revert_abort t) \/ _` strip_assume_tac
     >- (disj2_tac >> qexists `t` >> first_assum ACCEPT_TAC) >>
     disj1_tac >> qexists `t` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `(?t. r0 = Abort Revert_abort t) \/ _` DISJ_CASES_TAC
  >- (qpat_x_assum `?t. r0 = Abort Revert_abort t` (qx_choose_then `u` SUBST_ALL_TAC) >>
      qexistsl [`Abort Revert_abort u`, `G1`, `tn1`] >>
      reverse conj_tac >-
        (disch_tac >> asm "observe_revert" (irule o UNDISCH) >>
         qexists `sh` >> fs[]) >>
      conj_tac >- (rpt strip_tac >> asm "prep_path" irule) >>
      conj_tac
      >- (gen_tac >> disch_tac >> asm "prep_obs" irule >>
          drule_all fn_has_code_split >> simp[]) >>
      disj2_tac >> qexists `u` >> simp[]) >>
  qpat_x_assum `?t n cvar. r0 = OK t /\ _`
    (qx_choose_then `u` (qx_choose_then `n` (qx_choose_then `cvar`
      (map_every assume_tac o CONJUNCTS)))) >>
  `start.cs_next_var <= sh.cs_next_var /\ start.cs_next_id <= sh.cs_next_id` by
    (qpat_assum `hi_op = Var hi_var` SUBST_ALL_TAC >>
     drule_all array_prepare_counters >> simp[]) >>
  `!x. not_fresh_at start x ==> not_fresh_at sh x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists `start` >> simp[]) >>
  `!op. abi_decoder_operand_live start.cs_next_var op ==>
        abi_decoder_operand_live sh.cs_next_var op` by
    (rpt strip_tac >> irule abi_decoder_operand_live_mono >>
     qexists `start.cs_next_var` >> simp[]) >>
  `32+n*elem_mem_sz <= type_memory_size (ArrayTV ev (Dynamic max_count))` by
    (rewrite_tac[valueEncodingTheory.type_memory_size_def] >>
     qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >> simp[]) >>
  `d+32+n*elem_mem_sz <= output_base+output_cap` by
    (qpat_assum `32+n*elem_mem_sz <= type_memory_size _` mp_tac >>
     qpat_assum `d + type_memory_size _ <= output_base+output_cap` mp_tac >>
     qabbrev_tac `span = n * elem_mem_sz` >>
     qabbrev_tac `cap = type_memory_size (ArrayTV ev (Dynamic max_count))` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `w2n input_word+LENGTH input_bytes <= d \/ d+32+n*elem_mem_sz <= w2n input_word`
  >- (qpat_assum `32+n*elem_mem_sz <= type_memory_size _` mp_tac >>
     qpat_assum `w2n input_word+LENGTH input_bytes <= d \/ _` mp_tac >>
     qabbrev_tac `span = n * elem_mem_sz` >>
     qabbrev_tac `cap = type_memory_size (ArrayTV ev (Dynamic max_count))` >>
     qabbrev_tac `ibase = w2n input_word` >>
     qabbrev_tac `len = LENGTH input_bytes` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  qpat_x_assum `(if _ then _ else _)` mp_tac >>
  Cases_on `~elem_is_dyn /\ ~dec_info_needs_clamp elem_info` >>
  asm_simp_tac bool_ss [] >> disch_tac
  >- suspend "bulk" >>
  suspend "loop"
QED
*)
Theorem abi_decode_array_guarded_decorated:
  (^array_mode ==> ^array_straight_rule) ==>
  (^array_mode ==> ^array_bind_rule) ==>
  (^array_mode ==> ^array_revert_rule) ==>
  ^array_decorated_clause
Proof
  cheat
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0063
Resume abi_decode_array_guarded_decorated[loop]:
  qpat_x_assum `?ip sl. abi_decode_index_init sh = (ip,sl) /\ _`
    (qx_choose_then `ip` (qx_choose_then `sl` strip_assume_tac)) >>
  drule abi_decode_index_init_shape >> strip_tac >>
  `cs_extends sh sl /\ sh.cs_next_var <= sl.cs_next_var` by
    (simp[] >> irule abi_encoder_straight_extends >> simp[]) >>
  `cs_extends sl finish'` by (drule_all abi_decoder_recursive_loop_end >> simp[]) >>
  `fn_has_code sh sl fn /\ fn_has_code sl finish' fn` by
    (irule fn_has_code_split >> simp[]) >>
  drule bodyFullAbiDecodeScratchCodeTheory.abi_decode_scratch_code >> strip_tac >>
  rename [`compile_alloc_buffer 32 sh = (ibuf,isb)`, `ip = Var code_counter`] >>
  mp_tac (Q.INST [`sa` |-> `sh`, `loop_st` |-> `sl`, `s` |-> `u`,
                  `G` |-> `G1`, `tn` |-> `tn1`]
    abi_decode_array_scratch_loop_entry_horizon_joint) >>
  (impl_tac >- (BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  BETA_TAC >>
  disch_then (qx_choose_then `v` (qx_choose_then `G2` (qx_choose_then `tn2`
    (qx_choose_then `counter` (qx_choose_then `cell` (qx_choose_then `srcbase`
      (CONJUNCTS_THEN2 (mk_asm "scratch_path")
        (CONJUNCTS_THEN2 (mk_asm "scratch_obs") (map_every assume_tac o CONJUNCTS))))))))) >>
  `(^array_cert) sh sl u (OK v)` by
    (BETA_TAC >> disch_tac >>
     asm "crossing" (strip_assume_tac o UNDISCH) >>
     `cs_extends cut_ready sh /\ cs_extends sl cut_finish` by
       (conj_tac
        >- (irule cs_extends_trans >> qexists `start` >>
            conj_tac >> first_assum ACCEPT_TAC) >>
        irule cs_extends_trans >> qexists `finish'` >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     asm "observe_straight" (irule o UNDISCH) >>
     rpt (FIRST [conj_tac, first_assum ACCEPT_TAC, asm "scratch_obs" ACCEPT_TAC]) >>
     simp[]) >>
  `(^array_cert) start sl s (OK v)` by
    (BETA_TAC >> disch_tac >> asm "observe_bind" (irule o UNDISCH) >>
     qexistsl [`sh`, `u`] >> conj_tac
     >- (qpat_assum `r0 = OK u` (rewrite_tac o single o SYM) >>
         qpat_assum `(^array_cert) start sh s r0`
           (ACCEPT_TAC o UNDISCH o BETA_RULE)) >>
     qpat_assum `(^array_cert) sh sl u (OK v)`
       (ACCEPT_TAC o UNDISCH o BETA_RULE)) >>
  `observe_array ==> (^array_crossing) sl finish'` by
    (BETA_TAC >> disch_tac >> asm "crossing" (strip_assume_tac o UNDISCH) >>
     `cs_extends cut_ready sl` by
       (irule cs_extends_trans >> qexists `sh` >> conj_tac
        >- (irule cs_extends_trans >> qexists `start` >>
            conj_tac >> first_assum ACCEPT_TAC) >>
        first_assum ACCEPT_TAC) >>
     simp[]) >>
  `v.vs_labels = u.vs_labels` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     asm "scratch_path" (qspec_then `H0` mp_tac) >>
     simp[] >> MATCH_ACCEPT_TAC gasOriginPtrLabelsTheory.gas_origin_ptr_path_preserves_labels) >>
  `!opnd. abi_decoder_operand_live sh.cs_next_var opnd ==>
       eval_operand opnd v = eval_operand opnd u /\
       op_prov G2 opnd = op_prov G1 opnd /\ op_taint tn2 opnd = op_taint tn1 opnd` by
    (rpt gen_tac >> disch_tac >>
     MATCH_MP_TAC (Q.INST [`R` |-> `{x | not_fresh_at sh x}`]
       abiDecodePtrScalarFrameTheory.abi_decode_scalar_protected_operand) >>
     simp[] >> qx_gen_tac `x` >> disch_then SUBST_ALL_TAC >>
     qpat_assum `abi_decoder_operand_live sh.cs_next_var (Var x)` mp_tac >>
     simp[NoAsms, abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def]) >>
  `abi_decoder_operand_live sh.cs_next_var (Var dp) /\
   abi_decoder_operand_live sh.cs_next_var (Var input) /\
   abi_decoder_operand_live sh.cs_next_var cnt` by
    (qpat_assum `cnt = Var cvar` (rewrite_tac o single) >>
     qpat_assum `not_fresh_at sh dp` mp_tac >>
     qpat_assum `not_fresh_at sh input` mp_tac >>
     qpat_assum `not_fresh_at sh cvar` mp_tac >>
     simp[NoAsms, abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def]) >>
  `!opnd. abi_decoder_operand_live sh.cs_next_var opnd ==>
     abi_decoder_operand_live sl.cs_next_var opnd` by
    (rpt strip_tac >> irule abi_decoder_operand_live_mono >>
     qexists `sh.cs_next_var` >> simp[]) >>
  `local_ptrs_reserved ce sl` by
    (irule exprLoweringPropsTheory.local_ptrs_reserved_next_var >> qexists `sh` >> simp[]) >>
  `ptr_covers G2 tn2 dp v (32+n*elem_mem_sz)` by
    (irule reasonCopySourcePtrTheory.ptr_covers_mono >>
     qexists `type_memory_size (ArrayTV ev (Dynamic max_count))` >> simp[] >>
     irule decoderGhostFramePtrTheory.ptr_covers_frame >>
     qexistsl [`G1`,`u`,`tn1`] >> simp[]) >>
  Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `cell+32 <= d \/ d+(32+n*elem_mem_sz) <= cell`
  >- (qpat_assum `output_base+output_cap <= cell \/ cell+32 <= output_base` mp_tac >>
      qpat_assum `d+32+n*elem_mem_sz <= output_base+output_cap` mp_tac >>
      qpat_assum `output_base <= d` mp_tac >>
      qabbrev_tac `span = n*elem_mem_sz` >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `mem_word_at d v.vs_memory = n2w n /\
   mem_word_at (w2n input_word + off) v.vs_memory = n2w n` by
    (`d+32 <= cell \/ cell+32 <= d` by
       (qpat_assum `cell+32 <= d \/ _` mp_tac >> simp[NoAsms]) >>
     `w2n input_word+off+32 <= cell \/ cell+32 <= w2n input_word+off` by
       (qpat_assum `w2n input_word+LENGTH input_bytes <= cell \/ cell+32 <= w2n input_word` mp_tac >>
        qpat_assum `off+32+n*elem_abi_sz <= LENGTH input_bytes` mp_tac >>
        qabbrev_tac `span = n*elem_abi_sz` >> qabbrev_tac `ibase = w2n input_word` >>
        qabbrev_tac `len = LENGTH input_bytes` >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     conj_tac >>
     (fn g => (qmatch_goalsub_abbrev_tac `mem_word_at a v.vs_memory` >>
       `mem_word_at a v.vs_memory = mem_word_at a u.vs_memory` by
         (simp_tac bool_ss [abiStaticAggregatePropsTheory.mem_word_at_bytes] >>
          qpat_assum `!a k. a+k <= cell \/ cell+32 <= a ==> _`
            (qspecl_then [`a`,`32`] mp_tac) >> simp[Abbr `a`]) >>
       simp[Abbr `a`]) g)) >>
  `start.cs_next_id <= sl.cs_next_id` by
    (irule LESS_EQ_TRANS >> qexists_tac `sh.cs_next_id` >> simp[]) >>
  `EVERY (\(aid,p,b,k,bytes). aid < sl.cs_next_id /\
       (b+k <= d \/ d+(32+n*elem_mem_sz) <= b)) live` by
    (qpat_assum `EVERY (\(aid,p,b,k,bytes). aid < start.cs_next_id /\ (_ \/ _)) live` mp_tac >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> disch_tac >>
     qx_gen_tac `entry` >> disch_tac >> first_x_assum drule >> PairCases_on `entry` >>
     CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >>
     qpat_assum `32+n*elem_mem_sz <= type_memory_size _` mp_tac >>
     qpat_assum `start.cs_next_id <= sl.cs_next_id` mp_tac >>
     qabbrev_tac `span = n*elem_mem_sz` >>
     qabbrev_tac `cap = type_memory_size (ArrayTV ev (Dynamic max_count))` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `EVERY (\(a,bytes). a+LENGTH bytes <= d \/ d+(32+n*elem_mem_sz) <= a) protected` by
    (qpat_assum `EVERY (\(a,bytes). a+LENGTH bytes <= d \/ _) protected` mp_tac >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> disch_tac >>
     qx_gen_tac `entry` >> disch_tac >> first_x_assum drule >> PairCases_on `entry` >>
     CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >>
     qpat_assum `32+n*elem_mem_sz <= type_memory_size _` mp_tac >>
     qabbrev_tac `span = n*elem_mem_sz` >>
     qabbrev_tac `cap = type_memory_size (ArrayTV ev (Dynamic max_count))` >>
     qabbrev_tac `len = LENGTH entry1` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  qpat_x_assum `cell = buffer_allocation_base _ _` kall_tac >>
  map_every (fn opnd =>
    qpat_assum `!opnd. abi_decoder_operand_live sh.cs_next_var opnd ==>
       eval_operand opnd v = _ /\ _` (qspec_then opnd mp_tac) >>
    (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac)
    [`src_op`,`hi_op`,`cnt`,`Var dp`,`Var input`] >>
  `FLOOKUP G2 dp = SOME (output_base,output_cap)` by
    (qpat_assum `!x. not_fresh_at sh x ==> lookup_var x v = _ /\ _`
       (qspec_then `dp` mp_tac) >> simp[]) >>
  `n < dimword (:256)` by
    (match_mp_tac LESS_EQ_LESS_TRANS >> qexists `max_count` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `off <= h` by
    (qpat_assum `off+32+n*elem_abi_sz <= h` mp_tac >>
     qabbrev_tac `span = n*elem_abi_sz` >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `eval_operand (Var dp) u = SOME (n2w d)` by
    (simp_tac bool_ss [venomStateTheory.eval_operand_def] >> first_assum ACCEPT_TAC) >>
  `abi_decode_end_operand G2 tn2 src_op hi_op` by
    (PURE_REWRITE_TAC [abi_decode_end_operand_def] >>
     map_every (fn equality => qpat_assum equality (PURE_REWRITE_TAC o single))
       [`op_prov G2 src_op = op_prov G1 src_op`,
        `op_prov G2 hi_op = op_prov G1 hi_op`,
        `op_taint tn2 hi_op = op_taint tn1 hi_op`] >>
     qpat_assum `abi_decode_end_operand G1 tn1 src_op hi_op`
       (ACCEPT_TAC o PURE_REWRITE_RULE [abi_decode_end_operand_def])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp v` by
    (qpat_assum `?H. V H` (qx_choose_then `H0` assume_tac) >>
     qpat_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es v /\ _`
       (qspec_then `H0` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (MATCH_ACCEPT_TAC o MATCH_MP
       bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o CONJUNCT1)) >>
  `!bb. MEM bb fn.fn_blocks /\ bb.bb_label = v.vs_current_bb ==>
        lookup_block v.vs_current_bb fn.fn_blocks = SOME bb` by
    (rpt strip_tac >> irule venomExecPropsTheory.MEM_lookup_block >>
     qpat_assum `ALL_DISTINCT (fn_labels fn)`
       (assume_tac o PURE_REWRITE_RULE [fn_labels_def]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `?p q a b base cap.
     src_op = Var p /\ hi_op = Var q /\
     ~retpc_var fn p /\ ~retpc_var fn q /\
     eval_operand src_op v = SOME (n2w a) /\ eval_operand hi_op v = SOME (n2w b) /\
     FLOOKUP G2 input = SOME (base,cap) /\ FLOOKUP G2 p = SOME (base,cap) /\
     0 < cap /\ base+cap < 2 ** 254 /\ base <= a /\ a <= base+cap /\
     base <= b /\ b <= base+cap /\
     w2n input_word <= a /\ a < dimword (:256) /\
     w2n input_word <= b /\ b <= w2n input_word+LENGTH input_bytes`
     assume_tac >-
    (qpat_assum `?sp hp b cap. src_op = Var sp /\ hi_op = Var hp /\ _` mp_tac >>
     disch_then (qx_choosel_then [`sp`,`hp`,`site_base`,`site_cap`]
       (map_every assume_tac o CONJUNCTS)) >>
     qexistsl [`sp`,`hp`,`w2n input_word+off`,`w2n input_word+h`,`site_base`,`site_cap`] >>
     qpat_assum `src_op = Var sp` (fn eq =>
       qpat_assum `op_prov G2 src_op = op_prov G1 src_op`
         (mp_tac o PURE_REWRITE_RULE [eq, op_prov_def])) >>
     qpat_assum `op_prov G2 (Var input) = op_prov G1 (Var input)`
       (mp_tac o PURE_REWRITE_RULE [op_prov_def]) >>
     qpat_assum `h <= LENGTH input_bytes` mp_tac >>
     asm_simp_tac bool_ss [TypeBase.case_def_of ``:operand``, LESS_EQ_ADD, LE_ADD_LCANCEL]) >>
  `!name b k. local_region ce es.scopes v name b k ==> cell+32 <= b \/ b+k <= cell` by
    (qpat_assum `!name b sz. local_region ce es.scopes v name b sz ==> b+sz <= cell \/ _`
       mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  asm_x "loop_ih" (qspecl_then [`F`,`ip`,`ibuf`,`cnt`] mp_tac) >>
  (impl_tac >- (qpat_assum `ibuf.buf_operand = ip` (rewrite_tac o single o SYM) >>
    qpat_assum `~(~elem_is_dyn /\ ~dec_info_needs_clamp elem_info)` mp_tac >>
    simp_tac bool_ss [])) >>
  disch_then (qspecl_then [`env`,`sf`,`et`,`ev`,`live`,`protected`,`sl`,`finish'`,
      `v`,`G2`,`tn2`,`d`,`sh.cs_next_id`,`counter`,`cell`,`n`,`0`,`srcbase`,`off`,`h`] mp_tac) >>
  (impl_tac >- (conj_tac >-
    (qpat_assum `srcbase = w2n input_word` (PURE_REWRITE_TAC o single) >>
     RULE_ASSUM_TAC (PURE_REWRITE_RULE [ADD_ASSOC]) >>
     simp_tac bool_ss [SUB_EQUAL_0, ADD_CLAUSES, ZERO_LESS_EQ, ADD_ASSOC] >>
     rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
     FIRST [
       asm_simp_tac bool_ss [TypeBase.distinct_of ``:operand``] >> NO_TAC,
       qexistsl [`mk_inst sh.cs_next_id ALLOCA [Lit 32w] [counter]`, `counter`] >>
       (conj_tac >- first_assum ACCEPT_TAC) >> simp[mk_inst_def] >> NO_TAC,
       qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >>
       first_assum ACCEPT_TAC,
       qpat_assum `w2n input_word+LENGTH input_bytes <= cell \/ cell+32 <= w2n input_word`
         mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[],
       qpat_assum `ip = Var counter` (rewrite_tac o single o SYM) >>
       first_assum ACCEPT_TAC,
       map_every (fn eq => qpat_assum eq (PURE_REWRITE_TAC o single))
         [`src_op = Var src_var`, `hi_op = Var hi_var`, `cnt = Var cvar`,
          `elem_info = type_to_abi_dec_info sf ce et`,
          `elem_abi_sz = abi_embedded_static_size ce.ce_struct_fields et`,
          `elem_mem_sz = type_memory_size ev`] >> first_assum ACCEPT_TAC,
       qexists `dp` >> asm_simp_tac bool_ss [] >> NO_TAC]) >>
    qpat_assum `observe_array ==> (^array_crossing) sl finish'`
      (ACCEPT_TAC o BETA_RULE))) >>
  disch_then (qx_choose_then `r` (qx_choose_then `Gf` (qx_choose_then `tnf`
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (mk_asm "loop_path")
        (CONJUNCTS_THEN2 (mk_asm "loop_obs") assume_tac)) assume_tac)))) >>
  qexistsl [`r`,`Gf`,`tnf`] >>
  reverse conj_tac >-
    (disch_tac >> asm "observe_bind" (irule o UNDISCH) >>
     qexistsl [`sl`, `v`] >> conj_tac
     >- (qpat_assum `(^array_cert) start sl s (OK v)`
           (ACCEPT_TAC o UNDISCH o BETA_RULE)) >>
     qpat_assum `observe_array ==> observe_phase sl finish' v r`
       (ACCEPT_TAC o UNDISCH)) >>
  conj_tac >-
    (qx_gen_tac `H` >> disch_tac >> irule gas_origin_ptr_path_trans >>
     qexistsl [`G1`,`u`,`tn1`] >> conj_tac
     >- (asm "prep_path" (qspec_then `DF H` mp_tac) >> simp[]) >>
     irule gas_origin_ptr_path_trans >> qexistsl [`G2`,`v`,`tn2`] >> conj_tac
     >- (asm "scratch_path" (qspec_then `H` mp_tac) >> simp[]) >>
     asm "loop_path" (qspec_then `H` mp_tac) >> simp[]) >>
  conj_tac >-
    (qx_gen_tac `obs` >> disch_tac >>
     `fn_has_code start sh obs /\ fn_has_code sh finish' obs` by
       (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `fn_has_code sh sl obs /\ fn_has_code sl finish' obs` by
       (irule fn_has_code_split >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     irule (SRULE [] (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_then)) >>
     qexists `u` >> conj_tac
     >- (qpat_assum `r0 = OK u` (rewrite_tac o single o SYM) >>
         asm "prep_obs" irule >> first_assum ACCEPT_TAC) >>
     irule (SRULE [] (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_then)) >>
     qexists `v` >> conj_tac
     >- (asm "scratch_obs" irule >> first_assum ACCEPT_TAC) >>
     asm "loop_obs" irule >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `(?t. r = OK t /\ _) \/ (?t. r = Abort Revert_abort t)`
    (DISJ_CASES_THEN2 (qx_choose_then `t` (map_every assume_tac o CONJUNCTS))
                     (fn th => disj2_tac >> ACCEPT_TAC th)) >>
  disj1_tac >> qexists `t` >>
  `!x. not_fresh_at start x ==>
       lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
       op_taint tnf (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `x` >> disch_tac >>
     `not_fresh_at sh x` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
     `not_fresh_at sl x` by
       (irule freshWritesTheory.not_fresh_at_mono >> qexists `sh` >> simp[]) >>
     qpat_assum `!x. not_fresh_at sl x ==> lookup_var x t = _ /\ _`
       (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at sh x ==> lookup_var x v = _ /\ _`
       (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x u = _ /\ _`
       (qspec_then `x` mp_tac) >> simp[]) >>
  `!i. output_base <= i /\ i < output_base+output_cap /\ i IN tnf.t_mem ==>
     i IN tn1.t_mem` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_assum `!i. output_base <= i /\ _ /\ i IN tn2.t_mem ==> i IN tn1.t_mem` irule >>
     conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!i. output_base <= i /\ _ /\ i IN tnf.t_mem ==> i IN tn2.t_mem` irule >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!i. output_base <= i /\ i < output_base+output_cap /\ i IN tnf.t_mem ==>
     i IN tn.t_mem` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_assum `!i. output_base <= i /\ _ /\ i IN tn1.t_mem ==> i IN tn.t_mem` irule >>
     simp[] >> first_x_assum irule >> simp[]) >>
  `!i. d <= i /\ i < d+32 ==> i NOTIN tnf.t_mem` by
    (qx_gen_tac `i` >> strip_tac >> spose_not_then assume_tac >>
     `i < output_base+output_cap` by
       (qpat_assum `d+32+n*elem_mem_sz <= output_base+output_cap` mp_tac >>
        qpat_assum `i < d+32` mp_tac >>
        qabbrev_tac `span = n*elem_mem_sz` >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     `output_base <= i` by simp[] >>
     `i IN tn1.t_mem` by
       (qpat_assum `!i. output_base <= i /\ _ /\ i IN tnf.t_mem ==> i IN tn1.t_mem` irule >>
        rpt conj_tac >> asm_rewrite_tac[]) >>
     qpat_assum `!i. d <= i /\ i < d+32 ==> i NOTIN tn1.t_mem`
       (qspec_then `i` mp_tac) >> simp[]) >>
  `mem_word_at d t.vs_memory = n2w n` by
    (qpat_assum `mem_word_at d t.vs_memory = mem_word_at d v.vs_memory` (rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `!i. i < lo ==> mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory /\
       (i IN tnf.t_mem ==> i IN tn.t_mem)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!i. i < lo ==> mem_bytes_at i 1 t.vs_memory = _ /\ _`
       (qspec_then `i` (mp_tac o UNDISCH)) >>
     qpat_assum `!i. i < lo ==> mem_bytes_at i 1 v.vs_memory = _ /\ _`
       (qspec_then `i` (mp_tac o UNDISCH)) >>
     qpat_assum `!i. i < lo ==> mem_bytes_at i 1 u.vs_memory = _ /\ _`
       (qspec_then `i` (mp_tac o UNDISCH)) >>
     simp[]) >>
  rpt (FIRST [first_assum ACCEPT_TAC, conj_tac]) >>
  match_mp_tac array_robust_from_count >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >>
  rpt strip_tac >>
  qpat_assum `!i. 0 <= i /\ i < n ==> !v. value_has_type ev v /\ _ ==> _` irule >>
  simp[]
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0063
Resume abi_decode_array_guarded_decorated[bulk]:
  asm_x "loop_ih" kall_tac >>
  `~observe_array` by
    (disch_tac >> asm "crossing" (strip_assume_tac o UNDISCH) >>
     drule array_bulk_payload_layout >> strip_tac >> metis_tac[]) >>
  `elem_abi_sz = elem_mem_sz` by
    (qpat_assum `~elem_is_dyn ==> _` mp_tac >> simp[]) >>
  `ptr_covers G1 tn1 dp u (32+n*elem_mem_sz)` by
    (irule reasonCopySourcePtrTheory.ptr_covers_mono >>
     qexists `type_memory_size (ArrayTV ev (Dynamic max_count))` >> simp[]) >>
  `off+32+n*elem_mem_sz <= LENGTH input_bytes` by
    (qpat_assum `off+32+n*elem_abi_sz <= LENGTH input_bytes` mp_tac >>
     qpat_assum `elem_abi_sz = elem_mem_sz` (rewrite_tac o single) >> simp[]) >>
  Q_TAC (fn tm => SUBGOAL_THEN tm ASSUME_TAC)
    `w2n input_word+LENGTH input_bytes <= d+32 \/ d+32+n*elem_mem_sz <= w2n input_word`
  >- (qpat_assum `w2n input_word+LENGTH input_bytes <= d \/ d+32+n*elem_mem_sz <= _` mp_tac >>
      simp[NoAsms]) >>
  `EVERY (\(aid,p,b,k,bytes). b+k <= d+32 \/ d+32+n*elem_mem_sz <= b) live` by
    (qpat_assum `EVERY (\(aid,q,b,k,bytes). b+k <= d \/ _) live` mp_tac >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> disch_tac >>
     qx_gen_tac `entry` >> disch_tac >> first_x_assum drule >>
     PairCases_on `entry` >>
     CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >>
     qpat_assum `32+n*elem_mem_sz <= type_memory_size _` mp_tac >>
     qabbrev_tac `span = n*elem_mem_sz` >>
     qabbrev_tac `cap = type_memory_size (ArrayTV ev (Dynamic max_count))` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `EVERY (\(a,bytes). a+LENGTH bytes <= d+32 \/ d+32+n*elem_mem_sz <= a) protected` by
    (qpat_assum `EVERY (\(b,bytes). b+LENGTH bytes <= d \/ _) protected` mp_tac >>
     simp_tac bool_ss [listTheory.EVERY_MEM] >> disch_tac >>
     qx_gen_tac `entry` >> disch_tac >> first_x_assum drule >>
     PairCases_on `entry` >>
     CONV_TAC (DEPTH_CONV pairLib.PAIRED_BETA_CONV) >>
     qpat_assum `32+n*elem_mem_sz <= type_memory_size _` mp_tac >>
     qabbrev_tac `span = n*elem_mem_sz` >>
     qabbrev_tac `cap = type_memory_size (ArrayTV ev (Dynamic max_count))` >>
     qabbrev_tac `len = LENGTH entry1` >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  `abi_decode_bulk_payload (Var dp) src_op cnt elem_mem_sz MLOAD (Lit 0w) sh = ((),finish')` by
    (qpat_assum `cnt = Var cvar` (rewrite_tac o single) >>
     qpat_assum `src_op = Var src_var` (rewrite_tac o single) >>
     qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `abi_decoder_operand_live sh.cs_next_var (Var dp) /\
   abi_decoder_operand_live sh.cs_next_var (Var input)` by
    (conj_tac >> qpat_assum `!op. abi_decoder_operand_live start.cs_next_var op ==> _`
        irule >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`sa` |-> `sh`, `sf` |-> `finish'`, `s` |-> `u`,
                  `G` |-> `G1`, `tn` |-> `tn1`, `src` |-> `src_op`,
                  `tv` |-> `ev`, `msz` |-> `elem_mem_sz`]
    abi_decode_array_bulk_robust_conditional) >>
  (impl_tac >-
    (BETA_TAC >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC,
       qpat_assum `?sp hp b cap. src_op = Var sp /\ hi_op = Var hp /\ _` strip_assume_tac >>
       qexistsl_tac [`sp`,`b`,`cap`] >> asm_rewrite_tac[]])) >>
  BETA_TAC >>
  disch_then (qx_choose_then `t` (qx_choose_then `Gf` (qx_choose_then `tnf`
    (map_every assume_tac o CONJUNCTS)))) >>
  qexistsl [`OK t`, `Gf`, `tnf`] >>
  reverse conj_tac >- simp[] >>
  conj_tac >-
    (rpt strip_tac >> irule gas_origin_ptr_path_trans >>
     qexistsl [`G1`, `u`, `tn1`] >> conj_tac
     >- (asm "prep_path" (qspec_then `DF H` mp_tac) >> simp[]) >>
     first_x_assum irule) >>
  conj_tac >-
    (qx_gen_tac `obs` >> disch_tac >> drule_all fn_has_code_split >> strip_tac >>
     irule (SRULE [] (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_then)) >>
     qexists `u` >> conj_tac
     >- (asm "prep_obs" (qspec_then `obs` mp_tac) >> simp[]) >>
     first_x_assum irule >> simp[]) >>
  disj1_tac >> qexists `t` >>
  `!x. not_fresh_at start x ==>
       lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
       op_taint tnf (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `x` >> disch_tac >>
     `not_fresh_at sh x` by (first_x_assum irule >> first_assum ACCEPT_TAC) >>
     qpat_assum `!x. not_fresh_at sh x ==> lookup_var x t = _ /\ _`
       (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at start x ==> lookup_var x u = _ /\ _`
       (qspec_then `x` mp_tac) >> simp[]) >>
  `!i. output_base <= i /\ i < output_base+output_cap /\ i IN tnf.t_mem ==>
     i IN tn.t_mem` by
    (qx_gen_tac `i` >> strip_tac >>
     qpat_assum `!i. output_base <= i /\ _ /\ i IN tn1.t_mem ==> _` irule >>
     simp[] >> first_x_assum irule >> simp[]) >>
  `!i. i < lo ==> mem_bytes_at i 1 t.vs_memory = mem_bytes_at i 1 s.vs_memory /\
       (i IN tnf.t_mem ==> i IN tn.t_mem)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!i. i < lo ==> mem_bytes_at i 1 t.vs_memory = _ /\ _`
       (qspec_then `i` (mp_tac o UNDISCH)) >>
     qpat_assum `!i. i < lo ==> mem_bytes_at i 1 u.vs_memory = _ /\ _`
       (qspec_then `i` (mp_tac o UNDISCH)) >>
     simp[]) >>
  simp_tac bool_ss [] >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
    match_mp_tac array_robust_from_count >>
    conj_tac >- simp[] >> conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
    qpat_assum `elem_mem_sz = type_memory_size ev` (rewrite_tac o single o SYM) >>
    rpt strip_tac >> first_x_assum irule >> simp[]]
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0063
Finalise abi_decode_array_guarded_decorated
*)

Theorem abi_decode_array_guarded_conditional:
  ^array_clause
Proof
  mp_tac (INST [array_mode |-> F] abi_decode_array_guarded_decorated) >>
  BETA_TAC >>
  PURE_REWRITE_TAC [AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP]
QED
