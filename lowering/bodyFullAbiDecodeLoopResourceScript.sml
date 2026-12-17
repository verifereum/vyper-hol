Theory bodyFullAbiDecodeLoopResource
Ancestors
  bodyFullAbiDecodeInterface decoderGhostFramePtr exprSimMemoryTransport
  abiDecoderReentry loweringStateRelDefs ptrDiscipline words list rich_list
  finite_map arithmetic pred_set abiDecodePtrMemberFrame
Libs
  bodyFullAbiDecodeRuntimeLoopSyntaxLib

Theorem abi_decode_loop_resource_reconstruct:
  (^loop_resource) anchor j s G tn /\ j < n /\
  (^owned_decoder_state) live protected returned t Gr tnr /\
  local_ptrs_reserved ce anchor /\
  abi_decoder_operand_live anchor.cs_next_var src /\
  abi_decoder_operand_live anchor.cs_next_var hi /\
  abi_decoder_operand_live anchor.cs_next_var (Var dst) /\
  abi_decoder_operand_live anchor.cs_next_var (Var counter) /\
  abi_decoder_operand_live anchor.cs_next_var (Var input) /\
  (!x. not_fresh_at anchor x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP Gu x = FLOOKUP G x /\
    op_taint tnu (Var x) = op_taint tn (Var x)) /\
  u.vs_labels = s.vs_labels /\
  u.vs_allocas = t.vs_allocas /\ u.vs_alloca_next = t.vs_alloca_next /\
  alloca_history fn u /\ allocas_from lo u /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
  FLOOKUP t.vs_allocas aid = SOME (cell,32) /\ cell+32 <= t.vs_alloca_next /\
  mem_word_at cell u.vs_memory = n2w (SUC j) /\
  DISJOINT {a | cell <= a /\ a < cell+32} tnu.t_mem /\
  EVERY (\(a,bytes). mem_bytes_at a (LENGTH bytes) u.vs_memory = bytes)
    ((w2n input_word,input_bytes)::
      (MAP (\(id,p,b,k,bytes). (b,bytes)) live ++ protected)) /\
  abi_decode_ptr_window Gu tnu u input input_word (LENGTH input_bytes) /\
  (!H. V H ==> stmt_state_rel H ctx fn ce cx es u /\
    ghost_inv_at (DF H) lo delta ce cx es Gu tnu u /\
    ghost_kept_at lo ce es0 origin G0 tn0 s0 Gu tnu) ==>
  (^loop_resource) anchor (SUC j) u Gu tnu
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `!p. not_fresh_at anchor p ==>
    lookup_var p u = lookup_var p s /\ FLOOKUP Gu p = FLOOKUP G p /\
    op_taint tnu (Var p) = op_taint tn (Var p)` by simp[] >>
  `!p k. not_fresh_at anchor p /\ ptr_covers G tn p s k ==>
    ptr_covers Gu tnu p u k` by
    (rpt strip_tac >> irule ptr_covers_frame >> metis_tac[]) >>
  `!op. abi_decoder_operand_live anchor.cs_next_var op ==>
    eval_operand op u = eval_operand op s /\
    op_prov Gu op = op_prov G op /\ op_taint tnu op = op_taint tn op` by
    (Cases >> simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
       not_fresh_at_def, venomStateTheory.eval_operand_def, op_prov_def, op_taint_def] >>
     metis_tac[not_fresh_at_def, op_taint_def]) >>
  `!name b k. local_region ce es.scopes u name b k <=>
    local_region ce es.scopes s name b k` by
    (rpt gen_tac >> irule local_region_lookup_cong >>
     fs[local_ptrs_reserved_def] >> metis_tac[]) >>
  qpat_x_assum `EVERY _ (_::_)` mp_tac >>
  simp[EVERY_APPEND, EVERY_MAP] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `mem_word_at (w2n input_word+srcoff) u.vs_memory = n2w n` by
    (qpat_x_assum `mem_word_at (w2n input_word+srcoff) s.vs_memory = _`
       (fn th => rewrite_tac[GSYM th]) >>
     irule memory_window_word >>
     irule valueEncodingPropsTheory.mem_bytes_at_translated_window >>
     qexists `LENGTH input_bytes` >>
     simp[] >> decide_tac) >>
  `not_fresh_at anchor dst /\ not_fresh_at anchor counter /\
   not_fresh_at anchor input` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
       GSYM not_fresh_at_def] >>
  `!x. abi_decoder_operand_live anchor.cs_next_var (Var x) ==>
       not_fresh_at anchor x` by
    simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  Q.SUBGOAL_THEN `?sp hp b cap. src = Var sp /\ hi = Var hp /\
      ~retpc_var fn sp /\ ~retpc_var fn hp /\
      FLOOKUP G input = SOME (b,cap) /\ FLOOKUP Gu sp = SOME (b,cap) /\
      0 < cap /\ b+cap < 2 ** 254 /\
      b <= w2n input_word+srcoff /\ w2n input_word+srcoff <= b+cap /\
      b <= w2n input_word+h /\ w2n input_word+h <= b+cap` assume_tac
  >-
    (qpat_assum `?sp hp b cap. src = Var sp /\ hi = Var hp /\ _`
       (qx_choosel_then [`sp`,`hp`,`ib`,`isz`] (map_every assume_tac o CONJUNCTS)) >>
     `not_fresh_at anchor sp` by
       (first_assum irule >> qpat_assum `src = Var sp`
         (fn eq => qpat_assum `abi_decoder_operand_live anchor.cs_next_var src`
           (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
     qpat_assum `!x. not_fresh_at anchor x ==> _` (fn frame =>
       qpat_assum `not_fresh_at anchor sp`
         (map_every assume_tac o CONJUNCTS o MP (Q.SPEC `sp` frame))) >>
     qexistsl_tac [`sp`,`hp`,`ib`,`isz`] >> asm_rewrite_tac[]) >>
  `abi_decode_end_operand Gu tnu src hi` by
    (qpat_assum `!op. abi_decoder_operand_live anchor.cs_next_var op ==> _` (fn frame =>
       map_every (fn x => first_assum (map_every assume_tac o CONJUNCTS o
                                       MP (Q.SPEC x frame))) [`src`,`hi`]) >>
     qpat_assum `abi_decode_end_operand G tn src hi`
       (mp_tac o PURE_REWRITE_RULE [abi_decode_end_operand_def]) >>
     asm_simp_tac bool_ss [abi_decode_end_operand_def]) >>
  qpat_assum `!x. not_fresh_at anchor x ==> _` (fn frame =>
    qpat_assum `not_fresh_at anchor input`
      (map_every assume_tac o CONJUNCTS o MP (Q.SPEC `input` frame))) >>
  asm_rewrite_tac[] >> simp[] >> rpt conj_tac >> asm_rewrite_tac[]
  >- (simp[EVERY_MEM] >> qx_gen_tac `entry` >> strip_tac >>
      PairCases_on `entry` >>
      qpat_assum `EVERY (\(id,p,b,k,bytes). id < anchor.cs_next_id /\
        FLOOKUP s.vs_allocas id = SOME (b,k) /\ _) live`
        (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
      disch_then drule >> simp[] >> strip_tac >>
      qpat_assum `EVERY (\(id,p,b,k,bytes). id < returned.cs_next_id /\ _) live`
        (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
      disch_then drule >> simp[] >> strip_tac >>
      qpat_assum `EVERY (\(id,p,b,k,bytes). not_fresh_at anchor p) live`
        (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
      disch_then drule >> simp[] >> strip_tac >>
      qpat_assum `EVERY (\x. _ (_ x)) live`
        (mp_tac o REWRITE_RULE[EVERY_MEM]) >>
      disch_then drule >> simp[] >> strip_tac >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `!H. V H ==> stmt_state_rel H ctx fn ce cx es u /\ _`
        (qspec_then `H` mp_tac) >> simp[])
  >- (qpat_x_assum `!p k. not_fresh_at anchor p /\ ptr_covers G tn p s k ==> _`
        irule >> simp[] >>
      qpat_x_assum `ptr_covers G tn dst s _` mp_tac >>
      simp[MULT_COMM, ADD_COMM])
  >- (qpat_x_assum `mem_word_at (w2n input_word+srcoff) u.vs_memory = _`
        mp_tac >> simp[ADD_COMM])
  >~ [`!i. cell <= i /\ i < cell+32 ==> i NOTIN tnu.t_mem`] >-
    (qpat_x_assum `DISJOINT _ tnu.t_mem` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[DISJOINT_DEF, EXTENSION] >> metis_tac[]) >>
  qpat_x_assum `?sp hp b cap. src = Var sp /\ hi = Var hp /\
    ~retpc_var fn sp /\ ~retpc_var fn hp /\ FLOOKUP G input = SOME (b,cap) /\ _` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >> simp[]
QED
