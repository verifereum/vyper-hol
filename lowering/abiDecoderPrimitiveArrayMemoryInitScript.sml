(* Execution boundary for the load-first primitive-array memory initializer. *)
Theory abiDecoderPrimitiveArrayMemoryInit
Ancestors
  abiDecoderArrayInit abiDecoderArrayInitExec abiDecoderArrayLoopInit
  abiDecoderRange abiDecoderDynarrayPrefix abiDecoderDynarrayBound abiDecoderGuard
  abiDecoderGuards abiDecoderDynarrayMemoryPrefix abiDecoderArrayHeader
  abiDecoderIndexInit abiEncoder emitHelper emitHelperProps exprLoweringProps
  venomInst abiDecoderPrimitiveArrayFacts abiDecoderPrimitiveLoopContext abiDecoderContract
  abiDecoderReentry abiDecoderFrame abiDecoderFrameCompose abiDecoderAllocation
  abiDecoderComposition abiDecoderArrayInitReentry abiDecoderVarSequence abiDecoderTypedContract
  abiDecoderVarExtend abiDecoderReentryPointer fragExec valueEncoding
  context compileEnv venomState pred_set
  words list rich_list arithmetic
Libs
  Omega

Theorem abi_decode_memory_array_loop_init_trace:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) ==>
  ?guard_st header_st cnt ip addr.
    abi_decode_dynarray_memory_prefix src base_op hi maxn abi_sz st = (addr,guard_st) /\
    abi_decode_array_header dst addr MLOAD guard_st = (cnt,header_st) /\
    abi_decode_index_init header_st = (ip,loop_st) /\
    setup = (ip,cnt)
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_memory_array_loop_init _ _ _ _ _ _ _ = _` mp_tac >>
  simp[abi_decode_memory_array_loop_init_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem abi_decode_memory_prefix_shape:
  abi_decode_dynarray_memory_prefix src base_op hi maxn abi_sz st = (addr,st') ==>
  st.cs_next_var <= st'.cs_next_var /\ st.cs_next_id <= st'.cs_next_id /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    ~is_alloca_op i.inst_opcode) (emitted_insts st st')
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_dynarray_memory_prefix _ _ _ _ _ _ = _` mp_tac >>
  Cases_on `base_op = Lit 0w` >> Cases_on `hi = Lit 0w` >>
  simp[abi_decode_dynarray_memory_prefix_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, abi_decode_dynarray_memory_end_guard_def,
       abi_decode_dynarray_end_guard_def, abi_decode_dynarray_end_def,
       abi_decode_le_guard_def, compile_abi_decode_end_check_def,
       abi_decode_count_guard_def, abi_decode_count_guard_shape,
       compile_abi_dec_addr_def, emit_op_def, emit_void_def, emit_def,
       fresh_var_def, fresh_id_def, emitted_insts_def, inst_extends_def,
       rich_listTheory.IS_PREFIX_APPEND, DROP_LENGTH_APPEND,
       is_terminator_def, is_alloca_op_def, mk_inst_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  pure_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, is_terminator_def, is_alloca_op_def, mk_inst_def]
QED

Theorem abi_decode_memory_array_loop_init_sequence:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) /\
  abi_decode_source_opcode MLOAD /\ eval_operand src s = SOME (n2w sb) /\
  eval_operand dst s = SOME (n2w d) /\ d < dimword (:256) /\
  eval_operand base_op s = SOME (n2w B) /\
  abi_decode_load MLOAD (n2w (B + sb):bytes32) s = n2w n /\ n <= maxn /\
  maxn < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
    sb + 32 + n * abi_sz <= h /\ h < dimword (:256)) /\
  abi_decoder_budget first last b cap s /\ first <= loop_st.cs_next_id - 2 /\
  loop_st.cs_next_id <= last /\ (d + 32 <= b \/ b + cap <= d) /\
  fresh_vars_wrt st s ==>
  ?t p. run_inst_seq (emitted_insts st loop_st) s = OK t /\
    eval_operand (FST setup) t = SOME (n2w p) /\
    eval_operand (SND setup) t = SOME (n2w n) /\
    mload p t = 0w /\ mem_word_at d t.vs_memory = n2w n /\
    b <= p /\ p + 32 <= b + cap /\
    abi_decoder_budget first last b cap t /\ fresh_vars_wrt loop_st t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    abi_decode_footprint_frame [(d,32);(b,cap)] s t /\
    abi_decode_footprint_frame [(d,32);(p,32)] s t /\
    FLOOKUP t.vs_allocas (loop_st.cs_next_id - 2) = SOME (p,32) /\
    (!id. id <> loop_st.cs_next_id - 2 ==>
      FLOOKUP t.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    t.vs_halted = s.vs_halted /\ inst_extends st loop_st
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule abi_decode_memory_array_loop_init_trace >> strip_tac >>
  drule_all abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  drule_all abi_decode_dynarray_memory_prefix_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st guard_st) s = OK guarded` >>
  drule abi_decode_memory_prefix_shape >> strip_tac >>
  drule_all abi_decoder_guard_sequence_fields >> strip_tac >>
  `eval_operand dst guarded = SOME (n2w d)` by metis_tac[] >>
  `abi_decode_load MLOAD (n2w (B + sb):bytes32) guarded = n2w n` by
    gvs[abi_decode_load_def, abi_decode_source_def, mload_def] >>
  drule_all abi_decode_array_header_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts guard_st header_st) guarded = OK prepared` >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  drule_all abi_decoder_guard_sequence_fields >> strip_tac >>
  drule_all abi_decoder_operand_live_fresh >> strip_tac >>
  drule abi_decode_index_init_shape >> strip_tac >>
  `first <= header_st.cs_next_id` by decide_tac >>
  `header_st.cs_next_id < last` by decide_tac >>
  `header_st.cs_next_id IN abi_decoder_ids first last` by
    (simp_tac std_ss [abi_decoder_ids_def, GSPECIFICATION] >>
     conj_tac >- first_assum ACCEPT_TAC >> first_assum ACCEPT_TAC) >>
  `prepared.vs_allocas = s.vs_allocas /\
   prepared.vs_alloca_next = s.vs_alloca_next /\
   prepared.vs_halted = s.vs_halted` by metis_tac[] >>
  `abi_decoder_budget first last b cap prepared` by
    (drule_all abi_decoder_budget_transport >> simp[]) >>
  `fresh_vars_wrt loop_st prepared` by
    (mp_tac (Q.SPECL [`header_st`, `loop_st`, `prepared`] fresh_vars_wrt_mono) >>
     simp[GREATER_EQ]) >>
  mp_tac (Q.INST [`st` |-> `header_st`, `st'` |-> `loop_st`,
    `s` |-> `prepared:venom_state`, `limit_st` |-> `loop_st`]
    abi_decode_index_init_sequence) >>
  impl_tac >- simp[] >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts header_st loop_st) prepared = OK actual` >>
  `eval_operand (FST setup) actual = SOME (n2w p)` by gvs[] >>
  `eval_operand cnt actual = eval_operand cnt prepared` by
    (qpat_assum `!op. abi_decoder_operand_live _ op ==> _`
       (qspec_then `cnt` assume_tac) >> simp[]) >>
  `eval_operand (SND setup) actual = SOME (n2w n)` by gvs[] >>
  `!op w. eval_operand op s = SOME w ==> eval_operand op actual = SOME w` by (metis_tac [abi_decoder_operand_live_fresh]) >>
  `p + 32 <= d \/ d + 32 <= p` by
    (irule abi_decoder_arena_disjoint >> qexistsl_tac [`b`, `cap`] >> simp[]) >>
  `mem_word_at d actual.vs_memory = mem_word_at d prepared.vs_memory` by
    (irule abi_decode_frame_mem_word >> qexistsl_tac [`p`, `32`] >> simp[]) >>
  `abi_decode_frame d 32 s prepared` by
    (qpat_assum `abi_decode_frame d 32 guarded prepared` mp_tac >>
     pure_rewrite_tac [abi_decode_frame_def] >>
     strip_tac >> conj_tac
     >- (rpt gen_tac >> disch_tac >>
         qpat_assum `!a k. _ ==> mem_bytes_at a k prepared.vs_memory = _`
           (drule_then mp_tac) >> simp[]) >>
     simp[]) >>
  `abi_decode_footprint_frame [(d,32);(b,cap)] s actual` by
    (irule abi_decoder_array_init_frame >> qexistsl_tac [`p`, `prepared`] >> simp[]) >>
  `abi_decode_footprint_frame [(d,32);(p,32)] s actual` by
    (drule_all abi_decoder_array_init_exact_frame >> simp[]) >>
  `run_inst_seq (emitted_insts st header_st) s = OK prepared /\ inst_extends st header_st` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`guarded`, `guard_st`] >> simp[]) >>
  `run_inst_seq (emitted_insts st loop_st) s = OK actual /\ inst_extends st loop_st` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`prepared`, `header_st`] >> simp[]) >>
  qexistsl_tac [`actual`, `p`] >> gvs[]
QED

Theorem abi_decode_memory_array_loop_init_counters:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) /\
  abi_decode_source_opcode MLOAD ==>
  st.cs_next_var <= loop_st.cs_next_var /\
  abi_decoder_entry_floor st <= loop_st.cs_next_id - 2 /\
  st.cs_next_id <= loop_st.cs_next_id - 2 /\ loop_st.cs_next_id - 2 < loop_st.cs_next_id /\
  abi_decoder_operand_live loop_st.cs_next_var (FST setup)
Proof
  strip_tac >> drule abi_decode_memory_array_loop_init_trace >> strip_tac >>
  drule abi_decode_memory_prefix_shape >> strip_tac >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  drule abi_decode_index_init_shape >> strip_tac >>
  rpt conj_tac
  >- decide_tac
  >- (simp[abi_decoder_entry_floor_def] >> decide_tac)
  >- decide_tac
  >- decide_tac >>
  simp[] >> irule abi_decoder_generated_var_live >> simp[]
QED

Theorem abi_decode_memory_array_init_reentry_code:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) ==>
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts st loop_st)
Proof
  Cases_on `base_op = Lit 0w` >> Cases_on `hi = Lit 0w` >>
  simp[abi_decode_memory_array_loop_init_def, abi_decode_dynarray_memory_prefix_def,
       abi_decode_dynarray_memory_end_guard_def, abi_decode_count_guard_def,
       abi_decode_array_header_def, abi_decode_index_init_def, compile_alloc_buffer_def,
       compile_abi_decode_end_check_def, compile_abi_dec_addr_def,
       comp_bind_def, comp_return_def, comp_ignore_bind_def,
       emit_op_def, emit_void_def, emit_def, fresh_var_def, fresh_id_def,
       emitted_insts_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  pure_rewrite_tac [GSYM APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, abi_decoder_reentry_opcode_def, mk_inst_def]
QED

Theorem abi_decode_memory_array_loop_init_reentry:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) /\
  abi_decode_source_opcode MLOAD /\ eval_operand src initial = SOME (n2w sb) /\
  eval_operand dst initial = SOME (n2w d) /\ d < dimword (:256) /\
  eval_operand base_op initial = SOME (n2w B) /\
  abi_decode_load MLOAD (n2w (B+sb):bytes32) initial = n2w n /\
  n <= maxn /\ maxn < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi initial = SOME (n2w h) /\
    sb + 32 + n * abi_sz <= h /\ h < dimword (:256)) /\
  abi_decoder_budget first last b cap initial /\ first <= loop_st.cs_next_id - 2 /\
  loop_st.cs_next_id <= last /\ (d + 32 <= b \/ b + cap <= d) /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var dst /\
  abi_decoder_operand_live st.cs_next_var hi /\ abi_decoder_operand_live st.cs_next_var base_op /\
  loop_st.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  ?actual. run_inst_seq (emitted_insts st loop_st) initial = OK actual /\
    abi_decoder_array_init_post setup st.cs_next_var limit_st (loop_st.cs_next_id - 2)
      first last b cap d n initial actual
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule abi_decode_memory_array_init_reentry_code >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `abi_decoder_prune_vars st.cs_next_var initial`]
    abi_decode_memory_array_loop_init_sequence) >>
  impl_tac >- asm_simp_tac (srw_ss()) [abi_decoder_prune_fresh, abi_decoder_prune_eval] >>
  strip_tac >> rename1 `mload slot clean = 0w` >>
  `abi_decoder_vars_extend initial.vs_vars
    (abi_decoder_prune_vars st.cs_next_var initial) initial` by
    irule abi_decoder_prune_extension >>
  drule_all abi_decoder_sequence_vars_extend >> strip_tac >>
  rename1 `abi_decoder_vars_extend initial.vs_vars clean actual` >>
  drule_all abi_decoder_prefix_vars_extend >> strip_tac >>
  drule_all abi_decoder_vars_extend_observations >> strip_tac >>
  `abi_decoder_budget first last b cap actual` by
    (drule_all abi_decoder_budget_transport >> simp[]) >>
  `eval_operand (FST setup) actual = SOME (n2w slot) /\
   eval_operand (SND setup) actual = SOME (n2w n)` by
    metis_tac[abi_decoder_vars_extend_eval] >>
  `actual.vs_halted = initial.vs_halted` by
    (mp_tac (Q.INST [`insts` |-> `emitted_insts st loop_st`,
       `s` |-> `initial:venom_state`, `t` |-> `actual:venom_state`]
       abi_decoder_sequence_halted) >> simp[]) >>
  `abi_decode_footprint_frame [(d,32);(b,cap)] initial actual` by
    (gvs[abi_decode_footprint_frame_def, abi_decoder_prune_vars_def] >> first_assum ACCEPT_TAC) >>
  `abi_decode_footprint_frame [(d,32);(slot,32)] initial actual` by
    (gvs[abi_decode_footprint_frame_def, abi_decoder_prune_vars_def] >> first_assum ACCEPT_TAC) >>
  qexists_tac `actual` >> simp[abi_decoder_array_init_post_def] >>
  gvs[mload_def, abi_decoder_prune_vars_def]
QED

Theorem abi_decode_memory_array_loop_init_shape:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) /\
  abi_decode_source_opcode MLOAD ==>
  loop_st.cs_current_bb = st.cs_current_bb /\ loop_st.cs_blocks = st.cs_blocks /\
  isPREFIX st.cs_current_insts loop_st.cs_current_insts /\ inst_extends st loop_st /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st loop_st)
Proof
  strip_tac >> drule abi_decode_memory_array_loop_init_trace >> strip_tac >>
  drule abi_decode_dynarray_memory_prefix_shape >> strip_tac >>
  drule_all abi_decode_array_header_shape >> strip_tac >>
  drule abi_decode_index_init_shape >> strip_tac >>
  `inst_extends st header_st /\ inst_extends st loop_st` by metis_tac[inst_extends_trans] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st header_st)` by
    (irule abi_decoder_emitted_every_append >> qexists_tac `guard_st` >> fs[EVERY_CONJ]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts st loop_st)` by
    (irule abi_decoder_emitted_every_append >> qexists_tac `header_st` >> simp[]) >>
  asm_simp_tac bool_ss [] >> fs[inst_extends_def, rich_listTheory.IS_PREFIX_APPEND]
QED

Theorem abi_decode_memory_array_loop_init_from_state:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) /\
  abi_decode_source_opcode MLOAD /\ eval_operand src initial = SOME (n2w sb) /\
  eval_operand dst initial = SOME (n2w d) /\ d < dimword (:256) /\
  eval_operand base_op initial = SOME (n2w B) /\
  abi_decode_load MLOAD (n2w (B + sb):bytes32) initial = n2w n /\ n <= maxn /\ maxn < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi initial = SOME (n2w h) /\
    sb + 32 + n * abi_sz <= h /\ h < dimword (:256)) /\
  abi_decoder_budget first last b cap initial /\ first <= loop_st.cs_next_id - 2 /\ loop_st.cs_next_id <= last /\
  (d + 32 <= b \/ b + cap <= d) /\ fresh_vars_wrt st initial ==>
  frag_exec ctx st loop_st (\s. s = initial)
    (abi_decoder_array_init_post setup st.cs_next_var loop_st (loop_st.cs_next_id - 2)
      first last b cap d n initial) (K F)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all abi_decode_memory_array_loop_init_shape >> strip_tac >>
  irule frag_exec_run_inst_seq >> simp[] >>
  drule_all abi_decode_memory_array_loop_init_sequence >> strip_tac >>
  qexists_tac `t` >> simp[] >>
  simp_tac bool_ss [abi_decoder_array_init_post_def] >> qexists_tac `p` >> simp[]
QED

Theorem abi_decode_memory_array_loop_init_reentry_from_state:
  abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st = (setup,loop_st) /\
  abi_decode_source_opcode MLOAD /\ eval_operand src initial = SOME (n2w sb) /\
  eval_operand dst initial = SOME (n2w d) /\ d < dimword (:256) /\
  eval_operand base_op initial = SOME (n2w B) /\
  abi_decode_load MLOAD (n2w (B+sb):bytes32) initial = n2w n /\
  n <= maxn /\ maxn < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi initial = SOME (n2w h) /\
    sb + 32 + n * abi_sz <= h /\ h < dimword (:256)) /\
  abi_decoder_budget first last b cap initial /\ first <= loop_st.cs_next_id - 2 /\
  loop_st.cs_next_id <= last /\ (d + 32 <= b \/ b + cap <= d) /\
  abi_decoder_operand_live st.cs_next_var src /\ abi_decoder_operand_live st.cs_next_var dst /\
  abi_decoder_operand_live st.cs_next_var hi /\ abi_decoder_operand_live st.cs_next_var base_op /\
  loop_st.cs_next_var <= limit_st.cs_next_var /\ fresh_vars_wrt limit_st initial ==>
  frag_exec ctx st loop_st (\s. s = initial)
    (abi_decoder_array_init_post setup st.cs_next_var limit_st (loop_st.cs_next_id - 2)
      first last b cap d n initial) (K F)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all abi_decode_memory_array_loop_init_shape >> strip_tac >>
  irule frag_exec_run_inst_seq >> simp[] >>
  drule_all abi_decode_memory_array_loop_init_reentry >> strip_tac >>
  qexists_tac `actual` >> simp[]
QED

Theorem abi_decode_array_loop_selected_counters:
  (if opc = MLOAD then abi_decode_memory_array_loop_init dst src base_op hi maxn abi_sz st
   else abi_decode_array_loop_init dst src opc base_op hi maxn abi_sz st) = (setup,loop_st) /\
  abi_decode_source_opcode opc ==>
  st.cs_next_var <= loop_st.cs_next_var /\
  abi_decoder_entry_floor st <= loop_st.cs_next_id - 2 /\
  st.cs_next_id <= loop_st.cs_next_id - 2 /\ loop_st.cs_next_id - 2 < loop_st.cs_next_id /\
  abi_decoder_operand_live loop_st.cs_next_var (FST setup)
Proof
  Cases_on `opc = MLOAD` >> asm_simp_tac bool_ss [] >> strip_tac
  >- (drule_all abi_decode_memory_array_loop_init_counters >> simp[]) >>
  drule_all abi_decode_array_loop_init_shape >> strip_tac >>
  drule_all abi_decode_array_loop_init_allocation_floor >> strip_tac >>
  drule_all abi_decode_array_loop_init_site_bounds >> strip_tac >>
  drule abi_decode_array_loop_index_live >> simp[]
QED
