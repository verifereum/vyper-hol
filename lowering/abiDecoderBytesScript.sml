(* Bytes execution: non-memory sources copy the declared capacity;
   memory sources use runtime length and padded last-word zeroing. *)
Theory abiDecoderBytes
Ancestors
  abiDecoderBytesPrefix abiDecoderBytesRuntime abiDecoderBytesPhases abiDecoderRange abiDecoderGuards
  abiDecoderBytesLoadFirstPrefix abiDecoderBytesLoadFirstTail
  abiDecoderBytesMemoryTailShape arithmetic
  abiDecoderCopy abiDecoderComposition abiDecoderContract abiDecoderBytesBound
  abiDecoderGuard abiCanonicalBytes abiEncoder emitHelperProps exprLoweringProps compileEnv
  emitHelper valueEncoding valueEncodingDefs venomExecSemantics venomState words

Definition abi_decode_bytes_copy_size_def:
  abi_decode_bytes_copy_size n = 32 + 32 * ((n + 31) DIV 32)
End

Theorem abi_decode_bytes_copy_size_capacity:
  !n. n <= abi_decode_bytes_copy_size n
Proof
  gen_tac >>
  qspec_then `32` mp_tac DIVISION >> (impl_tac >- decide_tac) >>
  disch_then (qspec_then `n + 31` mp_tac) >>
  strip_tac >> simp[abi_decode_bytes_copy_size_def] >> decide_tac
QED

Theorem abi_decode_bytes_phases:
  abi_decode_source_opcode opc /\ opc <> MLOAD ==>
  compile_abi_decode_to_buf dst pos opc base_op hi (DecBytestring n) =
    do ac <- abi_decode_bytes_position_prefix pos opc base_op hi n;
       emit_void (abi_decode_copy_opcode opc)
         [dst; pos; Lit (n2w (abi_decode_bytes_copy_size n))]
    od
Proof
  simp[abi_decode_bytes_prefix_phases, abi_decode_bytes_copy_size_def]
QED

Theorem abi_decode_bytes_sentinel:
  abi_decode_source_opcode opc /\ opc <> MLOAD ==>
  compile_abi_decode_to_buf dst pos opc base_op (Lit 0w) (DecBytestring n) =
    do addr <- compile_abi_dec_addr base_op pos;
       cnt <- abi_decode_count_guard opc addr n;
       emit_void (abi_decode_copy_opcode opc)
         [dst; pos; Lit (n2w (abi_decode_bytes_copy_size n))]
    od
Proof
  simp[abi_decode_bytes_position_sentinel, abi_decode_bytes_copy_size_def]
QED

Theorem abi_decode_bytes_zero_base_sequence:
  compile_abi_decode_to_buf dst pos opc (Lit 0w) hi (DecBytestring n) st = ((),st') /\
  abi_decode_source_opcode opc /\ opc <> MLOAD /\ eval_operand pos s = SOME (n2w p) /\
  eval_operand dst s = SOME (n2w d) /\
  abi_decode_load opc (n2w p : bytes32) s = n2w c /\
  c <= n /\ n < dimword (:256) /\ p < dimword (:256) /\ d < dimword (:256) /\
  abi_decode_bytes_copy_size n < dimword (:256) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
                     p + 32 + c <= h /\ h < dimword (:256)) /\
  fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    mem_bytes_at d (abi_decode_bytes_copy_size n) t.vs_memory =
      mem_bytes_at p (abi_decode_bytes_copy_size n) (abi_decode_source opc s) /\
    abi_decode_frame d (abi_decode_bytes_copy_size n) s t /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!t. run_inst_seq (emitted_insts st st') s = OK t ==>
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[abi_decode_bytes_position_allocation_frame] >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
  asm_simp_tac bool_ss [abi_decode_bytes_phases, comp_bind_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gnvs[] >> PairCases_on `ac` >>
  drule abi_decode_bytes_position_prefix_sequence >>
  disch_then (qspecl_then [`s`, `p`, `c`, `0`] mp_tac) >>
  (impl_tac >- simp[eval_operand_def]) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st ready) s = OK prepared` >>
  `eval_operand pos prepared = SOME (n2w p) /\
   eval_operand dst prepared = SOME (n2w d)` by metis_tac[] >>
  `eval_operand (Lit (n2w (abi_decode_bytes_copy_size n))) prepared =
    SOME (n2w (abi_decode_bytes_copy_size n))` by simp[eval_operand_def] >>
  drule_all abi_decode_copy_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts ready st') prepared = OK t` >>
  `fresh_vars_wrt st' t` by (drule_all abi_decode_copy_fresh >> simp[]) >>
  drule inst_extends_emit_void >> strip_tac >>
  drule_all abi_decode_sequence_chain >> strip_tac >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[] >>
  qexists_tac `t` >>
  gvs[w2n_n2w, abi_decode_copy_bytes_def, mem_bytes_at_def,
      abi_decode_source_def, abi_decode_frame_def] >> metis_tac[]
QED

Theorem abi_decode_bytes_memory_sequence_exact:
  compile_abi_decode_to_buf dst pos MLOAD base_op hi (DecBytestring n) st = ((),st') /\
  eval_operand pos s = SOME (n2w p) /\ eval_operand base_op s = SOME (n2w b) /\
  eval_operand dst s = SOME (n2w d) /\
  abi_decode_load MLOAD (n2w (b+p) : bytes32) s = n2w c /\
  c <= n /\ n < dimword (:256) /\
  b+p < dimword (:256) /\ d+abi_decode_bytes_copy_size n < dimword (:256) /\
  (b+p+32+c <= d \/ d+abi_decode_bytes_copy_size n <= b+p) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
                     p+32+c <= h /\ h < dimword (:256)) /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    mem_bytes_at d (32+c) t.vs_memory = mem_bytes_at (b+p) (32+c) s.vs_memory /\
    mem_bytes_at (d+32+c) (32*((c+31) DIV 32)-c) t.vs_memory =
      REPLICATE (32*((c+31) DIV 32)-c) 0w /\
    abi_decode_frame d (abi_decode_bytes_copy_size n) s t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
    t.vs_memory = (mcopy d (b+p) (32+c)
      (mstore (d+32*((c+31) DIV 32)) 0w s)).vs_memory
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  `!t. run_inst_seq (emitted_insts st st') s = OK t ==>
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[abi_decode_bytes_position_allocation_frame] >>
  `mload (w2n (n2w (b+p) : bytes32)) s = n2w c` by fs[abi_decode_load_def] >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_bytes_memory_phases, comp_bind_def,
    comp_ignore_bind_def, LET_THM] >>
  ntac 3 (pairarg_tac >> asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF]) >>
  strip_tac >>
  rename1 `abi_decode_bytes_end_guard pos cnt hi _ = (unit_result,ready)` >>
  Cases_on `unit_result` >>
  drule_all abi_decode_bytes_load_first_prefix_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st ready) s = OK prepared` >>
  `eval_operand dst prepared = SOME (n2w d)` by metis_tac[] >>
  `mload (b+p) prepared = n2w c` by
    (qpat_x_assum `mload (w2n _) s = _` mp_tac >>
     asm_simp_tac bool_ss [w2n_n2w, LESS_MOD, mload_def]) >>
  Q.SUBGOAL_THEN
    `d+(32+32*((n+31) DIV 32)) < dimword (:256) /\
     (b+p+32+c <= d \/ d+(32+32*((n+31) DIV 32)) <= b+p)`
    (map_every assume_tac o CONJUNCTS)
  >- simp[GSYM abi_decode_bytes_copy_size_def] >>
  `c+32 < dimword (:256)` by
    (qspec_then `n` strip_assume_tac (GEN_ALL abi_decode_bytes_round_bounds) >>
     decide_tac) >>
  drule_all abi_decode_bytes_load_first_tail_memory >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts ready st') prepared = OK t` >>
  `inst_extends ready st'` by
    (irule abi_decode_bytes_memory_tail_inst_extends >>
     qexistsl_tac [`addr`, `dst`] >> first_assum ACCEPT_TAC) >>
  `run_inst_seq (emitted_insts st st') s = OK t /\ inst_extends st st'` by
    (irule abi_decode_sequence_chain >> qexistsl_tac [`prepared`, `ready`] >> simp[]) >>
  `abi_decode_frame d (32+32*((n+31) DIV 32)) s t` by
    (qpat_assum `abi_decode_frame _ _ prepared t` mp_tac >>
     pure_rewrite_tac [abi_decode_frame_def] >> asm_rewrite_tac[]) >>
  `!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w` by metis_tac[] >>
  `t.vs_memory = (mcopy d (b+p) (32+c)
      (mstore (d+32*((c+31) DIV 32)) 0w s)).vs_memory` by
    (qpat_x_assum `t.vs_memory = _` (fn th => pure_rewrite_tac [th]) >>
     simp_tac std_ss [mcopy_def, mstore_def, write_memory_with_expansion_def,
       venom_state_accfupds, LET_THM] >>
     qpat_assum `prepared.vs_memory = s.vs_memory` (fn th => REWRITE_TAC [th])) >>
  qexists_tac `t` >> simp_tac bool_ss [abi_decode_bytes_copy_size_def] >>
  qpat_x_assum `t.vs_memory = (mcopy _ _ _ (mstore _ _ prepared)).vs_memory` kall_tac >>
  qpat_x_assum `t.vs_memory = _` (fn th => irule_at Any th) >>
  asm_simp_tac bool_ss []
QED

Theorem abi_decode_bytes_memory_sequence:
  compile_abi_decode_to_buf dst pos MLOAD base_op hi (DecBytestring n) st = ((),st') /\
  eval_operand pos s = SOME (n2w p) /\ eval_operand base_op s = SOME (n2w b) /\
  eval_operand dst s = SOME (n2w d) /\
  abi_decode_load MLOAD (n2w (b+p) : bytes32) s = n2w c /\
  c <= n /\ n < dimword (:256) /\
  b+p < dimword (:256) /\ d+abi_decode_bytes_copy_size n < dimword (:256) /\
  (b+p+32+c <= d \/ d+abi_decode_bytes_copy_size n <= b+p) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
                     p+32+c <= h /\ h < dimword (:256)) /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    mem_bytes_at d (32+c) t.vs_memory = mem_bytes_at (b+p) (32+c) s.vs_memory /\
    mem_bytes_at (d+32+c) (32*((c+31) DIV 32)-c) t.vs_memory =
      REPLICATE (32*((c+31) DIV 32)-c) 0w /\
    abi_decode_frame d (abi_decode_bytes_copy_size n) s t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_all abi_decode_bytes_memory_sequence_exact >> strip_tac >>
  qexists_tac `t` >> asm_rewrite_tac[]
QED

Theorem abi_decode_bytes_sequence:
  compile_abi_decode_to_buf dst pos opc base_op hi (DecBytestring n) st = ((),st') /\
  abi_decode_source_opcode opc /\ eval_operand pos s = SOME (n2w p) /\
  eval_operand base_op s = SOME (n2w b) /\ eval_operand dst s = SOME (n2w d) /\
  abi_decode_load opc (n2w (b+p) : bytes32) s = n2w c /\ c <= n /\
  n < dimword (:256) /\
  (opc <> MLOAD ==>
    p < dimword (:256) /\ d < dimword (:256) /\
    abi_decode_bytes_copy_size n < dimword (:256)) /\
  (opc = MLOAD ==>
    b+p < dimword (:256) /\ d+abi_decode_bytes_copy_size n < dimword (:256) /\
    (b+p+32+c <= d \/ d+abi_decode_bytes_copy_size n <= b+p)) /\
  (hi = Lit 0w \/ ?h. eval_operand hi s = SOME (n2w h) /\
                     p+32+c <= h /\ h < dimword (:256)) /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\ fresh_vars_wrt st' t /\
    (if opc = MLOAD then
       mem_bytes_at d (32+c) t.vs_memory = mem_bytes_at (b+p) (32+c) s.vs_memory /\
       mem_bytes_at (d+32+c) (32*((c+31) DIV 32)-c) t.vs_memory =
         REPLICATE (32*((c+31) DIV 32)-c) 0w
     else
       mem_bytes_at d (abi_decode_bytes_copy_size n) t.vs_memory =
         mem_bytes_at p (abi_decode_bytes_copy_size n) (abi_decode_source opc s)) /\
    abi_decode_frame d (abi_decode_bytes_copy_size n) s t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next
Proof
  Cases_on `opc = MLOAD`
  >- (qpat_x_assum `opc = MLOAD` SUBST_ALL_TAC >>
      simp_tac bool_ss [] >> disch_then (map_every assume_tac o CONJUNCTS) >>
      drule_all abi_decode_bytes_memory_sequence >> strip_tac >>
      qexists_tac `t` >> simp_tac bool_ss [] >> metis_tac[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `opc <> MLOAD ==> _` mp_tac >> asm_rewrite_tac [] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!t. run_inst_seq (emitted_insts st st') s = OK t ==>
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next` by
    metis_tac[abi_decode_bytes_position_allocation_frame] >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
  asm_simp_tac bool_ss [abi_decode_bytes_phases, comp_bind_def, LET_THM] >>
  pairarg_tac >> strip_tac >> gnvs[] >> PairCases_on `ac` >> gnvs[] >>
  drule abi_decode_bytes_position_prefix_sequence >>
  disch_then (qspecl_then [`s`, `p`, `c`, `b`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st ready) s = OK prepared` >>
  `eval_operand pos prepared = SOME (n2w p) /\
   eval_operand dst prepared = SOME (n2w d)` by metis_tac[] >>
  `eval_operand (Lit (n2w (abi_decode_bytes_copy_size n))) prepared =
    SOME (n2w (abi_decode_bytes_copy_size n))` by simp[eval_operand_def] >>
  drule_all abi_decode_copy_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts ready st') prepared = OK t` >>
  `fresh_vars_wrt st' t` by (drule_all abi_decode_copy_fresh >> simp[]) >>
  drule inst_extends_emit_void >> strip_tac >>
  drule_all abi_decode_sequence_chain >> strip_tac >>
  qexists_tac `t` >>
  gvs[w2n_n2w, abi_decode_copy_bytes_def, mem_bytes_at_def,
      abi_decode_source_def, abi_decode_frame_def] >> metis_tac[]
QED

(* Literal-zero-base sentinel for the non-memory source opcodes. *)
Theorem abi_decode_bytes_sentinel_sequence:
  compile_abi_decode_to_buf dst pos opc (Lit 0w) (Lit 0w) (DecBytestring n) st = ((),st') /\
  abi_decode_source_opcode opc /\ opc <> MLOAD /\ eval_operand pos s = SOME (n2w p) /\
  eval_operand dst s = SOME (n2w d) /\
  abi_decode_load opc (n2w p : bytes32) s = n2w c /\ c <= n /\
  n < dimword (:256) /\ p < dimword (:256) /\ d < dimword (:256) /\
  abi_decode_bytes_copy_size n < dimword (:256) /\ fresh_vars_wrt st s ==>
  ?t. run_inst_seq (emitted_insts st st') s = OK t /\
    mem_bytes_at d (abi_decode_bytes_copy_size n) t.vs_memory =
      mem_bytes_at p (abi_decode_bytes_copy_size n) (abi_decode_source opc s) /\
    abi_decode_frame d (abi_decode_bytes_copy_size n) s t /\ fresh_vars_wrt st' t /\
    (!op w. eval_operand op s = SOME w ==> eval_operand op t = SOME w) /\
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next
Proof
  strip_tac >> irule abi_decode_bytes_zero_base_sequence >>
  simp[] >> qexistsl_tac [`c`, `dst`, `Lit 0w`, `pos`] >> simp[]
QED
