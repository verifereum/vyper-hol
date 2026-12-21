(* The allocated SHA call carries a complete bounded success frame. *)
Theory bodyFullHashShaSuccess
Ancestors
  bodyFullHashShaFixed bodyFullHashKeccakFixed context
  bodyFullHashShaInput bodyFullHashShaEmit bodyFullUnwrapRun bodyFullHashKeccakBytes instSeqPtrLo
  bodyPtrHashBuiltinsShaAlloc bodyPtrHashBuiltinsShaAllocInput bodyPtrHashBuiltinsShaEmit
  bodyPtrHashBuiltinsGhostFrame bodyPtrHashBuiltinsShaEndpoint
  bodyPtrDefs loweringHalt emitHelperProps exprLoweringProps compileEnv loweringStateRelDefs
  fragExec exprSimHash venomState venomInst ptrDiscipline finite_map pred_set words ghostPcTransportPtr

Theorem sha_alloc_success_frame_at:
  compile_alloc_buffer 32 sa = (buf,sn) /\ fn_has_code sa sn fn /\
  emit_op GAS [] sn = (gas_op,sg) /\
  emit_op STATICCALL [gas_op;Lit 2w;Var p;len;buf.buf_operand;Lit 32w] sg = (success_op,sc) /\
  emit_void ASSERT [success_op] sc = ((),sh) /\
  emit_op MLOAD [buf.buf_operand] sh = (op,sb) /\
  stmt_state_rel (H:(bool # bytes32 # type_value) list # num list)
    ctx fn cenv cx es s /\ fn_inst_ids_distinct fn /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts fn) /\
  ghost_inv_at D lo d cenv cx es G tn s /\
  (!x k. cenv.ce_return_buf = SOME (PtrVar (Var x) k) ==> not_fresh_at sa x) /\
  (!x k. cenv.ce_return_pc = SOME (PtrVar (Var x) k) ==> not_fresh_at sa x) /\
  eval_operand (Var p) s = SOME w /\ eval_operand len s = SOME n /\
  ptr_covers G tn p s (w2n n) /\ op_taint tn len = {} /\
  (!i. w2n w <= i /\ i < w2n w+w2n n ==> i NOTIN tn.t_mem) /\
  (!x. x=p \/ len=Var x ==> not_fresh_at sa x) /\
  (w2n n = 0 \/
   (?aid b k. FLOOKUP s.vs_allocas aid = SOME (b,k) /\
      aid < sa.cs_next_id /\ b <= w2n w /\ w2n w+w2n n <= b+k) \/
   (?name b k. local_region cenv es.scopes s name b k /\
      b <= w2n w /\ w2n w+w2n n <= b+k)) /\
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions) /\
  mem_bytes_at (w2n w) (w2n n) s.vs_memory = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success ==>
  ?t Gf tf. run_inst_seq (emitted_insts sa sb) s = OK t /\
    inst_seq_ptr F D lo ctx fn PG G tn (emitted_insts sa sb) s Gf tf /\
    eval_operand op t = SOME (SHA_256_bytes bs) /\
    ghost_inv_at D lo d cenv cx (es with outcomes := SOME rest) Gf tf
      (t with vs_inst_idx := s.vs_inst_idx+5) /\
    ghost_kept_at lo cenv es sa G tn s Gf tf /\ op_taint tf op = {} /\
    op_prov Gf op = NONE /\
    ctor_immutable_kept lo [] cenv cx s tn t tf
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `32 < dimword (:256)` by simp[dimword_def] >>
  drule_all sha_literal_alloc_input_frame_at >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  drule compile_alloc_buffer_parts >> strip_tac >>
  `!x. x=p \/ len=Var x \/ x=q ==> not_fresh_at sn x` by metis_tac[] >>
  `eval_operand (Var q) t = SOME v` by metis_tac[] >>
  drule_all hash_alloc_buffer_cursor_frame >> strip_tac >>
  `mem_bytes_at (w2n w) (w2n n) t.vs_memory = bs` by metis_tac[] >>
  `~ctx_has_dalloca (ctx with ctx_functions := [])` by simp[ctx_has_dalloca_def] >>
  `tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
      (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
   tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
      (s.vs_transient s.vs_call_ctx.cc_address)` by
    fs[ghost_inv_at_def, stor_taint_ok_at_def] >>
  drule_all (Q.INST [`ctx` |-> `ctx with ctx_functions := []`]
    hash_alloc_sha256_success_from_input) >>
  strip_tac >>
  drule_all hash_alloc_sha256_code_split >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    ~is_alloca_op i.inst_opcode /\ i.inst_opcode <> SETFMP /\
    i.inst_opcode <> DALLOCA) (emitted_insts sn sb)` by
    (drule_all emitted_insts_sha256_tail >> strip_tac >>
     simp[mk_inst_def, is_terminator_def, is_alloca_op_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    metis_tac[stmt_state_rel_allocas_below_fmp] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[stmt_state_rel_allocas_below_fmp] >>
  `inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tf` by
    (irule sha_allocated_sequence_restore_ctx >>
     conj_tac >- first_assum ACCEPT_TAC >> conj_tac
     >- (qexistsl_tac [`buf`, `emitted_insts sn sb`, `sn`, `t`] >> simp[]) >>
     simp[]) >>
  `local_ptrs_reserved cenv sn` by
    (qpat_assum `local_ptrs_reserved cenv sa` mp_tac >>
     qpat_assum `!y. not_fresh_at sa y ==> not_fresh_at sn y` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[local_ptrs_reserved_def] >> metis_tac[]) >>
  `!x k. cenv.ce_return_buf = SOME (PtrVar (Var x) k) ==> not_fresh_at sn x` by metis_tac[] >>
  `!x k. cenv.ce_return_pc = SOME (PtrVar (Var x) k) ==> not_fresh_at sn x` by metis_tac[] >>
  `!name b k. local_region cenv es.scopes t name b k ==>
     b+k <= w2n v \/ w2n v+32 <= b` by
    (qpat_assum `!name b k. local_region cenv es.scopes t name b k ==> _` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[regions_disjoint_def] >> metis_tac[]) >>
  `emit_op STATICCALL [gas_op;Lit 2w;Var p;len;Var q;Lit 32w] sg = (success_op,sc) /\
   emit_op MLOAD [Var q] sh = (op,sb)` by metis_tac[] >>
  `t.vs_outcomes = outcome::rest` by metis_tac[] >>
  drule_all sha_emit_tail_frame_at >> strip_tac >>
  `ghost_kept_at lo cenv es sa G tn s Gf tf` by
    (irule ghost_kept_at_clean_suffix >>
     qexistsl_tac [`G1`, `tn1`] >> conj_tac
     >- (qpat_assum `ghost_kept_at lo cenv es sn G1 tn1 t Gf tf` mp_tac >>
         qpat_assum `!y. not_fresh_at sa y ==> not_fresh_at sn y` mp_tac >>
         rpt (pop_assum kall_tac) >> simp[ghost_kept_at_def] >> metis_tac[]) >>
     qpat_assum `tf = _` SUBST1_TAC >> simp[]) >>
  qpat_x_assum `ghost_inv_at D lo d cenv cx (es with outcomes := SOME rest) Gf tf _`
    (assume_tac o PURE_REWRITE_RULE [ghost_inv_at_inst_idx]) >>
  `inst_seq_ptr F D lo ctx fn PG G tn (emitted_insts sa sb) s Gf tf` by
    (irule (Q.SPECL [`emitted_insts sa sb`, `D`, `D`, `lo`,
       `ctx`, `fn`, `PG`, `G`, `tn`, `s`, `Gf`, `tf`] inst_seq_ptr_zero_to_lo) >>
     gvs[ghost_inv_at_def, arithmeticTheory.ADD_ASSOC]) >>
  `q = STRING #"%" (toString sa.cs_next_var)` by metis_tac[operand_11] >>
  `ctor_immutable_kept lo [] cenv cx s tn t tn1` by
    (`tn1.t_mem SUBSET tn.t_mem UNION {i | w2n v <= i /\ i < w2n v+32}` by
       (qpat_assum `tn1 = _` SUBST1_TAC >>
        qpat_assum `q = STRING _ _` SUBST_ALL_TAC >>
        drule_all hash_literal_alloc_memory_taint >> simp[]) >>
     simp[ctor_immutable_kept_def] >> rpt strip_tac >>
     qpat_assum `tn1.t_mem SUBSET _`
       (mp_tac o Q.SPEC `i` o REWRITE_RULE [SUBSET_DEF]) >>
     simp[] >> decide_tac) >>
  `ctor_immutable_kept lo [] cenv cx t tn1 t' tf` by
    (qpat_assum `ctor_immutable_kept lo [] cenv cx t tn1 (t' with vs_inst_idx := _) tf`
       mp_tac >> simp_tac (srw_ss()) [ctor_immutable_kept_def]) >>
  `ctor_immutable_kept lo [] cenv cx s tn t' tf` by
    (irule (SRULE [listTheory.APPEND] (Q.INST [`as1` |-> `[]`, `as2` |-> `[]`]
       ctor_immutable_kept_append)) >>
     qexistsl_tac [`t`, `tn1`] >> asm_rewrite_tac[]) >>
  qexistsl_tac [`t'`, `Gf`, `tf`] >> simp[ghost_inv_at_inst_idx]
QED
