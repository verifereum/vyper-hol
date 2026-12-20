Theory bodyFullAbiDecodeLoopSourceExact
Ancestors
  bodyFullAbiDecodeLeafCases decoderArraySetupPtr calldataDynOwned
  bodyPtrBopScalarOutcome bodyPtrBopScalarSeq stateFrame
  allocaFootprint emitHelperProps exprLoweringProps freshWrites
  compileEnv emitHelper venomInst venomExecSemantics venomState
  abiDecoderIndexedAddress abiDecoderReentry loweringStateRelDefs
  words list rich_list finite_map
  bodyFullAbiDecodeRelativeLoadExact[qualified]
  decoderNavigationPtr[qualified] fragGasOriginPtrLoop
  fragExec ptrDiscipline instIdxIndep

(* The shared owned-state quotation; this introduces no HOL constant. *)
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

Triviality loop_source_binop:
  (opc = ADD \/ opc = MUL) /\ emit_op opc [lhs;rhs] sa = (out,sb) /\
  eval_operand lhs s = SOME a /\ eval_operand rhs s = SOME b /\
  op_taint tn lhs = {} /\ op_taint tn rhs = {} /\ op_prov G rhs = NONE /\
  (opc = MUL ==> op_prov G lhs = NONE) /\
  fn_has_code sa sb fn /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gt tt. run_inst_seq (emitted_insts sa sb) s = OK (t with vs_inst_idx := s.vs_inst_idx) /\
    t = s with <|vs_inst_idx := LENGTH sb.cs_current_insts; vs_vars := t.vs_vars|> /\
    t.vs_current_bb = sb.cs_current_bb /\
    eval_operand out t = SOME (if opc = ADD then a+b else a*b) /\
    op_taint tt out = {} /\ op_prov Gt out = (if opc = ADD then op_prov G lhs else NONE) /\
    abi_decoder_operand_live sb.cs_next_var out /\
    tt.t_mem = tn.t_mem /\ tt.t_stor = tn.t_stor /\ tt.t_trans = tn.t_trans /\
    tt.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP Gt x = FLOOKUP G x /\ op_taint tt (Var x) = op_taint tn (Var x)) /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,Gt,tt)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `emit_op opc _ sa = (out,sb)`
    (strip_assume_tac o MATCH_MP emitted_insts_emit_op) >>
  qabbrev_tac `val = if opc = ADD then a+b else a*b` >>
  qabbrev_tac `raw = update_var (STRING #"%" (toString sa.cs_next_var)) val s` >>
  `run_inst_seq (emitted_insts sa sb) s = OK raw` by
    (qpat_assum `emitted_insts sa sb = _` (PURE_ONCE_REWRITE_TAC o single) >>
     Cases_on `opc = ADD` >>
     fs[Abbr `raw`, Abbr `val`, run_inst_seq_def, step_inst_base_opcode_eqs,
        exec_pure2_def, mk_inst_def]) >>
  mp_tac (Q.SPECL [`opc`,`lhs`,`rhs`,`sa`,`out`,`sb`,`s`,`raw`,`a`,`b`,
      `G`,`tn`,`ARB`,`ctx`,`PG`,`ARB`] decoderNavigationPtrTheory.emit_binop_endpoint_ptr_origin_core_exact_frame) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then strip_assume_tac >>
  qexistsl [`raw with vs_inst_idx := LENGTH sb.cs_current_insts`,`HG`,`u`] >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `abi_decoder_operand_live sb.cs_next_var out` by
    (MATCH_MP_TAC (Q.INST [`st` |-> `sa`,`ops` |-> `[lhs;rhs]`,`opc` |-> `opc`]
       abi_decoder_operand_live_emit) >> first_assum ACCEPT_TAC) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
     (OK (raw with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)` by
    (gen_tac >>
     qpat_assum `!D lower explicit ctx' func. _ ==> gas_origin_ptr_path F _ _ _ _`
       (qspecl_then [`D`,`lo`,`explicit`,`ctx`,`fn`] MATCH_MP_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[Abbr `raw`, update_var_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
       venom_state_component_equality] >>
  qpat_assum `!x. not_fresh_at sa x ==> _ /\ FLOOKUP HG x = _ /\ _` mp_tac >>
  simp[lookup_var_def, FLOOKUP_UPDATE, not_fresh_at_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Theorem abi_decode_loop_source_joint_exact:
  emit_op ADD [src;Lit 32w] sa = (data,s1) /\
  emit_op MUL [idx;Lit (n2w asz)] s1 = (offset,s2) /\
  emit_op ADD [data;offset] s2 = (head,sb) /\
  eval_operand src s = SOME (n2w srcoff) /\ eval_operand idx s = SOME (n2w j) /\
  abi_decoder_operand_live sa.cs_next_var src /\
  abi_decoder_operand_live sa.cs_next_var idx /\
  op_prov G idx = NONE /\
  op_taint tn src = {} /\ op_taint tn idx = {} /\
  fn_has_code sa sb fn /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (^owned_decoder_state) sa s G tn /\
  not_fresh_at sa input /\ local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ?u Gu tnu.
    (?v. run_inst_seq (emitted_insts sa sb) s = OK v /\
         u = v with vs_inst_idx := LENGTH sb.cs_current_insts) /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,Gu,tnu)) /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (^owned_decoder_state) sb u Gu tnu /\
    eval_operand data u = SOME (n2w (srcoff+32)) /\
    eval_operand head u = SOME (n2w (srcoff+32+j*asz)) /\
    op_prov Gu data = op_prov G src /\ op_taint tnu data = {} /\
    op_prov Gu head = op_prov G src /\ op_taint tnu head = {} /\
    abi_decoder_operand_live sb.cs_next_var data /\
    abi_decoder_operand_live sb.cs_next_var head /\
    u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
    u.vs_alloca_next = s.vs_alloca_next /\ u.vs_labels = s.vs_labels /\
    tnu.t_mem = tn.t_mem /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      op_taint tnu (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  imp_res_tac exprSimAccountsTheory.emit_op_extends_next_var >>
  imp_res_tac emitted_insts_emit_op >>
  `cs_extends s1 sb` by metis_tac[cs_extends_trans] >>
  `fn_has_code sa s1 fn /\ fn_has_code s1 s2 fn /\ fn_has_code s2 sb fn` by
    metis_tac[fn_has_code_split] >>
  `eval_operand (Lit 32w) s = SOME 32w /\
   op_taint tn (Lit 32w) = {} /\ op_prov G (Lit 32w) = NONE` by
    simp[eval_operand_def,op_taint_def,op_prov_def] >>
  mp_tac (Q.INST [`sa` |-> `sa`, `sb` |-> `s1`, `opc` |-> `ADD`, `lhs` |-> `src`,
      `rhs` |-> `Lit 32w`, `s` |-> `s`, `lo` |-> `lo`, `fn` |-> `fn`, `PG` |-> `PG`,
      `ctx` |-> `ctx`, `explicit` |-> `explicit`, `G` |-> `G`, `tn` |-> `tn`,
      `out` |-> `data`, `a` |-> `n2w srcoff`, `b` |-> `32w`] loop_source_binop) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [word_add_n2w] >>
  disch_then (qx_choosel_then [`u1`,`G1`,`T1`] (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand idx u1 = SOME (n2w j) /\ op_taint T1 idx = {} /\ op_prov G1 idx = NONE` by
    (`eval_operand idx u1 = eval_operand idx s /\
      op_taint T1 idx = op_taint tn idx /\ op_prov G1 idx = op_prov G idx` by
       (MATCH_MP_TAC (Q.INST [`st` |-> `sa`] old_operand_ghost_frame) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        conj_tac >-
          (qpat_assum `u1 = s with <|vs_vars := _; vs_inst_idx := _|>`
             (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
        rpt strip_tac >> gvs[calldata_operand_live_not_fresh]) >>
     asm_simp_tac bool_ss []) >>
  `eval_operand (Lit (n2w asz)) u1 = SOME (n2w asz) /\
    op_taint T1 (Lit (n2w asz)) = {} /\ op_prov G1 (Lit (n2w asz)) = NONE` by
    simp[eval_operand_def,op_taint_def,op_prov_def] >>
  `allocas_from lo u1 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u1) /\
    ~u1.vs_halted /\ u1.vs_inst_idx = LENGTH s1.cs_current_insts` by
    (qpat_assum `u1 = s with <|vs_vars := _; vs_inst_idx := _|>`
       (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `allocas_from lo s` mp_tac >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     qpat_assum `~s.vs_halted` mp_tac >>
     simp[NoAsms,allocas_from_def,allocas_below_fmp_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`sa` |-> `s1`, `sb` |-> `s2`, `opc` |-> `MUL`, `lhs` |-> `idx`,
      `rhs` |-> `Lit (n2w asz)`, `s` |-> `u1`, `lo` |-> `lo`, `fn` |-> `fn`, `PG` |-> `PG`,
      `ctx` |-> `ctx`, `explicit` |-> `explicit`, `G` |-> `G1`, `tn` |-> `T1`,
      `out` |-> `offset`, `a` |-> `n2w j`, `b` |-> `n2w asz`] loop_source_binop) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [word_mul_n2w] >>
  disch_then (qx_choosel_then [`u2`,`G2`,`T2`] (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand data u2 = eval_operand data u1 /\
    op_taint T2 data = op_taint T1 data /\ op_prov G2 data = op_prov G1 data` by
    (MATCH_MP_TAC (Q.INST [`st` |-> `s1`] old_operand_ghost_frame) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >-
       (qpat_assum `u2 = u1 with <|vs_vars := _; vs_inst_idx := _|>`
          (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
     rpt strip_tac >>
     qpat_assum `abi_decoder_operand_live s1.cs_next_var data` mp_tac >>
     qpat_assum `data = Var x` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac bool_ss [calldata_operand_live_not_fresh]) >>
  `allocas_from lo u2 /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u2) /\
    ~u2.vs_halted /\ u2.vs_inst_idx = LENGTH s2.cs_current_insts` by
    (qpat_assum `u2 = u1 with <|vs_vars := _; vs_inst_idx := _|>`
       (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `allocas_from lo u1` mp_tac >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp u1` mp_tac >>
     qpat_assum `~u1.vs_halted` mp_tac >>
     simp[NoAsms,allocas_from_def,allocas_below_fmp_def] >> metis_tac[]) >>
  `eval_operand data u2 = SOME (n2w (srcoff+32)) /\ op_taint T2 data = {} /\
   op_prov G2 data = op_prov G src` by asm_simp_tac bool_ss [] >>
  mp_tac (Q.INST [`sa` |-> `s2`, `sb` |-> `sb`, `opc` |-> `ADD`, `lhs` |-> `data`,
      `rhs` |-> `offset`, `s` |-> `u2`, `lo` |-> `lo`, `fn` |-> `fn`, `PG` |-> `PG`,
      `ctx` |-> `ctx`, `explicit` |-> `explicit`, `G` |-> `G2`, `tn` |-> `T2`,
      `out` |-> `head`, `a` |-> `n2w (srcoff+32)`, `b` |-> `n2w (j*asz)`] loop_source_binop) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac (srw_ss()) [word_add_n2w] >>
  disch_then (qx_choosel_then [`u3`,`G3`,`T3`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "source_endpoint"
QED

Resume abi_decode_loop_source_joint_exact[source_endpoint]:
  `abi_decoder_operand_live s2.cs_next_var data /\ abi_decoder_operand_live sb.cs_next_var data` by
    (rpt conj_tac >> MATCH_MP_TAC (Q.INST [`first` |-> `s1.cs_next_var`]
       abi_decoder_operand_live_mono) >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  `eval_operand data u3 = eval_operand data u2 /\
    op_taint T3 data = op_taint T2 data /\ op_prov G3 data = op_prov G2 data` by
    (MATCH_MP_TAC (Q.INST [`st` |-> `s2`] old_operand_ghost_frame) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >-
       (qpat_assum `u3 = u2 with <|vs_vars := _; vs_inst_idx := _|>`
          (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
     rpt strip_tac >>
     qpat_assum `abi_decoder_operand_live s2.cs_next_var data` mp_tac >>
     qpat_assum `data = Var x` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac bool_ss [calldata_operand_live_not_fresh]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u3 = lookup_var x s /\
    FLOOKUP G3 x = FLOOKUP G x /\ op_taint T3 (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     `not_fresh_at s1 x /\ not_fresh_at s2 x` by
       (rpt conj_tac >> irule not_fresh_at_mono >> qexists_tac `sa` >>
        simp[]) >>
     map_every (fn p => qpat_assum p (qspec_then `x` mp_tac))
       [`!x. not_fresh_at sa x ==> lookup_var x u1 = _ /\ _`,
        `!x. not_fresh_at s1 x ==> lookup_var x u2 = _ /\ _`,
        `!x. not_fresh_at s2 x ==> lookup_var x u3 = _ /\ _`] >>
     simp_tac bool_ss [] >> rpt strip_tac >> asm_simp_tac bool_ss []) >>
  `state_frame u3 = state_frame (s with vs_inst_idx := LENGTH sb.cs_current_insts)` by
    (map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`u3 = u2 with <|vs_vars := _; vs_inst_idx := _|>`,
        `u2 = u1 with <|vs_vars := _; vs_inst_idx := _|>`,
        `u1 = s with <|vs_vars := _; vs_inst_idx := _|>`] >>
     simp_tac (srw_ss()) [state_frame_def,venom_state_component_equality]) >>
  `emitted_insts sa sb = emitted_insts sa s1 ++ emitted_insts s1 s2 ++ emitted_insts s2 sb` by
    (imp_res_tac inst_extends_emit_op >>
     metis_tac[emitted_insts_append,inst_extends_def,inst_extends_trans,APPEND_ASSOC]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> ALLOCA)
    (emitted_insts sa sb)` by
    (qpat_assum `emitted_insts sa sb = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[mk_inst_def,is_terminator_def]) >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (imp_res_tac emit_op_same_blocks >> fs[same_blocks_def]) >>
  `isPREFIX sa.cs_current_insts sb.cs_current_insts` by
    (qpat_assum `sb.cs_current_insts = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `s2.cs_current_insts = _` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `s1.cs_current_insts = _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[GSYM APPEND_ASSOC,IS_PREFIX_APPEND]) >>
  `~u3.vs_halted /\ u3.vs_inst_idx = LENGTH sb.cs_current_insts /\
    u3.vs_memory = s.vs_memory /\ u3.vs_allocas = s.vs_allocas /\
    u3.vs_alloca_next = s.vs_alloca_next /\ u3.vs_labels = s.vs_labels` by
    (map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`u3 = u2 with <|vs_vars := _; vs_inst_idx := _|>`,
        `u2 = u1 with <|vs_vars := _; vs_inst_idx := _|>`,
        `u1 = s with <|vs_vars := _; vs_inst_idx := _|>`] >>
     asm_simp_tac (srw_ss()) []) >>
  `alloca_history fn u3` by
    (MATCH_MP_TAC (Q.INST [`s` |-> `s`,`sa` |-> `sa`,`sb` |-> `sb`]
       bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_no_alloca_endpoint_history_lower) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
       qpat_assum `EVERY _ (emitted_insts sa sb)` mp_tac >>
         simp[EVERY_MEM] >> metis_tac[],
       qpat_assum `(^owned_decoder_state) sa s G tn` mp_tac >> simp[]]) >>
  `state_frame u3 = state_frame (s with vs_inst_idx := u3.vs_inst_idx)` by
    (qpat_assum `u3.vs_inst_idx = _` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  `(^owned_decoder_state) sb u3 G3 T3` by
    (irule bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_owned_scalar_frame_with_history_lower >>
     conj_tac >- asm_rewrite_tac[] >>
     qexistsl [`G`,`s`,`sa`,`tn`] >>
     asm_simp_tac bool_ss [] >> simp[]) >>
  qexistsl [`u3`,`G3`,`T3`] >>
  conj_tac
  >- (qexists_tac `u3 with vs_inst_idx := s.vs_inst_idx` >>
      conj_tac
      >| [ALL_TAC, simp[venom_state_component_equality]] >>
      qpat_assum `emitted_insts sa sb = _` (PURE_ONCE_REWRITE_TAC o single) >>
      PURE_REWRITE_TAC [APPEND_ASSOC] >>
      `run_inst_seq (emitted_insts sa s1 ++ (emitted_insts s1 s2 ++ emitted_insts s2 sb)) s =
       run_inst_seq (emitted_insts s1 s2 ++ emitted_insts s2 sb)
         (u1 with vs_inst_idx := s.vs_inst_idx)` by
        (MATCH_MP_TAC run_inst_seq_append >> first_assum ACCEPT_TAC) >>
      qpat_assum `run_inst_seq (_ ++ _) s = _`
        (PURE_ONCE_REWRITE_TAC o single o PURE_REWRITE_RULE [APPEND_ASSOC]) >>
      `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts s1 s2) /\
       EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts s2 sb)` by
        asm_simp_tac (srw_ss()) [mk_inst_def,is_terminator_def] >>
      `run_inst_seq (emitted_insts s1 s2) (u1 with vs_inst_idx := s.vs_inst_idx) =
       OK (u2 with vs_inst_idx := s.vs_inst_idx)` by
        (mp_tac (Q.SPECL [`emitted_insts s1 s2`,`u1`,`s.vs_inst_idx`] run_inst_seq_inst_idx) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `run_inst_seq (emitted_insts s1 s2) u1 = _`
           (PURE_ONCE_REWRITE_TAC o single) >>
         simp_tac (srw_ss()) [exec_result_map_def]) >>
      `run_inst_seq (emitted_insts s1 s2 ++ emitted_insts s2 sb)
         (u1 with vs_inst_idx := s.vs_inst_idx) =
       run_inst_seq (emitted_insts s2 sb) (u2 with vs_inst_idx := s.vs_inst_idx)` by
        (MATCH_MP_TAC run_inst_seq_append >> first_assum ACCEPT_TAC) >>
      qpat_assum `run_inst_seq (_ ++ _) (u1 with vs_inst_idx := _) = _`
        (PURE_ONCE_REWRITE_TAC o single) >>
      `run_inst_seq (emitted_insts s2 sb) (u2 with vs_inst_idx := s.vs_inst_idx) =
       OK (u3 with vs_inst_idx := s.vs_inst_idx)` by
        (mp_tac (Q.SPECL [`emitted_insts s2 sb`,`u2`,`s.vs_inst_idx`] run_inst_seq_inst_idx) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (PURE_ONCE_REWRITE_TAC o single) >>
         qpat_assum `run_inst_seq (emitted_insts s2 sb) u2 = _`
           (PURE_ONCE_REWRITE_TAC o single) >>
         simp_tac (srw_ss()) [exec_result_map_def]) >>
      first_assum ACCEPT_TAC) >>
  conj_tac
  >- (gen_tac >>
      MATCH_MP_TAC (Q.INST [`s1` |-> `u1`,`G1` |-> `G1`,`tn1` |-> `T1`]
        gas_origin_ptr_path_trans) >>
      conj_tac >- first_assum MATCH_ACCEPT_TAC >>
      MATCH_MP_TAC (Q.INST [`s1` |-> `u2`,`G1` |-> `G2`,`tn1` |-> `T2`]
        gas_origin_ptr_path_trans) >>
      conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  qpat_x_assum `(^owned_decoder_state) sb u3 G3 T3`
    (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [] >>
  conj_tac
  >- (qpat_assum `!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
        aid < origin.cs_next_id ==> off+sz <= u3.vs_alloca_next` mp_tac >>
      qpat_assum `u3.vs_alloca_next = s.vs_alloca_next` (PURE_ONCE_REWRITE_TAC o single) >>
      simp_tac bool_ss []) >>
  conj_tac
  >- (qpat_assum `!name b sz. local_region ce es0.scopes s0 name b sz ==> _` mp_tac >>
      qpat_assum `u3.vs_alloca_next = s.vs_alloca_next` (PURE_ONCE_REWRITE_TAC o single) >>
      simp_tac bool_ss []) >>
  conj_tac
  >- (qx_gen_tac `H'` >> strip_tac >>
      qpat_assum `!H. V H ==> _ /\ _ /\ ghost_kept_at lo ce es0 origin G0 tn0 s0 G3 T3`
        (qspec_then `H'` mp_tac) >>
      asm_simp_tac bool_ss []) >>
  first_assum ACCEPT_TAC
QED

Finalise abi_decode_loop_source_joint_exact
