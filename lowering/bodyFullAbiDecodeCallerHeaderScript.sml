(* Joint execution of the finite caller header, before output allocation. *)
Theory bodyFullAbiDecodeCallerHeader
Ancestors
  bodyFullAbiDecodeInterface bodyFullAbiDecodeLeafCases
  abiBuiltinDecodeSetup loweringHalt
  exprSimAbiDecodeBuiltinHeader abiDecoderAbortReentry
  abiDecoderVarSequence exprSimAbiDecodeFreshProbe
  abiDecodePtrRead assignTuplePtrLocalBytesCopy
  bodyPtrBopScalarCompile bodyPtrBopScalarOutcome
  bodyFullAbiDecodePath instSeqPtrLo fragGasOriginPtrDead
  stateFrame words finite_map pred_set list rich_list
  bodyFullAbiDecodeCallerPrefixJoint bodyFullAbiDecodeCallerGuardJoint
  abiBuiltinDecodeHeader abiBuiltinLengthGuard compileEnv exprSimAccounts
  fragExec fragGasPath fragGasOriginPtrLoop fragGasCopySeqLiftProps fragExecMem
  bodyFullAbiDecodeFiniteObserved entryDecoderHistoryFrame decoderGhostFramePtr
  abiDecodePtrMemberFrame abiEncoder valueCopy loweringStateRelDefs
  emitHelperProps exprLoweringProps freshWrites venomState venomInst
  ptrDiscipline instMemFrontier memSafeRun bodyPtrDefs abiDecoderReentry arithmetic
  bodyFullAbiDecodeRelativeLoadExact[qualified]

Theorem caller_header_end_add[local]:
  emit_op ADD [Var input;len] sa = (hi,sb) /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  ~u.vs_halted /\ u.vs_current_bb = sa.cs_current_bb /\
  u.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (?H. V H) /\ alloca_history fn u /\
  local_ptrs_reserved ce sa /\ origin.cs_next_var <= sa.cs_next_var /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!H. V H ==> stmt_state_rel H ctx fn ce cx es u /\
    ghost_inv_at (DF H) lo delta ce cx es Gp tnp u /\
    ghost_kept_at lo ce es0 origin G0 tn0 s0 Gp tnp) /\
  abi_decode_ptr_window Gp tnp u input (n2w a) n /\
  eval_operand len u = SOME (n2w n) /\ op_taint tnp len = {} /\
  op_prov Gp len = NONE /\ not_fresh_at sa input /\
  a+n < dimword (:256) ==>
  ?v Gq tnq.
    (!H. V H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,fn,PG)
      (u,Gp,tnp) [] (OK v,Gq,tnq)) /\
    (!obs. fn_has_code sa sb obs ==> gas_path ctx obs u 0 (OK v)) /\
    ~v.vs_halted /\ v.vs_current_bb = sb.cs_current_bb /\
    v.vs_inst_idx = LENGTH sb.cs_current_insts /\
    eval_operand hi v = SOME (n2w (a+n)) /\
    abi_decode_end_operand Gq tnq (Var input) hi /\
    abi_decoder_operand_live sb.cs_next_var hi /\
    v.vs_memory = u.vs_memory /\ v.vs_allocas = u.vs_allocas /\
    v.vs_alloca_next = u.vs_alloca_next /\
    state_frame v = state_frame (u with vs_inst_idx := v.vs_inst_idx) /\
    tnq.t_mem = tnp.t_mem /\ tnq.t_stor = tnp.t_stor /\
    tnq.t_trans = tnp.t_trans /\ tnq.t_imm = tnp.t_imm /\ alloca_history fn v /\
    (!x. not_fresh_at sa x ==> lookup_var x v = lookup_var x u /\
       FLOOKUP Gq x = FLOOKUP Gp x /\ op_taint tnq (Var x) = op_taint tnp (Var x)) /\
    (!H. V H ==> stmt_state_rel H ctx fn ce cx es v /\
      ghost_inv_at (DF H) lo delta ce cx es Gq tnq v /\
      ghost_kept_at lo ce es0 origin G0 tn0 s0 Gq tnq)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp u) /\ allocas_from lo u /\ alloca_inv u` by
    (qpat_assum `?H. V H` strip_assume_tac >>
     qpat_assum `!H. V H ==> _` (qspec_then `H` mp_tac) >> simp[] >>
     strip_tac >> fs[ghost_inv_at_def] >>
     metis_tac[bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp,
               stateRelProjTheory.stmt_state_rel_local_ptrs_alloca]) >>
  `compile_abi_dec_addr (Var input) len sa = (hi,sb)` by
    simp[compile_abi_dec_addr_def] >>
  `w2n (n2w a:bytes32)+n < dimword (:256)` by simp[w2n_n2w, LESS_MOD] >>
  qabbrev_tac `D0 = <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
  drule abi_decode_ptr_address >>
  disch_then (qspecl_then [`tnp`, `u`, `n`, `n`, `fn`, `ctx`, `n2w a`,
      `PG`, `Gp`, `D0`] mp_tac) >> simp[] >> strip_tac >>
  qpat_assum `emit_op ADD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  `inst_extends sa sb` by metis_tac[inst_extends_emit_op] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
       (emitted_insts sa sb) /\
   LENGTH (FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sb)) = 0 /\
   run_inst_seq_mem_ok (emitted_insts sa sb) u` by
    simp[mk_inst_def, is_terminator_def, run_inst_seq_mem_ok_last,
         below_frontier_no_ranges, inst_dload_in_section_other] >>
  `!obs. fn_has_code sa sb obs ==> gas_path ctx obs u 0 (OK t)` by
    (mp_tac (Q.INST [`s` |-> `u`, `t` |-> `t with vs_inst_idx := u.vs_inst_idx`,
       `code` |-> `emitted_insts sa sb`] abi_decode_finite_success_observed) >>
     (impl_tac >- simp[]) >>
     qpat_assum `t.vs_inst_idx = LENGTH sb.cs_current_insts`
       (fn th => simp[GSYM th, NoAsms])) >>
  `inst_seq_ptr F D0 lo ctx fn PG Gp tnp (emitted_insts sa sb) u G' tn'` by
    (irule (inst_seq_ptr_lower_bound_transport |> Q.INST [`lo0` |-> `0`]) >>
     simp[mk_inst_def]) >>
  `!explicit. gas_origin_ptr_path F (D0,lo,explicit,ctx,fn,PG)
     (u,Gp,tnp) [] (OK t,G',tn')` by
    (gen_tac >> mp_tac (Q.INST [`s` |-> `u`, `t` |-> `t with vs_inst_idx := u.vs_inst_idx`,
       `st` |-> `sa`, `st'` |-> `sb`, `func` |-> `fn`, `D` |-> `D0`,
       `G` |-> `Gp`, `H` |-> `G'`, `tn` |-> `tnp`, `qt` |-> `tn'`, `retaint` |-> `F`]
       fragGasOriginPtrLoopTheory.emitted_origin_ptr_path) >>
     (impl_tac >-
        (simp[mk_inst_def, is_terminator_def] >> rpt strip_tac >>
         `i.inst_opcode <> DALLOCA` suffices_by simp[] >>
         qpat_assum `[_] = pre ++ [i] ++ post` (mp_tac o Q.AP_TERM `MEM i`) >>
         simp[MEM_APPEND] >> strip_tac >> simp[])) >>
     qpat_assum `t.vs_inst_idx = LENGTH sb.cs_current_insts`
       (fn th => simp[GSYM th, NoAsms])) >>
  `alloca_history fn t` by
    (mp_tac (Q.INST [`s` |-> `u`, `t` |-> `t with vs_inst_idx := u.vs_inst_idx`]
       entry_straight_line_alloca_history) >>
     (impl_tac >- simp[inst_extends_def, mk_inst_def, is_terminator_def]) >>
     qpat_assum `t.vs_inst_idx = LENGTH sb.cs_current_insts`
       (fn th => simp[GSYM th, NoAsms])) >>
  `state_frame t = state_frame (u with vs_inst_idx := t.vs_inst_idx)` by
    simp[state_frame_def, venom_state_component_equality] >>
  `eval_operand (Var input) u = SOME (n2w a) /\ op_taint tnp (Var input) = {}` by
    (fs[abi_decode_ptr_window_def, ptr_covers_def, eval_operand_def] >> gvs[]) >>
  `abi_decode_end_operand G' tn' (Var input) hi` by
    (MATCH_MP_TAC (Q.INST [`D` |-> `D0`, `G` |-> `Gp`, `PG` |-> `PG`,
       `aw` |-> `n2w a`, `ctx` |-> `ctx`, `func` |-> `fn`, `len` |-> `len`,
       `nw` |-> `n2w n`, `s` |-> `u`, `sa` |-> `sa`, `sb` |-> `sb`,
       `tn` |-> `tnp`] abi_decode_end_operand_add) >> simp[]) >>
  qexistsl [`t`, `G'`, `tn'`] >>
  `abi_decoder_operand_live sb.cs_next_var hi` by metis_tac[abi_decoder_operand_live_emit] >>
  `eval_operand hi t = SOME (n2w (a+n))` by
    (qpat_assum `hi = Var out` SUBST1_TAC >>
     fs[eval_operand_def, abi_decode_ptr_window_def, word_add_n2w]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qunabbrev_tac `D0` >> metis_tac[gas_origin_ptr_path_from_no_dead])
  >> mp_tac (Q.INST [`s` |-> `u`, `G` |-> `Gp`, `tn` |-> `tnp`]
      bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_scalar_joint_frame_lower) >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> simp[]
QED

Theorem abi_decode_caller_header_joint:
  abi_builtin_decode_setup data min_size max_size outsz st = (ops,ready) /\
  fn_has_code st ready fn /\ fn_inst_ids_distinct fn /\
  local_ptrs_reserved ce st /\ origin.cs_next_var <= st.cs_next_var /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\ (?H. V H) /\
  alloca_history fn s /\ lo <= s.vs_alloca_next /\
  s0.vs_alloca_next <= s.vs_alloca_next /\
  (!aid off sz. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\
    aid < origin.cs_next_id ==> off+sz <= s.vs_alloca_next) /\
  (!name a sz. local_region ce es0.scopes s0 name a sz ==>
    a+sz <= s.vs_alloca_next) /\
  (!H. V H ==> stmt_state_rel H ctx fn ce cx es s /\
    ghost_inv_at (DF H) lo delta ce cx es G tn s /\
    ghost_kept_at lo ce es0 origin G0 tn0 s0 G tn) /\
  data = Var data_var /\ eval_operand data s = SOME (n2w b) /\
  op_taint tn data = {} /\ abi_decoder_operand_live st.cs_next_var data /\
  abi_decode_ptr_window G tn s data_var (n2w b) (32+LENGTH input_bytes) /\
  mload b s = n2w (LENGTH input_bytes) /\
  mem_bytes_at (b+32) (LENGTH input_bytes) s.vs_memory = input_bytes /\
  b+32+LENGTH input_bytes <= s.vs_alloca_next /\
  b+32+LENGTH input_bytes < dimword (:256) /\
  min_size <= max_size /\ max_size < dimword (:256) /\
  outsz < dimword (:256) /\ d+outsz < dimword (:256) /\
  (b+32+LENGTH input_bytes <= d \/ d+outsz <= b+32) /\
  ((FLOOKUP s.vs_allocas (abi_builtin_decode_output_site st min_size max_size) = NONE /\
      d = s.vs_alloca_next) \/
   FLOOKUP s.vs_allocas (abi_builtin_decode_output_site st min_size max_size) =
     SOME (d,outsz)) /\
  abi_builtin_decode_header data min_size max_size st = (inputs,header_st) ==>
  ?r Gh tnh.
    (!H. V H ==> gas_origin_ptr_path F (DF H,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (r,Gh,tnh)) /\
    (!obs. fn_has_code st header_st obs ==> gas_path ctx obs s 0 r) /\
    ((?u. r = Abort Revert_abort u) \/
     (?u input. r = OK u /\ ~u.vs_halted /\ u.vs_current_bb = header_st.cs_current_bb /\
       u.vs_inst_idx = LENGTH header_st.cs_current_insts /\
       FST (SND inputs) = Var input /\
       abi_decode_ptr_window Gh tnh u input (n2w (b+32)) (LENGTH input_bytes) /\
       eval_operand (FST inputs) u = SOME (n2w (LENGTH input_bytes)) /\
       min_size <= LENGTH input_bytes /\ LENGTH input_bytes <= max_size /\
       op_prov Gh (FST inputs) = NONE /\
       op_taint tnh (FST inputs) = {} /\ op_taint tnh (FST (SND inputs)) = {} /\
       abi_decoder_operand_live header_st.cs_next_var (FST inputs) /\
       abi_decoder_operand_live header_st.cs_next_var (FST (SND inputs)) /\
       abi_decoder_operand_live header_st.cs_next_var (SND (SND inputs)) /\
       eval_operand (SND (SND inputs)) u = SOME (n2w (b+32+LENGTH input_bytes)) /\
       abi_decode_end_operand Gh tnh (FST (SND inputs)) (SND (SND inputs)) /\
       op_prov Gh (FST (SND inputs)) = op_prov G data /\
       u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
       u.vs_alloca_next = s.vs_alloca_next /\
       state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx) /\
       tnh.t_mem = tn.t_mem /\ tnh.t_stor = tn.t_stor /\
       tnh.t_trans = tn.t_trans /\ tnh.t_imm = tn.t_imm /\ alloca_history fn u /\
       (!x. not_fresh_at st x ==> lookup_var x u = lookup_var x s /\
         FLOOKUP Gh x = FLOOKUP G x /\ op_taint tnh (Var x) = op_taint tn (Var x)) /\
       (!H. V H ==> stmt_state_rel H ctx fn ce cx es u /\
         ghost_inv_at (DF H) lo delta ce cx es Gh tnh u /\
         ghost_kept_at lo ce es0 origin G0 tn0 s0 Gh tnh)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `?len sa src sb hi end_st.
    emit_op MLOAD [data] st = (len,sa) /\
    emit_op ADD [data; Lit 32w] sa = (src,sb) /\
    emit_op ADD [src;len] sb = (hi,end_st) /\
    abi_builtin_length_guard len min_size max_size end_st = ((),header_st) /\
    inputs = (len,src,hi)` by
    (qpat_assum `abi_builtin_decode_header _ _ _ _ = _` mp_tac >>
     simp[NoAsms, abi_builtin_decode_header_def, comp_bind_def,
          comp_ignore_bind_def, comp_return_def] >>
     ntac 4 (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
     metis_tac[]) >>
  drule_all (BETA_RULE abi_decode_caller_prefix_joint) >>
  disch_then (qspecl_then [`explicit`, `PG`]
    (qx_choose_then `u` (qx_choose_then `Gp` (qx_choose_then `tnp`
      (map_every assume_tac o CONJUNCTS))))) >>
  `cs_extends st sb /\ cs_extends sb end_st /\
   st.cs_next_var <= sb.cs_next_var /\ sb.cs_next_var <= end_st.cs_next_var` by
    (imp_res_tac emit_op_extends_next_var >> metis_tac[cs_extends_trans, LESS_EQ_TRANS]) >>
  `cs_extends end_st header_st` by
    (drule abi_builtin_length_guard_shape >> strip_tac >>
     irule cs_extends_same_block >> simp[]) >>
  `cs_extends header_st ready` by
    (drule abi_builtin_decode_setup_trace >> strip_tac >>
     qpat_assum `abi_builtin_decode_header data min_size max_size st = (inputs,header_st)`
       (fn th => fs[th]) >>
     irule compile_alloc_buffer_extends >> metis_tac[]) >>
  `fn_has_code sb end_st fn /\ fn_has_code end_st header_st fn` by
    metis_tac[fn_has_code_split, fn_has_code_mid, cs_extends_trans] >>
  `local_ptrs_reserved ce sb /\ origin.cs_next_var <= sb.cs_next_var /\
   (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x)` by
    metis_tac[local_ptrs_reserved_next_var, freshWritesTheory.not_fresh_at_mono,
              LESS_EQ_TRANS] >>
  qpat_assum `?input. src = Var input /\ _` strip_assume_tac >>
  qpat_x_assum `src = Var input` SUBST_ALL_TAC >>
  `not_fresh_at sb input` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  mp_tac (Q.INST [`sa` |-> `sb`, `sb` |-> `end_st`, `a` |-> `b+32`,
     `n` |-> `LENGTH (input_bytes:word8 list)`] caller_header_end_add) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`v`, `Gq`, `tnq`] (map_every assume_tac o CONJUNCTS)) >>
  `!op. abi_decoder_operand_live sb.cs_next_var op ==>
     eval_operand op v = eval_operand op u /\
     op_prov Gq op = op_prov Gp op /\ op_taint tnq op = op_taint tnp op` by
    (Cases >> fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
                 GSYM loweringStateRelDefsTheory.not_fresh_at_def,
                 eval_operand_def, op_prov_def, op_taint_def]) >>
  `abi_decode_ptr_window Gq tnq v input (n2w (b+32)) (LENGTH input_bytes)` by
    (irule abi_decode_ptr_window_frame >> qexistsl [`Gp`, `u`, `tnp`] >>
     fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
        GSYM loweringStateRelDefsTheory.not_fresh_at_def]) >>
  `state_frame v = state_frame (s with vs_inst_idx := v.vs_inst_idx)` by
    (qpat_assum `state_frame v = _` SUBST1_TAC >>
     `u = (s with vs_inst_idx := u.vs_inst_idx) with vs_vars := u.vs_vars` by
       metis_tac[state_frame_eq_reconstruct] >>
     qpat_assum `u = _` SUBST1_TAC >> simp[NoAsms, state_frame_def]) >>
  `!x. not_fresh_at st x ==> lookup_var x v = lookup_var x s /\
     FLOOKUP Gq x = FLOOKUP G x /\ op_taint tnq (Var x) = op_taint tn (Var x)` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `abi_decoder_operand_live end_st.cs_next_var len /\
   abi_decoder_operand_live end_st.cs_next_var (Var input)` by
    metis_tac[abi_decoder_operand_live_mono] >>
  `st.cs_next_var <= end_st.cs_next_var` by decide_tac >>
  `eval_operand len v = SOME (n2w (LENGTH input_bytes)) /\
   op_prov Gq len = NONE /\ op_taint tnq len = {} /\ op_taint tnq (Var input) = {}` by
    (qpat_assum `!op. abi_decoder_operand_live _ op ==> _`
       (fn th => mp_tac (Q.SPEC `len` th) >> mp_tac (Q.SPEC `Var input` th)) >>
     simp[]) >>
  mp_tac (Q.INST [`sb` |-> `end_st`, `u` |-> `v`, `Gp` |-> `Gq`, `tnp` |-> `tnq`,
      `src` |-> `Var input`] abi_decode_caller_guard_joint) >>
  (impl_tac >-
    (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     PURE_ASM_REWRITE_TAC [] >> TRY REFL_TAC >>
     qexists_tac `input` >> simp[])) >>
  disch_then (qx_choosel_then [`r`, `Gh`, `tnh`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`r`, `Gh`, `tnh`] >>
  conj_tac >-
   (qx_gen_tac `h` >> strip_tac >>
    `gas_origin_ptr_path F (DF h,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK v,Gq,tnq)` by
      (irule gas_origin_ptr_path_trans >> qexistsl [`Gp`, `u`, `tnp`] >> simp[]) >>
    irule gas_origin_ptr_path_trans >> qexistsl [`Gq`, `v`, `tnq`] >> simp[]) >>
  conj_tac >-
   (qx_gen_tac `obs` >> strip_tac >>
    `fn_has_code st sb obs /\ fn_has_code sb end_st obs /\
     fn_has_code end_st header_st obs` by
      metis_tac[fn_has_code_split, fn_has_code_mid, cs_extends_trans] >>
    `gas_path ctx obs s 0 (OK u) /\ gas_path ctx obs u 0 (OK v) /\
      gas_path ctx obs v 0 r` by simp[] >>
    metis_tac[gas_path_then, ADD_CLAUSES]) >>
  qpat_x_assum `(?v. r = Abort Revert_abort v) \/ _`
    (DISJ_CASES_THEN (qx_choose_then `ret` (map_every assume_tac o CONJUNCTS))) >-
    (disj1_tac >> qexists_tac `ret` >> first_assum ACCEPT_TAC) >>
  `abi_decode_end_operand Gh tnh (Var input) hi` by
    fs[abi_decode_end_operand_def] >>
  `op_prov Gh (Var input) = op_prov G data` by
    (qpat_assum `!op. abi_decoder_operand_live sb.cs_next_var op ==> _`
       (qspec_then `Var input` mp_tac) >> simp[]) >>
  disj2_tac >> qexistsl_tac [`ret`, `input`] >>
  qpat_assum `?x. Var input = Var x /\ abi_decode_ptr_window Gh tnh ret x _ _`
    (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_assum `inputs = (len,Var input,hi)`
    (fn th => pure_rewrite_tac [th, pairTheory.FST, pairTheory.SND]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> PURE_ASM_REWRITE_TAC [] >> REFL_TAC
QED
