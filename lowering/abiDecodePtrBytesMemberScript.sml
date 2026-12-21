Theory abiDecodePtrBytesMember
Ancestors
  loweringStateRelDefs
  abiDecodePtrBytesTail abiDecodePtrRead abiDecodePtrPrims abiDecodePtrScalarFrame
  abiDecodePtrHead[qualified,ignore_grammar]
  abiDecodePtrBytesPrefixLive abiDecoderBytesMemoryTailShape
  abiDecoderBytesBound abiDecoderRange abiDecoderGuard abiDecoderGuards abiDecoderContract
  emitHelperProps exprLoweringProps
  abiEncoder compileEnv emitHelper venomExecSemantics venomInst venomState
  words arithmetic arithmeticProps list rich_list pred_set
  bodyPtrBopScalarCompile bodyPtrBopScalarSeq freshWrites
  abiDecoderBytesPhases abiDecoderBytesPrefix abiDecodePtrNormalized
  abiDecoderBytestringOutcome abiDecoderBytesLoadFirstPrefix abiDecodeValidArrayHeader
  abiDecodePtrScalarAbort abiDecodePtrContinuation fragGasSeqPtr
  abiDecodePtrMemberFrame bodyPtrDefs ptrDiscipline finite_map
  bodyPtrBopScalarOutcome bodyPtrBopHashSuffix abiDecoderBytesRuntime
  assignTuplePtrLocalBytesCopy fragExec stateFrame decodeAbortDefs unitShapeDefs
  fragGasSeqAbort fragGasOriginPtr fragGasMode fragGasPathPtr fragGasPath
Libs
  markerLib

Theorem abi_decode_range_success_bounds:
  compile_abi_decode_range_check src e hi st = ((),st') /\
  fresh_vars_wrt st s /\ eval_operand src s = SOME p /\
  eval_operand e s = SOME q /\ eval_operand hi s = SOME h /\
  run_inst_seq (emitted_insts st st') s = OK t ==>
  w2n p <= w2n q /\ w2n q <= w2n h
Proof
  simp[compile_abi_decode_range_check_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  rpt (pairarg_tac >> gvs[]) >>
  rename1 `emit_op LT [e;src] st = (wrapped,c1)` >>
  rename1 `emit_op ISZERO [wrapped] c1 = (no_wrap,c2)` >>
  rename1 `emit_op GT [e;hi] c2 = (oob,c3)` >>
  rename1 `emit_op ISZERO [oob] c3 = (in_bounds,c4)` >>
  rename1 `emit_op AND [no_wrap;in_bounds] c4 = (ok,c5)` >>
  drule_all emit_op_LT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts st c1) s = OK s1` >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  `eval_operand e s2 = SOME q /\ eval_operand hi s2 = SOME h` by metis_tac[] >>
  drule_all emit_op_GT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c2 c3) s2 = OK s3` >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c3 c4) s3 = OK s4` >>
  `eval_operand no_wrap s4 = SOME (bool_to_word (bool_to_word (w2n q < w2n p) = 0w))` by metis_tac[] >>
  drule_all emit_op_AND_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c4 c5) s4 = OK s5` >>
  imp_res_tac inst_extends_emit_op >>
  imp_res_tac inst_extends_emit_void >>
  ntac 4 (drule_all abi_decode_sequence_chain >> strip_tac) >>
  `run_inst_seq (emitted_insts c5 st') s5 = OK t` by
    (qpat_assum `run_inst_seq (emitted_insts st c5) s = OK s5`
       (mp_then Any mp_tac run_inst_seq_emit_extend) >>
     disch_then (qspec_then `st'` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     qpat_assum `run_inst_seq (emitted_insts st st') s = OK t`
       (fn th => pure_rewrite_tac[th]) >> simp_tac (srw_ss()) []) >>
  drule emitted_insts_emit_void >> strip_tac >>
  gvs[run_inst_seq_def, mk_inst_def, Once step_inst_base_def,
      AllCaseEqs()]
QED

(* The same checked addition occurs in both head and payload guards. *)
Theorem abi_decode_add_range_success_bounds:
  emit_op ADD [src;len] sa = (e,sb) /\
  compile_abi_decode_range_check src e hi sb = ((),sc) /\
  fresh_vars_wrt sa s /\ eval_operand src s = SOME (p:bytes32) /\
  eval_operand len s = SOME c /\ eval_operand hi s = SOME h /\
  run_inst_seq (emitted_insts sa sc) s = OK t ==>
  w2n p + w2n c <= w2n h
Proof
  strip_tac >> drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sb) s = OK u` >>
  `eval_operand src u = SOME p /\ eval_operand hi u = SOME h` by metis_tac[] >>
  drule compile_abi_decode_range_check_shape >> strip_tac >>
  `run_inst_seq (emitted_insts sb sc) u = OK t` by
    metis_tac[run_inst_seq_emit_extend] >>
  drule_all abi_decode_range_success_bounds >> strip_tac >>
  `w2n p + w2n c < dimword(:256)` by
    (spose_not_then assume_tac >>
     `dimword(:256) <= w2n p + w2n c` by decide_tac >>
     drule w2n_add_overflow >> decide_tac) >>
  gvs[w2n_add_2]
QED

Theorem abi_decode_bytes_head_success_bound:
  abi_decode_bytes_head src hi sa = (head,sb) /\ hi <> Lit 0w /\
  fresh_vars_wrt sa s /\ eval_operand src s = SOME p /\
  eval_operand hi s = SOME h /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  w2n p + 32 <= w2n h
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_bytes_head _ _ _ = _` mp_tac >>
  simp[abi_decode_bytes_head_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  `eval_operand (Lit 32w) s = SOME 32w` by simp[eval_operand_def] >>
  drule_all abi_decode_add_range_success_bounds >> simp[dimword_def]
QED

Theorem abi_decode_bytes_payload_success_bound:
  abi_decode_bytes_payload_guard head len hi sa = ((),sb) /\ hi <> Lit 0w /\
  fresh_vars_wrt sa s /\ eval_operand head s = SOME p /\
  eval_operand len s = SOME c /\ eval_operand hi s = SOME h /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  w2n p + w2n c <= w2n h
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_bytes_payload_guard _ _ _ _ = _` mp_tac >>
  simp[abi_decode_bytes_payload_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  drule_all abi_decode_add_range_success_bounds >> simp[]
QED

Theorem abi_decode_add_range_scalar:
  emit_op ADD [src;len] sa = (e,sb) /\
  compile_abi_decode_range_check src e hi sb = ((),sc) /\
  src IN A /\ len IN A /\ hi IN A /\
  (!x. x IN R ==> not_fresh_at sa x) ==>
  ?B. bop_scalar_seq R A (emitted_insts sa sc) B /\ A SUBSET B /\ e IN B
Proof
  strip_tac >>
  `bop_scalar_seq R A (emitted_insts sa sb) (e INSERT A)` by
    (drule bop_scalar_seq_emit_op >> simp[]) >>
  `!x. x IN R ==> not_fresh_at sb x` by
    (drule emitted_insts_emit_op >> strip_tac >>
     fs[not_fresh_at_def] >> rpt strip_tac >>
     first_x_assum drule >> simp[]) >>
  `?B. bop_scalar_seq R (e INSERT A) (emitted_insts sb sc) B` by
    (drule abi_decode_range_scalar >>
     disch_then (qspecl_then [`R`, `e INSERT A`] mp_tac) >> simp[]) >>
  `emitted_insts sa sc = emitted_insts sa sb ++ emitted_insts sb sc` by
    (irule emitted_insts_append >>
     imp_res_tac emit_op_extends >>
     imp_res_tac compile_abi_decode_range_check_shape >>
     gvs[inst_extends_def]) >>
  `e INSERT A SUBSET B` by metis_tac[bop_scalar_seq_available] >>
  qexists_tac `B` >> simp[] >>
  conj_tac >- metis_tac[bop_scalar_seq_append] >>
  fs[SUBSET_DEF]
QED

Theorem abi_decode_bytes_head_scalar:
  abi_decode_bytes_head src hi sa = (head,sb) /\ hi <> Lit 0w /\
  src IN A /\ hi IN A /\ Lit 32w IN A /\
  (!x. x IN R ==> not_fresh_at sa x) ==>
  ?B. bop_scalar_seq R A (emitted_insts sa sb) B /\ A SUBSET B /\ head IN B
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_bytes_head _ _ _ = _` mp_tac >>
  simp[abi_decode_bytes_head_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  drule_all abi_decode_add_range_scalar >> simp[]
QED

Theorem abi_decode_bytes_payload_scalar:
  abi_decode_bytes_payload_guard head len hi sa = ((),sb) /\ hi <> Lit 0w /\
  head IN A /\ len IN A /\ hi IN A /\
  (!x. x IN R ==> not_fresh_at sa x) ==>
  ?B. bop_scalar_seq R A (emitted_insts sa sb) B /\ A SUBSET B
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_bytes_payload_guard _ _ _ _ = _` mp_tac >>
  simp[abi_decode_bytes_payload_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >>
  drule_all abi_decode_add_range_scalar >> metis_tac[]
QED

Theorem abi_decode_le_guard_success_bound:
  abi_decode_le_guard a b sa = ((),sb) /\
  fresh_vars_wrt sa s /\ eval_operand a s = SOME va /\
  eval_operand b s = SOME vb /\ run_inst_seq (emitted_insts sa sb) s = OK t ==>
  w2n va <= w2n vb
Proof
  simp[abi_decode_le_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `emit_op GT [a;b] sa = (oob,c1)` >>
  rename1 `emit_op ISZERO [oob] c1 = (ok,c2)` >>
  drule_all emit_op_GT_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa c1) s = OK u` >>
  drule_all emit_op_ISZERO_correct >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts c1 c2) u = OK v` >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  drule_all abi_decode_sequence_chain >> strip_tac >>
  `run_inst_seq (emitted_insts c2 sb) v = OK t` by
    metis_tac[run_inst_seq_emit_extend] >>
  drule emitted_insts_emit_void >> strip_tac >>
  gvs[run_inst_seq_def, mk_inst_def, Once step_inst_base_def, AllCaseEqs()]
QED

Theorem abi_decode_count_guard_trace:
  abi_decode_count_guard opc addr n sa = (cnt,sb) <=>
  ?sc. emit_op opc [addr] sa = (cnt,sc) /\
       abi_decode_le_guard cnt (Lit (n2w n)) sc = ((),sb)
Proof
  simp[abi_decode_count_guard_def, abi_decode_le_guard_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  eq_tac >> rpt strip_tac >> gvs[] >>
  metis_tac[pairTheory.PAIR, pairTheory.pair_CASES, oneTheory.one]
QED

Theorem abi_decode_le_guard_scalar:
  abi_decode_le_guard a b sa = ((),sb) /\ a IN A /\ b IN A /\
  (!x. x IN R ==> not_fresh_at sa x) ==>
  ?B. bop_scalar_seq R A (emitted_insts sa sb) B /\ A SUBSET B
Proof
  simp[abi_decode_le_guard_def, comp_bind_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >>
  rename1 `emit_op GT [a;b] sa = (oob,c1)` >>
  rename1 `emit_op ISZERO [oob] c1 = (ok,c2)` >>
  `bop_scalar_seq R A (emitted_insts sa c2) (ok INSERT oob INSERT A)` by
    (qpat_assum `emit_op GT _ _ = _`
       (mp_then Any mp_tac bop_scalar_seq_emit_iszero) >>
     disch_then drule >> simp[]) >>
  `bop_scalar_seq R (ok INSERT oob INSERT A) (emitted_insts c2 sb)
     (ok INSERT oob INSERT A)` by
    (drule bop_scalar_seq_emit_assert >> simp[]) >>
  `emitted_insts sa sb = emitted_insts sa c2 ++ emitted_insts c2 sb` by
    (imp_res_tac inst_extends_emit_op >>
     imp_res_tac inst_extends_emit_void >>
     `inst_extends sa c2` by metis_tac[inst_extends_trans] >>
     irule emitted_insts_append >> gvs[inst_extends_def]) >>
  qexists_tac `ok INSERT oob INSERT A` >> simp[SUBSET_DEF] >>
  irule bop_scalar_seq_append >> goal_assum (drule_at Any) >> simp[]
QED

Theorem abi_decode_bytes_member_phases:
  compile_abi_decode_to_buf (Var dst) pos MLOAD base_op hi
    (DecBytestring n) sa = ((),sb) /\ hi <> Lit 0w ==>
  ?addr cnt c1 c2 c3 c4.
    compile_abi_dec_addr base_op pos sa = (addr,c1) /\
    emit_op MLOAD [addr] c1 = (cnt,c2) /\
    abi_decode_le_guard cnt (Lit (n2w n)) c2 = ((),c3) /\
    abi_decode_bytes_end_guard pos cnt hi c3 = ((),c4) /\
    abi_decode_bytes_memory_tail (Var dst) addr c4 = ((),sb) /\
    inst_extends sa c1 /\ inst_extends c1 c2 /\ inst_extends c2 c3 /\
    inst_extends c3 c4 /\ inst_extends c4 sb /\
    same_blocks sa c1 /\ same_blocks c1 c2 /\ same_blocks c2 c3 /\
    same_blocks c3 c4 /\ same_blocks c4 sb /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb)
Proof
  strip_tac >>
  `abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all abi_decode_bytes_position_shape >> strip_tac >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decode_bytes_memory_phases, comp_bind_def,
     comp_ignore_bind_def, LET_THM] >>
  ntac 3 (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  fs[abi_decode_count_guard_trace] >>
  rename1 `compile_abi_dec_addr base_op pos sa = (addr,c1)` >>
  rename1 `emit_op MLOAD [addr] c1 = (cnt,c2)` >>
  rename1 `abi_decode_le_guard cnt (Lit (n2w n)) c2 = ((),c3)` >>
  rename1 `abi_decode_bytes_end_guard pos cnt hi c3 = ((),c4)` >>
  `inst_extends c3 c4 /\ same_blocks c3 c4` by
    (qpat_x_assum `abi_decode_bytes_end_guard _ _ _ _ = _` mp_tac >>
     simp[abi_decode_bytes_end_guard_def, abi_decode_bytes_end_def,
          abi_decode_le_guard_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, emit_op_def, emit_void_def, fresh_var_def,
          fresh_id_def, emit_def] >>
     disch_then (SUBST1_TAC o SYM) >>
     simp[NoAsms, inst_extends_def, emitted_insts_def, same_blocks_def,
          DROP_LENGTH_APPEND]) >>
  `same_blocks c2 c3` by
    (qpat_x_assum `abi_decode_le_guard _ _ _ = _` mp_tac >>
     simp[abi_decode_le_guard_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, emit_op_def, emit_void_def, fresh_var_def,
          fresh_id_def, emit_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[NoAsms, same_blocks_def]) >>
  `same_blocks c4 sb` by
    (qpat_x_assum `abi_decode_bytes_memory_tail _ _ _ = _` mp_tac >>
     simp[abi_decode_bytes_memory_tail_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, emit_op_def, emit_void_def, fresh_var_def,
          fresh_id_def, emit_def] >>
     disch_then (SUBST1_TAC o SYM) >> simp[NoAsms, same_blocks_def]) >>
  `inst_extends sa c1 /\ same_blocks sa c1` by
    (Cases_on `base_op = Lit 0w`
     >- gvs[compile_abi_dec_addr_zero, inst_extends_refl, same_blocks_def] >>
     fs[compile_abi_dec_addr_def] >>
     metis_tac[inst_extends_emit_op, emit_op_same_blocks]) >>
  imp_res_tac emit_op_same_blocks >> imp_res_tac inst_extends_emit_op >>
  imp_res_tac abi_decode_le_guard_shape >>
  imp_res_tac abi_decode_bytes_memory_tail_inst_extends >>
  fs[EVERY_CONJ]
QED

Theorem abi_decode_bytes_member_success_bounds:
  compile_abi_decode_to_buf (Var dst) pos MLOAD base_op hi
    (DecBytestring n) sa = ((),sb) /\ hi <> Lit 0w /\
  fresh_vars_wrt sa s /\ eval_operand pos s = SOME (n2w p) /\
  eval_operand hi s = SOME (n2w h) /\
  eval_operand base_op s = SOME b /\
  p+32+n < dimword(:256) /\ h < dimword(:256) /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  w2n (mload (w2n (b+n2w p)) s) <= n /\
  p+32+w2n (mload (w2n (b+n2w p)) s) <= h
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `c = w2n (mload (w2n (b+n2w p)) s)` >>
  `abi_decode_load MLOAD (n2w (w2n b+p):bytes32) s = n2w c` by
    (rewrite_tac[GSYM word_add_n2w] >>
     simp[Abbr `c`, abi_decode_load_def, mload_def]) >>
  `eval_operand base_op s = SOME (n2w (w2n b)) /\
    p < dimword (:256) /\ c < dimword (:256) /\ n < dimword (:256)` by
    (simp[Abbr `c`, w2n_lt] >> fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `~(n < c \/ h < w2n (n2w (p+32+c):bytes32))` by
    (disch_tac >> drule_all abi_decoder_bytes_revert >> simp[]) >>
  `p+32+c < dimword (:256)` by decide_tac >>
  fs[w2n_n2w]
QED

Theorem abi_decode_bytes_member_prefix_ptr:
  compile_abi_decode_to_buf (Var dst) pos MLOAD (Var src) hi
    (DecBytestring n) sa = ((),sb) /\ hi <> Lit 0w /\
  fn_has_code sa sb func /\ ~ctx_has_dalloca ctx /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  not_fresh_at sa src /\ not_fresh_at sa dst /\ fresh_vars_wrt sa s /\
  abi_decode_ptr_window G tn s src b h /\
  lookup_var dst s = SOME d /\ ptr_covers G tn dst s cap /\
  eval_operand pos s = SOME (n2w p) /\ eval_operand hi s = SOME (n2w h) /\
  op_prov G pos = NONE /\ op_taint tn pos = {} /\
  abi_decode_end_operand G tn pos hi /\
  p+32+n < dimword(:256) /\
  32+contractABI$ceil32 n <= cap /\ w2n d+cap < dimword(:256) /\
  w2n b+h < dimword(:256) /\ w2n b+h <= s.vs_alloca_next /\
  (w2n b+h <= w2n d \/ w2n d+cap <= w2n b) /\
  run_inst_seq (emitted_insts sa sb) s = OK u ==>
  ?c5 ar cnt s5 G5 tn5.
    abi_decode_bytes_memory_tail (Var dst) (Var ar) c5 = ((),sb) /\
    fn_has_code c5 sb func /\ inst_extends sa c5 /\ same_blocks sa c5 /\
    run_inst_seq (emitted_insts sa c5) s =
      OK (s5 with vs_inst_idx := s.vs_inst_idx) /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa c5) s G5 tn5 /\
    ~s5.vs_halted /\ s5.vs_current_bb = c5.cs_current_bb /\
    s5.vs_inst_idx = LENGTH c5.cs_current_insts /\ fresh_vars_wrt c5 s5 /\
    abi_decode_ptr_window G5 tn5 s5 src b h /\
    abi_decode_ptr_window G5 tn5 s5 ar (b+n2w p)
      (32+w2n (mload (w2n b+p) s)) /\
    lookup_var dst s5 = SOME d /\ ptr_covers G5 tn5 dst s5 cap /\
    eval_operand cnt s5 = SOME (n2w (w2n (mload (w2n b+p) s))) /\
    op_prov G5 cnt = NONE /\ op_taint tn5 cnt = {} /\
    not_fresh_at c5 dst /\ not_fresh_at c5 ar /\
    (!x. cnt = Var x ==> not_fresh_at c5 x) /\
    w2n (mload (w2n b+p) s) <= n /\
    p+32+w2n (mload (w2n b+p) s) <= h /\
    s5.vs_memory = s.vs_memory /\ tn5.t_mem = tn.t_mem /\
    (!x. not_fresh_at sa x ==> lookup_var x s5 = lookup_var x s /\
      FLOOKUP G5 x = FLOOKUP G x /\ op_taint tn5 (Var x) = op_taint tn (Var x)) /\
    tn5.t_stor = tn.t_stor /\ tn5.t_trans = tn.t_trans /\ tn5.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> not_fresh_at c5 x)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand (Var src) s = SOME b /\
    w2n b + h < dimword (:256) /\ h < dimword (:256)` by
    fs[abi_decode_ptr_window_def, eval_operand_def] >>
  drule_all abi_decode_bytes_member_success_bounds >> strip_tac >>
  `p+32 <= h /\ w2n b+p < dimword (:256)` by decide_tac >>
  `w2n (b+n2w p) = w2n b+p` by
    (simp[w2n_add_2] >> fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  qpat_assum `w2n (b+n2w p) = w2n b+p`
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  qabbrev_tac `c = w2n (mload (w2n b+p) s)` >>
  `c <= n /\ p+32+c <= h /\ n < dimword (:256)` by simp[] >>
  qpat_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
    (mp_then Any mp_tac abi_decode_bytes_member_phases) >>
  simp[] >>
  disch_then (qx_choosel_then [`addr`, `cnt`, `c1`, `c2`, `c3`, `c4`]
    (map_every assume_tac o CONJUNCTS)) >>
  `abi_decode_count_guard MLOAD addr n c1 = (cnt,c3)` by
    (simp[abi_decode_count_guard_trace] >> qexists_tac `c2` >> simp[]) >>
  `eval_operand (Var src) s = SOME (n2w (w2n b)) /\
    mload (w2n (n2w (w2n b+p):bytes32)) s = n2w c` by
    simp[Abbr `c`] >>
  mp_tac (Q.INST [`base_op` |-> `Var src`, `pos` |-> `pos`,
    `st` |-> `sa`, `st'` |-> `c4`, `addr` |-> `addr`,
    `c1` |-> `c1`, `c2` |-> `c3`, `cnt` |-> `cnt`,
    `limit` |-> `n`, `B` |-> `w2n (b:bytes32)`,
    `n` |-> `c`, `p` |-> `p`, `hi` |-> `hi`, `s` |-> `s`]
    abi_decode_bytes_load_first_prefix_sequence) >>
  (impl_tac >- (asm_simp_tac bool_ss [] >> qexists_tac `h` >> simp[])) >>
  disch_then (qx_choose_then `m` (map_every assume_tac o CONJUNCTS)) >>
  `op_prov G hi = NONE /\ op_taint tn hi = {}` by
    fs[abi_decode_end_operand_def] >>
  `!x. pos = Var x \/ hi = Var x ==> not_fresh_at sa x` by
    (qpat_assum `fresh_vars_wrt sa s` mp_tac >>
     qpat_assum `eval_operand pos s = SOME (n2w p)` mp_tac >>
     qpat_assum `eval_operand hi s = SOME (n2w h)` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[not_fresh_at_def] >> metis_tac[fresh_vars_wrt_eval_operand, GREATER_EQ]) >>
  mp_tac (Q.INST [`source` |-> `src`, `B` |-> `w2n (b:bytes32)`,
    `L` |-> `h`, `sb` |-> `c1`, `sc` |-> `c3`, `sf` |-> `c4`,
    `maxn` |-> `n`, `width` |-> `32+c`, `u` |-> `m`]
    abi_decode_memory_count_prefix_certificate) >>
  (impl_tac >- simp[DISJ_IMP_THM]) >>
  disch_then (qx_choosel_then [`ar`, `H`, `th`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `addr = Var ar` SUBST_ALL_TAC >>
  qabbrev_tac `s5 = m with vs_inst_idx := LENGTH c4.cs_current_insts` >>
  `!x. lookup_var x s5 = lookup_var x m` by simp[Abbr `s5`, lookup_var_def] >>
  `!G tn x b n. abi_decode_ptr_window G tn s5 x b n <=>
       abi_decode_ptr_window G tn m x b n` by
    simp[abi_decode_ptr_window_def, ptr_covers_def] >>
  `lookup_var dst s5 = SOME d` by
    (qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `dst` mp_tac) >> simp[]) >>
  `ptr_covers H th dst s5 cap` by
    (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >> qexistsl_tac [`G`, `s`, `tn`] >> simp[]) >>
  `m.vs_inst_idx = s.vs_inst_idx /\ ~m.vs_halted /\
    m.vs_current_bb = s.vs_current_bb /\ m.vs_memory = s.vs_memory` by
    (rpt conj_tac >>
     qpat_assum `m = s with vs_vars := _` (fn th => simp[Once th])) >>
  `same_blocks sa c4` by metis_tac[same_blocks_def] >>
  `cs_extends sa c4 /\ cs_extends c4 sb` by
    (conj_tac >> irule cs_extends_same_block >>
     fs[same_blocks_def, inst_extends_def, IS_PREFIX_APPEND, APPEND_ASSOC]) >>
  `fn_has_code c4 sb func` by metis_tac[fn_has_code_split] >>
  `run_inst_seq (emitted_insts sa c4) s =
    OK (s5 with vs_inst_idx := s.vs_inst_idx)` by
    simp[Abbr `s5`, venom_state_component_equality] >>
  `fresh_vars_wrt c4 s5` by
    (qpat_assum `fresh_vars_wrt c4 m` mp_tac >>
     simp[NoAsms, Abbr `s5`, fresh_vars_wrt_def]) >>
  `!x. cnt = Var x ==> not_fresh_at c4 x` by
    (qpat_assum `emit_op MLOAD [Var ar] c1 = (cnt,c2)` mp_tac >>
     qpat_assum `abi_decode_le_guard cnt _ c2 = ((),c3)` mp_tac >>
     qpat_assum `abi_decode_bytes_end_guard pos cnt hi c3 = ((),c4)` mp_tac >>
     qpat_assum `hi <> Lit 0w` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[abi_decode_bytes_end_guard_def, abi_decode_bytes_end_def,
          abi_decode_le_guard_def, comp_bind_def, comp_ignore_bind_def,
          comp_return_def, emit_op_def, emit_void_def, fresh_var_def,
          fresh_id_def, emit_def, not_fresh_at_def] >>
     rpt strip_tac >> gvs[ASCIInumbersTheory.toString_inj]) >>
  `s5.vs_current_bb = c4.cs_current_bb` by fs[Abbr `s5`, same_blocks_def] >>
  `~s5.vs_halted /\ s5.vs_memory = s.vs_memory /\
    s5.vs_inst_idx = LENGTH c4.cs_current_insts` by simp[Abbr `s5`] >>
  `abi_decode_ptr_window H th s5 src b h /\
    abi_decode_ptr_window H th s5 ar (b+n2w p) (32+c)` by
    (qpat_assum `abi_decode_ptr_window H th m ar _ _`
       (assume_tac o REWRITE_RULE [GSYM word_add_n2w, n2w_w2n]) >>
     fs[]) >>
  `eval_operand cnt s5 = eval_operand cnt m` by
    (Cases_on `cnt` >> simp[NoAsms, Abbr `s5`, eval_operand_def, lookup_var_def]) >>
  `eval_operand cnt s5 = SOME (n2w c)` by simp[Abbr `c`, ADD_COMM] >>
  `!x. not_fresh_at sa x ==> not_fresh_at c4 x` by
    (simp[not_fresh_at_def] >> metis_tac[LESS_EQ_TRANS]) >>
  qexistsl_tac [`c4`, `ar`, `cnt`, `s5`, `H`, `th`] >>
  asm_simp_tac (srw_ss()) [] >>
  qpat_assum `abi_decode_ptr_window H th m ar _ _` mp_tac >>
  rpt (pop_assum kall_tac) >>
  pure_rewrite_tac [GSYM word_add_n2w, n2w_w2n] >> simp[ADD_COMM]
QED

val bytes_load_check_code = ``[
  mk_inst load_id MLOAD [Var src] [len_var];
  mk_inst clamp_id GT [Var len_var; Lit (n2w max_len)] [over];
  mk_inst len_ok_id ISZERO [Var over] [len_ok];
  mk_inst len_assert_id ASSERT [Var len_ok] [];
  mk_inst data_id ADD [Var src; Lit 32w] [data_start];
  mk_inst end_id ADD [Var data_start; Var len_var] [endp];
  mk_inst past_id GT [Var endp; Var hi] [past];
  mk_inst end_ok_id ISZERO [Var past] [end_ok];
  mk_inst end_assert_id ASSERT [Var end_ok] []]``

Theorem abi_decode_bytes_absolute_prefix_code:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecBytestring max_len) sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) ==>
  ?rest load_id clamp_id len_ok_id len_assert_id data_id end_id past_id
       end_ok_id end_assert_id len_var over len_ok data_start endp past end_ok.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++ ^bytes_load_check_code ++ rest /\
    ALL_DISTINCT [src; len_var; over; len_ok; data_start; endp; past; end_ok] /\
    ALL_DISTINCT [hi; len_var; over; len_ok; data_start; endp; past; end_ok] /\
    len_var = STRING #"%" (toString sa.cs_next_var)
Proof
  strip_tac >>
  `Var hi <> Lit 0w` by simp[] >>
  drule_all abi_decode_bytes_member_phases >>
  disch_then (qx_choosel_then [`addr`, `cnt`, `addr_st`, `c2`, `c3`, `c4`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `compile_abi_dec_addr _ _ _ = _`
    (strip_assume_tac o REWRITE_RULE [compile_abi_dec_addr_zero, pairTheory.PAIR_EQ]) >>
  qpat_x_assum `sa = addr_st` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `Var src = addr` (SUBST_ALL_TAC o SYM) >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    fs[inst_extends_def, same_blocks_def] >>
  qpat_x_assum `inst_extends _ sb` (assume_tac o REWRITE_RULE [inst_extends_def]) >>
  qpat_x_assum `emit_op MLOAD _ _ = _` mp_tac >>
  qpat_x_assum `abi_decode_le_guard _ _ _ = _` mp_tac >>
  qpat_x_assum `abi_decode_bytes_end_guard _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [abi_decode_bytes_end_guard_def, abi_decode_bytes_end_def,
    abi_decode_le_guard_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  rpt strip_tac >> gvs[] >>
  map_every (fn n => qexists_tac `sa.cs_next_id + ^(numSyntax.term_of_int n)`)
    [0,1,2,3,4,5,6,7,8] >>
  map_every (fn n => qexists_tac
    `STRING #"%" (toString (sa.cs_next_var + ^(numSyntax.term_of_int n)))`)
    [1,2,3,4,5,6] >>
  qpat_x_assum `abi_decoder_operand_live _ (Var src)` mp_tac >>
  qpat_x_assum `abi_decoder_operand_live _ (Var hi)` mp_tac >>
  simp[abiDecoderReentryTheory.abi_decoder_operand_live_def,
       abiDecoderReentryTheory.abi_decoder_older_vars_def,
       ALL_DISTINCT, ASCIInumbersTheory.toString_inj]
QED

Theorem abi_decode_bytes_absolute_anchor_code:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecBytestring max_len) sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  lookup_block sa.cs_current_bb func.fn_blocks = SOME bb ==>
  (?rest. bb.bb_instructions = sa.cs_current_insts ++ rest) /\
  MEM (Var src) (EL (LENGTH sa.cs_current_insts) bb.bb_instructions).inst_operands /\
  ~writes_between bb.bb_instructions hi
    (LENGTH sa.cs_current_insts) (LENGTH sa.cs_current_insts+6)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_bytes_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`tail`, `load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `len_var`, `over`, `len_ok`,
     `data_start`, `endp`, `past`, `end_ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `fn_has_code sa sb func`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
  simp[IS_PREFIX_APPEND] >>
  disch_then (qx_choose_then `suffix` assume_tac) >>
  `bb.bb_instructions = sa.cs_current_insts ++ (^bytes_load_check_code ++ (tail ++ suffix))` by
    simp[APPEND_ASSOC] >>
  simp[EL_APPEND_EQN, mk_inst_def] >>
  strip_tac >>
  qpat_x_assum `writes_between _ _ _ _`
    (qx_choose_then `i` strip_assume_tac o REWRITE_RULE [writes_between_def]) >>
  `i = LENGTH sa.cs_current_insts \/
   i = LENGTH sa.cs_current_insts+1 \/
   i = LENGTH sa.cs_current_insts+2 \/
   i = LENGTH sa.cs_current_insts+3 \/
   i = LENGTH sa.cs_current_insts+4 \/
   i = LENGTH sa.cs_current_insts+5` by decide_tac >>
  gvs[EL_APPEND_EQN, mk_inst_def, ALL_DISTINCT]
QED

Theorem abi_decode_bytes_read_window_anchored[local]:
  insts = pre ++ ^bytes_load_check_code ++ rest /\
  ALL_DISTINCT [src; len_var; over; len_ok; data_start; endp; past; end_ok] /\
  ALL_DISTINCT [hi; len_var; over; len_ok; data_start; endp; past; end_ok] /\
  anchored_before insts (LENGTH pre) (LENGTH pre+6) hi ==>
  read_window_anchored insts (LENGTH pre) (LENGTH pre+8)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `anchored_before insts (LENGTH pre) (LENGTH pre+4) src` by
    (irule (cj 1 anchored_before_rules) >>
     qexistsl_tac [`LENGTH pre`, `LENGTH pre`] >>
     qpat_x_assum `insts = _` SUBST_ALL_TAC >>
     simp[relationTheory.RTC_REFL, EL_APPEND_EQN, mk_inst_def] >>
     disch_then (qx_choose_then `i` (map_every assume_tac o CONJUNCTS) o
       REWRITE_RULE [writes_between_def]) >>
     fs[MIN_DEF, MAX_DEF] >>
     `i = LENGTH pre \/ i = LENGTH pre+1 \/ i = LENGTH pre+2 \/
       i = LENGTH pre+3` by decide_tac >>
     gvs[EL_APPEND_EQN, mk_inst_def]) >>
  qpat_x_assum `insts = _` SUBST_ALL_TAC >>
  simp[read_window_anchored_def, EL_APPEND_EQN, mk_inst_def] >>
  qx_gen_tac `p` >> strip_tac >>
  `p = LENGTH pre+1 \/ p = LENGTH pre+2 \/ p = LENGTH pre+3 \/
    p = LENGTH pre+4 \/ p = LENGTH pre+5 \/ p = LENGTH pre+6 \/
    p = LENGTH pre+7 \/ p = LENGTH pre+8` by decide_tac >>
  gvs[EL_APPEND_EQN, mk_inst_def, pure_decode_opcode_def, operand_only_opcode_def] >>
  rpt strip_tac >> gvs[] >>
  disj1_tac >>
  FIRST [qexists_tac `LENGTH pre` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+1` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+2` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+4` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+5` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+6` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC,
         qexists_tac `LENGTH pre+7` >> simp[EL_APPEND_EQN, mk_inst_def] >> NO_TAC]
QED

Theorem abi_decode_bytes_read_short_check[local]:
  ALL_DISTINCT [src; len_var; over; len_ok; data_start; endp; past; end_ok] /\
  ALL_DISTINCT [hi; len_var; over; len_ok; data_start; endp; past; end_ok] /\
  lookup_var src t = SOME (n2w p) /\ lookup_var hi t = SOME (n2w h) /\
  lookup_var len_var t = SOME len /\
  (max_len < w2n len \/ h < p+32+w2n len) /\
  h < dimword (:256) /\ p+32+max_len < dimword (:256) ==>
  pure_decode_run (TL ^bytes_load_check_code) t
Proof
  simp_tac (srw_ss()) [ALL_DISTINCT, lookup_var_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `max_len < dimword (:256)` by
    (qpat_assum `p+32+max_len < dimword (:256)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
  Cases_on `w2n len > max_len` >>
  RULE_ASSUM_TAC (CONV_RULE (TRY_CONV (RAND_CONV SYM_CONV))) >>
  FIRST [
    (rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
      [Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
       operand_only_opcode_def, mk_inst_def, step_inst_base_opcode_eqs,
       exec_pure1_def, exec_pure2_def, eval_operand_def, lookup_var_def,
       update_var_def, FLOOKUP_UPDATE, FUPDATE_LIST_THM, bool_to_word_def,
       w2n_n2w, LESS_MOD]))) >> NO_TAC,
    `w2n ((n2w p + 32w + len):256 word) > h` by
      (`n2w p + 32w + len = (n2w (p+32+w2n len):256 word)` by
         (PURE_REWRITE_TAC [GSYM word_add_n2w] >> simp[]) >>
       `p+32+w2n len < dimword (:256) /\ h < p+32+w2n len` by
         (map_every (fn pat => qpat_assum pat mp_tac)
            [`~(w2n len > max_len)`, `p+32+max_len < dimword (:256)`,
             `max_len < w2n len \/ h < p+32+w2n len`] >>
          POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
       qpat_assum `n2w p + 32w + len = _` (PURE_ONCE_REWRITE_TAC o single) >>
       asm_simp_tac bool_ss [w2n_n2w, LESS_MOD, GREATER_DEF]) >>
    rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
      [Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
       operand_only_opcode_def, mk_inst_def, step_inst_base_opcode_eqs,
       exec_pure1_def, exec_pure2_def, eval_operand_def, lookup_var_def,
       update_var_def, FLOOKUP_UPDATE, FUPDATE_LIST_THM, bool_to_word_def,
       w2n_n2w, LESS_MOD]))]
QED

Theorem abi_decode_bytes_short_head_stop[local]:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
  bb.bb_instructions = pre ++ ^bytes_load_check_code ++ rest /\
  s.vs_inst_idx = LENGTH pre /\
  ALL_DISTINCT [src; len_var; over; len_ok; data_start; endp; past; end_ok] /\
  ALL_DISTINCT [hi; len_var; over; len_ok; data_start; endp; past; end_ok] /\
  anchored_before bb.bb_instructions (LENGTH pre) (LENGTH pre+6) hi /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off <= cap /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_len < 2 ** 254 /\ hi_off < src_off+32 /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `read_window_anchored bb.bb_instructions (LENGTH pre) (LENGTH pre+8)` by
    metis_tac[abi_decode_bytes_read_window_anchored] >>
  `LENGTH pre < LENGTH bb.bb_instructions /\
    EL (LENGTH pre) bb.bb_instructions = mk_inst load_id MLOAD [Var src] [len_var]` by
    simp[EL_APPEND_EQN] >>
  `TAKE 8 (DROP (SUC (LENGTH pre)) bb.bb_instructions) = TL ^bytes_load_check_code` by
    (qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     PURE_ONCE_REWRITE_TAC [rich_listTheory.DROP_SUC] >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
     simp[]) >>
  `!t p h. h < p+32 /\ h < dimword (:256) /\ p+32+max_len < dimword (:256) /\
       lookup_var src t = SOME (n2w p) /\ lookup_var hi t = SOME (n2w h) ==>
      ?u. step_inst_base (mk_inst load_id MLOAD [Var src] [len_var]) t = OK u /\
        !v. pure_decode_run (TL ^bytes_load_check_code)
         (update_var len_var v u with vs_inst_idx := SUC t.vs_inst_idx)` by
    (rpt strip_tac >>
     qexists_tac `update_var len_var (mload (w2n (n2w p : bytes32)) t) t` >>
     conj_tac >-
       simp[step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def, eval_operand_def] >>
     gen_tac >> MATCH_MP_TAC (Q.INST [`h` |-> `h`, `p` |-> `p`, `len` |-> `v`]
       abi_decode_bytes_read_short_check) >>
     fs[ALL_DISTINCT, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >> decide_tac) >>
  `b+hi_off < dimword (:256) /\ b+src_off+32+max_len < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `?u. step_inst_base (mk_inst load_id MLOAD [Var src] [len_var]) s = OK u /\
       !v. pure_decode_run (TL ^bytes_load_check_code)
         (update_var len_var v u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (first_x_assum (qspecl_then [`s`, `b+src_off`, `b+hi_off`] mp_tac) >> simp[]) >>
  qpat_x_assum `bb.bb_instructions = _` kall_tac >>
  simp_tac bool_ss [decode_stop_def, in_decode_abort_prefix_def,
    decode_abort_prefix_at_def, decode_prefix_reloc_ok_def] >>
  asm_simp_tac (srw_ss()) [mk_inst_def] >>
  conj_tac >-
    (qexistsl_tac [`LENGTH pre+8`, `u`] >> fs[mk_inst_def] >>
     gen_tac >> qpat_x_assum `!v. pure_decode_run _ _` (qspec_then `v` mp_tac) >>
     simp[]) >>
  map_every qx_gen_tac [`reloc`, `t`] >> strip_tac >>
  suspend "relocated"
QED

Resume abi_decode_bytes_short_head_stop[relocated]:
  markerLib.RESUME_TAC >>
  `reloc src = reloc hi` by
    (qpat_assum `!u v b sz. _ ==> reloc u = reloc v`
       (qspecl_then [`src`, `hi`, `b`, `cap`] mp_tac) >> simp[]) >>
  `reloc hi+cap < 2 ** 254` by
    (qpat_assum `!v b sz. FLOOKUP G v = SOME (b,sz) ==> _ /\ _`
       (qspecl_then [`hi`, `b`, `cap`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (mp_tac o CONJUNCT2) >>
     qpat_assum `b + cap < _` mp_tac >>
     simp_tac (srw_ss()) [] >> decide_tac) >>
  `reloc hi+hi_off < dimword (:256) /\
    reloc hi+src_off+32+max_len < dimword (:256)` by
    (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
  `lookup_var src t = SOME (n2w (reloc hi+src_off)) /\
    lookup_var hi t = SOME (n2w (reloc hi+hi_off))` by
    (qpat_assum `!v. ~retpc_var func v /\ _ ==> _` (fn th =>
       map_every (fn nm => mp_tac (Q.SPEC nm th)) [`src`, `hi`]) >>
     asm_simp_tac (srw_ss()) [reloc_var_val_def] >>
     PURE_REWRITE_TAC [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC,
       WORD_ADD_SUB_SYM, WORD_SUB_REFL, WORD_ADD_0] >> simp[WORD_ADD_COMM]) >>
  qpat_assum `!t p h. _ ==> _`
    (qspecl_then [`t`, `reloc hi+src_off`, `reloc hi+hi_off`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `moved` strip_assume_tac) >>
  qexistsl_tac [`LENGTH pre+8`, `moved`] >>
  fs[mk_inst_def]
QED

Finalise abi_decode_bytes_short_head_stop[local]

(* A dynamic child inherits the bound checked by its parent in this block. *)
Theorem abi_decode_ptr_bound_anchors_end:
  compile_abi_decode_ptr_bound child parent (Var hi) sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  insts = sb.cs_current_insts ++ rest /\
  LENGTH sb.cs_current_insts <= k /\ k <= p /\
  ~writes_between insts hi (LENGTH sb.cs_current_insts) p ==>
  anchored_before insts k p hi
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `_ = sb` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `insts = _` SUBST_ALL_TAC >>
  qabbrev_tac `j = LENGTH sa.cs_current_insts` >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  irule (cj 1 anchored_before_rules) >>
  qexistsl_tac [`j+4`, `j+1`] >>
  fs[Abbr `j`, EL_APPEND_EQN, mk_inst_def, MIN_DEF, MAX_DEF, LET_THM] >>
  conj_tac >- suspend "writes" >>
  suspend "dependency"
QED

Resume abi_decode_ptr_bound_anchors_end[dependency]:
  markerLib.RESUME_TAC >>
  irule (cj 2 relationTheory.RTC_RULES) >>
  qexists_tac `LENGTH sa.cs_current_insts+3` >>
  irule_at Any (cj 2 relationTheory.RTC_RULES) >>
  qexists_tac `LENGTH sa.cs_current_insts+2` >>
  irule_at Any relationTheory.RTC_SINGLE >>
  simp[pure_dda_step_def, writes_between_def, EL_APPEND_EQN, mk_inst_def,
       pure_decode_opcode_def, operand_only_opcode_def] >>
  rpt conj_tac >> gen_tac >> decide_tac
QED

Resume abi_decode_ptr_bound_anchors_end[writes]:
  markerLib.RESUME_TAC >>
  strip_tac >>
  qpat_x_assum `writes_between _ hi _ _`
    (qx_choose_then `i` (map_every assume_tac o CONJUNCTS) o
     REWRITE_RULE [writes_between_def]) >>
  Cases_on `LENGTH sa.cs_current_insts+5 <= i`
  >- (qpat_x_assum `~writes_between _ hi _ _` mp_tac >>
      rewrite_tac [writes_between_def] >>
      simp_tac bool_ss [] >> qexists_tac `i` >> simp[]) >>
  `i = LENGTH sa.cs_current_insts+1 \/ i = LENGTH sa.cs_current_insts+2 \/
   i = LENGTH sa.cs_current_insts+3 \/ i = LENGTH sa.cs_current_insts+4` by decide_tac >>
  gvs[EL_APPEND_EQN, mk_inst_def, abiDecoderReentryTheory.abi_decoder_operand_live_def,
      abiDecoderReentryTheory.abi_decoder_older_vars_def] >> res_tac
QED

Finalise abi_decode_ptr_bound_anchors_end

Theorem abi_decode_bytes_absolute_short_stop:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecBytestring max_len) sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
    (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
    anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) hi) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  src_off <= cap /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  max_len < 2 ** 254 /\ hi_off < src_off+32 /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_bytes_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`tail`, `load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `len_var`, `over`,
     `len_ok`, `data_start`, `endp`, `past`, `end_ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `fn_has_code sa sb func`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
  asm_rewrite_tac [IS_PREFIX_APPEND] >>
  disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `suffix` assume_tac))) >>
  `bb.bb_instructions = sa.cs_current_insts ++ ^bytes_load_check_code ++ (tail ++ suffix)` by
    (pure_once_rewrite_tac [APPEND_ASSOC] >> simp[APPEND_ASSOC]) >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  qpat_x_assum `!bb. lookup_block _ _ = SOME bb ==> _`
    (drule_then (map_every assume_tac o CONJUNCTS)) >>
  `anchored_before bb.bb_instructions (LENGTH sa.cs_current_insts)
     (LENGTH sa.cs_current_insts+6) hi` by
    (qpat_assum `s.vs_inst_idx = _` (fn idx =>
       qpat_assum `anchored_before bb.bb_instructions _ _ hi`
         (ACCEPT_TAC o REWRITE_RULE [idx]))) >>
  drule_all abi_decode_bytes_short_head_stop >> simp[]
QED

Theorem abi_decode_bytes_absolute_loaded_stop:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecBytestring max_len) sa = ((),sb) /\
  emit_op MLOAD [Var src] sa = (Var cnt,sc) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sc.cs_current_insts /\
  (!bb. MEM bb func.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
     lookup_block s.vs_current_bb func.fn_blocks = SOME bb) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\
  FLOOKUP G cnt = NONE /\ 0 < cap /\
  src_off+32 <= hi_off /\ hi_off <= cap /\ b+cap < 2 ** 254 /\
  len <= max_len /\ max_len < 2 ** 254 /\ hi_off < src_off+32+len /\
  lookup_var src s = SOME (n2w (b+src_off)) /\
  lookup_var hi s = SOME (n2w (b+hi_off)) /\
  lookup_var cnt s = SOME (n2w len) /\
  ~retpc_var func src /\ ~retpc_var func hi /\ ~retpc_var func cnt /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  op_taint tn (Var cnt) = {} ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_bytes_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`tail`, `load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `len_var`, `over`,
     `len_ok`, `data_start`, `endp`, `past`, `end_ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule emitted_insts_emit_op >> strip_tac >>
  `cnt = len_var /\ s.vs_inst_idx = LENGTH sa.cs_current_insts + 1` by fs[] >>
  `src <> hi` by
    (strip_tac >> gvs[] >>
     `b+src_off < dimword (:256) /\ b+hi_off < dimword (:256)` by
       (fs[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
     gvs[wordsTheory.n2w_11] >> decide_tac) >>
  qpat_x_assum `fn_has_code sa sb func`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
  asm_rewrite_tac [IS_PREFIX_APPEND] >>
  disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `suffix` assume_tac))) >>
  `bb.bb_instructions = sa.cs_current_insts ++ ^bytes_load_check_code ++ (tail ++ suffix)` by
    (pure_once_rewrite_tac [APPEND_ASSOC] >> simp[APPEND_ASSOC]) >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  qabbrev_tac `code = TL ^bytes_load_check_code` >>
  `DROP s.vs_inst_idx bb.bb_instructions = code ++ (tail ++ suffix)` by
    (qpat_assum `bb.bb_instructions = sa.cs_current_insts ++ ^bytes_load_check_code ++ (tail ++ suffix)`
       SUBST1_TAC >>
     qpat_assum `s.vs_inst_idx = LENGTH sa.cs_current_insts + 1` SUBST1_TAC >>
     pure_rewrite_tac [GSYM ADD1, rich_listTheory.DROP_SUC] >>
     pure_rewrite_tac [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
     simp[Abbr `code`]) >>
  `!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb` by
    metis_tac[optionTheory.SOME_11] >>
  mp_tac (Q.INST [`src` |-> `src`, `hi` |-> `hi`, `src_off` |-> `src_off`,
    `hi_off` |-> `hi_off`, `len_var` |-> `len_var`, `len` |-> `len`,
    `max_len` |-> `max_len`, `func` |-> `func`, `s` |-> `s`,
    `G` |-> `G`, `tn` |-> `tn`, `bb` |-> `bb`, `b` |-> `b`, `cap` |-> `cap`,
    `code` |-> `code`, `rest` |-> `tail ++ suffix`,
    `over` |-> `over`, `len_ok` |-> `len_ok`, `data` |-> `data_start`,
    `endp` |-> `endp`, `past` |-> `past`, `end_ok` |-> `end_ok`,
    `id0` |-> `clamp_id`, `id1` |-> `len_ok_id`, `id2` |-> `len_assert_id`,
    `id3` |-> `data_id`, `id4` |-> `end_id`, `id5` |-> `past_id`,
    `id6` |-> `end_ok_id`, `id7` |-> `end_assert_id`] abi_decode_bytes_bound_or_stop) >>
  gvs[Abbr `code`, ALL_DISTINCT] >> decide_tac
QED

Theorem abi_decode_bytes_absolute_revert_observed:
  compile_abi_decode_to_buf (Var dst) (Var src) MLOAD (Lit 0w) (Var hi)
    (DecBytestring max_len) sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  lookup_var src s = SOME (n2w p) /\ lookup_var hi s = SOME (n2w h) /\
  h < dimword (:256) /\ p+32+max_len < dimword (:256) /\
  (max_len < w2n (mload p s) \/ h < p+32+w2n (mload p s)) /\
  fn_has_code sa sb func /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (Abort Revert_abort post,Gf,z) ==>
  !obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort post)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all abi_decode_bytes_absolute_prefix_code >>
  disch_then (qx_choosel_then
    [`tail`, `load_id`, `clamp_id`, `len_ok_id`, `len_assert_id`, `data_id`,
     `end_id`, `past_id`, `end_ok_id`, `end_assert_id`, `len_var`, `over`, `len_ok`,
     `data_start`, `endp`, `past`, `end_ok`] (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `u = update_var len_var (mload p s) s` >>
  `p < dimword (:256)` by decide_tac >>
  `step_inst_base (mk_inst load_id MLOAD [Var src] [len_var]) s = OK u` by
    simp[Abbr `u`, step_inst_base_opcode_eqs, mk_inst_def, exec_read1_def,
         eval_operand_def, w2n_n2w] >>
  qabbrev_tac `t = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  `len_var <> src /\ len_var <> hi` by
    (qpat_x_assum `ALL_DISTINCT (_::_)` mp_tac >>
     qpat_x_assum `ALL_DISTINCT (_::_)` mp_tac >>
     simp[ALL_DISTINCT, EQ_SYM_EQ]) >>
  qpat_x_assum `len_var = STRING _ _` (K ALL_TAC) >>
  `pure_decode_run (TL ^bytes_load_check_code) t` by
    (MATCH_MP_TAC (Q.INST [`h` |-> `h`, `p` |-> `p`, `len` |-> `mload p s`]
       abi_decode_bytes_read_short_check) >>
     fs[Abbr `t`, Abbr `u`, lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  `~t.vs_halted /\ t.vs_current_bb = s.vs_current_bb` by
    simp[Abbr `t`, Abbr `u`, update_var_def] >>
  `t.vs_inst_idx = SUC s.vs_inst_idx` by simp[Abbr `t`] >>
  drule_all pure_decode_run_zero_path >>
  disch_then (qx_choose_then `raw_post` assume_tac) >>
  `!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort raw_post)` by
    (gen_tac >> disch_then (assume_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
     `?bb. lookup_block s.vs_current_bb obs.fn_blocks = SOME bb /\
        isPREFIX ^bytes_load_check_code (DROP s.vs_inst_idx bb.bb_instructions)` by
       (qpat_x_assum `?bb. lookup_block _ _ = _ /\ _`
          (qx_choose_then `bb` strip_assume_tac) >>
        qexists_tac `bb` >>
        qpat_x_assum `isPREFIX _ _` (qx_choose_then `rest` assume_tac o
          REWRITE_RULE [IS_PREFIX_APPEND]) >>
        conj_tac >-
          (qpat_assum `sb.cs_current_bb = _` (fn th =>
             RULE_ASSUM_TAC (PURE_ONCE_REWRITE_RULE [th])) >> simp[]) >>
        asm_simp_tac bool_ss [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, IS_PREFIX_APPEND] >>
        qexists_tac `tail ++ rest` >> REFL_TAC) >>
     drule instruction_prefix_cursor >> strip_tac >>
     `gas_path ctx obs t 0 (Abort Revert_abort raw_post)` by
       (first_x_assum (qspecl_then [`ctx`,`obs`,`bb`] mp_tac) >>
        qpat_assum `_.vs_current_bb = _.vs_current_bb` (fn th => PURE_REWRITE_TAC [th]) >>
        qpat_assum `_.vs_inst_idx = SUC _.vs_inst_idx` (fn th => PURE_REWRITE_TAC [th]) >>
        PURE_REWRITE_TAC [TL] >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
        DISCH_THEN ACCEPT_TAC) >>
     mp_tac (Q.SPECL [`F`,`ctx`,`obs`,`s`,`bb`,
       `mk_inst load_id MLOAD [Var src] [len_var]`,`u`,`0`,`Abort Revert_abort raw_post`]
       gas_marked_path_step) >>
     qunabbrev_tac `t` >>
     asm_simp_tac bool_ss [gas_marked_path_def] >>
     simp[mk_inst_def, is_terminator_def]) >>
  `gas_path ctx func s 0 (Abort Revert_abort post)` by
    (drule gas_origin_ptr_path_projections >> simp[] >> metis_tac[gas_path_ptr_erase]) >>
  `gas_path ctx func s 0 (Abort Revert_abort raw_post)` by simp[] >>
  `?fuel. run_from fuel ctx func s = Abort Revert_abort post` by
    metis_tac[gas_path_exit, exit_result_def] >>
  rename1 `run_from fuel ctx func s = Abort Revert_abort post` >>
  `?other. run_from other ctx func s = Abort Revert_abort raw_post` by
    metis_tac[gas_path_exit, exit_result_def] >>
  rename1 `run_from other ctx func s = Abort Revert_abort raw_post` >>
  `run_from (fuel+other) ctx func s = Abort Revert_abort post` by
    (irule gas_run_from_fuel_mono >> simp[] >> qexists_tac `fuel` >> simp[]) >>
  `run_from (fuel+other) ctx func s = Abort Revert_abort raw_post` by
    (irule gas_run_from_fuel_mono >> simp[] >> qexists_tac `other` >> simp[]) >>
  `raw_post = post` by metis_tac[exec_result_11] >>
  qpat_x_assum `raw_post = post` SUBST_ALL_TAC >> first_assum ACCEPT_TAC
QED

Theorem abi_decode_end_check_pass_ptr:
  compile_abi_decode_end_check (Var endpoint) (Var hi) sa = ((),sb) /\
  lookup_var endpoint s = SOME q /\
  lookup_var hi s = SOME h /\ FLOOKUP G endpoint = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var endpoint) (Var hi) /\
  0 < sz /\ b <= w2n q /\ w2n q <= w2n h /\ w2n h <= b+sz /\
  op_taint tn (Var endpoint) = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?u G' tn'.
    run_inst_seq (emitted_insts sa sb) s = OK u /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G' tn' /\
    u = s with vs_vars := u.vs_vars /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `FLOOKUP G hi = SOME (b,sz) /\ op_taint tn (Var hi) = {}` by
    fs[abi_decode_end_operand_def, op_prov_def] >>
  `b <= w2n h /\ w2n q <= b+sz` by decide_tac >>
  qpat_x_assum `compile_abi_decode_end_check _ _ _ = _` mp_tac >>
  simp[compile_abi_decode_end_check_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  rename1 `emit_op GT [Var endpoint;Var hi] sa = (over,c1)` >>
  rename1 `emit_op ISZERO [over] c1 = (ok,c2)` >>
  `?bad. over = Var bad /\ emitted_insts sa c1 =
       [mk_inst sa.cs_next_id GT [Var endpoint;Var hi] [bad]] /\
       !x. not_fresh_at sa x ==> x <> bad /\ not_fresh_at c1 x` by
    (qpat_assum `emit_op GT _ _ = _`
       (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     qexists_tac `STRING #"%" (toString sa.cs_next_var)` >>
     simp[not_fresh_at_def] >> rpt strip_tac >>
     first_x_assum irule >> simp[]) >>
  gvs[] >>
  mp_tac (Q.INST [`opc` |-> `GT`, `left` |-> `endpoint`, `right` |-> `hi`,
    `x` |-> `q`, `y` |-> `h`, `out` |-> `bad`, `sb` |-> `c1`]
    abiDecodePtrHeadTheory.abi_decode_same_site_compare_pass) >>
  (impl_tac >- (simp[] >> decide_tac)) >>
  disch_then (qx_choosel_then [`v`, `G1`, `tn1`] strip_assume_tac) >>
  `emitted_insts sa sb = emitted_insts sa c1 ++ emitted_insts c1 sb /\
    emitted_insts c1 sb = emitted_insts c1 c2 ++ emitted_insts c2 sb` by
    (imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
     metis_tac[emitted_insts_append, inst_extends_def, inst_extends_trans]) >>
  `?u. run_inst_seq (emitted_insts c1 sb) v = OK u` by
    (qpat_assum `emit_op ISZERO _ _ = _`
       (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     imp_res_tac emitted_insts_emit_void >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure1_def,
          bool_to_word_def, eval_operand_def, update_var_def, lookup_var_def,
          FLOOKUP_UPDATE]) >>
  rename1 `run_inst_seq (emitted_insts c1 sb) v = OK u` >>
  qabbrev_tac `R = {x | not_fresh_at sa x}` >>
  qabbrev_tac `A = {Var bad}` >>
  `bop_scalar_seq R A (emitted_insts c1 sb) (ok INSERT A)` by
    (qpat_assum `emitted_insts c1 sb = _` SUBST1_TAC >>
     irule bop_scalar_seq_append >> qexists_tac `ok INSERT A` >>
     conj_tac
     >- (irule bop_scalar_seq_emit_op >>
         conj_tac >- (simp[Abbr `R`] >> metis_tac[]) >>
         qexistsl_tac [`ISZERO`,`[Var bad]`] >> simp[Abbr `A`]) >>
     irule bop_scalar_seq_emit_assert >> qexistsl_tac [`ok`,`ASSERT`] >> simp[]) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c1 sb)` by
    (drule bop_scalar_seq_opcodes >> simp[EVERY_CONJ]) >>
  qabbrev_tac `v' = v with vs_inst_idx := SUC s.vs_inst_idx` >>
  `run_inst_seq (emitted_insts c1 sb) v' =
    OK (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    simp[Abbr `v'`, run_inst_seq_inst_idx, instIdxIndepTheory.exec_result_map_def] >>
  `!op. op IN A ==> op_prov G1 op = NONE /\ op_taint tn1 op = {}` by
    simp[Abbr `A`] >>
  `allocas_below_fmp v' = allocas_below_fmp s` by
    (simp_tac bool_ss [Abbr `v'`] >>
     qpat_assum `v = update_var _ _ s` (fn th => once_rewrite_tac [th]) >>
     simp[NoAsms, allocas_below_fmp_def, update_var_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp v'` by metis_tac[] >>
  drule_at (Pat `run_inst_seq _ v' = _`) bop_scalar_seq_run >>
  disch_then drule_all >>
  disch_then (qspecl_then [`fn`, `PG`, `D`] strip_assume_tac) >>
  qexistsl_tac [`u`, `G'`, `tn'`] >>
  `inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G' tn'` by
    (qpat_assum `emitted_insts sa sb = _` SUBST1_TAC >>
     irule inst_seq_ptr_append_run >>
     conj_tac >- simp[mk_inst_def, is_terminator_def] >>
     qexistsl_tac [`G1`,`v`,`tn1`] >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `emitted_insts sa c1 = [_]` (fn th =>
       pure_rewrite_tac [th, LENGTH, GSYM ADD1, ADD_CLAUSES]) >>
     qunabbrev_tac `v'` >> first_assum ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `emitted_insts sa sb = _` SUBST1_TAC >>
      qpat_assum `run_inst_seq (emitted_insts sa c1) s = OK v`
        (fn th => pure_once_rewrite_tac [MATCH_MP run_inst_seq_append th]) >>
      first_assum ACCEPT_TAC) >>
  simp[] >> fs[Abbr `R`, lookup_var_def, op_taint_def, update_var_def] >>
  qpat_assum `u = _` SUBST1_TAC >> simp[]
QED
