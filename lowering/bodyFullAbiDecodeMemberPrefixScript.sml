Theory bodyFullAbiDecodeMemberPrefix
Ancestors
  exprSimWordBuiltins[qualified,ignore_grammar]
  bodyFullAbiDecodeFiniteGuardEffect[qualified,ignore_grammar]
  bodyFullAbiDecodeOwnedStateProps
  abiDecoderNavigationTotal abiDecoderVarSequence abiDecoderReentryPointer
  exprSimAbiDecodeCompositePrefix abiDecodeRejectMemberOffset abiDecodeValidMemberTraversal
  abiDecodePtrMemberFrame abiDecoderContract bodyPtrDefs arithmetic unitShapeDefs
  compileAllocaProvenance allocaHistory stateFrame
  bodyFullAbiDecodeFiniteObserved bodyFullAbiDecodeScalarObserved
  bodyFullAbiDecodeRelativeLoadExact[qualified,ignore_grammar]
  bodyPtrBopScalarOutcome bodyPtrBopScalarSeq fragGasPath
  gasOriginPtrLabels bodyFullAbiDecodeInterface bodyFullAbiDecodeFiniteGuard
  bodyFullAbiDecodeLeafCases abiDecodePtrPrims abiDecodePtrHead abiDecodePtrBytesTail
  instSeqPtrLo fragGasSeqPtr fragGasOriginPtrLoop fragExecMem abiDecoderCoherence
  abiDecoderMemberInfos abiDecoderReentry vyperABI valueEncoding
  bodyPtrTypeBuiltinsBounds loweringStateRelDefs loweringShapeRules
  emitHelper compileEnv emitHelperProps exprLowering exprLoweringProps
  abiEncoder venomExecSemantics venomInst venomState words list rich_list finite_map

(* Alpha-identical to the existing owned interface, not a HOL definition. *)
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

(* Lift the already selected raw successor, independently of the ghost frame. *)
Theorem member_prefix_normal_observed[local]:
  inst_extends sa sb /\ sb.cs_current_bb = sa.cs_current_bb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
              i.inst_opcode <> GAS) (emitted_insts sa sb) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  u = t with vs_inst_idx := LENGTH sb.cs_current_insts ==>
  !obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK u)
Proof
  rpt strip_tac >>
  qpat_assum `u = _` (fn th => once_rewrite_tac[th]) >>
  irule abi_decode_finite_success_observed >> simp[] >>
  qexistsl_tac [`emitted_insts sa sb`, `sa`] >>
  simp[GSYM emitHelperPropsTheory.inst_extends_def] >>
  gvs[EVERY_MEM, FILTER_EQ_NIL] >> metis_tac[]
QED

Theorem member_prefix_scalar_observed[local]:
  bop_scalar_seq R A (emitted_insts sa sb) B /\
  inst_extends sa sb /\ sb.cs_current_bb = sa.cs_current_bb /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  u = t with vs_inst_idx := LENGTH sb.cs_current_insts ==>
  (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK u)) /\
  u.vs_allocas = s.vs_allocas /\ u.vs_memory = s.vs_memory
Proof
  strip_tac >> conj_tac
  >- (drule_then assume_tac bop_scalar_seq_opcodes >> rpt strip_tac >>
      irule member_prefix_normal_observed >> simp[] >>
      qexistsl_tac [`sa`, `sb`, `t`] >> simp[]) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  qpat_assum `u = _` (fn th => once_rewrite_tac[th]) >>
  qpat_assum `t = _` (fn th => once_rewrite_tac[th]) >> simp[]
QED

Theorem abi_decode_member_actual_joint_observed[local]:
  emit_op ADD [src;offset] sa = (actual,sm) /\
  abi_decode_ge_guard actual src sm = ((),sb) /\
  eval_operand src s = SOME sw /\ eval_operand offset s = SOME ow /\
  abi_decoder_operand_live sa.cs_next_var src /\
  op_prov G src = NONE /\ op_prov G offset = NONE /\
  op_taint tn src = {} /\ op_taint tn offset = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ fn_has_code sa sb fn /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ (^owned_decoder_state) sa s G tn /\
  not_fresh_at sa input /\ local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  (?t Gf tnf. (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) /\
    (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort t))) \/
  (?u Gf tnf.
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK u,Gf,tnf)) /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (^owned_decoder_state) sb u Gf tnf /\
    eval_operand actual u = SOME (sw+ow) /\ w2n sw <= w2n (sw+ow) /\
    op_prov Gf actual = NONE /\ op_taint tnf actual = {} /\
    (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK u)) /\
    tnf.t_mem = tn.t_mem /\ u.vs_allocas = s.vs_allocas /\
    u.vs_memory = s.vs_memory /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)))
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `?B. bop_scalar_seq {x | not_fresh_at sa x} {src;offset}
     (emitted_insts sa sb) B /\ actual IN B` by
    (irule abi_decode_position_suffix_scalar >>
     conj_tac >- simp[] >>
     qexistsl_tac [`Lit 1w`, `sm`, `offset`, `src`] >> simp[]) >>
  pop_assum strip_assume_tac >>
  `!op. op IN {src;offset} ==>
      op_prov G op = NONE /\ op_taint tn op = {}` by
    (pure_rewrite_tac[pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
     rpt strip_tac >> gvs[]) >>
  `inst_extends sa sb /\ sb.cs_current_bb = sa.cs_current_bb /\
   sa.cs_next_var <= sb.cs_next_var /\ sa.cs_next_id <= sb.cs_next_id /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by
    (qpat_x_assum `abi_decode_ge_guard _ _ _ = _` mp_tac >>
     qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[abiDecoderGuardTheory.abi_decode_ge_guard_def,
       comp_bind_def, comp_ignore_bind_def, emit_op_def, emit_void_def,
       fresh_var_def, fresh_id_def, emit_def, comp_return_def] >>
     rpt strip_tac >> gvs[] >>
     simp_tac (srw_ss()) [inst_extends_def, emitted_insts_def] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp_tac (srw_ss()) [DROP_LENGTH_APPEND, mk_inst_def]) >>
  drule_all abi_decode_member_actual_run >> strip_tac
  >- (disj1_tac >> `lo <= s.vs_alloca_next` by fs[] >>
      drule_all member_scalar_revert_observed >>
      disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
      qexistsl_tac [`u`, `Gf`, `tnf`] >> asm_rewrite_tac[]) >>
  disj2_tac >>
  drule_all (BETA_RULE bodyFullAbiDecodeFiniteGuardEffectTheory.abi_decode_scalar_guard_success_joint_effect) >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  `(!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK u)) /\
   u.vs_allocas = s.vs_allocas /\ u.vs_memory = s.vs_memory` by
    (drule_all member_prefix_scalar_observed >>
     disch_then (qspec_then `ctx` mp_tac) >> simp[]) >>
  qexistsl_tac [`u`, `Gf`, `tnf`] >> asm_rewrite_tac[] >>
  qpat_x_assum `u = _` (fn th => rewrite_tac[th]) >>
  gvs[eval_operand_def, lookup_var_def]
QED

Theorem abi_decode_member_actual_joint:
  emit_op ADD [src;offset] sa = (actual,sm) /\
  abi_decode_ge_guard actual src sm = ((),sb) /\
  eval_operand src s = SOME sw /\ eval_operand offset s = SOME ow /\
  abi_decoder_operand_live sa.cs_next_var src /\
  op_prov G src = NONE /\ op_prov G offset = NONE /\
  op_taint tn src = {} /\ op_taint tn offset = {} /\
  ~ctx_has_dalloca ctx /\ fn_has_code sa sb fn /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ (^owned_decoder_state) sa s G tn /\
  not_fresh_at sa input /\ local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  (?t Gf tnf. !D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) \/
  (?u Gf tnf.
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK u,Gf,tnf)) /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (^owned_decoder_state) sb u Gf tnf /\
    eval_operand actual u = SOME (sw+ow) /\ w2n sw <= w2n (sw+ow) /\
    op_prov Gf actual = NONE /\ op_taint tnf actual = {} /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x)))
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all (BETA_RULE abi_decode_member_actual_joint_observed) >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac)
  >- (disj1_tac >> qexistsl_tac [`t`, `Gf`, `tnf`] >> asm_rewrite_tac[]) >>
  disj2_tac >> qexistsl_tac [`u`, `Gf`, `tnf`] >> asm_rewrite_tac[]
QED

(* Destination selection is pointer arithmetic, not a scalar certificate. *)
Theorem abi_decode_member_destination_joint_observed[local]:
  emit_op ADD [Var dst;pos] sa = (Var out,sb) /\
  ptr_covers G tn dst s cap /\ lookup_var dst s = SOME b /\
  eval_operand pos s = SOME (n2w q) /\
  op_taint tn (Var dst) = {} /\ op_taint tn pos = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ q+k <= cap /\ w2n b+cap < dimword(:256) /\
  fn_has_code sa sb fn /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ lo <= s.vs_alloca_next ==>
  ?t Gf tnf.
    (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK t)) /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK t,Gf,tnf)) /\
    ptr_covers Gf tnf out t k /\ lookup_var out t = SOME (b+n2w q) /\
    FLOOKUP Gf out = FLOOKUP G dst /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
    state_frame t = state_frame (s with vs_inst_idx := t.vs_inst_idx) /\
    tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
    tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  drule_all (abi_decode_ptr_output_address |> Q.INST [`D` |-> `ARB`, `PG` |-> `PG`]) >>
  disch_then (qspecl_then [`fn`, `PG`] mp_tac) >>
  simp_tac (srw_ss()) [LET_THM] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `ptr_covers Gf tnf out u k` >>
  qabbrev_tac `t = u with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `FLOOKUP Gf out = FLOOKUP G dst` by
    (qpat_x_assum `ptr_covers G tn dst s cap` mp_tac >>
     simp[bodyPtrDefsTheory.ptr_covers_def] >> strip_tac >>
     simp[Abbr `Gf`, ptrDisciplineTheory.step_prov_def,
          ptrDisciplineTheory.set_prov_def, ptrDisciplineTheory.out_prov_def,
          ptrDisciplineTheory.first_prov_def, ptrDisciplineTheory.op_prov_def,
          mk_inst_def, FLOOKUP_UPDATE]) >>
  `!D. inst_seq_ptr D 0 ctx fn PG G tn (emitted_insts sa sb) s Gf tnf` by
    (gen_tac >>
     drule_all (abi_decode_ptr_output_address |> Q.INST [`D` |-> `D`, `PG` |-> `PG`]) >>
     disch_then (qspecl_then [`fn`, `PG`, `D`] mp_tac) >>
     simp[LET_THM, Abbr `Gf`, Abbr `tnf`, Abbr `u`]) >>
  `!D. inst_seq_ptr D lo ctx fn PG G tn (emitted_insts sa sb) s Gf tnf` by
    (gen_tac >> irule inst_seq_ptr_zero_to_lo >>
     simp[] >> qexists_tac `D` >> simp[]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  `inst_extends sa sb` by metis_tac[inst_extends_emit_op] >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_facts >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> GAS) (emitted_insts sa sb)` by
    simp[mk_inst_def, is_terminator_def] >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (simp[run_inst_seq_mem_ok_def, instMemFrontierTheory.below_frontier_no_ranges,
          mk_inst_def] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
  `(ctx_has_dalloca ctx ==> !pre i post u.
     emitted_insts sa sb = pre ++ i::post /\
     run_inst_seq pre s = OK u ==> unitTransformDefs$dalloca_no_wrap i u)` by
    (rpt strip_tac >> irule memSafeRunTheory.dalloca_no_wrap_non_dalloca >>
     `MEM i (emitted_insts sa sb)` by
       (qpat_assum `emitted_insts sa sb = pre ++ i::post`
          (fn th => pure_rewrite_tac[th]) >> simp[MEM_APPEND]) >>
     gvs[mk_inst_def]) >>
  qexistsl_tac [`t`, `Gf`, `tnf`] >>
  conj_tac >-
    (rpt strip_tac >> irule member_prefix_normal_observed >> simp[] >>
     qexistsl_tac [`sa`, `sb`, `u`] >> simp[Abbr `t`] >>
     qpat_assum `run_inst_seq _ _ = OK _` mp_tac >>
     simp[Abbr `u`, update_var_def, venom_state_component_equality]) >>
  reverse conj_tac >-
    (drule emit_op_facts >> strip_tac >>
     simp[Abbr `t`, Abbr `u`, update_var_def]) >>
  gen_tac >>
  qpat_x_assum `inst_seq_ptr ARB _ _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `!D. inst_seq_ptr D 0 _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `!D. inst_seq_ptr D lo _ _ _ _ _ _ _ _ _`
    (qspec_then `D` assume_tac) >>
  drule_all emitted_origin_ptr_path >>
  disch_then (qspec_then `explicit` mp_tac) >>
  simp[Abbr `t`, Abbr `u`]
QED

Theorem abi_decode_member_destination_owned_observed[local]:
  emit_op ADD [Var dst;pos] sa = (Var out,sb) /\
  ptr_covers G tn dst s cap /\ lookup_var dst s = SOME b /\
  eval_operand pos s = SOME (n2w q) /\
  op_taint tn (Var dst) = {} /\ op_taint tn pos = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ q+k <= cap /\ w2n b+cap < dimword(:256) /\
  fn_has_code sa sb fn /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ (^owned_decoder_state) sa s G tn /\
  not_fresh_at sa input /\ local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ?t Gf tnf.
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK t,Gf,tnf)) /\
    ptr_covers Gf tnf out t k /\ lookup_var out t = SOME (b+n2w q) /\
    FLOOKUP Gf out = FLOOKUP G dst /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (^owned_decoder_state) sb t Gf tnf /\
    (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK t)) /\
    tnf.t_mem = tn.t_mem /\ t.vs_allocas = s.vs_allocas /\
    t.vs_memory = s.vs_memory /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x))
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `lo <= s.vs_alloca_next /\ alloca_history fn s` by fs[] >>
  drule_all abi_decode_member_destination_joint_observed >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  drule emit_op_facts >> strip_tac >>
  `sa.cs_next_id <= sb.cs_next_id` by
    (drule emitted_insts_emit_op >> simp[]) >>
  `isPREFIX sa.cs_current_insts sb.cs_current_insts` by
    metis_tac[IS_PREFIX_APPEND] >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by
    (drule emitted_insts_emit_op >> simp[mk_inst_def]) >>
  `alloca_history fn t` by
    (irule bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_no_alloca_endpoint_history_lower >> metis_tac[]) >>
  `(^owned_decoder_state) sb t Gf tnf` by
    (irule bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_owned_scalar_frame_with_history_lower >>
     conj_tac >- asm_rewrite_tac[] >>
     qexistsl_tac [`G`, `s`, `sa`, `tn`] >> asm_rewrite_tac[] >>
     simp[] >> metis_tac[]) >>
  pop_assum (assume_tac o BETA_RULE) >>
  qexistsl_tac [`t`, `Gf`, `tnf`] >> asm_rewrite_tac[]
QED

Theorem abi_decode_member_destination_owned:
  emit_op ADD [Var dst;pos] sa = (Var out,sb) /\
  ptr_covers G tn dst s cap /\ lookup_var dst s = SOME b /\
  eval_operand pos s = SOME (n2w q) /\
  op_taint tn (Var dst) = {} /\ op_taint tn pos = {} /\
  ~ctx_has_dalloca ctx /\ q+k <= cap /\ w2n b+cap < dimword(:256) /\
  fn_has_code sa sb fn /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ (^owned_decoder_state) sa s G tn /\
  not_fresh_at sa input /\ local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ?t Gf tnf.
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK t,Gf,tnf)) /\
    ptr_covers Gf tnf out t k /\ lookup_var out t = SOME (b+n2w q) /\
    FLOOKUP Gf out = FLOOKUP G dst /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (^owned_decoder_state) sb t Gf tnf /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
      op_taint tnf (Var x) = op_taint tn (Var x))
Proof
  BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all (BETA_RULE abi_decode_member_destination_owned_observed) >>
  disch_then (qspecl_then [`explicit`, `PG`] strip_assume_tac) >>
  qexistsl_tac [`t`, `Gf`, `tnf`] >> asm_rewrite_tac[]
QED

(* Alpha-identical entry quotations from the shared interface. *)
val guarded_decoder_pre = ``\start finish dst src opc base_op hi d write_start size s G tn.
  opc = MLOAD /\ fn_has_code start finish fn /\ fn_inst_ids_distinct fn /\
  local_ptrs_reserved ce start /\ (?H. V H) /\
  w2n input_word+LENGTH input_bytes < dimword (:256) /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at origin x) /\
  ~s.vs_halted /\ s.vs_current_bb = start.cs_current_bb /\
  s.vs_inst_idx = LENGTH start.cs_current_insts /\
  eval_operand dst s = SOME (n2w d) /\
  (?p. dst = Var p /\ ptr_covers G tn p s (write_start-d+size) /\
       FLOOKUP G p = SOME (output_base,output_cap)) /\
  base_op = Lit 0w /\
  (?src_var hi_var off h ib isz.
     src = Var src_var /\ hi = Var hi_var /\
     ~retpc_var fn src_var /\ ~retpc_var fn hi_var /\
     eval_operand src s = SOME (n2w off) /\ eval_operand hi s = SOME (n2w h) /\
     FLOOKUP G input = SOME (ib,isz) /\ FLOOKUP G src_var = SOME (ib,isz) /\
     0 < isz /\ ib+isz < 2 ** 254 /\ ib <= off /\ off <= ib+isz /\ ib <= h /\ h <= ib+isz /\
     w2n input_word <= off /\ off < dimword (:256) /\
     w2n input_word <= h /\ h <= w2n input_word+LENGTH input_bytes) /\
  abi_decode_end_operand G tn src hi /\
  op_taint tn dst = {} /\ op_taint tn src = {} /\
  abi_decoder_operand_live start.cs_next_var dst /\
  abi_decoder_operand_live start.cs_next_var src /\
  abi_decoder_operand_live start.cs_next_var hi /\
  abi_decoder_operand_live start.cs_next_var (Var input) /\
  output_base <= d /\ d <= write_start /\ write_start+size <= output_base+output_cap /\
  (w2n input_word+LENGTH input_bytes <= write_start \/
    write_start+size <= w2n input_word) /\
  EVERY (\(aid,p,b,k,bytes). aid < start.cs_next_id /\
    (b+k <= write_start \/ write_start+size <= b)) live /\
  EVERY (\(a,bytes). a+LENGTH bytes <= write_start \/ write_start+size <= a) protected /\
  (^owned_decoder_state) start s G tn /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ALL_DISTINCT (fn_labels fn) /\ retpc_shape_ok fn /\
  (!bb. MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb ==>
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb)``;

val guarded_to_buf_entry = ``\dst src opc base_op hi info env sf ty tv live protected start finish s G tn d.
    abi_decoder_coherent ce env sf ty tv /\
    info = type_to_abi_dec_info sf ce ty /\
    (?off h. eval_operand src s = SOME (n2w off) /\
       eval_operand hi s = SOME (n2w h) /\ off < dimword (:256) /\
       h <= w2n input_word+LENGTH input_bytes /\
       ((?clamp. info = DecPrimWord clamp) ==>
         off + abi_member_head_size (vyper_to_abi_type env ty) <= h)) /\
    compile_abi_decode_to_buf dst src opc base_op hi info start = ((),finish) /\
    (^guarded_decoder_pre) start finish dst src opc base_op hi d d
      (type_memory_size tv) s G tn``;

val bounded_member_entry = ``\dst src opc base_op hi elems ao vo env sf pretys pretvs tys tvs live protected start finish s G tn d.
    LIST_REL (abi_decoder_coherent ce env sf) (pretys++tys) (pretvs++tvs) /\
    LENGTH pretys = LENGTH pretvs /\
    elems = abi_decoder_member_infos sf ce tys /\
    ao = SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) pretys) /\
    vo = SUM (MAP (type_memory_bytes ce) pretys) /\
    hi <> Lit 0w /\
    (?off h. eval_operand src s = SOME (n2w off) /\
      eval_operand hi s = SOME (n2w h) /\
      off+ao+SUM (MAP (abi_embedded_static_size ce.ce_struct_fields) tys) <= h /\
      h <= w2n input_word+LENGTH input_bytes) /\
    compile_abi_decode_complex_elems dst src opc base_op hi elems ao vo start =
      ((),finish) /\
    eval_operand dst s = SOME (n2w d) /\
    (^guarded_decoder_pre) start finish dst src opc base_op hi d (d+vo)
      (SUM (MAP (type_memory_bytes ce) tys)) s G tn``;

fun member_alloca_bound state =
  strip_tac >> irule owned_decoder_allocas_below_fmp >>
  qexistsl [`V`,`ce`,`ctx`,`cx`,`es`,`fn`] >> simp[] >>
  rpt strip_tac >>
  qpat_assum `!H. V H ==> stmt_state_rel H _ _ _ _ _ ^state /\ _`
    (drule_then (ACCEPT_TAC o CONJUNCT1));

(* Compose the selected zero-cost outcomes at an emitted cut. *)
Theorem member_prefix_observed_then[local]:
  !sa sb sc u.
  cs_extends sa sb ==> cs_extends sb sc ==>
  (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK u)) ==>
  (!obs. fn_has_code sb sc obs ==> gas_path ctx obs u 0 r) ==>
  !obs. fn_has_code sa sc obs ==> gas_path ctx obs s 0 r
Proof
  rpt strip_tac >>
  drule_all fragExecTheory.fn_has_code_split >> strip_tac >>
  irule (gas_path_then |> Q.INST [`n` |-> `0`, `m` |-> `0`] |> SRULE []) >>
  qexists_tac `u` >> simp[]
QED


Theorem abi_decode_absolute_member_select[local]:
  compile_getelemptr_abi (Var parent) dyn ao MLOAD (Lit 0w) (Var endpoint)
    start = (elem_src,select_end) /\
  fn_has_code start select_end fn /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = start.cs_current_bb /\ s.vs_inst_idx = LENGTH start.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w off) (h-off) /\
  abi_decode_end_operand G tn (Var parent) (Var endpoint) /\
  FLOOKUP G parent = SOME (ib,isz) /\ 0 < isz /\ ib+isz < 2 ** 254 /\
  lookup_var endpoint s = SOME (n2w h) /\ h < dimword (:256) /\
  off+ao <= h /\ (dyn ==> off+ao+32 <= h) /\ h <= s.vs_alloca_next /\
  abi_decoder_operand_live start.cs_next_var (Var parent) /\
  abi_decoder_operand_live start.cs_next_var (Var endpoint) /\
  ~retpc_var fn parent /\ ~retpc_var fn endpoint /\
  ALL_DISTINCT (fn_labels fn) /\ retpc_shape_ok fn ==>
  ((?r Gr tnr. (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
       (s,G,tn) [] (Abort Revert_abort r,Gr,tnr)) /\
      (!obs. fn_has_code start select_end obs ==>
        gas_path ctx obs s 0 (Abort Revert_abort r))) \/
   (?u Gu tnu x q. elem_src = Var x /\
      (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,Gu,tnu)) /\
      (!obs. fn_has_code start select_end obs ==> gas_path ctx obs s 0 (OK u)) /\
      u = (s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH select_end.cs_current_insts|>) /\
      tnu.t_mem = tn.t_mem /\ tnu.t_stor = tn.t_stor /\
      tnu.t_trans = tn.t_trans /\ tnu.t_imm = tn.t_imm /\
      lookup_var x u = SOME (n2w q) /\ off <= q /\ q <= h /\
      (~dyn ==> q = off+ao) /\ FLOOKUP Gu x = SOME (ib,isz) /\ op_taint tnu elem_src = {} /\
      (!y. not_fresh_at start y ==> lookup_var y u = lookup_var y s /\
        FLOOKUP Gu y = FLOOKUP G y /\ op_taint tnu (Var y) = op_taint tn (Var y))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand (Var parent) s = SOME (n2w off) /\
   eval_operand (Var endpoint) s = SOME (n2w h)` by
    fs[abi_decode_ptr_window_def, eval_operand_def] >>
  `off+ao < dimword (:256)` by decide_tac >>
  `(Var endpoint : operand) <> Lit 0w` by simp[] >>
  drule_all abi_decode_member_pointer_run >> strip_tac >>
  drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
             i.inst_opcode <> GAS) (emitted_insts start select_end)` by
    (`abi_decode_source_opcode MLOAD` by simp[abi_decode_source_opcode_def] >>
     drule_all abi_decoder_member_pointer_code >> strip_tac >>
     rule_assum_tac (BETA_RULE o REWRITE_RULE [EVERY_MEM]) >>
     REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> rpt gen_tac >> disch_tac >>
     qpat_assum `!e. MEM e _ ==> _ /\ _` (drule_then strip_assume_tac) >>
     asm_rewrite_tac[] >>
     qpat_assum `!e. MEM e _ ==> abi_decoder_reentry_opcode e.inst_opcode`
       (drule_then assume_tac) >>
     strip_tac >> fs[abi_decoder_reentry_opcode_def]) >>
  `not_fresh_at start parent /\ not_fresh_at start endpoint` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  Cases_on `dyn /\ h < off + w2n (mload (off+ao) s)`
  >- (disj1_tac >> fs[] >>
      `ib <= off /\ h <= ib+isz` by
        (qpat_assum `abi_decode_ptr_window G tn s parent _ _`
           (strip_assume_tac o REWRITE_RULE [abi_decode_ptr_window_def, ptr_covers_def]) >>
         gvs[w2n_n2w, LESS_MOD] >> decide_tac) >>
      `ib+(off-ib) = off /\ ib+(h-ib) = h /\ h-ib-(off-ib) = h-off` by decide_tac >>
      `ib+isz < dimword (:256)` by
        (simp[dimword_def, venomLayoutTheory.dimindex_256] >> decide_tac) >>
      `h < off + w2n (mload (off+ao) s) /\ off+ao+32 <= h` by
        fs[AC ADD_COMM ADD_ASSOC] >>
      mp_tac (Q.INST [`p` |-> `off-ib`, `h` |-> `h-ib`, `b` |-> `ib`, `cap` |-> `isz`,
        `off` |-> `ao`, `hi` |-> `endpoint`, `sa` |-> `start`, `sb` |-> `select_end`,
        `func` |-> `fn`, `out` |-> `elem_src`] (SPEC_ALL malformed_dynamic_member_offset_cut)) >>
      impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
      disch_then (qx_choosel_then [`stop`,`Gs`,`ts`,`post`,`Gr`,`tr`] strip_assume_tac) >>
      qexistsl_tac [`post`,`Gr`,`tr`] >> asm_rewrite_tac[] >>
      `select_end.cs_current_insts = start.cs_current_insts ++ emitted_insts start select_end` by
        fs[inst_extends_def] >>
      `gas_origin_ptr_path (ARB,lo,explicit,ctx,fn,PG)
         (s,G,tn) [] (Abort Revert_abort post,Gr,tr)` by simp[] >>
      `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
                 ~is_terminator i.inst_opcode) (emitted_insts start select_end)` by
        fs[EVERY_CONJ] >>
      rpt strip_tac >> irule abi_decode_revert_observed >> asm_rewrite_tac[] >>
      qexistsl_tac [`ARB`,`G`,`Gr`,`PG`,`emitted_insts start select_end`,
        `explicit`,`fn`,`lo`,`start`,`select_end`,`u`,`tn`,`tr`] >> simp[]) >>
  disj2_tac >>
  qpat_x_assum `_ ==> ?u. run_inst_seq _ _ = OK u /\ _` mp_tac >>
  impl_tac >- (Cases_on `dyn` >> fs[]) >>
  disch_then (qx_choose_then `raw` strip_assume_tac) >>
  `(dyn ==> off+ao+32 <= h /\ off+ao+32 <= s.vs_alloca_next)` by
    (strip_tac >> res_tac >> decide_tac) >>
  drule_all (SIMP_RULE bool_ss [ADD_CLAUSES]
     (Q.INST [`B` |-> `0`] allocated_member_source_origin)) >>
  disch_then (qspec_then `PG` (qx_choosel_then [`x`,`Gu`,`tnu`] strip_assume_tac)) >>
  qexistsl_tac [`raw with vs_inst_idx := LENGTH select_end.cs_current_insts`,
    `Gu`,`tnu`,`x`,`off + if dyn then w2n (mload (off+ao) s) else ao`] >>
  simp[] >>
  conj_tac >-
    (rpt strip_tac >> irule member_prefix_normal_observed >> simp[] >>
     qexistsl_tac [`start`,`select_end`,`raw`] >> simp[]) >>
  conj_tac >-
    (qpat_assum `raw = s with vs_vars := _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  fs[eval_operand_def, lookup_var_def] >> Cases_on `dyn` >> simp[] >> decide_tac
QED

Theorem abi_decode_member_pointer_not_retpc[local]:
  compile_getelemptr_abi src dyn ao MLOAD (Lit 0w) (Var endpoint)
    sa = (Var child,sb) /\
  fn_has_code sa sb fn /\ retpc_shape_ok fn ==>
  ~retpc_var fn child
Proof
  strip_tac >>
  `?ss mid ops. emit_op ADD ops ss = (Var child,mid) /\
     isPREFIX mid.cs_current_insts sb.cs_current_insts` by
    (qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
     Cases_on `dyn` >>
     simp[compile_getelemptr_abi_def, compile_abi_dec_addr_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]
     >- (rename1 `emit_op ADD [src;offset_val] c2 = (Var child,mid)` >>
         drule abi_decode_ptr_bound_fragment >> strip_tac >>
         qexistsl_tac [`c2`,`mid`,`[src;offset_val]`] >>
         fs[inst_extends_def, IS_PREFIX_APPEND]) >>
     qexistsl_tac [`sa`,`cs'`,`[src;Lit (n2w ao)]`] >> simp[]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  qabbrev_tac `add_inst = mk_inst ss.cs_next_id ADD ops [child]` >>
  `MEM add_inst sb.cs_current_insts` by
    (irule IS_PREFIX_MEM >> qexists_tac `mid.cs_current_insts` >>
     fs[Abbr `add_inst`]) >>
  `MEM add_inst (fn_insts fn)` by
    (irule fn_has_code_current_member >> qexistsl_tac [`sa`,`sb`] >> simp[]) >>
  strip_tac >>
  qpat_assum `retpc_shape_ok fn`
    (mp_tac o Q.SPECL [`add_inst`,`child`] o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
  simp[Abbr `add_inst`, mk_inst_def]
QED

Theorem abi_decode_member_select_joint_observed[local]:
  !finish.
  (^bounded_member_entry) dst src opc base_op hi elems ao vo env sf
    pretys pretvs (ty::tys) (tv::tvs) live protected start finish s G tn d /\
  compile_getelemptr_abi src
    (dec_info_needs_offset (type_to_abi_dec_info sf ce ty)) ao opc base_op hi
    start = (elem_src,select_end) /\ fn_has_code start select_end fn ==>
  ((?rstate Gr tnr. (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (Abort Revert_abort rstate,Gr,tnr)) /\
      (!obs. fn_has_code start select_end obs ==>
        gas_path ctx obs s 0 (Abort Revert_abort rstate))) \/
   (?u Gu tnu x q h ib isz.
      (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,Gu,tnu)) /\
      (!obs. fn_has_code start select_end obs ==> gas_path ctx obs s 0 (OK u)) /\
      tnu.t_mem = tn.t_mem /\ u.vs_allocas = s.vs_allocas /\
      u.vs_memory = s.vs_memory /\
      ~u.vs_halted /\ u.vs_current_bb = select_end.cs_current_bb /\
      u.vs_inst_idx = LENGTH select_end.cs_current_insts /\
      (^owned_decoder_state) select_end u Gu tnu /\
      eval_operand elem_src u = SOME (n2w q) /\ q < dimword(:256) /\
      eval_operand hi u = SOME (n2w h) /\ h <= w2n input_word+LENGTH input_bytes /\
      elem_src = Var x /\ ~retpc_var fn x /\
      FLOOKUP Gu x = SOME (ib,isz) /\ FLOOKUP Gu input = SOME (ib,isz) /\
      0 < isz /\ ib+isz < 2 ** 254 /\ ib <= q /\ q <= ib+isz /\ ib <= h /\ h <= ib+isz /\
      w2n input_word <= q /\ w2n input_word <= h /\
      abi_decode_end_operand Gu tnu elem_src hi /\ op_taint tnu elem_src = {} /\
      ((?clamp. type_to_abi_dec_info sf ce ty = DecPrimWord clamp) ==>
        q + abi_member_head_size (vyper_to_abi_type env ty) <= h) /\
      (!x. not_fresh_at start x ==>
        lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
        op_taint tnu (Var x) = op_taint tn (Var x))))
Proof
  gen_tac >> BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?src_var hi_var off h ib isz. _`
    (qx_choosel_then [`parent`,`endpoint`,`p`,`h`,`ib`,`isz`] strip_assume_tac) >>
  qpat_x_assum `?off h. _ /\ _ /\ off+ao+_ <= h /\ _`
    (qx_choosel_then [`off`,`upper`] strip_assume_tac) >>
  qpat_x_assum `src = Var parent` SUBST_ALL_TAC >>
  qpat_x_assum `hi = Var endpoint` SUBST_ALL_TAC >>
  qpat_x_assum `base_op = Lit 0w` SUBST_ALL_TAC >>
  qpat_x_assum `opc = MLOAD` SUBST_ALL_TAC >>
  `h < dimword (:256) /\ upper < dimword (:256)` by decide_tac >>
  `p = off /\ upper = h` by
    (fs[eval_operand_def, w2n_n2w, LESS_MOD] >> decide_tac) >>
  qpat_x_assum `p = off` SUBST_ALL_TAC >>
  qpat_x_assum `upper = h` SUBST_ALL_TAC >>
  `allocas_from lo s` by
    (qpat_x_assum `?H. V H` strip_assume_tac >>
     qpat_x_assum `!H. V H ==> _` drule >>
     simp[ghost_inv_at_def] >> metis_tac[]) >>
  `not_fresh_at start input /\ not_fresh_at start endpoint` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  `(!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at start x)` by
    (gvs[not_fresh_at_def] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
  `abi_decoder_coherent ce env sf ty tv` by
    (qpat_x_assum `LIST_REL _ _ _` mp_tac >> simp[LIST_REL_APPEND_EQ]) >>
  `off+ao+abi_embedded_static_size ce.ce_struct_fields ty <= h` by
    (qpat_x_assum `off+ao+_ <= h` mp_tac >> simp[MAP,SUM]) >>
  `dec_info_needs_offset (type_to_abi_dec_info sf ce ty) ==> off+ao+32 <= h` by
    (drule abi_decoder_coherent_header >>
     drule abiDecoderDynamicTheory.abi_decoder_coherent_dynamic >>
     simp[abiDecoderOffsetTheory.abi_decoder_needs_offset_iff,
       abi_decoder_header_def, abiDecodeRangesTheory.abi_member_head_size_def] >>
     rpt strip_tac >> fs[]) >>
  `h <= s.vs_alloca_next /\ off+ao <= h` by
    (conj_tac >-
      (irule LESS_EQ_TRANS >> qexists_tac `w2n input_word+LENGTH input_bytes` >> simp[]) >>
     irule LESS_EQ_TRANS >> qexists_tac `off+ao+abi_embedded_static_size ce.ce_struct_fields ty` >>
     simp[]) >>
  `lookup_var endpoint s = SOME (n2w h)` by fs[eval_operand_def] >>
  `abi_decode_ptr_window G tn s parent (n2w off) (h-off)` by
    (qpat_assum `abi_decode_ptr_window G tn s input _ _`
      (mp_tac o cj 3 o REWRITE_RULE [abi_decode_ptr_window_def]) >>
     fs[abi_decode_ptr_window_def, eval_operand_def] >>
     simp[ptr_covers_def, w2n_n2w, LESS_MOD] >>
     rpt strip_tac >> rpt conj_tac >> FIRST [decide_tac, first_x_assum irule >> decide_tac]) >>
  drule_all abi_decode_absolute_member_select >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac)
  >- (disj1_tac >> qexistsl_tac [`r`,`Gr`,`tnr`] >> asm_rewrite_tac[]) >>
  drule abi_decode_member_pointer_prefix_shape >> strip_tac >>
  drule abi_decoder_member_pointer_counters >> strip_tac >>
  drule (SRULE [abi_decode_source_opcode_def] (Q.INST [`opc` |-> `MLOAD`]
    abiDecoderReservationTheory.abi_decode_member_pointer_allocation_shape)) >> strip_tac >>
  `~u.vs_halted /\ u.vs_current_bb = select_end.cs_current_bb /\
   u.vs_inst_idx = LENGTH select_end.cs_current_insts /\
   u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
   state_frame u = state_frame (s with vs_inst_idx := u.vs_inst_idx)` by
    (qpat_assum `u = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp[state_frame_def]) >>
  `alloca_history fn u` by
    (irule bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_no_alloca_endpoint_history_lower >>
     qexistsl_tac [`s`,`start`,`select_end`] >> simp[] >>
     conj_tac
     >- (REWRITE_TAC [EVERY_MEM] >> BETA_TAC >> rpt strip_tac >>
         qpat_assum `EVERY (\i. _ /\ _ /\ ~is_alloca_op _) _`
           (drule_then strip_assume_tac o BETA_RULE o REWRITE_RULE [EVERY_MEM]) >>
         qpat_x_assum `~is_alloca_op _` mp_tac >> asm_rewrite_tac[is_alloca_op_def]) >>
     fs[inst_extends_def, IS_PREFIX_APPEND] >> metis_tac[]) >>
  `start.cs_next_var <= select_end.cs_next_var` by
    (qpat_assum `select_end.cs_next_var = _` SUBST1_TAC >> simp[]) >>
  qpat_x_assum `select_end.cs_next_var = _` kall_tac >>
  `(^owned_decoder_state) select_end u Gu tnu` by
    (BETA_TAC >>
     irule (BETA_RULE bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_owned_scalar_frame_with_history_lower) >>
     qpat_x_assum `u = _` kall_tac >> asm_rewrite_tac[] >>
     qexistsl_tac [`G`,`s`,`start`,`tn`] >>
     asm_rewrite_tac[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `elem_src = Var x` SUBST_ALL_TAC >>
  `~retpc_var fn x` by (drule_all abi_decode_member_pointer_not_retpc >> simp[]) >>
  `eval_operand (Var endpoint) u = SOME (n2w h) /\
   FLOOKUP Gu input = SOME (ib,isz) /\
   abi_decode_end_operand Gu tnu (Var x) (Var endpoint)` by
    (fs[abi_decode_end_operand_def, ptrDisciplineTheory.op_prov_def, eval_operand_def] >> metis_tac[]) >>
  `q < dimword (:256) /\ ib <= q /\ q <= ib+isz /\ w2n input_word <= q` by
    (qpat_assum `off <= q` mp_tac >> qpat_assum `q <= h` mp_tac >>
     qpat_assum `h < dimword (:256)` mp_tac >> qpat_assum `ib <= off` mp_tac >>
     qpat_assum `h <= ib+isz` mp_tac >> qpat_assum `w2n input_word <= off` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
  `(?clamp. type_to_abi_dec_info sf ce ty = DecPrimWord clamp) ==>
   q+abi_member_head_size (vyper_to_abi_type env ty) <= h` by
    (strip_tac >>
     `~dec_info_needs_offset (type_to_abi_dec_info sf ce ty)` by
       simp[dec_info_needs_offset_def] >>
     `abi_embedded_static_size ce.ce_struct_fields ty =
       abi_member_head_size (vyper_to_abi_type env ty)` by
       metis_tac[abi_decoder_coherent_header, abi_decoder_header_def] >>
     qpat_assum `~dec_info_needs_offset _ ==> q = _` (drule_then SUBST1_TAC) >>
     qpat_assum `abi_embedded_static_size _ _ = abi_member_head_size _`
       (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  qpat_assum `(^owned_decoder_state) select_end u Gu tnu`
    (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  qpat_x_assum `u = _` kall_tac >>
  disj2_tac >> qexistsl_tac [`u`,`Gu`,`tnu`,`x`,`q`,`h`,`ib`,`isz`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[eval_operand_def]]
QED

Theorem abi_decode_member_prefix_joint_observed_slice:
  !finish. (^bounded_member_entry) dst src opc base_op hi elems ao vo env sf
    pretys pretvs (ty::tys) (tv::tvs) live protected start finish s G tn d ==>
  ?elem_src elem_dst select_end head_start tail_start.
    compile_getelemptr_abi src
      (dec_info_needs_offset (type_to_abi_dec_info sf ce ty)) ao opc base_op hi
      start = (elem_src,select_end) /\
    emit_op ADD [dst;Lit (n2w vo)] select_end = (elem_dst,head_start) /\
    compile_abi_decode_to_buf elem_dst elem_src opc base_op hi
      (type_to_abi_dec_info sf ce ty) head_start = ((),tail_start) /\
    compile_abi_decode_complex_elems dst src opc base_op hi
      (abi_decoder_member_infos sf ce tys)
      (ao+abi_embedded_static_size ce.ce_struct_fields ty)
      (vo+type_memory_bytes ce ty) tail_start = ((),finish) /\
    ((?rstate Gr tnr.
        (!D. gas_origin_ptr_path
          (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort rstate,Gr,tnr)) /\
        (!obs. fn_has_code start finish obs ==>
          gas_path ctx obs s 0 (Abort Revert_abort rstate)) /\
        (!obs. fn_has_code start select_end obs ==>
          gas_path ctx obs s 0 (Abort Revert_abort rstate))) \/
     (?u Gu tnu.
       (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
         (s,G,tn) [] (OK u,Gu,tnu)) /\
       (!obs. fn_has_code start head_start obs ==> gas_path ctx obs s 0 (OK u)) /\
       (!i. i < lo ==> mem_bytes_at i 1 u.vs_memory =
          mem_bytes_at i 1 s.vs_memory /\
          (i IN tnu.t_mem ==> i IN tn.t_mem)) /\
       tnu.t_mem = tn.t_mem /\ u.vs_allocas = s.vs_allocas /\
       (^guarded_to_buf_entry) elem_dst elem_src opc base_op hi
         (type_to_abi_dec_info sf ce ty) env sf ty tv live protected
         head_start tail_start u Gu tnu (d+vo) /\
       start.cs_next_var <= head_start.cs_next_var /\
       (!x. not_fresh_at start x ==>
         lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
         op_taint tnu (Var x) = op_taint tn (Var x)) /\
       (!t Gt tnt.
         (!H. V H ==> gas_origin_ptr_path (DF H,lo,explicit,ctx,fn,PG)
           (u,Gu,tnu) [] (OK t,Gt,tnt)) /\
         ~t.vs_halted /\ t.vs_current_bb = tail_start.cs_current_bb /\
         t.vs_inst_idx = LENGTH tail_start.cs_current_insts /\
         (^owned_decoder_state) tail_start t Gt tnt /\
         (!x. not_fresh_at head_start x ==>
           lookup_var x t = lookup_var x u /\ FLOOKUP Gt x = FLOOKUP Gu x /\
           op_taint tnt (Var x) = op_taint tnu (Var x)) ==>
         (^bounded_member_entry) dst src opc base_op hi
           (abi_decoder_member_infos sf ce tys)
           (ao+abi_embedded_static_size ce.ce_struct_fields ty)
           (vo+type_memory_bytes ce ty) env sf (pretys++[ty]) (pretvs++[tv])
           tys tvs live protected tail_start finish t Gt tnt d /\
         (!x. not_fresh_at start x ==>
           lookup_var x t = lookup_var x s /\ FLOOKUP Gt x = FLOOKUP G x /\
           op_taint tnt (Var x) = op_taint tn (Var x)))))
Proof
  gen_tac >> BETA_TAC >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `(^bounded_member_entry) dst src opc base_op hi elems ao vo env sf
    pretys pretvs (ty::tys) (tv::tvs) live protected start finish' s G tn d` by
    (BETA_TAC >> asm_rewrite_tac[]) >>
  qpat_x_assum `elems = _` SUBST_ALL_TAC >>
  qpat_assum `compile_abi_decode_complex_elems _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss [abi_decoder_member_infos_def, MAP] >>
  rewrite_tac [Once compile_abi_decode_to_buf_def] >>
  simp_tac bool_ss [comp_bind_def, comp_ignore_bind_def, LET_THM] >>
  pairarg_tac >> first_assum (fn th => CONV_TAC (LAND_CONV (REWRITE_CONV [th]))) >>
  simp_tac std_ss [] >>
  pairarg_tac >> first_assum (fn th => CONV_TAC (LAND_CONV (REWRITE_CONV [th]))) >>
  simp_tac std_ss [] >>
  pairarg_tac >> first_assum (fn th => CONV_TAC (LAND_CONV (REWRITE_CONV [th]))) >>
  simp_tac std_ss [] >>
  strip_tac >>
  rename1 `compile_getelemptr_abi _ _ _ _ _ _ _ = (elem_src,select_end)` >>
  rename1 `emit_op ADD _ select_end = (elem_dst,head_start)` >>
  rename1 `compile_abi_decode_to_buf elem_dst elem_src _ _ _ _ head_start = (head_result,tail_start)` >>
  Cases_on `head_result` >>
  qexistsl_tac [`elem_src`,`elem_dst`,`select_end`,`head_start`,`tail_start`] >>
  (conj_tac >- asm_rewrite_tac[]) >>
  (conj_tac >- asm_rewrite_tac[]) >>
  (conj_tac >- asm_rewrite_tac[]) >>
  (conj_tac >- asm_rewrite_tac[abi_decoder_member_infos_def]) >>
  `cs_extends start select_end` by
    (qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[externalEntryShapeTheory.compile_getelemptr_abi_labels, pairTheory.SND]) >>
  `cs_extends select_end head_start` by
    (qpat_x_assum `emit_op ADD _ select_end = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[exprSimAccountsTheory.emit_op_extends_next_var]) >>
  `cs_extends head_start tail_start /\ cs_extends tail_start finish'` by
    (qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ head_start = _` mp_tac >>
     qpat_x_assum `compile_abi_decode_complex_elems _ _ _ _ _ _ _ _ tail_start = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[externalEntryShapeTheory.compile_abi_decode_labels, pairTheory.SND]) >>
  `fn_has_code start select_end fn /\ fn_has_code select_end head_start fn /\
   fn_has_code head_start tail_start fn` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`fn_has_code start finish' fn`, `cs_extends start select_end`,
        `cs_extends select_end head_start`, `cs_extends head_start tail_start`,
        `cs_extends tail_start finish'`] >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[fragExecTheory.fn_has_code_split, cs_extends_trans]) >>
  qpat_x_assum `(^bounded_member_entry) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  disch_then (fn th => assume_tac th >> mp_tac th) >>
  disch_then (mp_then (Pos hd) mp_tac abi_decode_member_select_joint_observed) >>
  disch_then (qspecl_then [`select_end`,`explicit`,`elem_src`,`PG`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then strip_assume_tac
  >- (disj1_tac >> qexistsl_tac [`rstate`,`Gr`,`tnr`] >>
      conj_tac >- first_assum ACCEPT_TAC >>
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      `cs_extends select_end finish'` by metis_tac[cs_extends_trans] >>
      rpt strip_tac >>
      drule_all fragExecTheory.fn_has_code_split >> strip_tac >> simp[]) >>
  rename1 `eval_operand elem_src selected = SOME (n2w q)` >>
  rename1 `(^owned_decoder_state) select_end selected Gs tns` >>
  qpat_assum `(^owned_decoder_state) select_end selected Gs tns`
    (assume_tac o BETA_RULE) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp selected` by
    (member_alloca_bound ``selected``) >>
  `start.cs_next_var <= select_end.cs_next_var /\
   select_end.cs_next_var <= head_start.cs_next_var` by
    (conj_tac
     >- (qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >>
         strip_tac >> drule abiDecoderReentryPointerTheory.abi_decoder_member_pointer_counters >>
         simp[]) >>
     qpat_x_assum `emit_op ADD _ select_end = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[exprSimAccountsTheory.emit_op_extends_next_var]) >>
  `local_ptrs_reserved ce select_end` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `start` >> asm_rewrite_tac[]) >>
  `selected.vs_labels = s.vs_labels` by
    (qpat_x_assum `!D. gas_origin_ptr_path _ _ [] (OK selected,_,_)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[gas_origin_ptr_path_preserves_labels]) >>
  `!op. abi_decoder_operand_live start.cs_next_var op ==>
    eval_operand op selected = eval_operand op s /\
    op_prov Gs op = op_prov G op /\ op_taint tns op = op_taint tn op` by
    (qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x selected = _ /\ _` mp_tac >>
     qpat_x_assum `selected.vs_labels = s.vs_labels` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >> Cases_on `op` >>
     gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
       eval_operand_def, ptrDisciplineTheory.op_prov_def,
       ptrDisciplineTheory.op_taint_def, GSYM not_fresh_at_def]) >>
  `abi_decoder_coherent ce env sf ty tv` by
    (qpat_x_assum `LIST_REL _ _ _` mp_tac >>
     simp[LIST_REL_APPEND_EQ, LIST_REL_CONS1]) >>
  `type_memory_bytes ce ty = type_memory_size tv` by
    (drule abi_decoder_coherent_header >> simp[abi_decoder_header_def]) >>
  qpat_x_assum `?p. dst = Var p /\ _` strip_assume_tac >>
  qpat_x_assum `dst = Var p` SUBST_ALL_TAC >>
  `?out. elem_dst = Var out` by
    (qpat_x_assum `emit_op ADD _ select_end = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[emit_op_facts]) >>
  qpat_x_assum `elem_dst = Var out` SUBST_ALL_TAC >>
  `not_fresh_at start p` by
    (qpat_x_assum `abi_decoder_operand_live start.cs_next_var (Var p)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def]) >>
  `lookup_var p selected = SOME (n2w d) /\
   op_taint tns (Var p) = {}` by
    (simp[GSYM eval_operand_def] >> metis_tac[]) >>
  `ptr_covers Gs tns p selected
     (vo + SUM (MAP (type_memory_bytes ce) (ty::tys)))` by
    (qpat_x_assum `ptr_covers G tn p s _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x selected = _ /\ _` mp_tac >>
     qpat_x_assum `not_fresh_at start p` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[bodyPtrDefsTheory.ptr_covers_def] >> metis_tac[]) >>
  `vo + type_memory_size tv <= vo + SUM (MAP (type_memory_bytes ce) (ty::tys)) /\
   w2n (n2w d : bytes32) + (vo + SUM (MAP (type_memory_bytes ce) (ty::tys))) < dimword (:256)` by
    (qpat_x_assum `d+vo+_ <= output_base+output_cap` mp_tac >>
     qpat_x_assum `output_base+output_cap < dimword (:256)` mp_tac >>
     qpat_x_assum `type_memory_bytes ce ty = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[MAP, SUM] >> rpt strip_tac >>
     `d < dimword (:256)` by decide_tac >> simp[w2n_n2w] >> decide_tac) >>
  `not_fresh_at select_end input` by
    (qpat_assum `abi_decoder_operand_live start.cs_next_var (Var input)` mp_tac >>
     qpat_assum `start.cs_next_var <= select_end.cs_next_var` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
     decide_tac) >>
  `allocas_from lo selected` by
    (qpat_x_assum `(^owned_decoder_state) select_end selected Gs tns`
       (assume_tac o BETA_RULE) >>
     qpat_x_assum `?H. V H` mp_tac >>
     pop_assum mp_tac >> POP_ASSUM_LIST (K all_tac) >>
     simp[bodyPtrDefsTheory.ghost_inv_at_def] >> metis_tac[]) >>
  `(!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at select_end x) /\
   (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at select_end x)` by
    (qpat_x_assum `!x sz. ce.ce_return_buf = _ ==> _` mp_tac >>
     qpat_x_assum `!x sz. ce.ce_return_pc = _ ==> _` mp_tac >>
     qpat_x_assum `origin.cs_next_var <= start.cs_next_var` mp_tac >>
     qpat_x_assum `start.cs_next_var <= select_end.cs_next_var` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[not_fresh_at_def] >>
     metis_tac[arithmeticTheory.LESS_EQ_TRANS]) >>
  `?u Gu tnu.
     (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
       (selected,Gs,tns) [] (OK u,Gu,tnu)) /\
     ptr_covers Gu tnu out u (type_memory_size tv) /\
     lookup_var out u = SOME (n2w d+n2w vo) /\
     FLOOKUP Gu out = FLOOKUP Gs p /\
     ~u.vs_halted /\ u.vs_current_bb = head_start.cs_current_bb /\
     u.vs_inst_idx = LENGTH head_start.cs_current_insts /\
     (^owned_decoder_state) head_start u Gu tnu /\
     (!obs. fn_has_code select_end head_start obs ==> gas_path ctx obs selected 0 (OK u)) /\
     tnu.t_mem = tns.t_mem /\ u.vs_allocas = selected.vs_allocas /\
     u.vs_memory = selected.vs_memory /\
     (!x. not_fresh_at select_end x ==>
       lookup_var x u = lookup_var x selected /\ FLOOKUP Gu x = FLOOKUP Gs x /\
       op_taint tnu (Var x) = op_taint tns (Var x))` by
    (BETA_TAC >> irule (BETA_RULE abi_decode_member_destination_owned_observed) >>
     asm_rewrite_tac[] >>
     conj_tac >-
       (qexists_tac `Lit (n2w vo)` >>
        simp[eval_operand_def, ptrDisciplineTheory.op_taint_def]) >>
     qexists_tac `vo + SUM (MAP (type_memory_bytes ce) (ty::tys))` >>
     simp[]) >>
  pop_assum strip_assume_tac >>
  `u.vs_labels = selected.vs_labels` by
    (qpat_x_assum `!D. gas_origin_ptr_path _ (selected,_,_) [] (OK u,_,_)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[gas_origin_ptr_path_preserves_labels]) >>
  `!op. abi_decoder_operand_live select_end.cs_next_var op ==>
    eval_operand op u = eval_operand op selected /\
    op_prov Gu op = op_prov Gs op /\ op_taint tnu op = op_taint tns op` by
    (qpat_x_assum `!x. not_fresh_at select_end x ==> lookup_var x u = _ /\ _` mp_tac >>
     qpat_x_assum `u.vs_labels = selected.vs_labels` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >> Cases_on `op` >>
     gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
       eval_operand_def, ptrDisciplineTheory.op_prov_def,
       ptrDisciplineTheory.op_taint_def, GSYM not_fresh_at_def]) >>
  `abi_decoder_operand_live select_end.cs_next_var elem_src` by
    (qpat_x_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[abiDecoderReentryPointerTheory.abi_decoder_member_pointer_counters]) >>
  `abi_decoder_operand_live select_end.cs_next_var hi /\
   abi_decoder_operand_live select_end.cs_next_var (Var input)` by
    (qpat_assum `abi_decoder_operand_live start.cs_next_var (Var input)` mp_tac >>
     qpat_assum `abi_decoder_operand_live start.cs_next_var hi` mp_tac >>
     qpat_assum `start.cs_next_var <= select_end.cs_next_var` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[abi_decoder_operand_live_mono]) >>
  `FLOOKUP Gu out = SOME (output_base,output_cap)` by
    (qpat_x_assum `FLOOKUP Gu out = _` mp_tac >>
     qpat_x_assum `FLOOKUP G p = SOME _` mp_tac >>
     qpat_x_assum `not_fresh_at start p` mp_tac >>
     qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x selected = _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `!obs. fn_has_code start head_start obs ==> gas_path ctx obs s 0 (OK u)` by
    (qpat_x_assum `!obs. fn_has_code select_end head_start obs ==> _` mp_tac >>
     qpat_x_assum `!obs. fn_has_code start select_end obs ==> _` mp_tac >>
     qpat_x_assum `cs_extends select_end head_start` mp_tac >>
     qpat_x_assum `cs_extends start select_end` mp_tac >>
     MATCH_ACCEPT_TAC member_prefix_observed_then) >>
  `tnu.t_mem = tn.t_mem /\ u.vs_allocas = s.vs_allocas` by
    (qpat_assum `tnu.t_mem = tns.t_mem` (fn th => rewrite_tac[th]) >>
     qpat_assum `u.vs_allocas = selected.vs_allocas` (fn th => rewrite_tac[th]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `!i. i < lo ==> mem_bytes_at i 1 u.vs_memory = mem_bytes_at i 1 s.vs_memory /\
       (i IN tnu.t_mem ==> i IN tn.t_mem)` by
    (MAP_EVERY (fn p => qpat_assum p (fn th => PURE_REWRITE_TAC [th]))
       [`tnu.t_mem = tn.t_mem`,`u.vs_memory = selected.vs_memory`,
        `selected.vs_memory = s.vs_memory`] >> simp[]) >>
  `?endpoint. hi = Var endpoint /\ ~retpc_var fn endpoint` by
    (qpat_assum `?src_var hi_var off h ib isz. _` mp_tac >>
     rpt strip_tac >> qexists_tac `hi_var` >> asm_rewrite_tac[]) >>
  `eval_operand elem_src u = SOME (n2w q) /\
   eval_operand hi u = SOME (n2w h) /\
   FLOOKUP Gu x = SOME (ib,isz) /\ FLOOKUP Gu input = SOME (ib,isz) /\
   abi_decode_end_operand Gu tnu elem_src hi /\ op_taint tnu elem_src = {}` by
    (qpat_assum `!op. abi_decoder_operand_live select_end.cs_next_var op ==> _`
       (fn th => MAP_EVERY (fn operand => qspec_then operand mp_tac th)
         [`elem_src`,`hi`,`Var input`]) >>
     MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`abi_decoder_operand_live select_end.cs_next_var elem_src`,
        `abi_decoder_operand_live select_end.cs_next_var hi`,
        `abi_decoder_operand_live select_end.cs_next_var (Var input)`,
        `elem_src = Var x`, `eval_operand elem_src selected = SOME (n2w q)`,
        `eval_operand hi selected = SOME (n2w h)`, `FLOOKUP Gs x = SOME (ib,isz)`,
        `FLOOKUP Gs input = SOME (ib,isz)`, `abi_decode_end_operand Gs tns elem_src hi`,
        `op_taint tns elem_src = {}`] >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >> gvs[abi_decode_end_operand_def,
       ptrDisciplineTheory.op_prov_def] >> rpt strip_tac >> gvs[]) >>
  qpat_assum `(^owned_decoder_state) head_start u Gu tnu`
    (assume_tac o BETA_RULE) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by (member_alloca_bound ``u``) >>
  `!bb. MEM bb fn.fn_blocks /\ bb.bb_label = u.vs_current_bb ==>
        lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `ALL_DISTINCT (fn_labels fn)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[venomInstTheory.fn_labels_def] >> rpt strip_tac >>
     irule venomExecProofsTheory.MEM_lookup_block >> asm_rewrite_tac[]) >>
  disj2_tac >> qexistsl_tac [`u`,`Gu`,`tnu`] >>
  (conj_tac >-
    (qpat_x_assum `!D. gas_origin_ptr_path _ (s,G,tn) [] (OK selected,_,_)` mp_tac >>
     qpat_x_assum `!D. gas_origin_ptr_path _ (selected,_,_) [] (OK u,_,_)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[gas_origin_ptr_path_trans])) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >-
    (BETA_TAC >>
     (conj_tac >- first_assum ACCEPT_TAC) >>
     (conj_tac >- (qexistsl_tac [`q`,`h`] >> asm_rewrite_tac[])) >>
     (conj_tac >- first_assum ACCEPT_TAC) >>
     `eval_operand (Var out) u = SOME (n2w (d+vo)) /\
      op_taint tnu (Var out) = {}` by
       (qpat_assum `ptr_covers Gu tnu out u _` mp_tac >>
        qpat_assum `lookup_var out u = SOME (n2w d+n2w vo)` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        simp[ptr_covers_def, eval_operand_def, word_add_n2w]) >>
     `local_ptrs_reserved ce head_start` by
       (irule local_ptrs_reserved_next_var >> qexists_tac `select_end` >> simp[]) >>
     `abi_decoder_operand_live head_start.cs_next_var (Var out)` by
       (qpat_assum `emit_op ADD _ select_end = _` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >>
        strip_tac >> drule loweringShapeRulesTheory.emit_op_facts >>
        simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
          GSYM not_fresh_at_def]) >>
     `abi_decoder_operand_live head_start.cs_next_var elem_src /\
      abi_decoder_operand_live head_start.cs_next_var (Var input) /\
      abi_decoder_operand_live head_start.cs_next_var hi` by
       (qpat_assum `abi_decoder_operand_live select_end.cs_next_var elem_src` mp_tac >>
        qpat_assum `abi_decoder_operand_live select_end.cs_next_var (Var input)` mp_tac >>
        qpat_assum `abi_decoder_operand_live select_end.cs_next_var hi` mp_tac >>
        qpat_assum `select_end.cs_next_var <= head_start.cs_next_var` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> metis_tac[abi_decoder_operand_live_mono]) >>
     asm_rewrite_tac[] >>
     (conj_tac >- (qexists_tac `out` >> asm_rewrite_tac[])) >>
     (conj_tac >-
       (qexistsl_tac [`x`,`endpoint`,`q`,`h`,`ib`,`isz`] >>
        qpat_assum `ib+isz < 2 ** 254`
          (assume_tac o CONV_RULE (RAND_CONV numLib.REDUCE_CONV)) >>
        asm_rewrite_tac[operand_11, optionTheory.SOME_11])) >>
     `start.cs_next_id <= head_start.cs_next_id` by
       (qpat_assum `compile_getelemptr_abi _ _ _ _ _ _ _ = _` mp_tac >>
        qpat_assum `emit_op ADD _ select_end = _` mp_tac >>
        qpat_assum `opc = MLOAD` mp_tac >>
        POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
        qpat_x_assum `opc = MLOAD` SUBST_ALL_TAC >>
        drule (SRULE [abi_decode_source_opcode_def]
          (Q.INST [`opc` |-> `MLOAD`] abiDecoderReservationTheory.abi_decode_member_pointer_allocation_shape)) >>
        drule entryDecodeStructureTheory.emit_op_next_id >>
        simp[] >> decide_tac) >>
     MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`EVERY (\(aid,p,b,k,bytes). aid < start.cs_next_id /\ (b+k <= d+vo \/ _)) live`,
        `EVERY (\(a,bytes). a+LENGTH bytes <= d+vo \/ _) protected`,
        `output_base <= d`, `d+vo+SUM _ <= output_base+output_cap`,
        `w2n input_word+LENGTH input_bytes <= d+vo \/ _`,
        `vo = _`, `type_memory_bytes ce ty = type_memory_size tv`,
        `start.cs_next_id <= head_start.cs_next_id`] >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[MAP,SUM,EVERY_MEM,pairTheory.FORALL_PROD] >>
     rpt strip_tac >> gvs[] >> res_tac >> decide_tac)) >>
  (conj_tac >- decide_tac) >>
  (conj_tac >-
    (qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x selected = _ /\ _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at select_end x ==> lookup_var x u = _ /\ _` mp_tac >>
     qpat_x_assum `start.cs_next_var <= select_end.cs_next_var` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[not_fresh_at_def, arithmeticTheory.LE_TRANS])) >>
  rpt gen_tac >> disch_then strip_assume_tac >>
  `t.vs_labels = u.vs_labels` by
    (qpat_x_assum `!H. V H ==> gas_origin_ptr_path _ _ [] (OK t,_,_)` mp_tac >>
     qpat_x_assum `?H. V H` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[gas_origin_ptr_path_preserves_labels]) >>
  `!x. not_fresh_at start x ==>
    lookup_var x t = lookup_var x s /\ FLOOKUP Gt' x = FLOOKUP G x /\
    op_taint tnt (Var x) = op_taint tn (Var x)` by
    (qpat_x_assum `!x. not_fresh_at head_start x ==> lookup_var x t = _ /\ _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at select_end x ==> lookup_var x u = _ /\ _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x selected = _ /\ _` mp_tac >>
     qpat_x_assum `start.cs_next_var <= select_end.cs_next_var` mp_tac >>
     qpat_x_assum `select_end.cs_next_var <= head_start.cs_next_var` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     metis_tac[not_fresh_at_def, arithmeticTheory.LE_TRANS]) >>
  `!op. abi_decoder_operand_live start.cs_next_var op ==>
    eval_operand op t = eval_operand op s /\
    op_prov Gt' op = op_prov G op /\ op_taint tnt op = op_taint tn op` by
    (qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x t = _ /\ _` mp_tac >>
     qpat_x_assum `t.vs_labels = u.vs_labels` mp_tac >>
     qpat_x_assum `u.vs_labels = selected.vs_labels` mp_tac >>
     qpat_x_assum `selected.vs_labels = s.vs_labels` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >> Cases_on `op` >>
     gvs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
       eval_operand_def, ptrDisciplineTheory.op_prov_def,
       ptrDisciplineTheory.op_taint_def, GSYM not_fresh_at_def]) >>
  BETA_TAC >>
  reverse conj_tac >- simp[] >>
  asm_rewrite_tac[MAP_APPEND, SUM_APPEND, LIST_REL_APPEND_EQ,
    APPEND_ASSOC, APPEND, MAP, SUM, LENGTH_APPEND, LENGTH] >>
  `eval_operand src t = eval_operand src s /\
   eval_operand hi t = eval_operand hi s /\
   eval_operand (Var p) t = eval_operand (Var p) s /\
   op_prov Gt' src = op_prov G src /\ op_prov Gt' hi = op_prov G hi /\
   op_taint tnt src = op_taint tn src /\ op_taint tnt hi = op_taint tn hi /\
   op_taint tnt (Var p) = op_taint tn (Var p) /\
   FLOOKUP Gt' input = FLOOKUP G input` by
    (qpat_assum `!op. abi_decoder_operand_live start.cs_next_var op ==> eval_operand op t = _ /\ _`
       (fn th => MAP_EVERY (fn operand => qspec_then operand mp_tac th)
         [`src`,`hi`,`Var p`,`Var input`]) >>
     MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`abi_decoder_operand_live start.cs_next_var src`,
        `abi_decoder_operand_live start.cs_next_var hi`,
        `abi_decoder_operand_live start.cs_next_var (Var p)`,
        `abi_decoder_operand_live start.cs_next_var (Var input)`] >>
     POP_ASSUM_LIST (K all_tac) >> simp[ptrDisciplineTheory.op_prov_def]) >>
  `abi_decode_end_operand Gt' tnt src hi` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`abi_decode_end_operand G tn src hi`,`op_prov Gt' src = op_prov G src`,
        `op_prov Gt' hi = op_prov G hi`,`op_taint tnt hi = op_taint tn hi`] >>
     POP_ASSUM_LIST (K all_tac) >> simp[abi_decode_end_operand_def]) >>
  asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND, arithmeticTheory.ADD_CLAUSES] >>
  (conj_tac >-
    (qpat_x_assum `?off h. eval_operand src s = _ /\ eval_operand hi s = _ /\ off + ao + _ <= h /\ _` mp_tac >>
     MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`ao = _`,`hi = Var endpoint`,`eval_operand hi t = eval_operand hi s`] >>
     POP_ASSUM_LIST (K all_tac) >>
     rpt strip_tac >> qexistsl_tac [`off`,`h`] >>
     gvs[MAP, SUM] >> decide_tac)) >>
  (conj_tac >-
    (qpat_x_assum `fn_has_code start finish' fn` mp_tac >>
     qpat_x_assum `cs_extends start select_end` mp_tac >>
     qpat_x_assum `cs_extends select_end head_start` mp_tac >>
     qpat_x_assum `cs_extends head_start tail_start` mp_tac >>
     qpat_x_assum `cs_extends tail_start finish'` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[fragExecTheory.fn_has_code_split, cs_extends_trans])) >>
  `head_start.cs_next_var <= tail_start.cs_next_var` by
    (qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ head_start = _` mp_tac >>
     qspecl_then [`Var out`,`elem_src`,`opc`,`base_op`,`hi`,
       `type_to_abi_dec_info sf ce ty`,`head_start`] mp_tac (cj 1 ci_mono_compile_abi_decode) >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >> gvs[ci_mono_def]) >>
  `start.cs_next_var <= tail_start.cs_next_var` by decide_tac >>
  (conj_tac >-
    (irule local_ptrs_reserved_next_var >> qexists_tac `start` >> simp[])) >>
  (conj_tac >-
    (qexists_tac `p` >> simp[] >>
     qpat_x_assum `!x. not_fresh_at start x ==> lookup_var x t = _ /\ _` mp_tac >>
     qpat_x_assum `not_fresh_at start p` mp_tac >>
     qpat_x_assum `ptr_covers G tn p s _` mp_tac >>
     qpat_x_assum `FLOOKUP G p = SOME _` mp_tac >>
     qpat_x_assum `vo = _` mp_tac >>
     qpat_x_assum `type_memory_bytes ce ty = type_memory_size tv` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[bodyPtrDefsTheory.ptr_covers_def, MAP, SUM] >> metis_tac[])) >>
  (conj_tac >-
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`?src_var hi_var off h ib isz. _`,`op_prov Gt' src = op_prov G src`,
        `FLOOKUP Gt' input = FLOOKUP G input`,`hi = Var endpoint`,
        `eval_operand hi t = eval_operand hi s`] >>
     POP_ASSUM_LIST (K all_tac) >>
     rpt strip_tac >> qexistsl_tac [`src_var`,`hi_var`,`off`,`h`,`ib`,`isz`] >>
     gvs[ptrDisciplineTheory.op_prov_def])) >>
  (conj_tac >- metis_tac[abi_decoder_operand_live_mono]) >>
  (conj_tac >- metis_tac[abi_decoder_operand_live_mono]) >>
  (conj_tac >- metis_tac[abi_decoder_operand_live_mono]) >>
  (conj_tac >- metis_tac[abi_decoder_operand_live_mono]) >>
  (conj_tac >-
    (qpat_assum `abi_decoder_operand_live start.cs_next_var (Var input)` mp_tac >>
     qpat_assum `start.cs_next_var <= tail_start.cs_next_var` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[abi_decoder_operand_live_mono])) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by (member_alloca_bound ``t``) >>
  `!bb. MEM bb fn.fn_blocks /\ bb.bb_label = tail_start.cs_current_bb ==>
        lookup_block tail_start.cs_current_bb fn.fn_blocks = SOME bb` by
    (qpat_assum `ALL_DISTINCT (fn_labels fn)` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[venomInstTheory.fn_labels_def] >> rpt strip_tac >>
     irule venomExecProofsTheory.MEM_lookup_block >> asm_rewrite_tac[]) >>
  `!H. V H ==> ghost_kept_at lo ce es0 origin G0 tn0 s0 Gt' tnt` by
    (qpat_x_assum `!H. V H ==> stmt_state_rel _ _ _ _ _ _ t /\ _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  asm_rewrite_tac[] >>
  qpat_x_assum `EVERY (\(aid,p,b,k,bytes). aid < tail_start.cs_next_id /\ FLOOKUP t.vs_allocas aid = _ /\ _) live` mp_tac >>
  qpat_x_assum `EVERY (\(aid,p,b,k,bytes). aid < start.cs_next_id /\ (b + k <= d + vo \/ _)) live` mp_tac >>
  qpat_x_assum `EVERY (\(a,bytes). a + LENGTH bytes <= d + vo \/ _) protected` mp_tac >>
  qpat_x_assum `d + vo + SUM _ <= output_base + output_cap` mp_tac >>
  qpat_x_assum `w2n input_word + LENGTH input_bytes <= d + vo \/ _` mp_tac >>
  qpat_x_assum `vo = _` mp_tac >>
  qpat_x_assum `type_memory_bytes ce ty = type_memory_size tv` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD, MAP, SUM] >>
  rpt strip_tac >> res_tac >> gvs[] >> decide_tac
QED

Theorem abi_decode_member_prefix_joint_observed:
  !finish. (^bounded_member_entry) dst src opc base_op hi elems ao vo env sf
    pretys pretvs (ty::tys) (tv::tvs) live protected start finish s G tn d ==>
  ?elem_src elem_dst select_end head_start tail_start.
    compile_getelemptr_abi src
      (dec_info_needs_offset (type_to_abi_dec_info sf ce ty)) ao opc base_op hi
      start = (elem_src,select_end) /\
    emit_op ADD [dst;Lit (n2w vo)] select_end = (elem_dst,head_start) /\
    compile_abi_decode_to_buf elem_dst elem_src opc base_op hi
      (type_to_abi_dec_info sf ce ty) head_start = ((),tail_start) /\
    compile_abi_decode_complex_elems dst src opc base_op hi
      (abi_decoder_member_infos sf ce tys)
      (ao+abi_embedded_static_size ce.ce_struct_fields ty)
      (vo+type_memory_bytes ce ty) tail_start = ((),finish) /\
    ((?rstate Gr tnr.
        (!D. gas_origin_ptr_path
          (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort rstate,Gr,tnr)) /\
        (!obs. fn_has_code start finish obs ==>
          gas_path ctx obs s 0 (Abort Revert_abort rstate))) \/
     (?u Gu tnu.
       (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
         (s,G,tn) [] (OK u,Gu,tnu)) /\
       (!obs. fn_has_code start head_start obs ==> gas_path ctx obs s 0 (OK u)) /\
       (!i. i < lo ==> mem_bytes_at i 1 u.vs_memory =
          mem_bytes_at i 1 s.vs_memory /\
          (i IN tnu.t_mem ==> i IN tn.t_mem)) /\
       tnu.t_mem = tn.t_mem /\ u.vs_allocas = s.vs_allocas /\
       (^guarded_to_buf_entry) elem_dst elem_src opc base_op hi
         (type_to_abi_dec_info sf ce ty) env sf ty tv live protected
         head_start tail_start u Gu tnu (d+vo) /\
       start.cs_next_var <= head_start.cs_next_var /\
       (!x. not_fresh_at start x ==>
         lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
         op_taint tnu (Var x) = op_taint tn (Var x)) /\
       (!t Gt tnt.
         (!H. V H ==> gas_origin_ptr_path (DF H,lo,explicit,ctx,fn,PG)
           (u,Gu,tnu) [] (OK t,Gt,tnt)) /\
         ~t.vs_halted /\ t.vs_current_bb = tail_start.cs_current_bb /\
         t.vs_inst_idx = LENGTH tail_start.cs_current_insts /\
         (^owned_decoder_state) tail_start t Gt tnt /\
         (!x. not_fresh_at head_start x ==>
           lookup_var x t = lookup_var x u /\ FLOOKUP Gt x = FLOOKUP Gu x /\
           op_taint tnt (Var x) = op_taint tnu (Var x)) ==>
         (^bounded_member_entry) dst src opc base_op hi
           (abi_decoder_member_infos sf ce tys)
           (ao+abi_embedded_static_size ce.ce_struct_fields ty)
           (vo+type_memory_bytes ce ty) env sf (pretys++[ty]) (pretvs++[tv])
           tys tvs live protected tail_start finish t Gt tnt d /\
         (!x. not_fresh_at start x ==>
           lookup_var x t = lookup_var x s /\ FLOOKUP Gt x = FLOOKUP G x /\
           op_taint tnt (Var x) = op_taint tn (Var x)))))
Proof
  gen_tac >> strip_tac >>
  drule abi_decode_member_prefix_joint_observed_slice >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  qexistsl_tac [`elem_src`,`elem_dst`,`select_end`,`head_start`,`tail_start`] >>
  asm_rewrite_tac[]
  >- (disj1_tac >> qexistsl_tac [`rstate`,`Gr`,`tnr`] >> asm_rewrite_tac[]) >>
  disj2_tac >> qexistsl_tac [`u`,`Gu`,`tnu`] >> asm_rewrite_tac[]
QED

Theorem abi_decode_member_prefix_joint:
  !finish. (^bounded_member_entry) dst src opc base_op hi elems ao vo env sf
    pretys pretvs (ty::tys) (tv::tvs) live protected start finish s G tn d ==>
  ?elem_src elem_dst select_end head_start tail_start.
    compile_getelemptr_abi src
      (dec_info_needs_offset (type_to_abi_dec_info sf ce ty)) ao opc base_op hi
      start = (elem_src,select_end) /\
    emit_op ADD [dst;Lit (n2w vo)] select_end = (elem_dst,head_start) /\
    compile_abi_decode_to_buf elem_dst elem_src opc base_op hi
      (type_to_abi_dec_info sf ce ty) head_start = ((),tail_start) /\
    compile_abi_decode_complex_elems dst src opc base_op hi
      (abi_decoder_member_infos sf ce tys)
      (ao+abi_embedded_static_size ce.ce_struct_fields ty)
      (vo+type_memory_bytes ce ty) tail_start = ((),finish) /\
    ((?rstate Gr tnr. !D. gas_origin_ptr_path
        (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort Revert_abort rstate,Gr,tnr)) \/
     (?u Gu tnu.
       (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
         (s,G,tn) [] (OK u,Gu,tnu)) /\
       (^guarded_to_buf_entry) elem_dst elem_src opc base_op hi
         (type_to_abi_dec_info sf ce ty) env sf ty tv live protected
         head_start tail_start u Gu tnu (d+vo) /\
       start.cs_next_var <= head_start.cs_next_var /\
       (!x. not_fresh_at start x ==>
         lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
         op_taint tnu (Var x) = op_taint tn (Var x)) /\
       (!t Gt tnt.
         (!H. V H ==> gas_origin_ptr_path (DF H,lo,explicit,ctx,fn,PG)
           (u,Gu,tnu) [] (OK t,Gt,tnt)) /\
         ~t.vs_halted /\ t.vs_current_bb = tail_start.cs_current_bb /\
         t.vs_inst_idx = LENGTH tail_start.cs_current_insts /\
         (^owned_decoder_state) tail_start t Gt tnt /\
         (!x. not_fresh_at head_start x ==>
           lookup_var x t = lookup_var x u /\ FLOOKUP Gt x = FLOOKUP Gu x /\
           op_taint tnt (Var x) = op_taint tnu (Var x)) ==>
         (^bounded_member_entry) dst src opc base_op hi
           (abi_decoder_member_infos sf ce tys)
           (ao+abi_embedded_static_size ce.ce_struct_fields ty)
           (vo+type_memory_bytes ce ty) env sf (pretys++[ty]) (pretvs++[tv])
           tys tvs live protected tail_start finish t Gt tnt d /\
         (!x. not_fresh_at start x ==>
           lookup_var x t = lookup_var x s /\ FLOOKUP Gt x = FLOOKUP G x /\
           op_taint tnt (Var x) = op_taint tn (Var x)))))
Proof
  gen_tac >> strip_tac >>
  drule abi_decode_member_prefix_joint_observed >>
  disch_then (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  qexistsl_tac [`elem_src`,`elem_dst`,`select_end`,`head_start`,`tail_start`] >>
  asm_rewrite_tac[]
  >- (disj1_tac >> qexistsl_tac [`rstate`,`Gr`,`tnr`] >> asm_rewrite_tac[]) >>
  disj2_tac >> qexistsl_tac [`u`,`Gu`,`tnu`] >> asm_rewrite_tac[]
QED
