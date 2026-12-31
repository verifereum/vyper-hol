(* Passing post-read indexed element setup, without a child-validity premise. *)
Theory abiDecodeRejectIndexedPass
Ancestors
  abiDecodePtrHead unitTransformDefs stepTaintVarFrame decoderNavigationPtr allocasBelowFmpUpdatesProps
  decoderArraySetupPtr abiValidAllocatedResource abiMalformedTraversal
  abiDecoderIndexedAddress calldataDynOwned abiDecoderReentry
  emitHelperProps fragExec fragExecPtr fragGasOriginPtr venomExecSemantics
  venomState bodyPtrDefs ptrDiscipline finite_map pred_set words list arithmetic
  abiDecoderGuard abiDecoderComplexGuard abiDecoderVarSequence
  abiDecoderReentryPointer abiDecoderComplexHead abiEncoder compileEnv
  exprSimAbiDecodeArrayRuntimeSetup exprSimAbiDecodeCompositePrefix bodyFullBopWordSuccess bodyPtrBopScalarSeq
  bodyPtrBopScalarOutcome rich_list emitHelper venomInst exprLoweringProps
  abiDecoderReentryAddress abiDecoderRange abiDecoderDynamicLoopSetup placeMemoryCodeLayout
  entryDecoderHistoryFrame fragExecMem instMemFrontier memSafeRun fragGasCopyLoop fragGasSeqPtr
  fragGasCopySeqLiftProps
  abiMalformedConstructorContract abiMalformedBulkConstructor abiMalformedMemberSetup
  abiMalformedRecursiveInterface abiDecodePtrMemberFrame decoderGhostFramePtr fragGasOriginPtrLoop

Theorem indexed_destination_raw_frame[local]:
  !base_op. abi_decode_indexed_address base_op idx stride st = (out,en) /\
  run_inst_seq (emitted_insts st en) s = OK raw ==>
  raw = (s with vs_vars := raw.vs_vars)
Proof
  gen_tac >> simp[abi_decode_indexed_address_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> pairarg_tac >> simp[] >> strip_tac >>
  imp_res_tac emitted_insts_emit_op >>
  `inst_extends st en` by metis_tac[inst_extends_emit_op, inst_extends_trans] >>
  `EVERY (\i. (fresh_write_op i.inst_opcode \/ abi_decode_source_opcode i.inst_opcode) /\
              EVERY (\x. ~not_fresh_at st x) i.inst_outputs) (emitted_insts st en)` by
    (gvs[emitted_insts_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, APPEND] >>
     simp[freshWritesTheory.fresh_write_op_def, mk_inst_def,
          loweringStateRelDefsTheory.not_fresh_at_def]) >>
  drule_all abi_malformed_read_sequence_frame >> simp[]
QED

(* The raw reentry run determines the physical witness. The pointer proof
   certifies that same run at the fetched PC, not a replay with pruned vars. *)
Theorem indexed_pass_destination_cut_mode[local]:
  !total. abi_decode_indexed_address (Var root) idx stride st = (out,en) /\
  lookup_var root s = SOME (n2w d) /\ ptr_covers G tn root s total /\
  eval_operand idx s = SOME (n2w j) /\
  abi_decoder_operand_live st.cs_next_var idx /\ not_fresh_at st root /\
  op_taint tn idx = {} /\ op_prov G idx = NONE /\
  32 + j * stride + stride <= total /\
  d + 32 + j * stride < dimword (:256) /\ stride < dimword (:256) /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code st en func /\ allocas_from lower s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?raw u Gu tu child.
    run_inst_seq (emitted_insts st en) s = OK raw /\
    raw = (s with vs_vars := raw.vs_vars) /\
    u = (raw with vs_inst_idx := LENGTH en.cs_current_insts) /\
    out = Var child /\ ptr_covers Gu tu child u stride /\
    eval_operand out u = SOME (n2w (d + 32 + j * stride)) /\
    abi_decoder_operand_live en.cs_next_var out /\
    fresh_vars_wrt ceiling u /\
    u.vs_memory = s.vs_memory /\ u.vs_call_ctx = s.vs_call_ctx /\
    u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next /\
    u.vs_data_section = s.vs_data_section /\ u.vs_halted = s.vs_halted /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\
    tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
          eval_operand op u = eval_operand op s) /\
    (!x. not_fresh_at st x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\
      op_taint tu (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG)
                   (s,G,tn) [] (OK u,Gu,tu))
Proof
  rpt gen_tac >> strip_tac >>
  `eval_operand (Var root) s = SOME (n2w d)` by simp[eval_operand_def] >>
  `!x. idx = Var x ==> not_fresh_at st x` by
    metis_tac[calldata_operand_live_not_fresh] >>
  drule_all abi_decode_indexed_address_reentry >>
  disch_then (qx_choose_then `raw` strip_assume_tac) >>
  drule_all indexed_destination_raw_frame >> strip_tac >>
  drule_all indexed_destination_structure >> strip_tac >>
  `LENGTH en.cs_current_insts = 3 + s.vs_inst_idx` by
    (fs[inst_extends_def] >> decide_tac) >>
  drule_all_then (strip_assume_tac o SPEC_ALL) indexed_destination_endpoint_ptr_origin_core_exact_frame_mode >>
  qexists `raw` >> qexists `raw with vs_inst_idx := LENGTH en.cs_current_insts` >>
  rename1 `ptr_covers Gu tu child _ stride` >> qexistsl [`Gu`,`tu`,`child`] >>
  gvs[abiEncoderPathPropsTheory.fresh_vars_wrt_inst_idx,
      cj 4 moduleLoweringPropsTheory.control_moves_keep_vars]
QED

Theorem indexed_pass_destination_cut[local]:
  !total. abi_decode_indexed_address (Var root) idx stride st = (out,en) /\
  lookup_var root s = SOME (n2w d) /\ ptr_covers G tn root s total /\
  eval_operand idx s = SOME (n2w j) /\
  abi_decoder_operand_live st.cs_next_var idx /\ not_fresh_at st root /\
  op_taint tn idx = {} /\ op_prov G idx = NONE /\
  32 + j * stride + stride <= total /\
  d + 32 + j * stride < dimword (:256) /\ stride < dimword (:256) /\
  en.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code st en func /\ allocas_from lower s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?raw u Gu tu child.
    run_inst_seq (emitted_insts st en) s = OK raw /\
    raw = (s with vs_vars := raw.vs_vars) /\
    u = (raw with vs_inst_idx := LENGTH en.cs_current_insts) /\
    out = Var child /\ ptr_covers Gu tu child u stride /\
    eval_operand out u = SOME (n2w (d + 32 + j * stride)) /\
    abi_decoder_operand_live en.cs_next_var out /\
    fresh_vars_wrt ceiling u /\
    u.vs_memory = s.vs_memory /\ u.vs_call_ctx = s.vs_call_ctx /\
    u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next /\
    u.vs_data_section = s.vs_data_section /\ u.vs_halted = s.vs_halted /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\
    tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
          eval_operand op u = eval_operand op s) /\
    (!x. not_fresh_at st x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\
      op_taint tu (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lower,explicit,ctx,func,PG)
                   (s,G,tn) [] (OK u,Gu,tu))
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] indexed_pass_destination_cut_mode))
QED

(* The pointer-bound instructions can be evaluated on a pruned
   state; the reentry lemma transports that run to the physical state. *)
Theorem indexed_pass_bound_reentry[local]:
  compile_abi_decode_ptr_bound a b hi sa = ((),sb) /\
  eval_operand a s = SOME va /\ eval_operand b s = SOME vb /\
  eval_operand hi s = SOME h /\ w2n vb <= w2n va /\ w2n va <= w2n h /\
  abi_decoder_operand_live sa.cs_next_var a /\
  abi_decoder_operand_live sa.cs_next_var b /\ abi_decoder_operand_live sa.cs_next_var hi /\
  sb.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
      fresh_vars_wrt ceiling t /\ inst_extends sa sb /\
      (!op w. abi_decoder_operand_live sa.cs_next_var op /\
              eval_operand op s = SOME w ==> eval_operand op t = SOME w)
Proof
  strip_tac >>
  `EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sa sb)` by
    (qpat_x_assum `compile_abi_decode_ptr_bound _ _ _ _ = _` mp_tac >>
     simp[compile_abi_decode_ptr_bound_def, comp_bind_def, emit_op_def, emit_void_def,
          comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def, emit_def, emitted_insts_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >> pure_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[DROP_LENGTH_APPEND, abi_decoder_reentry_opcode_def, mk_inst_def]) >>
  qabbrev_tac `clean = abi_decoder_prune_vars sa.cs_next_var s` >>
  `eval_operand a clean = SOME va /\ eval_operand b clean = SOME vb /\
   eval_operand hi clean = SOME h /\ fresh_vars_wrt sa clean` by
    simp[Abbr `clean`, abi_decoder_prune_eval, abi_decoder_prune_fresh] >>
  drule_all compile_abi_decode_ptr_bound_sequence >> strip_tac >>
  qunabbrev_tac `clean` >>
  drule_all abi_decoder_sequence_reentry_prefix >> metis_tac[]
QED

Theorem indexed_bound_fresh[local]:
  compile_abi_decode_ptr_bound x y z sa = ((),sb) ==>
  EVERY (\i. i.inst_opcode <> DALLOCA /\
    EVERY (\v. ~not_fresh_at sa v) i.inst_outputs) (emitted_insts sa sb)
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac emitted_insts_emit_op >> imp_res_tac emitted_insts_emit_void >>
  simp[emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, mk_inst_def, loweringStateRelDefsTheory.not_fresh_at_def]
QED

Theorem indexed_ptr_bound_path_mode[local]:
  compile_abi_decode_ptr_bound (Var child) (Var data) (Var hi) sa = ((),sb) /\
  lookup_var child s = SOME q /\ lookup_var data s = SOME p /\ lookup_var hi s = SOME h /\
  FLOOKUP G child = SOME (b,sz) /\ FLOOKUP G data = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var data) (Var hi) /\ 0 < sz /\
  b <= w2n p /\ w2n h <= b+sz /\ w2n p <= w2n q /\ w2n q <= w2n h /\
  op_taint tn (Var child) = {} /\ op_taint tn (Var data) = {} /\
  not_fresh_at sa child /\ not_fresh_at sa data /\ not_fresh_at sa hi /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ allocas_from lower s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  sb.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s ==>
  ?u Gu tu.
    u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling u /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP Gu x = FLOOKUP G x /\ FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\
      op_taint tu (Var x) = op_taint tn (Var x)) /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\
    tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG) (s,G,tn) []
      (OK u,Gu,tu)
Proof
  strip_tac >>
  `eval_operand (Var child) s = SOME q /\ eval_operand (Var data) s = SOME p /\
   eval_operand (Var hi) s = SOME h /\
   abi_decoder_operand_live sa.cs_next_var (Var child) /\
   abi_decoder_operand_live sa.cs_next_var (Var data) /\ abi_decoder_operand_live sa.cs_next_var (Var hi)` by simp[eval_operand_def,calldata_operand_live_not_fresh] >>
  drule_all indexed_pass_bound_reentry >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sb) s = OK raw` >>
  drule_all abi_decode_ptr_bound_pass_ptr >>
  disch_then (fn th => assume_tac th >>
    qspecl_then [`func`,`PG`,`ARB:dead`] (qx_choosel_then [`Gu`,`tu`] strip_assume_tac) th) >>
  drule abi_decode_ptr_bound_fragment >> strip_tac >>
  drule indexed_bound_fresh >> strip_tac >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by
    fs[EVERY_MEM] >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (irule run_inst_seq_mem_ok_every >> fs[EVERY_MEM]) >>
  `!x. not_fresh_at sa x ==> FLOOKUP tu.t_var x = FLOOKUP tn.t_var x` by
    (rpt strip_tac >>
     qpat_assum `inst_seq_ptr F ARB 0 ctx func PG G tn _ s Gu tu`
       (mp_then Any mp_tac inst_seq_ptr_invariant) >>
     disch_then (qspec_then `\H z. FLOOKUP z.t_var x = FLOOKUP tn.t_var x` mp_tac) >>
     simp[] >> disch_then irule >> rpt strip_tac >>
     `~MEM x i.inst_outputs` by (fs[EVERY_MEM] >> metis_tac[]) >>
     drule step_taint_other_var >> simp[]) >>
  qexistsl_tac [`raw with vs_inst_idx := LENGTH sb.cs_current_insts`,`Gu`,`tu`] >>
  conj_tac >- (qpat_assum `raw = _` (fn th => CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV (REWR_CONV th)))) >>
               simp[]) >>
  simp[abiEncoderPathPropsTheory.fresh_vars_wrt_inst_idx, lookup_var_def, op_taint_def] >>
  conj_tac >- fs[lookup_var_def] >>
  rpt gen_tac >>
  irule emitted_origin_ptr_path >>
  `!D. inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s Gu tu` by
    (gen_tac >>
     qpat_assum `!fn PG D. _` (qspecl_then [`func`,`PG`,`D`] strip_assume_tac) >>
     metis_tac[inst_seq_ptr_ghost_unique]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by fs[EVERY_MEM] >>
  `!D. inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s Gu tu` by
    simp[inst_seq_ptr_non_alloca] >>
  simp[] >> qexists_tac `sa` >>
  `sb.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  simp[] >>
  conj_tac
  >- (rpt strip_tac >> fs[EVERY_APPEND, unitTransformDefsTheory.dalloca_no_wrap_def,
                           memSafeRunTheory.dalloca_size_bound_def]) >>
  irule inst_seq_ptr_lower_bound_transport >> simp[] >> qexists_tac `0` >> simp[]
QED

Theorem indexed_ptr_bound_path[local]:
  compile_abi_decode_ptr_bound (Var child) (Var data) (Var hi) sa = ((),sb) /\
  lookup_var child s = SOME q /\ lookup_var data s = SOME p /\ lookup_var hi s = SOME h /\
  FLOOKUP G child = SOME (b,sz) /\ FLOOKUP G data = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var data) (Var hi) /\ 0 < sz /\
  b <= w2n p /\ w2n h <= b+sz /\ w2n p <= w2n q /\ w2n q <= w2n h /\
  op_taint tn (Var child) = {} /\ op_taint tn (Var data) = {} /\
  not_fresh_at sa child /\ not_fresh_at sa data /\ not_fresh_at sa hi /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  fn_has_code sa sb func /\ allocas_from lower s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  sb.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s ==>
  ?u Gu tu.
    u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling u /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP Gu x = FLOOKUP G x /\ FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\
      op_taint tu (Var x) = op_taint tn (Var x)) /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\
    tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path F (D,lower,explicit,ctx,func,PG) (s,G,tn) []
      (OK u,Gu,tu)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] indexed_ptr_bound_path_mode))
QED

Theorem indexed_pass_indirect_cut_mode[local]:
  emit_op ADD [Var data;off] sa = (pos,sb) /\
  compile_abi_decode_ptr_bound pos (Var data) (Var hi) sb = ((),sg) /\
  lookup_var data s = SOME (n2w a) /\ eval_operand off s = SOME (n2w delta) /\
  lookup_var hi s = SOME (n2w L) /\
  not_fresh_at sa data /\ not_fresh_at sa hi /\
  a+delta <= L /\ L < dimword (:256) /\
  b <= a /\ L <= b+sz /\ 0 < sz /\ FLOOKUP G data = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var data) (Var hi) /\
  op_taint tn (Var data) = {} /\ op_taint tn off = {} /\ op_prov G off = NONE /\
  sg.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code sa sg func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ allocas_from lower s /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?u Gu tu.
    sg.cs_current_bb = sa.cs_current_bb /\
    u = (s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sg.cs_current_insts|>) /\
    fresh_vars_wrt ceiling u /\ eval_operand pos u = SOME (n2w (a+delta)) /\
    abi_decoder_operand_live sg.cs_next_var pos /\
    op_prov Gu pos = op_prov G (Var data) /\ op_taint tu pos = {} /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\
      op_taint tu (Var x) = op_taint tn (Var x)) /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\
    tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG) (s,G,tn) []
      (OK u,Gu,tu)
Proof
  strip_tac >>
  drule abi_decode_ptr_bound_fragment >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emit_op_same_blocks >> strip_tac >>
  `fn_has_code sa sb func /\ fn_has_code sb sg func` by
    (irule fn_has_code_split >>
     fs[cs_extends_def, inst_extends_def, same_blocks_def, IS_PREFIX_APPEND] >>
     metis_tac[APPEND]) >>
  `eval_operand (Var data) s = SOME (n2w a) /\ sb.cs_next_var <= ceiling.cs_next_var`
    by (simp[eval_operand_def] >> decide_tac) >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`] abi_decoder_binary_reentry)) >> strip_tac >>
  drule_all_then (qx_choosel_then [`Gm`,`tm`] strip_assume_tac o SPEC_ALL) (SRULE [] (Q.SPEC `ADD` emit_binop_endpoint_ptr_origin_core_exact_frame_mode)) >>
  rename1 `run_inst_seq (emitted_insts sa sb) s = OK raw` >>
  qabbrev_tac `q = STRING #"%" (toString sa.cs_next_var)` >>
  `pos = Var q` by simp[Abbr `q`] >>
  `raw = update_var q (n2w (a+delta)) s` by
    gvs[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
        word_add_n2w, Abbr `q`] >>
  qabbrev_tac `m = raw with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `m = s with <|vs_vars := m.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|>` by
    simp[Abbr `m`, update_var_def] >>
  `fresh_vars_wrt ceiling m /\ ~m.vs_halted /\ m.vs_current_bb = sb.cs_current_bb /\
   m.vs_inst_idx = LENGTH sb.cs_current_insts /\ allocas_from lower m` by
    (fs[Abbr `m`, abiEncoderPathPropsTheory.fresh_vars_wrt_inst_idx,
         update_var_def, allocas_from_def, same_blocks_def] >> rpt strip_tac >> res_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp m` by
    (simp[Abbr `m`,allocas_below_fmp_updates] >> first_assum ACCEPT_TAC) >>
  `not_fresh_at sb data /\ not_fresh_at sb hi /\ not_fresh_at sb q` by
    fs[loweringStateRelDefsTheory.not_fresh_at_def, Abbr `q`] >>
  `q <> data /\ q <> hi` by fs[loweringStateRelDefsTheory.not_fresh_at_def, Abbr `q`] >>
  `lookup_var q m = SOME (n2w (a+delta)) /\
   lookup_var data m = SOME (n2w a) /\ lookup_var hi m = SOME (n2w L)` by
    fs[Abbr `m`, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  `FLOOKUP Gm q = SOME (b,sz) /\ FLOOKUP Gm data = SOME (b,sz) /\
   abi_decode_end_operand Gm tm (Var data) (Var hi) /\
   op_taint tm (Var q) = {} /\ op_taint tm (Var data) = {}` by
    (gvs[abi_decode_end_operand_def, op_prov_def] >> res_tac >> fs[]) >>
  `a < dimword (:256) /\ a+delta < dimword (:256)` by decide_tac >>
  `b <= w2n (n2w a:bytes32) /\ w2n (n2w L:bytes32) <= b+sz /\
   w2n (n2w a:bytes32) <= w2n (n2w (a+delta):bytes32) /\
   w2n (n2w (a+delta):bytes32) <= w2n (n2w L:bytes32)` by
    (simp[w2n_n2w,LESS_MOD] >> decide_tac) >>
  qpat_x_assum `pos = Var q` SUBST_ALL_TAC >>
  drule_all_then (qx_choosel_then [`u`,`Gu`,`tu`] strip_assume_tac o SPEC_ALL) indexed_ptr_bound_path_mode >>
  qexistsl_tac [`u`,`Gu`,`tu`] >>
  `sg.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  simp[] >>
  conj_tac >- (qpat_assum `u = m with <|vs_vars := _; vs_inst_idx := _|>` (fn th => once_rewrite_tac[th]) >>
    qpat_assum `m = s with <|vs_vars := _; vs_inst_idx := _|>` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `abi_decoder_operand_live sg.cs_next_var (Var q)` by
    (irule abi_decoder_operand_live_mono >> qexists_tac `sb.cs_next_var` >>
     fs[calldata_operand_live_not_fresh]) >>
  `lookup_var q u = SOME (n2w (a+delta)) /\ FLOOKUP Gu q = SOME (b,sz) /\
   op_taint tu (Var q) = {}` by metis_tac[] >>
  fs[eval_operand_def, op_prov_def] >>
  conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sb x` by fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
      `q <> x` by fs[loweringStateRelDefsTheory.not_fresh_at_def, Abbr `q`] >>
      first_x_assum drule >> simp[Abbr `m`, lookup_var_def, FLOOKUP_UPDATE]) >>
  rpt gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gm`,`m`,`tm`] >>
  simp[Abbr `m`]
QED

Theorem indexed_pass_indirect_cut[local]:
  emit_op ADD [Var data;off] sa = (pos,sb) /\
  compile_abi_decode_ptr_bound pos (Var data) (Var hi) sb = ((),sg) /\
  lookup_var data s = SOME (n2w a) /\ eval_operand off s = SOME (n2w delta) /\
  lookup_var hi s = SOME (n2w L) /\
  not_fresh_at sa data /\ not_fresh_at sa hi /\
  a+delta <= L /\ L < dimword (:256) /\
  b <= a /\ L <= b+sz /\ 0 < sz /\ FLOOKUP G data = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var data) (Var hi) /\
  op_taint tn (Var data) = {} /\ op_taint tn off = {} /\ op_prov G off = NONE /\
  sg.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code sa sg func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ allocas_from lower s /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?u Gu tu.
    sg.cs_current_bb = sa.cs_current_bb /\
    u = (s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sg.cs_current_insts|>) /\
    fresh_vars_wrt ceiling u /\ eval_operand pos u = SOME (n2w (a+delta)) /\
    abi_decoder_operand_live sg.cs_next_var pos /\
    op_prov Gu pos = op_prov G (Var data) /\ op_taint tu pos = {} /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\
      op_taint tu (Var x) = op_taint tn (Var x)) /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\
    tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    !D explicit. gas_origin_ptr_path F (D,lower,explicit,ctx,func,PG) (s,G,tn) []
      (OK u,Gu,tu)
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] indexed_pass_indirect_cut_mode))
QED

Theorem indexed_pass_operand_frame:
  !arg. (!x. not_fresh_at sa x ==>
    lookup_var x t = lookup_var x s /\ FLOOKUP H x = FLOOKUP G x /\
    op_taint tu (Var x) = op_taint tn (Var x)) /\
  abi_decoder_operand_live sa.cs_next_var arg /\ t.vs_labels = s.vs_labels ==>
  eval_operand arg t = eval_operand arg s /\
  op_prov H arg = op_prov G arg /\ op_taint tu arg = op_taint tn arg
Proof
  Cases_on `arg` >> strip_tac >>
  gvs[calldata_operand_live_not_fresh, eval_operand_def, op_prov_def, op_taint_def]
QED

(* Re-establish the source-level entry at the same normalized PC used by
   the path. The only runtime writes in this remainder are to registers. *)
Theorem indexed_pass_child_entry[local]:
  abi_malformed_entry H ctx func cenv cx es sa sites dstid live
    (Lit 0w) hi (Var source) (Var root) B L xs p d outsz s /\
  child_sites SUBSET sites /\ sa.cs_next_var <= child.cs_next_var /\
  u = (s with <| vs_vars := u.vs_vars; vs_inst_idx := LENGTH child.cs_current_insts |>) /\
  (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s) /\
  32 + j * mem_sz + mem_sz <= outsz /\ posN <= L /\
  eval_operand pos u = SOME (n2w (B+posN)) /\
  eval_operand dst u = SOME (n2w (d+32+j*mem_sz)) /\
  abi_decoder_operand_live child.cs_next_var pos /\ abi_decoder_operand_live child.cs_next_var dst ==>
  abi_malformed_entry H ctx func cenv cx es child child_sites dstid live
    (Lit 0w) hi pos dst B L xs posN (d+32+j*mem_sz) mem_sz u /\
  abi_malformed_resource_post ctx func cenv cx es sa.cs_next_var sites dstid s u
Proof
  strip_tac >>
  qhdtm_assum `abi_malformed_entry` (strip_assume_tac o REWRITE_RULE [abi_malformed_entry_def]) >>
  `abi_malformed_resource_post ctx func cenv cx es sa.cs_next_var sites dstid s u` by
    (`abi_malformed_resource_post ctx func cenv cx es sa.cs_next_var sites dstid s s` by
       metis_tac[abi_malformed_resource_refl] >>
     irule abi_malformed_resource_register_update >> simp[] >>
     qexists `s with vs_inst_idx := LENGTH child.cs_current_insts` >>
     gvs[abi_malformed_resource_post_inst_idx, lookup_var_def]) >>
  simp[] >> irule abi_malformed_child_entry >> simp[] >>
  conj_tac >-
    (fs[] >> metis_tac[abi_decoder_operand_live_mono]) >>
  conj_tac >- metis_tac[local_ptrs_reserved_next_var] >>
  qexistsl [`d`,`Var root`,`outsz`,`p`,`s`,`sites`,`Var source`,`sa`] >> simp[]
QED

(* sa is the post-read cursor; sg is the end of the optional pointer check.
   The operands are those returned by abi_decode_array_element_setup. *)
Theorem malformed_indexed_pass_joint_mode:
  abi_malformed_entry H ctx func cenv cx es sa sites dstid live
    (Lit 0w) hi (Var source) (Var root) B L xs p d outsz s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  ptr_covers G tn root s outsz /\
  FST ops = idx /\ FST (SND ops) = pos /\
  abi_decode_indexed_address (Var root) idx mem_sz sg = (SND (SND ops),child) /\
  (if dec_info_needs_offset di then
     emit_op ADD [data;off] sa = (pos,sb) /\
     compile_abi_decode_ptr_bound pos data hi sb = ((),sg) /\
     fn_has_code sa sg func /\
     eval_operand data s = SOME (n2w (B+p+32)) /\ eval_operand off s = SOME (n2w delta) /\
     abi_decoder_operand_live sa.cs_next_var data /\
     B+p+32 < dimword (:256) /\ delta < dimword (:256) /\
     ~(w2n (n2w (B+p+32+delta) : bytes32) < B+p+32 \/
       B+L < w2n (n2w (B+p+32+delta) : bytes32)) /\
     op_prov G data = op_prov G (Var source) /\ op_taint tn data = {} /\
     op_prov G off = NONE /\ op_taint tn off = {} /\
     posN = p+32+delta
   else sg = sa /\ posN = p+32+j*stride /\ posN <= L /\
     eval_operand pos s = SOME (n2w (B+posN)) /\ abi_decoder_operand_live sa.cs_next_var pos /\
     op_prov G pos = op_prov G (Var source) /\ op_taint tn pos = {}) /\
  eval_operand idx s = SOME (n2w j) /\ abi_decoder_operand_live sa.cs_next_var idx /\
  op_prov G idx = NONE /\ op_taint tn idx = {} /\
  32 + j*mem_sz + mem_sz <= outsz /\ child_sites SUBSET sites /\
  sa.cs_next_var <= sg.cs_next_var /\ sg.cs_next_var <= ceiling.cs_next_var /\
  child.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code sg child func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lower s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?u Gu tu q.
    abi_malformed_entry H ctx func cenv cx es child child_sites dstid live
      (Lit 0w) hi (FST (SND ops)) (SND (SND ops)) B L xs posN (d+32+j*mem_sz) mem_sz u /\
    abi_malformed_resource_post ctx func cenv cx es sa.cs_next_var sites dstid s u /\
    abi_decode_ptr_window Gu tu u source (n2w (B+p)) (L-p) /\ ptr_covers Gu tu root u outsz /\
    SND (SND ops) = Var q /\ ptr_covers Gu tu q u mem_sz /\
    eval_operand (SND (SND ops)) u = SOME (n2w (d+32+j*mem_sz)) /\
    eval_operand (FST ops) u = SOME (n2w j) /\
    abi_decoder_operand_live child.cs_next_var (FST ops) /\
    op_prov Gu (FST ops) = NONE /\ op_taint tu (FST ops) = {} /\
    eval_operand (FST (SND ops)) u = SOME (n2w (B+posN)) /\
    op_prov Gu (FST (SND ops)) = op_prov G (Var source) /\ op_taint tu (FST (SND ops)) = {} /\
    (?z. FST (SND ops) = Var z /\ abi_decode_ptr_window Gu tu u z (n2w (B+posN)) (L-posN)) /\
    fresh_vars_wrt ceiling u /\ ~u.vs_halted /\ allocas_from lower u /\
    u.vs_current_bb = child.cs_current_bb /\ u.vs_inst_idx = LENGTH child.cs_current_insts /\
    u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
    u.vs_alloca_next = s.vs_alloca_next /\
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\ tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\ op_taint tu (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG)
                  (s,G,tn) [] (OK u,Gu,tu))
Proof
  strip_tac >>
  qhdtm_assum `abi_malformed_entry` (strip_assume_tac o REWRITE_RULE [abi_malformed_entry_def]) >>
  `B+L < dimword (:256) /\ d+32+j*mem_sz < dimword (:256) /\ mem_sz < dimword (:256)` by
    (fs[abi_malformed_allocated_window_def] >> decide_tac) >>
  `not_fresh_at sa source /\ not_fresh_at sa root /\
   abi_decoder_operand_live sa.cs_next_var hi` by fs[calldata_operand_live_not_fresh] >>
  `?v Gv tv.
     v = (s with <| vs_vars := v.vs_vars; vs_inst_idx := LENGTH sg.cs_current_insts |>) /\
     v.vs_current_bb = sg.cs_current_bb /\ fresh_vars_wrt ceiling v /\
     posN <= L /\ p <= posN /\ eval_operand pos v = SOME (n2w (B+posN)) /\
     abi_decoder_operand_live sg.cs_next_var pos /\ op_prov Gv pos = op_prov G (Var source) /\ op_taint tv pos = {} /\
     (!x. not_fresh_at sa x ==>
       lookup_var x v = lookup_var x s /\ FLOOKUP Gv x = FLOOKUP G x /\
       FLOOKUP tv.t_var x = FLOOKUP tn.t_var x /\ op_taint tv (Var x) = op_taint tn (Var x)) /\
     tv.t_mem = tn.t_mem /\ tv.t_stor = tn.t_stor /\ tv.t_trans = tn.t_trans /\ tv.t_imm = tn.t_imm /\
     (!D explicit. gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG)
                    (s,G,tn) [] (OK v,Gv,tv))` by
    (Cases_on `dec_info_needs_offset di` >>
     qpat_x_assum `if _ then _ else _` mp_tac >> pure_asm_rewrite_tac[COND_CLAUSES] >> strip_tac
     >- (`B+p+32+delta <= B+L` by
           (mp_tac (Q.INST [`sz` |-> `0:num`, `H` |-> `B+L`, `data_base` |-> `B+p+32`]
              abi_array_pointer_check_bounds) >> fs[]) >>
         `p <= L /\ B+p < dimword (:256)` by decide_tac >>
         `?b sz. FLOOKUP G source = SOME (b,sz) /\
             b <= B+p /\ B+L <= b+sz /\ 0 < sz` by
           (gvs[abi_decode_ptr_window_def,ptr_covers_def,w2n_n2w,LESS_MOD] >>
            qexistsl_tac [`b`,`sz'`] >> simp[] >> decide_tac) >>
         Cases_on `data` >> Cases_on `hi` >>
         fs[op_prov_def,abi_decode_end_operand_def] >>
         rename1 `emit_op ADD [Var data;off] sa = _` >>
         rename1 `compile_abi_decode_ptr_bound pos (Var data) (Var hi) sb = _` >>
         `lookup_var data s = SOME (n2w (B+p+32)) /\ lookup_var hi s = SOME (n2w (B+L)) /\
          not_fresh_at sa data /\ not_fresh_at sa hi` by
           fs[eval_operand_def,calldata_operand_live_not_fresh] >>
         `abi_decode_end_operand G tn (Var data) (Var hi) /\ b <= B+p+32` by
           (simp[abi_decode_end_operand_def,op_prov_def] >> decide_tac) >>
         `(B+p+32)+delta <= B+L` by decide_tac >>
         `op_prov G off = NONE` by simp[op_prov_def] >>
         drule_all_then (qx_choosel_then [`v`,`Gv`,`tv`] strip_assume_tac o SPEC_ALL) indexed_pass_indirect_cut_mode >>
         `v.vs_current_bb = sg.cs_current_bb` by
           (qpat_assum `v = s with <|vs_vars := v.vs_vars; vs_inst_idx := _|>`
              (fn th => once_rewrite_tac[th]) >> simp[]) >>
         qexistsl [`v`,`Gv`,`tv`] >> fs[op_prov_def,AC ADD_ASSOC ADD_COMM] >> decide_tac)
     >> qexistsl [`s`,`G`,`tn`] >> simp[gas_origin_ptr_path_rules] >>
        qpat_x_assum `s.vs_inst_idx = _` (rewrite_tac o single o SYM) >> simp[] >> decide_tac) >>
  `v.vs_labels = s.vs_labels /\ v.vs_inst_idx = LENGTH sg.cs_current_insts /\
   ~v.vs_halted /\ allocas_from lower v` by
    ((qpat_assum `v = s with <|vs_vars := v.vs_vars; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac[th]) >> simp[allocas_from_def] >> (gvs[allocas_from_def]))) >>
  `lookup_var root v = SOME (n2w d)` by
    (qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `root` mp_tac) >>
     simp[GSYM eval_operand_def]) >>
  `ptr_covers Gv tv root v outsz` by
    (irule ptr_covers_frame >> qexistsl [`G`,`s`,`tn`] >> simp[] >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `root` mp_tac) >> simp[]) >>
  `eval_operand idx v = SOME (n2w j) /\ op_prov Gv idx = NONE /\ op_taint tv idx = {}` by
    (`!x. not_fresh_at sa x ==>
        lookup_var x v = lookup_var x s /\ FLOOKUP Gv x = FLOOKUP G x /\
        op_taint tv (Var x) = op_taint tn (Var x)` by metis_tac[] >>
     drule indexed_pass_operand_frame >>
     disch_then (qspec_then `idx` mp_tac) >> simp[]) >>
  `abi_decoder_operand_live sg.cs_next_var idx` by metis_tac[abi_decoder_operand_live_mono] >>
  `not_fresh_at sg root` by fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
  drule indexed_destination_structure >> strip_tac >>
  `allocas_below_fmp v = allocas_below_fmp s` by
    (qpat_assum `v = s with <|vs_vars := v.vs_vars; vs_inst_idx := _|>` (fn th => once_rewrite_tac[th]) >>
     simp[allocas_below_fmp_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp v` by metis_tac[] >>
  drule_all_then (qx_choosel_then [`raw`,`u`,`Gu`,`tu`,`q`] strip_assume_tac o SPEC_ALL) indexed_pass_destination_cut_mode >>
  `u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH child.cs_current_insts|>` by
    (qpat_assum `u = raw with vs_inst_idx := _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `raw = v with vs_vars := raw.vs_vars` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `v = s with <|vs_vars := v.vs_vars; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `!x. not_fresh_at sa x ==>
     lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
     FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\ op_taint tu (Var x) = op_taint tn (Var x)` by
    (gen_tac >> strip_tac >>
     `not_fresh_at sg x` by fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at sg x ==> _` (qspec_then `x` mp_tac) >> simp[]) >>
  `u.vs_labels = v.vs_labels` by
    (qpat_assum `u = raw with vs_inst_idx := _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `raw = v with vs_vars := raw.vs_vars` (fn th => once_rewrite_tac[th]) >> simp[]) >>
  `!x. not_fresh_at sg x ==>
        lookup_var x u = lookup_var x v /\ FLOOKUP Gu x = FLOOKUP Gv x /\
        op_taint tu (Var x) = op_taint tv (Var x)` by metis_tac[] >>
  drule indexed_pass_operand_frame >>
  disch_then (fn th => qspec_then `idx` mp_tac th >> qspec_then `pos` mp_tac th) >>
  simp[] >> rpt strip_tac >>
  `abi_decoder_operand_live child.cs_next_var idx /\
   abi_decoder_operand_live child.cs_next_var pos /\ sa.cs_next_var <= child.cs_next_var` by
    metis_tac[abi_decoder_operand_live_mono, LESS_EQ_TRANS] >>
  `abi_malformed_entry H ctx func cenv cx es child child_sites dstid live
       (Lit 0w) hi pos (SND (SND ops)) B L xs posN (d+32+j*mem_sz) mem_sz u /\
   abi_malformed_resource_post ctx func cenv cx es sa.cs_next_var sites dstid s u` by
    (`!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s` by metis_tac[] >>
     `eval_operand pos u = SOME (n2w (B+posN))` by simp[] >>
     MATCH_MP_TAC indexed_pass_child_entry >> metis_tac[]) >>
  `ptr_covers Gu tu root u outsz` by
    (irule ptr_covers_frame >> qexistsl [`G`,`s`,`tn`] >> simp[] >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `root` mp_tac) >> simp[]) >>
  `abi_decode_ptr_window Gu tu u source (n2w (B+p)) (L-p)` by
    (irule abi_decode_ptr_window_frame >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `source` strip_assume_tac) >>
     metis_tac[]) >>
  `FLOOKUP Gu source = FLOOKUP G source` by metis_tac[] >>
  `p <= posN /\ posN <= L /\ B+p < dimword (:256) /\ B+posN < dimword (:256)`
    by decide_tac >>
  `eval_operand pos u = SOME (n2w (B+posN)) /\
   op_prov Gu pos = op_prov G (Var source) /\ op_taint tu pos = {}` by metis_tac[] >>
  `?z. pos = Var z /\ abi_decode_ptr_window Gu tu u z (n2w (B+posN)) (L-posN)` by
    (Cases_on `pos` >>
     gvs[abi_decode_ptr_window_def, ptr_covers_def, op_prov_def, eval_operand_def, lookup_var_def, w2n_n2w, LESS_MOD] >>
     rpt (conj_tac >- decide_tac) >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu)` by
    (rpt gen_tac >>
     qpat_x_assum `!D explicit. gas_origin_ptr_path retaint _ (s,G,tn) [] (OK v,Gv,tv)`
       (qspecl_then [`D`,`explicit`] mp_tac) >>
     qpat_x_assum `!D explicit. gas_origin_ptr_path retaint _ (v,Gv,tv) [] (OK u,Gu,tu)`
       (qspecl_then [`D`,`explicit`] mp_tac) >>
     rpt disch_tac >>
     pop_assum (fn a => pop_assum (fn b =>
       POP_ASSUM_LIST kall_tac >> mp_tac a >> mp_tac b)) >>
     metis_tac[gas_origin_ptr_path_append,APPEND]) >>
  `s.vs_current_bb = child.cs_current_bb` by
    (`v.vs_current_bb = s.vs_current_bb` by
       (qpat_assum `v = s with <|vs_vars := v.vs_vars; vs_inst_idx := _|>`
          (fn th => once_rewrite_tac[th]) >> simp[]) >>
     fs[same_blocks_def]) >>
  `u.vs_current_bb = child.cs_current_bb /\ u.vs_inst_idx = LENGTH child.cs_current_insts /\
   u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
   u.vs_alloca_next = s.vs_alloca_next /\ u.vs_accounts = s.vs_accounts /\
   u.vs_transient = s.vs_transient /\ u.vs_call_ctx = s.vs_call_ctx /\
   u.vs_immutables = s.vs_immutables` by
    (qpat_assum `u = s with <|vs_vars := u.vs_vars; vs_inst_idx := _|>`
       (fn th => once_rewrite_tac[th]) >> simp[]) >>
  qpat_x_assum `u = raw with vs_inst_idx := _` kall_tac >>
  `allocas_from lower u` by
    (rewrite_tac[allocas_from_def] >>
     qpat_assum `u.vs_allocas = s.vs_allocas` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `allocas_from lower s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  qexistsl [`u`,`Gu`,`tu`] >> gvs[]
QED

Theorem malformed_indexed_pass_joint:
  abi_malformed_entry H ctx func cenv cx es sa sites dstid live
    (Lit 0w) hi (Var source) (Var root) B L xs p d outsz s /\
  abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
  abi_decode_end_operand G tn (Var source) hi /\
  ptr_covers G tn root s outsz /\
  FST ops = idx /\ FST (SND ops) = pos /\
  abi_decode_indexed_address (Var root) idx mem_sz sg = (SND (SND ops),child) /\
  (if dec_info_needs_offset di then
     emit_op ADD [data;off] sa = (pos,sb) /\
     compile_abi_decode_ptr_bound pos data hi sb = ((),sg) /\
     fn_has_code sa sg func /\
     eval_operand data s = SOME (n2w (B+p+32)) /\ eval_operand off s = SOME (n2w delta) /\
     abi_decoder_operand_live sa.cs_next_var data /\
     B+p+32 < dimword (:256) /\ delta < dimword (:256) /\
     ~(w2n (n2w (B+p+32+delta) : bytes32) < B+p+32 \/
       B+L < w2n (n2w (B+p+32+delta) : bytes32)) /\
     op_prov G data = op_prov G (Var source) /\ op_taint tn data = {} /\
     op_prov G off = NONE /\ op_taint tn off = {} /\
     posN = p+32+delta
   else sg = sa /\ posN = p+32+j*stride /\ posN <= L /\
     eval_operand pos s = SOME (n2w (B+posN)) /\ abi_decoder_operand_live sa.cs_next_var pos /\
     op_prov G pos = op_prov G (Var source) /\ op_taint tn pos = {}) /\
  eval_operand idx s = SOME (n2w j) /\ abi_decoder_operand_live sa.cs_next_var idx /\
  op_prov G idx = NONE /\ op_taint tn idx = {} /\
  32 + j*mem_sz + mem_sz <= outsz /\ child_sites SUBSET sites /\
  sa.cs_next_var <= sg.cs_next_var /\ sg.cs_next_var <= ceiling.cs_next_var /\
  child.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  fn_has_code sg child func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lower s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?u Gu tu q.
    abi_malformed_entry H ctx func cenv cx es child child_sites dstid live
      (Lit 0w) hi (FST (SND ops)) (SND (SND ops)) B L xs posN (d+32+j*mem_sz) mem_sz u /\
    abi_malformed_resource_post ctx func cenv cx es sa.cs_next_var sites dstid s u /\
    abi_decode_ptr_window Gu tu u source (n2w (B+p)) (L-p) /\ ptr_covers Gu tu root u outsz /\
    SND (SND ops) = Var q /\ ptr_covers Gu tu q u mem_sz /\
    eval_operand (SND (SND ops)) u = SOME (n2w (d+32+j*mem_sz)) /\
    eval_operand (FST ops) u = SOME (n2w j) /\
    abi_decoder_operand_live child.cs_next_var (FST ops) /\
    op_prov Gu (FST ops) = NONE /\ op_taint tu (FST ops) = {} /\
    eval_operand (FST (SND ops)) u = SOME (n2w (B+posN)) /\
    op_prov Gu (FST (SND ops)) = op_prov G (Var source) /\ op_taint tu (FST (SND ops)) = {} /\
    (?z. FST (SND ops) = Var z /\ abi_decode_ptr_window Gu tu u z (n2w (B+posN)) (L-posN)) /\
    fresh_vars_wrt ceiling u /\ ~u.vs_halted /\ allocas_from lower u /\
    u.vs_current_bb = child.cs_current_bb /\ u.vs_inst_idx = LENGTH child.cs_current_insts /\
    u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
    u.vs_alloca_next = s.vs_alloca_next /\
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\ tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      FLOOKUP tu.t_var x = FLOOKUP tn.t_var x /\ op_taint tu (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lower,explicit,ctx,func,PG)
                  (s,G,tn) [] (OK u,Gu,tu))
Proof
  ACCEPT_TAC (REWRITE_RULE []
    (Q.INST [`retaint` |-> `F`] malformed_indexed_pass_joint_mode))
QED
