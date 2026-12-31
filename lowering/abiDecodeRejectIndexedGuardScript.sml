(* Rejection after an indexed offset read. *)
Theory abiDecodeRejectIndexedGuard
Ancestors
  exprSimAbiDecodeArrayRuntimeSetup abiDecoderAbortReentry abiDecoderVarSequence
  abiDecoderBytesBound abiDecoderArrayBound abiDecoderGuard abiDecoderComplexHead
  abiDecoderReentry exprSimAbiDecodeCompositePrefix bodyPtrBopScalarSeq stmtReasonLitFragMemory gasOutcomeFullCompose
  ptrDiscipline
  abiEncoder compileEnv emitHelper emitHelperProps exprLoweringProps venomState venomInst
  abiDecoderRange decodeStopReach decodeAbortBlock fragGasOriginPtr fragGasOrigin
  fragExec fragExecMem venomExecProps ptrSafeRun unitTransformDefs loweringStateRelDefs stateFrame
  words arithmetic rich_list pred_set finite_map

Theorem indexed_guard_suffix_shape[local]:
  emit_op ADD [src_data;off_val] sa = (child,sm) /\
  compile_abi_decode_ptr_bound child src_data hi sm = ((),sb) ==>
  inst_extends sa sb /\ sb.cs_current_bb = sa.cs_current_bb /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sa sb) /\
  ?B. bop_scalar_seq EMPTY {src_data;off_val;hi}
    (emitted_insts sa sb) B
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def,
       emitted_insts_def] >>
  strip_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[inst_extends_def, emitted_insts_def, DROP_LENGTH_APPEND] >>
  conj_tac >- simp[abi_decoder_reentry_opcode_def, mk_inst_def] >>
  ntac 6 (simp[Once bop_scalar_seq_def, mk_inst_def]) >> simp[]
QED

Theorem malformed_indexed_guard_revert_joint:
  (!R A code B G tn ctx lo s func bb raw PG.
    bop_scalar_seq R A code B /\
    (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    run_inst_seq code s = Abort Revert_abort raw ==>
    ?u G' tn'.
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
         (s,G,tn) [] (Abort Revert_abort u,G',tn'))) /\
  emit_op ADD [src_data;off_val] sa = (child,sm) /\
  compile_abi_decode_ptr_bound child src_data hi sm = ((),sb) /\
  hi <> Lit 0w /\
  eval_operand src_data s = SOME (n2w data_base) /\
  eval_operand off_val s = SOME (n2w delta) /\
  eval_operand hi s = SOME (n2w L) /\
  EVERY (abi_decoder_operand_live sa.cs_next_var) [src_data;off_val;hi] /\
  data_base < dimword(:256) /\ L < dimword(:256) /\
  (w2n (n2w (data_base+delta):bytes32) < data_base \/
   L < w2n (n2w (data_base+delta):bytes32)) /\
  (!op. MEM op [src_data;off_val;hi] ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all indexed_guard_suffix_shape >> strip_tac >>
  qabbrev_tac `clean = abi_decoder_prune_vars sa.cs_next_var s` >>
  `eval_operand src_data clean = SOME (n2w data_base) /\
   eval_operand off_val clean = SOME (n2w delta) /\
   eval_operand hi clean = SOME (n2w L) /\ fresh_vars_wrt sa clean` by
    fs[Abbr `clean`, abi_decoder_prune_eval, abi_decoder_prune_fresh] >>
  drule_all abi_decode_add_sequence >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sm) clean = OK mid` >>
  `eval_operand child mid = SOME (n2w (data_base+delta)) /\
   eval_operand src_data mid = SOME (n2w data_base) /\
   eval_operand hi mid = SOME (n2w L)` by
    (conj_tac >- simp[word_add_n2w] >> metis_tac[]) >>
  Q.SUBGOAL_THEN
    `w2n (n2w (data_base+delta):bytes32) < w2n (n2w data_base:bytes32) \/
     w2n (n2w L:bytes32) < w2n (n2w (data_base+delta):bytes32)`
    assume_tac >- fs[w2n_n2w] >>
  drule_all abi_decode_ptr_bound_revert >> strip_tac >>
  drule abi_decode_ptr_bound_extends >> strip_tac >>
  `?raw. run_inst_seq (emitted_insts sa sb) s = Abort Revert_abort raw` by
    (qunabbrev_tac `clean` >> drule_all run_inst_seq_emit_extend >>
     strip_tac >> metis_tac[abi_decoder_sequence_revert_reentry]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (qpat_assum `inst_extends sa sb` (assume_tac o REWRITE_RULE[inst_extends_def]) >>
     drule_all fn_has_code_code >> simp[] >> metis_tac[]) >>
  `!op. op IN {src_data;off_val;hi} ==>
        op_prov G op = NONE /\ op_taint tn op = {}` by
    (simp[] >> rpt strip_tac >> gvs[op_prov_def, op_taint_def]) >>
  qpat_x_assum `!R A code B G tn ctx lo s func bb raw PG. _` irule >>
  metis_tac[]
QED


val indexed_bound_suffix = ``
  [mk_inst id0 ADD [Var data; Var off] [next];
   mk_inst id1 LT [Var next; Var data] [under];
   mk_inst id2 GT [Var next; Var hi] [over];
   mk_inst id3 OR [Var under; Var over] [bad];
   mk_inst id4 ISZERO [Var bad] [ok];
   mk_inst id5 ASSERT [Var ok] []]``;

Triviality indexed_pointer_guard_code:
  emit_op ADD [Var data;Var off] sa = (child,sm) /\
  compile_abi_decode_ptr_bound child (Var data) (Var hi) sm = ((),sb) /\
  not_fresh_at sa data /\ not_fresh_at sa off /\ not_fresh_at sa hi /\
  ALL_DISTINCT [data;hi;off] ==>
  ?next under over bad ok id0 id1 id2 id3 id4 id5.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++ ^indexed_bound_suffix /\
    ALL_DISTINCT [data;hi;off;next;under;over;bad;ok]
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  map_every (fn n => qexists_tac
    `STRING #"%" (toString (sa.cs_next_var + ^(numSyntax.term_of_int n)))`) [0,1,2,3,4] >>
  map_every (fn n => qexists_tac `sa.cs_next_id + ^(numSyntax.term_of_int n)`) [0,1,2,3,4,5] >>
  fs[not_fresh_at_def, ASCIInumbersTheory.toString_inj, GSYM APPEND_ASSOC] >>
  rpt conj_tac >> first_x_assum irule >> decide_tac
QED

(* The end and data operands share a source site. The failing bound is
   stable under moving that site because the loaded displacement is scalar. *)
Theorem malformed_indexed_pointer_guard_revert_joint_mode:
  emit_op ADD [Var data;Var off] sa = (child,sm) /\
  compile_abi_decode_ptr_bound child (Var data) (Var hi) sm = ((),sb) /\
  not_fresh_at sa data /\ not_fresh_at sa off /\ not_fresh_at sa hi /\
  ALL_DISTINCT [data;hi;off] /\
  FLOOKUP G data = SOME (b,k) /\ FLOOKUP G hi = SOME (b,k) /\
  FLOOKUP G off = NONE /\ 0 < k /\ b+k < dimword (:256) /\
  dp <= k /\ hp <= k /\ hp < dp+w2n delta /\
  lookup_var data s = SOME (n2w (b+dp)) /\
  lookup_var hi s = SOME (n2w (b+hp)) /\ lookup_var off s = SOME delta /\
  ~retpc_var func data /\ ~retpc_var func hi /\ ~retpc_var func off /\
  op_taint tn (Var data) = {} /\ op_taint tn (Var hi) = {} /\ op_taint tn (Var off) = {} /\
  fn_has_code sa sb func /\ ALL_DISTINCT (fn_labels func) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all indexed_pointer_guard_code >> strip_tac >>
  drule_all fn_has_code_code >>
  disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 (strip_assume_tac o REWRITE_RULE [IS_PREFIX_APPEND]) kall_tac))) >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    ?tail. DROP s.vs_inst_idx bb.bb_instructions = ^indexed_bound_suffix ++ tail` by
    (simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb` by
    (rpt strip_tac >>
     `lookup_block s.vs_current_bb func.fn_blocks = SOME blk` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  `decode_stop G tn func s` by
    (mp_tac (Q.INST [`code` |-> `^indexed_bound_suffix`, `rest` |-> `tail`,
       `parent` |-> `data`, `offset` |-> `off`, `child` |-> `next`,
       `cap` |-> `k`, `p_off` |-> `dp`, `h_off` |-> `hp`]
       abi_decode_member_bound_stop) >> simp[]) >>
  drule_all decode_stop_at_block >> strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`, `fuel` |-> `0`] decode_abort_prefix_block_replay) >>
  simp[] >> disch_then (qx_choose_then `u` strip_assume_tac) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run retaint 0 ctx func PG G tn s` >>
  rename1 `ghost_run retaint 0 ctx func PG G tn s = (H,z)` >>
  qexistsl [`u`,`H`,`z`] >>
  `u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
   u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables` by
    (qpat_assum `u = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  simp[] >> rpt gen_tac >>
  irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
  qexists_tac `0` >> simp[]
QED

Theorem malformed_indexed_pointer_guard_revert_joint:
  emit_op ADD [Var data;Var off] sa = (child,sm) /\
  compile_abi_decode_ptr_bound child (Var data) (Var hi) sm = ((),sb) /\
  not_fresh_at sa data /\ not_fresh_at sa off /\ not_fresh_at sa hi /\
  ALL_DISTINCT [data;hi;off] /\
  FLOOKUP G data = SOME (b,k) /\ FLOOKUP G hi = SOME (b,k) /\
  FLOOKUP G off = NONE /\ 0 < k /\ b+k < dimword (:256) /\
  dp <= k /\ hp <= k /\ hp < dp+w2n delta /\
  lookup_var data s = SOME (n2w (b+dp)) /\
  lookup_var hi s = SOME (n2w (b+hp)) /\ lookup_var off s = SOME delta /\
  ~retpc_var func data /\ ~retpc_var func hi /\ ~retpc_var func off /\
  op_taint tn (Var data) = {} /\ op_taint tn (Var hi) = {} /\ op_taint tn (Var off) = {} /\
  fn_has_code sa sb func /\ ALL_DISTINCT (fn_labels func) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted ==>
  ?u G' tn'.
    u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort u,G',tn'))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_indexed_pointer_guard_revert_joint_mode))
QED
