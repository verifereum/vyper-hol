(* Relocation preserves a failing bounded memory aggregate head check. *)
Theory abiDecodeRejectComplexHead
Ancestors
  abiEncoder abiDecoderEmpty abiDecoderComplexHead abiDecoderReentry abiDecoderRange
  fragGasOriginPtr fragGasOrigin fragExec decodeStopReach decodeAbortBlock decodeAbortDefs
  ptrDiscipline emitHelper emitHelperProps compileEnv venomExecSemantics
  venomState venomInst venomExecProps venomLayout words finite_map arithmetic list rich_list
  abiDecodeValidMemberTraversal abiDecodePtrRead abiDecodePtrMemberFrame loweringStateRelDefs

val head_guard = ``[
  mk_inst id0 ADD [Var src;Lit (n2w k)] [endp];
  mk_inst id1 GT [Var endp;Var hi] [past];
  mk_inst id2 ISZERO [Var past] [ok];
  mk_inst id3 ASSERT [Var ok] []]``;

Theorem complex_end_guard_code[local]:
  abi_decode_complex_end_guard (Var src) (Var hi) k sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) ==>
  ?id0 id1 id2 id3 endp past ok.
    sb.cs_current_insts = sa.cs_current_insts ++ ^head_guard /\
    sb.cs_current_bb = sa.cs_current_bb /\
    ALL_DISTINCT [src;endp;past;ok] /\ ALL_DISTINCT [hi;endp;past;ok]
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_complex_end_guard _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [abi_decode_complex_end_guard_def, compile_abi_decode_end_check_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[] >>
  map_every (fn n => qexists_tac `sa.cs_next_id + ^(numSyntax.term_of_int n)`) [0,1,2,3] >>
  map_every (fn n => qexists_tac `STRING #"%" (toString (sa.cs_next_var + ^(numSyntax.term_of_int n)))`) [0,1,2] >>
  fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
    ALL_DISTINCT, ASCIInumbersTheory.toString_inj, APPEND_ASSOC] >>
  rpt conj_tac >> first_x_assum irule >> simp[]
QED

Theorem complex_end_guard_pure_revert[local]:
  ALL_DISTINCT [src;endp;past;ok] /\ ALL_DISTINCT [hi;endp;past;ok] /\
  lookup_var src s = SOME p /\ lookup_var hi s = SOME h /\
  w2n (p + n2w k : bytes32) > w2n h ==>
  pure_decode_run (^head_guard ++ rest) s
Proof
  simp[ALL_DISTINCT, lookup_var_def] >> strip_tac >> gvs[] >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
    [Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
     operand_only_opcode_def, mk_inst_def, step_inst_base_opcode_eqs,
     exec_pure1_def, exec_pure2_def, bool_to_word_def,
     eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]))
QED

Theorem complex_end_guard_stop[local]:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  (!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb) /\
  DROP s.vs_inst_idx bb.bb_instructions = ^head_guard ++ rest /\
  ALL_DISTINCT [src;endp;past;ok] /\ ALL_DISTINCT [hi;endp;past;ok] /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  p <= cap /\ h <= cap /\ b+cap < 2 ** 254 /\ k < 2 ** 254 /\ h < p+k /\
  lookup_var src s = SOME (n2w (b+p)) /\ lookup_var hi s = SOME (n2w (b+h)) /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} ==>
  decode_stop G tn func s
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~(s.vs_inst_idx < LENGTH bb.bb_instructions /\
      MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD;ILOAD;SHA3])` by
    (strip_tac >>
     `EL s.vs_inst_idx bb.bb_instructions = mk_inst id0 ADD [Var src;Lit (n2w k)] [endp]` by
       (qpat_x_assum `DROP _ _ = _` mp_tac >>
        simp[Once rich_listTheory.DROP_CONS_EL]) >>
     fs[mk_inst_def]) >>
  `b+p+k < dimword (:256) /\ b+h < dimword (:256)` by
    (fs[dimword_def, dimindex_256] >> decide_tac) >>
  `w2n (n2w (b+p) + n2w k : bytes32) > w2n (n2w (b+h) : bytes32)` by
    (simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac) >>
  `decode_abort_prefix_at bb s` by
    (irule pure_decode_run_abort_prefix_at >>
     qpat_assum `DROP _ _ = _` (pure_once_rewrite_tac o single) >>
     drule_all complex_end_guard_pure_revert >> simp[]) >>
  simp_tac bool_ss [decode_stop_def, in_decode_abort_prefix_def, decode_prefix_reloc_ok_def] >>
  conj_tac >- (qexists_tac `bb` >> simp[]) >>
  conj_tac >| [ALL_TAC, metis_tac[]] >>
  qexists_tac `bb` >> asm_rewrite_tac [] >>
  map_every qx_gen_tac [`reloc`,`t`] >> strip_tac >>
  `reloc src = reloc hi /\ reloc hi+cap < 2 ** 254` by
    (conj_tac >-
       (qpat_assum `!u v b sz. _ ==> reloc u = reloc v`
          (qspecl_then [`src`,`hi`,`b`,`cap`] mp_tac) >> simp[]) >>
     qpat_assum `!v b sz. FLOOKUP G v = SOME (b,sz) ==> _ /\ _`
       (qspecl_then [`hi`,`b`,`cap`] mp_tac) >> simp[]) >>
  `lookup_var src t = SOME (n2w (reloc hi+p)) /\
   lookup_var hi t = SOME (n2w (reloc hi+h))` by
    (qpat_assum `!v. ~retpc_var func v /\ _ ==> _` (fn th =>
       map_every (fn nm => mp_tac (Q.SPEC nm th)) [`src`,`hi`]) >>
     asm_simp_tac (srw_ss()) [reloc_var_val_def] >>
     PURE_REWRITE_TAC [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC,
       WORD_ADD_SUB_SYM, WORD_SUB_REFL, WORD_ADD_0] >> simp[WORD_ADD_COMM]) >>
  `reloc hi+p+k < dimword (:256) /\ reloc hi+h < dimword (:256)` by
    (fs[dimword_def, dimindex_256] >> decide_tac) >>
  `w2n (n2w (reloc hi+p) + n2w k : bytes32) >
   w2n (n2w (reloc hi+h) : bytes32)` by
    (simp[word_add_n2w, w2n_n2w, LESS_MOD] >> decide_tac) >>
  drule_all (Q.INST [`s` |-> `t`] complex_end_guard_pure_revert) >> simp[]
QED

Theorem malformed_complex_end_guard_abort_mode:
  abi_decode_complex_end_guard (Var src) (Var hi) k sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ALL_DISTINCT (fn_labels func) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  p <= cap /\ h <= cap /\ b+cap < 2 ** 254 /\ k < 2 ** 254 /\ h < p+k /\
  lookup_var src s = SOME (n2w (b+p)) /\ lookup_var hi s = SOME (n2w (b+h)) /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all complex_end_guard_code >>
  disch_then (qx_choosel_then [`id0`,`id1`,`id2`,`id3`,`endp`,`past`,`ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `fn_has_code sa sb func`
    (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
  asm_rewrite_tac [IS_PREFIX_APPEND] >>
  disch_then (qx_choose_then `bb` (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `rest` assume_tac))) >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
   DROP s.vs_inst_idx bb.bb_instructions = ^head_guard ++ rest` by
    (conj_tac >- simp[] >>
     qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >>
     pure_rewrite_tac [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, APPEND] >> REFL_TAC) >>
  `!blk. MEM blk func.fn_blocks /\ blk.bb_label = s.vs_current_bb ==> blk = bb` by
    (rpt strip_tac >>
     `lookup_block s.vs_current_bb func.fn_blocks = SOME blk` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  drule_all complex_end_guard_stop >> strip_tac >>
  drule_all decode_stop_at_block >> strip_tac >>
  mp_tac (Q.INST [`tb` |-> `bb`, `fuel` |-> `0`]
    decode_abort_prefix_block_replay) >> simp[] >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run retaint 0 ctx func PG G tn s` >>
  rename1 `ghost_run retaint 0 ctx func PG G tn s = (H,z)` >>
  `post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
   post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  qexistsl_tac [`post`,`H`,`z`] >> simp[] >>
  rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
  qexists_tac `0` >> simp[]
QED

Theorem malformed_complex_end_guard_abort:
  abi_decode_complex_end_guard (Var src) (Var hi) k sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  ALL_DISTINCT (fn_labels func) /\
  FLOOKUP G src = SOME (b,cap) /\ FLOOKUP G hi = SOME (b,cap) /\ 0 < cap /\
  p <= cap /\ h <= cap /\ b+cap < 2 ** 254 /\ k < 2 ** 254 /\ h < p+k /\
  lookup_var src s = SOME (n2w (b+p)) /\ lookup_var hi s = SOME (n2w (b+h)) /\
  ~retpc_var func src /\ ~retpc_var func hi /\
  op_taint tn (Var src) = {} /\ op_taint tn (Var hi) = {} /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?post H z.
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (Abort Revert_abort post,H,z))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_complex_end_guard_abort_mode))
QED

Theorem malformed_complex_end_guard_pass:
  abi_decode_complex_end_guard (Var src) (Var hi) k sa = ((),sb) /\
  abi_decoder_operand_live sa.cs_next_var (Var src) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\ fn_has_code sa sb func /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s src (n2w p) (h-p) /\
  abi_decode_end_operand G tn (Var src) (Var hi) /\
  FLOOKUP G src = SOME (b,cap) /\ 0 < cap /\
  lookup_var hi s = SOME (n2w h) /\ p+k <= h /\ h < dimword (:256) /\
  sb.cs_next_var <= ceiling.cs_next_var /\ fresh_vars_wrt ceiling s /\
  ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?u H z.
    u = s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling u /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)) /\
    z.t_mem = tn.t_mem /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,H,z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand (Var src) s = SOME (n2w p) /\
   eval_operand (Var hi) s = SOME (n2w h)` by
    fs[abi_decode_ptr_window_def, eval_operand_def] >>
  `not_fresh_at sa src /\ not_fresh_at sa hi` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  `p < dimword (:256)` by decide_tac >>
  `w2n (n2w p : bytes32) + k <= w2n (n2w h : bytes32) /\
   w2n (n2w h : bytes32) - w2n (n2w p : bytes32) = h-p` by
    simp[w2n_n2w, LESS_MOD] >>
  drule_all abi_decode_complex_end_guard_reentry >>
  disch_then (qx_choose_then `raw` strip_assume_tac) >>
  `abi_decode_ptr_window G tn s src (n2w p)
     (w2n (n2w h : bytes32) - w2n (n2w p : bytes32))` by simp[] >>
  drule_all allocated_complex_end_guard_origin >>
  disch_then (qspec_then `PG` (qx_choosel_then [`H`,`z`] strip_assume_tac)) >>
  qexistsl_tac [`raw with vs_inst_idx := LENGTH sb.cs_current_insts`,`H`,`z`] >>
  conj_tac >-
    (qpat_assum `raw = s with vs_vars := _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     simp[]) >>
  fs[fresh_vars_wrt_def, lookup_var_def]
QED
