(* Joint navigation through the dynamic member head of a malformed aggregate. *)
Theory abiDecodeRejectMemberOffset
Ancestors
  abiDecodePtrHead abiDecodePtrRead abiDecoderRange abiDecoderMemberBound
  abiDecodePtrMemberFrame abiEncoder emitHelper emitHelperProps compileEnv
  exprLoweringProps exprSimAccounts loweringStateRelDefs fragExec
  fragExecMem fragGasCopySeqLiftProps fragGasOriginPtr fragGasOrigin
  stmtReasonLitFragMemory instMemFrontier decodeStopReach decodeAbortBlock fragGasOriginPtrDead
  decodeAbortDefs ptrSafeRun ptrDiscipline unitShapeDefs unitTransformDefs
  stateFrame bodyPtrDefs memSafeRun fragGasSeqPtr contextCodegenRel codegenRel
  venomExecSemantics venomExecProps venomInst venomState words arithmetic list rich_list finite_map
  abiDecoderReentry abiDecoderReentryPointer abiDecoderContract compileAllocaProvenance

val member_suffix = ``
  [mk_inst id0 ADD [Var parent; Var offset] [child];
   mk_inst id1 LT [Var child; Var parent] [under];
   mk_inst id2 GT [Var child; Var hi] [over];
   mk_inst id3 OR [Var under; Var over] [bad];
   mk_inst id4 ISZERO [Var bad] [ok];
   mk_inst id5 ASSERT [Var ok] []]``;

Triviality malformed_member_offset_emits:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\ parent <> hi ==>
  ?addr c1 offset c2 child under over bad ok id0 id1 id2 id3 id4 id5.
    emit_op ADD [Var parent; Lit (n2w off)] sa = (addr,c1) /\
    emit_op MLOAD [addr] c1 = (Var offset,c2) /\
    out = Var child /\
    same_blocks c2 sb /\ c2.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = c2.cs_current_insts ++ ^member_suffix /\
    offset = STRING #"%" (toString (sa.cs_next_var + 1)) /\
    ALL_DISTINCT [parent;hi;offset;child;under;over;bad;ok]
Proof
  simp[compile_getelemptr_abi_def, compile_abi_dec_addr_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  `!i. parent <> STRING #"%" (toString (sa.cs_next_var + i)) /\
       hi <> STRING #"%" (toString (sa.cs_next_var + i))` by
    fs[not_fresh_at_def] >>
  rename1 `emit_op ADD [Var parent; offset_val] c2 = (actual_ptr,mid)` >>
  qpat_x_assum `actual_ptr = out` SUBST_ALL_TAC >>
  qpat_x_assum `compile_abi_decode_ptr_bound _ _ _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [compile_abi_decode_ptr_bound_def, comp_bind_def] >>
  Cases_on `emit_op LT [out;Var parent] mid` >> simp[] >>
  rename1 `emit_op LT [out;Var parent] mid = (under,c3)` >>
  Cases_on `emit_op GT [out;Var hi] c3` >> simp[] >>
  rename1 `emit_op GT [out;Var hi] c3 = (over,c4)` >>
  Cases_on `emit_op OR [under;over] c4` >> simp[] >>
  rename1 `emit_op OR [under;over] c4 = (bad,c5)` >>
  Cases_on `emit_op ISZERO [bad] c5` >> simp[] >>
  strip_tac >>
  imp_res_tac emitted_insts_emit_op >>
  imp_res_tac emitted_insts_emit_void >>
  imp_res_tac emit_op_extends >> imp_res_tac emit_void_extends >>
  fs[same_blocks_def] >>
  map_every (fn n => qexists_tac
    `STRING #"%" (toString (sa.cs_next_var + ^(numSyntax.term_of_int n)))`) [3,4,5,6] >>
  map_every (fn n => qexists_tac `sa.cs_next_id + ^(numSyntax.term_of_int n)`)
    [2,3,4,5,6,7] >>
  qpat_assum `!i. parent <> _ /\ hi <> _`
    (fn th => map_every (fn n => strip_assume_tac (Q.SPEC n th))
      [`1`,`2`,`3`,`4`,`5`,`6`]) >>
  asm_simp_tac (srw_ss()) [ASCIInumbersTheory.toString_inj, GSYM APPEND_ASSOC,
    AC ADD_COMM ADD_ASSOC] >>
  rpt conj_tac >> ONCE_REWRITE_TAC [ADD_COMM] >> first_assum ACCEPT_TAC
QED

(* The offset word is read through the ordinary pointer rules. The failing
   arithmetic begins a relocation-stable stop at the following instruction. *)
Theorem malformed_dynamic_member_offset_cut_mode:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w (b+p)) (h-p) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\
  FLOOKUP G parent = SOME (b,cap) /\ 0 < cap /\ h <= cap /\ b+cap < dimword (:256) /\
  lookup_var hi s = SOME (n2w (b+h)) /\ p+off+32 <= h /\ b+h <= s.vs_alloca_next /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\
  ~retpc_var func parent /\ ~retpc_var func hi /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  h < p + w2n (mload (b+p+off) s) ==>
  ?stop H tn1 post J tn2.
    decode_stop H tn1 func stop /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK stop,H,tn1)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort post,J,tn2)) /\
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lookup_var parent s = SOME (n2w (b+p))` by fs[abi_decode_ptr_window_def] >>
  `b+p < dimword (:256) /\ b+h < dimword (:256)` by decide_tac >>
  `w2n (n2w (b+p):bytes32) = b+p /\
   w2n (n2w (b+h):bytes32) = b+h` by simp[w2n_n2w, LESS_MOD] >>
  `parent <> hi` by (strip_tac >> gvs[] >> decide_tac) >>
  drule_all malformed_member_offset_emits >>
  disch_then (qx_choosel_then
    [`addr`,`c1`,`offset`,`c2`,`child`,`under`,`over`,`bad`,`ok`,`id0`,`id1`,`id2`,`id3`,`id4`,`id5`]
    (map_every assume_tac o CONJUNCTS)) >>
  `compile_abi_dec_addr (Var parent) (Lit (n2w off)) sa = (addr,c1)` by
    simp[compile_abi_dec_addr_def] >>
  `cs_extends sa c1 /\ cs_extends c1 c2` by metis_tac[emit_op_extends_next_var] >>
  `cs_extends c2 sb` by
    (irule cs_extends_same_block >> fs[same_blocks_def]) >>
  `fn_has_code sa c2 func /\ fn_has_code c2 sb func` by
    metis_tac[cs_extends_trans, fn_has_code_split] >>
  `eval_operand (Lit (n2w off)) s = SOME (n2w off) /\
   op_taint tn (Lit (n2w off)) = {} /\
   off+32 <= h-p /\ w2n (n2w (b+p):bytes32) + (h-p) < dimword (:256)` by
    (simp[eval_operand_def, op_taint_def] >> decide_tac) >>
  drule_all abi_decode_ptr_relative_load_mode >>
  qabbrev_tac `empty_dead = <|d_stor := K (K {}); d_trans := K (K {});
                              d_imm := K {}; d_ret := K {}|>` >>
  disch_then (qspecl_then [`retaint`,`PG`,`empty_dead`]
    (qx_choosel_then [`loaded`,`stop`,`H`,`tn1`] (map_every assume_tac o CONJUNCTS))) >>
  `w2n (n2w (b+p):bytes32) + off < dimword (:256) /\
   w2n (n2w (b+p):bytes32) + off + 32 <= s.vs_alloca_next` by
    (simp[] >> decide_tac) >>
  drule_all abi_decode_relative_load_mem_ok >> strip_tac >>
  `c2.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa c2` by
    (imp_res_tac inst_extends_emit_op >>
     metis_tac[inst_extends_trans, inst_extends_def]) >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
       isPREFIX (emitted_insts sa c2) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (drule_all (Q.INST [`sb` |-> `c2`] (SPEC_ALL fn_has_code_code)) >> simp[] >> metis_tac[]) >>
  `~retpc_var func offset` by
    (drule_all (Q.INST [`sb` |-> `c2`] (SPEC_ALL fn_has_code_code)) >>
     strip_tac >> imp_res_tac emitted_insts_emit_op >>
     `emitted_insts sa c2 = emitted_insts sa c1 ++ emitted_insts c1 c2` by
       (irule emitted_insts_append >> metis_tac[inst_extends_emit_op, inst_extends_def]) >>
     qabbrev_tac `ld = mk_inst c1.cs_next_id MLOAD [addr] [offset]` >>
     `emitted_insts c1 c2 = [ld]` by fs[Abbr `ld`] >>
     `MEM ld (fn_insts func)` by
       (qpat_assum `!i. MEM i (emitted_insts sa c2) ==> _` irule >>
        simp[MEM_APPEND]) >>
     strip_tac >>
     qpat_assum `retpc_shape_ok func`
       (mp_tac o Q.SPECL [`ld`,`offset`] o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
     simp[Abbr `ld`, mk_inst_def]) >>
  suspend "prefix"
QED

Resume malformed_dynamic_member_offset_cut_mode[prefix]:
  `emitted_insts sa c2 = emitted_insts sa c1 ++ emitted_insts c1 c2` by
    (irule emitted_insts_append >> metis_tac[inst_extends_emit_op, inst_extends_def]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
              i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts sa c2)` by
    (imp_res_tac emitted_insts_emit_op >> simp[is_terminator_def, mk_inst_def]) >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (emitted_insts sa c2)` by
    (imp_res_tac emitted_insts_emit_op >> simp[mk_inst_def]) >>
  `(ctx_has_dalloca ctx ==> !pre i post u.
     emitted_insts sa c2 = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
     dalloca_no_wrap i u /\
      (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u))` by
    (rpt strip_tac >>
     `MEM i (emitted_insts sa c2)` by simp[MEM_APPEND] >>
     `i.inst_opcode <> DALLOCA` suffices_by simp[] >>
     qpat_assum `EVERY (\i. i.inst_opcode <> DALLOCA) _`
       (mp_tac o REWRITE_RULE [EVERY_MEM]) >> simp[]) >>
  `s.vs_inst_idx + LENGTH (emitted_insts sa c2) = stop.vs_inst_idx` by
    (qpat_assum `c2.cs_current_insts = sa.cs_current_insts ++ _`
       (assume_tac o Q.AP_TERM `LENGTH`) >> fs[LENGTH_APPEND]) >>
  `!explicit. gas_origin_ptr_path retaint (empty_dead,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK stop,H,tn1)` by
    (gen_tac >>
     mp_tac (Q.INST [`D` |-> `empty_dead`, `explicit` |-> `explicit`,
       `code` |-> `emitted_insts sa c2`, `t` |-> `stop with vs_inst_idx := s.vs_inst_idx`,
       `G'` |-> `H`, `tn'` |-> `tn1`, `bb` |-> `bb`, `retaint` |-> `retaint`]
       (SPEC_ALL run_inst_seq_origin_ptr_lift)) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (mp_tac o CONJUNCT1) >>
     qpat_assum `s.vs_inst_idx + LENGTH (emitted_insts sa c2) = stop.vs_inst_idx`
       (fn th => simp_tac (srw_ss()) [th, venom_state_fupdfupds,
          combinTheory.o_DEF, venom_state_fupdselfid])) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK stop,H,tn1)` by
    (rpt gen_tac >> irule gas_origin_ptr_path_from_no_dead >>
     qpat_assum `!explicit. gas_origin_ptr_path retaint (empty_dead,_,_,_,_,_) _ [] _`
       (qspec_then `explicit` mp_tac) >> simp[Abbr `empty_dead`]) >>
  `allocas_from lo stop` by
    (pure_rewrite_tac [allocas_from_def] >>
     qpat_assum `stop.vs_allocas = s.vs_allocas` SUBST1_TAC >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp stop) /\
   stop.vs_immutables = s.vs_immutables` by
    (strip_tac >-
       (strip_tac >>
        `allocas_below_fmp s` by metis_tac[] >>
        `allocas_below_fmp (state_frame stop) = allocas_below_fmp stop /\
         allocas_below_fmp (state_frame (s with vs_inst_idx := stop.vs_inst_idx)) =
           allocas_below_fmp s` by simp[NoAsms, state_frame_def, allocas_below_fmp_def] >>
        metis_tac[]) >>
     qpat_assum `state_frame stop = _`
       (ACCEPT_TAC o SRULE [state_frame_def] o Q.AP_TERM `\st. st.vs_immutables`)) >>
  `lookup_block stop.vs_current_bb func.fn_blocks = SOME bb` by metis_tac[] >>
  `?tail. DROP stop.vs_inst_idx bb.bb_instructions = ^member_suffix ++ tail` by
    (qpat_assum `fn_has_code c2 sb func`
       (mp_tac o CONJUNCT2 o REWRITE_RULE [fn_has_code_def]) >>
     qpat_assum `sb.cs_current_insts = c2.cs_current_insts ++ _` SUBST1_TAC >>
     simp[NoAsms, IS_PREFIX_APPEND] >>
     disch_then (qx_choose_then `blk` (CONJUNCTS_THEN2 assume_tac
       (qx_choose_then `tail` assume_tac))) >>
     `blk = bb` by (fs[same_blocks_def] >> metis_tac[optionTheory.SOME_11]) >>
     qpat_x_assum `blk = bb` (SUBST_ALL_TAC o SYM) >>
     qexists_tac `tail` >>
     qpat_assum `stop.vs_inst_idx = LENGTH c2.cs_current_insts` SUBST1_TAC >>
     qpat_assum `blk.bb_instructions = _` (SUBST1_TAC o REWRITE_RULE [GSYM APPEND_ASSOC]) >>
     pure_rewrite_tac [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, APPEND] >> REFL_TAC) >>
  `!blk. MEM blk func.fn_blocks /\ blk.bb_label = stop.vs_current_bb ==> blk = bb` by
    (rpt strip_tac >>
     `lookup_block stop.vs_current_bb func.fn_blocks = SOME blk` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     metis_tac[optionTheory.SOME_11]) >>
  `FLOOKUP H parent = SOME (b,cap) /\ FLOOKUP H hi = SOME (b,cap) /\
   lookup_var parent stop = SOME (n2w (b+p)) /\
   lookup_var hi stop = SOME (n2w (b+h)) /\
   op_taint tn1 (Var hi) = {} /\ op_taint tn1 (Var parent) = {}` by
    (fs[abi_decode_ptr_window_def, ptr_covers_def, abi_decode_end_operand_def,
        op_prov_def] >> metis_tac[]) >>
  `loaded = offset` by metis_tac[operand_11] >>
  qpat_x_assum `loaded = offset` SUBST_ALL_TAC >>
  `FLOOKUP H offset = NONE /\ op_taint tn1 (Var offset) = {} /\
   lookup_var offset stop = SOME (mload (b+p+off) s) /\ ~retpc_var func offset` by
    (qpat_assum `op_prov H (Var offset) = NONE`
       (assume_tac o SRULE [op_prov_def]) >>
     qpat_assum `lookup_var offset stop = SOME (mload _ s)` mp_tac >>
     simp[AC ADD_ASSOC ADD_COMM] >> metis_tac[]) >>
  `p <= cap` by decide_tac >>
  `decode_stop H tn1 func stop` by
    (mp_tac (Q.INST [`G` |-> `H`, `tn` |-> `tn1`, `s` |-> `stop`,
       `code` |-> `^member_suffix`, `rest` |-> `tail`, `p_off` |-> `p`,
       `h_off` |-> `h`, `delta` |-> `mload (b+p+off) s`]
       abi_decode_member_bound_stop) >>
     impl_tac >- (rpt conj_tac >> simp[]) >>
     disch_then ACCEPT_TAC) >>
  suspend "exit"
QED

Resume malformed_dynamic_member_offset_cut_mode[exit]:
  drule_all decode_stop_at_block >> strip_tac >>
  mp_tac (Q.INST [`s` |-> `stop`, `tb` |-> `bb`, `fuel` |-> `0`]
    decode_abort_prefix_block_replay) >> simp[] >>
  disch_then (qx_choose_then `post` strip_assume_tac) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run retaint 0 ctx func PG H tn1 stop` >>
  rename1 `ghost_run retaint 0 ctx func PG H tn1 stop = (J,tn2)` >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
    (stop,H,tn1) [] (Abort Revert_abort post,J,tn2)` by
    (rpt gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >> simp[run_from_def] >>
     qexists_tac `0` >> simp[]) >>
  qexistsl_tac [`stop`,`H`,`tn1`,`post`,`J`,`tn2`] >> simp[] >>
  conj_tac
  >- metis_tac[gas_origin_ptr_path_append, APPEND_NIL] >>
  `post.vs_accounts = stop.vs_accounts /\ post.vs_transient = stop.vs_transient /\
   post.vs_call_ctx = stop.vs_call_ctx /\ post.vs_immutables = stop.vs_immutables` by
    (qpat_assum `post = revert_state _` (once_rewrite_tac o single) >>
     simp[revert_state_def, set_returndata_def]) >>
  simp[]
QED
Finalise malformed_dynamic_member_offset_cut_mode

Theorem malformed_dynamic_member_offset_cut:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w (b+p)) (h-p) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\
  FLOOKUP G parent = SOME (b,cap) /\ 0 < cap /\ h <= cap /\ b+cap < dimword (:256) /\
  lookup_var hi s = SOME (n2w (b+h)) /\ p+off+32 <= h /\ b+h <= s.vs_alloca_next /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\
  ~retpc_var func parent /\ ~retpc_var func hi /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  h < p + w2n (mload (b+p+off) s) ==>
  ?stop H tn1 post J tn2.
    decode_stop H tn1 func stop /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK stop,H,tn1)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort post,J,tn2)) /\
    post.vs_accounts = s.vs_accounts /\ post.vs_transient = s.vs_transient /\
    post.vs_call_ctx = s.vs_call_ctx /\ post.vs_immutables = s.vs_immutables
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_dynamic_member_offset_cut_mode)
QED

Theorem malformed_dynamic_member_offset_pass_mode[local]:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w p) (h-p) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\
  FLOOKUP G parent = SOME (b,cap) /\ 0 < cap /\
  lookup_var hi s = SOME (n2w h) /\ h < dimword (:256) /\
  p+off+32 <= h /\ p+off+32 <= s.vs_alloca_next /\
  abi_decoder_operand_live sa.cs_next_var (Var parent) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  fresh_vars_wrt ceiling s /\ sb.cs_next_var <= ceiling.cs_next_var /\
  p + w2n (mload (p+off) s) <= h ==>
  ?r H z y. out = Var y /\
    eval_operand out r = SOME (n2w (p+w2n (mload (p+off) s))) /\
    op_taint z out = {} /\ op_prov H out = op_prov G (Var parent) /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
    r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling r /\
    z.t_mem = tn.t_mem /\ z.t_stor = tn.t_stor /\ z.t_trans = tn.t_trans /\ z.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
       FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK r,H,z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `p < dimword (:256) /\ p+off < dimword (:256) /\
   p+w2n (mload (p+off) s) < dimword (:256)` by decide_tac >>
  `eval_operand (Var parent) s = SOME (n2w p) /\
   eval_operand (Var hi) s = SOME (n2w h)` by fs[abi_decode_ptr_window_def, eval_operand_def] >>
  `abi_decode_source_opcode MLOAD /\
   abi_decoder_operand_live sa.cs_next_var (Lit 0w) /\
   eval_operand (Lit 0w) s = SOME (n2w 0) /\
   abi_decode_load MLOAD (n2w (0+(p+off)) : bytes32) s = n2w (w2n (mload (p+off) s))` by
    simp[abi_decode_source_opcode_def, abi_decoder_operand_live_def, eval_operand_def,
      abi_decode_load_def, abi_decode_source_def, w2n_n2w, LESS_MOD] >>
  Q.SUBGOAL_THEN `?raw. run_inst_seq (emitted_insts sa sb) s = OK raw /\
    eval_operand out raw = SOME (n2w (p+w2n (mload (p+off) s))) /\
    fresh_vars_wrt ceiling raw` (qx_choose_then `raw` strip_assume_tac)
  >- (drule abi_decoder_member_pointer_reentry >>
      disch_then (drule_at (Pat `eval_operand (Var parent) s = _`)) >>
      disch_then (qspecl_then [`0`,`w2n (mload (p+off) s)`,`ceiling`] mp_tac) >>
      simp[] >>
      impl_tac >- (qexists_tac `h` >> fs[AC ADD_COMM ADD_ASSOC, LESS_MOD]) >>
      disch_then (qx_choose_then `raw` strip_assume_tac) >>
      qexists_tac `raw` >> fs[AC ADD_COMM ADD_ASSOC]) >>
  `not_fresh_at sa parent /\ not_fresh_at sa hi` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  `abi_decode_ptr_window G tn s parent (n2w p)
     (w2n (n2w h : bytes32) - w2n (n2w p : bytes32)) /\
   off+32 <= w2n (n2w h : bytes32) - w2n (n2w p : bytes32) /\
   w2n (n2w p : bytes32)+off+32 <= s.vs_alloca_next` by
    (simp[w2n_n2w, LESS_MOD] >> decide_tac) >>
  drule_all abi_decode_getelemptr_success_origin_mode >>
  disch_then (qspecl_then [`retaint`,`PG`] (qx_choosel_then [`y`,`H`,`z`] strip_assume_tac)) >>
  `parent <> hi` by (strip_tac >> gvs[eval_operand_def, w2n_n2w, LESS_MOD] >> decide_tac) >>
  drule_all malformed_member_offset_emits >>
  disch_then (qx_choosel_then [`addr`,`c1`,`offset`,`c2`,`child`,`under`,`over`,
     `bad`,`ok`,`id0`,`id1`,`id2`,`id3`,`id4`,`id5`]
       (map_every assume_tac o CONJUNCTS)) >>
  `?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs` by
    (qabbrev_tac `add_inst = mk_inst id0 ADD [Var parent;Var offset] [child]` >>
     qexists_tac `add_inst` >>
     conj_tac >-
       (irule fn_has_code_current_member >> qexistsl_tac [`sa`,`sb`] >>
        simp[Abbr `add_inst`, MEM_APPEND]) >>
     fs[Abbr `add_inst`, mk_inst_def]) >>
  qexistsl_tac [`raw with vs_inst_idx := LENGTH sb.cs_current_insts`,`H`,`z`,`y`] >>
  simp[eval_operand_def, op_prov_def, lookup_var_def, fresh_vars_wrt_def] >>
  fs[eval_operand_def, op_prov_def, lookup_var_def, fresh_vars_wrt_def, AC ADD_ASSOC ADD_COMM] >>
  rpt conj_tac
  >- (goal_assum (drule_at Any) >> simp[]) >>
  qpat_assum `raw = s with vs_vars := _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp[]
QED

Theorem malformed_dynamic_member_offset_pass[local]:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w p) (h-p) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\
  FLOOKUP G parent = SOME (b,cap) /\ 0 < cap /\
  lookup_var hi s = SOME (n2w h) /\ h < dimword (:256) /\
  p+off+32 <= h /\ p+off+32 <= s.vs_alloca_next /\
  abi_decoder_operand_live sa.cs_next_var (Var parent) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  fresh_vars_wrt ceiling s /\ sb.cs_next_var <= ceiling.cs_next_var /\
  p + w2n (mload (p+off) s) <= h ==>
  ?r H z y. out = Var y /\
    eval_operand out r = SOME (n2w (p+w2n (mload (p+off) s))) /\
    op_taint z out = {} /\ op_prov H out = op_prov G (Var parent) /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
    r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    fresh_vars_wrt ceiling r /\
    z.t_mem = tn.t_mem /\ z.t_stor = tn.t_stor /\ z.t_trans = tn.t_trans /\ z.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
       FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK r,H,z))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_dynamic_member_offset_pass_mode)
QED

Theorem malformed_dynamic_member_offset_window_mode:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w p) (h-p) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\
  FLOOKUP G parent = SOME (b,cap) /\ 0 < cap /\ b+cap < 2 ** 254 /\
  lookup_var hi s = SOME (n2w h) /\ h < dimword (:256) /\
  p+off+32 <= h /\ h <= s.vs_alloca_next /\
  abi_decoder_operand_live sa.cs_next_var (Var parent) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  ~retpc_var func parent /\ ~retpc_var func hi /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  fresh_vars_wrt ceiling s /\ sb.cs_next_var <= ceiling.cs_next_var ==>
  (?r H z. r.vs_accounts = s.vs_accounts /\ r.vs_transient = s.vs_transient /\
    r.vs_immutables = s.vs_immutables /\ r.vs_call_ctx = s.vs_call_ctx /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort r,H,z)) \/
  (p + w2n (mload (p+off) s) <= h /\
    ?r H z y. out = Var y /\
      eval_operand out r = SOME (n2w (p+w2n (mload (p+off) s))) /\
      op_taint z out = {} /\ op_prov H out = op_prov G (Var parent) /\
      (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
      r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
      fresh_vars_wrt ceiling r /\
      z.t_mem = tn.t_mem /\ z.t_stor = tn.t_stor /\ z.t_trans = tn.t_trans /\ z.t_imm = tn.t_imm /\
      (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
        FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)) /\
      !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK r,H,z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `p + w2n (mload (p+off) s) <= h`
  >- (disj2_tac >> simp[] >>
      `p+off+32 <= s.vs_alloca_next` by decide_tac >>
      drule_all malformed_dynamic_member_offset_pass_mode >> simp[]) >>
  disj1_tac >>
  `p < dimword (:256)` by decide_tac >>
  `b <= p /\ h <= b+cap` by
    (qpat_assum `abi_decode_ptr_window G tn s parent _ _`
       (strip_assume_tac o REWRITE_RULE [abi_decode_ptr_window_def, ptr_covers_def]) >>
     gvs[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `not_fresh_at sa parent /\ not_fresh_at sa hi` by
    fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def] >>
  `2 ** 254 < dimword (:256)` by simp[dimword_def, venomLayoutTheory.dimindex_256] >>
  `b + cap < dimword (:256)` by decide_tac >>
  mp_tac (Q.INST [`p` |-> `p-b`, `h` |-> `h-b`]
    (SPEC_ALL malformed_dynamic_member_offset_cut_mode)) >>
  `b+(p-b) = p /\ b+(h-b) = h /\ h-b-(p-b) = h-p` by decide_tac >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >>
  disch_then (qx_choosel_then [`stop`,`H`,`z`,`post`,`J`,`tf`] strip_assume_tac) >>
  qexistsl_tac [`post`,`J`,`tf`] >> simp[]
QED

Theorem malformed_dynamic_member_offset_window:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (out,sb) /\
  fn_has_code sa sb func /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent (n2w p) (h-p) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\
  FLOOKUP G parent = SOME (b,cap) /\ 0 < cap /\ b+cap < 2 ** 254 /\
  lookup_var hi s = SOME (n2w h) /\ h < dimword (:256) /\
  p+off+32 <= h /\ h <= s.vs_alloca_next /\
  abi_decoder_operand_live sa.cs_next_var (Var parent) /\
  abi_decoder_operand_live sa.cs_next_var (Var hi) /\
  ~retpc_var func parent /\ ~retpc_var func hi /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func /\
  fresh_vars_wrt ceiling s /\ sb.cs_next_var <= ceiling.cs_next_var ==>
  (?r H z. r.vs_accounts = s.vs_accounts /\ r.vs_transient = s.vs_transient /\
    r.vs_immutables = s.vs_immutables /\ r.vs_call_ctx = s.vs_call_ctx /\
    !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort r,H,z)) \/
  (p + w2n (mload (p+off) s) <= h /\
    ?r H z y. out = Var y /\
      eval_operand out r = SOME (n2w (p+w2n (mload (p+off) s))) /\
      op_taint z out = {} /\ op_prov H out = op_prov G (Var parent) /\
      (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM y i.inst_outputs) /\
      r = s with <|vs_vars := r.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
      fresh_vars_wrt ceiling r /\
      z.t_mem = tn.t_mem /\ z.t_stor = tn.t_stor /\ z.t_trans = tn.t_trans /\ z.t_imm = tn.t_imm /\
      (!x. not_fresh_at sa x ==> lookup_var x r = lookup_var x s /\
        FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)) /\
      !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK r,H,z))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_dynamic_member_offset_window_mode)
QED
