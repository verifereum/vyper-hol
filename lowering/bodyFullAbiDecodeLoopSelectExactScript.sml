Theory bodyFullAbiDecodeLoopSelectExact
Ancestors
  bodyFullAbiDecodeLoopHeaderExact bodyFullAbiDecodeRelativeLoadExact[qualified]
  bodyFullAbiDecodeFiniteObserved abiDecodePtrHead abiDecodePtrMemberFrame
  abiDecoderRange abiDecoderReentry abiEncoder compileEnv emitHelper
  emitHelperProps exprLoweringProps decoderNavigationPtr[qualified] calldataDynOwned freshWrites
  decoderArraySetupPtr finite_map words list rich_list arithmetic
  venomState venomInst venomExecSemantics loweringStateRelDefs ptrDiscipline
  allocaFootprint fragExec fragExecMem fragGasPath fragGasOriginPtrLoop
  bodyPtrDefs decodeAbortDefs stmtReasonLitFragMemory compileAllocaProvenance
  fragGasCopySeqLiftProps instMemFrontier unitTransformDefs memSafeRun
  fragGasSeqPtr fragGasOriginPtr stateFrame allocasBelowFmpUpdatesProps instIdxIndep
  venomExecProps[qualified] unitShapeDefs

Theorem abi_decode_loop_select_segments[local]:
  compile_abi_decode_dyn_elem_ptr MLOAD (Lit 0w) head data hi asz sa =
    (child,sb) /\ hi <> Lit 0w ==>
  ?off cut cmp.
    emit_op MLOAD [head] sa = (off,cut) /\
    emit_op ADD [data;off] cut = (child,cmp) /\
    compile_abi_decode_ptr_bound child data hi cmp = ((),sb)
Proof
  strip_tac >> qhdtm_x_assum `compile_abi_decode_dyn_elem_ptr` mp_tac >>
  simp[compile_abi_decode_dyn_elem_ptr_def, compile_abi_dec_addr_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  pairarg_tac >> strip_tac >> gvs[] >> rpt (pairarg_tac >> gvs[]) >>
  metis_tac[]
QED

val select_suffix = ``
  [mk_inst cut.cs_next_id ADD [Var dp; Var offset] [child];
   mk_inst (cut.cs_next_id+1) LT [Var child; Var dp] [under];
   mk_inst (cut.cs_next_id+2) GT [Var child; Var ep] [over];
   mk_inst (cut.cs_next_id+3) OR [Var under; Var over] [bad];
   mk_inst (cut.cs_next_id+4) ISZERO [Var bad] [ok];
   mk_inst (cut.cs_next_id+5) ASSERT [Var ok] []]``;

Theorem loop_select_suffix_code[local]:
  emit_op MLOAD [head] sa = (Var offset,cut) /\
  emit_op ADD [Var dp; Var offset] cut = (child_src,cmp) /\
  compile_abi_decode_ptr_bound child_src (Var dp) (Var ep) cmp = ((),sb) /\
  not_fresh_at sa dp /\ not_fresh_at sa ep /\ dp <> ep ==>
  ?child under over bad ok. child_src = Var child /\
    ALL_DISTINCT [dp;ep;offset;child;under;over;bad;ok] /\
    cut.cs_next_id <= sb.cs_next_id /\
    sb.cs_current_insts = cut.cs_current_insts ++ ^select_suffix /\
    emitted_insts cmp sb = TL ^select_suffix
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def] >> rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  `!i. dp <> STRING #"%" (toString (sa.cs_next_var+i)) /\
       ep <> STRING #"%" (toString (sa.cs_next_var+i))` by
    fs[not_fresh_at_def] >>
  imp_res_tac emitted_insts_emit_op >> imp_res_tac emitted_insts_emit_void >>
  qpat_x_assum `Var offset = Var _` (SUBST_ALL_TAC o REWRITE_RULE [operand_11]) >>
  map_every (fn n => qexists_tac
    `STRING #"%" (toString (sa.cs_next_var + ^(numSyntax.term_of_int n)))`)
    [1,2,3,4,5] >>
  qpat_assum `!i. dp <> _ /\ ep <> _`
    (fn th => map_every (fn n => strip_assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC n th)))
      [`0`,`1`,`2`,`3`,`4`,`5`]) >>
  asm_simp_tac (srw_ss()) [emitted_insts_def, ASCIInumbersTheory.toString_inj] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  simp[DROP_APPEND, DROP_LENGTH_APPEND, DROP_LENGTH_NIL, AC ADD_COMM ADD_ASSOC]
QED

Theorem loop_select_ptr_run[local]:
  code = ^select_suffix /\
  ALL_DISTINCT [dp;ep;offset;child;under;over;bad;ok] /\
  lookup_var dp t = SOME dw /\ lookup_var ep t = SOME hw /\
  lookup_var offset t = SOME delta ==>
  (if w2n (dw+delta) < w2n dw \/ w2n hw < w2n (dw+delta) then
     ?v. run_inst_seq code t = Abort Revert_abort v
   else
     ?v. run_inst_seq (TL code) (update_var child (dw+delta) t) = OK v)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `code = _` SUBST1_TAC >>
  qpat_x_assum `ALL_DISTINCT _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  simp_tac (srw_ss()) [TL] >>
  Cases_on `w2n (dw+delta) < w2n dw` >>
  Cases_on `w2n hw < w2n (dw+delta)` >>
  asm_simp_tac (srw_ss()) [run_inst_seq_def, step_inst_base_opcode_eqs,
    mk_inst_def, exec_pure2_def, exec_pure1_def, eval_operand_def,
    lookup_var_update_var, bool_to_word_def, GREATER_DEF, WORD_OR_CLAUSES, WORD_OR_IDEM] >>
  metis_tac[]
QED

Theorem abi_decode_loop_select_observe_append[local]:
  cs_extends sa sm /\ cs_extends sm sb /\
  (!obs. fn_has_code sa sm obs ==> gas_path ctx obs s 0 (OK t)) /\
  (!obs. fn_has_code sm sb obs ==> gas_path ctx obs t 0 r) ==>
  !obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 r
Proof
  rpt strip_tac >>
  drule_all fragExecTheory.fn_has_code_split >> strip_tac >>
  `gas_path ctx obs s 0 (OK t) /\ gas_path ctx obs t 0 r` by simp[] >>
  drule_all gas_path_then >> simp[]
QED

(* Alpha-identical owned-state interface, not a new predicate. *)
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

Theorem abi_decode_loop_select_joint_exact:
  (if dec_info_needs_offset ei then
     compile_abi_decode_dyn_elem_ptr MLOAD (Lit 0w) head data hi asz sa
   else (head,sa)) = (child_src,sb) /\
  eval_operand data s = SOME dw /\ eval_operand head s = SOME (n2w p) /\
  eval_operand hi s = SOME (n2w h) /\
  abi_decoder_operand_live sa.cs_next_var data /\
  abi_decoder_operand_live sa.cs_next_var head /\
  abi_decoder_operand_live sa.cs_next_var hi /\
  (?dp hp ep b cap. data = Var dp /\ head = Var hp /\ hi = Var ep /\
    FLOOKUP G input = SOME (b,cap) /\ FLOOKUP G dp = SOME (b,cap) /\
    FLOOKUP G hp = SOME (b,cap) /\ FLOOKUP G ep = SOME (b,cap) /\
    0 < cap /\ b+cap < 2 ** 254 /\
    b <= w2n dw /\ w2n dw <= p /\ h <= b+cap /\
    ~retpc_var fn dp /\ ~retpc_var fn ep) /\
  ALL_DISTINCT (fn_labels fn) /\ retpc_shape_ok fn /\
  op_taint tn data = {} /\ op_taint tn head = {} /\ op_taint tn hi = {} /\
  hi <> Lit 0w /\ asz < dimword(:256) /\
  w2n input_word <= p /\ p+asz <= h /\
  h <= w2n input_word+LENGTH input_bytes /\ h < dimword(:256) /\
  (dec_info_needs_offset ei ==> p+32 <= h) /\
  w2n input_word + LENGTH input_bytes < dimword(:256) /\
  fn_has_code sa sb fn /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (^owned_decoder_state) sa s G tn /\
  not_fresh_at sa input /\ local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) ==>
  ((?t Gf tnf. (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (Abort Revert_abort t,Gf,tnf)) /\
      (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (Abort Revert_abort t))) \/
   (?u Gu tnu q.
     (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,Gu,tnu)) /\
     (!obs. fn_has_code sa sb obs ==> gas_path ctx obs s 0 (OK u)) /\
     ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
     u.vs_inst_idx = LENGTH sb.cs_current_insts /\
     (^owned_decoder_state) sb u Gu tnu /\
     eval_operand child_src u = SOME (n2w q) /\ q < dimword(:256) /\
     q <= h /\ (~dec_info_needs_offset ei ==> q+asz <= h) /\ eval_operand hi u = SOME (n2w h) /\
     (dec_info_needs_offset ei ==> w2n dw <= q) /\
     (~dec_info_needs_offset ei ==> child_src = head /\ q = p) /\
     op_prov Gu child_src = op_prov G data /\ op_taint tnu child_src = {} /\
     abi_decoder_operand_live sb.cs_next_var child_src /\
     u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
     u.vs_alloca_next = s.vs_alloca_next /\ u.vs_labels = s.vs_labels /\
     tnu.t_mem = tn.t_mem /\
     (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
     (!x. not_fresh_at sa x ==>
       lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
       op_taint tnu (Var x) = op_taint tn (Var x))))
Proof
  reverse (Cases_on `dec_info_needs_offset ei`)
  >- (asm_simp_tac bool_ss [COND_CLAUSES,pairTheory.PAIR_EQ] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      qpat_x_assum `head = child_src` (SUBST_ALL_TAC o SYM) >>
      qpat_x_assum `sa = sb` (SUBST_ALL_TAC o SYM) >>
      disj2_tac >> qexistsl [`s`,`G`,`tn`] >>
      `op_prov G head = op_prov G data` by
        (qpat_assum `?dp hp ep b cap. _` mp_tac >>
         rpt strip_tac >> simp[op_prov_def]) >>
      asm_rewrite_tac[] >>
      asm_simp_tac (srw_ss()) [fragGasOriginPtrTheory.gas_origin_ptr_path_rules,
        gas_path_rules] >> rpt strip_tac >> res_tac >> decide_tac) >>
  asm_simp_tac bool_ss [COND_CLAUSES] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `?dp hp ep b cap. _` (qx_choosel_then [`dp`,`hp`,`ep`,`b`,`cap`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all abi_decode_loop_select_segments >> strip_tac >>
  rename1 `emit_op MLOAD [head] sa = (off,cut)` >>
  rename1 `emit_op ADD [data;off] cut = (child_src,cmp)` >>
  `?offset. off = Var offset` by metis_tac[placeMemoryCodeLayoutTheory.emit_op_next_var] >>
  rename1 `off = Var offset` >>
  `cs_extends sa cut /\ cs_extends cut cmp /\ cs_extends cmp sb` by
    (imp_res_tac exprSimAccountsTheory.emit_op_extends_next_var >>
     drule abi_decode_ptr_bound_fragment >> simp[cs_extends_def,inst_extends_def,same_blocks_def,IS_PREFIX_APPEND]) >>
  `cs_extends cut sb /\ fn_has_code sa cut fn /\ fn_has_code cut sb fn`
    by metis_tac[fn_has_code_split,cs_extends_trans] >>
  `p < dimword(:256)` by decide_tac >>
  `lookup_var hp s = SOME (n2w p) /\ lookup_var ep s = SOME (n2w h)` by
    (qpat_assum `eval_operand head s = _` mp_tac >>
     qpat_assum `eval_operand hi s = _` mp_tac >>
     qpat_assum `head = Var hp` (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `hi = Var ep` (PURE_ONCE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) [eval_operand_def]) >>
  `ptr_covers G tn hp s 32` by
    (simp[ptr_covers_def,w2n_n2w,LESS_MOD] >>
     qpat_assum `op_taint tn head = {}` mp_tac >>
     qpat_assum `head = Var hp` (PURE_ONCE_REWRITE_TAC o single) >> simp[]) >>
  `(!i. w2n (n2w p:bytes32) <= i /\ i < w2n (n2w p:bytes32)+32 ==> i NOTIN tn.t_mem) /\
    w2n (n2w p:bytes32)+32 <= s.vs_alloca_next` by
    (asm_simp_tac bool_ss [w2n_n2w,LESS_MOD] >>
     conj_tac >-
       (gen_tac >> disch_tac >>
        qpat_assum `abi_decode_ptr_window G tn s input input_word _`
          (mp_tac o Q.SPEC `i` o cj 3 o REWRITE_RULE [abi_decode_ptr_window_def]) >>
        impl_tac >- decide_tac >> disch_then ACCEPT_TAC) >>
     decide_tac) >>
  `emit_op MLOAD [Var hp] sa = (Var offset,cut)` by metis_tac[] >>
  drule_all (BETA_RULE abi_decode_loop_counter_load_exact) >>
  strip_tac >>
  qpat_assum `!explicit PG. ?t Gf tnf. _`
    (qspecl_then [`explicit`,`PG`] strip_assume_tac) >>
  `not_fresh_at sa dp /\ not_fresh_at sa ep` by
    metis_tac[calldata_operand_live_not_fresh] >>
  `w2n dw < h /\ dp <> ep` by
    (conj_tac >- decide_tac >>
     strip_tac >>
     `dw = n2w h` by metis_tac[optionTheory.SOME_11] >>
     fs[w2n_n2w,LESS_MOD] >> decide_tac) >>
  `emit_op ADD [Var dp; Var offset] cut = (child_src,cmp) /\
   compile_abi_decode_ptr_bound child_src (Var dp) (Var ep) cmp = ((),sb)` by
    metis_tac[] >>
  drule_all loop_select_suffix_code >>
  disch_then (qx_choosel_then [`child`,`under`,`over`,`bad`,`ok`]
    (map_every assume_tac o CONJUNCTS)) >>
  `lookup_var dp t = SOME dw /\ lookup_var ep t = SOME (n2w h) /\
   FLOOKUP Gf dp = SOME (b,cap) /\ FLOOKUP Gf ep = SOME (b,cap) /\
   op_taint tnf (Var dp) = {} /\ op_taint tnf (Var ep) = {}` by
    (fs[eval_operand_def] >> metis_tac[]) >>
  qabbrev_tac `offw = mload p s` >>
  `lookup_var offset t = SOME offw /\ FLOOKUP Gf offset = NONE` by
    fs[eval_operand_def,op_prov_def,w2n_n2w,LESS_MOD,Abbr `offw`] >>
  `allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (PURE_REWRITE_TAC [allocas_from_def,allocas_below_fmp_def] >>
     map_every (fn p => qpat_assum p (PURE_REWRITE_TAC o single))
       [`t.vs_allocas = _`,`t.vs_fmp = _`,`t.vs_initial_fmp = _`] >>
     conj_tac
     >- qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def]) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s`
       (ACCEPT_TAC o REWRITE_RULE [allocas_below_fmp_def])) >>
  `sb.cs_current_bb = cut.cs_current_bb /\ inst_extends cut sb` by
    metis_tac[inst_extends_emit_op, inst_extends_trans, emit_op_extends,
      abi_decode_ptr_bound_fragment,same_blocks_def,same_blocks_trans] >>
  `EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
     ~is_terminator i.inst_opcode) (^select_suffix)` by
    simp[mk_inst_def,is_terminator_def] >>
  `w2n (n2w h:bytes32) = h` by simp[w2n_n2w,LESS_MOD] >>
  `if w2n (dw+offw) < w2n dw \/ h < w2n (dw+offw) then
     ?v. run_inst_seq (^select_suffix) t = Abort Revert_abort v
   else ?v. run_inst_seq (emitted_insts cmp sb) (update_var child (dw+offw) t) = OK v` by
    (qpat_assum `emitted_insts cmp sb = _` (PURE_ONCE_REWRITE_TAC o single) >>
     mp_tac (Q.INST [`code` |-> `^select_suffix`,`hw` |-> `n2w h`,`delta` |-> `offw`]
       loop_select_ptr_run) >>
     impl_tac >- asm_rewrite_tac[] >>
     asm_simp_tac bool_ss []) >>
  suspend "select_load"
QED

Resume abi_decode_loop_select_joint_exact[select_load]:
  Cases_on `w2n (dw+offw) < w2n dw \/ h < w2n (dw+offw)`
  >- (disj1_tac >>
      `h < w2n dw + w2n offw` by
        (Cases_on `w2n dw + w2n offw < dimword(:256)` >| [
           `w2n (dw+offw) = w2n dw+w2n offw` by
             simp[w2n_add_2] >>
           qpat_assum `w2n (dw+offw) < _ \/ _` mp_tac >>
           qpat_assum `w2n (dw+offw) = _` (PURE_ONCE_REWRITE_TAC o single) >>
           decide_tac,
           decide_tac]) >>
      `?bb tail. lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
        DROP t.vs_inst_idx bb.bb_instructions = (^select_suffix) ++ tail` by
        (drule_all fn_has_code_code >>
         asm_simp_tac bool_ss [IS_PREFIX_APPEND] >>
         disch_then (qx_choose_then `blk` (CONJUNCTS_THEN2 assume_tac
           (CONJUNCTS_THEN2 (qx_choose_then `rest_code` assume_tac) assume_tac))) >>
         qexistsl [`blk`,`rest_code`] >> asm_rewrite_tac[]) >>
      rename1 `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` >>
      rename1 `DROP t.vs_inst_idx bb.bb_instructions = _ ++ tail` >>
      `!blk. MEM blk fn.fn_blocks /\ blk.bb_label = t.vs_current_bb ==> blk = bb` by
        (rpt strip_tac >>
         `lookup_block t.vs_current_bb fn.fn_blocks = SOME blk` by
           (irule venomExecPropsTheory.MEM_lookup_block >> fs[fn_labels_def]) >>
         metis_tac[optionTheory.SOME_11]) >>
      `~retpc_var fn offset` by
        (qpat_assum `emit_op MLOAD [Var hp] sa = _`
           (strip_assume_tac o MATCH_MP emitted_insts_emit_op) >>
         drule_all fn_has_code_code >> strip_tac >>
         qabbrev_tac `ld = mk_inst sa.cs_next_id MLOAD [Var hp] [offset]` >>
         `MEM ld (fn_insts fn)` by
           (irule fn_has_code_current_member >> qexistsl [`sa`,`cut`] >>
            simp[Abbr `ld`,MEM_APPEND] >> metis_tac[operand_11]) >>
         qpat_assum `retpc_shape_ok fn`
           (mp_tac o Q.SPECL [`ld`,`offset`] o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >>
         simp[Abbr `ld`,mk_inst_def]) >>
      `b+(w2n dw-b) = w2n dw /\ b+(h-b) = h /\
        w2n dw-b <= cap /\ h-b <= cap /\ h-b < w2n dw-b + w2n offw` by
        (map_every (fn p => qpat_assum p mp_tac)
           [`b <= w2n dw`,`w2n dw < h`,`h <= b+cap`,`h < w2n dw + w2n offw`] >>
         decide_tac) >>
      `b+cap < dimword(:256)` by
        (qpat_assum `b+cap < 2 ** 254` mp_tac >>
         simp[NoAsms,dimword_def,venomLayoutTheory.dimindex_256] >> decide_tac) >>
      `decode_stop Gf tnf fn t` by
        (mp_tac (Q.INST [`G` |-> `Gf`,`tn` |-> `tnf`,`func` |-> `fn`,`s` |-> `t`,
           `parent` |-> `dp`,`hi` |-> `ep`,`rest` |-> `tail`,`bb` |-> `bb`,
           `b` |-> `b`,`cap` |-> `cap`,
           `p_off` |-> `w2n (dw:bytes32)-b`,`h_off` |-> `h-b`,
           `code` |-> `^select_suffix`,`delta` |-> `offw`,
           `id0` |-> `cut.cs_next_id`,`id1` |-> `cut.cs_next_id+1`,
           `id2` |-> `cut.cs_next_id+2`,`id3` |-> `cut.cs_next_id+3`,
           `id4` |-> `cut.cs_next_id+4`,`id5` |-> `cut.cs_next_id+5`]
           abi_decode_member_bound_stop) >>
         impl_tac >- asm_simp_tac (srw_ss()) [Excl "ALL_DISTINCT"] >>
         disch_then ACCEPT_TAC) >>
      drule_all gas_origin_ptr_path_decode_stop >>
      disch_then (qspecl_then [`explicit`,`PG`]
        (qx_choosel_then [`post`,`Gpost`,`tnpost`] strip_assume_tac)) >>
      qpat_x_assum `if _ then _ else _` mp_tac >>
      asm_simp_tac bool_ss [] >>
      disch_then (qx_choose_then `raw_post` assume_tac) >>
      `!obs. fn_has_code cut sb obs ==> gas_path ctx obs t 0 (Abort Revert_abort post)` by
        (mp_tac (Q.INST [`sa` |-> `cut`,`s` |-> `t`,`t` |-> `raw_post`,
           `code` |-> `^select_suffix`,`G` |-> `Gf`,`tn` |-> `tnf`,
           `r` |-> `post`,`Gf` |-> `Gpost`,`tnf` |-> `tnpost`,
           `D` |-> `ARB:dead`] abi_decode_revert_observed) >>
         impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, first_assum MATCH_ACCEPT_TAC]) >>
         disch_then ACCEPT_TAC) >>
      qexistsl [`post`,`Gpost`,`tnpost`] >> conj_tac
      >- (gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl [`Gf`,`t`,`tnf`] >> simp[]) >>
      MATCH_MP_TAC (Q.INST [`sm` |-> `cut`,`t` |-> `t`]
        abi_decode_loop_select_observe_append) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "select_pass"
QED

Resume abi_decode_loop_select_joint_exact[select_pass]:
  disj2_tac >>
  `w2n dw <= w2n (dw+offw) /\ w2n (dw+offw) <= h` by decide_tac >>
  `fn_has_code cut cmp fn /\ fn_has_code cmp sb fn` by metis_tac[fn_has_code_split] >>
  drule abi_decode_ptr_bound_fragment >> strip_tac >>
  qpat_assum `emit_op ADD [Var dp; Var offset] cut = _`
    (strip_assume_tac o MATCH_MP emitted_insts_emit_op) >>
  `child = STRING #"%" (toString cut.cs_next_var)` by metis_tac[operand_11] >>
  `emitted_insts cut cmp = [HD (^select_suffix)]` by
    fs[ASCIInumbersTheory.toString_inj] >>
  qabbrev_tac `raw = update_var child (dw+offw) t` >>
  qabbrev_tac `m = raw with vs_inst_idx := LENGTH cmp.cs_current_insts` >>
  `run_inst_seq (emitted_insts cut cmp) t = OK raw` by
    simp[Abbr `raw`,run_inst_seq_def,step_inst_base_opcode_eqs,mk_inst_def,
      exec_pure2_def,eval_operand_def] >>
  `eval_operand (Var dp) t = SOME dw /\ eval_operand (Var offset) t = SOME offw /\
    op_prov Gf (Var offset) = NONE` by simp[eval_operand_def,op_prov_def] >>
  mp_tac (Q.SPECL [`ADD`,`Var dp`,`Var offset`,`cut`,`child_src`,`cmp`,
      `t`,`raw`,`dw`,`offw`,`Gf`,`tnf`,`ARB`,`ctx`,`PG`,`ARB`]
    decoderNavigationPtrTheory.emit_binop_endpoint_ptr_origin_core_exact_frame) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`Gm`,`tm`] (map_every assume_tac o CONJUNCTS)) >>
  `!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (t,Gf,tnf) [] (OK m,Gm,tm)` by
    (gen_tac >> simp_tac (srw_ss()) [Abbr `m`] >>
     qpat_assum `!D lower explicit ctx' func. _ ==> gas_origin_ptr_path _ _ _ _`
       (qspecl_then [`D`,`lo`,`explicit`,`ctx`,`fn`] MATCH_MP_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `cmp.cs_current_bb = cut.cs_current_bb` by
    metis_tac[emit_op_same_blocks,same_blocks_def] >>
  `!obs. fn_has_code cut cmp obs ==> gas_path ctx obs t 0 (OK m)` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `m`] >>
     irule abi_decode_finite_success_observed >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`emitted_insts cut cmp`,`cut`] >>
     simp[mk_inst_def,is_terminator_def]) >>
  `not_fresh_at cut dp /\ not_fresh_at cut ep /\ not_fresh_at cmp dp /\
   not_fresh_at cmp ep /\ not_fresh_at cmp child` by
    (imp_res_tac exprSimAccountsTheory.emit_op_extends_next_var >>
     metis_tac[not_fresh_at_mono,abi_decoder_operand_live_emit,calldata_operand_live_not_fresh]) >>
  `lookup_var child m = SOME (dw+offw) /\
    lookup_var dp m = SOME dw /\ lookup_var ep m = SOME (n2w h) /\
    FLOOKUP Gm child = SOME (b,cap) /\ FLOOKUP Gm dp = SOME (b,cap) /\
    abi_decode_end_operand Gm tm (Var dp) (Var ep) /\
    op_taint tm (Var child) = {} /\ op_taint tm (Var dp) = {}` by
    (`!x. lookup_var x m = lookup_var x raw` by simp[Abbr `m`,lookup_var_def] >>
     `lookup_var child raw = SOME (dw+offw)` by simp[Abbr `raw`,lookup_var_update_var] >>
     qpat_assum `!x. not_fresh_at cut x ==> lookup_var x raw = _ /\ _`
       (fn th => map_every (fn x => mp_tac (Q.SPEC x th)) [`dp`,`ep`]) >>
     asm_simp_tac bool_ss [] >> rpt strip_tac >>
     qpat_assum `child_src = Var child` (fn th =>
       map_every (fn p => qpat_assum p
         (assume_tac o PURE_ONCE_REWRITE_RULE [th]))
         [`op_prov Gm child_src = _`,`op_taint tm child_src = {}`]) >>
     qpat_x_assum `child = STRING _ _` SUBST_ALL_TAC >>
     fs[abi_decode_end_operand_def,op_prov_def]) >>
  `~m.vs_halted /\ m.vs_current_bb = cmp.cs_current_bb /\
    m.vs_inst_idx = LENGTH cmp.cs_current_insts /\
    allocas_from lo m /\ (ctx_has_dalloca ctx ==> allocas_below_fmp m)` by
    (qpat_assum `allocas_from lo t` mp_tac >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp t` mp_tac >>
     simp[Abbr `m`,Abbr `raw`,update_var_def,allocas_from_def,
       allocas_below_fmp_def] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> GAS /\ i.inst_opcode <> ALLOCA /\ i.inst_opcode <> DALLOCA)
    (emitted_insts cmp sb)` by simp[mk_inst_def,is_terminator_def] >>
  `?v. run_inst_seq (emitted_insts cmp sb) m = OK v` by
    (qpat_assum `~(w2n (dw+offw) < w2n dw \/ h < w2n (dw+offw))` (fn th =>
       qpat_assum `if _ then _ else _`
         (qx_choose_then `raw_v` assume_tac o SIMP_RULE bool_ss [th])) >>
     qexists_tac `raw_v with vs_inst_idx := LENGTH cmp.cs_current_insts` >>
     qpat_assum `Abbrev (m = _)` (SUBST1_TAC o
       PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     mp_tac (Q.SPECL [`emitted_insts cmp sb`,`raw`,`LENGTH cmp.cs_current_insts`]
       run_inst_seq_inst_idx) >>
     impl_tac >- fs[EVERY_MEM] >>
     disch_then (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `run_inst_seq (emitted_insts cmp sb) raw = OK raw_v`
       (fn th => simp_tac (srw_ss()) [exec_result_map_def,th])) >>
  rename1 `run_inst_seq (emitted_insts cmp sb) m = OK v` >>
  `compile_abi_decode_ptr_bound (Var child) (Var dp) (Var ep) cmp = ((),sb) /\
    w2n (n2w h:bytes32) <= b+cap` by
    (conj_tac
     >- (qpat_assum `child_src = Var child` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
         first_assum ACCEPT_TAC) >>
     asm_rewrite_tac[]) >>
  drule_all abi_decode_ptr_bound_pass_ptr >> strip_tac >>
  qpat_assum `!fn PG D. _`
    (qspecl_then [`fn`,`PG`,`ARB:dead`] (qx_choosel_then [`Gu`,`tu`] strip_assume_tac)) >>
  qabbrev_tac `u = v with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `run_inst_seq_mem_ok (emitted_insts cmp sb) m` by
    (irule run_inst_seq_mem_ok_every >>
     simp[mk_inst_def,inst_mem_below_frontier_def,inst_dload_in_section_def,
       contextCodegenRelTheory.source_memory_read_ranges_def,
       codegenRelTheory.source_memory_write_ranges_def]) >>
  `(ctx_has_dalloca ctx ==> !pre i post z. emitted_insts cmp sb = pre ++ i::post /\
      run_inst_seq pre m = OK z ==> dalloca_no_wrap i z)` by
    (rpt strip_tac >> irule dalloca_no_wrap_non_dalloca >>
     `MEM i (emitted_insts cmp sb)` by
       (qpat_assum `emitted_insts cmp sb = pre ++ i::post`
         (PURE_ONCE_REWRITE_TAC o single) >> simp[MEM_APPEND]) >>
     qpat_assum `EVERY _ (emitted_insts cmp sb)` mp_tac >>
     simp_tac (srw_ss()) [EVERY_MEM] >> disch_then (drule_then (simp_tac bool_ss o single))) >>
  `!D. inst_seq_ptr D lo ctx fn PG Gm tm (emitted_insts cmp sb) m Gu tu` by
    (gen_tac >> irule inst_seq_ptr_lower_bound_transport >>
     conj_tac >- (qpat_assum `EVERY _ (emitted_insts cmp sb)` mp_tac >>
       simp_tac (srw_ss()) [EVERY_MEM] >> metis_tac[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `0` >> simp_tac (srw_ss()) [] >>
     qpat_assum `!fn PG D. _` (qspecl_then [`fn`,`PG`,`D`] strip_assume_tac) >>
     qpat_assum `inst_seq_ptr D 0 ctx fn PG Gm tm _ m _ _` mp_tac >>
     qpat_assum `inst_seq_ptr ARB 0 ctx fn PG Gm tm _ m Gu tu` mp_tac >>
     metis_tac[inst_seq_ptr_ghost_unique]) >>
  `!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (m,Gm,tm) [] (OK u,Gu,tu)` by
    (gen_tac >> simp_tac bool_ss [Abbr `u`] >>
     MATCH_MP_TAC (Q.INST [`st` |-> `cmp`] fragGasOriginPtrLoopTheory.emitted_origin_ptr_path) >>
     rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, first_assum MATCH_ACCEPT_TAC,
       fs[EVERY_MEM],metis_tac[]]) >>
  `!obs. fn_has_code cmp sb obs ==> gas_path ctx obs m 0 (OK u)` by
    (rpt strip_tac >> simp_tac bool_ss [Abbr `u`] >>
     irule abi_decode_finite_success_observed >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl [`emitted_insts cmp sb`,`cmp`] >>
     fs[inst_extends_def, same_blocks_def, EVERY_MEM, LENGTH_NIL,FILTER_EQ_NIL]) >>
  suspend "select_frame"
QED

Resume abi_decode_loop_select_joint_exact[select_frame]:
  `u = t with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|>` by
    (qpat_assum `Abbrev (u = _)` (SUBST1_TAC o
       PURE_REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_assum `v = m with vs_vars := _` (PURE_ONCE_REWRITE_TAC o single) >>
     simp[NoAsms,Abbr `m`,Abbr `raw`,update_var_def,venom_state_component_equality]) >>
  `state_frame u = state_frame (t with vs_inst_idx := u.vs_inst_idx) /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
    u.vs_alloca_next = s.vs_alloca_next /\ u.vs_labels = s.vs_labels /\
    u.vs_labels = t.vs_labels` by
    (qpat_assum `u = t with <|vs_vars := _; vs_inst_idx := _|>`
       (PURE_ONCE_REWRITE_TAC o single) >>
     simp[state_frame_def]) >>
  `cut.cs_next_var <= cmp.cs_next_var /\ cmp.cs_next_var <= sb.cs_next_var /\
    sa.cs_next_var <= cut.cs_next_var` by
    metis_tac[exprSimAccountsTheory.emit_op_extends_next_var] >>
  `!x. lookup_var x u = lookup_var x v /\ lookup_var x m = lookup_var x raw` by
    simp[NoAsms,Abbr `u`,Abbr `m`,lookup_var_def] >>
  `!x. not_fresh_at cut x ==> lookup_var x u = lookup_var x t /\
    FLOOKUP Gu x = FLOOKUP Gf x /\ op_taint tu (Var x) = op_taint tnf (Var x)` by
    (gen_tac >> disch_tac >>
     `not_fresh_at cmp x` by metis_tac[not_fresh_at_mono] >>
     map_every (fn (age,p) => qpat_assum age (fn th => qpat_assum p
       (qspec_then `x` (map_every assume_tac o CONJUNCTS o C MATCH_MP th))))
       [(`not_fresh_at cmp x`,`!x. not_fresh_at cmp x ==> lookup_var x v = _ /\ _`),
        (`not_fresh_at cut x`,`!x. not_fresh_at cut x ==> lookup_var x raw = _ /\ _`)] >>
     qpat_assum `!x. lookup_var x u = _ /\ _`
       (qspec_then `x` (PURE_ONCE_REWRITE_TAC o CONJUNCTS)) >>
     map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`lookup_var x v = lookup_var x m`,`lookup_var x raw = lookup_var x t`,
        `FLOOKUP Gu x = FLOOKUP Gm x`,`FLOOKUP Gm x = FLOOKUP Gf x`,
        `op_taint tu (Var x) = op_taint tm (Var x)`,
        `op_taint tm (Var x) = op_taint tnf (Var x)`] >>
     qpat_assum `!x. lookup_var x u = _ /\ _`
       (qspec_then `x` (simp_tac bool_ss o CONJUNCTS)) >>
     first_assum ACCEPT_TAC) >>
  `alloca_history fn u` by
    (MATCH_MP_TAC (Q.INST [`s` |-> `t`,`t` |-> `u`,`sa` |-> `cut`,`sb` |-> `sb`]
       bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_no_alloca_endpoint_history_lower) >>
     `isPREFIX cut.cs_current_insts sb.cs_current_insts` by
       fs[inst_extends_def,IS_PREFIX_APPEND] >>
     `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts cut sb)` by
       (`emitted_insts cut sb = emitted_insts cut cmp ++ emitted_insts cmp sb` by
          (irule emitted_insts_append >> fs[inst_extends_def]) >>
        simp[mk_inst_def]) >>
     `u.vs_allocas = t.vs_allocas` by
       (qpat_assum `u = t with <|vs_vars := _; vs_inst_idx := _|>`
         (PURE_ONCE_REWRITE_TAC o single) >> simp_tac (srw_ss()) []) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(^owned_decoder_state) cut t Gf tnf` by
    (BETA_TAC >> rpt conj_tac >>
     (first_assum ACCEPT_TAC ORELSE (qexists_tac `inst` >> asm_rewrite_tac[]))) >>
  `not_fresh_at cut input /\ local_ptrs_reserved ce cut /\
    (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at cut x) /\
    (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at cut x)` by
    (rpt conj_tac >> rpt strip_tac >>
     metis_tac[not_fresh_at_mono,exprLoweringPropsTheory.local_ptrs_reserved_next_var]) >>
  `tu.t_mem = tnf.t_mem /\ tu.t_stor = tnf.t_stor /\
    tu.t_trans = tnf.t_trans /\ tu.t_imm = tnf.t_imm` by
    (map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`tu.t_mem = tm.t_mem`,`tu.t_stor = tm.t_stor`,
        `tu.t_trans = tm.t_trans`,`tu.t_imm = tm.t_imm`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(^owned_decoder_state) sb u Gu tu` by
    (`cut.cs_next_var <= sb.cs_next_var` by decide_tac >>
     BETA_TAC >>
     MATCH_MP_TAC (Q.INST [`G` |-> `Gf`,`s` |-> `t`,`sa` |-> `cut`,`tn` |-> `tnf`,
       `G'` |-> `Gu`,`t` |-> `u`,`tn'` |-> `tu`]
       (BETA_RULE bodyFullAbiDecodeRelativeLoadExactTheory.abi_decode_owned_scalar_frame_with_history_lower)) >>
     qpat_assum `(^owned_decoder_state) cut t Gf tnf`
       (simp_tac bool_ss o CONJUNCTS o BETA_RULE) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (rpt strip_tac >> res_tac >> first_assum ACCEPT_TAC))) >>
  `!obs. fn_has_code cut sb obs ==> gas_path ctx obs t 0 (OK u)` by
    (MATCH_MP_TAC (Q.INST [`sm` |-> `cmp`,`t` |-> `m`]
       abi_decode_loop_select_observe_append) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`u`,`Gu`,`tu`,`w2n (dw+offw:bytes32)`] >>
  conj_tac
  >- (gen_tac >>
      irule gas_origin_ptr_path_trans >> qexistsl [`Gf`,`t`,`tnf`] >> conj_tac
      >- first_assum MATCH_ACCEPT_TAC >>
      irule gas_origin_ptr_path_trans >> qexistsl [`Gm`,`m`,`tm`] >>
      conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  conj_tac
  >- (MATCH_MP_TAC (Q.INST [`sm` |-> `cut`,`t` |-> `t`]
        abi_decode_loop_select_observe_append) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `(^owned_decoder_state) sb u Gu tu`
    (map_every assume_tac o CONJUNCTS o BETA_RULE) >>
  `lookup_var child u = SOME (dw+offw) /\ lookup_var ep u = SOME (n2w h) /\
    FLOOKUP Gu child = SOME (b,cap) /\ op_taint tu (Var child) = {}` by
    (map_every (fn x => qpat_assum
       `!x. not_fresh_at cmp x ==> lookup_var x v = _ /\ _`
       (qspec_then x mp_tac)) [`child`,`ep`] >>
     simp[Abbr `u`,lookup_var_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `u = t with <|vs_vars := _; vs_inst_idx := _|>`
       (PURE_ONCE_REWRITE_TAC o single) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp t` mp_tac >>
     simp[NoAsms,allocas_below_fmp_def] >> rpt strip_tac >> res_tac) >>
  `tu.t_mem = tn.t_mem` by
    (qpat_assum `tu.t_mem = tnf.t_mem` (PURE_ONCE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  `eval_operand child_src u = SOME (n2w (w2n (dw+offw:bytes32))) /\
   eval_operand hi u = SOME (n2w h) /\
   op_prov Gu child_src = op_prov G data /\ op_taint tu child_src = {}` by
    (map_every (fn p => qpat_assum p (PURE_ONCE_REWRITE_TAC o single))
       [`child_src = Var child`,`hi = Var ep`,`data = Var dp`] >>
     simp_tac (srw_ss()) [eval_operand_def,op_prov_def] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       (qpat_assum `FLOOKUP Gu child = SOME (b,cap)` (PURE_ONCE_REWRITE_TAC o single) >>
        qpat_assum `FLOOKUP G dp = SOME (b,cap)` (PURE_ONCE_REWRITE_TAC o single) >>
        REFL_TAC))) >>
  `abi_decoder_operand_live sb.cs_next_var child_src` by
    (irule abi_decoder_operand_live_mono >> qexists_tac `cmp.cs_next_var` >>
     conj_tac >- first_assum ACCEPT_TAC >>
     irule abi_decoder_operand_live_emit >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP Gu x = FLOOKUP G x /\ op_taint tu (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     `not_fresh_at cut x` by metis_tac[not_fresh_at_mono] >>
     map_every (fn (age,p) => qpat_assum age (fn th => qpat_assum p
       (qspec_then `x` (mp_tac o C MATCH_MP th))))
       [(`not_fresh_at cut x`,`!x. not_fresh_at cut x ==> lookup_var x u = _ /\ _`),
        (`not_fresh_at sa x`,`!x. not_fresh_at sa x ==> lookup_var x t = _ /\ _`)] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, MATCH_ACCEPT_TAC w2n_lt]
QED

Finalise abi_decode_loop_select_joint_exact
