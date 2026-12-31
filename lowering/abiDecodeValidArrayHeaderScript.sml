(* Joint execution of the bounded memory array prefix and count header. *)
Theory abiDecodeValidArrayHeader
Ancestors
  abiDecoderArrayHeader abiDecodePtrMemberFrame decoderNavigationPtr
  bodyFullAbiDecodeClampMemory[qualified,ignore_grammar]
  bodyPtrBopHashSuffix bodyFullUnwrapRun wordLoadStorePtr valueCopy
  allocaFootprint ptrSafetyTransport reasonCopySourcePtr fragExecPtr
  emitHelperProps fragExec venomExecSemantics venomState venomInst venomMemDefs
  compileEnv loweringStateRelDefs bodyPtrDefs ptrDiscipline fragExecMem fragGasSeqPtr
  exprLoweringProps decoderGhostFramePtr fragGasOriginPtr
  finite_map numposrep pred_set words list rich_list arithmetic
  logAbiPrefixPtr bodyPtrIfExpBytesCounted
  bodyPtrIfExpBytesFrame exprSimMapKey bodyFieldMemoryProps loweringShapeRules
  bodyPtrBopScalarSeq freshWrites ghostPcTransportPtr logInstSeqPtr
  abiDecoderDynarrayPrefix abiDecoderDynarrayBound abiDecoderBytesBound
  abiDecoderDynarrayMemoryPrefix
  abiDecoderGuard abiDecoderGuards abiDecoderRange abiEncoder emitHelper
  bodyPtrBopScalarCompile bodyPtrBopScalarOutcome abiMalformedBulkArray
  abiDecoderAbortReentry abiDecoderReentry abiDecoderVarSequence abiDecoderContract
  fragGasOriginPtrDead instIdxIndep
  fragGasCopySeqLiftProps
  bodyFullAbiDecodeScalarNoAlloca[qualified,ignore_grammar]

Theorem abi_decode_array_header_success_joint_mode:
  abi_decode_array_header (Var output) (Var addr) MLOAD sa = (cnt,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK u /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  not_fresh_at sa output /\ not_fresh_at sa addr /\
  lookup_var output s = SOME (n2w d) /\
  abi_decode_ptr_window G tn s addr (n2w a) 32 /\
  ptr_covers G tn output s cap /\ 32 <= cap /\
  a+32 < dimword (:256) /\ d+cap < dimword (:256) /\
  a+32 <= s.vs_alloca_next /\ d+cap <= s.vs_alloca_next /\
  allocas_from lo s ==>
  ?G' tn'.
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    ptr_covers G' tn' output u cap /\
    abi_decode_ptr_window G' tn' u output (n2w d) 32 /\
    op_prov G' cnt = NONE /\ op_taint tn' cnt = {} /\
    eval_operand cnt u = SOME (mload a s) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem DIFF {x | d <= x /\ x < d+32} /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next /\
    allocas_from lo u
Proof
  strip_tac >>
  `?middle. emit_op MLOAD [Var addr] sa = (cnt,middle) /\
     emit_void MSTORE [Var output;cnt] middle = ((),sb)` by
    (qpat_x_assum `abi_decode_array_header _ _ _ _ = _` mp_tac >>
     simp[abi_decode_array_header_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     pairarg_tac >> strip_tac >> gvs[] >> pairarg_tac >> gvs[] >> metis_tac[]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emitted_insts_emit_void >> strip_tac >>
  `inst_extends sa middle /\ inst_extends middle sb` by
    metis_tac[inst_extends_emit_op, inst_extends_emit_void] >>
  `same_blocks sa middle /\ same_blocks middle sb` by
    metis_tac[emit_op_extends, emit_void_extends] >>
  `cs_extends sa middle /\ cs_extends middle sb` by
    (conj_tac >> irule cs_extends_same_block >>
     fs[inst_extends_def, same_blocks_def, IS_PREFIX_APPEND] >> metis_tac[]) >>
  `fn_has_code sa middle func /\ fn_has_code middle sb func` by
    metis_tac[fn_has_code_split] >>
  `emitted_insts sa sb = emitted_insts sa middle ++ emitted_insts middle sb` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `?loaded. run_inst_seq (emitted_insts sa middle) s = OK loaded /\
     run_inst_seq (emitted_insts middle sb) loaded = OK u` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK u` mp_tac >>
     qpat_assum `emitted_insts sa sb = _`
       (fn th => pure_rewrite_tac[th, bop_run_inst_seq_append_ok]) >> simp[]) >>
  `a < dimword (:256) /\ d < dimword (:256)` by decide_tac >>
  `lookup_var addr s = SOME (n2w a) /\ ptr_covers G tn addr s 32 /\
     (!i. w2n (n2w a:bytes32) <= i /\ i < w2n (n2w a:bytes32)+32 ==> i NOTIN tn.t_mem)` by
    fs[abi_decode_ptr_window_def] >>
  drule_all emit_mload_clean_endpoint_ptr_origin_core_mode >>
  disch_then (qspecl_then [`retaint`, `ARB`, `ARB`, `ctx`, `PG`, `ARB`]
    (qx_choose_then `G1` (qx_choose_then `tn1` strip_assume_tac))) >>
  qpat_x_assum `~retaint ==> frag_exec_ptr _ _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `~retaint ==> !D lower ctx' func. _ ==> !fuel. ptr_safe_run retaint _ _ _ _ _ _ _ _ _` kall_tac >>
  `loaded = update_var (STRING #"%" (toString sa.cs_next_var)) (mload a s) s` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa middle) s = OK loaded` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
      exec_read1_def, eval_operand_def, w2n_n2w]) >>
  `output <> STRING #"%" (toString sa.cs_next_var)` by
    metis_tac[not_fresh_at_def, LESS_EQ_REFL] >>
  `lookup_var output loaded = SOME (n2w d) /\
   eval_operand cnt loaded = SOME (mload a s)` by
    simp[eval_operand_def, lookup_var_update_var] >>
  `u = mstore d (mload a s) loaded` by
    (qpat_x_assum `run_inst_seq (emitted_insts middle sb) loaded = OK u` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
       exec_write2_def, eval_operand_def, lookup_var_update_var, w2n_n2w]) >>
  qabbrev_tac `prepared = loaded with vs_inst_idx := LENGTH middle.cs_current_insts` >>
  qabbrev_tac `inst = mk_inst middle.cs_next_id MSTORE [Var output;cnt] []` >>
  qabbrev_tac `stored = mstore d (mload a s) prepared` >>
  qabbrev_tac `tn2 = step_taint inst prepared stored tn1` >>
  `ptr_covers G1 tn1 output prepared cap /\
     lookup_var output prepared = SOME (n2w d) /\
     eval_operand cnt prepared = SOME (mload a s) /\
     prepared.vs_allocas = s.vs_allocas /\ prepared.vs_alloca_next = s.vs_alloca_next /\
     ~prepared.vs_halted /\ prepared.vs_current_bb = middle.cs_current_bb /\
     prepared.vs_inst_idx = LENGTH middle.cs_current_insts` by
    (conj_tac
     >- (irule ptr_covers_frame >> qexistsl_tac [`G`, `s`, `tn`] >>
         simp[Abbr `prepared`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
         fs[lookup_var_def]) >>
     simp[Abbr `prepared`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     fs[same_blocks_def, lookup_var_def]) >>
  `step_prov PG G1 inst stored = G1 /\
     tn2.t_var = tn1.t_var /\ tn2.t_stor = tn1.t_stor /\
     tn2.t_trans = tn1.t_trans /\
     tn2.t_mem = tn1.t_mem DIFF {i | d <= i /\ i < d+32}` by
    (drule_at (Pat `lookup_var output prepared = _`) mstore_ghost_frame >>
     disch_then drule >>
     disch_then (qspecl_then [`PG`, `G1`, `tn1`, `middle.cs_next_id`] mp_tac) >>
     simp[Abbr `inst`, Abbr `stored`, Abbr `tn2`, w2n_n2w]) >>
  `tn2.t_imm = tn1.t_imm` by
    simp[Abbr `tn2`, Abbr `inst`, step_taint_def, imm_taint_def, mk_inst_def] >>
  `allocas_from lo prepared` by (fs[allocas_from_def] >> metis_tac[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp prepared` by
    (`allocas_below_fmp prepared <=> allocas_below_fmp s` by
       simp[Abbr `prepared`, update_var_def, allocas_below_fmp_def] >>
     simp[]) >>
  `ptr_covers G1 tn1 output prepared 32` by metis_tac[ptr_covers_mono] >>
  `run_inst_seq (emitted_insts middle sb) prepared = OK stored` by
    (qpat_assum `emit_void MSTORE _ middle = _` (mp_then Any mp_tac emit_mstore_run) >>
     disch_then (qspecl_then [`prepared`, `n2w d`, `mload a s`] mp_tac) >>
     simp[Abbr `stored`, eval_operand_def, w2n_n2w]) >>
  `step_inst_base inst prepared = OK stored` by
    ((qpat_assum `run_inst_seq (emitted_insts middle sb) prepared = OK stored` mp_tac >>
     simp[run_inst_seq_def] >> Cases_on `step_inst_base inst prepared` >> simp[] >> (gvs[run_inst_seq_def]))) >>
  `inst.inst_opcode = MSTORE` by simp[Abbr `inst`, mk_inst_def] >>
  `run_inst_seq_mem_ok (emitted_insts middle sb) prepared` by
    (drule emit_mstore_mem_ok >> disch_then irule >>
     qexists_tac `n2w d` >> simp[eval_operand_def, w2n_n2w] >> decide_tac) >>
  `sb.cs_current_bb = middle.cs_current_bb` by fs[same_blocks_def] >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
     (prepared,G1,tn1) [] (OK (stored with vs_inst_idx := LENGTH sb.cs_current_insts),G1,tn2)` by
    (rpt gen_tac >>
     `ptr_inst_ok D lo 0 ctx func G1 tn1 inst prepared` by
       ((irule (ptr_inst_ok_lower_bound_transport |> Q.INST [`lo0` |-> `0`]) >>
        simp[Abbr `inst`] >> irule ptr_inst_ok_mstore >> simp[] >> (metis_tac[Abbr `inst`, ptr_inst_ok_lower_bound_transport |> Q.INST [`lo0` |-> `0`], ptr_inst_ok_mstore]))) >>
     `inst_seq_ptr retaint D lo ctx func PG G1 tn1 (emitted_insts middle sb) prepared G1 tn2` by
       simp[inst_seq_ptr_def, mode_step_taint_non_alloca, Abbr `tn2`] >>
     irule fragGasOriginPtrLoopTheory.emitted_origin_ptr_path >>
     simp[] >> qexists_tac `middle` >>
     simp[is_terminator_def, APPEND_EQ_CONS,
          memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
     (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G1,tn2)` by
    (rpt gen_tac >>
     `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK prepared,G1,tn1)` by
       (simp[Abbr `prepared`] >> first_x_assum irule >> simp[w2n_n2w]) >>
     `stored with vs_inst_idx := LENGTH sb.cs_current_insts =
        u with vs_inst_idx := LENGTH sb.cs_current_insts` by
       simp[Abbr `stored`, Abbr `prepared`, mstore_def, write_memory_with_expansion_def] >>
     metis_tac[gas_origin_ptr_path_append, APPEND]) >>
  `u.vs_vars = loaded.vs_vars /\
   u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next` by
    simp[mstore_def, update_var_def] >>
  `!operand. op_taint tn2 operand = op_taint tn1 operand` by
    (Cases_on `operand` >> simp[op_taint_def]) >>
  `!x. lookup_var x u = lookup_var x loaded` by simp[lookup_var_def] >>
  `!operand. eval_operand operand u = eval_operand operand loaded` by
    (Cases_on `operand` >> simp[eval_operand_def]) >>
  `!x. lookup_var x u = lookup_var x prepared` by
    simp[Abbr `prepared`, lookup_var_def] >>
  `ptr_covers G1 tn2 output u cap /\ ptr_covers G1 tn2 output u 32` by
    (conj_tac >> irule ptr_covers_frame >>
     qexistsl_tac [`G1`, `prepared`, `tn1`] >> simp[]) >>
  qpat_x_assum `!x. lookup_var x u = lookup_var x prepared` kall_tac >>
  `abi_decode_ptr_window G1 tn2 u output (n2w d) 32` by
    (simp[abi_decode_ptr_window_def, w2n_n2w] >> rpt strip_tac >> simp[]) >>
  `allocas_from lo u` by
    (qpat_assum `allocas_from lo s` mp_tac >>
     qpat_assum `u.vs_allocas = s.vs_allocas`
       (fn th => pure_rewrite_tac[allocas_from_def, th]) >>
     disch_then ACCEPT_TAC) >>
  qexistsl_tac [`G1`, `tn2`] >> simp[] >> rpt strip_tac >>
  qpat_assum `!x. not_fresh_at sa x ==> _` (qspec_then `x` mp_tac) >> simp[]
QED

Theorem abi_decode_array_header_success_joint:
  abi_decode_array_header (Var output) (Var addr) MLOAD sa = (cnt,sb) /\
  run_inst_seq (emitted_insts sa sb) s = OK u /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  not_fresh_at sa output /\ not_fresh_at sa addr /\
  lookup_var output s = SOME (n2w d) /\
  abi_decode_ptr_window G tn s addr (n2w a) 32 /\
  ptr_covers G tn output s cap /\ 32 <= cap /\
  a+32 < dimword (:256) /\ d+cap < dimword (:256) /\
  a+32 <= s.vs_alloca_next /\ d+cap <= s.vs_alloca_next /\
  allocas_from lo s ==>
  ?G' tn'.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
    ptr_covers G' tn' output u cap /\
    abi_decode_ptr_window G' tn' u output (n2w d) 32 /\
    op_prov G' cnt = NONE /\ op_taint tn' cnt = {} /\
    eval_operand cnt u = SOME (mload a s) /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem DIFF {x | d <= x /\ x < d+32} /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next /\
    allocas_from lo u
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_array_header_success_joint_mode)
QED

Theorem abi_decode_array_position_load_cut[local]:
  emit_op ADD [Var source;pos] sa = (Var addr,sb) /\
  emit_op MLOAD [Var addr] sb = (Var cnt,sc) /\
  abi_decode_ptr_window G tn s source (n2w B) L /\
  eval_operand pos s = SOME (n2w p) /\ op_taint tn pos = {} /\
  not_fresh_at sa source /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  32 <= width /\ p+width <= L /\ B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?G2 tn2 u.
    run_inst_seq (emitted_insts sa sc) s = OK u /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sc) s G2 tn2 /\
    run_inst_seq_mem_ok (emitted_insts sa sc) s /\
    (u with vs_vars := s.vs_vars) = s /\
    abi_decode_ptr_window G2 tn2 u source (n2w B) L /\
    abi_decode_ptr_window G2 tn2 u addr (n2w (B+p)) width /\
    lookup_var cnt u = SOME (mload (B+p) s) /\
    op_prov G2 (Var cnt) = NONE /\ op_taint tn2 (Var cnt) = {} /\
    not_fresh_at sc addr /\ not_fresh_at sc cnt /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G2 x = FLOOKUP G x /\ op_taint tn2 (Var x) = op_taint tn (Var x)) /\
    tn2.t_mem = tn.t_mem /\ tn2.t_stor = tn.t_stor /\
    tn2.t_trans = tn.t_trans /\ tn2.t_imm = tn.t_imm
Proof
  strip_tac >>
  `B < dimword (:256) /\ B+p+32 < dimword (:256) /\
   B+p+32 <= s.vs_alloca_next` by decide_tac >>
  `lookup_var source s = SOME (n2w B) /\ ptr_covers G tn source s (p+width)` by
    (fs[abi_decode_ptr_window_def] >> metis_tac[ptr_covers_mono]) >>
  `w2n (n2w B:bytes32) + p < dimword (:256)` by simp[w2n_n2w] >>
  drule_all emit_addr_add_seq_ptr >>
  disch_then (qspecl_then [`func`, `PG`, `D`]
    (qx_choose_then `G1` (qx_choose_then `tn1` (qx_choose_then `v` strip_assume_tac)))) >>
  `eval_operand (Var source) s = SOME (n2w B)` by simp[eval_operand_def] >>
  drule_all emit_ADD_frame >>
  strip_tac >>
  `t = v` by fs[] >>
  qpat_x_assum `t = v` SUBST_ALL_TAC >>
  `v.vs_alloca_next = s.vs_alloca_next /\ v.vs_inst_idx = s.vs_inst_idx` by
    (qpat_assum `(v with vs_vars := s.vs_vars) = s` mp_tac >>
     simp[venom_state_component_equality]) >>
  `lookup_var addr v = SOME (n2w (B+p))` by simp[word_add_n2w] >>
  `!i. B <= i /\ i < B+L ==> i NOTIN tn.t_mem` by
    ((qpat_assum `abi_decode_ptr_window G tn s source _ _` mp_tac >>
     simp[abi_decode_ptr_window_def, w2n_n2w] >> (gvs[abi_decode_ptr_window_def, w2n_n2w]))) >>
  `abi_decode_ptr_window G1 tn1 v addr (n2w (B+p)) width` by
    (simp[abi_decode_ptr_window_def, w2n_n2w, word_add_n2w] >>
     rpt gen_tac >> disch_tac >>
     qpat_assum `!i. B <= i /\ _ ==> _` irule >> decide_tac) >>
  `sc.cs_next_var = sb.cs_next_var+1 /\ sb.cs_next_var = sa.cs_next_var+1 /\
   not_fresh_at sb addr /\ not_fresh_at sc cnt` by
    (imp_res_tac emit_op_facts >> gvs[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sb x` by
    (simp[not_fresh_at_def] >> metis_tac[DECIDE ``a <= b ==> a <= b+1``]) >>
  `not_fresh_at sc addr` by
    (fs[not_fresh_at_def] >> metis_tac[DECIDE ``a <= b ==> a <= b+1``]) >>
  FIRST_ASSUM (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  `inst_extends sa sb /\ inst_extends sb sc` by metis_tac[inst_extends_emit_op] >>
  `emitted_insts sa sc = emitted_insts sa sb ++ emitted_insts sb sc` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb)` by
    (qpat_assum `emit_op ADD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     simp[mk_inst_def, is_terminator_def]) >>
  qabbrev_tac `vpc = v with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sb)` >>
  `ptr_covers G1 tn1 addr vpc 32 /\ lookup_var addr vpc = SOME (n2w (B+p)) /\
   (!i. w2n (n2w (B+p):bytes32) <= i /\ i < w2n (n2w (B+p):bytes32)+32 ==>
       i NOTIN tn1.t_mem)` by
    (fs[Abbr `vpc`, ptr_covers_inst_idx, lookup_var_def, abi_decode_ptr_window_def] >>
     metis_tac[ptr_covers_mono, LESS_EQ_TRANS, DECIDE ``a < x+32 /\ 32 <= k ==> a < x+k``]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp vpc` by
    (`allocas_below_fmp vpc <=> allocas_below_fmp s` by
       (qpat_assum `(v with vs_vars := s.vs_vars) = s`
         (mp_tac o Q.AP_TERM `\z. allocas_below_fmp z`) >>
        simp[Abbr `vpc`, allocas_below_fmp_def]) >>
     simp[]) >>
  drule_all bodyPtrIfExpBytesCountedTheory.emit_mload_clean_seq_ptr >>
  disch_then (qspecl_then [`D`, `func`, `PG`]
    (qx_choose_then `G2` (qx_choose_then `tn2` (qx_choose_then `upc` strip_assume_tac)))) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sb sc)` by
    simp[mk_inst_def, is_terminator_def] >>
  qabbrev_tac `u = upc with vs_inst_idx := s.vs_inst_idx` >>
  `run_inst_seq (emitted_insts sa sc) s = OK u` by
    (qunabbrev_tac `u` >> qunabbrev_tac `vpc` >>
     drule_all run_inst_seq_append_advanced >> simp[]) >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sc) s G2 tn2` by
    (qunabbrev_tac `vpc` >> drule_all bop_inst_seq_ptr_append >> simp[]) >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (irule attr_add_prefix_mem_ok >> metis_tac[]) >>
  `run_inst_seq_mem_ok (emitted_insts sb sc) v` by
    (drule emit_mload_mem_ok >> disch_then irule >>
     qexists_tac `n2w (B+p)` >> simp[eval_operand_def, word_add_n2w, w2n_n2w] >>
     decide_tac) >>
  `run_inst_seq_mem_ok (emitted_insts sa sc) s` by
    (qpat_assum `emitted_insts sa sc = _ ++ _` (fn th => pure_rewrite_tac[th]) >>
     irule run_inst_seq_mem_ok_append >> pure_asm_rewrite_tac[] >>
     rpt strip_tac >> gvs[]) >>
  `(u with vs_vars := s.vs_vars) = s` by
    (qpat_assum `(v with vs_vars := s.vs_vars) = s` mp_tac >>
     qpat_assum `(upc with vs_vars := vpc.vs_vars) = vpc` mp_tac >>
     simp[Abbr `u`, Abbr `vpc`, venom_state_component_equality]) >>
  `!x. lookup_var x u = lookup_var x upc /\ lookup_var x vpc = lookup_var x v` by
    simp[Abbr `u`, Abbr `vpc`, lookup_var_def] >>
  `!x. not_fresh_at sb x ==> lookup_var x u = lookup_var x v /\
    FLOOKUP G2 x = FLOOKUP G1 x /\ op_taint tn2 (Var x) = op_taint tn1 (Var x)` by
    (rpt strip_tac >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
    FLOOKUP G2 x = FLOOKUP G x /\ op_taint tn2 (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> metis_tac[]) >>
  `abi_decode_ptr_window G2 tn2 u source (n2w B) L` by
    (irule abi_decode_ptr_window_frame >> qexistsl_tac [`G`, `s`, `tn`] >>
     rpt strip_tac >> metis_tac[]) >>
  `abi_decode_ptr_window G2 tn2 u addr (n2w (B+p)) width` by
    (irule abi_decode_ptr_window_frame >> qexistsl_tac [`G1`, `v`, `tn1`] >>
     rpt strip_tac >> metis_tac[]) >>
  `lookup_var cnt u = SOME (mload (B+p) s)` by
    (qpat_assum `lookup_var cnt upc = SOME _` mp_tac >>
     simp[Abbr `u`, Abbr `vpc`, lookup_var_def, mload_def, w2n_n2w]) >>
  `EVERY (\i. i.inst_opcode <> ISTORE) (emitted_insts sa sc)` by
    (qpat_assum `emit_op ADD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     simp[mk_inst_def]) >>
  `tn2.t_imm = tn.t_imm` by
    (drule_all inst_seq_ptr_immutable_frame >> simp[]) >>
  qexistsl_tac [`G2`, `tn2`, `u`] >> asm_rewrite_tac[]
QED

Theorem abi_decode_scalar_run_frame[local]:
  bop_scalar_seq R A code C /\ run_inst_seq code s = OK u /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?H th. inst_seq_ptr F D 0 ctx func PG G tn code s H th /\
    run_inst_seq_mem_ok code s /\ u = s with vs_vars := u.vs_vars /\
    (!op. op IN C ==> op_prov H op = NONE /\ op_taint th op = {}) /\
    (!x. x IN R ==> lookup_var x u = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)) /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm
Proof
  strip_tac >>
  drule_all bop_scalar_seq_run >>
  disch_then (qspecl_then [`func`, `PG`, `D`] strip_assume_tac) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  `run_inst_seq_mem_ok code s` by metis_tac[bodyFullAbiDecodeClampMemoryTheory.abi_decode_scalar_seq_mem_ok] >>
  qexistsl_tac [`G'`, `tn'`] >> simp[] >>
  rpt strip_tac >> fs[lookup_var_def, op_taint_def]
QED

Theorem memory_count_scalar_suffix[local]:
  abi_decode_le_guard cnt (Lit (n2w maxn)) sl = ((),sc) /\ hi <> Lit 0w /\
  (abi_decode_dynarray_memory_end_guard pos cnt stride hi sc = ((),sf) \/
   abi_decode_bytes_end_guard pos cnt hi sc = ((),sf)) ==>
  inst_extends sl sf /\ sl.cs_next_var <= sf.cs_next_var /\
  EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode) (emitted_insts sl sf) /\
  ?C. bop_scalar_seq {x | not_fresh_at sl x} ({pos;cnt;hi} UNION IMAGE Lit UNIV)
        (emitted_insts sl sf) C /\ ({pos;cnt;hi} SUBSET C)
Proof
  strip_tac >>
  qpat_x_assum `abi_decode_le_guard _ _ _ = _` mp_tac >>
  simp[abi_decode_le_guard_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  qpat_x_assum `_ = ((),sf)` mp_tac >>
  simp[abi_decode_dynarray_memory_end_guard_eq,
    abi_decode_dynarray_end_guard_def, abi_decode_dynarray_end_def,
    abi_decode_bytes_end_guard_def, abi_decode_bytes_end_def,
    abi_decode_le_guard_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
    emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  gvs[inst_extends_def, emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, IS_PREFIX_APPEND, abi_decoder_reentry_opcode_def, mk_inst_def] >>
  rpt (CHANGED_TAC (simp[Once bop_scalar_seq_def, mk_inst_def, not_fresh_at_def, IN_IMAGE])) >>
  simp[INSERT_SUBSET, SUBSET_DEF, IN_IMAGE]
QED

(* The load cuts give the address its read span. The bound checks after
   the load touch only registers, preserving that span and its ghosts. *)
Theorem abi_decode_memory_count_prefix_certificate:
  compile_abi_dec_addr (Var source) pos sa = (addr,sb) /\
  abi_decode_count_guard MLOAD addr maxn sb = (cnt,sc) /\ hi <> Lit 0w /\
  (abi_decode_dynarray_memory_end_guard pos cnt stride hi sc = ((),sf) \/
   abi_decode_bytes_end_guard pos cnt hi sc = ((),sf)) /\
  run_inst_seq (emitted_insts sa sf) s = OK u /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  abi_decode_ptr_window G tn s source (n2w B) L /\
  eval_operand pos s = SOME (n2w p) /\
  op_prov G pos = NONE /\ op_taint tn pos = {} /\
  op_prov G hi = NONE /\ op_taint tn hi = {} /\
  not_fresh_at sa source /\
  (!x. pos = Var x \/ hi = Var x ==> not_fresh_at sa x) /\
  32 <= width /\ p+width <= L /\
  B+L < dimword (:256) /\ B+L <= s.vs_alloca_next ==>
  ?ar H th. addr = Var ar /\ not_fresh_at sf ar /\
    inst_extends sa sf /\ sa.cs_next_var <= sf.cs_next_var /\
    EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode /\
               i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
               i.inst_opcode <> ALLOCA)
      (emitted_insts sa sf) /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sf) s H th /\
    run_inst_seq_mem_ok (emitted_insts sa sf) s /\
    u = s with vs_vars := u.vs_vars /\
    abi_decode_ptr_window H th u ar (n2w (B+p)) width /\
    abi_decode_ptr_window H th u source (n2w B) L /\
    eval_operand cnt u = SOME (mload (B+p) s) /\
    op_prov H cnt = NONE /\ op_taint th cnt = {} /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
       FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)) /\
    th.t_mem = tn.t_mem /\ th.t_stor = tn.t_stor /\
    th.t_trans = tn.t_trans /\ th.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `compile_abi_dec_addr _ _ _ = _`
    (assume_tac o SIMP_RULE (srw_ss()) [compile_abi_dec_addr_def]) >>
  `?sl. emit_op MLOAD [addr] sb = (cnt,sl) /\
        abi_decode_le_guard cnt (Lit (n2w maxn)) sl = ((),sc)` by
    (qpat_x_assum `abi_decode_count_guard _ _ _ _ = _` mp_tac >>
     simp[abi_decode_count_guard_def, abi_decode_le_guard_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[]) >>
  drule_all memory_count_scalar_suffix >> strip_tac >>
  qpat_assum `emit_op ADD _ _ = _` (mp_then Any strip_assume_tac emit_op_facts) >>
  qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any strip_assume_tac emit_op_facts) >>
  gvs[] >>
  drule_all abi_decode_array_position_load_cut >>
  disch_then (qspecl_then [`func`, `PG`, `D`] (qx_choosel_then [`Gl`, `tl`, `loaded`]
    strip_assume_tac)) >>
  `inst_extends sa sl` by metis_tac[inst_extends_emit_op, inst_extends_trans] >>
  `emitted_insts sa sf = emitted_insts sa sl ++ emitted_insts sl sf` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  `EVERY (\i. abi_decoder_reentry_opcode i.inst_opcode /\
              i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
               i.inst_opcode <> ALLOCA)
      (emitted_insts sa sl)` by
    (`emitted_insts sa sl = emitted_insts sa sb ++ emitted_insts sb sl` by
       (irule emitted_insts_append >> imp_res_tac inst_extends_emit_op >> fs[inst_extends_def]) >>
     imp_res_tac emitted_insts_emit_op >>
     simp[abi_decoder_reentry_opcode_def, is_terminator_def, mk_inst_def]) >>
  `run_inst_seq (emitted_insts sl sf) loaded = OK u` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sf) s = OK u` mp_tac >>
     asm_simp_tac bool_ss [bop_run_inst_seq_append_ok] >> strip_tac >> gvs[]) >>
  drule bop_scalar_seq_opcodes >> simp_tac bool_ss [EVERY_CONJ] >> strip_tac >>
  qabbrev_tac `lp = loaded with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa sl)` >>
  qabbrev_tac `up = u with vs_inst_idx := lp.vs_inst_idx` >>
  `run_inst_seq (emitted_insts sl sf) lp = OK up` by
    (qunabbrev_tac `up` >> qunabbrev_tac `lp` >>
     simp[run_inst_seq_inst_idx, exec_result_map_def, EVERY_CONJ]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp lp)` by
    (`allocas_below_fmp lp <=> allocas_below_fmp s` by
       (qpat_assum `(loaded with vs_vars := _) = _`
          (mp_tac o Q.AP_TERM `allocas_below_fmp`) >>
        simp[Abbr `lp`, allocas_below_fmp_def]) >> simp[]) >>
  `!op. op IN ({pos;Var out';hi} UNION IMAGE Lit UNIV) ==>
    op_prov Gl op = NONE /\ op_taint tl op = {}` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x loaded = _ /\ _` mp_tac >>
     qpat_assum `!x. pos = Var x \/ hi = Var x ==> _` mp_tac >>
     qpat_assum `op_prov G pos = NONE` mp_tac >>
     qpat_assum `op_taint tn pos = {}` mp_tac >>
     qpat_assum `op_prov G hi = NONE` mp_tac >>
     qpat_assum `op_taint tn hi = {}` mp_tac >>
     qpat_assum `op_prov Gl (Var out') = NONE` mp_tac >>
     qpat_assum `op_taint tl (Var out') = {}` mp_tac >>
     POP_ASSUM_LIST kall_tac >>
     Cases_on `pos` >> Cases_on `hi` >>
     simp[IN_IMAGE, DISJ_IMP_THM, FORALL_AND_THM] >>
     rpt strip_tac >> gvs[op_prov_def, op_taint_def]) >>
  drule_all abi_decode_scalar_run_frame >>
  disch_then (qspecl_then [`func`, `PG`, `D`] (qx_choosel_then [`H`, `th`] strip_assume_tac)) >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sf) s H th` by
    (qunabbrev_tac `lp` >>
     `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sl)` by fs[EVERY_CONJ] >>
     drule_all bop_inst_seq_ptr_append >> simp[]) >>
  `run_inst_seq_mem_ok (emitted_insts sl sf) loaded` by
    (irule bodyFullAbiDecodeClampMemoryTheory.abi_decode_scalar_seq_mem_ok >>
     metis_tac[]) >>
  `run_inst_seq_mem_ok (emitted_insts sa sf) s` by
    (simp[] >> irule run_inst_seq_mem_ok_append >> simp[] >>
     rpt strip_tac >> gvs[]) >>
  `u = loaded with vs_vars := u.vs_vars /\
   (!x. not_fresh_at sl x ==> lookup_var x u = lookup_var x loaded)` by
    (mp_tac (Q.INST [`R` |-> `{x | not_fresh_at sl x}`,
        `A` |-> `{pos;Var out';hi} UNION IMAGE Lit UNIV`, `B` |-> `C`,
        `code` |-> `emitted_insts sl sf`, `s` |-> `loaded`, `t` |-> `u`]
        bop_scalar_seq_runtime_frame) >> simp[lookup_var_def]) >>
  `u = s with vs_vars := u.vs_vars` by
    (qpat_assum `u = loaded with vs_vars := _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `(loaded with vs_vars := _) = _` mp_tac >>
     simp[venom_state_component_equality]) >>
  `!x. not_fresh_at sl x ==> lookup_var x u = lookup_var x loaded /\
     FLOOKUP H x = FLOOKUP Gl x /\ op_taint th (Var x) = op_taint tl (Var x)` by
    (fs[] >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> not_fresh_at sl x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `abi_decode_ptr_window H th u out (n2w (B+p)) width /\
   abi_decode_ptr_window H th u source (n2w B) L` by
    (conj_tac >> irule abi_decode_ptr_window_frame >>
     qexistsl [`Gl`, `loaded`, `tl`] >> simp[]) >>
  `not_fresh_at sf out` by
    (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sl` >> simp[]) >>
  `inst_extends sa sf` by (irule inst_extends_trans >> qexists_tac `sl` >> simp[]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sl)` by
    (`emitted_insts sa sl = emitted_insts sa sb ++ emitted_insts sb sl` by
       (irule emitted_insts_append >> imp_res_tac inst_extends_emit_op >> fs[inst_extends_def]) >>
     imp_res_tac emitted_insts_emit_op >> simp[mk_inst_def]) >>
  drule bodyFullAbiDecodeScalarNoAllocaTheory.abi_decode_scalar_seq_no_alloca >> strip_tac >>
  `op_prov H (Var out') = NONE /\ op_taint th (Var out') = {}` by
    (qpat_assum `!op. op IN C ==> _` (qspec_then `Var out'` mp_tac) >> simp[]) >>
  `lookup_var out' u = SOME (mload (B+p) s)` by
    (qpat_assum `!x. not_fresh_at sl x ==> lookup_var x u = _`
      (qspec_then `out'` mp_tac) >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint th (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >>
     qpat_assum `!x. not_fresh_at sl x ==> _ /\ _ /\ _` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> _ /\ _ /\ _` (qspec_then `x` mp_tac) >>
     simp[]) >>
  qexistsl [`H`, `th`] >>
  fs[EVERY_APPEND, EVERY_CONJ, eval_operand_def]
QED
