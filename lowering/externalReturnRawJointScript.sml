(* A raw external return keeps one terminal state and ghost pair for every
   dead mask. Only the actual length prefix and payload must be clean. *)
Theory externalReturnRawJoint
Ancestors
  contextCodegenRelProps[qualified,ignore_grammar] contextActiveInstProps[qualified,ignore_grammar]
  context typedMemoryCopy[qualified,ignore_grammar] exprLowering exprLoweringProps freshWrites emitHelper
  augAssignPtrScalarRun augAssignPtrScalarCertificate fragGasSeqPtr
  bodyPtrBopScalarSeq bodyPtrBopScalarOutcome abiEncoderRounding
  bodyFullAbiDecodeClampMemory[qualified,ignore_grammar] instSeqPtrLo
  fragExec fragGasOriginPtrLoop fragGasOriginPtrDead fragExecMem
  bodyFullExtendStage[qualified,ignore_grammar] bodyPtrMakeArrayEmission
  bodyFullIfExpReach[qualified,ignore_grammar] contextRawReachable[qualified,ignore_grammar]
  augAssignFullLoadMemoryStep[qualified,ignore_grammar] exprPtrCtorImmStore[qualified,ignore_grammar]
  venomExecSemantics venomInstProofs venomMemDefs stateFrame unitTransformDefs
  stmtReasonLitFragMemory[qualified,ignore_grammar] stmtLoweringMono venomLayout[qualified,ignore_grammar] contractABI[qualified,ignore_grammar]
  finite_map rich_list pred_set string numposrep
  loweringStateRelDefs[qualified]
  exprSimMemDefs exprSimDefs vyperState vyperAST vyperValueOperation valueEncodingDefs
  vyperInterpreter[qualified]
  loweringPosts
  allocationPtr[qualified]
  vyperValue
  vyperTyping
  valueCopyBytes[qualified]
  exprSimProps[qualified]
  representationCleanPtr[qualified]
  rawReturnValue[qualified]
  rawReturnHalt rawReturnMem bodyPtrDefs fragGasOriginPtrExec
  fragGasOriginPtr fragGasPathPtr fragGasPathMem ptrSafeRun ptrDiscipline
  loweringHalt nonreentrantExit compileEnv venomState venomExecSemantics venomInst
  words finite_map contextCodegenRel ptrSafetyTransport
  fragGasSeqPtr fragGasSeqMem emitHelperProps fragGasEmitCtrl[qualified]
  codegenRel[qualified] memLocDefs[qualified] memSafeRun unitTransformDefs arithmetic list

Theorem raw_return_in_place_source:
  stmt_state_rel H ctx func ce cx mid t /\
  expr_val_at ce cx ty sa sm mid v op t /\ ptr_val_ok cx ty v op G tn t /\
  expr_store_bound cx ty v op t /\ is_bytestring_type ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ value_has_type tv v /\
  expr_val_rel cx ty v op t /\ v = BytesV bs ==>
  ?p w. op = Var p /\ eval_operand (Var p) t = SOME w /\
    ptr_covers G tn p t (32 + LENGTH bs) /\
    mload (w2n w) t = n2w (LENGTH bs) /\
    read_memory (w2n (w + 32w)) (LENGTH bs) t = bs /\
    LENGTH bs < dimword (:256) /\
    w2n w + 32 + LENGTH bs <= dimword (:256) /\
    w2n w + 32 + LENGTH bs <= t.vs_alloca_next /\
    (!i. w2n w <= i /\ i < w2n w + 32 + LENGTH bs ==> i NOTIN tn.t_mem)
Proof
  strip_tac >>
  `~is_word_type ty` by metis_tac[valueCopyBytesTheory.is_bytestring_word_type] >>
  `?w. eval_operand op t = SOME w /\ val_in_memory tv v (w2n w) t.vs_memory` by
    fs[expr_val_rel_def] >>
  `tv <> BaseTV AddressT /\ (!k. tv <> BaseTV (BytesT (Fixed k)))` by
    (drule_all valueCopyBytesTheory.bytestring_type_value >> strip_tac >> simp[]) >>
  `val_footprint tv v = 32 + LENGTH bs` by
    (drule_all valueCopyBytesTheory.bytestring_type_value >> strip_tac >>
     gvs[vyperTypingTheory.value_has_type_def,val_footprint_def]) >>
  drule_at (Pat `stmt_state_rel _ _ _ _ _ _ _`)
    representationCleanPtrTheory.expr_val_at_raw_return_resources >>
  disch_then (qspecl_then [`ty`,`sa`,`sm`,`v`,`op`,`tv`,`w`,`G`,`tn`,`LENGTH bs`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qspecl_then [`get_tenv cx`,`ty`,`tv`,`v`,`w`,`t`] mp_tac
    rawReturnValueTheory.raw_return_value_read >>
  impl_tac >- fs[dimword_def,venomLayoutTheory.dimindex_256] >> strip_tac >>
  `w2n w + val_store_size tv v <= t.vs_alloca_next` by
    (qpat_assum `expr_store_bound _ _ _ _ _`
       (mp_tac o Q.SPECL [`tv`,`w`] o REWRITE_RULE [exprSimMemDefsTheory.expr_store_bound_def]) >>
     mp_tac (Q.SPECL [`tv`,`v`] exprSimPropsTheory.val_footprint_le_store_size) >>
     simp[] >> decide_tac) >>
  mp_tac (Q.SPECL [`tv`,`v`] exprSimPropsTheory.val_footprint_le_store_size) >>
  gvs[vyperValueTheory.raw_return_bytes_def] >> decide_tac
QED

(* Unlike literal-count return fragments, the actual suffix obtains its
   count from a clean MLOAD. The halt check works for every dead mask. *)
Theorem raw_return_operand_check:
  eval_operand a s = SOME w /\ eval_operand n s = SOME k /\
  op_taint tn a = {} /\ op_taint tn n = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  access_ok lo G fn (mk_inst id RETURN [a;n] []) s /\
  stor_taint_ok_at D tn s /\
  (!i. w2n w <= i /\ i < w2n w + w2n k ==> i NOTIN tn.t_mem) ==>
  ptr_inst_ok D lo 0 ctx fn G tn (mk_inst id RETURN [a;n] []) s
Proof
  strip_tac >>
  simp[ptr_inst_ok_def, taint_ok_def, mk_inst_def,
       source_memory_read_ranges_def, memory_range_of_operands_def] >>
  conj_tac >- metis_tac[] >>
  simp[step_inst_non_invoke] >>
  PURE_ONCE_REWRITE_TAC[step_inst_base_def] >>
  pure_rewrite_tac[instruction_accessors, instruction_accfupds, opcode_case_def] >>
  simp[step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
       halt_state_def, set_returndata_def, ret_taint_def] >>
  gvs[stor_taint_ok_at_def, pred_setTheory.SUBSET_DEF] >>
  rpt strip_tac >>
  qpat_x_assum `!i. _ ==> i NOTIN tn.t_mem`
    (qspec_then `w2n w + x` mp_tac) >> simp[]
QED

Theorem external_inf_return_halt_origin:
  emit_inst RETURN [Var dp;len] [] st = ((),en) /\
  fn_has_code st en func /\ ctx_has_dalloca ctx /\ allocas_below_fmp s /\
  allocas_from lo s /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  eval_operand (Var dp) s = SOME p /\ eval_operand len s = SOME (n2w (LENGTH bs)) /\
  LENGTH bs < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n p /\
  read_memory (w2n p) (LENGTH bs) s = bs /\
  ptr_covers G tn dp s (LENGTH bs) /\ op_taint tn len = {} /\
  (!i. w2n p <= i /\ i < w2n p + LENGTH bs ==> i NOTIN tn.t_mem) ==>
  !D. stor_taint_ok_at D tn s ==>
    gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Halt (halt_state (set_returndata bs s)),G,tn)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  qabbrev_tac `i = mk_inst st.cs_next_id RETURN [Var dp;len] []` >>
  drule emitted_insts_emit_inst >> strip_tac >>
  drule inst_extends_emit_inst >> strip_tac >>
  `en.cs_current_insts = st.cs_current_insts ++ [i]` by
    fs[inst_extends_def,Abbr `i`] >>
  drule_all (Q.SPEC `st` fragExecTheory.fn_has_code_same_block) >>
  disch_then (qx_choose_then `bb` strip_assume_tac) >>
  first_x_assum (qspec_then `0` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  `w2n (n2w (LENGTH bs):bytes32) = LENGTH bs` by simp[w2n_n2w] >>
  `step_inst_base i s = Halt (halt_state (set_returndata bs s))` by
    (drule_all (Q.SPECL [`Var dp`,`len`,`p`,`n2w (LENGTH bs):bytes32`,
       `st.cs_next_id`,`s`] step_RETURN) >>
     simp[Abbr `i`,GSYM read_memory_def]) >>
  `ptr_inst_ok D lo 0 ctx func G tn i s` by
    (qunabbrev_tac `i` >> irule raw_return_operand_check >>
     gvs[ptr_covers_def] >>
     simp[access_ok_def,instruction_accessors,source_memory_read_ranges_def,
          codegenRelTheory.source_memory_write_ranges_def,memory_range_of_operands_def] >>
     gvs[eval_operand_def,memLocDefsTheory.mem_read_ops_def,memLocDefsTheory.mem_write_ops_def] >>
     rpt strip_tac >> metis_tac[]) >>
  `mem_safe_step 0 ctx i s` by
    (simp[Abbr `i`,memSafeRunTheory.mem_safe_step_non_invoke,
       memSafeRunTheory.dalloca_no_wrap_non_dalloca,memSafeRunTheory.dalloca_size_bound_non_dalloca,
       inst_dload_in_section_def,instruction_accessors] >>
     disj2_tac >> simp[inst_mem_below_frontiers_def,instruction_accessors,
       source_memory_read_ranges_def,codegenRelTheory.source_memory_write_ranges_def,
       memory_range_of_operands_def]) >>
  irule (Q.INST [`bb` |-> `bb`,`i` |-> `i`] (SPEC_ALL fragGasEmitCtrlTheory.exit_inst_origin_ptr)) >>
  simp[Abbr `i`,gasEventsTheory.gas_events_step_def,gasCountTheory.gas_count_step_def,
       fragExecTheory.exit_result_def,step_inst_non_invoke,instruction_accessors]
QED

Theorem compile_external_return_raw_joint:
  compile_external_return (SOME (Var src)) prim T ei msz F nkey ut iv st =
    (x, st') /\
  fn_has_code st st' func /\ not_fresh_at st src /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  eval_operand (Var src) s = SOME p /\
  mload (w2n p) s = n2w (LENGTH bs) /\
  read_memory (w2n (p + 32w)) (LENGTH bs) s = bs /\
  LENGTH bs < dimword (:256) /\
  w2n p + 32 + LENGTH bs <= dimword (:256) /\
  w2n p + 32 + LENGTH bs <= s.vs_alloca_next /\
  ptr_covers G tn src s (32 + LENGTH bs) /\
  (!i. w2n p <= i /\ i < w2n p + 32 + LENGTH bs ==>
       i NOTIN tn.t_mem) ==>
  ?ss G' tn'.
    ss.vs_returndata = bs /\
    ss.vs_accounts = s.vs_accounts /\
    ss.vs_transient = s.vs_transient /\
    ss.vs_immutables = s.vs_immutables /\
    ss.vs_logs = s.vs_logs /\ ss.vs_requests = s.vs_requests /\
    ss.vs_pending_deletions = s.vs_pending_deletions /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp ss) /\
    !D. stor_taint_ok_at D tn s ==>
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Halt ss,G',tn')
Proof
  strip_tac >>
  drule compile_external_return_raw_mem_parts >> simp[] >> strip_tac >>
  `src <> len /\ src <> off` by metis_tac[] >>
  drule_all fragExecTheory.fn_has_code_same_block >> strip_tac >>
  qpat_x_assum `!i. _` (fn th =>
    map_every (fn n => mp_tac (Q.SPEC n th)) [`0`, `1`, `2`]) >>
  simp[] >> rpt strip_tac >>
  qabbrev_tac `i = mk_inst st.cs_next_id MLOAD [Var src] [len]` >>
  qabbrev_tac `j = mk_inst (st.cs_next_id + 1) ADD [Var src; Lit 32w] [off]` >>
  qabbrev_tac `k = mk_inst (st.cs_next_id + 2) RETURN [Var off; Var len] []` >>
  qabbrev_tac `u = update_var len (n2w (LENGTH bs)) s` >>
  qabbrev_tac `s1 = u with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `v = update_var off (p + 32w) s1` >>
  qabbrev_tac `s2 = v with vs_inst_idx := SUC s1.vs_inst_idx` >>
  qabbrev_tac `ss = halt_state (set_returndata bs s2)` >>
  qabbrev_tac `G1 = step_prov PG G i u` >>
  qabbrev_tac `tn1 = step_taint i s u tn` >>
  qabbrev_tac `G2 = step_prov PG G1 j v` >>
  qabbrev_tac `tn2 = step_taint j s1 v tn1` >>
  `step_inst_base i s = OK u` by
    (simp[Abbr `i`, Abbr `u`] >> metis_tac[step_MLOAD]) >>
  `eval_operand (Var src) s1 = SOME p` by
    gvs[Abbr `s1`, Abbr `u`, eval_operand_def, lookup_var_def,
        update_var_def, FLOOKUP_UPDATE] >>
  `step_inst_base j s1 = OK v` by
    (simp[Abbr `j`, Abbr `v`] >> irule step_ADD >> simp[eval_operand_def]) >>
  `step_inst_base k s2 = Halt ss` by
    (qspecl_then [`Var off`, `Var len`, `p + 32w`,
                  `n2w (LENGTH bs)`, `st.cs_next_id + 2`, `s2`]
       mp_tac step_RETURN >>
     gvs[Abbr `k`, Abbr `ss`, Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`,
         eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
         read_memory_def]) >>
  qexistsl_tac [`ss`, `G2`, `tn2`] >>
  `(!D. stor_taint_ok_at D tn s ==>
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Halt ss,G2,tn2))` suffices_by
    (strip_tac >> simp[Abbr `ss`, Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`,
       halt_state_def, set_returndata_def, update_var_def, allocas_below_fmp_def] >>
     fs[allocas_below_fmp_def]) >>
  gen_tac >> strip_tac >>
  `ptr_inst_ok D lo 0 ctx func G tn i s` by suspend "load_check" >>
  `ptr_inst_ok D lo 0 ctx func G1 tn1 j s1` by suspend "add_check" >>
  `ptr_inst_ok D lo 0 ctx func G2 tn2 k s2` by suspend "return_check" >>
  `gas_path_mem ctx func s 0 (Halt ss)` by suspend "memory_path" >>
  irule gas_zero_paths_joint >> simp[fragExecTheory.exit_result_def] >>
  `gas_path_ptr_edge F D lo ctx func PG G tn s 0 G1 tn1 (OK s1)` by
    (map_every qunabbrev_tac [`G1`, `tn1`, `s1`, `i`] >>
     irule ((SIMP_RULE (srw_ss()) [] (Q.INST [`retaint` |-> `F`] straight_line_ptr_edge)) |> Q.INST
       [`i` |-> `mk_inst st.cs_next_id MLOAD [Var src] [len]`] |>
       SRULE [instruction_accessors, is_terminator_def]) >>
     metis_tac[]) >>
  `gas_path_ptr_edge F D lo ctx func PG G1 tn1 s1 0 G2 tn2 (OK s2)` by
    (map_every qunabbrev_tac [`G2`, `tn2`, `s2`, `j`] >>
     irule ((SIMP_RULE (srw_ss()) [] (Q.INST [`retaint` |-> `F`] straight_line_ptr_edge)) |> Q.INST
       [`i` |-> `mk_inst (st.cs_next_id + 1) ADD [Var src; Lit 32w] [off]`] |>
       SRULE [instruction_accessors, is_terminator_def]) >>
     gvs[Abbr `s1`, Abbr `u`, update_var_def,
         arithmeticTheory.ADD1] >> metis_tac[]) >>
  `gas_path_ptr_edge F D lo ctx func PG G2 tn2 s2 0 G2 tn2 (Halt ss)` by
    suspend "return_edge" >>
  metis_tac[gas_path_ptr_rules, arithmeticTheory.ADD_CLAUSES,
            fragExecTheory.exit_result_def]
QED

Resume compile_external_return_raw_joint[load_check]:
  gvs[ptr_covers_def, eval_operand_def] >>
  simp[ptr_inst_ok_def, Abbr `i`, taint_ok_def, instruction_accessors,
       step_inst_non_invoke] >>
  conj_tac >-
    (simp[access_ok_def, instruction_accessors,
          codegenRelTheory.source_memory_write_ranges_def, source_memory_read_ranges_def,
          memory_range_of_operands_def, memLocDefsTheory.mem_read_ops_def,
          memLocDefsTheory.mem_write_ops_def,
          eval_operand_def] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,
                                        arithmeticTheory.LESS_EQ_ADD]) >>
  simp[Abbr `u`, update_var_def]
QED

Resume compile_external_return_raw_joint[add_check]:
  simp[ptr_inst_ok_def, Abbr `j`, instruction_accessors,
       access_ok_def, taint_ok_def,
       codegenRelTheory.source_memory_write_ranges_def,
       source_memory_read_ranges_def, step_inst_non_invoke] >>
  conj_tac >-
    (qpat_x_assum `Abbrev (tn2 = _)` kall_tac >>
     gvs[ptr_covers_def] >>
     simp[Abbr `tn1`, Abbr `i`, step_taint_def,
          set_var_taint_def, op_taint_def, FLOOKUP_UPDATE,
          instruction_accessors] >>
     gen_tac >> Cases_on `op = Var src` >- gvs[op_taint_def] >>
     Cases_on `op = Lit 32w` >> simp[op_taint_def]) >>
  simp[Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def, allocas_from_def] >>
  gvs[allocas_from_def]
QED

Resume compile_external_return_raw_joint[return_check]:
  qunabbrev_tac `k` >> irule raw_return_operand_check >>
  simp[Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE, allocas_from_def] >>
  conj_tac >-
    (gvs[eval_operand_def, lookup_var_def] >>
     simp[Abbr `tn2`, Abbr `j`, step_taint_def, set_var_taint_def,
         op_taint_def, instruction_accessors, FLOOKUP_UPDATE, out_taint_def,
         eval_operand_def, lookup_var_def, update_var_def]) >>
  conj_tac >-
    (simp[Abbr `tn2`, Abbr `tn1`, Abbr `j`, Abbr `i`,
          step_taint_def, set_var_taint_def, op_taint_def,
          instruction_accessors, FLOOKUP_UPDATE, out_taint_def,
          eval_operand_def] >>
     gvs[eval_operand_def] >>
     simp[mem_word_taint_def, pred_setTheory.EXTENSION] >>
     rpt strip_tac >>
     qpat_x_assum `!i. _ ==> i NOTIN tn.t_mem`
       (qspec_then `w2n p + x` mp_tac) >> simp[] >>
     Cases_on `x < 32` >> simp[]) >>
  conj_tac >-
    (simp[Abbr `tn2`, Abbr `tn1`, Abbr `j`, Abbr `i`,
          step_taint_def, mem_taint_def, new_site_bytes_def, step_writes_def,
          written_taint_def, range_bytes_def, instruction_accessors,
          codegenRelTheory.source_memory_write_ranges_def, update_var_def,
          FLOOKUP_DEF] >>
     Cases_on `LENGTH bs = 0` >- simp[] >>
     `w2n (p + 32w) = w2n p + 32` by
       (simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w,
              wordsTheory.dimword_def] >>
        gvs[wordsTheory.dimword_def] >>
        Cases_on `bs` >> gvs[]) >>
     simp[] >> rpt strip_tac >>
     qpat_x_assum `!i. _ ==> i NOTIN tn.t_mem`
       (qspec_then `i` mp_tac) >> simp[] >> metis_tac[]) >>
  conj_tac >-
    gvs[stor_taint_ok_at_def, Abbr `tn2`, Abbr `tn1`, Abbr `j`, Abbr `i`,
        step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def,
        instruction_accessors] >>
  gvs[ptr_covers_def, eval_operand_def, lookup_var_def] >>
  simp[access_ok_def, instruction_accessors,
       codegenRelTheory.source_memory_write_ranges_def, source_memory_read_ranges_def,
       memory_range_of_operands_def, memLocDefsTheory.mem_read_ops_def,
       memLocDefsTheory.mem_write_ops_def, eval_operand_def, lookup_var_def,
       FLOOKUP_UPDATE] >>
  simp[Abbr `G2`, Abbr `G1`, Abbr `j`, Abbr `i`, step_prov_def,
       out_prov_def, set_prov_def, first_prov_def, op_prov_def,
       instruction_accessors, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  rpt strip_tac >>
  `w2n (p + 32w) = w2n p + 32` by
    (simp[wordsTheory.word_add_def, wordsTheory.w2n_n2w,
          wordsTheory.dimword_def] >>
     gvs[wordsTheory.dimword_def] >> Cases_on `bs` >> gvs[]) >>
  simp[]
QED

Resume compile_external_return_raw_joint[memory_path]:
  `inst_mem_below_frontier i s /\ inst_dload_in_section i s` by
    (simp[Abbr `i`, instMemFrontierTheory.below_frontier_MLOAD,
          instruction_accessors] >> gvs[]) >>
  `inst_mem_below_frontier j s1 /\ inst_dload_in_section j s1` by
    (simp[Abbr `j`, instruction_accessors] >>
     irule instMemFrontierTheory.below_frontier_no_ranges >>
     simp[instruction_accessors]) >>
  `gas_path_mem_edge ctx func s 0 (OK s1)` by
    (map_every qunabbrev_tac [`s1`, `i`] >>
     irule (straight_line_mem_edge |> Q.INST
       [`i` |-> `mk_inst st.cs_next_id MLOAD [Var src] [len]`] |>
       SRULE [instruction_accessors, is_terminator_def]) >> metis_tac[]) >>
  `gas_path_mem_edge ctx func s1 0 (OK s2)` by
    (map_every qunabbrev_tac [`s2`, `j`] >>
     irule (straight_line_mem_edge |> Q.INST
       [`i` |-> `mk_inst (st.cs_next_id + 1) ADD [Var src; Lit 32w] [off]`] |>
       SRULE [instruction_accessors, is_terminator_def]) >>
     gvs[Abbr `s1`, Abbr `u`, update_var_def,
         arithmeticTheory.ADD1] >> metis_tac[]) >>
  `inst_mem_below_frontier k s2 /\ inst_dload_in_section k s2` by
    (simp[Abbr `k`, instruction_accessors,
          instMemFrontierTheory.below_frontier_RETURN,
          Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def,
          eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
     Cases_on `bs = []` >- simp[] >>
     `w2n (p + 32w) = w2n p + 32` by
       (simp[word_add_def, w2n_n2w, dimword_def] >>
        gvs[dimword_def] >> Cases_on `bs` >> gvs[]) >> simp[]) >>
  `gas_path_mem_edge ctx func s2 0 (Halt ss)` by
    (rewrite_tac[gas_path_mem_edge_def] >>
     conj_tac >-
       simp[Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def] >>
     qexistsl_tac [`0`, `bb`, `k`, `Halt ss`] >>
     simp[gasCountTheory.gas_count_step_def, memSafeRunTheory.mem_safe_step_non_invoke,
          step_inst_non_invoke, fragExecTheory.exit_result_def,
          Abbr `k`, instruction_accessors] >>
     gvs[Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def,
         arithmeticTheory.ADD1]) >>
  metis_tac[gas_path_mem_rules, arithmeticTheory.ADD_CLAUSES,
            fragExecTheory.exit_result_def]
QED

Resume compile_external_return_raw_joint[return_edge]:
  rewrite_tac[gas_path_ptr_edge_def] >>
  conj_tac >-
    simp[Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def] >>
  qexistsl_tac [`0`, `bb`, `k`] >>
  simp[gasCountTheory.gas_count_step_def, ptr_safe_step_def, step_inst_non_invoke,
       fragExecTheory.exit_result_def, Abbr `k`, instruction_accessors] >>
  gvs[Abbr `s2`, Abbr `v`, Abbr `s1`, Abbr `u`, update_var_def,
      arithmeticTheory.ADD1]
QED

Finalise compile_external_return_raw_joint

Theorem compile_external_return_raw_unlock_joint:
  compile_external_return (SOME (Var src)) prim T ei msz nr nkey T iv st =
    (x,st') /\
  fn_has_code st st' func /\ not_fresh_at st src /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  (nr /\ ~iv ==> ~s.vs_call_ctx.cc_static) /\
  eval_operand (Var src) s = SOME p /\
  mload (w2n p) s = n2w (LENGTH bs) /\
  read_memory (w2n (p + 32w)) (LENGTH bs) s = bs /\
  LENGTH bs < dimword (:256) /\
  w2n p + 32 + LENGTH bs <= dimword (:256) /\
  w2n p + 32 + LENGTH bs <= s.vs_alloca_next /\
  ptr_covers G tn src s (32 + LENGTH bs) /\
  (!i. w2n p <= i /\ i < w2n p + 32 + LENGTH bs ==>
       i NOTIN tn.t_mem) ==>
  ?ss G' tn'.
    ss.vs_returndata = bs /\
    ss.vs_accounts = s.vs_accounts /\
    ss.vs_transient =
      (if nr /\ ~iv then (tstore (n2w nkey) 0w s).vs_transient
       else s.vs_transient) /\
    ss.vs_immutables = s.vs_immutables /\
    ss.vs_logs = s.vs_logs /\ ss.vs_requests = s.vs_requests /\
    ss.vs_pending_deletions = s.vs_pending_deletions /\
    !H.
      dead_lo_ok H (DF H) lo cenv cx /\ stor_taint_ok_at (DF H) tn s ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (Halt ss,G',tn')
Proof
  strip_tac >>
  drule compile_external_return_unlock >> strip_tac >>
  `st1 =
     if nr /\ ~iv then
       st with <|cs_current_insts := st.cs_current_insts ++
         [mk_inst st.cs_next_id TSTORE [Lit (n2w nkey); Lit 0w] []];
         cs_next_id := st.cs_next_id + 1|>
     else st` by
    (match_mp_tac (Q.INST [`ut` |-> `T`] (SPEC_ALL optional_unlock_code)) >>
     asm_rewrite_tac[]) >>
  `cs_extends st st1 /\ st1.cs_next_var = st.cs_next_var` by
    (qpat_x_assum `st1 = _` SUBST1_TAC >>
     Cases_on `nr /\ ~iv` >>
     pop_assum (fn th => simp_tac (srw_ss()) [th,cs_extends_refl]) >>
     irule cs_extends_same_block >>
     simp_tac (srw_ss()) [rich_listTheory.IS_PREFIX_APPEND]) >>
  `cs_extends st1 st'` by
    (qpat_assum `compile_external_return _ _ T _ _ F _ _ _ st1 = _`
       (mp_tac o MATCH_MP (REWRITE_RULE [] (Q.INST [`nr` |-> `F`]
         (SPEC_ALL compile_external_return_raw_mem_parts)))) >>
     simp[]) >>
  `fn_has_code st st1 func /\ fn_has_code st1 st' func` by
    (match_mp_tac (Q.SPECL [`st`,`st1`,`st'`,`func`]
      fragExecTheory.fn_has_code_split) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`st'` |-> `st1`]
    (SPEC_ALL optional_transient_unlock_paths_joint)) >>
  impl_tac >- simp[] >> strip_tac >>
  drule optional_unlock_state >> strip_tac >>
  `u.vs_immutables = s.vs_immutables` by
    (qpat_assum `u = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `nr /\ ~iv` >> simp[tstore_def]) >>
  `not_fresh_at st1 src` by
    (qpat_assum `not_fresh_at st src` mp_tac >>
     qpat_assum `st1.cs_next_var = st.cs_next_var`
       (fn th => REWRITE_TAC [loweringStateRelDefsTheory.not_fresh_at_def, th])) >>
  `allocas_from lo u` by
    (qpat_assum `allocas_from lo s` mp_tac >>
     qpat_assum `u.vs_allocas = s.vs_allocas`
       (fn th => REWRITE_TAC [allocas_from_def, th])) >>
  `eval_operand (Var src) u = SOME p` by simp[] >>
  `mload (w2n p) u = n2w (LENGTH bs) /\
   read_memory (w2n (p + 32w)) (LENGTH bs) u = bs /\
   w2n p + 32 + LENGTH bs <= u.vs_alloca_next` by
    (map_every (fn pat => qpat_assum pat mp_tac)
       [`u.vs_alloca_next = s.vs_alloca_next`, `u.vs_memory = s.vs_memory`,
        `mload (w2n p) s = _`, `read_memory (w2n (p + 32w)) (LENGTH bs) s = _`,
        `w2n p + 32 + LENGTH bs <= s.vs_alloca_next`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[mload_def,read_memory_def]) >>
  `ptr_covers G tn' src u (32 + LENGTH bs)` by
    (qpat_assum `ptr_covers G tn src s (32 + LENGTH bs)` mp_tac >>
     qpat_assum `!op. eval_operand op u = eval_operand op s`
       (mp_tac o Q.SPEC `Var src`) >>
     qpat_assum `!op. op_taint tn' op = op_taint tn op`
       (mp_tac o Q.SPEC `Var src`) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[ptr_covers_def,eval_operand_def]) >>
  `!i. w2n p <= i /\ i < w2n p + 32 + LENGTH bs ==> i NOTIN tn'.t_mem` by
    (qpat_assum `tn'.t_mem = tn.t_mem` (fn th => PURE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `u = _` SUBST1_TAC >>
     Cases_on `nr /\ ~iv` >> fs[tstore_def, allocas_below_fmp_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`ut` |-> `T`, `st` |-> `st1`, `s` |-> `u`, `tn` |-> `tn'`]
    (SPEC_ALL compile_external_return_raw_joint)) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`ss`,`G1`,`tn1`] strip_assume_tac) >>
  qexistsl_tac [`ss`,`G1`,`tn1`] >>
  ntac 7 (conj_tac >- asm_rewrite_tac[]) >>
  gen_tac >> strip_tac >>
  `stor_taint_ok_at (DF H) tn' u` by
    (irule optional_transient_unlock_stor_taint >> metis_tac[]) >>
  qpat_assum `!D explicit. gas_origin_ptr_path F _ (s,G,tn) _ _`
    (qspecl_then [`DF H`,`explicit`]
      (mp_tac o MATCH_MP gas_origin_ptr_path_append)) >>
  disch_then (qspecl_then [`u`,`G`,`tn'`,`[]`,`Halt ss`,`G1`,`tn1`]
    mp_tac) >>
  impl_tac
  >- (conj_tac >- REFL_TAC >>
      qpat_assum `!D. stor_taint_ok_at D tn' u ==> _`
        (match_mp_tac o Q.SPEC `DF H`) >> first_assum ACCEPT_TAC) >>
  REWRITE_TAC [listTheory.APPEND_NIL]
QED

Theorem external_inf_return_size_run[local]:
  emit_op NOT [Lit 31w] a = (mask,a1) /\
  emit_op ADD [Var n;Lit 31w] a1 = (tmp,a2) /\
  emit_op AND [tmp;mask] a2 = (padded,s1) /\
  emit_op LT [padded;Var n] s1 = (wrapped,s2) /\
  emit_op ISZERO [wrapped] s2 = (ok,s3) /\
  emit_void ASSERT [ok] s3 = ((),s4) /\
  compile_safe_add padded (Lit 32w) (BaseT (UintT 256)) s4 = (payload,s5) /\
  compile_safe_add (Lit 32w) payload (BaseT (UintT 256)) s5 = (szop,s6) /\
  not_fresh_at a n /\ not_fresh_at a src /\
  eval_operand (Var n) s = SOME (n2w cnt) /\ cnt < 2 ** 254 ==>
  inst_extends a s6 /\ same_blocks a s6 /\ not_fresh_at s6 src /\
  scalar_code {n} (emitted_insts a s6) /\
  ?t B. run_inst_seq (emitted_insts a s6) s = OK t /\
    eval_operand szop t = SOME (n2w (64+contractABI$ceil32 cnt)) /\
    bop_scalar_seq {src} {Var n;Lit 31w;Lit 32w} (emitted_insts a s6) B /\ szop IN B
Proof
  strip_tac >>
  `cnt + 31 < dimword (:256) /\ 64 + contractABI$ceil32 cnt < dimword (:256)` by
    (mp_tac (Q.INST [`cnt` |-> `cnt:num`] abi_encoder_ceil32_bounds) >> fs[dimword_def,venomLayoutTheory.dimindex_256] >> decide_tac) >>
  drule abi_encoder_round_ceil32 >> strip_tac >>
  gvs[compile_safe_add_def,type_bits_def,is_signed_type_def,
      emit_op_def,emit_void_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
      fresh_id_def,fresh_var_def,emit_def] >>
  simp[inst_extends_def,same_blocks_def,emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC,rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[] >>
  conj_tac >- (irule not_fresh_at_mono >> qexists_tac `a` >> simp[]) >>
  qpat_x_assum `eval_operand _ _ = _` (assume_tac o REWRITE_RULE [eval_operand_def]) >>
  `!i. n <> STRING #"%" (toString (a.cs_next_var+i)) /\
       src <> STRING #"%" (toString (a.cs_next_var+i))` by fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
  `n <> STRING #"%" (toString a.cs_next_var) /\ src <> STRING #"%" (toString a.cs_next_var)` by
    fs[loweringStateRelDefsTheory.not_fresh_at_def] >>
  `cnt <= contractABI$ceil32 cnt /\ contractABI$ceil32 cnt < cnt + 32` by
    simp[abi_encoder_ceil32_bounds] >>
  `(n2w cnt:bytes32) + 31w && ~31w = n2w (contractABI$ceil32 cnt)` by
    (ONCE_REWRITE_TAC [WORD_AND_COMM] >>
     `~31w:bytes32 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w` by blastLib.BBLAST_TAC >>
     asm_rewrite_tac[]) >>
  `(n2w (contractABI$ceil32 cnt):bytes32) + 32w = n2w (contractABI$ceil32 cnt + 32) /\
   (n2w (contractABI$ceil32 cnt + 32):bytes32) + 32w = n2w (64+contractABI$ceil32 cnt)` by
    simp[word_add_n2w] >>
  conj_tac >- (ntac 14 (simp[Once scalar_code_def,scalar_shape_def,scalar_binary_def,
        scalar_unary_def,scalar_available_def,mk_inst_def]) >> simp[scalar_code_def]) >>
  simp[run_inst_seq_def,step_inst_base_opcode_eqs,mk_inst_def,exec_pure1_def,
       exec_pure2_def,eval_operand_def,lookup_var_update_var,ASCIInumbersTheory.toString_inj,
       w2n_n2w,bool_to_word_def] >>
  simp[w2n_n2w,bool_to_word_def,eval_operand_def,lookup_var_update_var,
       ASCIInumbersTheory.toString_inj] >>
  ntac 14 (simp[Once bop_scalar_seq_def,mk_inst_def]) >> simp[]
QED

Theorem external_inf_return_size_path[local]:
  bop_scalar_seq {src} A (emitted_insts a sb) B /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ fn_has_code a sb func /\
  inst_extends a sb /\ same_blocks a sb /\ allocas_from lo s /\
  scalar_code {n} (emitted_insts a sb) /\ Var n IN A /\
  ~s.vs_halted /\ s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts /\
  run_inst_seq (emitted_insts a sb) s = OK t ==>
  ?u Gf tnf.
    u = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (u with <|vs_vars := s.vs_vars; vs_inst_idx := s.vs_inst_idx|>) = s /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,Gf,tnf)) /\
    (!op. op IN B ==> op_taint tnf op = {}) /\
    lookup_var src u = lookup_var src s /\ FLOOKUP Gf src = FLOOKUP G src /\
    op_taint tnf (Var src) = op_taint tn (Var src) /\
    tnf.t_mem = tn.t_mem /\ tnf.t_stor = tn.t_stor /\
    tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm
Proof
  strip_tac >>
  drule_all (bop_scalar_seq_run |> Q.INST [`D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`]) >>
  disch_then (qspecl_then [`func`, `PG`] strip_assume_tac) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> GAS) (emitted_insts a sb)` by
    metis_tac[bop_scalar_seq_opcodes] >>
  `run_inst_seq_mem_ok (emitted_insts a sb) s` by metis_tac[bodyFullAbiDecodeClampMemoryTheory.abi_decode_scalar_seq_mem_ok] >>
  `(ctx_has_dalloca ctx ==>
    !pre i post u. emitted_insts a sb = pre ++ [i] ++ post /\
      run_inst_seq pre s = OK u ==> unitTransformDefs$dalloca_no_wrap i u /\
         (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u))` by
    (rpt strip_tac >>
     `MEM i (emitted_insts a sb)` by simp[MEM_APPEND] >>
     drule_all bop_scalar_seq_outputs >> simp[] >>
     Cases_on `i.inst_opcode = DALLOCA` >>
     simp[memSafeRunTheory.dalloca_no_wrap_non_dalloca,
          memSafeRunTheory.dalloca_size_bound_non_dalloca]) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  qexistsl_tac [`t with vs_inst_idx := LENGTH sb.cs_current_insts`,`G'`,`tn'`] >>
  simp[op_taint_def,lookup_var_def] >>
  conj_tac >- (qpat_assum `t = s with vs_vars := _` (once_rewrite_tac o single) >> simp[venom_state_component_equality]) >>
  fs[same_blocks_def] >> gen_tac >>
  irule emitted_origin_ptr_path >> simp[] >> qexists_tac `a` >> simp[] >>
  conj_tac >- (qpat_assum `ctx_has_dalloca _ ==> !pre i post u. _` mp_tac >> simp[]) >>
  `!v. v IN {n} ==> op_prov G (Var v) = NONE /\ op_taint tn (Var v) = {}` by simp[] >>
  drule_all scalar_code_inst_seq_ptr_lo >>
  disch_then (qspecl_then [`func`,`PG`,`D`] strip_assume_tac) >>
  `!code st P Tn P1 Tn1 P2 Tn2.
     inst_seq_ptr F D lo ctx func PG P Tn code st P1 Tn1 /\
     inst_seq_ptr F <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>
       0 ctx func PG P Tn code st P2 Tn2 ==> P1 = P2 /\ Tn1 = Tn2` by
    (Induct >> simp[inst_seq_ptr_def] >> rpt gen_tac >>
     Cases_on `step_inst_base h st` >> simp[] >> metis_tac[]) >>
  first_x_assum drule >> disch_then drule >> strip_tac >> gvs[]
QED

Theorem external_inf_return_size_prefix[local]:
  compile_bytestring_rounded_len (Var src) st = ((len,padded),s1) /\
  emit_op LT [padded;len] s1 = (wrapped,s2) /\
  emit_op ISZERO [wrapped] s2 = (ok,s3) /\
  emit_void ASSERT [ok] s3 = ((),s4) /\
  compile_safe_add padded (Lit 32w) (BaseT (UintT 256)) s4 = (payload,s5) /\
  compile_safe_add (Lit 32w) payload (BaseT (UintT 256)) s5 = (szop,s6) /\
  fn_has_code st s6 func /\ not_fresh_at st src /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ cnt < 2 ** 254 /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  eval_operand (Var src) s = SOME p /\ mload (w2n p) s = n2w cnt /\
  w2n p + 32 + cnt <= s.vs_alloca_next /\
  ptr_covers G tn src s (32+cnt) /\
  (!i. w2n p <= i /\ i < w2n p + 32 + cnt ==> i NOTIN tn.t_mem) ==>
  ?u Gf tf.
    not_fresh_at s6 src /\ ~u.vs_halted /\ u.vs_current_bb = s6.cs_current_bb /\
    u.vs_inst_idx = LENGTH s6.cs_current_insts /\
    eval_operand szop u = SOME (n2w (64+contractABI$ceil32 cnt)) /\ op_taint tf szop = {} /\
    (u with <|vs_vars := s.vs_vars; vs_inst_idx := s.vs_inst_idx|>) = s /\
    lookup_var src u = lookup_var src s /\ FLOOKUP Gf src = FLOOKUP G src /\
    op_taint tf (Var src) = op_taint tn (Var src) /\
    tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
    tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK u,Gf,tf)
Proof
  simp_tac bool_ss [compile_bytestring_rounded_len_def,comp_bind_def,comp_return_def] >>
  Cases_on `emit_op MLOAD [Var src] st` >> rename1 `emit_op MLOAD _ st = (v,a)` >>
  Cases_on `emit_op NOT [Lit 31w] a` >>
  Cases_on `emit_op ADD [v; Lit 31w] r` >>
  Cases_on `emit_op AND [q';q] r''` >>
  simp[] >> strip_tac >> gvs[] >>
  `inst_extends a s6 /\ same_blocks a s6` by
    (qpat_x_assum `emit_op MLOAD _ _ = _` kall_tac >>
     gvs[compile_safe_add_def,type_bits_def,is_signed_type_def,emit_op_def,
         emit_void_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
         fresh_id_def,fresh_var_def,emit_def] >>
     simp[inst_extends_def,emitted_insts_def,same_blocks_def] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC,rich_listTheory.DROP_LENGTH_APPEND] >> simp[]) >>
  `fn_has_code st a func /\ fn_has_code a s6 func` by
    (irule fn_has_code_split >> simp[] >> conj_tac
     >- metis_tac[ci_mono_emit_op,ci_mono_def,pairTheory.SND] >>
     fs[cs_extends_def,inst_extends_def,same_blocks_def] >> simp[rich_listTheory.IS_PREFIX_APPEND]) >>
  qpat_assum `emit_op MLOAD _ _ = _` (mp_then Any mp_tac emit_op_fetch_boundary) >>
  disch_then (qspecl_then [`s`,`func`] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`nv`,`bb`] strip_assume_tac) >>
  qpat_x_assum `v = Var nv` SUBST_ALL_TAC >>
  `not_fresh_at a src /\ not_fresh_at a nv` by
    (conj_tac >- (irule not_fresh_at_mono >> qexists_tac `st` >> simp[] >>
       gvs[emit_op_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
           fresh_id_def,fresh_var_def,emit_def]) >>
     metis_tac[typedMemoryCopyTheory.typed_copy_emit_op_fresh]) >>
  qabbrev_tac `i = mk_inst st.cs_next_id MLOAD [Var src] [nv]` >>
  qabbrev_tac `raw = update_var nv (mload (w2n p) s) s` >>
  qabbrev_tac `u = raw with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `G1 = step_prov PG G i raw` >>
  qabbrev_tac `tn1 = step_taint i s raw tn` >>
  qspecl_then [`\h:dead. T`,`I`,`lo`,`explicit`,`ctx`,`func`,`PG`,`st`,`Var src`,
     `p`,`s`,`G`,`tn`,`Var nv`,`a`,`nv`,`i`,`raw`,`u`,`G1`,`tn1`]
    (mp_tac o BETA_RULE) augAssignFullLoadMemoryStepTheory.augassign_mload_joint_step >>
  impl_tac
  >- (gvs[same_blocks_def] >> gen_tac >>
      simp[Abbr `i`] >> irule exprPtrCtorImmStoreTheory.ptr_inst_ok_mload_lo >>
      simp[ptr_covers_def] >> gvs[ptr_covers_def] >> metis_tac[]) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  `eval_operand (Var nv) u = SOME (n2w cnt)` by metis_tac[] >>
  `cnt < 2 ** 254` by simp[] >>
  mp_tac (Q.INST [`src` |-> `src:string`,`n` |-> `nv:string`,`s` |-> `u:venom_state`,
     `mask` |-> `q:operand`,`a1` |-> `r:compile_state`,`a2` |-> `r'':compile_state`,
     `tmp` |-> `q':operand`,`s1` |-> `r':compile_state`,`cnt` |-> `cnt:num`]
     (SPEC_ALL external_inf_return_size_run)) >>
  impl_tac >- simp[] >> strip_tac >>
  `allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (fs[Abbr `u`,Abbr `raw`,update_var_def,allocas_from_def,allocas_below_fmp_def] >> metis_tac[]) >>
  `!op. op IN {Var nv;Lit 31w;Lit 32w} ==> op_prov G1 op = NONE /\ op_taint tn1 op = {}` by
    (rpt strip_tac >> gvs[op_prov_def,op_taint_def]) >>
  `Var nv IN {Var nv;Lit 31w;Lit 32w}` by simp[] >>
  drule_all external_inf_return_size_path >>
  disch_then (qspecl_then [`explicit`,`PG`] mp_tac) >>
  disch_then (qx_choosel_then [`z`,`Gf`,`tf`] (map_every assume_tac o CONJUNCTS)) >>
  qexistsl_tac [`z`,`Gf`,`tf`] >>
  `op_taint tf szop = {}` by metis_tac[] >>
  qpat_assum `z with <|vs_vars := _; vs_inst_idx := _|> = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality]) >>
  `eval_operand szop z = SOME (n2w (64+contractABI$ceil32 cnt))` by
    (qpat_assum `z = t with vs_inst_idx := _` (once_rewrite_tac o single) >>
     Cases_on `szop` >> fs[eval_operand_def,lookup_var_def]) >>
  qpat_assum `!q. not_fresh_at st q ==> _` (qspec_then `src` strip_assume_tac) >>
  qpat_x_assum `z = t with vs_inst_idx := _` SUBST_ALL_TAC >>
  rfs[same_blocks_def,venom_state_component_equality,lookup_var_def,eval_operand_def] >>
  gen_tac >> irule gas_origin_ptr_path_trans >>
  qexistsl_tac [`G1`,`u`,`tn1`] >> simp[]
QED

Theorem external_inf_return_buffer_origin:
  compile_bytestring_rounded_len (Var src) st = ((len,padded),s1) /\
  emit_op LT [padded;len] s1 = (wrapped,s2) /\
  emit_op ISZERO [wrapped] s2 = (ok,s3) /\
  emit_void ASSERT [ok] s3 = ((),s4) /\
  compile_safe_add padded (Lit 32w) (BaseT (UintT 256)) s4 = (payload,s5) /\
  compile_safe_add (Lit 32w) payload (BaseT (UintT 256)) s5 = (szop,s6) /\
  compile_alloc_dynamic szop s6 = (buf,en) /\
  fn_has_code st en func /\ MEM func ctx.ctx_functions /\
  (!i u. frag_reachable ctx func s func i u /\ i.inst_opcode = DALLOCA ==> dalloca_fmp_headroom i u) /\
  not_fresh_at st src /\ allocas_from lo s /\ alloca_inv s /\
  alloca_room ctx func s /\ fmp_room ctx func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  eval_operand (Var src) s = SOME p /\ mload (w2n p) s = n2w cnt /\
  w2n p + 32 + cnt <= s.vs_alloca_next /\
  ptr_covers G tn src s (32+cnt) /\
  (!i. w2n p <= i /\ i < w2n p + 32 + cnt ==> i NOTIN tn.t_mem) ==>
  ?t G' tn' dp.
    buf = Var dp /\ not_fresh_at en dp /\ not_fresh_at en src /\
    eval_operand buf t = SOME s.vs_fmp /\ eval_operand (Var src) t = SOME p /\
    ptr_covers G' tn' dp t (64+contractABI$ceil32 cnt) /\
    ptr_covers G' tn' src t (32+cnt) /\
    (!i. w2n p <= i /\ i < w2n p + 32 + cnt ==> i NOTIN tn'.t_mem) /\
    ctx_has_dalloca ctx /\ allocas_below_fmp t /\ allocas_from lo t /\
    w2n t.vs_initial_fmp <= w2n s.vs_fmp /\
    w2n s.vs_fmp + 64 + contractABI$ceil32 cnt <= w2n t.vs_fmp /\
    t.vs_initial_fmp = s.vs_initial_fmp /\ t.vs_allocas = s.vs_allocas /\
    t.vs_alloca_next = s.vs_alloca_next /\ t.vs_memory = s.vs_memory /\
    alloca_inv t /\ alloca_room ctx func t /\
    t.vs_alloca_next + pending_alloca_size func t <= w2n t.vs_initial_fmp /\
    ~t.vs_halted /\ t.vs_current_bb = en.cs_current_bb /\
    t.vs_inst_idx = LENGTH en.cs_current_insts /\
    t.vs_call_ctx = s.vs_call_ctx /\ t.vs_accounts = s.vs_accounts /\
    t.vs_transient = s.vs_transient /\ t.vs_immutables = s.vs_immutables /\
    t.vs_logs = s.vs_logs /\ t.vs_requests = s.vs_requests /\
    t.vs_pending_deletions = s.vs_pending_deletions /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  `cs_extends st s6` by
    (gvs[compile_bytestring_rounded_len_def,compile_safe_add_def,type_bits_def,is_signed_type_def,
       emit_op_def,emit_void_def,comp_bind_def,comp_ignore_bind_def,comp_return_def,
       fresh_id_def,fresh_var_def,emit_def] >>
     simp[cs_extends_def,rich_listTheory.IS_PREFIX_APPEND]) >>
  `cs_extends s6 en` by
    (qpat_assum `compile_alloc_dynamic _ _ = _`
       (assume_tac o MATCH_MP typedMemoryCopyTheory.typed_copy_emit_op_mono o
        REWRITE_RULE [compile_alloc_dynamic_def]) >> fs[ci_mono_def]) >>
  drule_all fn_has_code_split >> strip_tac >>
  `emit_op DALLOCA [szop] s6 = (buf,en)` by fs[compile_alloc_dynamic_def] >>
  qabbrev_tac `inst = mk_inst s6.cs_next_id DALLOCA [szop] [STRING #"%" (toString s6.cs_next_var)]` >>
  `ctx_has_dalloca ctx` by
    (simp[ctx_has_dalloca_def,listTheory.EXISTS_MEM] >>
     qpat_assum `emit_op DALLOCA _ _ = _` (mp_then Any mp_tac emit_op_same_blocks) >>
     strip_tac >> qpat_assum `emit_op DALLOCA _ _ = _` (strip_assume_tac o MATCH_MP emitted_insts_emit_op) >>
     qpat_assum `fn_has_code s6 en func` (mp_then Any mp_tac stmtReasonLitFragMemoryTheory.fn_has_code_code) >>
     disch_then (qspec_then `emitted_insts s6 en` mp_tac) >>
     qpat_assum `emit_op DALLOCA _ _ = _` (strip_assume_tac o MATCH_MP emit_op_extends) >>
     fs[same_blocks_def] >> strip_tac >> qexists_tac `func` >> simp[] >>
     qexists_tac `inst` >> conj_tac >- (first_x_assum irule >> simp[Abbr `inst`]) >>
     simp[Abbr `inst`,mk_inst_def]) >>
  `s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp /\
   w2n s.vs_initial_fmp <= w2n s.vs_fmp /\ cnt < 2 ** 254` by
    (fs[fmp_room_def,alloca_room_def] >> decide_tac) >>
  drule_all external_inf_return_size_prefix >>
  disch_then (qspecl_then [`explicit`,`PG`] mp_tac) >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS)) >>
  `u.vs_halted = s.vs_halted /\ u.vs_alloca_next = s.vs_alloca_next /\
   u.vs_allocas = s.vs_allocas /\ u.vs_fmp = s.vs_fmp /\
   u.vs_initial_fmp = s.vs_initial_fmp /\ u.vs_memory = s.vs_memory` by
    fs[venom_state_component_equality] >>
  drule_all emit_op_fetch_boundary >>
  disch_then (qx_choosel_then [`dp`,`bb`] strip_assume_tac) >>
  `lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
   get_instruction bb u.vs_inst_idx = SOME inst /\ inst.inst_opcode = DALLOCA` by
    (fs[Abbr `inst`,mk_inst_def] >> metis_tac[]) >>
  `active_inst func inst u` by metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active] >>
  `frag_reachable ctx func s func inst u` by
    (qpat_assum `!D. gas_origin_ptr_path _ _ _ _ _`
       (strip_assume_tac o MATCH_MP gas_origin_ptr_path_projections o Q.SPEC `ARB:dead`) >>
     drule bodyFullIfExpReachTheory.ifexp_ptr_path_reachable >>
     disch_then (qspecl_then [`u`,`inst`] mp_tac) >>
     impl_tac >- (conj_tac >- (conj_tac >- simp[] >> qexistsl_tac [`bb`,`inst`] >>
       rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >> simp[]) >> simp[]) >> simp[]) >>
  `dalloca_fmp_headroom inst u` by metis_tac[] >>
  qabbrev_tac `req = 64 + contractABI$ceil32 cnt` >>
  `req < dimword (:256) /\ req <= 2 ** 255 /\
   venomLayout$ceil32 req <= 2 ** 255` by
    (mp_tac (Q.INST [`cnt` |-> `cnt:num`] abi_encoder_ceil32_bounds) >>
     simp[Abbr `req`,dimword_def,venomLayoutTheory.ceil32_def] >>
     fs[] >> rw[] >> decide_tac) >>
  `w2n (n2w req:bytes32) = req` by simp[w2n_n2w] >>
  `w2n u.vs_fmp + venomLayout$ceil32 (w2n (n2w req:bytes32)) < dimword (:256)` by
    (qpat_x_assum `dalloca_fmp_headroom inst u` mp_tac >>
     pure_rewrite_tac[dalloca_fmp_headroom_def] >>
     disch_then (fn th => first_assum (mp_tac o MATCH_MP th)) >>
     qpat_assum `w2n (n2w req:bytes32) = req` (pure_rewrite_tac o single) >>
     simp_tac bool_ss [MAX_DEF] >> COND_CASES_TAC >>
     strip_tac >> irule LESS_EQ_LESS_TRANS >> goal_assum drule >> simp[] >>
     irule LESS_EQ_TRANS >> qexists_tac `2 ** 255` >> simp[] >> first_assum ACCEPT_TAC) >>
  `LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==>
   dalloca_size_bound (mk_inst s6.cs_next_id DALLOCA [szop] [STRING #"%" (toString s6.cs_next_var)]) u` by
    (simp[dalloca_size_bound_def,mk_inst_def] >> rpt strip_tac >> gvs[] >> decide_tac) >>
  `allocas_from lo u /\ allocas_below_fmp u` by
    (fs[allocas_from_def,allocas_below_fmp_def] >> metis_tac[]) >>
  `~u.vs_halted` by simp[] >>
  drule_all (PURE_REWRITE_RULE [APPEND] bodyFullExtendStageTheory.extend_allocate_scratch) >>
  disch_then (qspecl_then [`PG`,`Gu`] mp_tac) >>
  strip_tac >>
  `scratch_name = dp` by fs[] >>
  qpat_x_assum `scratch_name = dp` SUBST_ALL_TAC >>
  `not_fresh_at en dp /\ not_fresh_at en src` by
    (conj_tac >- metis_tac[typedMemoryCopyTheory.typed_copy_emit_op_fresh] >>
     irule not_fresh_at_mono >> qexists_tac `s6` >> simp[] >>
     drule compile_alloc_dynamic_result >> simp[]) >>
  `dp <> src` by metis_tac[] >>
  qpat_assum `!x. not_fresh_at s6 x ==> _` (qspec_then `src` strip_assume_tac) >>
  qpat_assum `u with <|vs_vars := _; vs_inst_idx := _|> = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [venom_state_component_equality]) >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_call_ctx = s.vs_call_ctx /\
   t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
   t.vs_immutables = s.vs_immutables /\ t.vs_logs = s.vs_logs /\
   t.vs_requests = s.vs_requests /\ t.vs_pending_deletions = s.vs_pending_deletions` by
    (qpat_assum `t = update_var _ _ _ with vs_inst_idx := _`
       (once_rewrite_tac o single) >> simp[update_var_def]) >>
  `alloca_inv t /\ alloca_room ctx func t` by
    (fs[alloca_inv_def,allocas_non_overlapping_def,alloca_next_valid_def,alloca_room_def,
        pending_alloca_size_def] >> metis_tac[]) >>
  `t.vs_inst_idx = LENGTH en.cs_current_insts` by
    (qpat_assum `t = update_var _ _ _ with vs_inst_idx := _` (once_rewrite_tac o single) >> simp[]) >>
  qpat_x_assum `t = update_var _ _ _ with vs_inst_idx := _` kall_tac >>
  qpat_x_assum `dp = STRING _ _` kall_tac >>
  `t.vs_alloca_next + pending_alloca_size func t <= w2n t.vs_initial_fmp` by
    fs[pending_alloca_size_def] >>
  `ptr_covers Gf tf src t (32+cnt)` by
    (fs[ptr_covers_def] >> metis_tac[]) >>
  `!i. w2n p <= i /\ i < w2n p + 32 + cnt ==> i NOTIN tf.t_mem` by
    (gen_tac >> disch_tac >>
     qpat_assum `!i. _ ==> i NOTIN tn.t_mem` (qspec_then `i` mp_tac) >> simp[] >>
     `i < w2n s.vs_fmp` by decide_tac >> simp[NOT_LESS_EQUAL]) >>
  `w2n s.vs_fmp + 64 + contractABI$ceil32 cnt <= w2n t.vs_fmp` by
    (mp_tac (Q.SPEC `req` (GEN_ALL venomLayoutTheory.ceil32_ge)) >>
     simp[] >> simp[Abbr `req`]) >>
  qexistsl_tac [`t`,`Gf`,`tf`,`dp`] >>
  rfs[eval_operand_def] >>
  gen_tac >> irule gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gu`,`u`,`tu`] >> simp[]
QED
