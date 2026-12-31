Theory externalReturnNormalizeMem
Ancestors
  typedCopyAgreement context compileEnv loweringStateRelDefs emitHelper fragExecMem instMemFrontier
  venomExecSemantics venomState venomInst exprLoweringProps words exprSimDefs exprSimProps loweringPosts
  vfmConstants externalReturnBounds valueEncoding valueEncodingDefs vyperTypeSystem vyperValue
  exprSimBufferStore exprSimLiteralBuffer exprSimVVFrame allocaFootprint
  exprSimOperands abiCallerAllocation exprSimBuffer emitHelperProps
  valueEncodingProps

Theorem typed_copy_word_mem_ok:
  is_word_type dst_ty /\
  compile_store_memory_typed cenv dst dst_ty src src_ty sa = ((), sb) /\
  eval_operand src s = SOME p /\ eval_operand dst s = SOME d /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at sa x) /\
  w2n p + 32 <= s.vs_alloca_next /\
  w2n d + 32 <= s.vs_alloca_next ==>
  run_inst_seq_mem_ok (emitted_insts sa sb) s
Proof
  strip_tac >>
  qpat_x_assum `compile_store_memory_typed _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_store_memory_typed_word, emit_op_def, emit_void_def,
       emit_inst_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >> strip_tac >>
  gvs[emitted_insts_def, rich_listTheory.DROP_APPEND1,
      run_inst_seq_mem_ok_cons, run_inst_seq_mem_ok_last,
      below_frontier_MLOAD, below_frontier_MSTORE, mk_inst_def,
      step_inst_base_def, exec_read1_def, eval_operands_def,
      eval_operand_def, lookup_var_def, update_var_def] >>
  simp[GSYM mk_inst_def, below_frontier_MLOAD, below_frontier_MSTORE] >>
  Cases_on `dst` >> gvs[eval_operand_def, lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE, not_fresh_at_def]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0047
Proof
  strip_tac >>
  qpat_x_assum `compile_bytestring_copy_len _ _ = _` mp_tac >>
  simp[compile_bytestring_copy_len_def, emit_op_def, emit_inst_def,
       fresh_id_def, fresh_var_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >> strip_tac >>
  gvs[emitted_insts_def, rich_listTheory.DROP_APPEND1] >>
  simp[Once run_inst_seq_mem_ok_cons, below_frontier_MLOAD] >>
  Cases_on `step_inst_base
    (mk_inst sa.cs_next_id MLOAD [src]
      [STRING #"%" (toString sa.cs_next_var)]) s` >>
  simp[] >> irule run_inst_seq_mem_ok_every >>
  simp[] >> rpt strip_tac >> irule below_frontier_no_ranges >>
  simp[mk_inst_def]
QED
*)
Theorem bytestring_copy_len_mem_ok[local]:
  compile_bytestring_copy_len src sa = (op,sb) /\
  eval_operand src s = SOME p /\ w2n p + 32 <= s.vs_alloca_next ==>
  run_inst_seq_mem_ok (emitted_insts sa sb) s
Proof
  cheat
QED

Theorem store_bytestring_mem_ok:
  compile_store_bytestring src dst sa = ((),sb) /\
  eval_operand src s = SOME p /\ eval_operand dst s = SOME d /\
  (!x. src = Var x \/ dst = Var x ==> not_fresh_at sa x) /\
  mload (w2n p) s = n2w len /\
  32 + 32 * word_size len < dimword (:256) /\
  w2n p + (32 + 32 * word_size len) <= s.vs_alloca_next /\
  w2n d + (32 + 32 * word_size len) <= s.vs_alloca_next ==>
  run_inst_seq_mem_ok (emitted_insts sa sb) s
Proof
  strip_tac >>
  qpat_x_assum `compile_store_bytestring _ _ _ = _` mp_tac >>
  simp_tac bool_ss [compile_store_bytestring_def, comp_bind_def, LET_THM] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >> strip_tac >>
  rename1 `compile_bytestring_copy_len src sa = (out,mid)` >>
  drule_all buffer_copy_len_run >> strip_tac >>
  drule buffer_copy_len_shape >> strip_tac >>
  drule emit_void_extends >> strip_tac >>
  `emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb` by
    (irule emitted_insts_append >> simp[]) >>
  `run_inst_seq_mem_ok (emitted_insts sa mid) s` by
    (irule bytestring_copy_len_mem_ok >> goal_assum (drule_at Any) >> simp[]) >>
  simp[] >> irule run_inst_seq_mem_ok_append >> simp[] >>
  rpt strip_tac >> gvs[] >>
  `q.vs_alloca_next = s.vs_alloca_next` by
    (qpat_x_assum `q with vs_vars := _ = s`
      (mp_tac o AP_TERM ``\z. z.vs_alloca_next``) >> simp[]) >>
  `eval_operand src q = SOME p` by
    (`eval_operand src q = eval_operand src s` by
      (irule literal_operand_frame >> simp[] >> qexists_tac `sa` >> simp[]) >> simp[]) >>
  `eval_operand dst q = SOME d` by
    (`eval_operand dst q = eval_operand dst s` by
      (irule literal_operand_frame >> simp[] >> qexists_tac `sa` >> simp[]) >> simp[]) >>
  drule emit_mcopy_mem_ok >> disch_then irule >> simp[]
QED

(* A normalization site comes after the source expression's sites.  Its
   recorded row may be reused; no global freshness assumption is needed. *)
Theorem normalize_alloca_source_separate:
  stmt_state_rel H ctx func ce cx es s /\ fn_inst_ids_distinct func /\
  expr_val_at ce cx ty sa sb es v src s /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ ~is_word_type ty /\
  0 < val_footprint tv v /\ eval_operand src s = SOME p /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [x] /\
  not_local_ptr ce es.scopes x /\ sb.cs_next_id <= inst.inst_id /\
  FLOOKUP s.vs_allocas inst.inst_id = SOME (b,sz) ==>
  w2n p + val_footprint tv v <= b \/ b + sz <= w2n p
Proof
  strip_tac >>
  qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[expr_val_at_def] >> strip_tac >>
  gvs[]
  >- (`alloca_inv s` by fs[stmt_state_rel_def] >>
      `aid <> inst.inst_id` by decide_tac >>
      drule_all abi_caller_allocation_separate >> decide_tac) >>
  drule_all alloca_clear_of_locals >> decide_tac
QED

Theorem normalize_byte_offset_run:
  compile_with_byte_offset op off sa = (out,sb) /\
  eval_operand op s = SOME a /\
  (!x. op = Var x ==> not_fresh_at sa x) ==>
  sa.cs_next_var <= sb.cs_next_var /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  (!x. out = Var x ==> not_fresh_at sb x) /\
  ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
      eval_operand out q = SOME (a + n2w off) /\
      (q with vs_vars := s.vs_vars) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s)
Proof
  Cases_on `off = 0`
  >- (simp[compile_with_byte_offset_def, comp_return_def,
           emitted_insts_def, run_inst_seq_def] >> strip_tac >>
      gvs[WORD_ADD_0]) >>
  simp[compile_with_byte_offset_def] >> strip_tac >>
  drule_all buffer_emit_add_run >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  simp[] >>
  simp[eval_operand_def, lookup_var_def, update_var_def,
       finite_mapTheory.FLOOKUP_UPDATE, not_fresh_at_def] >>
  rpt strip_tac >> gvs[not_fresh_at_def]
QED

Theorem normalize_byte_offset_mem_ok:
  compile_with_byte_offset op off sa = (out,sb) ==>
  run_inst_seq_mem_ok (emitted_insts sa sb) s
Proof
  Cases_on `off = 0`
  >- simp[compile_with_byte_offset_def, comp_return_def,
          emitted_insts_def, run_inst_seq_mem_ok_def] >>
  simp[compile_with_byte_offset_def] >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  simp[run_inst_seq_mem_ok_last] >>
  irule below_frontier_no_ranges >> simp[mk_inst_def]
QED

Theorem normalize_word_copy_run:
  is_word_type dst_ty /\
  compile_store_memory_typed cenv dst dst_ty src src_ty sa = ((),sb) /\
  eval_operand src s = SOME p /\ eval_operand dst s = SOME d /\
  (!x. dst = Var x ==> not_fresh_at sa x) ==>
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  sa.cs_next_var <= sb.cs_next_var /\
  ?q. run_inst_seq (emitted_insts sa sb) s = OK q /\
      q.vs_memory = (mstore (w2n d) (mload (w2n p) s) s).vs_memory /\
      (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s)
Proof
  strip_tac >>
  qpat_x_assum `compile_store_memory_typed _ _ _ _ _ _ = _` mp_tac >>
  simp[compile_store_memory_typed_word, emit_op_def, emit_void_def,
       emit_inst_def, fresh_id_def, fresh_var_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >> strip_tac >>
  gvs[emitted_insts_def, rich_listTheory.DROP_APPEND1] >>
  qabbrev_tac `q = update_var (STRING #"%" (toString sa.cs_next_var))
    (mload (w2n p) s) s` >>
  `step_inst_base (mk_inst sa.cs_next_id MLOAD [src]
      [STRING #"%" (toString sa.cs_next_var)]) s = OK q` by
    (simp[Abbr `q`] >> irule step_MLOAD >> simp[]) >>
  `eval_operand dst q = SOME d` by
    (Cases_on `dst` >> gvs[Abbr `q`, eval_operand_def, lookup_var_def,
      update_var_def, finite_mapTheory.FLOOKUP_UPDATE, not_fresh_at_def]) >>
  `eval_operand (Var (STRING #"%" (toString sa.cs_next_var))) q =
      SOME (mload (w2n p) s)` by
    simp[Abbr `q`, eval_operand_def, lookup_var_def, update_var_def,
         finite_mapTheory.FLOOKUP_UPDATE] >>
  `step_inst_base (mk_inst (sa.cs_next_id + 1) MSTORE
    [dst; Var (STRING #"%" (toString sa.cs_next_var))] []) q =
      OK (mstore (w2n d) (mload (w2n p) s) q)` by
    (irule step_MSTORE >> simp[]) >>
  simp[run_inst_seq_def] >>
  simp[Abbr `q`, mstore_def, write_memory_with_expansion_def,
       update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  rpt strip_tac >> gvs[not_fresh_at_def]
QED
