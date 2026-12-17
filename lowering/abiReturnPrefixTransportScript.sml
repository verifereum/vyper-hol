Theory abiReturnPrefixTransport
Ancestors
  instIdxIndep
  abiReturnSize abiMalformedRecursiveInterface
  abiMalformedPruneState abiDecoderReentry freshWrites
  exprLoweringProps builtinSimple emitHelperProps exprLowering emitHelper
  compileEnv loweringStateRelDefs venomExecSemantics venomState venomInst finite_map words list rich_list

Definition abi_return_decode_ready_def:
  abi_return_decode_ready (H:(bool # bytes32 # type_value) list # num list)
      ctx func cenv cx es a sites dstid live base_op dst
      B cap bs d n s <=>
    stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv a /\
    abi_malformed_allocated_window live B (LENGTH (TAKE cap bs)) (TAKE cap bs) s /\
    live NOTIN sites /\ live <> dstid /\ dstid NOTIN sites /\
    abi_malformed_destination func cenv es.scopes dstid d n s /\
    d + n < dimword (:256) /\ eval_operand base_op s = SOME (n2w B) /\
    eval_operand dst s = SOME (n2w d) /\
    EVERY (abi_decoder_operand_live a.cs_next_var) [base_op;dst]
End

Theorem abi_return_size_outputs[local]:
  compile_return_value_decode lo cap a = (hi,b) ==>
  hi <> Lit 0w /\
  EVERY (\i. (fresh_write_op i.inst_opcode \/ i.inst_opcode = RETURNDATASIZE) /\
    EVERY (\x. ~not_fresh_at a x) i.inst_outputs) (emitted_insts a b)
Proof
  simp[compile_return_value_decode_def, builtinSimpleTheory.compile_select_def,
       comp_bind_def, comp_ignore_bind_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >>
  gvs[emit_op_def, emit_void_def, fresh_var_def, fresh_id_def, emit_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  pure_rewrite_tac[emitted_insts_def] >>
  simp_tac (srw_ss()) [] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND, APPEND] >>
  simp_tac (srw_ss()) [mk_inst_def, fresh_write_op_def, not_fresh_at_def] >>
  rpt conj_tac >> qexists_tac `a.cs_next_var` >> simp[]
QED

Theorem abi_return_size_reserved:
  compile_return_value_decode lo cap a = (hi,b) /\
  run_inst_seq (emitted_insts a b) s = OK u ==>
  !x. not_fresh_at a x ==> lookup_var x u = lookup_var x s
Proof
  strip_tac >> drule abi_return_size_outputs >> strip_tac >>
  mp_tac (Q.SPECL [`emitted_insts a b`, `not_fresh_at a`, `s`, `u`]
    run_inst_seq_protected_frame) >>
  impl_tac >- (
    reverse conj_tac >- simp[] >>
    map_every qx_gen_tac [`i`, `s1`, `t1`] >> strip_tac >>
    qpat_x_assum `EVERY _ (emitted_insts a b)` mp_tac >>
    rewrite_tac[EVERY_MEM] >> disch_then (qspec_then `i` mp_tac) >>
    simp[] >> disch_then assume_tac >>
    Cases_on `i.inst_opcode = RETURNDATASIZE`
    >- (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
        simp[step_inst_base_opcode_eqs, exec_read0_def, AllCaseEqs()] >>
        strip_tac >> gvs[update_var_def, venom_state_component_equality] >>
        rpt strip_tac >> gvs[EVERY_MEM] >>
        `x <> out` by metis_tac[] >>
        qpat_x_assum `_ = t1.vs_vars` (SUBST1_TAC o SYM) >>
        simp[FLOOKUP_UPDATE]) >>
    conj_tac >- metis_tac[step_fresh_write_op] >>
    rpt strip_tac >>
    `~MEM x i.inst_outputs` by (fs[EVERY_MEM] >> metis_tac[]) >>
    metis_tac[step_fresh_write_op]) >>
  simp[lookup_var_def]
QED

Theorem abi_return_prefix_transport:
  abi_return_decode_ready H ctx func cenv cx es a sites dstid live src dst
    B cap bs d n s /\
  a.cs_next_var <= b.cs_next_var /\
  u = (s with vs_vars := u.vs_vars) with vs_inst_idx := j /\
  (!x. not_fresh_at a x ==> lookup_var x u = lookup_var x s) ==>
  abi_return_decode_ready H ctx func cenv cx es b sites dstid live src dst
    B cap bs d n u
Proof
  simp_tac bool_ss [abi_return_decode_ready_def, EVERY_DEF] >> strip_tac >>
  `stmt_state_rel H ctx func cenv cx es u` by
    (qpat_assum `u = _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp[stmt_state_rel_inst_idx] >>
     irule abi_malformed_reserved_vars_state >> simp[] >> qexists_tac `a` >>
     simp[GSYM lookup_var_def] >>
     qpat_assum `u = _` (fn th => first_x_assum (mp_tac o ONCE_REWRITE_RULE [th])) >>
     simp[lookup_var_def]) >>
  `u.vs_allocas = s.vs_allocas /\ u.vs_memory = s.vs_memory /\
   u.vs_labels = s.vs_labels` by
    (qpat_assum `u = _` (fn th => once_rewrite_tac [th]) >> simp[]) >>
  `eval_operand src u = SOME (n2w B) /\ eval_operand dst u = SOME (n2w d)` by
    (Cases_on `src` >> Cases_on `dst` >>
     fs[abi_decoder_operand_live_def, abi_decoder_older_vars_def, GSYM not_fresh_at_def,
        eval_operand_def, EVERY_DEF] >> metis_tac[]) >>
  `abi_malformed_allocated_window live B (LENGTH (TAKE cap bs)) (TAKE cap bs) u` by
    fs[abi_malformed_allocated_window_def] >>
  `abi_malformed_destination func cenv es.scopes dstid d n u` by
    (fs[abi_malformed_destination_def] >> qexistsl_tac [`inst`, `q`] >> simp[]) >>
  simp[] >> metis_tac[local_ptrs_reserved_next_var, abi_decoder_operand_live_mono]
QED

Theorem abi_return_end_entry:
  abi_return_decode_ready H ctx func cenv cx es st sites dstid live src dst
    B cap bs d n s /\
  hi <> Lit 0w /\ abi_decoder_operand_live st.cs_next_var hi /\
  eval_operand hi s = SOME (n2w (B+LENGTH (TAKE cap bs))) /\
  ALL_DISTINCT (fn_labels func) /\ retpc_shape_ok func ==>
  abi_malformed_entry H ctx func cenv cx es st sites dstid live
    (Lit 0w) hi src dst B (LENGTH (TAKE cap bs)) (TAKE cap bs) 0 d n s
Proof
  simp[abi_return_decode_ready_def, abi_malformed_entry_def,
       abi_decoder_operand_live_def]
QED
