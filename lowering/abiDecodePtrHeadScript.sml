(* Checked dynamic member selection for memory decoding. *)
Theory abiDecodePtrHead
Ancestors
  loweringStateRelDefs
  abiDecodePtrRead abiDecodePtrPrims abiDecoderGuard bodyPtrBopScalarCompile
  emitHelper emitHelperProps exprLoweringProps compileEnv list pred_set
  bodyPtrBopScalarSeq abiEncoder bodyPtrBopHashSuffix fragExec
  abiDecodePtrScalarReplay abiDecodePtrMemberFrame abiDecodePtrPosition
  abiDecodePtrNormalized abiDecodePtrSelectionPrefix assignTuplePtrLocalBytesCopy
  stmtReasonLitFragMemory words arithmetic freshWrites abiEncoderWindowSequence abiDecoderRange
  stateFrame fragExecPtr fragGasSeqPtr venomExecSemantics exprSimAccounts rich_list ptrDiscipline
  venomState finite_map abiDecodePtrMemberFrame bodyPtrDefs venomInst instIdxIndep
  ctorDeployMemoryRunPtrPrefixSteps decoderGhostFramePtr wordLoadStorePtr
  contextCodegenRel codegenRel ptrSafeRun logInstSeqPtr[qualified,ignore_grammar]
  defaultBytesGuardPrelude[qualified] bodyPtrBopScalarOutcome
  fragGasCopySeqLiftProps fragGasOriginPtr fragExecMem instMemFrontier memSafeRun unitTransformDefs
  allocasBelowFmpUpdatesProps

(* The actual-position ADD and its optional underflow guard are wholly scalar.
   This certificate says nothing about whether the guard succeeds. *)
Theorem abi_decode_position_suffix_scalar:
  emit_op ADD [pos;offset] sa = (actual,mid) /\
  (if hi = Lit 0w then sb = mid
   else abi_decode_ge_guard actual pos mid = ((),sb)) /\
  pos IN A /\ offset IN A /\
  (!x. x IN R ==> not_fresh_at sa x) ==>
  ?B. bop_scalar_seq R A (emitted_insts sa sb) B /\ actual IN B
Proof
  strip_tac >>
  `bop_scalar_seq R A (emitted_insts sa mid) (actual INSERT A)` by
    (irule bop_scalar_seq_emit_op >> simp[] >>
     qexistsl_tac [`ADD`, `[pos;offset]`] >> simp[]) >>
  Cases_on `hi = Lit 0w`
  >- (gvs[] >> qexists_tac `actual INSERT A` >> simp[]) >>
  `abi_decode_ge_guard actual pos mid = ((),sb)` by gvs[] >>
  `!x. x IN R ==> not_fresh_at mid x` by
    (drule emitted_insts_emit_op >> strip_tac >> fs[not_fresh_at_def] >>
     rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `?B. bop_scalar_seq R (actual INSERT A) (emitted_insts mid sb) B` by
    (irule defaultBytesGuardPreludeTheory.abi_decode_ge_guard_scalar >> simp[] >> metis_tac[]) >>
  `actual IN B` by
    (drule bodyPtrBopScalarCompileTheory.bop_scalar_seq_available >>
     simp[SUBSET_DEF]) >>
  imp_res_tac emit_op_extends >>
  drule abi_decode_ge_guard_shape >> strip_tac >>
  `emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb` by
    (irule emitted_insts_append >> fs[inst_extends_def]) >>
  qexists_tac `B` >> simp[] >> irule bop_scalar_seq_append >>
  qexists_tac `actual INSERT A` >> simp[]
QED

Theorem abi_decode_same_site_compare_pass:
  (opc = LT /\ w2n y <= w2n x \/ opc = GT /\ w2n x <= w2n y) /\
  emit_op opc [Var left;Var right] sa = (Var out,sb) /\
  lookup_var left s = SOME x /\ lookup_var right s = SOME y /\
  FLOOKUP G left = SOME (b,sz) /\ FLOOKUP G right = SOME (b,sz) /\
  0 < sz /\ b <= w2n x /\ w2n x <= b+sz /\ b <= w2n y /\ w2n y <= b+sz /\
  op_taint tn (Var left) = {} /\ op_taint tn (Var right) = {} /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?t G' tn'. run_inst_seq (emitted_insts sa sb) s = OK t /\
    inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G' tn' /\
    t = update_var out 0w s /\ op_prov G' (Var out) = NONE /\ op_taint tn' (Var out) = {} /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!z. z <> out ==> lookup_var z t = lookup_var z s /\
      FLOOKUP G' z = FLOOKUP G z /\ op_taint tn' (Var z) = op_taint tn (Var z))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `opc IN {LT; GT; EQ}` by fs[] >>
  drule emitted_insts_emit_op >> strip_tac >>
  `emitted_insts sa sb = [mk_inst sa.cs_next_id opc [Var left;Var right] [out]]` by fs[] >>
  qpat_x_assum `emitted_insts sa sb = [mk_inst _ _ _ [STRING _ _]]` kall_tac >>
  qpat_x_assum `Var out = Var _` kall_tac >>
  qabbrev_tac `i = mk_inst sa.cs_next_id opc [Var left;Var right] [out]` >>
  qabbrev_tac `t = update_var out 0w s` >>
  `step_inst_base i s = OK t` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >> gvs[Abbr `i`, Abbr `t`] >>
     simp[step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
       eval_operand_def, bool_to_word_def]) >>
  `ptr_inst_ok D 0 0 ctx fn G tn i s` by
    (qpat_x_assum `(opc = LT /\ _) \/ _` strip_assume_tac >>
     simp[ptr_inst_ok_def, Abbr `i`, Abbr `t`, mk_inst_def,
          access_ok_def, taint_ok_def, source_memory_read_ranges_def,
          source_memory_write_ranges_def, allocas_from_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def,
       eval_operand_def, update_var_def, bool_to_word_def, mk_inst_def] >>
     metis_tac[]) >>
  qexistsl_tac [`t`, `step_prov PG G i t`, `step_taint i s t tn`] >>
  simp[run_inst_seq_def, inst_seq_ptr_def] >>
  `op_prov (step_prov PG G i t) (Var out) = NONE` by
    (qpat_x_assum `(opc = LT /\ _) \/ _` strip_assume_tac >>
     simp[Abbr `i`, prefix_guard_prov, op_prov_def, FLOOKUP_DRESTRICT]) >>
  `op_taint (step_taint i s t tn) (Var out) = {}` by
    (qpat_x_assum `(opc = LT /\ _) \/ _` strip_assume_tac >>
     simp[Abbr `i`, prefix_guard_output_taint]) >>
  simp[] >>
  `!z. z <> out ==> FLOOKUP (step_prov PG G i t) z = FLOOKUP G z /\
         op_taint (step_taint i s t tn) (Var z) = op_taint tn (Var z)` by
    simp[Abbr `i`, step_prov_other_output, step_taint_other_output, mk_inst_def] >>
  simp[] >>
  qpat_x_assum `(opc = LT /\ _) \/ _` strip_assume_tac >>
  simp[Abbr `i`, Abbr `t`, mk_inst_def, update_var_def, lookup_var_def,
    FLOOKUP_UPDATE, step_taint_def, mem_taint_def, new_site_bytes_def,
    step_writes_def, written_taint_def, source_memory_write_ranges_def,
    range_bytes_def, store_taint_def, imm_taint_def, adopt_reset_def] >>
  `{i | ?aid b' sz'. aid NOTIN FDOM s.vs_allocas /\
      FLOOKUP s.vs_allocas aid = SOME (b',sz') /\ b' <= i /\ i < b'+sz'} = {}` by
    (simp[EXTENSION, FLOOKUP_DEF] >> metis_tac[]) >>
  simp[]
QED

Theorem abi_decode_ptr_bound_pass_ptr:
  compile_abi_decode_ptr_bound (Var child) (Var parent) (Var hi) sa = ((),sb) /\
  lookup_var child s = SOME q /\ lookup_var parent s = SOME p /\ lookup_var hi s = SOME h /\
  FLOOKUP G child = SOME (b,sz) /\ FLOOKUP G parent = SOME (b,sz) /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\ 0 < sz /\
  b <= w2n p /\ w2n h <= b+sz /\
  op_taint tn (Var child) = {} /\ op_taint tn (Var parent) = {} /\
  not_fresh_at sa child /\ not_fresh_at sa parent /\ not_fresh_at sa hi /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  run_inst_seq (emitted_insts sa sb) s = OK u ==>
  ?G' tn'. inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G' tn' /\
    w2n p <= w2n q /\ w2n q <= w2n h /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    u = s with vs_vars := u.vs_vars /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `w2n p <= w2n q /\ w2n q <= w2n h` by
    (irule abi_decode_ptr_bound_pass >>
     qexistsl_tac [`Var child`,`sb`,`Var hi`,`Var parent`,`s`,`sa`,`u`] >>
     simp[eval_operand_def] >> metis_tac[]) >>
  `FLOOKUP G hi = SOME (b,sz) /\ op_taint tn (Var hi) = {}` by
    fs[abi_decode_end_operand_def, op_prov_def] >>
  qpat_x_assum `compile_abi_decode_ptr_bound _ _ _ _ = _` mp_tac >>
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  rename1 `emit_op LT [Var child;Var parent] sa = (under,c1)` >>
  rename1 `emit_op GT [Var child;Var hi] c1 = (over,c2)` >>
  rename1 `emit_op OR [under;over] c2 = (bad,c3)` >>
  rename1 `emit_op ISZERO [bad] c3 = (ok,c4)` >>
  rename1 `emit_void ASSERT [ok] c4 = ((),sb)` >>
  qpat_assum `emit_op LT _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  qpat_assum `emit_op GT _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  qpat_assum `emit_op OR _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  qpat_assum `emit_op ISZERO _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  imp_res_tac emitted_insts_emit_void >>
  qabbrev_tac `underflow = STRING #"%"
    (toString sa.cs_next_var)` >>
  qabbrev_tac `above = STRING #"%"
    (toString c1.cs_next_var)` >>
  `under = Var underflow /\ over = Var above` by simp[Abbr `underflow`, Abbr `above`] >>
  gvs[] >>
  `!x. not_fresh_at sa x ==> x <> underflow /\ x <> above /\
    not_fresh_at c2 x /\ not_fresh_at c3 x` by
    (simp[not_fresh_at_def, Abbr `underflow`, Abbr `above`] >>
     rpt strip_tac >> first_x_assum irule >> simp[]) >>
  `underflow <> above /\ not_fresh_at c2 underflow` by
    simp[not_fresh_at_def, Abbr `underflow`, Abbr `above`, ASCIInumbersTheory.toString_inj] >>
  `b <= w2n q /\ w2n q <= b+sz /\ b <= w2n h /\ w2n p <= b+sz` by decide_tac >>
  suspend "compares"
QED

Resume abi_decode_ptr_bound_pass_ptr[compares]:
  drule_all (SRULE [] (Q.INST [`opc` |-> `LT`] abi_decode_same_site_compare_pass)) >>
  disch_then (qspecl_then [`fn`, `PG`, `D`] strip_assume_tac) >>
  rename1 `run_inst_seq (emitted_insts sa c1) s = OK s1` >>
  rename1 `inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa c1) s G1 tn1` >>
  `lookup_var child s1 = SOME q /\ lookup_var hi s1 = SOME h /\
   FLOOKUP G1 child = SOME (b,sz) /\ FLOOKUP G1 hi = SOME (b,sz) /\
   op_taint tn1 (Var child) = {} /\ op_taint tn1 (Var hi) = {}` by metis_tac[] >>
  `s1 = update_var underflow 0w s` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa c1) s = _` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
          eval_operand_def, bool_to_word_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s1` by
    (qpat_assum `s1 = update_var _ _ _` SUBST1_TAC >>
     rewrite_tac[allocas_below_fmp_updates] >> first_assum ACCEPT_TAC) >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `GT`, `s` |-> `s1`, `G` |-> `G1`, `tn` |-> `tn1`] abi_decode_same_site_compare_pass)) >>
  disch_then (qspecl_then [`fn`, `PG`, `D`] strip_assume_tac) >>
  rename1 `run_inst_seq (emitted_insts c1 c2) s1 = OK s2` >>
  rename1 `inst_seq_ptr F D 0 ctx fn PG G1 tn1 (emitted_insts c1 c2) s1 G2 tn2` >>
  `s2 = update_var above 0w s1` by
    (qpat_x_assum `s1 = update_var _ _ _` kall_tac >>
     qpat_x_assum `run_inst_seq (emitted_insts c1 c2) s1 = _` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
          eval_operand_def, bool_to_word_def]) >>
  `op_prov G2 (Var underflow) = NONE /\ op_taint tn2 (Var underflow) = {}` by
    (fs[op_prov_def] >> metis_tac[]) >>
  suspend "scalar_tail"
QED

Resume abi_decode_ptr_bound_pass_ptr[scalar_tail]:
  `emitted_insts c2 sb = emitted_insts c2 c3 ++ emitted_insts c3 c4 ++ emitted_insts c4 sb` by
    (simp[emitted_insts_def, DROP_APPEND, DROP_LENGTH_APPEND, APPEND_ASSOC]) >>
  `emitted_insts sa sb = emitted_insts sa c1 ++
     (emitted_insts c1 c2 ++ emitted_insts c2 sb)` by
    (simp[emitted_insts_def, DROP_APPEND, DROP_LENGTH_APPEND, APPEND_ASSOC]) >>
  `run_inst_seq (emitted_insts c2 sb) s2 = OK u` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK u` mp_tac >>
     qpat_assum `emitted_insts sa sb = _` (fn th => pure_once_rewrite_tac[th]) >>
     qpat_assum `run_inst_seq (emitted_insts sa c1) s = _`
       (fn th => pure_once_rewrite_tac[MATCH_MP run_inst_seq_append th]) >>
     qpat_assum `run_inst_seq (emitted_insts c1 c2) s1 = _`
       (fn th => pure_once_rewrite_tac[MATCH_MP run_inst_seq_append th]) >>
     simp[]) >>
  qabbrev_tac `bad = Var (STRING #"%" (toString (sa.cs_next_var + 2)))` >>
  qabbrev_tac `ok = Var (STRING #"%" (toString (sa.cs_next_var + 3)))` >>
  qabbrev_tac `avail = {Var underflow; Var above}` >>
  qabbrev_tac `reserved = {x | not_fresh_at sa x}` >>
  `!x. x IN reserved ==> not_fresh_at c2 x /\ not_fresh_at c3 x` by simp[Abbr `reserved`] >>
  `bop_scalar_seq reserved avail (emitted_insts c2 c3) (bad INSERT avail)` by
    (irule bop_scalar_seq_emit_op >> simp[Abbr `avail`] >>
     qexistsl_tac [`OR`, `[Var underflow;Var above]`] >> simp[]) >>
  `bop_scalar_seq reserved (bad INSERT avail) (emitted_insts c3 c4) (ok INSERT bad INSERT avail)` by
    (irule bop_scalar_seq_emit_op >> simp[] >> qexistsl_tac [`ISZERO`, `[bad]`] >> simp[]) >>
  `bop_scalar_seq reserved (ok INSERT bad INSERT avail) (emitted_insts c4 sb) (ok INSERT bad INSERT avail)` by
    (irule bop_scalar_seq_emit_assert >> simp[] >> qexistsl_tac [`ok`, `ASSERT`] >> simp[]) >>
  `bop_scalar_seq reserved avail (emitted_insts c2 sb) (ok INSERT bad INSERT avail)` by
    metis_tac[bop_scalar_seq_append] >>
  `!op. op IN avail ==> op_prov G2 op = NONE /\ op_taint tn2 op = {}` by
    (simp[Abbr `avail`] >> metis_tac[]) >>
  qsuff_tac `!k. ?G' tn'. inst_seq_ptr F D 0 ctx fn PG G2 tn2 (emitted_insts c2 sb)
    (s2 with vs_inst_idx := k) G' tn' /\
    tn'.t_mem = tn2.t_mem /\ tn'.t_stor = tn2.t_stor /\ tn'.t_trans = tn2.t_trans /\ tn'.t_imm = tn2.t_imm /\
    (!x. x IN reserved ==> FLOOKUP G' x = FLOOKUP G2 x /\ op_taint tn' (Var x) = op_taint tn2 (Var x))`
  >- suspend "compose" >>
  gen_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 sb)` by
    (drule bop_scalar_seq_opcodes >> simp[EVERY_CONJ]) >>
  `run_inst_seq (emitted_insts c2 sb) (s2 with vs_inst_idx := k) = OK (u with vs_inst_idx := k)` by
    simp[run_inst_seq_inst_idx, exec_result_map_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp (s2 with vs_inst_idx := k)` by
    (qpat_assum `s2 = update_var _ _ _` SUBST1_TAC >>
     rewrite_tac[allocas_below_fmp_updates] >> first_assum ACCEPT_TAC) >>
  drule_all bop_scalar_seq_run >> disch_then (qspecl_then [`fn`, `PG`, `D`] strip_assume_tac) >>
  qexistsl_tac [`G'`, `tn'`] >> simp[op_taint_def]
QED

Resume abi_decode_ptr_bound_pass_ptr[compose]:
  strip_tac >>
  qpat_x_assum `!k. ?G' tn'. _` (qspec_then `s.vs_inst_idx + 2` strip_assume_tac) >>
  `s1.vs_inst_idx = s.vs_inst_idx /\ s2.vs_inst_idx = s.vs_inst_idx` by
    simp[update_var_def] >>
  `inst_seq_ptr F D 0 ctx fn PG G1 tn1 (emitted_insts c1 c2)
    (s1 with vs_inst_idx := s.vs_inst_idx + 1) G2 tn2` by
    (qpat_x_assum `inst_seq_ptr F D 0 ctx fn PG G1 tn1 _ s1 G2 tn2` mp_tac >>
     qpat_x_assum `s1 = update_var _ _ _` kall_tac >>
     qpat_x_assum `s2 = update_var _ _ _` kall_tac >>
     simp[inst_seq_ptr_def, step_inst_base_opcode_eqs, mk_inst_def,
       exec_pure2_def, eval_operand_def, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE, ptr_inst_ok_def, access_ok_def, taint_ok_def,
       step_inst_non_invoke, source_memory_read_ranges_def,
       source_memory_write_ranges_def, allocas_from_def, allocas_below_fmp_def,
       step_prov_def, step_taint_def, mem_taint_def, store_taint_def,
       imm_taint_def, adopt_reset_def, step_writes_def, new_site_bytes_def,
       written_taint_def, out_prov_def] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `run_inst_seq (emitted_insts c1 c2) (s1 with vs_inst_idx := s.vs_inst_idx + 1) =
    OK (s2 with vs_inst_idx := s.vs_inst_idx + 1)` by
    (irule EQ_TRANS >> qexists_tac
       `exec_result_map (\q. q with vs_inst_idx := s.vs_inst_idx + 1)
         (run_inst_seq (emitted_insts c1 c2) s1)` >>
     conj_tac >- (irule run_inst_seq_inst_idx >> simp[mk_inst_def, is_terminator_def]) >>
     simp[exec_result_map_def]) >>
  `inst_seq_ptr F D 0 ctx fn PG G1 tn1
    (emitted_insts c1 c2 ++ emitted_insts c2 sb)
    (s1 with vs_inst_idx := s.vs_inst_idx + 1) G' tn'` by
    (irule inst_seq_ptr_append_run >> conj_tac >- simp[mk_inst_def, is_terminator_def] >>
     qexistsl_tac [`G2`, `s2 with vs_inst_idx := s.vs_inst_idx + 1`, `tn2`] >>
     `LENGTH (emitted_insts c1 c2) = 1` by simp[] >>
     pop_assum (fn th => rewrite_tac[th]) >>
     simp[NoAsms, ADD_ASSOC] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G' tn'` by
    (qpat_assum `emitted_insts sa sb = _` (fn th => pure_once_rewrite_tac[th]) >>
     irule inst_seq_ptr_append_run >> conj_tac >- simp[mk_inst_def, is_terminator_def] >>
     qexistsl_tac [`G1`, `s1`, `tn1`] >>
     `LENGTH (emitted_insts sa c1) = 1` by simp[] >>
     pop_assum (fn th => rewrite_tac[th]) >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all bop_scalar_seq_runtime_frame >> strip_tac >>
  qexistsl_tac [`G'`, `tn'`] >> simp[] >>
  conj_tac
  >- (rpt strip_tac >> fs[Abbr `reserved`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      metis_tac[]) >>
  qpat_assum `u = s2 with vs_vars := _` (fn th => pure_once_rewrite_tac[th]) >>
  simp[update_var_def, venom_state_fupdcanon]
QED

Finalise abi_decode_ptr_bound_pass_ptr

Theorem abi_decode_getelemptr_dynamic_split[local]:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (v,sb) ==>
  ?addr c1 rel c2 mid.
    emit_op ADD [Var parent; Lit (n2w off)] sa = (addr,c1) /\
    emit_op MLOAD [addr] c1 = (rel,c2) /\
    emit_op ADD [Var parent;rel] c2 = (v,mid) /\
    compile_abi_decode_ptr_bound v (Var parent) (Var hi) mid = ((),sb)
Proof
  simp[compile_getelemptr_abi_def, compile_abi_dec_addr_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >> gvs[] >>
  rpt (goal_assum (drule_at Any)) >> simp[]
QED

Theorem abi_decode_ptr_bound_fragment:
  compile_abi_decode_ptr_bound x y z sa = ((),sb) ==>
  inst_extends sa sb /\ same_blocks sa sb /\
  sa.cs_next_var <= sb.cs_next_var /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
    (emitted_insts sa sb) /\
  EVERY (\i. i.inst_opcode <> ALLOCA /\
    !t. inst_mem_below_frontier i t /\ inst_dload_in_section i t) (emitted_insts sa sb)
Proof
  simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  imp_res_tac inst_extends_emit_op >> imp_res_tac inst_extends_emit_void >>
  imp_res_tac emit_op_extends >> imp_res_tac emit_void_extends >>
  imp_res_tac emitted_insts_emit_op >> imp_res_tac emitted_insts_emit_void >>
  conj_tac >- metis_tac[inst_extends_trans] >>
  conj_tac >- metis_tac[same_blocks_trans] >>
  simp[emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC] >>
  simp[DROP_LENGTH_APPEND, is_terminator_def, mk_inst_def,
       inst_mem_below_frontier_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, inst_dload_in_section_other]
QED

Theorem abi_decode_getelemptr_success_ptr_mode:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (v,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent p (w2n h - w2n p) /\
  FLOOKUP G parent = SOME (ib,isz) /\ 0 < isz /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\ lookup_var hi s = SOME h /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\
  off+32 <= w2n h - w2n p /\
  run_inst_seq (emitted_insts sa sb) s = OK u ==>
  ?out G' tn'. v = Var out /\ not_fresh_at sb out /\
    inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn' /\
    gas_path_ptr retaint D 0 ctx func PG G tn s 0 G' tn'
      (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts)) /\
    lookup_var out u = SOME (p + mload (w2n p+off) s) /\
    w2n p <= w2n (p + mload (w2n p+off) s) /\
    w2n (p + mload (w2n p+off) s) <= w2n h /\
    op_prov G' v = SOME (ib,isz) /\ op_taint tn' v = {} /\
    abi_decode_end_operand G' tn' v (Var hi) /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    state_frame u = state_frame s /\ u.vs_memory = s.vs_memory /\
    u.vs_allocas = s.vs_allocas /\ u.vs_accounts = s.vs_accounts /\
    u.vs_transient = s.vs_transient /\ u.vs_call_ctx = s.vs_call_ctx /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule abi_decode_getelemptr_dynamic_split >> strip_tac >>
  drule abi_decode_ptr_bound_fragment >> strip_tac >>
  `cs_extends sa c1 /\ sa.cs_next_var <= c1.cs_next_var /\
   cs_extends c1 c2 /\ c1.cs_next_var <= c2.cs_next_var /\
   cs_extends c2 mid /\ c2.cs_next_var <= mid.cs_next_var` by
    metis_tac[emit_op_extends_next_var] >>
  `cs_extends mid sb` by
    (irule cs_extends_same_block >> fs[inst_extends_def, same_blocks_def]) >>
  `fn_has_code sa c2 func` by metis_tac[fn_has_code_split, cs_extends_trans] >>
  `compile_abi_dec_addr (Var parent) (Lit (n2w off)) sa = (addr,c1)` by
    simp[compile_abi_dec_addr_def] >>
  `w2n p <= w2n h` by decide_tac >>
  `w2n p + (w2n h - w2n p) < dimword (:256)` by
    (`w2n p + (w2n h - w2n p) = w2n h` by decide_tac >> simp[w2n_lt]) >>
  `eval_operand (Lit (n2w off)) s = SOME (n2w off) /\ op_taint tn (Lit (n2w off)) = {} /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp s)` by
    simp[eval_operand_def, op_taint_def] >>
  drule_all abi_decode_ptr_relative_load_mode >>
  disch_then (qspecl_then [`retaint`, `PG`, `D`] strip_assume_tac) >>
  rename1 `run_inst_seq (emitted_insts sa c2) s = OK (r with vs_inst_idx := s.vs_inst_idx)` >>
  rename1 `inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa c2) s G1 tn1` >>
  rename1 `rel = Var rel_var` >>
  suspend "addition"
QED

Resume abi_decode_getelemptr_success_ptr_mode[addition]:
  `lookup_var parent s = SOME p /\ op_taint tn (Var parent) = {} /\
    ib <= w2n p /\ w2n h <= ib+isz` by
    (fs[abi_decode_ptr_window_def, ptr_covers_def] >> gvs[] >> decide_tac) >>
  `eval_operand (Var parent) r = SOME p /\ eval_operand rel r = SOME (mload (w2n p+off) s) /\
    op_taint tn1 (Var parent) = {} /\ FLOOKUP G1 parent = SOME (ib,isz) /\
    lookup_var hi r = SOME h /\ abi_decode_end_operand G1 tn1 (Var parent) (Var hi)` by
    (fs[eval_operand_def, abi_decode_end_operand_def, op_prov_def, ADD_COMM] >> metis_tac[]) >>
  qpat_assum `emit_op ADD [Var parent;rel] c2 = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  qabbrev_tac `child = STRING #"%" (toString c2.cs_next_var)` >>
  `v = Var child` by simp[Abbr `child`] >>
  qpat_x_assum `v = Var child` SUBST_ALL_TAC >>
  `not_fresh_at mid child` by simp[not_fresh_at_def, Abbr `child`, ASCIInumbersTheory.toString_inj] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp r` by
    (qpat_assum `state_frame r = _`
       (mp_tac o Q.AP_TERM `allocas_below_fmp`) >>
     rewrite_tac[state_frame_def, allocas_below_fmp_updates] >>
     disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  drule_all (SRULE [] (Q.INST [`opc` |-> `ADD`, `f` |-> `word_add`, `s` |-> `r`, `tn` |-> `tn1`]
    emit_copy_len_binop_normalized_ptr)) >>
  disch_then (qspecl_then [`func`, `PG`, `G1`, `D`] strip_assume_tac) >>
  suspend "bound"
QED

Resume abi_decode_getelemptr_success_ptr_mode[bound]:
  rename1 `run_inst_seq (emitted_insts c2 mid) r =
    OK (m with vs_inst_idx := LENGTH c2.cs_current_insts)` >>
  `run_inst_seq (emitted_insts c2 mid) r = OK (m with vs_inst_idx := r.vs_inst_idx)` by simp[] >>
  rename1 `inst_seq_ptr F D 0 ctx func PG G1 tn1 (emitted_insts c2 mid) r G2 tn2` >>
  `!x. not_fresh_at sa x ==> not_fresh_at c2 x /\ not_fresh_at mid x /\ not_fresh_at sb x` by
    metis_tac[not_fresh_at_mono, LESS_EQ_TRANS] >>
  `not_fresh_at c2 parent` by metis_tac[] >>
  `abi_decode_end_operand G2 tn2 (Var parent) (Var child)` by
    (drule_all abi_decode_end_operand_add >> simp[]) >>
  `lookup_var parent m = SOME p /\ lookup_var hi m = SOME h /\
    FLOOKUP G2 parent = SOME (ib,isz) /\ FLOOKUP G2 child = SOME (ib,isz) /\
    abi_decode_end_operand G2 tn2 (Var parent) (Var hi) /\ op_taint tn2 (Var parent) = {}` by
    (fs[abi_decode_end_operand_def, op_prov_def, eval_operand_def] >> metis_tac[]) >>
  imp_res_tac inst_extends_emit_op >>
  `inst_extends sa c2 /\ inst_extends sa mid /\ inst_extends sa sb` by
    metis_tac[inst_extends_trans] >>
  `emitted_insts sa mid = emitted_insts sa c2 ++ emitted_insts c2 mid /\
   emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb /\
   emitted_insts sa c2 = emitted_insts sa c1 ++ emitted_insts c1 c2` by
    (fs[inst_extends_def] >> metis_tac[emitted_insts_append]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
    (emitted_insts sa c2) /\
   EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
    (emitted_insts c2 mid) /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa c2) /\
   EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts c2 mid)` by
    (qpat_assum `emit_op ADD [Var parent; Lit (n2w off)] sa = _`
       (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     qpat_assum `emit_op MLOAD _ _ = _`
       (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
     fs[mk_inst_def, is_terminator_def]) >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa c2) s G1 tn1` by
    (mp_tac (Q.SPECL [`emitted_insts sa c2`, `s`, `G`, `tn`, `G1`, `tn1`]
       (Q.INST [`retaint` |-> `retaint`, `D` |-> `D`, `lo` |-> `0`,
                `ctx` |-> `ctx`, `fn` |-> `func`, `PG` |-> `PG`]
          inst_seq_ptr_non_alloca)) >> asm_rewrite_tac[]) >>
  `r.vs_inst_idx = s.vs_inst_idx + LENGTH (emitted_insts sa c2) /\
   m.vs_inst_idx = r.vs_inst_idx + LENGTH (emitted_insts c2 mid)` by
    (fs[inst_extends_def] >> decide_tac) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa c2) /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 mid) /\
    EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts mid sb)` by
    fs[EVERY_CONJ] >>
  drule_all inst_seq_ptr_append_normalized >> strip_tac >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa mid) s G2 tn2 /\
   run_inst_seq (emitted_insts sa mid) s = OK (m with vs_inst_idx := s.vs_inst_idx)` by
    metis_tac[] >>
  `run_inst_seq (emitted_insts mid sb) (m with vs_inst_idx := s.vs_inst_idx) =
   exec_result_map (\t. t with vs_inst_idx := s.vs_inst_idx)
     (run_inst_seq (emitted_insts mid sb) m)` by
    (irule run_inst_seq_inst_idx >> simp[]) >>
  `run_inst_seq (emitted_insts mid sb) m = OK (u with vs_inst_idx := m.vs_inst_idx)` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK u` mp_tac >>
     qpat_assum `emitted_insts sa sb = _` (fn th => pure_once_rewrite_tac[th]) >>
     qpat_assum `run_inst_seq (emitted_insts sa mid) s = _`
       (fn th => pure_once_rewrite_tac[MATCH_MP run_inst_seq_append th]) >>
     qpat_assum `run_inst_seq (emitted_insts mid sb) (m with vs_inst_idx := _) = _`
       (fn th => pure_once_rewrite_tac[th]) >>
     Cases_on `run_inst_seq (emitted_insts mid sb) m` >>
     simp[exec_result_map_def, venom_state_fupdcanon] >>
     rename1 `run_inst_seq (emitted_insts mid sb) m = OK t` >>
     `t.vs_inst_idx = m.vs_inst_idx` by
       (qspec_then `emitted_insts mid sb` mp_tac run_inst_seq_inst_idx >>
        simp[exec_result_map_def] >>
        disch_then (qspecl_then [`m`,`m.vs_inst_idx`] mp_tac) >>
        simp[exec_result_map_def, venom_state_component_equality]) >>
     disch_tac >> gvs[venom_state_fupdcanon, venom_state_component_equality]) >>
  `not_fresh_at mid parent /\ not_fresh_at mid hi` by metis_tac[] >>
  `m = r with <|vs_vars := m.vs_vars; vs_inst_idx := m.vs_inst_idx|>` by
    (qpat_x_assum `run_inst_seq (emitted_insts c2 mid) r =
       OK (m with vs_inst_idx := LENGTH c2.cs_current_insts)` kall_tac >>
     qpat_x_assum `run_inst_seq (emitted_insts c2 mid) r = _` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
          eval_operand_def, update_var_def, venom_state_component_equality]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp m` by
    (qpat_assum `m = r with <|vs_vars := _; vs_inst_idx := _|>` SUBST1_TAC >>
     rewrite_tac[allocas_below_fmp_updates] >> first_assum ACCEPT_TAC) >>
  drule_all (Q.INST [`s` |-> `m`, `G` |-> `G2`, `tn` |-> `tn2`]
    abi_decode_ptr_bound_pass_ptr) >>
  disch_then (qspecl_then [`func`, `PG`, `D`] strip_assume_tac) >>
  suspend "finish"
QED

Resume abi_decode_getelemptr_success_ptr_mode[finish]:
  rename1 `inst_seq_ptr F D 0 ctx func PG G2 tn2 (emitted_insts mid sb) m G3 tn3` >>
  `(u with vs_inst_idx := LENGTH sb.cs_current_insts).vs_inst_idx =
    m.vs_inst_idx + LENGTH (emitted_insts mid sb)` by (fs[inst_extends_def] >> decide_tac) >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s G3 tn3` by
    (qpat_assum `emitted_insts sa sb = _` (fn th => pure_once_rewrite_tac[th]) >>
     irule inst_seq_ptr_append_run >>
     conj_tac
     >- (qpat_x_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa c2)` mp_tac >>
         qpat_x_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 mid)` mp_tac >>
         simp[EVERY_APPEND]) >>
     qexistsl_tac [`G2`,`m with vs_inst_idx := s.vs_inst_idx`,`tn2`] >>
     `m.vs_inst_idx = s.vs_inst_idx + LENGTH (emitted_insts sa mid)` by
       (fs[inst_extends_def] >> decide_tac) >>
     `(m with vs_inst_idx := s.vs_inst_idx) with
       vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sa mid) = m` by
       simp[venom_state_component_equality] >>
     pop_assum (fn th => pure_once_rewrite_tac[th]) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `lookup_var child u = SOME (p + mload (w2n p+off) s) /\
    FLOOKUP G3 child = SOME (ib,isz) /\ op_taint tn3 (Var child) = {} /\
    abi_decode_end_operand G3 tn3 (Var child) (Var hi)` by
    (fs[lookup_var_def, abi_decode_end_operand_def, op_prov_def] >> metis_tac[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb)` by
    (qpat_x_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa c2)` mp_tac >>
     qpat_x_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts c2 mid)` mp_tac >>
     qpat_x_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts mid sb)` mp_tac >>
     simp[EVERY_APPEND]) >>
  `u.vs_inst_idx = s.vs_inst_idx` by
    (`s with vs_inst_idx := s.vs_inst_idx = s` by simp[venom_state_component_equality] >>
     qpat_assum `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb)`
       (mp_then Any (qspecl_then [`s`,`s.vs_inst_idx`] mp_tac) run_inst_seq_inst_idx) >>
     qpat_assum `s with vs_inst_idx := _ = s` (fn th => pure_once_rewrite_tac[th]) >>
     qpat_assum `run_inst_seq (emitted_insts sa sb) s = OK u`
       (fn th => pure_rewrite_tac[th]) >>
     simp[exec_result_map_def, venom_state_component_equality]) >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (imp_res_tac emit_op_extends >> fs[same_blocks_def] >> metis_tac[]) >>
  `state_frame u = state_frame s /\ ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
   u.vs_memory = s.vs_memory /\ u.vs_allocas = s.vs_allocas /\
   u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\ u.vs_call_ctx = s.vs_call_ctx` by
    (qpat_x_assum `u with vs_inst_idx := _ = m with vs_vars := _` mp_tac >>
     qpat_x_assum `m = r with <|vs_vars := _; vs_inst_idx := _|>` mp_tac >>
     qpat_x_assum `state_frame r = state_frame _` mp_tac >>
     simp[NoAsms, state_frame_def, venom_state_component_equality] >>
     strip_tac >> strip_tac >> strip_tac >> fs[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G3 x = FLOOKUP G x /\ op_taint tn3 (Var x) = op_taint tn (Var x)` by
    (rpt gen_tac >> disch_tac >>
     `not_fresh_at c2 x /\ not_fresh_at mid x` by metis_tac[] >>
     qpat_assum `!x. not_fresh_at mid x ==> _` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at c2 x ==> _` (qspec_then `x` mp_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x r = _ /\ _` (qspec_then `x` mp_tac) >>
     simp[lookup_var_def, NoAsms] >> metis_tac[]) >>
  `sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb` by fs[inst_extends_def] >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX (emitted_insts sa sb) (DROP s.vs_inst_idx bb.bb_instructions)` by
    (drule_all fn_has_code_code >> simp[] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb) /\ FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sb) = []` by
    (qpat_x_assum `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
       (emitted_insts sa c2)` mp_tac >>
     qpat_x_assum `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
       (emitted_insts c2 mid)` mp_tac >>
     qpat_x_assum `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\ i.inst_opcode <> GAS)
       (emitted_insts mid sb)` mp_tac >>
     simp[EVERY_APPEND, EVERY_CONJ, FILTER_EQ_NIL, GSYM EVERY_MEM]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by
    (qpat_assum `emitted_insts sa sb = emitted_insts sa mid ++ emitted_insts mid sb`
       (fn th => pure_once_rewrite_tac [th]) >>
     qpat_assum `emitted_insts sa mid = emitted_insts sa c2 ++ emitted_insts c2 mid`
       (fn th => pure_once_rewrite_tac [th]) >>
     qpat_assum `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa c2)` mp_tac >>
     qpat_assum `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts c2 mid)` mp_tac >>
     qpat_assum `EVERY (\i. i.inst_opcode <> ALLOCA /\ _) (emitted_insts mid sb)`
       mp_tac >> simp[NoAsms, EVERY_CONJ, EVERY_APPEND]) >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s G3 tn3` by
    (mp_tac (Q.SPECL [`emitted_insts sa sb`, `s`, `G`, `tn`, `G3`, `tn3`]
       (Q.INST [`retaint` |-> `retaint`, `D` |-> `D`, `lo` |-> `0`,
                `ctx` |-> `ctx`, `fn` |-> `func`, `PG` |-> `PG`]
          inst_seq_ptr_non_alloca)) >> asm_rewrite_tac[]) >>
  `gas_path_ptr retaint D 0 ctx func PG G tn s 0 G3 tn3
    (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts))` by
    (drule_all run_inst_seq_gas_path_ptr_mode >>
     qpat_assum `FILTER (\i. i.inst_opcode = GAS) (emitted_insts sa sb) = []` (fn th => pure_rewrite_tac[th]) >>
     `LENGTH sb.cs_current_insts = s.vs_inst_idx + LENGTH (emitted_insts sa sb)` by
       (qpat_assum `sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb`
         (fn th => pure_once_rewrite_tac[th]) >> simp[NoAsms, LENGTH_APPEND] >> decide_tac) >>
     pop_assum (fn th => pure_once_rewrite_tac[th]) >>
     simp[NoAsms]) >>
  `not_fresh_at sb child` by metis_tac[not_fresh_at_mono] >>
  `op_prov G3 (Var child) = SOME (ib,isz)` by simp[op_prov_def] >>
  `tn3.t_mem = tn.t_mem /\ tn3.t_stor = tn.t_stor /\ tn3.t_trans = tn.t_trans /\ tn3.t_imm = tn.t_imm` by simp[] >>
  qexistsl_tac [`child`,`G3`,`tn3`] >> conj_tac >- simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC

QED

Finalise abi_decode_getelemptr_success_ptr_mode

Theorem abi_decode_getelemptr_success_ptr:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (v,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent p (w2n h - w2n p) /\
  FLOOKUP G parent = SOME (ib,isz) /\ 0 < isz /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\ lookup_var hi s = SOME h /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\
  off+32 <= w2n h - w2n p /\
  run_inst_seq (emitted_insts sa sb) s = OK u ==>
  ?out G' tn'. v = Var out /\ not_fresh_at sb out /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn' /\
    gas_path_ptr F D 0 ctx func PG G tn s 0 G' tn'
      (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts)) /\
    lookup_var out u = SOME (p + mload (w2n p+off) s) /\
    w2n p <= w2n (p + mload (w2n p+off) s) /\
    w2n (p + mload (w2n p+off) s) <= w2n h /\
    op_prov G' v = SOME (ib,isz) /\ op_taint tn' v = {} /\
    abi_decode_end_operand G' tn' v (Var hi) /\
    ~u.vs_halted /\ u.vs_current_bb = sb.cs_current_bb /\
    state_frame u = state_frame s /\ u.vs_memory = s.vs_memory /\
    u.vs_allocas = s.vs_allocas /\ u.vs_accounts = s.vs_accounts /\
    u.vs_transient = s.vs_transient /\ u.vs_call_ctx = s.vs_call_ctx /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_getelemptr_success_ptr_mode)
QED

Theorem abi_decode_getelemptr_success_origin_mode:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (v,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent p (w2n h - w2n p) /\
  FLOOKUP G parent = SOME (ib,isz) /\ 0 < isz /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\ lookup_var hi s = SOME h /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\
  off+32 <= w2n h - w2n p /\ w2n p+off+32 <= s.vs_alloca_next /\
  allocas_from lo s /\ run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?out H tm. v = Var out /\ not_fresh_at sb out /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,tm)) /\
    lookup_var out t = SOME (p + mload (w2n p+off) s) /\
    w2n p <= w2n (p + mload (w2n p+off) s) /\
    w2n (p + mload (w2n p+off) s) <= w2n h /\
    op_prov H v = SOME (ib,isz) /\ op_taint tm v = {} /\
    abi_decode_end_operand H tm v (Var hi) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    tm.t_mem = tn.t_mem /\ tm.t_stor = tn.t_stor /\ tm.t_trans = tn.t_trans /\ tm.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint tm (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule abi_decode_getelemptr_dynamic_split >> strip_tac >>
  drule abi_decode_ptr_bound_fragment >> strip_tac >>
  `same_blocks sa sb` by metis_tac[emit_op_extends, same_blocks_trans] >>
  `inst_extends sa sb /\ inst_extends sa c2 /\ inst_extends c2 sb` by
    metis_tac[inst_extends_emit_op, inst_extends_trans] >>
  `sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb` by
    (qpat_assum `inst_extends sa sb` (ACCEPT_TAC o REWRITE_RULE [inst_extends_def])) >>
  `LENGTH sb.cs_current_insts = s.vs_inst_idx + LENGTH (emitted_insts sa sb)` by
    (qpat_assum `sb.cs_current_insts = _` (SUBST1_TAC o Q.AP_TERM `LENGTH`) >> simp[]) >>
  `sb.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  drule_all fn_has_code_code >> strip_tac >>
  `emitted_insts sa c2 = emitted_insts sa c1 ++ emitted_insts c1 c2 /\
   emitted_insts c2 sb = emitted_insts c2 mid ++ emitted_insts mid sb /\
   emitted_insts sa sb = emitted_insts sa c2 ++ emitted_insts c2 sb` by
    (rpt conj_tac >> irule emitted_insts_append >>
     metis_tac[inst_extends_def, inst_extends_emit_op]) >>
  `EVERY (\i. i.inst_opcode <> DALLOCA) (emitted_insts mid sb)` by
    (qpat_assum `compile_abi_decode_ptr_bound _ _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[compile_abi_decode_ptr_bound_def, comp_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> strip_tac >>
     imp_res_tac emitted_insts_emit_op >> imp_res_tac emitted_insts_emit_void >>
     simp[emitted_insts_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[DROP_LENGTH_APPEND, mk_inst_def]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS /\ i.inst_opcode <> DALLOCA)
      (emitted_insts sa sb)` by
    (imp_res_tac emitted_insts_emit_op >>
     simp[EVERY_APPEND, mk_inst_def, is_terminator_def, EVERY_CONJ] >>
     fs[EVERY_CONJ]) >>
  `!u. run_inst_seq_mem_ok (emitted_insts c2 sb) u` by
    (gen_tac >> irule run_inst_seq_mem_ok_every >>
     simp[EVERY_APPEND] >> conj_tac
     >- (qpat_assum `emit_op ADD _ c2 = _`
           (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
       simp[mk_inst_def, inst_mem_below_frontier_def, source_memory_read_ranges_def,
         source_memory_write_ranges_def, inst_dload_in_section_other]) >>
     fs[EVERY_CONJ]) >>
  `compile_abi_dec_addr (Var parent) (Lit (n2w off)) sa = (addr,c1) /\
   lookup_var parent s = SOME p /\ eval_operand (Lit (n2w off)) s = SOME (n2w off) /\
   w2n p+off < dimword (:256)` by
    (fs[compile_abi_dec_addr_def, eval_operand_def, abi_decode_ptr_window_def] >>
     qspec_then `h` mp_tac w2n_lt >> decide_tac) >>
  drule_all abi_decode_relative_load_mem_ok >> strip_tac >>
  `run_inst_seq_mem_ok (emitted_insts sa sb) s` by
    (qpat_assum `emitted_insts sa sb = _` SUBST1_TAC >>
     irule run_inst_seq_mem_ok_append >> simp[]) >>
  `ctx_has_dalloca ctx ==> !pre i post u.
     emitted_insts sa sb = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
     unitTransformDefs$dalloca_no_wrap i u /\
     (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u)` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `MEM i (emitted_insts sa sb)` by fs[MEM_APPEND] >>
     simp[dalloca_no_wrap_non_dalloca, memSafeRunTheory.dalloca_size_bound_non_dalloca]) >>
  suspend "origin"
QED

Resume abi_decode_getelemptr_success_origin_mode[origin]:
  drule_all abi_decode_getelemptr_success_ptr_mode >>
  disch_then (qspecl_then [`retaint`,`PG`,`ARB:dead`] strip_assume_tac) >>
  rename1 `inst_seq_ptr retaint ARB 0 ctx func PG G tn (emitted_insts sa sb) s H tm` >>
  `allocas_from lo t` by
    (pure_rewrite_tac [allocas_from_def] >>
     qpat_assum `t.vs_allocas = s.vs_allocas` SUBST1_TAC >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `t = (s with vs_vars := t.vs_vars)` by
    (qpat_assum `state_frame t = state_frame s`
       (mp_tac o REWRITE_RULE [state_frame_def]) >>
     simp[venom_state_component_equality]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by
    (qpat_assum `EVERY (\i. _ /\ _ /\ _ /\ _ /\ _) (emitted_insts sa sb)` mp_tac >>
     simp_tac bool_ss [EVERY_CONJ]) >>
  `!dead g z. inst_seq_ptr retaint dead 0 ctx func PG G tn (emitted_insts sa sb) s g z <=>
    inst_seq_ptr F dead 0 ctx func PG G tn (emitted_insts sa sb) s g z` by
    (rpt gen_tac >> irule inst_seq_ptr_non_alloca >> first_assum ACCEPT_TAC) >>
  `!D. inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s H tm` by
    (gen_tac >> drule_all abi_decode_getelemptr_success_ptr_mode >>
     disch_then (qspecl_then [`retaint`,`PG`,`D`] strip_assume_tac) >>
     qpat_assum `!dead g z. inst_seq_ptr retaint dead _ _ _ _ _ _ _ _ g z <=> _`
       (fn th => REWRITE_TAC [th] >> RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
     metis_tac[inst_seq_ptr_ghost_unique]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) (emitted_insts sa sb)` by
    (qpat_assum `EVERY (\i. _ /\ _ /\ _ /\ _ /\ _) (emitted_insts sa sb)` mp_tac >>
     simp_tac bool_ss [EVERY_CONJ]) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,tm)` by
    (rpt gen_tac >>
     qpat_assum `LENGTH sb.cs_current_insts = _` SUBST1_TAC >>
     qpat_assum `!D. inst_seq_ptr retaint D 0 _ _ _ _ _ _ _ _ _` (qspec_then `D` assume_tac) >>
     mp_tac (Q.INST [`code` |-> `emitted_insts sa sb`, `G'` |-> `H`, `tn'` |-> `tm`, `retaint` |-> `retaint`]
       run_inst_seq_origin_ptr_lift) >>
     impl_tac
     >- (qpat_assum `s.vs_current_bb = _` SUBST1_TAC >>
         qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >>
         rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
     simp_tac bool_ss []) >>
  rename1 `v = Var out` >>
  qexistsl_tac [`out`,`H`,`tm`] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]
QED

Finalise abi_decode_getelemptr_success_origin_mode

Theorem abi_decode_getelemptr_success_origin:
  compile_getelemptr_abi (Var parent) T off MLOAD (Lit 0w) (Var hi) sa = (v,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s parent p (w2n h - w2n p) /\
  FLOOKUP G parent = SOME (ib,isz) /\ 0 < isz /\
  abi_decode_end_operand G tn (Var parent) (Var hi) /\ lookup_var hi s = SOME h /\
  not_fresh_at sa parent /\ not_fresh_at sa hi /\
  off+32 <= w2n h - w2n p /\ w2n p+off+32 <= s.vs_alloca_next /\
  allocas_from lo s /\ run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?out H tm. v = Var out /\ not_fresh_at sb out /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),H,tm)) /\
    lookup_var out t = SOME (p + mload (w2n p+off) s) /\
    w2n p <= w2n (p + mload (w2n p+off) s) /\
    w2n (p + mload (w2n p+off) s) <= w2n h /\
    op_prov H v = SOME (ib,isz) /\ op_taint tm v = {} /\
    abi_decode_end_operand H tm v (Var hi) /\
    t = s with vs_vars := t.vs_vars /\ allocas_from lo t /\
    tm.t_mem = tn.t_mem /\ tm.t_stor = tn.t_stor /\ tm.t_trans = tn.t_trans /\ tm.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint tm (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_getelemptr_success_origin_mode)
QED
