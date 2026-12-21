Theory bodyFullStoreSlotsStaticExit
Ancestors
  augAssignFullStore fragGasEmitCtrl fragGasOriginPtr ptrSafeRun ptrDiscipline
  emitHelper emitHelperProps compileEnv exprLoweringProps fragExec contextCodegenRel codegenRel
  venomExecSemantics venomState venomInst gasEvents gasCount memSafeRun
  unitTransformDefs list

Theorem store_slots_fetched_static:
  lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb u.vs_inst_idx = SOME i /\
  i.inst_opcode = (if tr then TSTORE else SSTORE) /\
  gas_origin_ptr_edge F (D0,lo,explicit,ctx,func,PG) (u,G,tn) []
    (OK v,G1,tn1) ==>
  (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T),G,tn) []
    (Abort ExHalt_abort (halt_state (set_returndata []
      (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T)))),G,tn)) /\
  step_inst_base i
    (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T)) =
    Abort ExHalt_abort (halt_state (set_returndata []
      (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T))))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `~is_terminator i.inst_opcode` by
    (Cases_on `tr` >> simp[is_terminator_def]) >>
  drule gas_origin_ptr_edge_common_fuel >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac))) >>
  gnvs[] >>
  `ptr_inst_ok D0 lo fuel ctx func G tn i u` by
    gvs[ptr_safe_step_def] >>
  `?dst value addr w. i.inst_operands = [dst;value] /\
      eval_operand dst u = SOME addr /\ eval_operand value u = SOME w` by
    (Cases_on `tr` >>
     gvs[step_inst_non_invoke, step_inst_base_opcode_eqs,
         exec_write2_def, eval_operands_def, AllCaseEqs(),
         is_terminator_def, fragExecTheory.exit_result_def]) >>
  qabbrev_tac `us = u with vs_call_ctx := (u.vs_call_ctx with cc_static := T)` >>
  `!op. eval_operand op us = eval_operand op u` by
    (gen_tac >> Cases_on `op` >>
     simp[Abbr `us`, eval_operand_def, lookup_var_def]) >>
  `step_inst_base i us =
     Abort ExHalt_abort (halt_state (set_returndata [] us))` by
    (Cases_on `tr` >>
     simp[step_inst_base_opcode_eqs, mk_inst_def,
          Abbr `us`, eval_operands_def] >>
     fs[eval_operand_def, lookup_var_def]) >>
  reverse conj_tac >- simp[] >>
  gen_tac >>
  `taint_ok func tn i us` by
    (qpat_assum `ptr_inst_ok D0 lo fuel ctx func G tn i u`
       (mp_tac o cj 2 o PURE_REWRITE_RULE [ptr_inst_ok_def]) >>
     Cases_on `tr` >> simp[taint_ok_def,source_memory_read_ranges_def]) >>
  `allocas_from lo us /\ (ctx_has_dalloca ctx ==> allocas_below_fmp us)` by
    (qpat_assum `ptr_inst_ok D0 lo fuel ctx func G tn i u`
       (mp_tac o PURE_REWRITE_RULE [ptr_inst_ok_def]) >>
     simp[Abbr `us`,allocas_from_def,allocas_below_fmp_def] >> metis_tac[]) >>
  `ptr_inst_ok D lo 0 ctx func G tn i us` by
    (Cases_on `tr` >> simp[ptr_inst_ok_def,access_ok_def,
       source_memory_write_ranges_def,source_memory_read_ranges_def,step_inst_non_invoke]) >>
  irule exit_inst_origin_ptr >> simp[exit_result_def, Abbr `us`] >>
  Cases_on `tr` >>
  simp[step_inst_non_invoke,
       gas_events_step_def, gas_count_step_def, exit_result_def,
       mem_safe_step_non_invoke, inst_mem_below_frontier_def,
       inst_dload_in_section_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def]
QED

Theorem store_slots_checked_store_static:
  emit_void (if tr then TSTORE else SSTORE) [dst;value] ca = ((),cb) /\
  fn_has_code ca cb func /\
  u.vs_current_bb = ca.cs_current_bb /\
  u.vs_inst_idx = LENGTH ca.cs_current_insts /\
  gas_origin_ptr_edge F (D0,lo,explicit,ctx,func,PG) (u,G,tn) []
    (OK v,G1,tn1) ==>
  (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
    (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T),G,tn) []
    (Abort ExHalt_abort (halt_state (set_returndata []
      (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T)))),G,tn)) /\
  ?bb inst.
    lookup_block u.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb u.vs_inst_idx = SOME inst /\
    inst.inst_opcode = (if tr then TSTORE else SSTORE) /\
    step_inst_base inst
      (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T)) =
      Abort ExHalt_abort (halt_state (set_returndata []
        (u with vs_call_ctx := (u.vs_call_ctx with cc_static := T))))
Proof
  strip_tac >>
  drule emitted_insts_emit_void >> strip_tac >>
  drule emit_void_same_blocks >> strip_tac >> fs[same_blocks_def] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  qabbrev_tac `i = mk_inst ca.cs_next_id (if tr then TSTORE else SSTORE)
    [dst;value] []` >>
  `get_instruction bb u.vs_inst_idx = SOME i` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[Abbr `i`]) >>
  mp_tac (Q.INST [`i` |-> `i`, `tr` |-> `tr`] store_slots_fetched_static) >>
  (impl_tac >- simp[Abbr `i`,mk_inst_def]) >>
  strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`bb`,`i`] >> rpt conj_tac
  >- (qpat_assum `u.vs_current_bb = ca.cs_current_bb` (PURE_REWRITE_TAC o single) >> first_assum ACCEPT_TAC)
  >- (qpat_assum `u.vs_inst_idx = LENGTH ca.cs_current_insts` (PURE_REWRITE_TAC o single o SYM) >> first_assum ACCEPT_TAC)
  >- simp[Abbr `i`,mk_inst_def] >>
  first_assum ACCEPT_TAC
QED
