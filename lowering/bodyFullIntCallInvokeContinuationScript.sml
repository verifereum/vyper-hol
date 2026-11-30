(* Continuation selected by the compiled INVOKE for a qualified call. *)
Theory bodyFullIntCallInvokeContinuation
Ancestors context[qualified,ignore_grammar] bodyFullIntCallDefs fragGasOriginPtrInvoke intCallResultFull
  exprLoweringProps fragExec loweringHalt emitHelper compileEnv

Triviality fresh_vars_positions:
  !n sa xs sb. fresh_vars n sa = (xs,sb) ==>
    xs = GENLIST (\i. STRING #"%" (toString (sa.cs_next_var + i))) n /\
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts /\
    sb.cs_next_var = sa.cs_next_var + n
Proof
  Induct >> simp[emitHelperTheory.fresh_vars_def, compileEnvTheory.comp_return_def,
    compileEnvTheory.comp_bind_def, compileEnvTheory.fresh_var_def, LET_THM] >>
  rpt gen_tac >> pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[listTheory.GENLIST_CONS] >>
  strip_tac >> gvs[] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM, combinTheory.o_DEF] >> decide_tac
QED

Theorem intcall_entry_invoke_continuation_mods:
 !DF lo d H mods src tops ctx func cenv cx tenv name es sa sm vv s0 es0 G0 tn0
   mut nr args ret ss rr prev penv rtv es1 t G tn rc rbs pvs bb inst.
 intcall_entry_full_mods (DF,lo,d) H mods src tops ctx func cenv cx tenv name es sa sm vv s0 es0
   G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn /\
 fn_has_code sa sm func /\
 cenv.ce_func_info (nsid_to_string (src,name)) = (rc,rbs,pvs) /\
 lookup_block t.vs_current_bb func.fn_blocks = SOME bb /\
 get_instruction bb t.vs_inst_idx = SOME inst ==>
 ALL_DISTINCT inst.inst_outputs /\ LENGTH inst.inst_outputs = rc /\
 (!x. MEM x inst.inst_outputs ==> ~not_fresh_at sa x) /\
 (rc = 0 ==> sm.cs_current_bb = t.vs_current_bb /\
             LENGTH sm.cs_current_insts = SUC t.vs_inst_idx) /\
 (0 < rc ==> ?rbuf root st4 off aid.
    rbuf.buf_operand = Var root /\
    store_multi_results (Var root) (MAP Var inst.inst_outputs) 0 st4 = ((),sm) /\
    st4.cs_current_bb = t.vs_current_bb /\
    LENGTH st4.cs_current_insts = SUC t.vs_inst_idx /\
    fn_has_code st4 sm func /\ not_fresh_at st4 root /\
    ~MEM root inst.inst_outputs /\
    (!x. MEM x inst.inst_outputs ==> not_fresh_at st4 x) /\
    rbuf.buf_size = 32 * rc /\
    eval_operand rbuf.buf_operand t = SOME (n2w off) /\
    FLOOKUP t.vs_allocas aid = SOME (off,rbuf.buf_size) /\
    aid = sa.cs_next_id /\ sa.cs_next_id <= aid /\ aid < sm.cs_next_id /\
    vv = LocatedValue (cenv.ce_func_return_type (nsid_to_string (src,name)))
           (base_ptr rbuf))
Proof
  rpt gen_tac >> strip_tac >>
  qhdtm_x_assum `intcall_entry_full_mods` mp_tac >>
  pure_rewrite_tac[intcall_entry_full_mods_def] >>
  disch_then (strip_assume_tac o cj 14) >>
  qpat_x_assum `!callee setup use_trans nkeys imm_len dflts lbl' ce params has_rb is_nr key trans view ctor imm_len' ss' rt. _` kall_tac >>
  gvs[] >> rename1 `LENGTH inst.inst_outputs = nret` >>
  Cases_on `nret = 0`
  >- (Cases_on `rbs = 0` >> gvs[] >> suspend "void_arity") >>
  gvs[] >> suspend "register_arity"
QED

Resume intcall_entry_invoke_continuation_mods[void_arity]:
  markerLib.RESUME_TAC >>
  qhdtm_assum `emit_void` mp_tac >>
  pure_rewrite_tac[emitHelperTheory.emit_void_def, compileEnvTheory.fresh_id_def,
       compileEnvTheory.emit_def, compileEnvTheory.comp_bind_def,
       compileEnvTheory.comp_return_def] >>
  simp_tac (srw_ss()) [compileEnvTheory.emit_def] >> strip_tac >>
  gvs[fragExecTheory.fn_has_code_def] >>
  qpat_x_assum `isPREFIX _ _` mp_tac >>
  simp_tac (srw_ss()) [rich_listTheory.IS_PREFIX_APPEND] >> strip_tac >>
  gvs[venomInstTheory.get_instruction_def, listTheory.EL_APPEND_EQN,
      venomInstTheory.mk_inst_def]
QED

Resume intcall_entry_invoke_continuation_mods[register_arity]:
  drule intCallResultTheory.store_multi_results_shape >> strip_tac >>
  `ci_mono st2 st3` by
    (qpat_assum `compile_stage_intcall_args _ _ _ _ _ st2 = _` mp_tac >>
     qpat_assum `compile_stage_intcall_args _ _ _ _ _ st2a = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[ci_mono_trans, ci_mono_compile_stage_intcall_args,
               cj 1 compile_expr_ci_mono, pairTheory.SND]) >>
  qpat_x_assum `ci_mono st2 st3` mp_tac >>
  simp[ci_mono_def] >> strip_tac >>
  drule loweringHaltTheory.compile_alloc_buffer_parts >> strip_tac >>
  qhdtm_assum `emit_multi_op` mp_tac >>
  pure_rewrite_tac[emitHelperTheory.emit_multi_op_def, compileEnvTheory.comp_bind_def] >>
  Cases_on `fresh_vars nret st3` >> simp_tac (srw_ss()) [] >>
  pure_rewrite_tac[emitHelperTheory.emit_inst_def, compileEnvTheory.comp_bind_def,
     compileEnvTheory.fresh_id_def, compileEnvTheory.comp_return_def] >>
  simp_tac (srw_ss()) [LET_THM, compileEnvTheory.emit_def, compileEnvTheory.comp_ignore_bind_def,
      compileEnvTheory.comp_bind_def, compileEnvTheory.comp_return_def,
      compileEnvTheory.fresh_id_def] >> strip_tac >>
  drule fresh_vars_positions >> strip_tac >>
  gvs[fragExecTheory.fn_has_code_def, exprLoweringPropsTheory.same_blocks_def] >>
  qpat_x_assum `isPREFIX _ _` mp_tac >>
  simp_tac (srw_ss()) [rich_listTheory.IS_PREFIX_APPEND] >> strip_tac >>
  gvs[venomInstTheory.get_instruction_def, listTheory.EL_APPEND_EQN,
      venomInstTheory.mk_inst_def, listTheory.APPEND_ASSOC] >>
  conj_tac >-
    simp[listTheory.ALL_DISTINCT_GENLIST, ASCIInumbersTheory.toString_inj] >>
  conj_tac >-
    (simp[listTheory.MEM_GENLIST, loweringStateRelDefsTheory.not_fresh_at_def,
          ASCIInumbersTheory.toString_inj] >>
     rpt strip_tac >> qexists `i + st3.cs_next_var` >> simp[] >> decide_tac) >>
  qmatch_asmsub_abbrev_tac `store_multi_results _ _ _ st4` >>
  qexistsl [`rbuf`, `STRING #"%" (toString sa.cs_next_var)`, `st4`] >>
  simp[Abbr `st4`, fragExecTheory.emitted_blocks_def,
       listTheory.MEM_GENLIST, loweringStateRelDefsTheory.not_fresh_at_def,
       ASCIInumbersTheory.toString_inj] >>
  rpt strip_tac >> fs[ASCIInumbersTheory.toString_inj] >> decide_tac
QED
Finalise intcall_entry_invoke_continuation_mods
