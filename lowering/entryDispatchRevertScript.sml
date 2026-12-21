(* Joint rejection of a linear selector miss. *)
Theory entryDispatchRevert
Ancestors fragGasOriginPtrLoop entryValueRevertPtr entryPrefixPtr fragGasEmitCtrl gasPathPtrExec fragExecPtr
  fragGasOriginPtr fragGasOrigin fragGasPathMem fragGasPathPtr
  entryDispatchPtr moduleLoweringProps emitHelperProps contextCodegenRel
  fragExec venomInst venomState venomExecSemantics ptrDiscipline ptrSafeRun
  fragGasMode compileEnv words list codegenRel stmtLowering emitHelper
  abiBuiltinAllocation allocationPtr exprLoweringProps loweringHalt fragGasSeqPtr stmtReasonMemory
  gasEvents gasCount instMemFrontier memSafeRun unitTransformDefs
  runtimeBodyStartDefs finite_map entryDecodeStructure ptrSafetyTransport

Theorem linear_dispatch_fallback_revert_joint:
  compile_selector_dispatch_linear selectors fallback st = ((),st') /\
  fn_has_code st st' fn /\
  EVERY (\(sel,lbl). sel < 2 ** 32) selectors /\
  LENGTH ss.vs_call_ctx.cc_calldata < dimword (:256) /\
  fresh_vars_wrt st ss /\ ~ss.vs_halted /\
  ss.vs_current_bb = st.cs_current_bb /\
  ss.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo ss /\ (ctx_has_dalloca ctx ==> allocas_below_fmp ss) /\
  linear_dispatch_target ss.vs_call_ctx.cc_calldata selectors fallback = fallback /\
  sa.cs_current_bb = fallback /\ sa.cs_current_insts = [] /\
  emit_inst REVERT [Lit 0w; Lit 0w] [] sa = ((),sb) /\
  fn_has_code sa sb fn ==>
  ?s G' tn'.
    s.vs_returndata = [] /\
    gas_path_mem ctx fn ss 0 (Abort Revert_abort s) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (ss,G,tn) [] (Abort Revert_abort s,G',tn')) /\
    (!D fuel. ptr_safe_run F D lo fuel ctx fn PG G tn ss)
Proof
  strip_tac >>
  `?bb. lookup_block fallback fn.fn_blocks = SOME bb /\
    get_instruction bb 0 = SOME (mk_inst sa.cs_next_id REVERT [Lit 0w; Lit 0w] [])` by
    (drule emit_inst_extends >> strip_tac >>
     drule_all fn_has_code_same_block >> strip_tac >>
     first_x_assum (qspec_then `0` mp_tac) >> gvs[]) >>
  `!bb. lookup_block fallback fn.fn_blocks = SOME bb ==>
    phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> gvs[] >>
     Cases_on `bb.bb_instructions` >>
     gvs[get_instruction_def, phi_prefix_length_def, mk_inst_def]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp ss` by simp[] >>
  `!bb. lookup_block (linear_dispatch_target ss.vs_call_ctx.cc_calldata selectors fallback)
    fn.fn_blocks = SOME bb ==> phi_prefix_length bb.bb_instructions = 0` by simp[] >>
  drule_all compile_selector_dispatch_linear_ptr_endpoint >>
  disch_then (qspecl_then [`tn`, `PG`, `G`] strip_assume_tac) >>
  rename1 `vars_pc_only ss tt` >>
  `allocas_from lo tt /\ (ctx_has_dalloca ctx ==> allocas_below_fmp tt)` by
    (gvs[vars_pc_only_def, venom_state_component_equality, allocas_from_def,
         allocas_below_fmp_def] >> metis_tac[]) >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
     (tt,G',tn') [] (Abort Revert_abort (revert_state (set_returndata [] tt)),G',tn')` by
    (rpt gen_tac >> irule emit_abort_origin_ptr >> simp[] >>
     qexistsl_tac [`REVERT`, `[Lit 0w; Lit 0w]`, `sa`, `sb`] >>
     simp[mk_inst_def, step_inst_base_opcode_eqs, eval_operand_def]) >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
     (ss,G,tn) [] (Abort Revert_abort (revert_state (set_returndata [] tt)),G',tn')` by
    (metis_tac[gas_origin_ptr_path_append, APPEND]) >>
  qexistsl_tac [`revert_state (set_returndata [] tt)`, `G'`, `tn'`] >>
  simp[revert_state_def, set_returndata_def] >> conj_tac
  >- (qpat_assum `!D explicit. gas_origin_ptr_path F _ (ss,G,tn) [] (Abort _ _,_,_)`
        (qspecl_then [`ARB`, `ARB`] mp_tac) >>
      disch_then (mp_tac o MATCH_MP gas_origin_ptr_path_projections) >> strip_tac >>
      drule gas_origin_path_erase >>
      simp[gas_marked_path_def, revert_state_def, set_returndata_def]) >>
  rpt gen_tac >>
  qpat_x_assum `!D. _ ==> !fuel. ptr_safe_run F _ _ _ _ _ _ _ _ ss`
    (qspec_then `D` irule) >>
  irule ptr_safe_blocks_from_phi_free_run >> simp[] >>
  gen_tac >> simp[ptr_safe_run_def, Once ptr_safe_block_def] >>
  simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
    mk_inst_def, source_memory_write_ranges_def, source_memory_read_ranges_def,
    memory_range_of_operands_def, eval_operand_def, op_taint_def,
    step_inst_non_invoke, step_inst_base_opcode_eqs]
QED

Theorem installed_empty_revert_code:
  compile_empty_revert sa = ((),sb) /\ fn_has_code sa sb fn ==>
  ?bb p. lookup_block sa.cs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb (LENGTH sa.cs_current_insts) =
      SOME (mk_inst sa.cs_next_id ALLOCA [Lit 0w] [p]) /\
    get_instruction bb (SUC (LENGTH sa.cs_current_insts)) =
      SOME (mk_inst (SUC sa.cs_next_id) REVERT [Var p; Lit 0w] [])
Proof
  simp[compile_empty_revert_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  rename1 `compile_alloc_buffer 0 sa = (buf,sm)` >>
  drule abi_builtin_alloc_buffer_shape >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emit_op_extends >> strip_tac >>
  drule emit_inst_extends >> strip_tac >>
  qabbrev_tac `p = STRING #"%" (toString sa.cs_next_var)` >>
  `sm.cs_next_id = SUC sa.cs_next_id` by
    metis_tac[emit_op_next_id, arithmeticTheory.ADD1] >>
  `sb.cs_current_insts = sa.cs_current_insts ++
    [mk_inst sa.cs_next_id ALLOCA [Lit 0w] [p];
     mk_inst (SUC sa.cs_next_id) REVERT [Var p; Lit 0w] []]` by
    simp[Abbr `p`, APPEND_ASSOC] >>
  `sb.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  drule_all fn_has_code_same_block >> strip_tac >>
  qpat_assum `!i:num. i < LENGTH _ ==> get_instruction _ _ = _`
    (qspec_then `0` (assume_tac o SIMP_RULE (srw_ss()) [])) >>
  qpat_assum `!i:num. i < LENGTH _ ==> get_instruction _ _ = _`
    (qspec_then `1` (assume_tac o SIMP_RULE (srw_ss()) [GSYM arithmeticTheory.ADD1])) >>
  qexistsl_tac [`bb`,`p`] >> asm_rewrite_tac[]
QED

Theorem zero_alloca_step:
  ?raw ptr.
    step_inst_base (mk_inst id ALLOCA [Lit 0w] [p]) s = OK raw /\
    eval_operand (Var p) raw = SOME ptr /\
    raw.vs_current_bb = s.vs_current_bb /\ raw.vs_halted = s.vs_halted /\
    ((allocas_from lo s /\ lo <= s.vs_alloca_next) ==> allocas_from lo raw) /\
    ((allocas_below_fmp s /\ s.vs_alloca_next <= w2n s.vs_initial_fmp) ==>
      allocas_below_fmp raw)
Proof
  simp[step_alloca_eq] >> Cases_on `FLOOKUP s.vs_allocas id` >>
  TRY (PairCases_on `x`) >>
  gvs[eval_operand_def,update_var_def,lookup_var_def,FLOOKUP_UPDATE,
      allocas_from_def,allocas_below_fmp_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >> res_tac
QED

(* A zero-length buffer can be allocated at the current cursor. *)
Theorem installed_empty_revert_entry:
  compile_empty_revert sa = ((),sb) /\ fn_has_code sa sb fn /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = 0 /\
  sa.cs_current_insts = [] /\ ~s.vs_halted /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\ s.vs_alloca_next <= w2n s.vs_initial_fmp) ==>
  ?t G' tn'.
    t.vs_returndata = [] /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (Abort Revert_abort t,G',tn')) /\
    !D fuel. ptr_safe_blocks F D lo fuel ctx fn PG G tn s
Proof
  strip_tac >> drule_all installed_empty_revert_code >> strip_tac >>
  qabbrev_tac `alloc = mk_inst sa.cs_next_id ALLOCA [Lit 0w] [p]` >>
  qabbrev_tac `abort = mk_inst (SUC sa.cs_next_id) REVERT [Var p; Lit 0w] []` >>
  `get_instruction bb 0 = SOME alloc /\ get_instruction bb 1 = SOME abort` by
    (qpat_assum `get_instruction bb (LENGTH _) = _` mp_tac >>
     qpat_assum `get_instruction bb (SUC (LENGTH _)) = _` mp_tac >>
     simp_tac bool_ss [ASSUME ``sa.cs_current_insts = []``, LENGTH, GSYM arithmeticTheory.ONE]) >>
  mp_tac (Q.INST [`id` |-> `sa.cs_next_id`, `p` |-> `p`, `s` |-> `s`]
    zero_alloca_step) >>
  strip_tac >>
  rename1 `step_inst_base (mk_inst sa.cs_next_id ALLOCA [Lit 0w] [p]) s = OK raw` >>
  rename1 `eval_operand (Var p) raw = SOME addr` >>
  qabbrev_tac `u = raw with vs_inst_idx := 1` >>
  qabbrev_tac `G1 = step_prov PG G alloc raw` >>
  qabbrev_tac `tn1 = step_taint alloc s raw tn` >>
  `step_inst_base alloc s = OK raw` by simp[Abbr `alloc`] >>
  `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
   u.vs_inst_idx = 1 /\ ~u.vs_halted /\ eval_operand (Var p) u = SOME addr` by
    fs[Abbr `u`, eval_operand_def, lookup_var_def] >>
  `allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by
    (simp[Abbr `u`, allocas_from_def, allocas_below_fmp_def] >>
     fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  `op_taint tn1 (Var p) = {}` by
    simp[Abbr `tn1`, step_taint_def, set_var_taint_def, FLOOKUP_UPDATE,
      Abbr `alloc`, mk_inst_def, op_taint_def, out_taint_def, eval_operand_def] >>
  `!D fuel. ptr_inst_ok D lo fuel ctx fn G tn alloc s` by
    (rpt gen_tac >> irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[Abbr `alloc`, ptr_inst_ok_alloca] >> metis_tac[]) >>
  `alloc.inst_opcode = ALLOCA` by simp[Abbr `alloc`, mk_inst_def] >>
  `!D explicit. gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK u,G1,tn1)` by
    (rpt gen_tac >>
     mp_tac (Q.INST [`i` |-> `alloc`, `u` |-> `raw`, `func` |-> `fn`]
       straight_line_origin_ptr_edge) >>
     simp[Abbr `u`, Abbr `G1`, Abbr `tn1`] >>
     disch_then irule >>
     simp[Abbr `alloc`, mk_inst_def, is_terminator_def,
       inst_mem_below_frontier_def, inst_dload_in_section_def,
       source_memory_read_ranges_def, source_memory_write_ranges_def]) >>
  qabbrev_tac `t = revert_state (set_returndata [] u)` >>
  `!fuel. step_inst fuel ctx abort u = Abort Revert_abort t` by
    simp[Abbr `abort`, Abbr `t`, step_inst_non_invoke, step_revert_eq, mk_inst_def, eval_operand_def] >>
  `!D fuel. ptr_inst_ok D lo fuel ctx fn G1 tn1 abort u` by
    (rpt gen_tac >> simp[ptr_inst_ok_def, access_ok_def, taint_ok_def] >>
     simp[Abbr `abort`, mk_inst_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, memory_range_of_operands_def, eval_operand_def] >>
     rpt strip_tac >> Cases_on `op = Var p` >> Cases_on `op = Lit 0w` >> gvs[op_taint_def]) >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (u,G1,tn1) []
      (Abort Revert_abort t,G1,tn1)` by
    (rpt gen_tac >> irule exit_inst_origin_ptr >> simp[exit_result_def] >>
     simp[Abbr `abort`, mk_inst_def, gas_events_step_def, gas_count_step_def,
       mem_safe_step_non_invoke, inst_mem_below_frontier_def,
       inst_dload_in_section_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, memory_range_of_operands_def, eval_operand_def]) >>
  qexistsl_tac [`t`, `G1`, `tn1`] >>
  conj_tac >- simp[Abbr `t`, revert_state_def, set_returndata_def] >>
  conj_tac
  >- (rpt gen_tac >>
      qpat_assum `!D explicit. gas_origin_ptr_edge F _ _ _ _`
        (qspecl_then [`D`, `explicit`] assume_tac) >>
      drule (cj 2 gas_origin_ptr_path_rules) >> simp[] >>
      disch_then irule >> simp[]) >>
  rpt gen_tac >> irule ptr_safe_blocks_nonphi_run >>
  reverse conj_tac >- (simp[] >> qexistsl_tac [`bb`, `alloc`] >> simp[]) >>
  gen_tac >> simp[ptr_safe_run_def] >>
  `!fuel. step_inst fuel ctx alloc s = OK raw` by
    simp[Abbr `alloc`, step_inst_non_invoke, mk_inst_def] >>
  `ghost_step F fuel ctx PG G tn alloc s = (G1,tn1)` by
    simp[Once ghost_step_def, Abbr `G1`, Abbr `tn1`] >>
  `abort.inst_opcode = REVERT` by simp[Abbr `abort`, mk_inst_def] >>
  simp[Once ptr_safe_block_def, ptr_safe_step_def, is_terminator_def, allocas_from_def] >>
  qpat_assum `Abbrev (u = _)`
    (fn th => PURE_REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[Once ptr_safe_block_def, ptr_safe_step_def, allocas_from_def]
QED

Theorem linear_runtime_fallback_revert_joint:
  compile_linear_dispatch_prefix fallback st = (mid,ds) /\
  linear_runtime_fallback_open selectors packages fallback mid ds sa /\
  fn_has_code st sa fn /\
  EVERY (\(sel,lbl). sel < 2 ** 32) selectors /\
  EVERY (\p. IS_SOME (ALOOKUP packages (SND p))) selectors /\
  LENGTH ss.vs_call_ctx.cc_calldata < dimword (:256) /\
  fresh_vars_wrt st ss /\ ~ss.vs_halted /\
  ss.vs_current_bb = st.cs_current_bb /\ ss.vs_inst_idx = LENGTH st.cs_current_insts /\
  ss.vs_allocas = FEMPTY /\ ss.vs_alloca_next = 0 /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp ss) /\
  (!l b. lookup_block l fn.fn_blocks = SOME b ==> phi_prefix_length b.bb_instructions = 0) /\
  linear_dispatch_target ss.vs_call_ctx.cc_calldata selectors fallback = fallback /\
  sa.cs_current_bb = fallback /\ sa.cs_current_insts = [] /\
  compile_empty_revert sa = ((),sb) /\ fn_has_code sa sb fn ==>
  ?s G' tn'.
    s.vs_returndata = [] /\
    gas_path_mem ctx fn ss 0 (Abort Revert_abort s) /\
    (!D explicit. gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG)
      (ss,G,tn) [] (Abort Revert_abort s,G',tn')) /\
    !D fuel. ptr_safe_run F D 0 fuel ctx fn PG G tn ss
Proof
  strip_tac >>
  `allocas_from 0 ss` by simp[allocas_from_def] >>
  drule_all linear_runtime_dispatch_ptr_endpoint >>
  disch_then (qspecl_then [`tn`, `PG`, `G`] strip_assume_tac) >>
  `tt.vs_allocas = FEMPTY /\ tt.vs_alloca_next = 0 /\
   tt.vs_initial_fmp = ss.vs_initial_fmp /\ tt.vs_fmp = ss.vs_fmp` by
    fs[vars_pc_only_def, venom_state_component_equality] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp tt` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp ss`
       (mp_tac o REWRITE_RULE [allocas_below_fmp_def]) >>
     simp[allocas_below_fmp_def]) >>
  `tt.vs_current_bb = sa.cs_current_bb` by simp[] >>
  mp_tac (Q.INST [`s` |-> `tt`, `ctx` |-> `ctx`, `fn` |-> `fn`,
    `sa` |-> `sa`, `sb` |-> `sb`, `PG` |-> `PG`, `G` |-> `G'`, `tn` |-> `tn'`,
    `lo` |-> `0`]
    installed_empty_revert_entry) >>
  simp[allocas_from_def] >>
  disch_then (qx_choosel_then [`s`, `G''`, `tn''`] strip_assume_tac) >>
  `!D explicit. gas_origin_ptr_path F (D,0,explicit,ctx,fn,PG)
      (ss,G,tn) [] (Abort Revert_abort s,G'',tn'')` by
    (rpt gen_tac >>
     irule gas_origin_ptr_path_trans >>
     qexistsl_tac [`G'`, `tt`, `tn'`] >> simp[]) >>
  qexistsl_tac [`s`, `G''`, `tn''`] >> simp[] >>
  qpat_assum `!D explicit. gas_origin_ptr_path F _ (ss,G,tn) [] (Abort _ _,_,_)`
    (qspecl_then [`ARB`, `ARB`] mp_tac) >>
  disch_then (mp_tac o MATCH_MP gas_origin_ptr_path_projections) >> strip_tac >>
  drule gas_origin_path_erase >> simp[gas_marked_path_def]
QED
