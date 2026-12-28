Theory o2ModeSampleScratch
Ancestors
  fragGasOriginPtr fragGasSeqPtr fragGasSeqAbort ptrSafeRun ptrDiscipline
  venomInst venomExecSemantics venomState venomInstProofs instIdxIndep
  memSafeRun ghostPcTransportPtr fragExec fragExecPtr
  exprPtrUnwrapAllocation bodyFullHashKeccakFixed
  gasOutcomeFull gasOutcomeFullMods gasExemptCert
  decoderBudgetAllocaCorePtr decoderGhostFramePtr
  exprLoweringProps abiDecoderIndexInit abiDecoderAllocation compileEnv
  emitHelper loweringStateRelDefs words
  decoderIndexInitCorePtr decoderAllocationBoundsPtr compileAllocaProvenance
  rich_list context wordLoadStorePtr finite_map bodyPtrDefs codegenRel venomMemProps
  actualIndexInitPtr actualDecoderAllocationPtr allocaSiteResource venomMemDefs
  emitHelperProps instMemFrontier ptrSafetyTransport arithmetic list
  fragGasOriginPtrLoop venomExecProps fragExecMem fragGasOrigin fragGasPathPtr
  stmtForRangeMemoryParts fragGasPathMem unitTransformDefs
  ctorDeployMemoryRunPtrPrefixRegisterAddress typedCopyOriginPtrBase
  exprPtrUnwrapLoopEntry exprPtrUnwrapEnsureShape exprPtrUnwrapSingleSegment
  exprPtrUnwrapEnsureSingle exprPtrUnwrapFrames exprSimStorageCopy
  gasOriginGhostSitePlacement bufferAllocationExecution allocationPtr
  slotCopyExecution copyExecution bodyFullUnwrapRun
  bodyFullAllocaFresh bodyFullConvertCopyRun exprSimConvertBytes allocaFootprint
  reasonCopySourcePtr exprPtrUnwrapAllocEntry allocasBelowFmpUpdatesProps
  fragGasCopyLoop fragGasCopySeqLiftProps fragGasStorageCopyBodyProps
  fragGasStorageCopyHeaderProps exprSimPtrTopLevelStorageCopy bodyMemAssignTopCopyCompiler
  bodyMemAssignTopCopyLoop checkedPrefixCursor contextCodegenRel gasEvents gasCount

Theorem step_origin_ptr_path_mem_safe_mode:
  !retaint.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> GAS /\
    mem_safe_step 0 ctx i s /\
    ptr_safe_step retaint D lo 0 ctx func PG G tn i s /\
    step_inst 0 ctx i s = OK u /\
    ghost_step retaint 0 ctx PG G tn i s = (G', tn') ==>
    gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG) (s, G, tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx), G', tn')
Proof
  gen_tac >> strip_tac >>
  `step_inst_base i s = OK u` by gvs[step_inst_non_invoke] >>
  `~u.vs_halted` by metis_tac[step_preserves_halted] >>
  `G' = step_prov PG G i u /\ tn' = mode_step_taint retaint i s u tn` by
    (qspecl_then [`0`, `ctx`, `PG`, `G`, `tn`, `i`, `s`, `u`] mp_tac
       ghost_step_non_invoke >> simp[]) >>
  `ptr_inst_ok D lo 0 ctx func G tn i s` by metis_tac[ptr_safe_step_inst_ok] >>
  mp_tac straight_line_origin_ptr_edge_mem_safe >> simp[] >> strip_tac >>
  `gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
     (u with vs_inst_idx := SUC s.vs_inst_idx, step_prov PG G i u,
      mode_step_taint retaint i s u tn) []
     (OK (u with vs_inst_idx := SUC s.vs_inst_idx), step_prov PG G i u,
      mode_step_taint retaint i s u tn)` by simp[gas_origin_ptr_path_rules] >>
  drule_all (cj 2 gas_origin_ptr_path_rules) >> simp[]
QED

Theorem gas_origin_ptr_path_false_cases_mode:
  !retaint.
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) marks (r,G',tn') <=>
      (marks = [] /\ r = OK s /\ G' = G /\ tn' = tn /\ ~s.vs_halted) \/
      (?left right mid G1 tn1.
         marks = left ++ right /\
         gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG)
           (s,G,tn) left (OK mid,G1,tn1) /\
         gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
           (mid,G1,tn1) right (r,G',tn')) \/
      (gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG)
         (s,G,tn) marks (r,G',tn') /\ exit_result r) \/
      (?bb post.
         marks = [] /\ r = Abort Revert_abort post /\
         lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
         decode_stop G tn func s /\ allocas_from lo s /\
         (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
         gas_path ctx func s 0 (Abort Revert_abort post) /\
         ?fuel. run_from fuel ctx func s = Abort Revert_abort post /\
                ghost_run retaint fuel ctx func PG G tn s = (G',tn'))
Proof
  gen_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [gas_origin_ptr_path_cases])) >>
  simp[] >> metis_tac[]
QED

Theorem straight_line_step_origin_mode:
  !retaint.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
    ~is_terminator i.inst_opcode /\
    inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
    (ctx_has_dalloca ctx ==>
      dalloca_no_wrap i s /\
      (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
    ptr_inst_ok D lo 0 ctx fn G tn i s /\
    step_inst_base i s = OK t ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
       step_prov PG G i t, mode_step_taint retaint i s t tn)
Proof
  gen_tac >> strip_tac >>
  `mem_safe_step 0 ctx i s` by simp[mem_safe_step_non_invoke] >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
     (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
      step_prov PG G i t, mode_step_taint retaint i s t tn)` by
    (mp_tac (Q.INST [`func` |-> `fn`, `u` |-> `t`]
               straight_line_origin_ptr_edge_mem_safe) >> simp[]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  disch_then (qspec_then `[]` mp_tac) >>
  `~t.vs_halted` by metis_tac[step_preserves_halted, step_inst_non_invoke] >>
  simp[cj 1 gas_origin_ptr_path_rules]
QED

Theorem navigation_instruction_origin_mode:
  !retaint.
    sb.cs_current_bb = sa.cs_current_bb /\
    sb.cs_current_insts = sa.cs_current_insts ++ [i] /\
    fn_has_code sa sb func /\ ~s.vs_halted /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
    ~is_terminator i.inst_opcode /\
    inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
    (ctx_has_dalloca ctx ==>
      dalloca_no_wrap i s /\
      (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
    ptr_inst_ok D lower 0 ctx func G tn i s /\
    step_inst_base i s = OK t ==>
    gas_origin_ptr_path retaint (D,lower,explicit,ctx,func,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
       step_prov PG G i t, mode_step_taint retaint i s t tn)
Proof
  gen_tac >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i` by
    (drule_all fn_has_code_same_block >> strip_tac >>
     qexists_tac `bb` >> simp[] >>
     first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  irule straight_line_step_origin_mode >> simp[] >> metis_tac[]
QED

Theorem unwrap_alloc_origin_path_mode:
  !retaint.
    compile_alloc_buffer nb sm = (buf,mid) /\ fn_has_code sm mid func /\
    stmt_state_rel H ctx func cenv cx es s /\ nb < dimword (:256) /\
    allocas_from lo s /\ ~s.vs_halted /\
    s.vs_current_bb = sm.cs_current_bb /\
    s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
    ?out u.
      buf.buf_operand = Var out /\
      step_inst_base (mk_inst sm.cs_next_id ALLOCA [Lit (n2w nb)] [out]) s = OK u /\
      gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
        (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
         step_prov PG G (mk_inst sm.cs_next_id ALLOCA [Lit (n2w nb)] [out]) u,
         mode_step_taint retaint (mk_inst sm.cs_next_id ALLOCA [Lit (n2w nb)] [out]) s u tn)
Proof
  gen_tac >> strip_tac >>
  imp_res_tac stmt_state_rel_allocas_below_fmp >>
  drule_all unwrap_alloc_generated_step >>
  disch_then (qspec_then `s` strip_assume_tac) >>
  qexists_tac `out` >>
  qmatch_asmsub_abbrev_tac `step_inst_base inst s = OK u` >>
  qexists_tac `u` >> simp[] >>
  drule_all unwrap_alloc_code_prefix >> strip_tac >>
  `isPREFIX [inst] (DROP s.vs_inst_idx bb.bb_instructions)` by metis_tac[] >>
  drule instruction_prefix_cursor >> strip_tac >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
   ~is_terminator inst.inst_opcode` by
    (simp[Abbr `inst`] >> qspec_then `ALLOCA` mp_tac terminator_opcode_cases >> simp[]) >>
  `inst_mem_below_frontier inst s` by
    (irule below_frontier_no_ranges >> simp[Abbr `inst`]) >>
  `mem_safe_step 0 ctx inst s` by
    simp[Abbr `inst`, mem_safe_step_non_invoke] >>
  `ptr_inst_ok D lo 0 ctx func G tn inst s` by
    (irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[Abbr `inst`, ptr_inst_ok_alloca]) >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
     (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
      step_prov PG G inst u, mode_step_taint retaint inst s u tn)` by
    (mp_tac (Q.INST [`i` |-> `inst`] straight_line_origin_ptr_edge_mem_safe) >>
     simp[]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  disch_then (qspec_then `[]` mp_tac) >>
  `~u.vs_halted` by metis_tac[step_preserves_halted, step_inst_non_invoke] >>
  simp[cj 1 gas_origin_ptr_path_rules]
QED

Theorem decoder_indexed_origin_step_mode:
  !retaint.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb n = SOME i /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
    ~is_terminator i.inst_opcode /\
    inst_mem_below_frontier i (s with vs_inst_idx := n) /\
    inst_dload_in_section i (s with vs_inst_idx := n) /\
    (ctx_has_dalloca ctx ==>
      dalloca_no_wrap i (s with vs_inst_idx := n) /\
      (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==>
       dalloca_size_bound i (s with vs_inst_idx := n))) /\
    ptr_inst_ok D lo 0 ctx fn G tn i (s with vs_inst_idx := n) /\
    step_inst_base i s = OK t ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG)
      (s with vs_inst_idx := n,G,tn) []
      (OK (t with vs_inst_idx := SUC n),step_prov PG G i t,mode_step_taint retaint i s t tn)
Proof
  gen_tac >> strip_tac >>
  `step_inst_base i (s with vs_inst_idx := n) = OK (t with vs_inst_idx := n)` by
    simp[step_inst_inst_idx_indep, cj 1 exec_result_map_def] >>
  `mem_safe_step 0 ctx i (s with vs_inst_idx := n)` by
    simp[mem_safe_step_non_invoke] >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,fn,PG)
     (s with vs_inst_idx := n,G,tn) []
     (OK (t with vs_inst_idx := SUC n), step_prov PG G i t,
      mode_step_taint retaint i s t tn)` by
    (mp_tac (Q.INST [`s` |-> `s with vs_inst_idx := n`,
      `u` |-> `t with vs_inst_idx := n`, `func` |-> `fn`]
        straight_line_origin_ptr_edge_mem_safe) >>
     simp[mode_step_taint_def, alloca_retaint_def]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  disch_then (qspec_then `[]` mp_tac) >>
  `~t.vs_halted` by metis_tac[step_preserves_halted, step_inst_non_invoke] >>
  simp[cj 1 gas_origin_ptr_path_rules]
QED

Theorem gas_outcome_full_def_mode:
  !retaint.
    gas_outcome_full retaint (DF, lo, explicit, ctx, func, PG) tops cx st0 source
        (es, s, G, tn) Q R <=>
      ?marks.
        (gas_bad_storage_at cx st0 source es s marks /\
         ?H leaf leaf_pg leaf_g leaf_tn finish.
           (storage_trace_domain cx st0 es.storage_trace ==>
            valid_horizon cx st0 H es.storage_trace) /\
           gas_origin_ptr_focus retaint (DF H, lo, explicit, ctx, func, PG)
             (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish)) \/
        (?res ee r G' tn'.
          (!tail.
            source (es with gas_obs :=
                      gas_explicit marks s.vs_gas_readings ++ tail) =
              (res, ee with gas_obs := tail)) /\
          storage_trace_domain cx st0 ee.storage_trace /\
          !H. valid_horizon cx st0 H ee.storage_trace ==>
            gas_origin_ptr_path retaint (DF H, lo, explicit, ctx, func, PG)
              (s, G, tn) marks (r, G', tn') /\
            ((?t. r = OK t /\ Q H res (ee with gas_obs := []) G' tn' t) \/
             (exit_result r /\ create_size_exit_ok ctx res r /\
              (MEM func ctx.ctx_functions ==>
                static_write_result_ok ctx res r /\
                static_write_request_agreement H cx.txn.target ctx ee.requests r) /\
              R H res (ee with gas_obs := []) (G', tn') r))) \/
        (?err ee leaf leaf_pg leaf_g leaf_tn finish.
          gas_exempt_cert T tops (ctx, func)
            (ignore_bind source (return ()))
            (es, s) marks (err, ee) (leaf, finish) /\
          ?H. (storage_trace_domain cx st0 es.storage_trace ==>
               valid_horizon cx st0 H es.storage_trace) /\
              gas_origin_ptr_focus retaint (DF H, lo, explicit, ctx, func, PG)
                (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish))
Proof
  gen_tac >>
  simp[gas_outcome_full_singleton_def, gas_outcome_full_mods_def,
       gas_exempt_cert_singleton_def]
QED

Theorem budget_alloca_endpoint_exact_ptr_origin_core_mode:
  !retaint.
    emit_op ALLOCA [Lit 32w] sa = (ip,sb) /\
    abi_decoder_budget first last b cap s /\ sa.cs_next_id IN abi_decoder_ids first last /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q p. (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\
        (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        ~s.vs_halted /\ lower <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      ip = Var q /\ lookup_var q t = SOME (n2w p) /\
      b <= p /\ p + 32 <= b + cap /\ p + 32 < dimword (:256) /\
      ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) 32 /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R) /\
      u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
      u.t_mem DIFF {a | p <= a /\ a < p + 32} =
        tn.t_mem DIFF {a | p <= a /\ a < p + 32} /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
        s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  gen_tac >> Cases_on `retaint` >> simp_tac bool_ss []
  >~ [`frag_exec_ptr H cx ctx PG sa sb _ _ R`]
  >- MATCH_ACCEPT_TAC budget_alloca_endpoint_exact_ptr_origin_core >>
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  simp[run_inst_seq_def, AllCaseEqs()] >> strip_tac >>
  `sb.cs_next_id = sa.cs_next_id + 1 /\ sb.cs_current_bb = sa.cs_current_bb` by
    (qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
     simp[emit_op_def, fresh_var_def, fresh_id_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >> strip_tac >> gvs[]) >>
  drule_all budget_alloca_observations >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >>

  qmatch_asmsub_abbrev_tac `ptr_covers HG old_taint q t 32` >>
  qabbrev_tac `alloc = mk_inst sa.cs_next_id ALLOCA [Lit 32w] [q]` >>
  qabbrev_tac `end_taint = mode_step_taint T (mk_inst sa.cs_next_id ALLOCA [Lit 32w] [q]) s t tn` >>
  `exec_alloca alloc s (32w:bytes32) = OK t` by
    (qpat_x_assum `step_inst_base _ s = OK t` mp_tac >>
     simp[Abbr `alloc`, step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def]) >>
  `b + cap < dimword (:256)` by metis_tac[abi_decoder_budget_word_bound] >>
  `FLOOKUP t.vs_allocas sa.cs_next_id = SOME (p,32)` by
    (mp_tac (Q.INST [`inst` |-> `alloc`, `out` |-> `q`]
       abi_decoder_alloca32) >>
     simp[Abbr `alloc`, mk_inst_def] >> strip_tac >> gvs[n2w_11] >> decide_tac) >>
  `old_taint.t_mem DIFF {a | p <= a /\ a < p + 32} =
   tn.t_mem DIFF {a | p <= a /\ a < p + 32}` by
    (fs[Abbr `old_taint`, Abbr `alloc`] >> irule budget_alloca_mem_difference >>
     metis_tac[]) >>
  `end_taint.t_mem DIFF {a | p <= a /\ a < p + 32} =
   tn.t_mem DIFF {a | p <= a /\ a < p + 32}` by
    (simp[Abbr `end_taint`, mode_step_taint_def, alloca_retaint_def,
          mk_inst_def, range_bytes_def] >>
     fs[Abbr `old_taint`, Abbr `alloc`, mk_inst_def, pred_setTheory.DIFF_SAME_UNION]) >>
  `end_taint.t_stor = old_taint.t_stor /\
    end_taint.t_trans = old_taint.t_trans /\
    end_taint.t_var = old_taint.t_var` by
    fs[Abbr `end_taint`, Abbr `old_taint`, Abbr `alloc`, mode_step_taint_def,
       alloca_retaint_def, mk_inst_def] >>
  `end_taint.t_imm = tn.t_imm` by
    simp[Abbr `end_taint`, Abbr `old_taint`, Abbr `alloc`, mode_step_taint_def, alloca_retaint_def,
         mk_inst_def, step_taint_def, imm_taint_def] >>
  `ptr_covers HG end_taint q t 32` by
    (irule ptr_covers_frame >> simp[op_taint_def] >> metis_tac[]) >>
  qexistsl_tac [`HG`,`end_taint`,`p`] >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >>
     fs[Abbr `alloc`] >>
     simp_tac pure_ss [Abbr `HG`, Abbr `end_taint`] >>
     `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
     `LENGTH sa.cs_current_insts + 1 = SUC s.vs_inst_idx` by simp[ADD1] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     irule (Q.SPEC `T` navigation_instruction_origin_mode) >>
     simp[mk_inst_def, is_terminator_def, inst_dload_in_section_def] >>
     conj_tac >- (irule below_frontier_no_ranges >> simp[mk_inst_def]) >>
     conj_tac >- (qexistsl_tac [`sa`,`sb`] >> simp[mk_inst_def]) >>
     irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[GSYM mk_inst_def, ptr_inst_ok_alloca]) >>
  simp[] >> rpt strip_tac >>
  `x <> q` by (fs[not_fresh_at_def, Abbr `q`] >> metis_tac[LESS_EQ_REFL]) >>
  qpat_x_assum `!x. x <> q ==> _` drule >> simp[op_taint_def]
QED

Theorem index_alloca_room_at_cursor[local]:
  emit_op ALLOCA [Lit 32w] sa = (q,allocation_st) /\
  fn_has_code sa allocation_st func /\
  step_inst_base (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) s = OK v /\
  allocas_below_fmp s /\
  s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp ==>
  allocas_below_fmp (v with vs_inst_idx := k)
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qabbrev_tac `alloc = mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]` >>
  `MEM alloc (fn_insts func)` by
    (irule fn_has_code_current_member >>
     qexistsl_tac [`sa`,`allocation_st`] >> gvs[Abbr `alloc`]) >>
  `exec_alloca alloc s (32w:bytes32) = OK v` by
    (qpat_x_assum `step_inst_base _ s = OK v` mp_tac >>
     simp[Abbr `alloc`, step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def]) >>
  `v.vs_alloca_next + pending_alloca_size func v <=
   s.vs_alloca_next + pending_alloca_size func s` by
    (irule exec_alloca_static_charge >>
     qexistsl_tac [`alloc`,`32w:bytes32`] >> simp[Abbr `alloc`, mk_inst_def]) >>
  `v.vs_alloca_next <= w2n s.vs_initial_fmp` by decide_tac >>
  qpat_x_assum `exec_alloca alloc _ _ = _` mp_tac >>
  simp[exec_alloca_def, AllCaseEqs(), LET_THM] >>
  strip_tac >> gvs[update_var_def, allocas_below_fmp_def] >>
  rpt strip_tac >> fs[FLOOKUP_UPDATE] >>
  Cases_on `aid = alloc.inst_id` >> gvs[] >> res_tac
QED

Theorem abi_decode_index_init_endpoint_exact_ptr_origin_core_mode:
  !retaint.
    abi_decode_index_init sa = (ip,sb) /\
    abi_decoder_budget first last b cap s /\
    sa.cs_next_id IN abi_decoder_ids first last /\ ~s.vs_halted /\
    run_inst_seq (emitted_insts sa sb) s = OK t ==>
    ?HG u q p. (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\
        (ctx_has_dalloca ctx' ==> allocas_below_fmp s /\
          s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
        ~s.vs_halted /\ lower <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      ip = Var q /\ eval_operand ip t = SOME (n2w p) /\
      b <= p /\ p + 32 <= b + cap /\ mload p t = 0w /\
      ptr_covers HG u q (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx) 32 /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx)) R) /\
      u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
      u.t_mem = tn.t_mem DIFF {a | p <= a /\ a < p + 32} /\
      (!a. p <= a /\ a < p + 32 ==> a NOTIN u.t_mem) /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ lower <= s.vs_alloca_next /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s /\
          s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
        s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  gen_tac >> Cases_on `retaint` >> simp_tac bool_ss []
  >~ [`frag_exec_ptr H cx ctx PG sa sb _ _ R`]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] abi_decode_index_init_endpoint_exact_ptr_origin_core) >>
  strip_tac >> drule abi_decode_index_init_trace >> strip_tac >>
  `emit_op ALLOCA [Lit 32w] sa = (ip,allocation_st)` by
    (Cases_on `emit_op ALLOCA [Lit 32w] sa` >>
     gvs[compile_alloc_buffer_def, comp_bind_def, comp_return_def]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  drule emitted_insts_emit_void >> strip_tac >>
  `emitted_insts sa sb = emitted_insts sa allocation_st ++ emitted_insts allocation_st sb` by
    (simp[emitted_insts_def] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[DROP_LENGTH_APPEND]) >>
  `?v. run_inst_seq (emitted_insts sa allocation_st) s = OK v /\
       run_inst_seq (emitted_insts allocation_st sb) v = OK t` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK t` mp_tac >>
     simp[run_inst_seq_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all (Q.SPEC `T` budget_alloca_endpoint_exact_ptr_origin_core_mode) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [] o SPEC_ALL) >>
  `t = mstore p 0w v` by
    (qpat_x_assum `run_inst_seq (emitted_insts allocation_st sb) v = OK t` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_opcode_eqs, mk_inst_def,
          exec_write2_def, eval_operand_def, w2n_n2w] >>
     gvs[eval_operand_def] >> simp[w2n_n2w]) >>
  `sb.cs_current_bb = allocation_st.cs_current_bb` by
    (qpat_x_assum `emit_void _ _ _ = _` mp_tac >>
     simp[emit_void_def, fresh_id_def, emit_def, comp_bind_def,
          comp_ignore_bind_def, comp_return_def] >> strip_tac >> gvs[]) >>
  qabbrev_tac `v1 = v with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `ins = mk_inst allocation_st.cs_next_id MSTORE [Var q; Lit 0w] []` >>
  qabbrev_tac `u1 = step_taint ins v1 (mstore p 0w v1) u` >>
  `step_prov PG HG ins (mstore p 0w v1) = HG /\
   u1.t_var = u.t_var /\ u1.t_stor = u.t_stor /\ u1.t_trans = u.t_trans /\
   u1.t_mem = u.t_mem DIFF {a | p <= a /\ a < p + 32}` by
    (mp_tac mstore_ghost_frame >>
     disch_then (qspecl_then [`PG`,`HG`,`u`,`v1`,`allocation_st.cs_next_id`,
       `q`,`Lit 0w`,`n2w p`,`0w`] mp_tac) >>
     simp[Abbr `ins`, Abbr `u1`, Abbr `v1`, lookup_var_def,
          eval_operand_def, op_taint_def, w2n_n2w] >> gvs[lookup_var_def]) >>
  `u1.t_imm = tn.t_imm` by
    simp[Abbr `u1`, Abbr `ins`, step_taint_def, imm_taint_def, mk_inst_def] >>

  qexistsl_tac [`HG`,`u1`,`q`,`p`] >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >>
      `cs_extends sa allocation_st /\ cs_extends allocation_st sb` by
        (conj_tac >-
          (drule emit_op_extends >> simp[same_blocks_def] >> strip_tac >>
           irule cs_extends_same_block >> simp[IS_PREFIX_APPEND]) >>
         drule emit_void_extends >> simp[same_blocks_def] >> strip_tac >>
         irule cs_extends_same_block >> simp[IS_PREFIX_APPEND]) >>
      `fn_has_code sa allocation_st func /\ fn_has_code allocation_st sb func` by
        metis_tac[fragExecTheory.fn_has_code_split] >>
      `allocation_st.cs_current_bb = sa.cs_current_bb /\
       LENGTH allocation_st.cs_current_insts = SUC s.vs_inst_idx /\
       LENGTH sb.cs_current_insts = SUC (SUC s.vs_inst_idx)` by
        (imp_res_tac emit_op_same_blocks >> fs[same_blocks_def]) >>
      `gas_origin_ptr_path T (D,lower,explicit,ctx',func,PG) (s,G,tn) []
        (OK v1,HG,u)` by
        (qpat_assum `!D lower explicit ctx' func.
           _ ==> gas_origin_ptr_path T _ (s,G,tn) _ (OK _,HG,u)`
           (qspecl_then [`D`,`lower`,`explicit`,`ctx'`,`func`] mp_tac) >>
         impl_tac >- simp[] >> strip_tac >> fs[Abbr `v1`]) >>
      `step_inst_base (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
        [STRING #"%" (toString sa.cs_next_var)]) s = OK v` by
        gvs[run_inst_seq_def, AllCaseEqs()] >>
      `ctx_has_dalloca ctx' ==> allocas_below_fmp v1` by
        (strip_tac >>
         qpat_assum `ctx_has_dalloca ctx' ==> _` (drule_then strip_assume_tac) >>
         simp[Abbr `v1`] >> drule_all index_alloca_room_at_cursor >> simp[]) >>
      `allocas_from lower v1` by
        (simp[Abbr `v1`, allocas_from_def] >>
         `allocas_from lower v` suffices_by simp[allocas_from_def] >>
         irule (INST_TYPE [alpha |-> ``:256``] exec_alloca_preserves_allocas_from) >>
         qexistsl_tac [`32w:bytes32`, `mk_inst sa.cs_next_id ALLOCA [Lit 32w] [q]`, `s`] >>
         simp[] >> qpat_x_assum `step_inst_base _ s = OK v` mp_tac >>
         gvs[step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def]) >>
      `p + 32 <= v1.vs_alloca_next` by
        (simp[Abbr `v1`] >>
         `lookup_var (STRING #"%" (toString sa.cs_next_var)) v = SOME (n2w p)` by gvs[] >>
         qpat_assum `abi_decoder_budget first last b cap s` mp_tac >>
         qpat_assum `sa.cs_next_id IN abi_decoder_ids first last` mp_tac >>
         qpat_assum `p + 32 < dimword (:256)` mp_tac >>
         pop_assum mp_tac >>
         qpat_assum `step_inst_base _ s = OK v` mp_tac >>
         rpt (pop_assum kall_tac) >> rpt strip_tac >>
         Cases_on `FLOOKUP s.vs_allocas sa.cs_next_id` >>
         gvs[step_inst_base_opcode_eqs, mk_inst_def, exec_alloca_def,
           bind_outputs_def, eval_operand_def, AllCaseEqs()] >>
         gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE, n2w_11]
         >~ [`s.vs_alloca_next MOD dimword (:256) <= s.vs_alloca_next`]
         >- simp[MOD_LESS_EQ] >>
         qpat_x_assum `abi_decoder_budget first last b cap s` mp_tac >>
         simp_tac bool_ss [abi_decoder_budget_def] >> rpt strip_tac >>
         `offset + 32 <= s.vs_alloca_next` by metis_tac[] >>
         irule LESS_EQ_TRANS >> qexists_tac `offset + 32` >>
         simp[MOD_LESS_EQ]) >>
      `v.vs_current_bb = s.vs_current_bb /\ v.vs_halted = s.vs_halted` by
        (drule_all budget_alloca_observations >>
         disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >> simp[]) >>
      `ptr_covers HG u q v1 32` by
        gvs[ptr_covers_def, Abbr `v1`, eval_operand_def, lookup_var_def] >>
      `ptr_inst_ok D lower 0 ctx' func HG u ins v1` by
        (irule ptr_inst_ok_lower_bound_transport >> simp[] >>
         qexists_tac `0` >> simp[Abbr `ins`] >>
         irule ptr_inst_ok_mstore >> simp[op_taint_def]) >>
      `step_inst_base ins v1 = OK (mstore p 0w v1)` by
        simp[Abbr `ins`, Abbr `v1`, step_inst_base_opcode_eqs, mk_inst_def,
          exec_write2_def, eval_operand_def, lookup_var_def, w2n_n2w] >>
      `mode_step_taint T ins v1 (mstore p 0w v1) u = u1` by
        (simp[Abbr `u1`] >> irule mode_step_taint_non_alloca >>
         simp[Abbr `ins`, mk_inst_def]) >>
      `gas_origin_ptr_path T (D,lower,explicit,ctx',func,PG) (v1,HG,u) []
        (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u1)` by
        (`gas_origin_ptr_path T (D,lower,explicit,ctx',func,PG) (v1,HG,u) []
           (OK (mstore p 0w v1 with vs_inst_idx := SUC v1.vs_inst_idx),
            step_prov PG HG ins (mstore p 0w v1),
            mode_step_taint T ins v1 (mstore p 0w v1) u)` suffices_by
           simp[Abbr `v1`, mstore_def, ADD1] >>
         irule (Q.SPEC `T` navigation_instruction_origin_mode) >>
         simp[Abbr `ins`, Abbr `v1`, mk_inst_def, is_terminator_def,
           inst_dload_in_section_def] >>
         conj_tac >- (simp[GSYM mk_inst_def, below_frontier_MSTORE,
           eval_operand_def, lookup_var_def, w2n_n2w] >> gvs[]) >>
         qexistsl_tac [`allocation_st`,`sb`] >> gvs[mk_inst_def]) >>
      metis_tac[gas_origin_ptr_path_append, APPEND]) >>

  gvs[eval_operand_def] >>
  conj_tac >- simp[mload_mstore_same] >>
  conj_tac >- (fs[ptr_covers_def, Abbr `v1`, eval_operand_def, lookup_var_def] >>
               gvs[ptr_covers_def, eval_operand_def, lookup_var_def, op_taint_def]) >>
  rpt strip_tac >> fs[op_taint_def]
QED

Theorem actual_index_init_endpoint_ptr_origin_core_mode:
  !retaint.
    abi_decode_index_init sa = (ip,sb) /\ ~s.vs_halted /\
    run_inst_seq (emitted_insts sa sb) s = OK t /\
    ((FLOOKUP s.vs_allocas sa.cs_next_id = NONE /\
        s.vs_alloca_next + 32 < dimword (:256)) \/
     (?p. FLOOKUP s.vs_allocas sa.cs_next_id = SOME (p,32) /\
        p + 32 <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256))) ==>
    ?HG u q p. (!D lower explicit ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\
        (ctx_has_dalloca ctx' ==>
          allocas_below_fmp s /\
          s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
        ~s.vs_halted /\ lower <= s.vs_alloca_next /\
        s.vs_current_bb = sa.cs_current_bb /\
        s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
        gas_origin_ptr_path retaint (D,lower,explicit,ctx',func,PG) (s,G,tn) []
          (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
      ip = Var q /\ eval_operand ip t = SOME (n2w p) /\
      p + 32 < dimword (:256) /\
      (case FLOOKUP s.vs_allocas sa.cs_next_id of
         NONE => p = s.vs_alloca_next | SOME (slot,sz) => p = slot) /\
      mload p t = 0w /\
      ptr_covers HG u q (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx) 32 /\
      (~retaint ==> frag_exec_ptr H cx ctx PG sa sb
        (\g z v. g = G /\ z = tn /\ v = s)
        (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := LENGTH (emitted_insts sa sb) + s.vs_inst_idx)) R) /\
      u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
      u.t_mem = tn.t_mem DIFF {a | p <= a /\ a < p + 32} /\
      (!a. p <= a /\ a < p + 32 ==> a NOTIN u.t_mem) /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
      (~retaint ==> !D lower ctx' func.
        fn_has_code sa sb func /\ allocas_from lower s /\ lower <= s.vs_alloca_next /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s /\
          s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
        s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
        (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
          (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
        !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  gen_tac >> Cases_on `retaint` >> simp_tac bool_ss []
  >~ [`frag_exec_ptr H cx ctx PG sa sb _ _ R`]
  >- MATCH_ACCEPT_TAC (SIMP_RULE bool_ss [] actual_index_init_endpoint_ptr_origin_core) >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  `?b cap. abi_decoder_budget sa.cs_next_id (sa.cs_next_id+1) b cap s` by
    (irule actual_slot_singleton_budget >> first_assum ACCEPT_TAC) >>
  `sa.cs_next_id IN abi_decoder_ids sa.cs_next_id (sa.cs_next_id+1)` by
    simp[abi_decoder_ids_def] >>
  drule_all (Q.SPEC `T` abi_decode_index_init_endpoint_exact_ptr_origin_core_mode) >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [] o SPEC_ALL) >>
  `p + 32 < dimword (:256)` by
    (drule abi_decoder_budget_word_bound >> decide_tac) >>
  `case FLOOKUP s.vs_allocas sa.cs_next_id of
     NONE => p = s.vs_alloca_next | SOME (slot,sz) => p = slot` by
    (map_every (fn pat => qpat_assum pat mp_tac)
      [`abi_decode_index_init sa = (ip,sb)`,
       `run_inst_seq (emitted_insts sa sb) s = OK t`,
       `ip = Var q`, `eval_operand ip t = SOME (n2w p)`,
       `p+32 < dimword (:256)`,
       `FLOOKUP s.vs_allocas sa.cs_next_id = NONE /\ _ \/ _`] >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     drule abi_decode_index_init_trace >> strip_tac >>
     `emit_op ALLOCA [Lit 32w] sa = (ip,allocation_st)` by
       (Cases_on `emit_op ALLOCA [Lit 32w] sa` >>
        gvs[compile_alloc_buffer_def, comp_bind_def, comp_return_def]) >>
     drule emitted_insts_emit_op >> strip_tac >>
     drule emitted_insts_emit_void >> strip_tac >>
     qpat_x_assum `run_inst_seq _ s = OK t` mp_tac >>
     asm_rewrite_tac [emitted_insts_def] >>
     pure_rewrite_tac [GSYM APPEND_ASSOC] >>
     simp[DROP_LENGTH_APPEND, run_inst_seq_def] >>
     simp[Once step_inst_base_def, mk_inst_def, exec_alloca_def,
       eval_operand_def, bind_outputs_def] >>
     gvs[] >>
     qpat_x_assum `Var _ = buf.buf_operand` (SUBST_ALL_TAC o SYM) >>
     simp[step_inst_base_opcode_eqs, exec_write2_def, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     strip_tac >> gvs[eval_operand_def, lookup_var_def, mstore_def,
       write_memory_with_expansion_def, update_var_def, FLOOKUP_UPDATE]) >>
  qexistsl_tac [`HG`,`u`,`q`,`p`] >>
  conj_tac >- (rpt gen_tac >> strip_tac >> first_x_assum irule >> simp[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem finite_init_index_cut_mode:
  !retaint.
    abi_decode_index_init hs = (ip,ls) /\ fn_has_code hs ls func /\
    run_inst_seq (emitted_insts hs ls) (u with vs_inst_idx := LENGTH hs.cs_current_insts) =
      OK (t with vs_inst_idx := LENGTH hs.cs_current_insts) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp u /\
      u.vs_alloca_next + pending_alloca_size func u <= w2n u.vs_initial_fmp) /\
    ~u.vs_halted /\ u.vs_current_bb = hs.cs_current_bb /\
    allocas_from lo u /\ u.vs_allocas = s.vs_allocas /\
    u.vs_alloca_next = s.vs_alloca_next /\ lo <= s.vs_alloca_next /\
    alloca_room ctx func s /\ alloca_inv s /\
    MEM (mk_inst (ls.cs_next_id-2) ALLOCA [Lit 32w]
      [STRING #"%" (toString (ls.cs_next_var-1))]) (fn_insts func) /\
    (!aid e. FLOOKUP s.vs_allocas aid = SOME e ==> FLOOKUP t.vs_allocas aid = SOME e) /\
    FLOOKUP t.vs_allocas (ls.cs_next_id-2) = SOME (slot,32) /\
    eval_operand ip t = SOME (n2w slot) /\ slot+32 < dimword (:256) ==>
    ?J tj q.
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (u with vs_inst_idx := LENGTH hs.cs_current_insts,G,tn) []
        (OK (t with vs_inst_idx := LENGTH ls.cs_current_insts),J,tj)) /\
      ip = Var q /\ ptr_covers J tj q t 32 /\
      tj.t_mem = tn.t_mem DIFF {i | slot <= i /\ i < slot+32} /\
      tj.t_stor = tn.t_stor /\ tj.t_trans = tn.t_trans /\ tj.t_imm = tn.t_imm /\
      (!x. not_fresh_at hs x ==> lookup_var x t = lookup_var x u /\
        FLOOKUP J x = FLOOKUP G x /\ op_taint tj (Var x) = op_taint tn (Var x))
Proof
  gen_tac >>
  strip_tac >> drule abi_decode_index_init_shape >> strip_tac >>
  `ls.cs_next_id - 2 = hs.cs_next_id` by decide_tac >>
  `s.vs_alloca_next < dimword (:256)` by metis_tac[alloca_room_next_lt] >>
  `((FLOOKUP s.vs_allocas hs.cs_next_id = NONE /\
        s.vs_alloca_next + 32 < dimword (:256)) \/
     (?b. FLOOKUP s.vs_allocas hs.cs_next_id = SOME (b,32) /\
        b+32 <= s.vs_alloca_next /\ s.vs_alloca_next < dimword (:256)))` by
    (Cases_on `FLOOKUP s.vs_allocas hs.cs_next_id` >> simp[]
     >- (qpat_assum `MEM (mk_inst _ ALLOCA _ _) _` (mp_then Any mp_tac alloca_room_fresh) >>
         simp[mk_inst_def] >> disch_then (qspecl_then [`s`,`ctx`] mp_tac) >>
         fs[flookup_thm]) >>
     `x = (slot,32)` by metis_tac[optionTheory.SOME_11] >> gvs[] >>
     metis_tac[alloca_site_registered_below]) >>
  qabbrev_tac `u0 = u with vs_inst_idx := LENGTH hs.cs_current_insts` >>
  qabbrev_tac `t0 = t with vs_inst_idx := LENGTH hs.cs_current_insts` >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u0 /\
    u0.vs_alloca_next + pending_alloca_size func u0 <= w2n u0.vs_initial_fmp` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp u /\ _` mp_tac >>
     qpat_assum `Abbrev (u0 = _)`
       (rewrite_tac o single o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[allocas_below_fmp_def, pending_alloca_size_def] >> metis_tac[]) >>
  `~u0.vs_halted /\ u0.vs_allocas = s.vs_allocas /\ u0.vs_alloca_next = s.vs_alloca_next /\
   u0.vs_current_bb = hs.cs_current_bb /\ u0.vs_inst_idx = LENGTH hs.cs_current_insts /\
   allocas_from lo u0 /\ eval_operand ip t0 = SOME (n2w slot)` by
    (fs[Abbr `u0`, Abbr `t0`, allocas_from_def, eval_operand_def, lookup_var_def,
        AllCaseEqs()] >> metis_tac[]) >>
  `?J tj q replayed_slot.
     (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (u0,G,tn) []
        (OK (t0 with vs_inst_idx := LENGTH ls.cs_current_insts),J,tj)) /\
     ip = Var q /\ eval_operand ip t0 = SOME (n2w replayed_slot) /\
     replayed_slot+32 < dimword (:256) /\ ptr_covers J tj q t 32 /\
     tj.t_mem = tn.t_mem DIFF {i | replayed_slot <= i /\ i < replayed_slot+32} /\
     tj.t_stor = tn.t_stor /\ tj.t_trans = tn.t_trans /\ tj.t_imm = tn.t_imm /\
     (!x. not_fresh_at hs x ==> lookup_var x t = lookup_var x u /\
       FLOOKUP J x = FLOOKUP G x /\ op_taint tj (Var x) = op_taint tn (Var x))` by
    (`(FLOOKUP u0.vs_allocas hs.cs_next_id = NONE /\
         u0.vs_alloca_next + 32 < dimword (:256)) \/
       (?p. FLOOKUP u0.vs_allocas hs.cs_next_id = SOME (p,32) /\
         p+32 <= u0.vs_alloca_next /\ u0.vs_alloca_next < dimword (:256))`
       suffices_by
         (disch_tac >> drule_all (Q.SPEC `retaint` actual_index_init_endpoint_ptr_origin_core_mode) >>
          disch_then (qspecl_then [`tn`,`retaint`,`cx`,`ctx`,`R`,`PG`,`H`,`G`]
            (qx_choosel_then [`HG`,`z`,`v`,`p`] strip_assume_tac)) >>
          qexistsl [`HG`,`z`,`v`,`p`] >>
          fs[Abbr `u0`, Abbr `t0`, lookup_var_def] >>
          rpt conj_tac >> rpt gen_tac >> first_x_assum irule >> simp[]) >>
     simp[] >> metis_tac[]) >>
  `replayed_slot < dimword (:256) /\ slot < dimword (:256)` by decide_tac >>
  `replayed_slot = slot` by gvs[n2w_11, LESS_MOD] >>
  qexistsl [`J`,`tj`,`q`] >>
  fs[Abbr `u0`, Abbr `t0`, lookup_var_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem step_origin_ptr_path_mode:
  !retaint.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> GAS /\
    inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
    (ctx_has_dalloca ctx ==>
      dalloca_no_wrap i s /\
      (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
    ptr_safe_step retaint D lo 0 ctx func PG G tn i s /\
    step_inst 0 ctx i s = OK u /\
    ghost_step retaint 0 ctx PG G tn i s = (G', tn') ==>
    gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG) (s, G, tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx), G', tn')
Proof
  gen_tac >> strip_tac >>
  `mem_safe_step 0 ctx i s` by fs[mem_safe_step_non_invoke] >>
  irule step_origin_ptr_path_mem_safe_mode >> simp[] >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem prefix_trace_origin_ptr_indexed_mode:
  !retaint.
    !xs k bb u g q.
      isPREFIX xs (DROP k bb.bb_instructions) /\
      lookup_block (u 0).vs_current_bb func.fn_blocks = SOME bb /\
      ~(u 0).vs_halted /\
      EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
                 i.inst_opcode <> GAS) xs /\
      run_inst_seq_mem_ok xs ((u 0) with vs_inst_idx := k) /\
      (!j. j < LENGTH xs ==>
        (ctx_has_dalloca ctx ==>
         dalloca_no_wrap (EL j xs) (u j) /\
         (LENGTH (u j).vs_call_ctx.cc_calldata < 2 ** 64 ==>
          dalloca_size_bound (EL j xs) (u j))) /\
        step_inst 0 ctx (EL j xs) ((u j) with vs_inst_idx := k + j) =
          OK ((u (SUC j)) with vs_inst_idx := k + j) /\
        ptr_safe_step retaint D lo 0 ctx func PG (g j) (q j) (EL j xs)
          ((u j) with vs_inst_idx := k + j) /\
        ghost_step retaint 0 ctx PG (g j) (q j) (EL j xs)
          ((u j) with vs_inst_idx := k + j) = (g (SUC j), q (SUC j))) ==>
      gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
        ((u 0) with vs_inst_idx := k, g 0, q 0) []
        (OK ((u (LENGTH xs)) with vs_inst_idx := k + LENGTH xs),
         g (LENGTH xs), q (LENGTH xs))
Proof
  gen_tac >> Induct
  >- (rpt strip_tac >> simp[] >>
      irule (cj 1 gas_origin_ptr_path_rules) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j. j < LENGTH _ ==> _`
    (qspec_then `0` (strip_assume_tac o SRULE [])) >>
  fs[EVERY_DEF] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) xs` by fs[EVERY_MEM] >>
  `step_inst_base h ((u 0) with vs_inst_idx := k) =
     OK ((u 1) with vs_inst_idx := k)` by gvs[step_inst_non_invoke] >>
  `inst_mem_below_frontier h ((u 0) with vs_inst_idx := k) /\
   inst_dload_in_section h ((u 0) with vs_inst_idx := k) /\
   run_inst_seq_mem_ok xs ((u 1) with vs_inst_idx := SUC k)` by
    (qpat_x_assum `run_inst_seq_mem_ok (_::_) _` mp_tac >>
     simp[run_inst_seq_mem_ok_def]) >>
  `get_instruction bb k = SOME h /\ isPREFIX xs (DROP (SUC k) bb.bb_instructions)` by
    (Cases_on `DROP k bb.bb_instructions` >> gvs[] >>
     `k < LENGTH bb.bb_instructions` by
       (spose_not_then assume_tac >> gvs[DROP_LENGTH_TOO_LONG]) >>
     `DROP (SUC k) bb.bb_instructions = t` by
       (qspecl_then [`1`,`k`,`bb.bb_instructions`] mp_tac DROP_DROP >>
        simp[ADD1]) >>
     gvs[get_instruction_def] >>
     qspecl_then [`0`,`k`,`bb.bb_instructions`] mp_tac EL_DROP >> gvs[]) >>
  `(u 1).vs_current_bb = (u 0).vs_current_bb /\ ~(u 1).vs_halted` by
    (drule_all step_preserves_control_flow >>
     drule_all step_preserves_halted >> simp[]) >>
  qpat_x_assum `!k bb u g q. _`
    (qspecl_then [`SUC k`, `bb`, `u o SUC`, `g o SUC`, `q o SUC`] mp_tac) >>
  impl_tac
  >- (simp[] >> rpt strip_tac
      >~ [`run_inst_seq_mem_ok`]
      >- (drule run_inst_seq_mem_ok_inst_idx >>
          disch_then (qspecl_then [`u 1`, `SUC k`] (SUBST1_TAC o SYM)) >>
          first_assum ACCEPT_TAC) >>
      qpat_x_assum `!j. j < _ ==> _` (qspec_then `SUC j` mp_tac) >>
      simp[ADD_CLAUSES]) >>
  simp[ADD_CLAUSES] >> strip_tac >>
  `(ctx_has_dalloca ctx ==>
     dalloca_no_wrap h ((u 0) with vs_inst_idx := k) /\
     (LENGTH (u 0).vs_call_ctx.cc_calldata < 2 ** 64 ==>
      dalloca_size_bound h ((u 0) with vs_inst_idx := k)))` by
    (qpat_x_assum `ctx_has_dalloca ctx ==> dalloca_no_wrap h (u 0) /\ _` mp_tac >>
     simp[dalloca_no_wrap_def, dalloca_size_bound_def,
          instIdxIndepTheory.eval_op_inst_idx]) >>
  `gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
     ((u 0) with vs_inst_idx := k, g 0, q 0) []
     (OK ((u 1) with vs_inst_idx := SUC k), g 1, q 1)` by
    (qspecl_then [`(u 0) with vs_inst_idx := k`, `h`, `g 0`, `q 0`,
                  `(u 1) with vs_inst_idx := k`, `g 1`, `q 1`] mp_tac
       (Q.GENL [`s`, `i`, `G`, `tn`, `u`, `G'`, `tn'`] (Q.SPEC `retaint` step_origin_ptr_path_mode)) >>
     simp[]) >>
  qpat_x_assum `gas_origin_ptr_path retaint _ ((u 0) with vs_inst_idx := k, g 0, q 0) [] _`
    (mp_tac o MATCH_MP gas_origin_ptr_path_append) >>
  disch_then (qspecl_then [`(u 1) with vs_inst_idx := SUC k`, `g 1`, `q 1`,
    `[]`, `OK ((u (SUC (LENGTH xs))) with vs_inst_idx := SUC (k + LENGTH xs))`,
    `g (SUC (LENGTH xs))`, `q (SUC (LENGTH xs))`] mp_tac) >>
  simp[]
QED

Theorem prefix_trace_origin_ptr_path_mode:
  !retaint.
    !xs bb s G tn u g q.
      ~s.vs_halted /\ lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
      isPREFIX xs (DROP s.vs_inst_idx bb.bb_instructions) /\
      u 0 = s /\ g 0 = G /\ q 0 = tn /\
      EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
                 i.inst_opcode <> GAS) xs /\
      run_inst_seq_mem_ok xs s /\
      (!j. j < LENGTH xs ==>
        (ctx_has_dalloca ctx ==>
         dalloca_no_wrap (EL j xs) (u j) /\
         (LENGTH (u j).vs_call_ctx.cc_calldata < 2 ** 64 ==>
          dalloca_size_bound (EL j xs) (u j))) /\
        step_inst 0 ctx (EL j xs) ((u j) with vs_inst_idx := s.vs_inst_idx + j) =
          OK ((u (SUC j)) with vs_inst_idx := s.vs_inst_idx + j) /\
        ptr_safe_step retaint D lo 0 ctx func PG (g j) (q j) (EL j xs)
          ((u j) with vs_inst_idx := s.vs_inst_idx + j) /\
        ghost_step retaint 0 ctx PG (g j) (q j) (EL j xs)
          ((u j) with vs_inst_idx := s.vs_inst_idx + j) = (g (SUC j), q (SUC j))) ==>
      gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG) (s, G, tn) []
        (OK ((u (LENGTH xs)) with vs_inst_idx := s.vs_inst_idx + LENGTH xs),
         g (LENGTH xs), q (LENGTH xs))
Proof
  rpt strip_tac >>
  `s with vs_inst_idx := s.vs_inst_idx = s` by
    simp[venom_state_component_equality] >>
  qspecl_then [`xs`, `s.vs_inst_idx`, `bb`, `u`, `g`, `q`] mp_tac
    (Q.SPEC `retaint` prefix_trace_origin_ptr_indexed_mode) >>
  gvs[]
QED

Theorem dispatched_decoder_joint_step_mode:
  !retaint.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    step_inst fuel ctx inst s = OK t /\
    ~is_terminator inst.inst_opcode /\ ~t.vs_halted /\
    gas_events_step fuel ctx fn.fn_name inst s = [] /\
    gas_count_step fuel ctx inst s = 0 /\
    mem_safe_step fuel ctx inst s /\
    (!D. ptr_safe_step retaint D lo fuel ctx fn PG G tn inst s) /\
    (G',tn') = ghost_step retaint fuel ctx PG G tn inst s ==>
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK (t with vs_inst_idx := SUC s.vs_inst_idx),G',tn')
Proof
  rpt strip_tac >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,fn,PG)
     (s,G,tn) [] (OK (t with vs_inst_idx := SUC s.vs_inst_idx),G',tn')` by
    (simp[gas_origin_ptr_edge_def, gas_origin_edge_def, gas_path_ptr_edge_def] >>
     conj_tac >> qexists_tac `fuel` >> simp[]) >>
  `~(t with vs_inst_idx := SUC s.vs_inst_idx).vs_halted` by simp[] >>
  metis_tac[gas_origin_ptr_path_rules, APPEND]
QED

Theorem straight_line_checked_step_origin_mode:
  !retaint.
    ~s.vs_halted /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\ ~is_terminator i.inst_opcode /\
    inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
    (ctx_has_dalloca ctx ==>
      dalloca_no_wrap i s /\
      (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
    ptr_safe_step retaint D lo 0 ctx fn PG G tn i s /\ step_inst_base i s = OK u ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
       step_prov PG G i u, mode_step_taint retaint i s u tn)
Proof
  gen_tac >> strip_tac >> irule straight_line_step_origin_mode >>
  imp_res_tac ptr_safe_step_inst_ok >> simp[] >> metis_tac[]
QED

Theorem checks_forward_step_mode:
  !retaint.
    ~s.vs_halted /\ ~u.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\ i.inst_opcode <> DALLOCA /\ ~is_terminator i.inst_opcode /\
    inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
    step_inst_base i s = OK u /\
    (!D. ptr_inst_ok D lo 0 ctx fn G tn i s) ==>
    gas_path_mem ctx fn s 0 (OK (u with vs_inst_idx := SUC s.vs_inst_idx)) /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx), step_prov PG G i u,
       mode_step_taint retaint i s u tn))
Proof
  gen_tac >> strip_tac >>
  `gas_path_mem_edge ctx fn s 0 (OK (u with vs_inst_idx := SUC s.vs_inst_idx))` by
    (irule for_range_straight_line_mem_edge >> simp[] >>
     qexists_tac `bb` >> simp[] >> metis_tac[dalloca_no_wrap_non_dalloca]) >>
  conj_tac
  >- (drule (cj 2 gas_path_mem_rules) >>
      disch_then (qspec_then `0` mp_tac) >> simp[cj 1 gas_path_mem_rules]) >>
  rpt gen_tac >>
  irule straight_line_step_origin_mode >>
  simp[dalloca_no_wrap_non_dalloca] >> metis_tac[]
QED

Theorem prefix_register_address_emit_origin_mode:
  !retaint.
    emit_op opc ops st = (out,middle) /\ fn_has_code st middle fn /\
    ~s.vs_halted /\
    s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts /\
    opc <> INVOKE /\ ~is_terminator opc /\ opc <> GAS /\ opc <> DALLOCA /\
    inst_mem_below_frontier
      (mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]) s /\
    inst_dload_in_section
      (mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]) s /\
    ptr_safe_step retaint D lo 0 ctx fn PG G tn
      (mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]) s /\
    run_inst_seq
      [mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]] s =
      OK t /\
    ghost_step retaint 0 ctx PG G tn
      (mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]) s =
      (H, qt) ==>
    gas_origin_ptr_path retaint (D, lo, explicit, ctx, fn, PG) (s, G, tn) []
      (OK (t with vs_inst_idx := LENGTH middle.cs_current_insts), H, qt)
Proof
  gen_tac >> strip_tac >> drule prefix_register_address_emit_shape >> strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        isPREFIX middle.cs_current_insts bb.bb_instructions` by
    (fs[fn_has_code_def] >> metis_tac[]) >>
  `get_instruction bb s.vs_inst_idx =
      SOME (mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)])` by
    (gvs[IS_PREFIX_APPEND] >> simp[get_instruction_def, EL_APPEND_EQN]) >>
  `step_inst 0 ctx
     (mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]) s =
     OK t` by
    (qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
     simp[run_inst_seq_def, step_inst_non_invoke, mk_inst_def] >>
     CASE_TAC >> simp[run_inst_seq_def]) >>
  `LENGTH middle.cs_current_insts = SUC s.vs_inst_idx` by simp[ADD1] >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`func` |-> `fn`,
    `i` |-> `mk_inst st.cs_next_id opc ops [STRING #"%" (toString st.cs_next_var)]`,
    `u` |-> `t`, `G'` |-> `H`, `tn'` |-> `qt`] (Q.SPEC `retaint` step_origin_ptr_path_mode)) >>
  simp[mk_inst_def, dalloca_no_wrap_non_dalloca]
QED

Theorem runtime_code_alloc_origin_mode:
  !retaint.
    compile_alloc_buffer nb sb = (buf,mid) /\ fn_has_code sb mid func /\
    allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
    s.vs_current_bb = sb.cs_current_bb /\
    s.vs_inst_idx = LENGTH sb.cs_current_insts /\ buf.buf_operand = Var root /\
    step_inst_base (mk_inst sb.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s = OK u /\
    u.vs_requests = s.vs_requests ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
       step_prov PG G (mk_inst sb.cs_next_id ALLOCA [Lit (n2w nb)] [root]) u,
       mode_step_taint retaint (mk_inst sb.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s u tn)
Proof
  gen_tac >> strip_tac >> drule unwrap_alloc_generated_code >> strip_tac >> fs[] >>
  drule unwrap_alloc_current_block >> strip_tac >>
  `ptr_inst_ok D lo 0 ctx func G tn
    (mk_inst sb.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s` by
    (irule unwrap_alloc_ptr_check >> metis_tac[]) >>
  mp_tac (Q.INST [`sa` |-> `sb`, `sb` |-> `mid`, `t` |-> `u`,
    `lower` |-> `lo`, `i` |-> `mk_inst sb.cs_next_id ALLOCA [Lit (n2w nb)] [root]`]
    (Q.SPEC `retaint` navigation_instruction_origin_mode)) >>
  simp[mk_inst_def, is_terminator_def, memSafeRunTheory.inst_dload_in_section_def,
    inst_mem_below_frontier_def, contextCodegenRelTheory.source_memory_read_ranges_def,
    source_memory_write_ranges_def]
QED

Theorem registration_alloc_buffer_origin_mode:
  !retaint.
    emit_op ALLOCA [Lit (n2w n)] sa = (Var q,sb) /\
    run_inst_seq (emitted_insts sa sb) s = OK t /\
    fn_has_code sa sb fn /\ allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),
       step_prov PG G (mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)] [q]) t,
       mode_step_taint retaint (mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)] [q]) s t tn)
Proof
  gen_tac >> strip_tac >> drule emitHelperPropsTheory.emitted_insts_emit_op >> strip_tac >>
  `q = STRING #"%" (toString sa.cs_next_var)` by fs[] >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  qabbrev_tac `ins = mk_inst sa.cs_next_id ALLOCA [Lit (n2w n)] [q]` >>
  `step_inst_base ins s = OK t` by gvs[run_inst_seq_def, Abbr `ins`, AllCaseEqs()] >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME ins` by
    (drule_all fn_has_code_same_block >> strip_tac >>
     qexists_tac `bb` >> simp[] >>
     first_x_assum (qspec_then `0` mp_tac) >> simp[Abbr `ins`]) >>
  `ptr_inst_ok D lo 0 ctx fn G tn ins s` by
    (irule ptr_inst_ok_lower_bound_transport >>
     simp[] >> qexists_tac `0` >> simp[Abbr `ins`, fragExecPtrTheory.ptr_inst_ok_alloca]) >>
  `inst_mem_below_frontier ins s /\ inst_dload_in_section ins s` by
    simp[Abbr `ins`, inst_mem_below_frontier_def, inst_dload_in_section_def,
      contextCodegenRelTheory.source_memory_read_ranges_def, codegenRelTheory.source_memory_write_ranges_def, mk_inst_def] >>
  `ins.inst_opcode <> INVOKE /\ ins.inst_opcode <> GAS /\
    ~is_terminator ins.inst_opcode` by simp[Abbr `ins`, mk_inst_def, is_terminator_def] >>
  `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
  qpat_x_assum `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx`
    (fn th => pure_rewrite_tac [th]) >>
  irule straight_line_step_origin_mode >>
  simp[Abbr `ins`] >> metis_tac[]
QED

Theorem create_checked_step_path_mode:
  !retaint.
    ~s.vs_halted /\ lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\ ~is_terminator i.inst_opcode /\
    ptr_inst_ok D lo 0 ctx func G tn i s /\ mem_safe_step 0 ctx i s /\
    step_inst_base i s = OK u ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
       step_prov PG G i u,mode_step_taint retaint i s u tn)
Proof
  gen_tac >> strip_tac >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
     (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
      step_prov PG G i u,mode_step_taint retaint i s u tn)` by
    (mp_tac straight_line_origin_ptr_edge_mem_safe >> simp[]) >>
  drule (cj 2 fragGasOriginPtrTheory.gas_origin_ptr_path_rules) >>
  disch_then (qspec_then `[]` mp_tac) >> simp[] >> disch_then irule >>
  irule (cj 1 fragGasOriginPtrTheory.gas_origin_ptr_path_rules) >> simp[] >>
  `step_inst 0 ctx i s = OK u` by simp[step_inst_non_invoke] >>
  metis_tac[venomInstProofsTheory.step_preserves_halted]
QED

Theorem array_length_emit_joint_mode:
  !retaint.
    emit_op opc [bop] sa = (p,sb) /\
    fn_has_code sa sb func /\
    opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!out. step_inst_base (mk_inst sa.cs_next_id opc [bop] [out]) s =
           OK (update_var out w s)) /\
    (!out. ptr_inst_ok D lo 0 ctx func G tn
           (mk_inst sa.cs_next_id opc [bop] [out]) s) /\
    (!out. inst_mem_below_frontier (mk_inst sa.cs_next_id opc [bop] [out]) s /\
           inst_dload_in_section (mk_inst sa.cs_next_id opc [bop] [out]) s) ==>
    ?out t G' tn'.
      p = Var out /\
      t = (update_var out w s with vs_inst_idx := LENGTH sb.cs_current_insts) /\
      G' = step_prov PG G (mk_inst sa.cs_next_id opc [bop] [out])
             (update_var out w s) /\
      tn' = mode_step_taint retaint (mk_inst sa.cs_next_id opc [bop] [out]) s
              (update_var out w s) tn /\
      gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G',tn') /\
      eval_operand p t = SOME w /\
      ((t with vs_inst_idx := s.vs_inst_idx) with vs_vars := s.vs_vars) = s /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  gen_tac >> strip_tac >> drule_all typed_copy_origin_ptr_emit_op_path >>
  disch_then (qspecl_then [`retaint`, `0`, `0`, `explicit`, `PG`] strip_assume_tac) >>
  qexistsl_tac [`out`, `t`, `G'`, `tn'`] >>
  gvs[typedMemoryCopyTheory.typed_copy_state_frame_def, update_var_def,
      venom_state_component_equality]
QED

Theorem array_length_emit_concrete_mode:
  !retaint.
    emit_op opc args sa = (Var out,sb) /\ fn_has_code sa sb func /\
    opc <> INVOKE /\ opc <> GAS /\ opc <> DALLOCA /\ ~is_terminator opc /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    step_inst_base (mk_inst sa.cs_next_id opc args [out]) s =
      OK (update_var out w s) /\
    access_ok lo G func (mk_inst sa.cs_next_id opc args [out]) s /\
    taint_ok func tn (mk_inst sa.cs_next_id opc args [out]) s /\
    allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    inst_mem_below_frontier (mk_inst sa.cs_next_id opc args [out]) s /\
    inst_dload_in_section (mk_inst sa.cs_next_id opc args [out]) s ==>
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (OK (update_var out w s with vs_inst_idx := LENGTH sb.cs_current_insts),
       step_prov PG G (mk_inst sa.cs_next_id opc args [out]) (update_var out w s),
       mode_step_taint retaint (mk_inst sa.cs_next_id opc args [out]) s (update_var out w s) tn)
Proof
  gen_tac >> strip_tac >>
  `ptr_inst_ok D lo 0 ctx func G tn
    (mk_inst sa.cs_next_id opc args [out]) s` by
    (simp[ptr_inst_ok_def, mk_inst_def] >>
     simp[GSYM mk_inst_def, step_inst_non_invoke] >>
     rpt strip_tac >> gvs[update_var_def]) >>
  drule emitted_insts_emit_op >> strip_tac >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    gvs[emit_op_def, comp_bind_def, fresh_var_def, fresh_id_def,
        comp_ignore_bind_def, comp_return_def, emit_def] >>
  mp_tac (Q.INST [`i` |-> `mk_inst sa.cs_next_id opc args [out]`,
    `t` |-> `update_var out w s`, `lower` |-> `lo`]
    (Q.SPEC `retaint` navigation_instruction_origin_mode)) >>
  gvs[mk_inst_def, ADD1]
QED

Theorem unwrap_single_slot_origin_execution_mode[local]:
  !retaint.
    (load = SLOAD \/ load = TLOAD) /\
    same_blocks sa sb /\ isPREFIX sa.cs_current_insts sb.cs_current_insts /\
    fn_has_code sa sb func /\
    emitted_insts sa sb =
      [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []] /\
    eval_operand src s = SOME key /\ op_taint tn src = {} /\ root <> out /\
    ptr_covers G tn root s 32 /\ lookup_var root s = SOME addr /\
    allocas_from lo s /\ w2n addr + 32 <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    ?Gf tnf t.
      gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
      t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      t = (mstore (w2n addr) (slot_copy_word load s key)
        (update_var out (slot_copy_word load s key) s)
          with vs_inst_idx := LENGTH sb.cs_current_insts) /\
      tnf.t_mem =
        (tn.t_mem DIFF {j | w2n addr <= j /\ j < w2n addr+32}) UNION
          {w2n addr+k | k IN key_taint
            (if load=SLOAD then tn.t_stor else tn.t_trans) key} /\
      tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
      (!x. x <> out ==> FLOOKUP Gf x = FLOOKUP G x /\
         op_taint tnf (Var x) = op_taint tn (Var x)) /\
      (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t)
Proof
  gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all exprPtrUnwrapSingleSegmentTheory.copy_single_slot_segment >>
  disch_then (qspecl_then [`id`, `func`, `PG`, `D`] strip_assume_tac) >>
  `sb.cs_current_bb = sa.cs_current_bb /\
   sb.cs_current_insts = sa.cs_current_insts ++
    [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []]` by
    gvs[same_blocks_def, emitted_insts_def, IS_PREFIX_APPEND, DROP_LENGTH_APPEND] >>
  `run_inst_seq_mem_ok
    [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []] s` by
    (qpat_x_assum `load = SLOAD \/ load = TLOAD` strip_assume_tac >>
     simp[run_inst_seq_mem_ok_def, mk_inst_def,
      unitTransformDefsTheory.inst_mem_below_frontier_def,
      memSafeRunTheory.inst_dload_in_section_def,
      contextCodegenRelTheory.source_memory_read_ranges_def,
      codegenRelTheory.source_memory_write_ranges_def,
      step_inst_base_opcode_eqs, exec_read1_def, exec_write2_def,
      codegenRelTheory.fixed_source_write_range_def,
      eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     fs[lookup_var_def]) >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
      ~is_terminator i.inst_opcode)
    [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []]` by
    (qpat_x_assum `load = SLOAD \/ load = TLOAD` strip_assume_tac >>
     simp[mk_inst_def, is_terminator_def]) >>
  `ctx_has_dalloca ctx ==> !pre i post u.
    [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []] =
      pre ++ i::post /\ run_inst_seq pre s = OK u ==> dalloca_no_wrap i u /\
        (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u)` by
    (strip_tac >> rpt gen_tac >> strip_tac >>
     `MEM i [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []]` by
       (qpat_assum `_ = pre ++ i::post` (fn th => pure_once_rewrite_tac[th]) >>
        simp[listTheory.MEM_APPEND]) >>
     `i.inst_opcode <> DALLOCA` suffices_by simp[] >>
     qpat_x_assum `MEM i _` mp_tac >> simp[] >> strip_tac >>
     qpat_x_assum `load = SLOAD \/ load = TLOAD` strip_assume_tac >>
     gvs[mk_inst_def]) >>
  `EVERY (\i. i.inst_opcode <> ALLOCA)
    [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []]` by
    (Cases_on `load = SLOAD` >> gvs[mk_inst_def]) >>
  `inst_seq_ptr retaint D lo ctx func PG G tn
    [mk_inst id load [src] [out]; mk_inst (id+1) MSTORE [Var root;Var out] []]
    s Gf tnf` by
    (drule inst_seq_ptr_non_alloca >>
     disch_then (qspecl_then [`retaint`, `lo`, `func`, `ctx`, `PG`, `D`,
                             `s`, `G`, `tn`, `Gf`, `tnf`] mp_tac) >> simp[]) >>
  qpat_x_assum `inst_seq_ptr F _ _ _ _ _ _ _ _ _ _ _` kall_tac >>
  drule_all bodyFullUnwrapRunTheory.emitted_origin_ptr_path >>
  disch_then (qspec_then `explicit` assume_tac) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t` by
    (strip_tac >>
     drule (REWRITE_RULE [GSYM AND_IMP_INTRO] inst_seq_ptr_ghost_sites_placed) >>
     simp[] >> Cases_on `load = SLOAD` >> gvs[mk_inst_def, is_terminator_def]) >>
  qexistsl [`Gf`, `tnf`, `t with vs_inst_idx := LENGTH sb.cs_current_insts`] >>
  asm_rewrite_tac[] >> gvs[mstore_def, write_memory_with_expansion_def, update_var_def]
QED

Theorem alloca_retaint_operand_frame[local]:
  op_taint (alloca_retaint mode inst state tghost) operand = op_taint tghost operand
Proof
  rw[alloca_retaint_def] >>
  Cases_on `FLOOKUP state.vs_allocas inst.inst_id` >> simp[] >>
  Cases_on `operand` >> simp[op_taint_def]
QED

Theorem unwrap_ensure_slot_origin_single_mode:
  !retaint.
    (loc = LocStorage \/ loc = LocTransient) /\
    compile_ensure_in_memory src loc nb 1 ctor imm sa = (op,sb) /\
    fn_has_code sa sb func /\ stmt_state_rel H ctx func cenv cx es s /\
    nb < dimword (:256) /\ 32 <= nb /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!x. src = Var x ==> not_fresh_at sa x) /\
    eval_operand src s = SOME p /\ op_taint tn src = {} ==>
    ?root d a G0 tn0 Gf tnf t sm buf u.
      fn_has_code sa sm func /\ fn_has_code sm sb func /\
      u = update_var root d (buffer_allocation_fields s sa.cs_next_id nb) /\
      step_inst_base (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s = OK u /\
      a = u with vs_inst_idx := SUC s.vs_inst_idx /\
      G0 = step_prov PG G (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) u /\
      tn0 = mode_step_taint retaint (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s u tn /\
      op = Var root /\ d = n2w (buffer_allocation_base s sa.cs_next_id) /\
      compile_alloc_buffer nb sa = (buf,sm) /\ buf.buf_operand = Var root /\
      gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK a,G0,tn0) /\
      gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (a,G0,tn0) [] (OK t,Gf,tnf) /\
      t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      t = (mstore (w2n d) (slot_copy_word (if loc=LocStorage then SLOAD else TLOAD) a p)
        (update_var (STRING #"%" (toString sm.cs_next_var))
          (slot_copy_word (if loc=LocStorage then SLOAD else TLOAD) a p) a)
            with vs_inst_idx := LENGTH sb.cs_current_insts) /\
      tnf.t_mem = (tn0.t_mem DIFF {j | w2n d <= j /\ j < w2n d+32}) UNION
        {w2n d+k | k IN key_taint (if loc=LocStorage then tn0.t_stor else tn0.t_trans) p} /\
      tnf.t_stor = tn0.t_stor /\ tnf.t_trans = tn0.t_trans /\ tnf.t_imm = tn0.t_imm /\
      (!x. x <> STRING #"%" (toString sm.cs_next_var) ==>
         FLOOKUP Gf x = FLOOKUP G0 x /\ op_taint tnf (Var x) = op_taint tn0 (Var x)) /\
      (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t)
Proof
  gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  drule_all ensure_slot_memory_single_code >> strip_tac >>
  `32*1 <= nb /\ 1 < 2**256` by simp[] >>
  drule_all unwrap_alloc_loop_entry >>
  disch_then (qspecl_then [`PG`, `G`, `D`] strip_assume_tac) >>
  drule_all (Q.SPEC `retaint` unwrap_alloc_origin_path_mode) >>
  disch_then (qspecl_then [`tn`, `retaint`, `explicit`, `PG`, `G`, `D`]
    (qx_choosel_then [`out`, `u1`] strip_assume_tac)) >>
  `out = root` by fs[] >> qpat_x_assum `out = root` SUBST_ALL_TAC >>
  `u1 = u` by fs[] >> qpat_x_assum `u1 = u` SUBST_ALL_TAC >>
  `allocas_from lo a` by
    (simp[Once (GSYM exprPtrUnwrapFramesTheory.copy_allocas_inst_idx)] >>
     qpat_x_assum `allocas_from lo s` mp_tac >>
     qpat_x_assum `lo <= s.vs_alloca_next` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     simp[bufferAllocationExecutionTheory.buffer_allocation_fields_def] >>
     Cases_on `FLOOKUP s.vs_allocas sa.cs_next_id` >>
     simp[allocas_from_def, FLOOKUP_UPDATE] >> rpt strip_tac >>
     Cases_on `aid = sa.cs_next_id` >> gvs[allocas_from_def] >> metis_tac[]) >>
  `w2n d + 32 <= a.vs_alloca_next` by
    (`alloca_next_valid s` by fs[stmt_state_rel_def, venomMemDefsTheory.alloca_inv_def] >>
     qpat_x_assum `a = _` SUBST1_TAC >> qpat_x_assum `u = _` SUBST1_TAC >>
     qpat_x_assum `d = _` SUBST1_TAC >>
     simp[update_var_def, bufferAllocationExecutionTheory.buffer_allocation_fields_def,
       bufferAllocationExecutionTheory.buffer_allocation_base_def] >>
     Cases_on `FLOOKUP s.vs_allocas sa.cs_next_id`
     >- (simp[] >> irule LESS_EQ_TRANS >> qexists `s.vs_alloca_next + 32` >> simp[MOD_LESS_EQ]) >>
     rename1 `FLOOKUP s.vs_allocas sa.cs_next_id = SOME site` >> PairCases_on `site` >>
     drule_all allocationPtrTheory.stmt_state_rel_alloca_site_bound >> strip_tac >>
     fs[venomMemDefsTheory.alloca_next_valid_def] >>
     first_x_assum drule >> simp[] >> decide_tac) >>
  drule_all ensure_slot_memory_split >> disch_then (strip_assume_tac o SRULE []) >>
  drule storage_copy_word_layout >> strip_tac >>
  `same_blocks sm sb /\ isPREFIX sm.cs_current_insts sb.cs_current_insts` by gvs[] >>
  `root <> STRING #"%" (toString sm.cs_next_var)` by
    (qpat_x_assum `slot_copy_external sm (Var root)` mp_tac >>
     simp[slot_copy_external_def, slot_copy_var_def] >>
     disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  qabbrev_tac `qt = mode_step_taint retaint
    (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s u tn` >>
  `!op. op_taint qt op = op_taint tn0 op` by
    simp[Abbr `qt`, mode_step_taint_def, alloca_retaint_operand_frame] >>
  `op_taint qt src = {} /\ ptr_covers G0 qt root a 32` by
    (conj_tac >- fs[] >> irule ptr_covers_frame >>
     qexistsl_tac [`G0`, `a`, `tn0`] >> fs[]) >>
  `~a.vs_halted` by simp[update_var_def,
    bufferAllocationExecutionTheory.buffer_allocation_fields_def] >>
  Q.SUBGOAL_THEN
    `(if loc=LocStorage then SLOAD else TLOAD) = SLOAD \/
     (if loc=LocStorage then SLOAD else TLOAD) = TLOAD` assume_tac
  >- (Cases_on `loc=LocStorage` >> simp[]) >>
  `emitted_insts sm sb =
    [mk_inst sm.cs_next_id (if loc=LocStorage then SLOAD else TLOAD) [src]
       [STRING #"%" (toString sm.cs_next_var)];
     mk_inst (sm.cs_next_id+1) MSTORE
       [Var root; Var (STRING #"%" (toString sm.cs_next_var))] []]` by fs[] >>
  `?Gf tnf t.
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (a,G0,qt) [] (OK t,Gf,tnf) /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t = (mstore (w2n d) (slot_copy_word (if loc=LocStorage then SLOAD else TLOAD) a p)
      (update_var (STRING #"%" (toString sm.cs_next_var))
        (slot_copy_word (if loc=LocStorage then SLOAD else TLOAD) a p) a)
          with vs_inst_idx := LENGTH sb.cs_current_insts) /\
    tnf.t_mem = (qt.t_mem DIFF {j | w2n d <= j /\ j < w2n d+32}) UNION
      {w2n d+k | k IN key_taint (if loc=LocStorage then qt.t_stor else qt.t_trans) p} /\
    tnf.t_stor = qt.t_stor /\ tnf.t_trans = qt.t_trans /\ tnf.t_imm = qt.t_imm /\
    (!x. x <> STRING #"%" (toString sm.cs_next_var) ==>
       FLOOKUP Gf x = FLOOKUP G0 x /\ op_taint tnf (Var x) = op_taint qt (Var x)) /\
    (ghost_sites_placed ctx G0 a ==> ghost_sites_placed ctx Gf t)` by
    (mp_tac (Q.INST [`tn` |-> `qt`, `s` |-> `a`, `sa` |-> `sm`,
       `load` |-> `if loc=LocStorage then SLOAD else TLOAD`, `key` |-> `p`,
       `addr` |-> `d`, `G` |-> `G0`, `id` |-> `sm.cs_next_id`,
       `out` |-> `STRING #"%" (toString sm.cs_next_var)`]
      (Q.SPEC `retaint` unwrap_single_slot_origin_execution_mode)) >>
     Cases_on `loc = LocStorage` >> simp[]) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G0 a` by
    (strip_tac >>
     `alloca_inv s` by fs[stmt_state_rel_def] >>
     drule_then (qspecl_then [`ctx`, `G`, `PG`, `SUC s.vs_inst_idx`] mp_tac)
       (Q.GENL [`ctx`, `G`, `PG`, `j`] ghost_sites_placed_alloca) >>
     simp[]) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t` by metis_tac[] >>
  qexistsl [`root`, `d`, `a`, `G0`, `qt`, `Gf`, `tnf`, `t`, `sm`, `buf`, `u`] >>
  Cases_on `loc=LocStorage` >> gvs[Abbr `qt`]
QED

Theorem convert_widen_copy_origin_ptr_path_mode:
  !retaint.
    compile_bytestring_widen_copy d (Var src) k sm = (op,sb) /\
    0 < k /\ k <= d /\ d < dimword(:256) /\
    fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
    stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sm /\
    alloca_history func s /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
    not_fresh_at sm src /\ lookup_var src s = SOME a /\
    ptr_covers G tn src s k /\ w2n a+k <= s.vs_alloca_next /\
    ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
    s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
    ?u q Gf tnf dst dw z Ga tna sc buf r.
      op = Var dst /\ q = u with vs_inst_idx := LENGTH sb.cs_current_insts /\
      run_inst_seq (emitted_insts sm sb) s = OK u /\
      (!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK q,Gf,tnf)) /\
      q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func q /\ s.vs_alloca_next <= q.vs_alloca_next /\
      allocas_from lo q /\ lookup_var dst q = SOME dw /\
      FLOOKUP q.vs_allocas sm.cs_next_id = SOME (w2n dw,d) /\
      w2n dw+d < dimword(:256) /\ w2n dw+d <= q.vs_alloca_next /\
      ptr_covers Gf tnf dst q d /\
      q.vs_memory = (mcopy (w2n dw) (w2n a) k s).vs_memory /\
      q.vs_accounts = s.vs_accounts /\ q.vs_transient = s.vs_transient /\
      q.vs_call_ctx = s.vs_call_ctx /\ q.vs_requests = s.vs_requests /\
      q.vs_immutables = s.vs_immutables /\
      tnf.t_stor = tn.t_stor /\ tnf.t_trans = tn.t_trans /\ tnf.t_imm = tn.t_imm /\
      (!x. not_fresh_at sm x ==> lookup_var x q = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tnf (Var x) = op_taint tn (Var x)) /\
      compile_alloc_buffer d sm = (buf,sc) /\ buf.buf_operand = Var dst /\
      not_fresh_at sc dst /\
      emit_void MCOPY [Var dst;Var src;Lit (n2w k)] sc = ((),sb) /\
      run_inst_seq (emitted_insts sm sc) s = OK r /\
      z = r with vs_inst_idx := LENGTH sc.cs_current_insts /\
      Ga = step_prov PG G (mk_inst sm.cs_next_id ALLOCA [Lit (n2w d)] [dst]) r /\
      tna = mode_step_taint retaint (mk_inst sm.cs_next_id ALLOCA [Lit (n2w d)] [dst]) s r tn /\
      (!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK z,Ga,tna)) /\
      z.vs_current_bb = sc.cs_current_bb /\ z.vs_inst_idx = LENGTH sc.cs_current_insts /\
      z with <|vs_vars := s.vs_vars; vs_allocas := s.vs_allocas;
               vs_alloca_next := s.vs_alloca_next; vs_inst_idx := s.vs_inst_idx|> = s /\
      (!H'. stmt_state_rel H' ctx func cenv cx es s ==> stmt_state_rel H' ctx func cenv cx es z) /\
      alloca_history func z /\ allocas_from lo z /\ s.vs_alloca_next <= z.vs_alloca_next /\
      lookup_var dst z = SOME dw /\ ptr_covers Ga tna dst z d /\
      FLOOKUP z.vs_allocas sm.cs_next_id = SOME (w2n dw,d) /\
      w2n dw+d < dimword(:256) /\ w2n dw+d <= z.vs_alloca_next /\
      (!aid e. FLOOKUP s.vs_allocas aid = SOME e ==> FLOOKUP z.vs_allocas aid = SOME e) /\
      (!aid b len. aid < sm.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
        regions_disjoint (w2n dw) d b len) /\
      (!name b len. local_region cenv es.scopes z name b len ==> regions_disjoint (w2n dw) d b len) /\
      tna.t_stor = tn.t_stor /\ tna.t_trans = tn.t_trans /\ tna.t_imm = tn.t_imm /\
      (!i. i IN tna.t_mem <=> i IN tn.t_mem \/ (s.vs_alloca_next <= i /\ i < w2n dw+d) \/
        (retaint /\ w2n dw <= i /\ i < w2n dw+d)) /\
      (!x. not_fresh_at sm x ==> lookup_var x z = lookup_var x s /\
        FLOOKUP Ga x = FLOOKUP G x /\ op_taint tna (Var x) = op_taint tn (Var x)) /\
      Gf = step_prov PG Ga (mk_inst sc.cs_next_id MCOPY [Var dst;Var src;Lit (n2w k)] [])
        (mcopy (w2n dw) (w2n a) k z) /\
      tnf = mode_step_taint retaint (mk_inst sc.cs_next_id MCOPY [Var dst;Var src;Lit (n2w k)] []) z
        (mcopy (w2n dw) (w2n a) k z) tna
Proof
  gen_tac >> strip_tac >>
  mp_tac bodyFullConvertCopyRunTheory.convert_widen_copy_origin_ptr_path >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`u`, `q`, `Gf`, `old_final`, `dst`, `dw`, `z`,
    `Ga`, `old_taint`, `sc`, `buf`, `r`] strip_assume_tac) >>
  `fn_has_code sm sc func /\ fn_has_code sc sb func` by
    (drule_all convert_widen_copy_code >> strip_tac >> gvs[]) >>
  imp_res_tac bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp >>
  mp_tac (Q.INST [`sa` |-> `sm`, `sb` |-> `sc`, `n` |-> `d`]
    bodyFullAllocaFreshTheory.alloc_buffer_origin_ptr_path_with_raw_endpoint) >> impl_tac >- simp[] >>
  disch_then (qx_choosel_then [`dst'`, `dw'`, `z'`, `Ga'`, `qa`, `r'`] strip_assume_tac) >>
  `dst' = dst /\ r' = r /\ z' = z /\ Ga' = Ga` by fs[] >>
  map_every (fn pat => qpat_x_assum pat SUBST_ALL_TAC) [`dst' = dst`, `r' = r`, `z' = z`, `Ga' = Ga`] >>
  `dw' = dw` by gvs[] >> qpat_x_assum `dw' = dw` SUBST_ALL_TAC >>
  `lookup_var src z = SOME a /\
    ptr_covers Ga qa dst z k /\ ptr_covers Ga qa src z k` by
    (rpt conj_tac >- (qpat_assum `!x. not_fresh_at sm x ==> lookup_var x z = _ /\ _`
       (qspec_then `src` mp_tac) >> simp[])
     >- (irule ptr_covers_mono >> qexists_tac `d` >> simp[]) >>
     irule ptr_covers_frame >> qexistsl_tac [`G`, `s`, `tn`] >> simp[]) >>
  `~z.vs_halted /\ w2n a+k <= z.vs_alloca_next /\ w2n dw+k <= z.vs_alloca_next /\
    k < dimword(:256)` by
    (qpat_assum `z with <|vs_vars := _; vs_allocas := _; vs_alloca_next := _; vs_inst_idx := _|> = s` mp_tac >>
     simp[IgnAsm `z = _`, venom_state_component_equality] >> strip_tac >> decide_tac) >>
  drule unwrap_alloc_generated_code >> strip_tac >>
  drule emitted_insts_emit_void >> strip_tac >>
  map_every qabbrev_tac [`ci = mk_inst sc.cs_next_id MCOPY [Var dst;Var src;Lit (n2w k)] []`,
    `cu = mcopy (w2n dw) (w2n a) k z`] >>
  `step_inst_base ci z = OK cu` by
    simp[IgnAsm `z = _`, Abbr `ci`, Abbr `cu`, step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def] >>
  `inst_mem_below_frontier ci z /\ inst_dload_in_section ci z` by
    (qspecl_then [`Var dst`, `Var src`, `Lit (n2w k)`, `sc`, `sb`, `z`, `dw`, `a`, `n2w k`]
       mp_tac emit_mcopy_mem_ok >>
     simp[IgnAsm `z = _`, eval_operand_def, Abbr `ci`, run_inst_seq_mem_ok_def]) >>
  `!D. ptr_inst_ok D lo 0 ctx func Ga qa ci z` by
    (gen_tac >> irule ptr_inst_ok_lower_bound_transport >> simp[Abbr `ci`] >>
     qexists_tac `0` >> simp[] >> irule ptr_inst_ok_mcopy >>
     `step_inst_base (mk_inst sm.cs_next_id ALLOCA [Lit (n2w d)] [dst]) s = OK r` by
       gvs[run_inst_seq_def, AllCaseEqs()] >>
     Cases_on `ctx_has_dalloca ctx` >> gvs[allocas_below_fmp_updates] >>
     drule_all unwrap_alloc_below_fmp >> simp[]) >>
  `q = cu with vs_inst_idx := SUC z.vs_inst_idx` by
    (qspecl_then [`sm`, `sc`, `sb`, `s`, `r`] mp_tac run_inst_seq_chain >> simp[] >> strip_tac >>
     qpat_x_assum `OK u = _` (assume_tac o SYM) >>
     qspecl_then [`[ci]`, `r`, `LENGTH sc.cs_current_insts`] mp_tac run_inst_seq_inst_idx >>
     simp[Abbr `ci`, mk_inst_def, is_terminator_def, exec_result_map_def, ADD1] >>
     gvs[run_inst_seq_def, exec_result_map_def, mk_inst_def]) >>
  qabbrev_tac `qf = mode_step_taint retaint ci z cu qa` >>
  `!D. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (z,Ga,qa) [] (OK q,Gf,qf)` by
    (gen_tac >> simp[Abbr `qf`, IgnAsm `q = u with vs_inst_idx := _`] >>
     qspecl_then [`retaint`] (mp_tac o Q.INST [`sa` |-> `sc`, `s` |-> `z`, `G` |-> `Ga`,
       `tn` |-> `qa`, `i` |-> `ci`, `t` |-> `cu`, `lower` |-> `lo`]) navigation_instruction_origin_mode >>
     drule emit_void_same_blocks >>
     gvs[Abbr `ci`, mk_inst_def, is_terminator_def, same_blocks_def, dalloca_no_wrap_non_dalloca]) >>
  qexistsl_tac [`u`, `q`, `Gf`, `qf`, `dst`, `dw`, `z`, `Ga`, `qa`, `sc`, `buf`, `r`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl_tac [`Ga`, `z`, `qa`] >> simp[])
  >- (irule ptr_covers_frame >> qexistsl_tac [`Gf`, `q`, `old_final`] >>
      gvs[Abbr `qf`, Abbr `ci`, mk_inst_def, mode_step_taint_non_alloca, mode_step_taint_def,
          step_taint_other_output, alloca_retaint_operand_frame]) >>
  simp[Abbr `qf`, Abbr `ci`, Abbr `cu`, mk_inst_def, mode_step_taint_non_alloca,
       step_taint_nonmemory_frame, step_taint_other_output,
       IgnAsm `z = _`, IgnAsm `q = _`, IgnAsm `qa = _`]
QED

Theorem copy_jump_origin_ptr_mode[local]:
  ~s.vs_halted /\ allocas_from lo s /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  (inst.inst_opcode = JMP \/ inst.inst_opcode = JNZ) /\
  ptr_inst_ok D 0 0 ctx func G tn inst s /\
  step_inst_base inst s = OK (jump_to lbl s) ==>
  gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (jump_to lbl s),G,tn)
Proof
  strip_tac >>
  `ptr_inst_ok D lo 0 ctx func G tn inst s` by
    (irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[]) >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS /\
   is_terminator inst.inst_opcode` by gvs[is_terminator_def] >>
  `inst_mem_below_frontier inst s /\ inst_dload_in_section inst s` by
    (conj_tac >- (irule below_frontier_no_ranges >> gvs[]) >>
     gvs[inst_dload_in_section_def]) >>
  `gas_origin_ptr_edge retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
    (OK (jump_to lbl s),G,tn)` by
    (simp[gas_origin_ptr_edge_def, gas_origin_edge_def, gas_path_ptr_edge_def] >>
     conj_tac >> qexists_tac `0` >>
     simp[step_inst_non_invoke, gas_events_step_def, gas_count_step_def,
          mem_safe_step_non_invoke, ptr_safe_step_def, mode_step_taint_non_alloca] >> metis_tac[]) >>
  `~(jump_to lbl s).vs_halted` by simp[jump_to_def] >>
  drule (cj 2 gas_origin_ptr_path_rules) >>
  simp[gas_origin_ptr_path_rules]
QED

Theorem copy_loop_iterate_origin_ptr_mode[local]:
  !Inv cx (n:num) hdr loop_body exit remaining k G tn s.
  (!j G tn q. j <= n /\ Inv j G tn q /\ ~q.vs_halted /\
          q.vs_current_bb = hdr /\ q.vs_inst_idx = 0 ==>
     ?r G1 tn1. gas_origin_ptr_path retaint cx (q,G,tn) [] (OK r,G1,tn1) /\
         Inv j G1 tn1 r /\ ~r.vs_halted /\ r.vs_inst_idx = 0 /\
         r.vs_current_bb = (if j = n then exit else loop_body)) /\
  (!j G tn q. j < n /\ Inv j G tn q /\ ~q.vs_halted /\
          q.vs_current_bb = loop_body /\ q.vs_inst_idx = 0 ==>
     ?r G1 tn1. gas_origin_ptr_path retaint cx (q,G,tn) [] (OK r,G1,tn1) /\
         Inv (j+1) G1 tn1 r /\ ~r.vs_halted /\
         r.vs_current_bb = hdr /\ r.vs_inst_idx = 0) /\
  k + remaining = n /\ Inv k G tn s /\ ~s.vs_halted /\
  s.vs_current_bb = hdr /\ s.vs_inst_idx = 0 ==>
  ?t Gf tnf. gas_origin_ptr_path retaint cx (s,G,tn) [] (OK t,Gf,tnf) /\
      Inv n Gf tnf t /\ ~t.vs_halted /\
      t.vs_current_bb = exit /\ t.vs_inst_idx = 0
Proof
  ntac 6 gen_tac >> Induct
  >- (rpt gen_tac >> strip_tac >>
      `k = n` by decide_tac >>
      qpat_x_assum `!j G tn q. j <= n /\ _ ==> _`
        (qspecl_then [`k`, `G`, `tn`, `s`] mp_tac) >>
      simp[] >> strip_tac >> qexistsl_tac [`r`, `G1`, `tn1`] >> gvs[]) >>
  rpt gen_tac >> strip_tac >>
  `k < n /\ k <= n /\ (k+1)+remaining = n` by decide_tac >>
  qpat_assum `!j G tn q. j <= n /\ _ ==> _`
    (qspecl_then [`k`, `G`, `tn`, `s`] mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`r`, `G1`, `tn1`] strip_assume_tac) >>
  qpat_assum `!j G tn q. j < n /\ _ ==> _`
    (qspecl_then [`k`, `G1`, `tn1`, `r`] mp_tac) >>
  (impl_tac >- gvs[]) >>
  disch_then (qx_choosel_then [`u`, `G2`, `tn2`] strip_assume_tac) >>
  qpat_x_assum `!k G tn s. (_ /\ _ /\ k + remaining = n /\ _) ==> _`
    (qspecl_then [`k+1`, `G2`, `tn2`, `u`] mp_tac) >>
  (impl_tac >- simp[]) >>
  strip_tac >>
  qexistsl_tac [`t`, `Gf`, `tnf`] >> simp[] >>
  metis_tac[gas_origin_ptr_path_trans]
QED

Theorem storage_copy_init_origin_ptr_mode[local]:
  MEM cv ds /\ dst <> cv /\ (!x. src = Var x ==> x <> cv) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  n < 2**256 /\ b + 32*n < 2**256 /\ b + 32*n <= s.vs_alloca_next /\
  lookup_var dst s = SOME (n2w b) /\ ptr_covers G tn dst s (32*n) /\
  eval_operand src s = SOME a /\ op_taint tn src = {} /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  DROP s.vs_inst_idx bb.bb_instructions =
    [mk_inst id ASSIGN [Lit 0w] [cv]; mk_inst (id+1) JMP [Label hdr] []] ==>
  !retaint loc D explicit PG. ?t G1 tn1.
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1) /\
    (toplevel_copy_inv cv ds dst src loc a b n s G tn 0 G1 tn1 t /\
     allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t)) /\
    ~t.vs_halted /\ t.vs_current_bb = hdr /\ t.vs_inst_idx = 0 /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G1 t)
Proof
  rpt strip_tac >>
  `isPREFIX [mk_inst id ASSIGN [Lit 0w] [cv]]
     (DROP s.vs_inst_idx bb.bb_instructions)` by simp[] >>
  `step_inst_base (mk_inst id ASSIGN [Lit 0w] [cv]) s = OK (update_var cv 0w s)` by
    simp[step_inst_base_def, mk_inst_def, eval_operands_def, eval_operand_def] >>
  `ptr_inst_ok D 0 0 ctx func G tn (mk_inst id ASSIGN [Lit 0w] [cv]) s` by
    (simp[ptr_inst_ok_def, access_ok_def, taint_ok_def, allocas_from_def,
          mk_inst_def, source_memory_write_ranges_def, source_memory_read_ranges_def] >>
     simp[GSYM mk_inst_def, step_inst_non_invoke, update_var_def]) >>
  `run_inst_seq_mem_ok [mk_inst id ASSIGN [Lit 0w] [cv]] s` by
    (simp[run_inst_seq_mem_ok_last, inst_dload_in_section_def, mk_inst_def] >>
     irule below_frontier_no_ranges >> simp[]) >>
  `get_instruction bb (s.vs_inst_idx+1) =
     SOME (mk_inst (id+1) JMP [Label hdr] [])` by
    (`DROP (s.vs_inst_idx+1) bb.bb_instructions =
        [mk_inst (id+1) JMP [Label hdr] []]` by
       (`s.vs_inst_idx+1 <= LENGTH bb.bb_instructions` by
          (qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
           simp[]) >>
        qpat_x_assum `DROP _ _ = _` (mp_tac o Q.AP_TERM `DROP 1`) >>
        simp[rich_listTheory.DROP_DROP, arithmeticTheory.ADD_COMM]) >>
     `isPREFIX [mk_inst (id+1) JMP [Label hdr] []]
        (DROP (s.vs_inst_idx+1) bb.bb_instructions)` by simp[] >>
     drule instruction_prefix_cursor >> simp[]) >>
  qabbrev_tac `i0 = mk_inst id ASSIGN [Lit 0w] [cv]` >>
  qabbrev_tac `u0 = update_var cv 0w s` >>
  qabbrev_tac `G1 = step_prov PG G i0 u0` >>
  qabbrev_tac `tn1 = step_taint i0 s u0 tn` >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn [i0] s G1 tn1` by
    simp[inst_seq_ptr_def, Abbr `G1`, Abbr `tn1`, Abbr `i0`, mk_inst_def,
         mode_step_taint_non_alloca] >>
  `run_inst_seq [i0] s = OK u0` by simp[run_inst_seq_def] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
              i.inst_opcode <> ALLOCA /\ i.inst_opcode <> GAS) [i0]` by
    simp[Abbr `i0`, mk_inst_def, is_terminator_def] >>
  `(ctx_has_dalloca ctx ==>
     !pre i post v. [i0] = pre ++ i::post /\
       run_inst_seq pre s = OK v ==> dalloca_no_wrap i v /\
         (LENGTH v.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i v))` by
    (rpt strip_tac >> Cases_on `pre` >> gvs[Abbr `i0`, mk_inst_def]) >>
  drule_all_then (qspec_then `explicit` strip_assume_tac)
    (Q.INST [`retaint` |-> `retaint`] run_inst_seq_origin_ptr_lift) >>
  qabbrev_tac `t0 = u0 with vs_inst_idx := s.vs_inst_idx + LENGTH [i0]` >>
  `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (t0,G1,tn1) []
     (OK (jump_to hdr t0),G1,tn1)` by
    (irule jmp_origin_ptr_path >>
     simp[Abbr `t0`, Abbr `u0`, update_var_def] >>
     gvs[allocas_from_def, allocas_below_fmp_def, update_var_def] >> metis_tac[]) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G1 t0` by
    (simp[Abbr `t0`, Abbr `G1`] >> strip_tac >>
     irule ghost_sites_placed_step_base_no_alloca >>
     simp[Abbr `i0`, mk_inst_def] >> qexists_tac `s` >>
     simp[Abbr `u0`, step_inst_base_def, mk_inst_def, eval_operands_def, eval_operand_def]) >>
  qexistsl_tac [`jump_to hdr t0`, `G1`, `tn1`] >>
  conj_tac >- metis_tac[gas_origin_ptr_path_trans] >>
  simp[Abbr `t0`, Abbr `u0`, Abbr `G1`, Abbr `tn1`, Abbr `i0`] >>
  rpt conj_tac
  >- (pure_rewrite_tac[GSYM update_var_def] >>
      irule toplevel_copy_init_inv >> simp[] >> metis_tac[])
  >- (gvs[allocas_from_def, jump_to_def, update_var_def] >> metis_tac[]) >>
  gvs[jump_to_def, update_var_def, allocas_below_fmp_def] >> metis_tac[]
QED

Theorem storage_copy_header_origin_ptr_mode[local]:
  toplevel_copy_inv cv ds dst src loc a b n s0 G0 tn0 k G tn s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ ~s.vs_halted /\
  cv <> tv /\ dst <> tv /\ (!x. src = Var x ==> x <> tv) /\ MEM tv ds /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  isPREFIX [mk_inst id EQ [Var cv;Lit (n2w n)] [tv];
    mk_inst (id+1) JNZ [Var tv;Label exit_lbl;Label body_lbl] []]
    (DROP s.vs_inst_idx bb.bb_instructions) ==>
  !retaint D explicit PG. ?r G1 tn1.
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK r,G1,tn1) /\
    (toplevel_copy_inv cv ds dst src loc a b n s0 G0 tn0 k G1 tn1 r /\
     allocas_from lo r /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r)) /\
    ~r.vs_halted /\ r.vs_inst_idx = 0 /\
    r.vs_current_bb = (if k=n then exit_lbl else body_lbl) /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G1 r)
Proof
  rpt strip_tac >>
  drule_all storage_copy_header_ptr_run >>
  disch_then (qspecl_then [`D`,`PG`]
    (qx_choosel_then [`u`,`t`,`G1`,`tn1`] strip_assume_tac)) >>
  `(ctx_has_dalloca ctx ==>
     !pre i post v. [mk_inst id EQ [Var cv;Lit (n2w n)] [tv]] = pre ++ i::post /\
       run_inst_seq pre s = OK v ==> dalloca_no_wrap i v /\
       (LENGTH v.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i v))` by
    (rpt strip_tac >> Cases_on `pre` >> gvs[mk_inst_def]) >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn
    [mk_inst id EQ [Var cv;Lit (n2w n)] [tv]] s G1 tn1` by
    simp[inst_seq_ptr_non_alloca, mk_inst_def] >>
  drule_all_then (qspec_then `explicit` strip_assume_tac)
    (Q.INST [`retaint` |-> `retaint`] run_inst_seq_origin_ptr_lift) >>
  qpat_x_assum `t = _ with vs_inst_idx := _`
    (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1)` by
    simp[Abbr `t`] >>
  `step_inst_base (mk_inst (id+1) JNZ [Var tv;Label exit_lbl;Label body_lbl] []) t =
    OK (jump_to (if k=n then exit_lbl else body_lbl) t)` by
    (Cases_on `k=n` >>
     simp[step_inst_base_def, mk_inst_def, eval_operand_def, bool_to_word_def]) >>
  `ptr_inst_ok D 0 0 ctx func G1 tn1
    (mk_inst (id+1) JNZ [Var tv;Label exit_lbl;Label body_lbl] []) t` by
    (simp[ptr_inst_ok_def, access_ok_def, taint_ok_def, allocas_from_def,
          mk_inst_def, source_memory_write_ranges_def, source_memory_read_ranges_def] >>
     simp[GSYM mk_inst_def, step_inst_non_invoke, jump_to_def] >>
     rpt strip_tac >> Cases_on `op` >> gvs[op_taint_def]) >>
  `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (t,G1,tn1) []
     (OK (jump_to (if k=n then exit_lbl else body_lbl) t),G1,tn1)` by
    (irule copy_jump_origin_ptr_mode >> simp[] >>
     qexistsl_tac [`bb`, `mk_inst (id+1) JNZ [Var tv;Label exit_lbl;Label body_lbl] []`] >>
     simp[mk_inst_def] >> gvs[mk_inst_def]) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G1 t` by
    (simp[Abbr `t`] >> strip_tac >>
     drule (REWRITE_RULE [GSYM AND_IMP_INTRO] inst_seq_ptr_ghost_sites_placed) >>
     simp[mk_inst_def, is_terminator_def]) >>
  qexistsl_tac [`jump_to (if k=n then exit_lbl else body_lbl) t`, `G1`, `tn1`] >>
  conj_tac >- (irule gas_origin_ptr_path_trans >> qexistsl_tac [`G1`, `t`, `tn1`] >>
               gvs[]) >>
  gvs[jump_to_def, allocas_from_def, allocas_below_fmp_def] >> metis_tac[]
QED

Theorem storage_copy_body_origin_path_mode:
  (loc = LocStorage \/ loc = LocTransient) /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  allocas_from lo s /\
  ALL_DISTINCT [cv;sv;vv;mv;dv;nv] /\
  EVERY (\x. MEM x ds) [cv;sv;vv;mv;dv;nv] /\
  ~MEM dst [cv;sv;vv;mv;dv;nv] /\
  (!x. src = Var x ==> ~MEM x [cv;sv;vv;mv;dv;nv]) /\
  toplevel_copy_inv cv ds dst src loc a b n s0 G0 tn0 k G tn s /\ k < n /\
  ~s.vs_halted /\ s.vs_inst_idx = 0 /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME
    <|bb_label := s.vs_current_bb; bb_instructions :=
      [mk_inst id ADD [src;Var cv] [sv];
       mk_inst (id+1) (if loc = LocStorage then SLOAD else TLOAD) [Var sv] [vv];
       mk_inst (id+2) MUL [Var cv;Lit 32w] [mv];
       mk_inst (id+3) ADD [Var dst;Var mv] [dv];
       mk_inst (id+4) MSTORE [Var dv;Var vv] [];
       mk_inst (id+5) ADD [Var cv;Lit 1w] [nv];
       mk_inst (id+6) ASSIGN [Var nv] [cv];
       mk_inst (id+7) JMP [Label hdr] []]|> ==>
  !retaint D explicit PG. ?r G1 tn1.
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK r,G1,tn1) /\
    (toplevel_copy_inv cv ds dst src loc a b n s0 G0 tn0 (k+1) G1 tn1 r /\
     allocas_from lo r /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r)) /\
    ~r.vs_halted /\ r.vs_current_bb = hdr /\ r.vs_inst_idx = 0 /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G1 r) /\
    ?code u t bb.
      lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
      isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
      EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
      EVERY (\i. id <= i.inst_id /\ i.inst_id < id+7) code /\
      run_inst_seq code s = OK u /\
      t = u with vs_inst_idx := s.vs_inst_idx + LENGTH code /\
      t.vs_current_bb = s.vs_current_bb /\
      get_instruction bb t.vs_inst_idx = SOME (mk_inst (id+7) JMP [Label hdr] []) /\
      r = jump_to hdr t
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >> rpt gen_tac >>
  qabbrev_tac `code =
      [mk_inst id ADD [src;Var cv] [sv];
       mk_inst (id+1) (if loc = LocStorage then SLOAD else TLOAD) [Var sv] [vv];
       mk_inst (id+2) MUL [Var cv;Lit 32w] [mv];
       mk_inst (id+3) ADD [Var dst;Var mv] [dv];
       mk_inst (id+4) MSTORE [Var dv;Var vv] [];
       mk_inst (id+5) ADD [Var cv;Lit 1w] [nv];
       mk_inst (id+6) ASSIGN [Var nv] [cv]]` >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all storage_copy_body_ptr_run >>
  disch_then (qspecl_then [`func`, `PG`, `D`] strip_assume_tac) >>
  qabbrev_tac `bb = <|bb_label := s.vs_current_bb;
                       bb_instructions := code ++ [mk_inst (id+7) JMP [Label hdr] []]|>` >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by
    (simp[Abbr `bb`] >> fs[]) >>
  `isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions)` by simp[Abbr `bb`] >>
  `(ctx_has_dalloca ctx ==>
     !pre i post u. code = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
       dalloca_no_wrap i u /\
       (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> memSafeRun$dalloca_size_bound i u))` by
    (`EVERY (\i. i.inst_opcode <> DALLOCA) code` by (Cases_on `loc = LocStorage` >> fs[mk_inst_def]) >>
     rpt disch_tac >> rpt gen_tac >> strip_tac >>
     fs[EVERY_APPEND, memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn code s Gf tnf` by
    (irule (iffRL (SPEC_ALL inst_seq_ptr_non_alloca)) >> fs[EVERY_MEM]) >>
  `gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
     (OK (r with vs_inst_idx := s.vs_inst_idx + LENGTH code),Gf,tnf) /\
   allocas_from lo r` by
    (irule run_inst_seq_origin_ptr_lift >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     qexists_tac `bb` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `t = r with vs_inst_idx := s.vs_inst_idx + LENGTH code` >>
  `~t.vs_halted /\ t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = 7 /\
   allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (simp[Abbr `t`] >> gvs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  `get_instruction bb t.vs_inst_idx = SOME (mk_inst (id+7) JMP [Label hdr] [])` by
    (simp[Abbr `bb`, get_instruction_def] >> fs[]) >>
  qexistsl_tac [`jump_to hdr t`, `Gf`, `tnf`] >>
  conj_tac
  >- (irule gas_origin_ptr_path_trans >> qexistsl_tac [`Gf`, `t`, `tnf`] >>
      simp[] >>
      irule (Q.INST [`bb` |-> `bb`, `iid` |-> `id+7`] jmp_origin_ptr_path) >>
      simp[] >> qexists_tac `id` >> fs[get_instruction_def]) >>
  conj_tac
  >- (gvs[Abbr `t`, jump_to_def, allocas_from_def, allocas_below_fmp_def] >>
      metis_tac[]) >>
  ntac 3 (conj_tac >- simp[jump_to_def]) >>
  conj_tac >-
    (simp[Abbr `t`] >> strip_tac >>
     qpat_assum `inst_seq_ptr F _ _ ctx func PG G tn code s Gf tnf`
       (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
         inst_seq_ptr_ghost_sites_placed)) >>
     simp[] >> qpat_x_assum `code = _` SUBST1_TAC >>
     Cases_on `loc = LocStorage` >> simp[mk_inst_def, is_terminator_def]) >>
  qexistsl_tac [`code`, `r`, `t`, `bb`] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code` by
    fs[EVERY_MEM] >>
  `EVERY (\i. id <= i.inst_id /\ i.inst_id < id+7) code` by
    (qpat_x_assum `code = _` SUBST1_TAC >>
     Cases_on `loc = LocStorage` >> simp[mk_inst_def] >> decide_tac) >>
  asm_rewrite_tac[] >> simp[Abbr `t`]
QED

Theorem storage_copy_loop_origin_ptr_mode:
  compile_word_copy_loop src (Var dst) n loc LocMemory F sa = (u,sb) /\
  fn_has_code sa sb func /\ (loc = LocStorage \/ loc = LocTransient) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\
  not_fresh_at sa dst /\ (!x. src = Var x ==> not_fresh_at sa x) /\
  eval_operand src s = SOME a /\ op_taint tn src = {} /\
  lookup_var dst s = SOME (n2w b) /\ ptr_covers G tn dst s (32*n) /\
  n < 2**256 /\ b + 32*n < 2**256 /\ b + 32*n <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t Gf tnf cv ds.
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
    toplevel_copy_inv cv ds dst src loc a b n s G tn n Gf tnf t /\
    (!x. not_fresh_at sa x ==> ~MEM x ds) /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all toplevel_copy_compile_blocks >> strip_tac >>
  drule_all toplevel_copy_layout_freshness >> strip_tac >>
  drule_all toplevel_copy_layout_lookups >> strip_tac >>
  drule_all toplevel_copy_compile_exit >> strip_tac >>
  qmatch_asmsub_abbrev_tac `emitted_blocks sa sb =
    [<|bb_label := loop_body; bb_instructions := body_code|>;
     <|bb_label := hdr; bb_instructions := hdr_code|>;
     <|bb_label := initial; bb_instructions := init_code|>]` >>
  `MEM cv [cv;tv;sv;vv;mv;dv;nv] /\ dst <> cv /\
   (!x. src = Var x ==> x <> cv)` by metis_tac[MEM] >>
  `lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
   DROP s.vs_inst_idx bb.bb_instructions =
     [mk_inst sa.cs_next_id ASSIGN [Lit 0w] [cv];
      mk_inst (sa.cs_next_id+1) JMP [Label hdr] []]` by simp[] >>
  drule_all storage_copy_init_origin_ptr_mode >>
  disch_then (qspecl_then [`retaint`, `loc`, `D`, `explicit`, `PG`] strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `toplevel_copy_inv cv ds dst src loc a b n s G tn 0 G1 tn1 t` >>
  qpat_x_assum `compile_word_copy_loop _ _ _ _ _ _ _ = _` kall_tac >>
  qpat_x_assum `fn_has_code _ _ _` kall_tac >>
  qpat_x_assum `emitted_blocks _ _ = _` kall_tac >>
  qpat_x_assum `_ = GENLIST _ _` kall_tac >>
  `!j Gj tj q. j <= n /\
     (toplevel_copy_inv cv ds dst src loc a b n s G tn j Gj tj q /\
      allocas_from lo q /\ (ctx_has_dalloca ctx ==> allocas_below_fmp q) /\
      (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gj q)) /\
     ~q.vs_halted /\ q.vs_current_bb = hdr /\ q.vs_inst_idx = 0 ==>
     ?r Gr tr. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (q,Gj,tj) []
         (OK r,Gr,tr) /\
       (toplevel_copy_inv cv ds dst src loc a b n s G tn j Gr tr r /\
        allocas_from lo r /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r) /\
        (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gr r)) /\
       ~r.vs_halted /\ r.vs_inst_idx = 0 /\
       r.vs_current_bb = (if j=n then exit else loop_body)` by
    (rpt strip_tac >>
     `cv <> tv /\ dst <> tv /\ (!x. src = Var x ==> x <> tv) /\ MEM tv ds` by
       (simp[Abbr `ds`] >> metis_tac[MEM, ALL_DISTINCT]) >>
     `isPREFIX [mk_inst (sa.cs_next_id+2) EQ [Var cv;Lit (n2w n)] [tv];
        mk_inst ((sa.cs_next_id+2)+1) JNZ [Var tv;Label exit;Label loop_body] []]
        (DROP q.vs_inst_idx
          <|bb_label := hdr; bb_instructions := hdr_code|>.bb_instructions)` by
       simp[Abbr `hdr_code`] >>
     `lookup_block q.vs_current_bb func.fn_blocks =
        SOME <|bb_label := hdr; bb_instructions := hdr_code|>` by metis_tac[] >>
     drule storage_copy_header_origin_ptr_mode >> disch_then drule_all >>
     disch_then (qspecl_then [`retaint`, `D`, `explicit`, `PG`] strip_assume_tac) >>
     metis_tac[]) >>
  `!j Gj tj q. j < n /\
     (toplevel_copy_inv cv ds dst src loc a b n s G tn j Gj tj q /\
      allocas_from lo q /\ (ctx_has_dalloca ctx ==> allocas_below_fmp q) /\
      (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gj q)) /\
     ~q.vs_halted /\ q.vs_current_bb = loop_body /\ q.vs_inst_idx = 0 ==>
     ?r Gr tr. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (q,Gj,tj) []
         (OK r,Gr,tr) /\
       (toplevel_copy_inv cv ds dst src loc a b n s G tn (j+1) Gr tr r /\
        allocas_from lo r /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r) /\
        (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gr r)) /\
       ~r.vs_halted /\ r.vs_current_bb = hdr /\ r.vs_inst_idx = 0` by
    (rpt strip_tac >>
     `ALL_DISTINCT [cv;sv;vv;mv;dv;nv] /\
      EVERY (\x. MEM x ds) [cv;sv;vv;mv;dv;nv] /\
      ~MEM dst [cv;sv;vv;mv;dv;nv] /\
      (!x. src = Var x ==> ~MEM x [cv;sv;vv;mv;dv;nv])` by
       (qpat_x_assum `ALL_DISTINCT ds` mp_tac >>
        qpat_x_assum `~MEM dst ds` mp_tac >>
        qpat_x_assum `!x. src = Var x ==> ~MEM x ds` mp_tac >>
        unabbrev_all_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
        simp[ALL_DISTINCT] >> metis_tac[]) >>
     `lookup_block q.vs_current_bb func.fn_blocks = SOME
        <|bb_label := q.vs_current_bb; bb_instructions :=
          [mk_inst (sa.cs_next_id+4) ADD [src;Var cv] [sv];
           mk_inst ((sa.cs_next_id+4)+1) (if loc = LocStorage then SLOAD else TLOAD) [Var sv] [vv];
           mk_inst ((sa.cs_next_id+4)+2) MUL [Var cv;Lit 32w] [mv];
           mk_inst ((sa.cs_next_id+4)+3) ADD [Var dst;Var mv] [dv];
           mk_inst ((sa.cs_next_id+4)+4) MSTORE [Var dv;Var vv] [];
           mk_inst ((sa.cs_next_id+4)+5) ADD [Var cv;Lit 1w] [nv];
           mk_inst ((sa.cs_next_id+4)+6) ASSIGN [Var nv] [cv];
           mk_inst ((sa.cs_next_id+4)+7) JMP [Label hdr] []]|>` by
       (simp[Abbr `body_code`] >> metis_tac[]) >>
     drule_at (Pat `lookup_block _ _ = SOME <|bb_label := _; bb_instructions := _|>`)
       storage_copy_body_origin_path_mode >>
     disch_then drule_all >>
     disch_then (qspecl_then [`retaint`, `D`, `explicit`, `PG`]
       (qx_choosel_then [`r`, `Gf`, `tnf`] strip_assume_tac)) >>
     qexistsl_tac [`r`, `Gf`, `tnf`] >> simp[]) >>
  qspecl_then [`\j Gj tj q. toplevel_copy_inv cv ds dst src loc a b n s G tn j Gj tj q /\
                            allocas_from lo q /\ (ctx_has_dalloca ctx ==> allocas_below_fmp q) /\
                            (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gj q)`,
               `(D,lo,explicit,ctx,func,PG)`, `n`, `hdr`, `loop_body`, `exit`,
               `n`, `0`, `G1`, `tn1`, `t`] mp_tac copy_loop_iterate_origin_ptr_mode >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum MATCH_ACCEPT_TAC) >> simp[]) >>
  disch_then (qx_choosel_then [`t2`, `Gf`, `tnf`] strip_assume_tac) >>
  qexistsl_tac [`t2`, `Gf`, `tnf`, `cv`, `ds`] >> simp[] >>
  metis_tac[gas_origin_ptr_path_trans]
QED

Theorem unwrap_ensure_slot_origin_loop_mode:
  (loc = LocStorage \/ loc = LocTransient) /\ n <> 1 /\
  compile_ensure_in_memory src loc nb n ctor imm sa = (op,sb) /\
  fn_has_code sa sb func /\ stmt_state_rel H ctx func cenv cx es s /\
  nb < dimword (:256) /\ 32*n <= nb /\ n < 2**256 /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!x. src = Var x ==> not_fresh_at sa x) /\
  eval_operand src s = SOME p /\ op_taint tn src = {} ==>
  ?root d a G0 tn0 Gf tnf t sm buf u cv ds.
    fn_has_code sa sm func /\ fn_has_code sm sb func /\
    u = update_var root d (buffer_allocation_fields s sa.cs_next_id nb) /\
    step_inst_base (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s = OK u /\
    a = u with vs_inst_idx := SUC s.vs_inst_idx /\
    G0 = step_prov PG G (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) u /\
    tn0 = mode_step_taint retaint (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s u tn /\
    op = Var root /\ d = n2w (buffer_allocation_base s sa.cs_next_id) /\
    compile_alloc_buffer nb sa = (buf,sm) /\ buf.buf_operand = Var root /\
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK a,G0,tn0) /\
    gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (a,G0,tn0) [] (OK t,Gf,tnf) /\
    toplevel_copy_inv cv ds root src loc p (w2n d) n a G0 tn0 n Gf tnf t /\
    (!x. not_fresh_at sm x ==> ~MEM x ds) /\ ~t.vs_halted /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  drule_all ensure_slot_memory_loop_code >> strip_tac >>
  drule_all unwrap_alloc_loop_entry >>
  disch_then (qspecl_then [`PG`, `G`, `D`] strip_assume_tac) >>
  drule_all (Q.SPEC `retaint` unwrap_alloc_origin_path_mode) >>
  disch_then (qspecl_then [`tn`, `retaint`, `explicit`, `PG`, `G`, `D`]
    (qx_choosel_then [`out`, `u1`] strip_assume_tac)) >>
  `out = root` by fs[] >> qpat_x_assum `out = root` SUBST_ALL_TAC >>
  `u1 = u` by fs[] >> qpat_x_assum `u1 = u` SUBST_ALL_TAC >>
  drule abiBufferAllocationCodeTheory.compile_alloc_buffer_code >> strip_tac >>
  `not_fresh_at sm root /\ (!x. src = Var x ==> not_fresh_at sm x)` by
    (gvs[not_fresh_at_def, ASCIInumbersTheory.toString_11] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  qmatch_asmsub_abbrev_tac `step_inst_base alloc s = OK u` >>
  `exec_alloca alloc s (n2w nb:bytes32) = OK u` by
    fs[Abbr `alloc`, step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def] >>
  `allocas_from lo a` by
    (drule_all (INST_TYPE [alpha |-> ``:256``] exec_alloca_preserves_allocas_from) >>
     simp[IgnAsm `u = _`]) >>
  `alloca_inv s` by fs[stmt_state_rel_def] >>
  `alloca_next_valid u` by metis_tac[abiPathAllocInvTheory.step_inst_base_alloca_inv, alloca_inv_def] >>
  `MEM (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) (fn_insts func)` by fs[] >>
  `w2n d + 32*n <= a.vs_alloca_next` by
    (qunabbrev_tac `alloc` >> drule_all allocationPtrTheory.alloca_step_site >>
     disch_then (qx_choose_then `b` strip_assume_tac) >>
     `d = n2w b` by
       (qpat_assum `lookup_var root a = SOME d` mp_tac >>
        qpat_assum `eval_operand (Var root) u = SOME (n2w b)` mp_tac >>
        qpat_assum `a = _` (fn th => PURE_REWRITE_TAC[th]) >>
        simp[NoAsms, eval_operand_def, lookup_var_def] >> rpt strip_tac >>
        metis_tac[optionTheory.SOME_11]) >>
     `b < dimword (:256)` by decide_tac >>
     `w2n d = b` by (qpat_assum `d = n2w b` SUBST1_TAC >> simp[w2n_n2w]) >>
     simp[IgnAsm `u = _`, IgnAsm `d = _`] >> irule alloca_region_below_frontier >>
     simp[IgnAsm `u = _`] >> qexistsl [`sa.cs_next_id`, `b`, `nb`] >>
     simp[IgnAsm `u = _`]) >>
  `compile_word_copy_loop src (Var root) n loc LocMemory F sm = (lab,sb)` by
    fs[compile_slot_to_memory_def] >>
  qabbrev_tac `qt = mode_step_taint retaint alloc s u tn` >>
  `!op. op_taint qt op = op_taint tn0 op` by
    simp[Abbr `qt`, Abbr `alloc`, mode_step_taint_def, alloca_retaint_operand_frame] >>
  `op_taint qt src = {} /\ ptr_covers G0 qt root a (32*n)` by
    (conj_tac >- fs[] >> irule ptr_covers_frame >>
     qexistsl_tac [`G0`, `a`, `tn0`] >> fs[]) >>
  `lookup_var root a = SOME (n2w (w2n d))` by simp[] >>
  drule_all storage_copy_loop_origin_ptr_mode >>
  disch_then (qspecl_then [`retaint`, `explicit`, `PG`, `D`] strip_assume_tac) >>
  `ghost_sites_placed ctx G s ==> ghost_sites_placed ctx G0 a` by
    (strip_tac >> qunabbrev_tac `alloc` >>
     drule_then (qspecl_then [`ctx`, `G`, `PG`, `SUC s.vs_inst_idx`] mp_tac)
       (Q.GENL [`ctx`, `G`, `PG`, `j`] ghost_sites_placed_alloca) >>
     simp[IgnAsm `u = _`]) >>
  qexistsl [`root`, `d`, `a`, `G0`, `qt`, `Gf`, `tnf`, `t`, `sm`, `buf`, `u`, `cv`, `ds`] >>
  qpat_assum `gas_origin_ptr_path retaint _ (s,G,tn) _ _` mp_tac >>
  simp[Abbr `qt`, Abbr `alloc`] >> fs[] >> metis_tac[]
QED

Theorem unwrap_ensure_slot_origin_execution_mode:
  (loc = LocStorage \/ loc = LocTransient) /\
  compile_ensure_in_memory src loc nb n ctor imm sa = (op,sb) /\
  fn_has_code sa sb func /\ stmt_state_rel H ctx func cenv cx es s /\
  nb < dimword (:256) /\ 32*n <= nb /\ n < 2**256 /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ allocas_from lo s /\ lo <= s.vs_alloca_next /\
  alloca_history func s /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!x. src = Var x ==> not_fresh_at sa x) /\
  eval_operand src s = SOME p /\ op_taint tn src = {} ==>
  ?root d a G0 tn0 Gf tnf t sm buf u.
    fn_has_code sa sm func /\ fn_has_code sm sb func /\
    u = update_var root d (buffer_allocation_fields s sa.cs_next_id nb) /\
    step_inst_base (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s = OK u /\
    a = u with vs_inst_idx := SUC s.vs_inst_idx /\
    G0 = step_prov PG G (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) u /\
    tn0 = mode_step_taint retaint (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s u tn /\
    op = Var root /\ d = n2w (buffer_allocation_base s sa.cs_next_id) /\
    compile_alloc_buffer nb sa = (buf,sm) /\ buf.buf_operand = Var root /\
    gas_origin_ptr_path retaint (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK a,G0,tn0) /\
    gas_origin_ptr_path retaint (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>,lo,explicit,ctx,func,PG) (a,G0,tn0) [] (OK t,Gf,tnf) /\
    gas_origin_ptr_path retaint (<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tnf) /\
    t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
    (n <> 1 ==> ?cv ds.
      toplevel_copy_inv cv ds root src loc p (w2n d) n a G0 tn0 n Gf tnf t /\
      (!x. not_fresh_at sm x ==> ~MEM x ds) /\ ~t.vs_halted) /\
    (n = 1 ==>
      t = (mstore (w2n d) (slot_copy_word (if loc=LocStorage then SLOAD else TLOAD) a p)
        (update_var (STRING #"%" (toString sm.cs_next_var))
          (slot_copy_word (if loc=LocStorage then SLOAD else TLOAD) a p) a)
            with vs_inst_idx := LENGTH sb.cs_current_insts) /\
      tnf.t_mem = (tn0.t_mem DIFF {j | w2n d <= j /\ j < w2n d+32}) UNION
        {w2n d+k | k IN key_taint (if loc=LocStorage then tn0.t_stor else tn0.t_trans) p} /\
      tnf.t_stor = tn0.t_stor /\ tnf.t_trans = tn0.t_trans /\ tnf.t_imm = tn0.t_imm /\
      (!x. x <> STRING #"%" (toString sm.cs_next_var) ==>
         FLOOKUP Gf x = FLOOKUP G0 x /\ op_taint tnf (Var x) = op_taint tn0 (Var x))) /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf t)
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  Cases_on `n=1`
  >- (qpat_x_assum `n=1` SUBST_ALL_TAC >>
      `32 <= nb` by fs[] >>
      drule_all (Q.SPEC `retaint` unwrap_ensure_slot_origin_single_mode) >>
      disch_then (qspecl_then [`retaint`, `explicit`, `PG`, `G`,
        `<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>`]
        strip_assume_tac) >>
      `alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next` by
        (mp_tac (Q.INST [`n` |-> `1`] bodyFullUnwrapSlotOriginTheory.unwrap_ensure_slot_origin_execution) >>
         impl_tac >- simp[] >>
         disch_then (qx_choosel_then [`r'`, `d'`, `a'`, `G0'`, `tn0'`, `Gf'`, `tnf'`,
           `t'`, `sm'`, `buf'`, `u'`] strip_assume_tac) >>
         `sm' = sm /\ r' = root /\ d' = d` by fs[] >>
         `u' = u /\ a' = a` by fs[] >> `t' = t` by gvs[] >>
         qpat_x_assum `t' = t` SUBST_ALL_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
      drule_all gas_origin_ptr_path_trans >> strip_tac >>
      qexistsl [`root`, `d`, `a`, `G0`, `tn0`, `Gf`, `tnf`, `t`, `sm`, `buf`, `u`] >>
      asm_rewrite_tac[] >> simp[]) >>
  drule_all unwrap_ensure_slot_origin_loop_mode >>
  disch_then (qspecl_then [`retaint`, `explicit`, `PG`, `G`,
    `<| d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {} |>`]
    strip_assume_tac) >>
  `alloca_history func a` by (drule_all unwrap_alloc_origin_history >> simp[]) >>
  `copy_static t = copy_static a` by
    (qpat_x_assum `toplevel_copy_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[toplevel_copy_inv_def, storage_copy_inv_def, copy_prefix_def]) >>
  drule copy_static_fields >> strip_tac >>
  `alloca_history func t` by
    (drule_all ensure_slot_memory_loop_code >> strip_tac >>
     drule_all compile_slot_to_memory_boundary >> strip_tac >>
     irule allocaHistoryTheory.alloca_history_jump >> simp[] >> qexists_tac `a` >> simp[]) >>
  `s.vs_alloca_next <= t.vs_alloca_next` by
    (`exec_alloca (mk_inst sa.cs_next_id ALLOCA [Lit (n2w nb)] [root]) s
          (n2w nb:bytes32) = OK u` by
       fs[step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def] >>
     drule exec_alloca_alloca_next_mono >> simp[IgnAsm `u = _`]) >>
  drule_all gas_origin_ptr_path_trans >> strip_tac >>
  qexistsl [`root`, `d`, `a`, `G0`, `tn0`, `Gf`, `tnf`, `t`, `sm`, `buf`, `u`] >>
  asm_rewrite_tac[] >> simp_tac bool_ss [] >>
  qexistsl [`cv`, `ds`] >>
  qpat_x_assum `toplevel_copy_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  qpat_x_assum `~t.vs_halted` mp_tac >> simp[]
QED
