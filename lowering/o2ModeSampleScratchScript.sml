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
     simp[Once step_inst_base_def, exec_write2_def, eval_operand_def,
       lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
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
