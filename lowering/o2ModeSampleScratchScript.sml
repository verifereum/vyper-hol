Theory o2ModeSampleScratch
Ancestors
  fragGasOriginPtr fragGasSeqPtr fragGasSeqAbort ptrSafeRun ptrDiscipline
  venomInst venomExecSemantics venomState venomInstProofs instIdxIndep
  memSafeRun ghostPcTransportPtr fragExec fragExecPtr
  exprPtrUnwrapAllocation bodyFullHashKeccakFixed
  gasOutcomeFull gasOutcomeFullMods gasExemptCert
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
