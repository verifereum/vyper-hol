(* The count-bound comparison threads one deterministic ghost. *)
Theory decoderCountComparisonCorePtr
Ancestors ghostPcTransportPtr fragGasSeqPtr unitTransformDefs fragGasOriginPtr instMemFrontier memSafeRun wordLoadStorePtr decoderSetupStepPtr decoderNavigationPtr
  calldataClampPtr typedCopyPtr bodyPtrDefs compileEnv loweringStateRelDefs emitHelper venomInst
  venomExecSemantics venomState words list rich_list arithmetic finite_map
  ptrDiscipline ptrSafeRun venomInstProofs codegenRel contextCodegenRel
  emitHelperProps exprLoweringProps fragExec decoderGhostFramePtr
  abiDecoderContract entryDispatchPtr instIdxIndep fragExecPtr

Theorem emit_count_comparison_endpoint_ptr_origin_core_joint:
  !src bound sa out sb s t a G tn cx ctx PG R.
  emit_op GT [src; Lit bound] sa = (out,sb) /\
  eval_operand src s = SOME a /\ op_taint tn src = {} /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u.
    (!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
      !k. inst_seq_ptr F D lower ctx' func PG G tn (emitted_insts sa sb)
        (s with vs_inst_idx := k) HG u) /\
    (!D lower explicit ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
      s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
    frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\
        v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    op_taint u out = {} /\ op_prov HG out = NONE /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (?vars. t = s with vs_vars := vars) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt gen_tac >> strip_tac >>
  drule emitted_insts_emit_op >> strip_tac >> gvs[] >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    (drule emit_op_same_blocks >> simp[same_blocks_def]) >>
  qabbrev_tac `out = "%" ++ toString sa.cs_next_var` >>
  qabbrev_tac `inst = mk_inst sa.cs_next_id GT [src; Lit bound] [out]` >>
  `step_inst_base inst s =
     OK (update_var out (bool_to_word (w2n a > w2n bound)) s)` by
    (simp[Abbr `inst`] >> irule step_GT >> simp[eval_operand_def]) >>
  `t = update_var out (bool_to_word (w2n a > w2n bound)) s` by
    (qpat_x_assum `run_inst_seq _ s = OK t` mp_tac >>
     qpat_x_assum `step_inst_base inst s = _` mp_tac >>
     simp[Abbr `inst`, Abbr `out`, run_inst_seq_def] >>
     metis_tac[]) >>
  `step_inst_base inst s = OK t` by metis_tac[] >>
  `!D lower fuel ctx' fn. allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) ==>
    ptr_inst_ok D lower fuel ctx' fn G tn inst s` by
    (rpt strip_tac >>
     `op_taint tn (Lit bound) = {}` by simp[op_taint_def] >>
     qpat_x_assum `step_inst_base inst s = OK t` mp_tac >>
     simp[ptr_inst_ok_def, access_ok_def, taint_ok_def,
       Abbr `inst`, mk_inst_def, step_inst_non_invoke,
       source_memory_write_ranges_def, source_memory_read_ranges_def,
       update_var_def] >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> x <> out` by
    (simp[not_fresh_at_def, Abbr `out`] >> metis_tac[LESS_EQ_REFL]) >>
  qabbrev_tac `HG = step_prov PG G inst t` >>
  qabbrev_tac `u = step_taint inst s t tn` >>
  `frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R` by
    (irule ptr_fragment_step >>
     simp[Abbr `inst`, mk_inst_def, is_terminator_def] >>
     rpt strip_tac >>
     qexists_tac `update_var out (bool_to_word (w2n a > w2n bound)) s` >>
     simp[Abbr `HG`, Abbr `u`] >>
     `allocas_from 0 s` by simp[allocas_from_def] >>
     gvs[update_var_def, mk_inst_def, Abbr `out`] >> metis_tac[]) >>
  `!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s` by
    (rpt gen_tac >> strip_tac >>
     `!fuel. ptr_inst_ok D lower fuel ctx' func G tn inst s` by metis_tac[] >>
     irule setup_instruction_continuation >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >>
     simp[Abbr `HG`, Abbr `u`, Abbr `inst`, Abbr `out`, mk_inst_def,
       is_terminator_def, update_var_def]) >>
  `!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
    !k. inst_seq_ptr F D lower ctx' func PG G tn (emitted_insts sa sb)
      (s with vs_inst_idx := k) HG u` by
    (rpt gen_tac >> strip_tac >> gen_tac >>
     `step_inst_base inst (s with vs_inst_idx := k) = OK (t with vs_inst_idx := k)` by
       simp[step_inst_inst_idx_indep, exec_result_map_def, Abbr `inst`, mk_inst_def, is_terminator_def] >>
     `!fuel. ptr_inst_ok D lower fuel ctx' func G tn inst (s with vs_inst_idx := k)` by
       (gen_tac >>
        `op_taint tn (Lit bound) = {}` by simp[op_taint_def] >>
        simp[ptr_inst_ok_def, access_ok_def, taint_ok_def,
          Abbr `inst`, mk_inst_def, step_inst_non_invoke,
          source_memory_write_ranges_def, source_memory_read_ranges_def,
          update_var_def, allocas_from_def] >> gvs[allocas_from_def] >> metis_tac[]) >>
     `emitted_insts sa sb = [inst]` by simp[Abbr `inst`, Abbr `out`] >>
     qpat_x_assum `emitted_insts sa sb = [mk_inst _ _ _ _]` kall_tac >>
     simp[inst_seq_ptr_def, Abbr `HG`, Abbr `u`] >> gvs[]) >>
  qexistsl_tac [`HG`,`u`] >>
  conj_tac >-
    (qpat_x_assum `emitted_insts sa sb = _`
      (fn eq => first_assum (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >>
     `ptr_inst_ok D lower 0 ctx' func G tn inst s` by
       (first_assum irule >> simp[]) >>
     `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
     simp[NoAsms, Abbr `HG`, Abbr `u`] >>
     `LENGTH sa.cs_current_insts + 1 = SUC s.vs_inst_idx` by simp[ADD1] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     irule navigation_instruction_origin >> goal_assum (drule_at Any) >>
     simp[Abbr `inst`, mk_inst_def, is_terminator_def,
       unitTransformDefsTheory.inst_mem_below_frontier_def, inst_dload_in_section_def,
       source_memory_write_ranges_def, source_memory_read_ranges_def, Abbr `out`] >>
     qexistsl_tac [`sa`,`sb`] >> simp[mk_inst_def]) >>
  simp[] >>
  simp[Abbr `HG`, Abbr `u`, Abbr `inst`, Abbr `out`,
    lookup_var_def,
    op_prov_def, step_prov_def, out_prov_def, set_prov_def,
    op_taint_def, step_taint_def, out_taint_def, set_var_taint_def,
    FLOOKUP_UPDATE, FLOOKUP_DRESTRICT, mk_inst_def,
    mem_taint_def, new_site_bytes_def, step_writes_def,
    written_taint_def, store_taint_def, imm_taint_def, adopt_reset_def,
    update_var_def, source_memory_write_ranges_def, range_bytes_def,
    pred_setTheory.EXTENSION, FDOM_DRESTRICT, SF CONJ_ss] >>
  simp[FLOOKUP_DEF, SF CONJ_ss] >>
  conj_tac >- (qexists_tac `t.vs_vars` >> simp[update_var_def]) >>
  qpat_x_assum `!x. not_fresh_at sa x ==> _` (assume_tac o SRULE []) >>
  gen_tac >> disch_tac >>
  `x <> STRING #"%" (toString sa.cs_next_var)` by metis_tac[] >>
  simp[FLOOKUP_DEF, SF CONJ_ss]
QED

Theorem emit_count_comparison_endpoint_ptr_origin_core:
  !src bound sa out sb s t a G tn cx ctx PG R.
  emit_op GT [src; Lit bound] sa = (out,sb) /\
  eval_operand src s = SOME a /\ op_taint tn src = {} /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u. (!D lower explicit ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
      s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
    frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\
        v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    op_taint u out = {} /\ op_prov HG out = NONE /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (?vars. t = s with vs_vars := vars) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all emit_count_comparison_endpoint_ptr_origin_core_joint >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`,`u`] >> simp[] >> metis_tac[]
QED

Theorem emit_count_comparison_endpoint_joint_core:
  !src bound sa out sb s t a G tn cx ctx PG R.
  emit_op GT [src; Lit bound] sa = (out,sb) /\
  eval_operand src s = SOME a /\ op_taint tn src = {} /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u.
    (!D lower ctx' func. allocas_from lower s /\ ~ctx_has_dalloca ctx' ==>
      !k. inst_seq_ptr F D lower ctx' func PG G tn (emitted_insts sa sb)
        (s with vs_inst_idx := k) HG u) /\
    (!D lower explicit ctx' func.
      ~s.vs_halted /\ fn_has_code sa sb func /\ allocas_from lower s /\
      lower <= s.vs_alloca_next /\ ~ctx_has_dalloca ctx' /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
    frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\
        v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    op_taint u out = {} /\ op_prov HG out = NONE /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (?vars. t = s with vs_vars := vars) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all emit_count_comparison_endpoint_ptr_origin_core_joint >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`,`u`] >> simp[] >> metis_tac[]
QED

Theorem emit_count_comparison_endpoint_ptr_core:
  !src bound sa out sb s t a G tn cx ctx PG R.
  emit_op GT [src; Lit bound] sa = (out,sb) /\
  eval_operand src s = SOME a /\ op_taint tn src = {} /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u. frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\
        v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    op_taint u out = {} /\ op_prov HG out = NONE /\
    u.t_mem = tn.t_mem /\ u.t_stor = tn.t_stor /\
    u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    (?vars. t = s with vs_vars := vars) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ ~ctx_has_dalloca ctx' /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all emit_count_comparison_endpoint_ptr_origin_core >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`,`u`] >> simp[] >> metis_tac[]
QED
