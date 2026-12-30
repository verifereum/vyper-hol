(* Supplied-success allocation endpoint with the same ghost continuation. *)
Theory decoderBudgetAllocaCorePtr
Ancestors decoderNavigationPtr fragGasOriginPtr instMemFrontier memSafeRun codegenRel contextCodegenRel wordLoadStorePtr ptrSafetyTransport decoderSetupStepPtr
  decoderGhostFramePtr
  abiDecoderIndexInit abiDecoderAllocation allocationPtr typedCopyPtr fragExecPtr
  bodyPtrDefs ptrDiscipline ptrSafeRun compileEnv loweringStateRelDefs context emitHelper emitHelperProps
  loweringHalt localPtrsProps exprLoweringProps venomExecSemantics venomMemProps venomState venomInst finite_map
  words list rich_list arithmetic pred_set instIdxIndep

Theorem budget_alloca_observations:
  abi_decoder_budget first last b cap s /\ id IN abi_decoder_ids first last /\
  step_inst_base (mk_inst id ALLOCA [Lit 32w] [out]) s = OK t ==>
  ?p. lookup_var out t = SOME (n2w p) /\ b <= p /\ p + 32 <= b + cap /\
    p + 32 < dimword (:256) /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_halted = s.vs_halted /\
    ptr_covers (step_prov PG G (mk_inst id ALLOCA [Lit 32w] [out]) t)
      (step_taint (mk_inst id ALLOCA [Lit 32w] [out]) s t tn) out t 32 /\
    (step_taint (mk_inst id ALLOCA [Lit 32w] [out]) s t tn).t_stor = tn.t_stor /\
    (step_taint (mk_inst id ALLOCA [Lit 32w] [out]) s t tn).t_trans = tn.t_trans /\
    (!x. x <> out ==> lookup_var x t = lookup_var x s /\
      FLOOKUP (step_prov PG G (mk_inst id ALLOCA [Lit 32w] [out]) t) x = FLOOKUP G x /\
      op_taint (step_taint (mk_inst id ALLOCA [Lit 32w] [out]) s t tn) (Var x) =
        op_taint tn (Var x))
Proof
  strip_tac >>
  `exec_alloca (mk_inst id ALLOCA [Lit 32w] [out]) s (32w:bytes32) = OK t` by
    (qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
     simp[step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def]) >>
  drule abi_decoder_alloca32 >>
  disch_then (qspecl_then [`out`, `mk_inst id ALLOCA [Lit 32w] [out]`] mp_tac) >>
  simp[mk_inst_def] >> strip_tac >> gvs[] >>
  `p + 32 < dimword (:256)` by
    (drule abi_decoder_budget_word_bound >> decide_tac) >>
  qexists_tac `p` >> simp[] >>
  Cases_on `FLOOKUP s.vs_allocas id`
  >- (`s.vs_alloca_next + 32 < dimword (:256)` by
        (drule_all abi_decoder_missing_credit >> strip_tac >>
         qpat_x_assum `abi_decoder_budget first last b cap s` mp_tac >>
         simp_tac bool_ss [abi_decoder_budget_def] >> strip_tac >> decide_tac) >>
      `32 < dimword (:256)` by simp[] >>
      drule_all fresh_alloca_ptr_covers >>
      disch_then (qspecl_then [`PG`,`G`,`tn`,`out`,`32`] strip_assume_tac) >>
      drule_all fresh_alloca_ghost >>
      disch_then (qspecl_then [`PG`,`G`,`tn`] strip_assume_tac) >>
      drule step_alloca_fresh >> disch_then (qspec_then `32` mp_tac) >>
      simp[] >> disch_then (qspec_then `out` mp_tac) >>
      strip_tac >> gvs[mk_inst_def] >>
      gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def]) >>
  rename1 `FLOOKUP s.vs_allocas id = SOME site` >> PairCases_on `site` >>
  `site1 = 32 /\ site0 + 32 < dimword (:256)` by
    (qpat_x_assum `abi_decoder_budget first last b cap s` mp_tac >>
     simp_tac bool_ss [abi_decoder_budget_def] >> strip_tac >>
     qpat_x_assum `!id off sz. _ ==> sz = 32 /\ _` drule >> disch_then drule >> strip_tac >> decide_tac) >>
  gvs[] >> drule reused_alloca_step >> disch_then (qspec_then `out` mp_tac) >>
  strip_tac >> gvs[] >>
  drule_all reused_alloca_ptr_covers >>
  disch_then (qspecl_then [`out`,`PG`,`G`,`tn`,`out`,`32`] strip_assume_tac) >>
  drule reused_alloca_ghost >>
  disch_then (qspecl_then [`out`,`PG`,`G`,`tn`] strip_assume_tac) >>
  gvs[mk_inst_def] >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE, op_taint_def]
QED

Theorem budget_alloca_mem_difference:
  abi_decoder_budget first last b cap s /\ id IN abi_decoder_ids first last /\
  step_inst_base (mk_inst id ALLOCA [Lit 32w] [out]) s = OK t /\
  lookup_var out t = SOME (n2w p) /\ p + 32 < dimword (:256) ==>
  (step_taint (mk_inst id ALLOCA [Lit 32w] [out]) s t tn).t_mem DIFF
    {a | p <= a /\ a < p + 32} = tn.t_mem DIFF {a | p <= a /\ a < p + 32}
Proof
  strip_tac >>
  `32 < dimword (:256)` by simp[] >>
  Cases_on `FLOOKUP s.vs_allocas id`
  >- (`s.vs_alloca_next + 32 < dimword (:256)` by
        (drule_all abi_decoder_missing_credit >> strip_tac >>
         qpat_x_assum `abi_decoder_budget first last b cap s` mp_tac >>
         simp_tac bool_ss [abi_decoder_budget_def] >> strip_tac >> decide_tac) >>
      drule_all fresh_alloca_ghost >>
      disch_then (qspecl_then [`ARB`,`FEMPTY`,`tn`] strip_assume_tac) >>
      drule step_alloca_fresh >> disch_then (qspec_then `32` mp_tac) >>
      simp[] >> disch_then (qspec_then `out` mp_tac) >> strip_tac >>
      gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      `s.vs_alloca_next < dimword (:256)` by decide_tac >>
      simp[] >> SET_TAC[]) >>
  rename1 `FLOOKUP s.vs_allocas id = SOME site` >> PairCases_on `site` >>
  `site1 = 32` by
    (qpat_x_assum `abi_decoder_budget first last b cap s` mp_tac >>
     simp_tac bool_ss [abi_decoder_budget_def] >> metis_tac[]) >>
  gvs[] >> drule reused_alloca_step >> disch_then (qspec_then `out` mp_tac) >>
  strip_tac >> gvs[] >> drule reused_alloca_ghost >>
  disch_then (qspecl_then [`out`,`ARB`,`FEMPTY`,`tn`] strip_assume_tac) >>
  gvs[]
QED

Theorem budget_alloca_endpoint_exact_ptr_origin_core:
  emit_op ALLOCA [Lit 32w] sa = (ip,sb) /\
  abi_decoder_budget first last b cap s /\ sa.cs_next_id IN abi_decoder_ids first last /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u q p. (!D lower explicit ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\
      (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      ~s.vs_halted /\ lower <= s.vs_alloca_next /\
      s.vs_current_bb = sa.cs_current_bb /\
      s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u)) /\
    ip = Var q /\ lookup_var q t = SOME (n2w p) /\
    b <= p /\ p + 32 <= b + cap /\ p + 32 < dimword (:256) /\
    ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) 32 /\
    frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    u.t_mem DIFF {a | p <= a /\ a < p + 32} =
      tn.t_mem DIFF {a | p <= a /\ a < p + 32} /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s)
Proof
  strip_tac >> drule emitted_insts_emit_op >> strip_tac >>
  qpat_x_assum `run_inst_seq _ _ = _` mp_tac >>
  simp[run_inst_seq_def, AllCaseEqs()] >> strip_tac >>
  `sb.cs_next_id = sa.cs_next_id + 1 /\ sb.cs_current_bb = sa.cs_current_bb` by
    (qpat_x_assum `emit_op _ _ _ = _` mp_tac >>
     simp[emit_op_def, fresh_var_def, fresh_id_def, emit_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >> strip_tac >> gvs[]) >>
  drule_all budget_alloca_observations >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `ptr_covers HG u q t 32` >>
  `u.t_imm = tn.t_imm` by
    simp[Abbr `u`, step_taint_def, imm_taint_def, mk_inst_def] >>
  `u.t_mem DIFF {a | p <= a /\ a < p + 32} =
   tn.t_mem DIFF {a | p <= a /\ a < p + 32}` by
    (simp[Abbr `u`] >> irule budget_alloca_mem_difference >>
     metis_tac[]) >>
  qexistsl_tac [`HG`,`u`,`p`] >>
  conj_tac >-
    (rpt gen_tac >> strip_tac >>
     simp_tac pure_ss [Abbr `HG`, Abbr `u`] >>
     `LENGTH sb.cs_current_insts = SUC s.vs_inst_idx` by simp[] >>
     `LENGTH sa.cs_current_insts + 1 = SUC s.vs_inst_idx` by simp[ADD1] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     irule navigation_instruction_origin >>
     simp[mk_inst_def, is_terminator_def, inst_dload_in_section_def] >>
     conj_tac >- (irule below_frontier_no_ranges >> simp[mk_inst_def]) >>
     conj_tac >- (qexistsl_tac [`sa`,`sb`] >> simp[mk_inst_def]) >>
     irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[GSYM mk_inst_def, ptr_inst_ok_alloca]) >>
  simp[] >>
  conj_tac
  >- (irule ptr_fragment_step >> simp[mk_inst_def, is_terminator_def] >>
      rpt strip_tac >> gvs[] >> qexists_tac `t` >> simp[] >>
      simp[Abbr `HG`, Abbr `u`] >>
      gvs[GSYM mk_inst_def] >> metis_tac[ptr_inst_ok_alloca]) >>
  conj_tac
  >- (rpt strip_tac >>
      `x <> q` by (fs[not_fresh_at_def, Abbr `q`] >> metis_tac[LESS_EQ_REFL]) >>
      first_x_assum drule >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  irule setup_instruction_continuation >>
  qexistsl_tac [`HG`, `mk_inst sa.cs_next_id ALLOCA [Lit 32w] [q]`, `sa`, `sb`, `t`, `u`] >>
  simp[Abbr `HG`, Abbr `u`, is_terminator_def] >>
  gen_tac >> irule ptr_inst_ok_lower_bound_transport >> simp[] >>
  qexists_tac `0` >> simp[ptr_inst_ok_alloca]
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
     irule (Q.INST [`retaint` |-> `T`] navigation_instruction_origin_mode) >>
     simp[mk_inst_def, is_terminator_def, inst_dload_in_section_def] >>
     conj_tac >- (irule below_frontier_no_ranges >> simp[mk_inst_def]) >>
     conj_tac >- (qexistsl_tac [`sa`,`sb`] >> simp[mk_inst_def]) >>
     irule ptr_inst_ok_lower_bound_transport >> simp[] >>
     qexists_tac `0` >> simp[GSYM mk_inst_def, ptr_inst_ok_alloca]) >>
  simp[] >> rpt strip_tac >>
  `x <> q` by (fs[not_fresh_at_def, Abbr `q`] >> metis_tac[LESS_EQ_REFL]) >>
  qpat_x_assum `!x. x <> q ==> _` drule >> simp[op_taint_def]
QED

Theorem budget_alloca_endpoint_exact_ptr_core:
  emit_op ALLOCA [Lit 32w] sa = (ip,sb) /\
  abi_decoder_budget first last b cap s /\ sa.cs_next_id IN abi_decoder_ids first last /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u q p. ip = Var q /\ lookup_var q t = SOME (n2w p) /\
    b <= p /\ p + 32 <= b + cap /\ p + 32 < dimword (:256) /\
    ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) 32 /\
    frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    u.t_mem DIFF {a | p <= a /\ a < p + 32} =
      tn.t_mem DIFF {a | p <= a /\ a < p + 32} /\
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
  drule_all budget_alloca_endpoint_exact_ptr_origin_core >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`,`u`,`q`,`p`] >> simp[] >> metis_tac[]
QED

Theorem budget_alloca_endpoint_exact_joint_core:
  emit_op ALLOCA [Lit 32w] sa = (ip,sb) /\
  abi_decoder_budget first last b cap s /\ sa.cs_next_id IN abi_decoder_ids first last /\
  run_inst_seq (emitted_insts sa sb) s = OK t ==>
  ?HG u q p. ip = Var q /\ lookup_var q t = SOME (n2w p) /\
    b <= p /\ p + 32 <= b + cap /\ p + 32 < dimword (:256) /\
    ptr_covers HG u q (t with vs_inst_idx := SUC s.vs_inst_idx) 32 /\
    frag_exec_ptr H cx ctx PG sa sb
      (\g z v. g = G /\ z = tn /\ v = s)
      (\g z v. g = HG /\ z = u /\ v = (t with vs_inst_idx := SUC s.vs_inst_idx)) R /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    u.t_mem DIFF {a | p <= a /\ a < p + 32} =
      tn.t_mem DIFF {a | p <= a /\ a < p + 32} /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP HG x = FLOOKUP G x /\ op_taint u (Var x) = op_taint tn (Var x)) /\
    (!D lower ctx' func.
      fn_has_code sa sb func /\ allocas_from lower s /\ (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
      (!fuel. ptr_safe_run F D lower fuel ctx' func PG HG u
        (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
      !fuel. ptr_safe_run F D lower fuel ctx' func PG G tn s) /\
    (!D lower explicit ctx' func.
      ~s.vs_halted /\ fn_has_code sa sb func /\ allocas_from lower s /\ lower <= s.vs_alloca_next /\
      (ctx_has_dalloca ctx' ==> allocas_below_fmp s) /\
      s.vs_current_bb = sa.cs_current_bb /\
      s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
      gas_origin_ptr_path F (D,lower,explicit,ctx',func,PG) (s,G,tn) []
        (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),HG,u))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all budget_alloca_endpoint_exact_ptr_origin_core >>
  disch_then (strip_assume_tac o SPEC_ALL) >>
  qexistsl_tac [`HG`,`u`,`q`,`p`] >> simp[] >> metis_tac[]
QED
