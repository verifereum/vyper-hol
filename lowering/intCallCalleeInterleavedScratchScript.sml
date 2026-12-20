Theory intCallCalleeInterleavedScratch
Ancestors
  intCallCallee intCallPrologueScratch loweringStateRelDefs
  exprLoweringProps compileEnv ptrDiscipline fragGasOriginPtr fragExec
  venomState venomInst venomWf venomMemDefs list finite_map pred_set words

Theorem scratch_slot_floor[local]:
  allocas_from f0 s /\ f0 <= s.vs_alloca_next /\
  (!aid r. FLOOKUP s.vs_allocas aid = SOME r ==> FLOOKUP u.vs_allocas aid = SOME r) /\
  (!aid b sz. FLOOKUP u.vs_allocas aid = SOME (b,sz) /\
    FLOOKUP s.vs_allocas aid = NONE ==> s.vs_alloca_next <= b) ==>
  allocas_from f0 u
Proof
  simp[allocas_from_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `FLOOKUP s.vs_allocas aid`
  >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
  Cases_on `x` >> metis_tac[optionTheory.SOME_11, pairTheory.PAIR_EQ]
QED

(* The counted RETPC state supplies the unused allocation ID at the cut. *)
Theorem intcall_callee_optional_scratch_frame:
  mat_inv func ce2 env pre s f0 mr /\ fn_has_code pre after func /\
  fn_inst_ids_distinct func /\
  alloca_room ctx func s /\ fmp_room ctx func s /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = pre.cs_current_bb /\
  s.vs_inst_idx = LENGTH pre.cs_current_insts /\
  (after = pre \/ ?n b. compile_alloc_buffer n pre = (b,after)) ==>
  ?u G' tn'.
    alloca_inv u /\
    (!i w b sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
      i.inst_operands = [Lit w] /\ FLOOKUP u.vs_allocas i.inst_id = SOME (b,sz) ==>
      sz = w2n w) /\
    u with <|vs_vars := s.vs_vars; vs_allocas := s.vs_allocas;
             vs_alloca_next := s.vs_alloca_next; vs_inst_idx := s.vs_inst_idx|> = s /\
    allocas_from lo u /\ s.vs_alloca_next <= u.vs_alloca_next /\
    allocas_from f0 u /\ f0 <= u.vs_alloca_next /\
    alloca_room ctx func u /\ fmp_room ctx func u /\ ~u.vs_halted /\
    u.vs_current_bb = after.cs_current_bb /\ u.vs_inst_idx = LENGTH after.cs_current_insts /\
    fresh_vars_wrt after u /\
    (!aid r. FLOOKUP s.vs_allocas aid = SOME r ==> FLOOKUP u.vs_allocas aid = SOME r) /\
    (!aid b sz. FLOOKUP u.vs_allocas aid = SOME (b,sz) /\
        FLOOKUP s.vs_allocas aid = NONE ==> s.vs_alloca_next <= b) /\
    (!x. not_fresh_at pre x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!i. i IN tn'.t_mem <=>
         i IN tn.t_mem \/ (s.vs_alloca_next <= i /\ i < u.vs_alloca_next)) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G',tn')
Proof
  pure_rewrite_tac[mat_inv_def] >> rpt strip_tac
  >- (qexistsl_tac [`s`,`G`,`tn`] >>
      simp[venom_state_component_equality, gas_origin_ptr_path_rules, allocas_from_def] >>
      metis_tac[optionTheory.NOT_SOME_NONE]) >>
  `pre.cs_next_id NOTIN FDOM s.vs_allocas` by
    (strip_tac >> first_x_assum drule >> decide_tac) >>
  drule_all intcall_callee_scratch_joint >>
  disch_then (qspecl_then [`tn`,`retaint`,`PG`,`G`] (qx_choose_then `u`
    (qx_choose_then `G'` (qx_choose_then `tn'` strip_assume_tac)))) >>
  qexistsl_tac [`u`,`G'`,`tn'`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule scratch_slot_floor >> qexists_tac `s` >>
      pure_rewrite_tac[allocas_from_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- decide_tac >>
  simp[]
QED
