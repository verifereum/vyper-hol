Theory intCallPrologueScratch
Ancestors
  compileEnv context fragExec fragExecMem intCallCallee exprLoweringProps
  abiBufferAllocationCode allocationPtr compileAllocaProvenance
  loweringStateRelDefs exprPtrUnwrapAllocation ptrDiscipline
  fragGasOriginPtr fragGasOriginPtrLoop fragGasSeqPtr localPtrsProps
  venomExecSemantics venomState venomInst venomWf venomMemDefs venomMemProofs
  emitHelper list finite_map pred_set words

Theorem intcall_callee_scratch_joint:
  compile_alloc_buffer n sa = (buf,sb) /\ fn_has_code sa sb func /\
  alloca_room ctx func s /\ fmp_room ctx func s /\
  sa.cs_next_id NOTIN FDOM s.vs_allocas /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  alloca_inv s /\ fn_inst_ids_distinct func /\
  (!i w b sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
    i.inst_operands = [Lit w] /\ FLOOKUP s.vs_allocas i.inst_id = SOME (b,sz) ==>
    sz = w2n w) ==>
  ?u G' tn'.
    alloca_inv u /\
    (!i w b sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
      i.inst_operands = [Lit w] /\ FLOOKUP u.vs_allocas i.inst_id = SOME (b,sz) ==>
      sz = w2n w) /\
    u with <|vs_vars := s.vs_vars; vs_allocas := s.vs_allocas;
             vs_alloca_next := s.vs_alloca_next; vs_inst_idx := s.vs_inst_idx|> = s /\
    allocas_from lo u /\ s.vs_alloca_next <= u.vs_alloca_next /\
    alloca_room ctx func u /\ fmp_room ctx func u /\ ~u.vs_halted /\
    u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    (fresh_vars_wrt sa s ==> fresh_vars_wrt sb u) /\
    (!aid r. FLOOKUP s.vs_allocas aid = SOME r ==> FLOOKUP u.vs_allocas aid = SOME r) /\
    (!aid b sz. FLOOKUP u.vs_allocas aid = SOME (b,sz) /\
        FLOOKUP s.vs_allocas aid = NONE ==> s.vs_alloca_next <= b) /\
    (!x. not_fresh_at sa x ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!i. i IN tn'.t_mem <=>
         i IN tn.t_mem \/ (s.vs_alloca_next <= i /\ i < u.vs_alloca_next)) /\
    !D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G',tn')
Proof
  strip_tac >> drule_then strip_assume_tac abiBufferAllocationCodeTheory.compile_alloc_buffer_code >>
  qabbrev_tac `out = STRING #"%" (toString sa.cs_next_var)` >>
  qabbrev_tac `w = (n2w n : 256 word)` >>
  qabbrev_tac `ins = mk_inst sa.cs_next_id ALLOCA [Lit w] [out]` >>
  `MEM ins (fn_insts func)` by
    (irule compileAllocaProvenanceTheory.fn_has_code_current_member >>
     goal_assum (drule_at Any) >> simp[Abbr `ins`, Abbr `out`, Abbr `w`]) >>
  `s.vs_alloca_next + w2n w < dimword (:256) /\
   alloca_room ctx func (s with <|vs_allocas := s.vs_allocas |+
     (sa.cs_next_id,(s.vs_alloca_next,w2n w)); vs_alloca_next := s.vs_alloca_next + w2n w|>)` by
    (qspecl_then [`func`,`s`,`ins`,`w`,`ctx`] mp_tac alloca_room_fresh >>
     `ins.inst_opcode = ALLOCA /\ ins.inst_operands = [Lit w] /\
      ins.inst_id = sa.cs_next_id` by simp[Abbr `ins`, mk_inst_def] >> simp[]) >>
  qabbrev_tac `t = update_var out (n2w s.vs_alloca_next) (s with <|
     vs_allocas := s.vs_allocas |+ (sa.cs_next_id,(s.vs_alloca_next,w2n w));
     vs_alloca_next := s.vs_alloca_next + w2n w|>)` >>
  `step_inst_base ins s = OK t` by
    (simp[Abbr `t`, Abbr `ins`, GSYM wordsTheory.n2w_w2n] >>
     qspecl_then [`sa.cs_next_id`, `w2n w`, `out`, `s`] mp_tac loweringHaltTheory.step_alloca_fresh >>
     simp[finite_mapTheory.FLOOKUP_DEF, wordsTheory.w2n_lt]) >>
  qabbrev_tac `u = t with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `exec_alloca ins s w = OK t` by
    simp[Abbr `ins`, Abbr `t`, mk_inst_def,
         venomExecSemanticsTheory.exec_alloca_def, finite_mapTheory.FLOOKUP_DEF] >>
  `fmp_room ctx func t` by
    (irule fmp_room_exec_alloca >> goal_assum (drule_at Any) >>
     simp[Abbr `ins`, mk_inst_def]) >>
  `fmp_room ctx func u` by
    (qspecl_then [`ctx`,`func`,`t`,`u`] mp_tac fmp_room_fields_cong >>
     simp[Abbr `u`]) >>
  `step_prov PG G ins t = G |+ (out,(s.vs_alloca_next,w2n w)) /\
   step_taint ins s t tn = tn with <| t_mem := tn.t_mem UNION
       {i | s.vs_alloca_next <= i /\ i < s.vs_alloca_next + w2n w};
       t_var := tn.t_var |+ (out,{}) |>` by
    (qspecl_then [`sa.cs_next_id`, `w2n w`, `out`, `s`, `t`, `PG`, `G`, `tn`] mp_tac
       allocationPtrTheory.fresh_alloca_ghost >>
     simp[wordsTheory.w2n_lt, finite_mapTheory.FLOOKUP_DEF, Abbr `ins`]) >>
  `mode_step_taint retaint ins s t tn = step_taint ins s t tn` by
    (Cases_on `retaint` >>
     simp[Abbr `ins`, Abbr `t`, mode_step_taint_def, alloca_retaint_def,
          mk_inst_def, update_var_def, FLOOKUP_UPDATE, range_bytes_def,
          taint_component_equality, EXTENSION] >>
     tautLib.TAUT_TAC) >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG) (s,G,tn) []
     (OK u,step_prov PG G ins t,step_taint ins s t tn)` by
    (`emitted_insts sa sb = [ins]` by simp[Abbr `ins`, Abbr `out`, Abbr `w`] >>
     rpt gen_tac >>
     `ptr_inst_ok D lo 0 ctx func G tn ins s` by
       (simp[Abbr `ins`] >> irule exprPtrUnwrapAllocationTheory.unwrap_alloc_ptr_check >>
        simp[] >> simp[Abbr `t`, update_var_def]) >>
     simp[NoAsms, Abbr `u`] >>
     irule fragGasOriginPtrLoopTheory.emitted_origin_ptr_path >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qexists_tac `sa` >>
     simp[emitHelperPropsTheory.inst_extends_def, run_inst_seq_def,
          fragExecMemTheory.run_inst_seq_mem_ok_last, fragGasSeqPtrTheory.inst_seq_ptr_def] >>
     simp[Abbr `ins`, mk_inst_def, is_terminator_def,
          instMemFrontierTheory.below_frontier_no_ranges,
          memSafeRunTheory.inst_dload_in_section_def] >>
     rpt strip_tac >> Cases_on `pre` >> gvs[]) >>
  `alloca_inv t` by metis_tac[allocaHistoryTheory.history_base_alloca_inv] >>
  `alloca_inv u` by simp[Abbr `u`, venomMemProofsTheory.alloca_inv_set_inst_idx] >>
  `!i v b sz. MEM i (fn_insts func) /\ i.inst_opcode = ALLOCA /\
    i.inst_operands = [Lit v] /\ FLOOKUP u.vs_allocas i.inst_id = SOME (b,sz) ==>
    sz = w2n v` by
    (simp[NoAsms, Abbr `u`, Abbr `t`, update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
     rpt gen_tac >> Cases_on `i.inst_id = sa.cs_next_id` >> simp[] >> strip_tac
     >- (`i = ins` by
           (irule localPtrsPropsTheory.fn_inst_ids_distinct_inj >>
            conj_tac >- simp[Abbr `ins`, mk_inst_def] >>
            qexists_tac `func` >> simp[]) >>
         gvs[Abbr `ins`, mk_inst_def]) >>
     qpat_assum `!i w b sz. _ ==> sz = w2n w` irule >>
     goal_assum (drule_at Any) >> simp[]) >>
  qexistsl_tac [`u`,`step_prov PG G ins t`,`step_taint ins s t tn`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp[Abbr `u`, Abbr `t`, update_var_def, lookup_var_def,
    finite_mapTheory.FLOOKUP_UPDATE, venom_state_component_equality,
    ptrDisciplineTheory.op_taint_def] >>
  TRY (irule alloca_room_fields >> goal_assum (drule_at Any) >> simp[])
  >- (fs[ptrDisciplineTheory.allocas_from_def, finite_mapTheory.FLOOKUP_UPDATE,
         AllCaseEqs()] >> metis_tac[])
  >- (rpt strip_tac >> simp[loweringStateRelDefsTheory.fresh_vars_wrt_def, Abbr `out`] >>
      fs[loweringStateRelDefsTheory.fresh_vars_wrt_def])
  >- (fs[finite_mapTheory.FLOOKUP_DEF] >> rw[] >> gvs[])
  >- (rw[] >> gvs[AllCaseEqs()]) >>
  rpt strip_tac >> `x <> out` by fs[Abbr `out`,loweringStateRelDefsTheory.not_fresh_at_def] >> simp[]
QED
