Theory bodyFullExtendSlotsFinish
Ancestors
  bodyFullExtendMemory bodyFullStoreSlotsTaintStore fragGasOriginPtrLoop
  context exprLoweringProps venomState ptrDiscipline words

Theorem extend_slots_header_restore_path:
  compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca
    (if tr then LocTransient else LocStorage) target (Var sum_len)
    after_copy = ((),sx) /\
  emit_void SETFMP [Var scratch] sx = ((),sb) /\
  fn_has_code after_copy sx func /\ fn_has_code sx sb func /\
  ~u.vs_halted /\ u.vs_current_bb = after_copy.cs_current_bb /\
  u.vs_inst_idx = LENGTH after_copy.cs_current_insts /\ ~u.vs_call_ctx.cc_static /\
  eval_operand target u = SOME dw /\ op_taint tn target = {} /\
  lookup_var sum_len u = SOME lenw /\ op_taint tn (Var sum_len) = {} /\
  lookup_var scratch u = SOME old /\ op_taint tn (Var scratch) = {} /\
  allocas_from lo u /\ allocas_below_fmp u /\
  w2n u.vs_initial_fmp <= w2n old /\ w2n old <= w2n u.vs_fmp ==>
  ?t tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (u,G,tn) [] (OK t,G,tf)) /\
    t = ((if tr then tstore else sstore) dw lenw u) with
      <|vs_fmp := old; vs_inst_idx := LENGTH sb.cs_current_insts|> /\
    tf = (if tr then tn with t_trans := key_update tn.t_trans dw {}
          else tn with t_stor := key_update tn.t_stor dw {}) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\ t.vs_fmp = old /\
    allocas_below_fmp t /\ (!x. lookup_var x t = lookup_var x u)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `emit_void (if tr then TSTORE else SSTORE) [target; Var sum_len] after_copy = ((),sx)` by
    (Cases_on `tr` >> fs[compile_ptr_store_def]) >>
  `eval_operand (Var sum_len) u = SOME lenw /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp u)` by simp[eval_operand_def] >>
  drule_all storage_tainted_word_store_origin_ptr >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`] assume_tac) >>
  qabbrev_tac `v = ((if tr then tstore else sstore) dw lenw u) with
    vs_inst_idx := LENGTH sx.cs_current_insts` >>
  qabbrev_tac `tf = if tr then tn with t_trans := key_update tn.t_trans dw {}
    else tn with t_stor := key_update tn.t_stor dw {}` >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (u,G,tn) [] (OK v,G,tf)` by
    (qpat_x_assum `!D. gas_origin_ptr_path F _ (u,G,tn) [] _` mp_tac >>
     Cases_on `tr` >> simp[Abbr `v`,Abbr `tf`]) >>
  `sx.cs_current_bb = after_copy.cs_current_bb` by
    (qpat_assum `emit_void _ _ after_copy = _`
       (mp_tac o MATCH_MP emit_void_same_blocks) >> simp[same_blocks_def]) >>
  `~v.vs_halted /\ v.vs_current_bb = sx.cs_current_bb /\
   v.vs_inst_idx = LENGTH sx.cs_current_insts /\ lookup_var scratch v = SOME old /\
   op_taint tf (Var scratch) = {} /\ allocas_from lo v /\ allocas_below_fmp v /\
   w2n v.vs_initial_fmp <= w2n old /\ w2n old <= w2n v.vs_fmp` by
    (Cases_on `tr` >>
     fs[Abbr `v`,Abbr `tf`,tstore_def,sstore_def,lookup_var_def,op_taint_def,
        allocas_from_def,allocas_below_fmp_def] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `t = v with <|vs_fmp := old; vs_inst_idx := LENGTH sb.cs_current_insts|>` >>
  `!D. allocas_below_fmp (v with vs_fmp := old) /\
       sb.cs_current_bb = sx.cs_current_bb /\
       gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (v,G,tf) [] (OK t,G,tf)` by
    (gen_tac >>
     qpat_x_assum `Abbrev (t = _)` (SUBST1_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     irule extend_restore_staged_fmp >> asm_rewrite_tac[] >>
     qexists_tac `scratch` >> asm_rewrite_tac[]) >>
  qexistsl_tac [`t`,`tf`] >> conj_tac
  >- (gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl_tac [`G`,`v`,`tf`] >> simp[]) >>
  Cases_on `tr` >> fs[Abbr `t`,Abbr `v`,Abbr `tf`,tstore_def,sstore_def,
    venom_state_component_equality,allocas_below_fmp_def,lookup_var_def] >>
  first_assum ACCEPT_TAC
QED
