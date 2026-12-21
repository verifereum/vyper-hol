Theory bodyFullBopInLiteralExit
Ancestors
  bodyFullBopInLiteralTail bodyFullIntCallReturnHalt gasOutcomeFullCompose
  fragGasOriginPtr freshWrites exprSimWordArgs exprSimBopInLiteralWord
  vyperStorageFootprint bodyFullHashKeccakFixed vyperState venomState
  bodyPtrDefs exprSimProps fragExec compileEnv vyperAST list
  exprLoweringProps loweringStateRelDefs loweringPosts
  gasOriginGhostSitePlacement[qualified] bodyPtrBopInLiteralRun[qualified]
  ghostSitePlacement[qualified]

Theorem gas_outcome_full_mods_halt_room:
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q R ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0 source
    (es,s,G,tn) Q
    (\H res ee gt r. R H res ee gt r /\
      (ctx_has_dalloca ctx ==> !h. r = Halt h ==> allocas_below_fmp h))
Proof
  rw[gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >> qexists_tac `marks`
  >- metis_tac[]
  >- (disj2_tac >> disj1_tac >>
      qexistsl [`res`, `ee`, `r`, `G'`, `tn'`] >> simp[] >>
      rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs[] >>
      strip_tac >> disj2_tac >>
      rpt strip_tac >> gvs[] >>
      drule gas_origin_ptr_path_halt_fmp >> simp[]) >>
  metis_tac[]
QED

(* The comparison suffix executes no source effects and needs no exemption. *)
Theorem bop_in_literal_continuation_full_exit_mods:
  (bop = In \/ bop = NotIn) /\
  (if bop = In then compile_list_membership_in needle xs
   else compile_list_membership_notin needle xs) sm = (op,sb) /\
  is_word_type et /\ evaluate_type (get_tenv cx) et = SOME tv /\
  value_has_type tv v /\ EVERY (value_has_type tv) vs /\
  LIST_REL (\x v. eval_operand x s = SOME (typed_val_to_w256 tv v)) xs vs /\
  eval_operand needle s = SOME (typed_val_to_w256 tv v) /\
  EVERY (\x. !p. x = Var p ==> not_fresh_at sm p) (needle::xs) /\
  op_prov G needle = NONE /\ op_taint tn needle = {} /\
  EVERY (\x. op_prov G x = NONE /\ op_taint tn x = {}) xs /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts /\
  sa.cs_next_var <= sm.cs_next_var /\ local_ptrs_reserved cenv sa /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  alloca_history func s /\ ghost_sites_placed ctx G s /\ s0.vs_alloca_next <= s.vs_alloca_next /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx (ee with gas_obs := []) s /\
    storage_well_formed_on cx (ee with gas_obs := []) (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx (ee with gas_obs := []) G tn s /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
    wb_frame cenv es (ee with gas_obs := []) sa s0 s /\
    (~expr_has_effect e1 /\ EVERY ($~ o expr_has_effect) elems ==>
      pure_frame cenv func es sa s0 s) /\
    ctor_immutable_kept lo
      (expr_accesses cenv.ce_modules
        (Builtin (BaseT BoolT) (Bop bop) [e1; Builtin a (MakeArray t n) elems]))
      cenv cx s0 tn0 s tn) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (return (BoolV (if bop = In then MEM v vs else ~MEM v vs))) (ee,s,G,tn)
    (\H res ee G tn z. ?v. res = INL v /\
      expr_post H ctx func cenv cx
        (Builtin (BaseT BoolT) (Bop bop) [e1; Builtin a (MakeArray t n) elems])
        es sa sb s0 ee v op z /\
      expr_store_bound cx (BaseT BoolT) v op z /\
      z.vs_current_bb = sb.cs_current_bb /\ z.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func z /\ (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
      ghost_sites_placed ctx G z /\ s0.vs_alloca_next <= z.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn z /\
      ptr_val_ok cx (BaseT BoolT) v op G tn z /\
      (~is_word_type (BaseT BoolT) ==>
       ptr_buf_ok cenv (Builtin (BaseT BoolT) (Bop bop)
         [e1; Builtin a (MakeArray t n) elems]) op G z) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo
        (expr_accesses cenv.ce_modules
          (Builtin (BaseT BoolT) (Bop bop) [e1; Builtin a (MakeArray t n) elems]))
        cenv cx s0 tn0 z tn)
    R
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all bop_in_literal_actual_uniform >>
  disch_then (qspecl_then [`func`,`PG`] strip_assume_tac) >>
  `sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb /\
   same_blocks sm sb /\ writes_fresh sm (emitted_insts sm sb)` by
    (Cases_on `bop = In` >> gvs[] >>
     metis_tac[literal_membership_straight, straight_fresh_def, same_blocks_def]) >>
  qabbrev_tac `z = u with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `z = u with vs_inst_idx := s.vs_inst_idx + LENGTH (emitted_insts sm sb)` by
    simp[Abbr `z`] >>
  `!p. not_fresh_at sm p ==> lookup_var p z = lookup_var p s` by
    (drule_all run_inst_seq_writes_fresh >> strip_tac >>
     simp[Abbr `z`, lookup_var_def]) >>
  `eval_operand op z = SOME (bool_to_word (if bop = In then MEM v vs else ~MEM v vs))` by
    simp[Abbr `z`, eval_operand_def, lookup_var_def] >>
  `ghost_sites_placed ctx G' z` by
    (`EVERY (\i. MEM i.inst_opcode [EQ; OR; AND; ISZERO]) (emitted_insts sm sb)` by
       (Cases_on `bop = In` >> gvs[] >>
        (drule bodyPtrBopInLiteralRunTheory.literal_in_code_shape ORELSE
         drule bodyPtrBopInLiteralRunTheory.literal_notin_code_shape) >>
        simp[listTheory.EVERY_MEM]) >>
     simp[Abbr `z`, ghostSitePlacementTheory.ghost_sites_placed_inst_idx] >>
     irule gasOriginGhostSitePlacementTheory.inst_seq_ptr_ghost_sites_placed >>
     qpat_assum `run_inst_seq _ s = OK u` (irule_at Any) >>
     qpat_assum `!D. inst_seq_ptr F D 0 ctx func PG G tn _ s G' tn'`
       (qspec_then `ARB` (irule_at Any)) >>
     simp[] >>
     simp[NoAsms, listTheory.EVERY_MEM] >>
     conj_tac >-
       (qx_gen_tac `i` >> disch_tac >>
        qpat_assum `EVERY _ (emitted_insts sm sb)`
          (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) o
           REWRITE_RULE [listTheory.EVERY_MEM]) >>
        qpat_assum `i.inst_opcode = _`
          (fn eq => simp[NoAsms, eq, venomInstTheory.is_terminator_def])) >>
     disj2_tac >> qx_gen_tac `i` >> disch_tac >>
     qpat_assum `EVERY _ (emitted_insts sm sb)`
       (drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) o
           REWRITE_RULE [listTheory.EVERY_MEM]) >>
     qpat_assum `i.inst_opcode = _` (fn eq => simp[NoAsms, eq])) >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G'`,`ee`,`INL (BoolV (if bop = In then MEM v vs else ~MEM v vs))`,
    `z`,`tn'`] >>
  simp[return_def] >>
  qx_gen_tac `H` >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  `local_ptrs_reserved cenv sm` by
    (gvs[local_ptrs_reserved_def] >> metis_tac[not_fresh_at_mono]) >>
  `ghost_inv_at (DF H) lo d cenv cx (ee with gas_obs := []) G' tn' z /\
   ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
   ptr_val_ok cx (BaseT BoolT)
     (BoolV (if bop = In then MEM v vs else ~MEM v vs)) op G' tn' z` by
    (irule bop_in_literal_suffix_ghost >> metis_tac[]) >>
  `expr_post H ctx func cenv cx
    (Builtin (BaseT BoolT) (Bop bop) [e1; Builtin a (MakeArray t n) elems])
    es sa sb s0 (ee with gas_obs := [])
    (BoolV (if bop = In then MEM v vs else ~MEM v vs)) op z /\
   expr_store_bound cx (BaseT BoolT)
    (BoolV (if bop = In then MEM v vs else ~MEM v vs)) op z /\
   z.vs_current_bb = sb.cs_current_bb /\ z.vs_inst_idx = LENGTH sb.cs_current_insts /\
   alloca_history func z /\ s0.vs_alloca_next <= z.vs_alloca_next` by
    (irule bop_in_literal_suffix_post >> metis_tac[]) >>
  `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK z,G',tn')` by
    (qpat_assum `z = u with vs_inst_idx := s.vs_inst_idx + _`
       (fn th => once_rewrite_tac[th]) >>
     irule bop_in_literal_origin_uniform >>
     simp[] >> conj_tac >- metis_tac[] >>
     conj_tac >- gvs[ghost_inv_at_def] >>
     gvs[fn_has_code_def, same_blocks_def] >>
     qpat_x_assum `isPREFIX (_ ++ _) _`
       (strip_assume_tac o REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
     simp[DROP_APPEND, rich_listTheory.IS_PREFIX_APPEND] >> metis_tac[APPEND_ASSOC]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp z` by
    first_assum (ACCEPT_TAC o MATCH_MP stmt_state_rel_allocas_below_fmp o
      CONJUNCT1 o REWRITE_RULE [expr_post_def]) >>
  `z.vs_memory = s.vs_memory` by
    (qpat_assum `u with vs_vars := s.vs_vars = s`
       (mp_tac o Q.AP_TERM `\u. u.vs_memory`) >>
     simp[Abbr `z`]) >>
  `tn'.t_mem = tn.t_mem` by
    (qpat_assum `tn' with t_var := tn.t_var = tn`
       (mp_tac o Q.AP_TERM `\tn. tn.t_mem`) >> simp[]) >>
  `ctor_immutable_kept lo
    (expr_accesses cenv.ce_modules
      (Builtin (BaseT BoolT) (Bop bop) [e1; Builtin a (MakeArray t n) elems]))
    cenv cx s0 tn0 z tn'` by
    (qpat_x_assum `ctor_immutable_kept lo _ cenv cx s0 tn0 s tn` mp_tac >>
     simp[ctor_immutable_kept_def]) >>
  gvs[is_word_type_def] >> gvs[Abbr `z`]
QED
