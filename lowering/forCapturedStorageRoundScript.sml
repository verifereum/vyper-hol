Theory forCapturedStorageRound
Ancestors
  bodyFullForArrayRound[qualified]
  compileUnit
  vyperSubscriptOverlap[qualified]
  bodyInvSplit[qualified] bodyFullPostsMods[qualified]
  bodyFullPredsMods[qualified]
  forCapturedStorageLive forCapturedStorageHeadPrefix forStorageHeadFrame forIterCondition
  bodyFullForStorage bodyFullPreds bodyFullForFrame
  loweringStateRelDefs stmtSimDefs bodyPtrDefs allocaHistory ptrDiscipline
  compileEnv vyperStorageFootprint vyperState fragExec venomState venomInst
  fragGasOriginPtr gasContext words finite_map list arithmetic
  exprLoweringProps bodyFullGhostFrame bodyFullShared stmtSimProps bodyMemoryDefs
  typedCopyOriginPtrBase stmtSimForArrayLoop bodySimFull
  gasExemptCert exprSimMemorySource stmtSimForParts forConsBodyGas forStorageBodyLand forBodyLandOutcome gasOutcomeFull gasOutcomeFullCompose
  freshWrites loweringPosts stmtLowering bodyFullIfExpReach
  allocaSiteResource stateRelProj localPtrsProps bodyMemBopRestWordPath
  exprSimHypsDefs vyperTypeStatePreservation vyperStorageTrace vyperInterpreter
  bodySim gasExplicitSites bodyFullForExprCut
  forCapturedStorageStagesMods forStorageBodyLandMods forBodyLandOutcomeMods
  gasOutcomeFullBindMods gasOutcomeInitialDomainMods bodyInvCodeProps
  gasOriginGhostSitePlacement[qualified]

Theorem for_captured_storage_nil_full_frame:
  local_ptrs_reserved c0 sa0 /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  ~not_fresh_at sa0 dv /\ sa0.cs_next_var <= sb.cs_next_var /\
  sb.cs_current_bb = exit /\ sb.cs_current_insts = [] /\ ~block_is_terminated sb /\
  lookup_block cond func.fn_blocks = SOME bb /\
  get_instruction bb 0 = SOME (mk_inst eid EQ [Var idx; lvo] [dv]) /\
  get_instruction bb 1 = SOME (mk_inst (eid+1) JNZ [Var dv; Label exit; Label bod] []) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,[],es,G,tn,s)) ==>
  ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1) /\
    for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx (e0,sa0,s0,G0,tn0)
      sb H (INL ()) (es with gas_obs := []) G1 tn1 t /\
    t.vs_memory = s.vs_memory /\ tn1.t_mem = tn.t_mem
Proof
  strip_tac >>
  simp[for_array_loop_post_def, AC CONJ_ASSOC CONJ_COMM] >>
  irule (SIMP_RULE (srw_ss()) [AC CONJ_ASSOC CONJ_COMM]
    (BETA_RULE for_storage_array_nil_core_frame)) >>
  simp[] >> qexistsl [`bb`,`bod`,`cond`,`dv`,`eid`,`idx`,`len`,`lvo`] >> simp[] >>
  qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> _` drule >>
  rewrite_tac[for_captured_storage_live_def] >> strip_tac >>
  `k = len` by
    (qpat_assum `[] = DROP k vs` (mp_tac o SYM) >>
     rewrite_tac[DROP_EQ_NIL] >> decide_tac) >>
  qpat_x_assum `k = len` SUBST_ALL_TAC >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = _ /\ _ ==> _`
    mp_tac >> simp[NoAsms, AC CONJ_ASSOC CONJ_COMM]
QED

Theorem for_captured_storage_nil_full:
  local_ptrs_reserved c0 sa0 /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  ~not_fresh_at sa0 dv /\ sa0.cs_next_var <= sb.cs_next_var /\
  sb.cs_current_bb = exit /\ sb.cs_current_insts = [] /\ ~block_is_terminated sb /\
  lookup_block cond func.fn_blocks = SOME bb /\
  get_instruction bb 0 = SOME (mk_inst eid EQ [Var idx; lvo] [dv]) /\
  get_instruction bb 1 = SOME (mk_inst (eid+1) JNZ [Var dv; Label exit; Label bod] []) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,[],es,G,tn,s)) ==>
  ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1) /\
    for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx (e0,sa0,s0,G0,tn0)
      sb H (INL ()) (es with gas_obs := []) G1 tn1 t
Proof
  strip_tac >> drule_all for_captured_storage_nil_full_frame >>
  disch_then (qspecl_then [`lctx`,`explicit`,`PG`]
    (qx_choosel_then [`t`,`G1`,`tn1`] assume_tac)) >>
  qexistsl [`t`,`G1`,`tn1`] >> gen_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >> conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_captured_storage_stop_frame[local]:
  for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
    (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,rs,es,G,tn,s) /\
  local_ptrs_reserved c0 sa0 /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x. MEM x outs ==> ~not_fresh_at sa0 x) /\
  ~MEM idx outs /\ ~MEM p outs /\ (!x. lvo = Var x ==> ~MEM x outs) /\
  sa0.cs_next_var <= sb.cs_next_var /\ sb.cs_current_insts = [] /\ ~block_is_terminated sb /\
  lookup_block sb.cs_current_bb func.fn_blocks = SOME bb /\
  t = jump_to sb.cs_current_bb s with vs_vars := t.vs_vars /\
  tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\
  tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm /\
  (!x. ~MEM x outs ==> lookup_var x t = lookup_var x s /\
     FLOOKUP G1 x = FLOOKUP G x /\ op_taint tn1 (Var x) = op_taint tn (Var x)) ==>
  for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx (e0,sa0,s0,G0,tn0)
    sb H (INL ()) (es with gas_obs := []) G1 tn1 t
Proof
  strip_tac >>
  qpat_x_assum `for_captured_storage_live _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE[for_captured_storage_live_def]) >>
  `eval_operand (Var idx) t = SOME (n2w k) /\ op_taint tn1 (Var idx) = {}` by
    (qpat_assum `!x. ~MEM x outs ==> _` (qspec_then `idx` mp_tac) >>
     simp[eval_operand_def]) >>
  `t = jump_to sb.cs_current_bb s with <|vs_vars := t.vs_vars; vs_inst_idx := LENGTH sb.cs_current_insts|>` by
    (qpat_assum `t = jump_to sb.cs_current_bb s with vs_vars := t.vs_vars` (once_rewrite_tac o single) >>
     qpat_assum `sb.cs_current_insts = []` (rewrite_tac o single) >>
     simp[NoAsms,jump_to_def]) >>
  mp_tac (Q.INST [`D` |-> `DF H`, `ei` |-> `es`, `u` |-> `t`, `Gu` |-> `G1`, `tnu` |-> `tn1`,
    `sa` |-> `sb`, `bod` |-> `sb.cs_current_bb`, `ep` |-> `idx`, `addr` |-> `n2w k`]
    (SPEC_ALL (INST_TYPE [alpha |-> ``:256``] for_storage_array_prefix_frame))) >> BETA_TAC >>
  (impl_tac >- suspend "frame_premises") >> strip_tac >>
  `return_buf_frame d c0 sb t` by
    (irule return_buf_frame_frame >>
     qexistsl [`c0`,`t`,`sa0`] >> simp[]) >>
  `return_buf_sep d c0 es t` by
    (irule return_buf_sep_transport >> conj_tac
     >- (rpt gen_tac >> disch_then SUBST_ALL_TAC >>
         qpat_assum `return_buf_sep (SOME _) c0 es s`
           (mp_tac o CONJUNCT1 o REWRITE_RULE[return_buf_sep_def]) >>
         qpat_assum `t = jump_to sb.cs_current_bb s with vs_vars := t.vs_vars`
           (once_rewrite_tac o single) >> simp[NoAsms,jump_to_def,allocas_from_def]) >>
     qexistsl [`c0`,`es`,`s`] >> simp[]) >>
  `storage_well_formed_on cx (es with gas_obs := []) (FST H)` by
    (qpat_assum `storage_well_formed_on cx es (FST H)` mp_tac >>
     simp[NoAsms,storage_well_formed_on_def,stmtSimAppendStorageComposeTheory.get_storage_gas_obs]) >>
  `ghost_inv_at (DF H) lo d c0 cx (es with gas_obs := []) G1 tn1 t` by
    (qpat_assum `ghost_inv_at (DF H) lo d c0 cx es G1 tn1 t` mp_tac >>
     simp[NoAsms,ghost_inv_at_def] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  simp[NoAsms,for_array_loop_post_def,exprLoweringPropsTheory.stmt_state_rel_start_gas_obs,
       return_buf_sep_gas_obs] >>
  conj_tac >- (simp[stmt_lands_def]) >>
  rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC,
    qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = _ /\ _ ==> i IN tn0.t_mem`
      mp_tac >> simp[NoAsms,AC CONJ_ASSOC CONJ_COMM]]
QED

Resume for_captured_storage_stop_frame[frame_premises]:
  rpt conj_tac >>
  FIRST [REFL_TAC, first_assum ACCEPT_TAC,
    qmatch_goalsub_rename_tac `LENGTH sb.cs_current_insts` >>
      qpat_assum `sb.cs_current_insts = []` (rewrite_tac o single) >> simp[NoAsms],
    qpat_assum `!aid off sz i. FLOOKUP s0.vs_allocas aid = _ /\ _ ==> _`
      mp_tac >> simp[NoAsms,AC CONJ_ASSOC CONJ_COMM]]
QED

Finalise for_captured_storage_stop_frame[local]

Theorem for_captured_storage_checked_stop_frame:
  local_ptrs_reserved c0 sa0 /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x. MEM x (MAP name [0;1;2;3;4]) ==> ~not_fresh_at sa0 x) /\
  sa0.cs_next_var <= sb.cs_next_var /\ sb.cs_current_bb = exit /\
  sb.cs_current_insts = [] /\ ~block_is_terminated sb /\ IS_SOME (lookup_block exit func.fn_blocks) /\
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = iter_checked_prefix tr iid name bop idx lvo ++
    [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []] /\
  ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\ ~MEM p (MAP name [0;1;2;3;4]) /\
  (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
  (rs = [] \/ FST (for_index_in_bounds cx
     (SOME (PlaceR (StoragePlace tr slot (ArrayTV stv (Dynamic cap))),len))
     (PRE (LENGTH rs)) es) = INL F) /\
  storage_trace_domain cx st0 es.storage_trace /\
  (!H. dead_lo_ok H (DF H) lo c0 cx) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,Dynamic cap,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,rs,es,G,tn,s)) ==>
  ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1) /\
    for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx (e0,sa0,s0,G0,tn0)
      sb H (INL ()) (es with gas_obs := []) G1 tn1 t /\
    t.vs_memory = s.vs_memory /\ tn1.t_mem = tn.t_mem
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `H0 = storage_trace_horizon es.storage_trace` >>
  `valid_horizon cx st0 H0 es.storage_trace` by simp[Abbr `H0`,GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?k. _`
    (qspec_then `H0` (drule_then (qx_choose_then `k` assume_tac))) >>
  `dead_lo_ok H0 (DF H0) lo c0 cx` by simp[] >>
  `ALL_DISTINCT [idx;name 0;name 1;name 2;name 3;name 4] /\
   ~MEM idx (MAP name [0;1;2;3;4])` by
    (qpat_assum `ALL_DISTINCT (idx :: MAP name _)` mp_tac >> simp[NoAsms]) >>
  drule_all for_captured_storage_checked_condition >>
  disch_then (qspec_then `PG` (qx_choosel_then [`t`,`G1`,`tn1`] strip_assume_tac)) >>
  `t = jump_to sb.cs_current_bb s with vs_vars := t.vs_vars` by
    (qpat_assum `t with vs_vars := s.vs_vars = _`
       (mp_tac o AP_TERM ``λst:venom_state. st with vs_vars := t.vs_vars``) >>
     qpat_assum `sb.cs_current_bb = exit` (fn th => simp[NoAsms,th]) >>
     qpat_assum `rs = [] \/ _` (fn th => simp[NoAsms,th])) >>
  qexistsl [`t`,`G1`,`tn1`] >> gen_tac >> strip_tac >>
  conj_tac >- simp[] >>
  reverse conj_tac >-
    (qpat_assum `t = jump_to sb.cs_current_bb s with vs_vars := t.vs_vars`
       (once_rewrite_tac o single) >> simp[jump_to_def]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?k. _`
    (qspec_then `H` (drule_then (qx_choose_then `j` assume_tac))) >>
  `?bb. lookup_block sb.cs_current_bb func.fn_blocks = SOME bb` by
    (qpat_assum `sb.cs_current_bb = exit` (rewrite_tac o single) >>
     qpat_assum `IS_SOME (lookup_block exit func.fn_blocks)` mp_tac >>
     simp[NoAsms,optionTheory.IS_SOME_EXISTS]) >>
  rename1 `lookup_block sb.cs_current_bb func.fn_blocks = SOME eb` >>
  `!x. lvo = Var x ==> ~MEM x (MAP name [0;1;2;3;4])` by
    (qpat_assum `!x. lvo = Var x \/ _ ==> _` mp_tac >> simp[NoAsms,DISJ_IMP_THM]) >>
  mp_tac (Q.INST [`bd` |-> `Dynamic cap`, `k` |-> `j`, `bb` |-> `eb`,
    `outs` |-> `MAP name [0;1;2;3;4]`] for_captured_storage_stop_frame) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Theorem for_captured_storage_checked_stop:
  local_ptrs_reserved c0 sa0 /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x. MEM x (MAP name [0;1;2;3;4]) ==> ~not_fresh_at sa0 x) /\
  sa0.cs_next_var <= sb.cs_next_var /\ sb.cs_current_bb = exit /\
  sb.cs_current_insts = [] /\ ~block_is_terminated sb /\ IS_SOME (lookup_block exit func.fn_blocks) /\
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = iter_checked_prefix tr iid name bop idx lvo ++
    [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []] /\
  ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\ ~MEM p (MAP name [0;1;2;3;4]) /\
  (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
  (rs = [] \/ FST (for_index_in_bounds cx
     (SOME (PlaceR (StoragePlace tr slot (ArrayTV stv (Dynamic cap))),len))
     (PRE (LENGTH rs)) es) = INL F) /\
  storage_trace_domain cx st0 es.storage_trace /\
  (!H. dead_lo_ok H (DF H) lo c0 cx) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,Dynamic cap,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,rs,es,G,tn,s)) ==>
  ?t G1 tn1. !H. valid_horizon cx st0 H es.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,G1,tn1) /\
    for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx (e0,sa0,s0,G0,tn0)
      sb H (INL ()) (es with gas_obs := []) G1 tn1 t
Proof
  disch_tac >> mp_tac for_captured_storage_checked_stop_frame >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [`t`,`G1`,`tn1`] assume_tac) >>
  qexistsl [`t`,`G1`,`tn1`] >> gen_tac >> disch_tac >>
  first_x_assum (drule_then strip_assume_tac) >> conj_tac >> first_assum ACCEPT_TAC
QED

(* The increment has only two output registers. The body has already returned
   to the outer source scope, so neither the subregion witness nor its trace
   prefix changes along this edge. *)
Theorem for_captured_storage_increment_post[local]:
  for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
    (lvo,idx,incr) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G,tn,s) /\
  k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts /\
  local_ptrs_reserved c0 sa0 /\ ~not_fresh_at sa0 idx /\ ~not_fresh_at sa0 out /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  ~not_fresh_at (SND (FST stage)) idx /\ ~not_fresh_at (SND (FST stage)) out /\
  p <> idx /\ p <> out /\
  (!x. lvo = Var x ==> x <> idx /\ x <> out) /\
  (!x. bop = Var x ==> x <> idx /\ x <> out) /\
  t = jump_to cond (update_var idx (n2w (SUC k)) (update_var out (n2w (SUC k)) s)) /\
  tf = (tn with t_var := (tn.t_var |+ (out,{})) |+ (idx,{})) /\
  lookup_var idx t = SOME (n2w (SUC k)) /\ FLOOKUP Gf idx = NONE /\
  op_taint tf (Var idx) = {} /\
  (!x. x <> idx /\ x <> out ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) ==>
  for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
    (lvo,idx,cond) (p,dst,nb,sd,stage) (H,SUC k,rs,ee,Gf,tf,t)
Proof
  rewrite_tac[for_captured_storage_live_def] >> strip_tac >>
  `!x. not_fresh_at sa0 x ==> lookup_var x t = lookup_var x s /\
     FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `x` >> disch_tac >>
     qpat_assum `!x. x <> idx /\ x <> out ==> _` irule >> metis_tac[]) >>
  `not_local_ptr c0 ee.scopes idx /\ not_local_ptr c0 ee.scopes out` by
    metis_tac[exprSimOperandsTheory.fresh_not_local_ptr] >>
  `t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
   t.vs_call_ctx = s.vs_call_ctx /\ t.vs_accounts = s.vs_accounts /\
   t.vs_transient = s.vs_transient /\ t.vs_immutables = s.vs_immutables /\
   t.vs_labels = s.vs_labels /\ t.vs_memory = s.vs_memory /\
   t.vs_current_bb = cond /\ t.vs_inst_idx = 0 /\
   ~t.vs_halted /\ tf.t_mem = tn.t_mem /\ tf.t_stor = tn.t_stor /\
   tf.t_trans = tn.t_trans /\ tf.t_imm = tn.t_imm` by
    (qpat_assum `t = jump_to _ _` (fn th => simp[th,jump_to_def,update_var_def]) >>
     qpat_assum `tf = _` (fn th => simp[th])) >>
  `stmt_state_rel H ctx func c0 cx ee t` by
    (qpat_assum `t = jump_to _ _` (fn th => pure_rewrite_tac[th]) >>
     simp[stmt_state_rel_jump_to] >>
     irule stmt_state_rel_update_var >> simp[] >>
     irule stmt_state_rel_update_var >> simp[]) >>
  `ghost_inv_at (DF H) lo d c0 cx ee Gf tf t` by
    (irule ghost_inv_at_exterior_frame >> qexistsl [`G`,`ee`,`s`,`sa0`,`tn`] >> simp[]) >>
  suspend "out_frames"
QED

Resume for_captured_storage_increment_post[out_frames]:
  `return_buf_frame d c0 sa0 t` by
    (irule return_buf_frame_frame >> qexistsl [`c0`,`s`,`sa0`] >> simp[] >> metis_tac[]) >>
  `ret_pc_ok c0 sa0 t` by
    (irule ret_pc_ok_frame >> qexistsl [`c0`,`s`,`sa0`] >> simp[] >> metis_tac[]) >>
  `!name b sz. local_region c0 ee.scopes t name b sz <=> local_region c0 ee.scopes s name b sz` by
    (rpt gen_tac >> irule local_region_lookup_cong >>
     rpt strip_tac >> metis_tac[not_local_ptr_def]) >>
  `return_buf_sep d c0 ee t` by
    (irule return_buf_sep_transport >>
     conj_tac
     >- (map_every qx_gen_tac [`bw`,`cap`] >> disch_tac >>
         qpat_assum `d = SOME (bw,cap)` SUBST_ALL_TAC >>
         qpat_assum `return_buf_sep (SOME (bw,cap)) c0 ee s`
           (mp_tac o CONJUNCT1 o REWRITE_RULE [return_buf_sep_def]) >>
         rewrite_tac[allocas_from_def] >>
         qpat_assum `t.vs_allocas = s.vs_allocas` SUBST1_TAC >> simp[NoAsms]) >>
     qexistsl [`c0`,`ee`,`s`] >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!n b sz. local_region c0 ee.scopes t n b sz <=> _`
       (rewrite_tac o single)) >>
  `alloca_frame c0 e0 sa0 s0 c0 ee t` by
    (qpat_assum `t = jump_to _ _` (fn th => pure_rewrite_tac[th]) >>
     irule alloca_frame_same_state >>
     qexists `update_var idx (n2w (SUC k)) (update_var out (n2w (SUC k)) s)` >>
     simp[jump_to_def] >>
     irule alloca_frame_update_var >> simp[] >> irule alloca_frame_update_var >> simp[]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp t)` by
    (qpat_assum `t = jump_to _ _` (fn th => pure_rewrite_tac[th]) >>
     simp[allocas_below_fmp_def,jump_to_def,update_var_def] >> metis_tac[allocas_below_fmp_def]) >>
  `alloca_history func t` by
    (irule alloca_history_jump >> simp[] >> qexists `s` >> simp[]) >>
  suspend "finish"
QED

Resume for_captured_storage_increment_post[finish]:
  qpat_x_assum `t = jump_to _ _` kall_tac >> qpat_x_assum `tf = _` kall_tac >>
  `eval_operand lvo t = SOME (n2w len) /\ op_taint tf lvo = {} /\ op_prov Gf lvo = NONE` by
    (Cases_on `lvo` >> fs[IgnAsm `len = LENGTH vs`, eval_operand_def, op_taint_def, op_prov_def] >>
     metis_tac[]) >>
  `eval_operand bop t = SOME slot /\ op_taint tf bop = {}` by
    (Cases_on `bop` >> fs[IgnAsm `len = LENGTH vs`, eval_operand_def, op_taint_def] >> metis_tac[]) >>
  `ptr_covers Gf tf p t nb` by
    (irule assignTuplePtrCopyLenTheory.ptr_covers_lookup_frame >>
     qexistsl [`G`,`s`,`tn`] >> simp[]) >>
  `!x. not_fresh_at (SND (FST stage)) x ==> lookup_var x t = lookup_var x s /\
     FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `x` >> disch_tac >>
     qpat_assum `!x. x <> idx /\ x <> out ==> _` irule >>
     metis_tac[]) >>
  `bodyFullForArrayRound$nonslot_stage_at stage Gf tf t` by
    (match_mp_tac (Q.INST [`G` |-> `G`,`s` |-> `s`,`tn` |-> `tn`]
       bodyFullForArrayRoundTheory.nonslot_stage_at_frame) >>
     simp[] >> metis_tac[]) >>
  `rs = DROP (SUC k) vs` by
    (qpat_assum `a::rs = DROP k vs` (mp_tac o MATCH_MP DROP_EQ_CONS o SYM) >>
     simp[NoAsms]) >>
  `SUC k <= len` by decide_tac >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `extra` >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexistsl [`off`,`root`,`path`,`delta`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp[IgnAsm `len = LENGTH vs`, IgnAsm `vs = GENLIST _ _`] >> rpt strip_tac
  >~ [`nb + w2n dst <= b \/ b + sz <= w2n dst`]
  >- (qpat_assum `!n b sz. local_region c0 ee.scopes s n b sz ==> _` drule >> decide_tac) >>
  metis_tac[]
QED

Finalise for_captured_storage_increment_post[local]

Theorem for_captured_storage_backedge[local]:
  emit_op ADD [Var idx; Lit 1w] si = (Var out,sj) /\
  emit_inst ASSIGN [Var out] [idx] sj = ((),sk) /\
  emit_inst JMP [Label cond] [] sk = ((),sl) /\ fn_has_code si sl func /\
  not_fresh_at si idx /\ si.cs_current_insts = [] /\
  local_ptrs_reserved c0 sa0 /\ ~not_fresh_at sa0 idx /\ ~not_fresh_at sa0 out /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  ~not_fresh_at (SND (FST stage)) idx /\ ~not_fresh_at (SND (FST stage)) out /\
  p <> idx /\ p <> out /\
  (!x. lvo = Var x ==> x <> idx /\ x <> out) /\
  (!x. bop = Var x ==> x <> idx /\ x <> out) /\
  ghost_sites_placed ctx G s /\
  (keep_ctor ==> ctor_immutable_kept lo accs c0 cx sF tnF s tn) /\
  k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,si.cs_current_bb) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G,tn,s)) ==>
  ?t Gf tf. !H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf) /\
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,SUC k,rs,ee,Gf,tf,t) /\
    ghost_sites_placed ctx Gf t /\
    (keep_ctor ==> ctor_immutable_kept lo accs c0 cx sF tnF t tf)
Proof
  strip_tac >>
  qexistsl [`jump_to cond (update_var idx (n2w (SUC k)) (update_var out (n2w (SUC k)) s))`,
            `DRESTRICT (DRESTRICT G (COMPL {out})) (COMPL {idx})`,
            `tn with t_var := (tn.t_var |+ (out,{})) |+ (idx,{})`] >>
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> _` drule >> disch_tac >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [for_captured_storage_live_def]) >>
  `allocas_from lo s` by
    (qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
      (mp_tac o REWRITE_RULE [ghost_inv_at_def]) >> simp[]) >>
  `s.vs_inst_idx = LENGTH si.cs_current_insts` by simp[] >>
  drule_all (Q.INST [`retaint` |-> `F`] typed_copy_origin_ptr_counter_backedge_path) >>
  disch_then (qspecl_then [`explicit`,`PG`,`DF H`] strip_assume_tac) >>
  qpat_x_assum `Var out = Var out'` (SUBST_ALL_TAC o SYM o SRULE []) >>
  qpat_assum `t = jump_to _ _` (fn th => pure_rewrite_tac [GSYM th, ADD1]) >>
  qpat_assum `Gf = DRESTRICT _ _` (fn th => pure_rewrite_tac [GSYM th]) >>
  qpat_assum `tnf = _` (fn th => pure_rewrite_tac [GSYM th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >-
    (conj_tac >-
       (qpat_assum `t = jump_to _ _` (fn state =>
          qpat_assum `Gf = DRESTRICT _ _` (fn prov =>
            simp[NoAsms, state, prov, ghost_sites_placed_def, jump_to_def,
                 update_var_def, FLOOKUP_DRESTRICT, AllCaseEqs()])) >>
        qpat_assum `ghost_sites_placed ctx G s`
          (mp_tac o REWRITE_RULE [ghost_sites_placed_def]) >>
        metis_tac[]) >>
     qpat_assum `t = jump_to _ _` (fn th =>
       qpat_assum `tnf = _` (fn tn_eq =>
         pure_rewrite_tac [th,tn_eq,ctor_immutable_kept_def])) >>
     qpat_assum `keep_ctor ==> ctor_immutable_kept _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms,ctor_immutable_kept_def,jump_to_def,update_var_def]) >>
  irule (REWRITE_RULE [ADD1] for_captured_storage_increment_post) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`G`,`a`,`si.cs_current_bb`,`out`,`s`,`tn`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Definition for_captured_storage_round_scope_def:
  for_captured_storage_round_scope id tyv ei v =
    ei with scopes :=
      (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>)) :: ei.scopes
End

(* The scalar/copy endpoint supplies the resources for the scoped body. *)
Definition for_captured_storage_round_entry_def:
  for_captured_storage_round_entry exps (DF,lo,d,ctx,func) (cx,c0,bc,env,sb0,stmts)
    (e0,sa0,s0,G0,tn0) (idx,p,dst,lvo,len,inst,nb) (H,eb,j,z,GG,tt) <=>
    expr_sim_inv_mods c0.ce_modules bc cx env eb /\
    ce_locals_declared bc env /\ locals_alloc_ok bc env /\
    cenv_top_ext c0 bc eb.scopes /\ stmt_state_rel H ctx func bc cx eb z /\
    storage_well_formed_on cx eb (FST H) /\
    ghost_inv_at (DF H) lo d bc cx eb GG tt z /\
    ret_pc_ok bc sb0 z /\ return_buf_frame d bc sb0 z /\ return_buf_sep d bc eb z /\
    alloca_history func z /\ (ctx_has_dalloca ctx ==> allocas_below_fmp z) /\
    s0.vs_alloca_next <= z.vs_alloca_next /\
    (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==> lookup_var x z = SOME w) /\
    (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==> FLOOKUP z.vs_allocas aid = SOME b) /\
    (!x. not_fresh_at sa0 x ==> FLOOKUP GG x = FLOOKUP G0 x /\
                                op_taint tt (Var x) = op_taint tn0 (Var x)) /\
    alloca_frame c0 e0 sa0 s0 bc eb z /\
    (!aid off sz i. FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id /\
      (!name b sz'. local_region c0 e0.scopes s0 name b sz' ==>
                    off + sz <= b \/ b + sz' <= off) /\
      off <= i /\ i < off + sz /\ i IN tt.t_mem ==> i IN tn0.t_mem) /\
    ~z.vs_halted /\ z.vs_current_bb = sb0.cs_current_bb /\
    z.vs_inst_idx = LENGTH sb0.cs_current_insts /\
    lookup_var idx z = SOME (n2w j) /\ FLOOKUP GG idx = NONE /\
    op_taint tt (Var idx) = {} /\ lookup_var p z = SOME dst /\
    eval_operand lvo z = SOME (n2w len) /\ op_prov GG lvo = NONE /\ op_taint tt lvo = {} /\
    FLOOKUP z.vs_allocas inst.inst_id = SOME (w2n dst,nb) /\ ptr_covers GG tt p z nb /\
    body_stmts_full_ok_mods F c0.ce_modules exps cx stmts
End

(* Run one nonempty round. Cleanup and the backedge both use the actual
   scoped body endpoint, not the earlier scalar or expression endpoint. *)
Theorem storage_round_ctor_frame[local]:
  cenv_top_ext c0 bc scopes /\
  ctor_immutable_kept lo [] c0 cx s tn z tt /\
  ctor_immutable_kept lo accs bc cx z tt u tu ==>
  ctor_immutable_kept lo accs c0 cx s tn u tu
Proof
  strip_tac >>
  `ctor_immutable_kept lo accs c0 cx z tt u tu` by
    (PURE_REWRITE_TAC [ctor_immutable_kept_def] >>
     qpat_assum `cenv_top_ext c0 bc scopes` (fn ext =>
       let
         val eq = CONJUNCT1 (REWRITE_RULE [cenv_top_ext_def] ext)
         val fields = map (fn tm => SIMP_RULE (srw_ss()) [] (AP_TERM tm eq))
           [``compile_env_ce_is_ctor``,``compile_env_ce_module_vars``,
            ``compile_env_ce_module_var_type``]
       in
         qpat_assum `ctor_immutable_kept lo accs bc cx z tt u tu`
           (ACCEPT_TAC o PURE_REWRITE_RULE (ctor_immutable_kept_def :: fields))
       end)) >>
  qpat_assum `ctor_immutable_kept lo [] c0 cx s tn z tt` (fn head =>
    qpat_assum `ctor_immutable_kept lo accs c0 cx z tt u tu`
      (ACCEPT_TAC o REWRITE_RULE [APPEND] o MATCH_MP ctor_immutable_kept_append o CONJ head))
QED

Theorem for_captured_storage_round_from_head_kept:
  (contract_inv mods exps ctx bc cx /\ module_body_inv mods bc.ce_module tops bc cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmts (main_module mods) bindings stmts /\
  (!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) stmts ==>
      EXISTS (occurs_abi_decode_target target o SND) mods) /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\ well_formed_type_value tyv /\
  32 * type_slot_size tyv <= nb /\
  id NOTIN FDOM env.var_types /\ type_stmts (extend_local env id typ F) ret_ty stmts = SOME env_b /\
  stmts_exprs_ok bc stmts /\
  ~supported_stmts_expr_exists
    (unallocated_bare_global_root bc (extend_local env id typ F)) stmts /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmts stmts) /\
         IS_SOME (FLOOKUP (extend_local env id typ F).bare_global_assignable key) ==>
         IS_SOME (FLOOKUP bc.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmts stmts) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty /\
  stmts_env bc (InLoop exit incr) ret_ty stmts sb0 = (bc1,sb1) /\
  stmts_env (gas_shadow_env T bc) (InLoop exit incr) ret_ty (MAP gas_shadow_stmt stmts) shadow_sb0 = (gas_shadow_env T bc1,shadow_sb1) /\
  gas_shadow_state sb0 shadow_sb0 /\ gas_shadow_state sb1 shadow_sb1 /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sb0 sb1 func /\ fn_has_code shadow_sb0 shadow_sb1 shadow_func /\
  (!H. dead_lo_ok H (DF H) lo bc cx) /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved bc sb0 /\ local_ptrs_reserved c0 sb0 /\ local_ptrs_reserved c0 sa0 /\
  (!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb0 x) /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x) /\
  sa0.cs_next_id <= sb0.cs_next_id /\ sa0.cs_next_var <= sb0.cs_next_var /\
  sbExpr.cs_next_var <= sb0.cs_next_var /\
  ~block_is_terminated sb0 /\ not_fresh_at sb0 idx /\ not_fresh_at sb0 p /\
  (!x. lvo = Var x ==> not_fresh_at sb0 x) /\ (!lbl. lvo <> Label lbl) /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [p] /\ inst.inst_id = sd.cs_next_id /\
  ~not_fresh_at sa0 p /\ ~not_fresh_at sa0 idx /\ ~not_fresh_at sa0 out /\
  emit_jmp_if_not_terminated incr sb1 = ((),sj) /\ fn_has_code sb1 sj func /\
  si.cs_current_bb = incr /\ si.cs_current_insts = [] /\
  sb.cs_current_bb = exit /\ sb.cs_current_insts = [] /\ ~block_is_terminated sb /\
  emit_op ADD [Var idx; Lit 1w] si = (Var out,sk) /\
  emit_inst ASSIGN [Var out] [idx] sk = ((),sl) /\
  emit_inst JMP [Label cond] [] sl = ((),sm) /\ fn_has_code si sm func /\
  not_fresh_at si idx /\ p <> idx /\ p <> out /\
  ~not_fresh_at (SND (FST stage)) idx /\ ~not_fresh_at (SND (FST stage)) out /\
  (!x. not_fresh_at (SND (FST stage)) x ==> not_fresh_at sb0 x) /\
  (!x. lvo = Var x ==> x <> idx /\ x <> out) /\ (!x. bop = Var x ==> x <> idx /\ x <> out) /\
  ~s.vs_halted /\ (!f inst u. frag_reachable ctx func s f inst u ==> dalloca_fmp_headroom inst u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,es,G,tn,s)) /\
  body_const_cells_agree mods cx env es /\
  gas_admissible (eval_for cx tyv id stmts cur (a::rs)) (stmt_res_ok lctx) es /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (es with gas_obs := gs) =
        (INL T,es with gas_obs := gs)) /\
  (storage_trace_domain cx st0 es.storage_trace ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (es,s,G,tn)
      (\H res eb GG tt z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (es with gas_obs := []) v /\
          read_result cx a es = (INL v,es) /\
          for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
            (cx,c0,bc,extend_local env id typ F,sb0,stmts) (e0,sa0,s0,G0,tn0)
            (idx,p,dst,lvo,len,inst,nb) (H,eb,j,z,GG,tt) /\
          bodyFullForArrayRound$nonslot_stage_at stage GG tt z /\
          ghost_sites_placed ctx GG z /\
          eval_operand bop z = SOME slot /\ op_taint tt bop = {} /\ a::rs = DROP j vs /\
          (keep_ctor ==> ctor_immutable_kept lo [] c0 cx s tn z tt))
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
        (!ir u. r = IntRet ir u ==> keep_ctor ==>
          ctor_immutable_kept lo (stmts_accesses mods stmts) c0 cx s tn u (SND gt)))) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
    (bind (read_result cx a) (\v. ignore_bind (push_scope_with_var id tyv v)
      (finally (try (ignore_bind (eval_stmts cx stmts) (return F)) handle_loop_exception) pop_scope)))
    (es,s,G,tn)
    (\H res ee GG tt z. ee.gas_obs = [] /\ ~z.vs_halted /\
      ?b. res = INL b /\
        (b ==> for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx
          (e0,sa0,s0,G0,tn0) sb H (INL ()) ee GG tt z /\
          ghost_sites_placed ctx GG z /\
          (keep_ctor ==> ctor_immutable_kept lo (stmts_accesses mods stmts) c0 cx s tn z tt)) /\
        (~b ==> body_const_cells_agree mods cx env ee /\
          (ghost_sites_placed ctx GG z /\
           (keep_ctor ==> ctor_immutable_kept lo (stmts_accesses mods stmts) c0 cx s tn z tt)) /\
          ?j. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
          (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
          (lvo,idx,cond) (p,dst,nb,sd,stage) (H,j,rs,ee,GG,tt,z)))
    (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
      (!ir u. r = IntRet ir u ==> keep_ctor ==>
        ctor_immutable_kept lo (stmts_accesses mods stmts) c0 cx s tn u (SND gt)))
Proof
  pure_rewrite_tac[for_array_loop_exit_def] >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  conj_tac >- (irule storage_trace_frame_bind_all >> simp[storage_trace_frame_read_result] >>
    gen_tac >> irule storage_trace_frame_ignore_bind >> simp[storage_trace_frame_state_updates] >>
    irule storage_trace_frame_finally >> simp[storage_trace_frame_pop_scope] >>
    irule storage_trace_frame_try >> simp[storage_trace_frame_loop_handler] >>
    irule storage_trace_frame_ignore_bind >> simp[storage_trace_frame_return,evaluate_storage_trace_frame]) >>
  conj_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all body_inv_no_phi_mods >> simp[]) >>
  ho_match_mp_tac (BETA_RULE (Q.INST [
    `cur` |-> `cur`,
    `Keep` |-> `\GG tt z. ghost_sites_placed ctx GG z /\
      (keep_ctor ==> ctor_immutable_kept lo
        (stmts_accesses mods stmts) c0 cx s tn z tt)`,
    `Guard` |-> `body_const_cells_agree mods cx env`,
    `Entry` |-> `\H ei v j z GG tt.
      for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
        (cx,c0,bc,extend_local env id typ F,sb0,stmts) (e0,sa0,s0,G0,tn0)
        (idx,p,dst,lvo,len,inst,nb)
        (H,for_captured_storage_round_scope id tyv ei v,j,z,GG,tt) /\
      bodyFullForArrayRound$nonslot_stage_at stage GG tt z /\
      ghost_sites_placed ctx GG z /\
      (keep_ctor ==> ctor_immutable_kept lo [] c0 cx s tn z tt)`]
    for_captured_storage_cons_from_stages_mods_kept)) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "head" >>
  conj_tac >- suspend "body" >> suspend "backedge"
QED

Resume for_captured_storage_round_from_head_kept[head]:
  strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon es.storage_trace` >>
  `valid_horizon cx st0 H0 es.storage_trace` by
    simp[Abbr `H0`,GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> for_captured_storage_live _ _ _ _ _ _ _`
    (qspec_then `H0` (drule_then (strip_assume_tac o REWRITE_RULE [for_captured_storage_live_def]))) >>
  irule gas_outcome_full_mods_post_mono >>
  qpat_assum `storage_trace_domain _ _ _ ==> gas_outcome_full_mods F _ _ _ _ _ _ _ _` drule >>
  disch_then (irule_at Any) >> reverse conj_tac >- simp[] >>
  rpt gen_tac >> BETA_TAC >> disch_then strip_assume_tac >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rename1 `a::rs = DROP j vs` >>
  rename1 `read_result cx a es = (INL v,es)` >>
  `j = k` by
    (qpat_assum `a::rs = DROP j vs` (mp_tac o AP_TERM ``LENGTH : eval_result list -> num``) >>
     qpat_assum `a::rs = DROP k vs` (mp_tac o AP_TERM ``LENGTH : eval_result list -> num``) >>
     simp[NoAsms,LENGTH_DROP] >> decide_tac) >>
  qpat_x_assum `j = k` SUBST_ALL_TAC >>
  qexists `v` >>
  qpat_assum `ee = for_captured_storage_round_scope _ _ _ _`
    (fn th => simp[NoAsms,GSYM th] >>
      conj_tac >- (pure_rewrite_tac[th,for_captured_storage_round_scope_def] >>
        simp[NoAsms,evaluation_state_fupdfupds])) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_round_from_head_kept[body]:
  map_every qx_gen_tac [`v`,`eb`,`GG`,`tt`,`z`] >> strip_tac >>
  `for_captured_storage_round_scope id tyv (es with gas_obs := []) v = eb` by
    simp[for_captured_storage_round_scope_def,evaluation_state_fupdfupds] >>
  `eb.storage_trace = es.storage_trace` by simp[for_captured_storage_round_scope_def] >>
  qabbrev_tac `H0 = storage_trace_horizon eb.storage_trace` >>
  `valid_horizon cx st0 H0 eb.storage_trace` by simp[Abbr `H0`,GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H eb.storage_trace ==>
     for_captured_storage_round_entry _ _ _ _ _ _ /\ _`
    (qspec_then `H0` (drule_then mp_tac)) >>
  qpat_assum `for_captured_storage_round_scope _ _ _ _ = eb`
    (fn th => simp[NoAsms,th,for_captured_storage_round_entry_def]) >>
  strip_tac >> suspend "invoke"
QED

Resume for_captured_storage_round_from_head_kept[backedge]:
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `si.cs_current_bb = incr` (SUBST_ALL_TAC o SYM) >>
  irule for_captured_storage_backedge >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`a`,`out`,`si`,`sk`,`sl`,`sm`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_round_from_head_kept[invoke]:
  qabbrev_tac `ei = es with gas_obs := []` >>
  `body_const_cells_agree mods cx env ei` by simp[Abbr `ei`] >>
  `eb = ei with scopes := (FEMPTY |+ (id,<|assignable := F; type := tyv; value := v|>))::ei.scopes` by
    (qpat_assum `for_captured_storage_round_scope _ _ _ _ = eb` mp_tac >>
     simp[for_captured_storage_round_scope_def,Abbr `ei`]) >>
  `bc.ce_modules = mods` by (irule contract_inv_cenv_modules >> goal_assum (drule_at Any)) >>
  `c0.ce_modules = mods` by
    (qpat_assum `cenv_top_ext c0 bc eb.scopes`
       (mp_tac o REWRITE_RULE [cenv_top_ext_def]) >>
     disch_then (mp_tac o AP_TERM ``compile_env_ce_modules`` o CONJUNCT1) >> simp[]) >>
  qpat_assum `eb = ei with scopes := _` (fn eq =>
    qpat_assum `expr_sim_inv_mods _ bc cx _ eb` (assume_tac o PURE_REWRITE_RULE[eq])) >>
  RULE_ASSUM_TAC BETA_RULE >>
  `!H. valid_horizon cx st0 H eb.storage_trace ==>
     stmt_state_rel H ctx func bc cx eb z /\ storage_well_formed_on cx eb (FST H) /\
     ghost_inv_at (DF H) lo d bc cx eb GG tt z` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H eb.storage_trace ==>
       for_captured_storage_round_entry _ _ _ _ _ _ /\ _`
       (qspec_then `H` (drule_then mp_tac)) >>
     qpat_assum `for_captured_storage_round_scope _ _ _ _ = eb`
       (fn eq => simp[NoAsms,eq,for_captured_storage_round_entry_def])) >>
  suspend "invoke_body"
QED

Resume for_captured_storage_round_from_head_kept[invoke_body]:
  qpat_assum `frame_ret_ok_full_mods F _ _ _ _ _ _`
    (mp_then (Pat `frame_ret_ok_full_mods F _ _ _ _ _ _`) mp_tac (BETA_RULE for_storage_body_invoke_full_kept)) >>
  disch_then (fn th =>
    qpat_assum `expr_sim_inv_mods _ bc cx _ (_ with scopes := _)`
      (fn pre => qpat_assum `c0.ce_modules = mods` (fn eq =>
        mp_then (Pat `expr_sim_inv_mods _ _ _ _ _`) mp_tac th (REWRITE_RULE [eq] pre)))) >>
  disch_then (fn th => qpat_assum `supported_stmts (main_module mods) bindings stmts`
    (mp_then (Pat `supported_stmts _ _ _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `type_stmts _ ret_ty stmts = _`
    (mp_then (Pat `type_stmts _ _ _ = _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `stmts_env bc (InLoop exit incr) ret_ty stmts sb0 = _`
    (mp_then (Pat `stmts_env _ _ _ _ _`) mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `stmts_env _ _ _ (MAP gas_shadow_stmt _) _ = _`
      (mp_then (Pat `stmts_env _ _ _ (MAP gas_shadow_stmt _) _`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `lookup_var idx z = _`
    (mp_then (Pat `lookup_var _ _ = SOME (n2w _)`) mp_tac th)) >>
  disch_then (fn th => qpat_assum `lookup_var p z = _`
    (mp_then (Pat `lookup_var _ _ = _`) mp_tac th)) >>
  disch_then (drule_at (Pat `eval_operand _ _ = _`)) >>
  qpat_assum `eb = ei with scopes := _` (fn eq =>
    disch_then (mp_tac o PURE_REWRITE_RULE[GSYM eq])) >>
  disch_then (qspecl_then [`exps`,`tops`,`st0`,`GG`,`tt`] mp_tac) >>
  (impl_tac >- (conj_tac >- (qpat_assum `c0.ce_modules = mods` (SUBST1_TAC o SYM) >>
                              first_assum ACCEPT_TAC) >>
                 rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ (eval_stmts cx stmts)
    (eb,z,GG,tt) Qraw _` >>
  qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ CleanPost _` >>
  irule gas_outcome_full_mods_post_mono >>
  qexistsl [`CleanPost`,
    `\H res ee gt r. ?ex. res = INR ex /\
      (!tail. stmt_exit_ptr (RetQ H) (ee with gas_obs := tail) (INR ex) gt r) /\
      halt_exit H cx ee (INR ex) r /\
      (ctx_has_dalloca ctx ==>
        !u. r = Halt u \/ (?ir. r = IntRet ir u) ==> allocas_below_fmp u) /\
      (!ir u. r = IntRet ir u ==>
         ctor_immutable_kept lo (stmts_accesses mods stmts) bc cx z tt u (SND gt))`] >>
  conj_tac >- (simp[Abbr `CleanPost`]) >>
  conj_tac >- suspend "body_exit" >>
  qunabbrev_tac `CleanPost` >>
  ho_match_mp_tac for_body_cleanup_from_raw_landing_mods_kept >>
  conj_tac >- (qpat_assum `eb = ei with scopes := _` SUBST1_TAC >> simp[]) >>
  conj_tac >-
    (qpat_assum `bc.ce_modules = mods` (fn eq =>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ Qraw _`
        (ACCEPT_TAC o PURE_REWRITE_RULE [eq]))) >>
  suspend "raw_land"
QED

Resume for_captured_storage_round_from_head_kept[body_exit]:
  BETA_TAC >> rpt gen_tac >>
  disch_then (qx_choose_then `exc` strip_assume_tac) >>
  qexists `exc` >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >-
    (qpat_assum `ctx_has_dalloca ctx ==> !u. _` mp_tac >>
     qpat_assum `halt_exit H cx ee (INR exc) r` mp_tac >>
     qpat_assum `!tail. stmt_exit_ptr (RetQ H) _ (INR exc) gt r` mp_tac >>
     simp[NoAsms,exprSimDefsTheory.halt_exit_def] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  rpt strip_tac >>
  irule storage_round_ctor_frame >>
  qexistsl [`bc`,`eb.scopes`,`tt`,`z`] >>
  rpt conj_tac >> asm_rewrite_tac [] >> first_assum (drule_then ACCEPT_TAC)
QED

Resume for_captured_storage_round_from_head_kept[raw_land]:
  map_every qx_gen_tac [`H`,`raw`,`ef`,`G1`,`tn1`,`t`] >>
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >>
  simp[NoAsms,Abbr `Qraw`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `valid_horizon cx st0 H eb.storage_trace` by
    (qpat_assum `?xs. !tail. eval_stmts _ _ _ = _`
       (qx_choose_then `xs` (qspec_then `[]`
         (mp_then (Pat `f st = (res,st')`) mp_tac valid_horizon_frame))) >>
     simp[evaluation_state_accfupds,cj 2 evaluate_storage_trace_frame]) >>
  `body_const_cells_agree mods cx env ef` by
    (`body_const_cells_agree mods cx (extend_local env id typ F) (ef with gas_obs := [])` suffices_by simp[] >>
     irule body_const_cells_agree_stmts >>
     qpat_assum `?xs. !tail. eval_stmts _ _ _ = _`
       (qx_choose_then `xs` (qspec_then `[]` (irule_at (Pat `eval_stmts _ _ _ = _`)))) >>
     qexists `ret_ty` >> simp[Abbr `ei`,evaluation_state_fupdfupds]) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (qpat_assum `eb.storage_trace = es.storage_trace` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> for_captured_storage_live _ _ _ _ _ _ _`
    (qspec_then `H` (drule_then (strip_assume_tac o REWRITE_RULE [for_captured_storage_live_def]))) >>
  qpat_assum `!H. valid_horizon _ _ H eb.storage_trace ==> stmt_state_rel _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` (drule_then strip_assume_tac)) >>
  `ghost_sites_placed ctx G1 (if raw = INL () then jump_to incr t else t)` by
    (qpat_assum `?c3. stmt_lands _ _ raw t /\ _`
       (qx_choose_then `c3` (map_every assume_tac o CONJUNCTS)) >>
     Cases_on `raw = INL ()` >>
     simp[gasOriginGhostSitePlacementTheory.ghost_sites_placed_jump_to]) >>
  `keep_ctor ==> ctor_immutable_kept lo (stmts_accesses mods stmts) c0 cx
      s tn (if raw = INL () then jump_to incr t else t) tn1` by
    (disch_tac >>
     `ctor_immutable_kept lo (stmts_accesses mods stmts) c0 cx s tn t tn1` by
       (irule storage_round_ctor_frame >>
        qexistsl [`bc`,`eb.scopes`,`tt`,`z`] >>
        rpt conj_tac >> asm_rewrite_tac [] >> first_assum (drule_then ACCEPT_TAC)) >>
     Cases_on `raw = INL ()` >>
     asm_simp_tac bool_ss [ctor_immutable_kept_def,jump_to_def,venom_state_accfupds] >>
     qpat_assum `ctor_immutable_kept lo _ c0 cx s tn t tn1`
       (ACCEPT_TAC o PURE_REWRITE_RULE [ctor_immutable_kept_def])) >>
  suspend "land_at"
QED

Resume for_captured_storage_round_from_head_kept[land_at]:
  `expr_sim_inv_mods c0.ce_modules c0 cx env ei /\ lookup_scopes id ei.scopes = NONE` by simp[Abbr `ei`] >>
  `!x. not_fresh_at sa0 x ==> not_fresh_at sb0 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `!x. bop = Var x ==> not_fresh_at sb0 x` by
    metis_tac[freshWritesTheory.not_fresh_at_mono] >>
  `value_has_type tyv v` by
    (`state_well_typed eb` by
       (qpat_assum `expr_sim_inv_mods _ bc cx _ eb`
         (strip_assume_tac o REWRITE_RULE [expr_sim_inv_mods_def]) >> first_assum ACCEPT_TAC) >>
     drule lookup_scopes_state_well_typed_value_has_type >>
     disch_then (qspec_then `id` mp_tac) >>
     qpat_assum `eb = ei with scopes := _` (fn th => simp[NoAsms,th,lookup_scopes_def,FLOOKUP_UPDATE])) >>
  `bc.ce_return_buf = c0.ce_return_buf /\ bc.ce_return_pc = c0.ce_return_pc` by
    (qpat_assum `cenv_top_ext c0 bc eb.scopes`
       (fn th => simp[MATCH_MP stmtFragPtrTheory.cenv_top_ext_return_buf th,
                      MATCH_MP cenv_top_ext_return_pc th])) >>
  `ret_pc_ok c0 sa0 z` by fs[ret_pc_ok_def] >>
  `return_buf_frame d c0 sa0 z` by
    (qpat_assum `!x sz. c0.ce_return_buf = _ ==> not_fresh_at sa0 x` mp_tac >>
     qpat_assum `return_buf_frame d bc sb0 z` mp_tac >>
     qpat_assum `bc.ce_return_buf = c0.ce_return_buf` mp_tac >>
     rpt (pop_assum kall_tac) >> disch_tac >>
     Cases_on `d` >- simp[return_buf_frame_def] >>
     PairCases_on `x` >> simp[return_buf_frame_def] >> metis_tac[]) >>
  `stmt_state_rel H ctx func c0 cx ei z` by
    (`ei = eb with scopes := ei.scopes` by
       (qpat_assum `eb = ei with scopes := _` (fn th => simp[NoAsms,th,evaluation_state_component_equality])) >>
     pop_assum SUBST1_TAC >> irule stmt_state_rel_pop_top_ext >>
     reverse conj_tac >- (qexists `bc` >> simp[]) >>
     qpat_assum `eb = ei with scopes := _` (fn th => simp[th,FDOM_FUPDATE])) >>
  qpat_assum `stmt_state_rel H ctx func c0 cx ei z`
    (mp_then Any strip_assume_tac stmt_state_rel_local_ptrs_alloca) >>
  `w2n dst + nb <= z.vs_alloca_next` by (drule_all alloca_site_registered_below >> simp[]) >>
  `!name b sz. local_region c0 ei.scopes z name b sz ==>
    w2n dst + nb <= b \/ b + sz <= w2n dst` by
    (rpt strip_tac >>
     `not_local_ptr c0 ei.scopes p` by metis_tac[exprSimOperandsTheory.fresh_not_local_ptr] >>
     drule_all local_ptrs_rel_alloca_disjoint >> simp[loweringStateRelDefsTheory.regions_disjoint_def]) >>
  `bodyFullForArrayRound$nonslot_stage_at stage G1 tn1
       (if raw = INL () then jump_to incr t else t)` by
    (qpat_assum `?c3. stmt_lands _ _ _ _ /\ _`
       (qx_choose_then `c3` (map_every assume_tac o CONJUNCTS)) >>
     irule bodyFullForArrayRoundTheory.nonslot_stage_at_frame >>
     qexistsl [`GG`,`z`,`tt`] >>
     `!x. lookup_var x (if raw = INL () then jump_to incr t else t) = lookup_var x t` by
       (Cases_on `raw = INL ()` >> simp[lookup_var_def,jump_to_def]) >>
     `(if raw = INL () then jump_to incr t else t).vs_allocas = t.vs_allocas` by
       (Cases_on `raw = INL ()` >> simp[jump_to_def]) >>
     asm_rewrite_tac[] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac
     >- (qx_gen_tac `x` >> disch_tac >>
         `not_fresh_at sb0 x` by
           (qpat_assum `!x. not_fresh_at (SND (FST stage)) x ==> _`
              (drule_then ACCEPT_TAC)) >>
         qpat_assum `!x. not_fresh_at sb0 x ==> FLOOKUP G1 x = _ /\ _`
           (qspec_then `x` mp_tac) >> simp[]) >>
     map_every qx_gen_tac [`x`,`w`] >> strip_tac >>
     `not_fresh_at sb0 x` by
       (qpat_assum `!x. not_fresh_at (SND (FST stage)) x ==> _`
          (drule_then ACCEPT_TAC)) >>
     qpat_assum `!x w. not_fresh_at sb0 x /\ lookup_var x z = SOME w ==> _`
       (drule_all_then ACCEPT_TAC)) >>
  suspend "apply_land"
QED

Resume for_captured_storage_round_from_head_kept[apply_land]:
  (* The landing starts from the reached scoped body entry. *)
  mp_tac (Q.INST [`s` |-> `z`, `G` |-> `GG`, `tn` |-> `tt`]
    (BETA_RULE (SPEC_ALL for_storage_body_post_land_at_mods))) >>
  qpat_assum `eb = ei with scopes := _` (fn eq => pure_rewrite_tac[GSYM eq]) >>
  impl_tac >-
    (qpat_assum `inst.inst_id = sd.cs_next_id` (SUBST1_TAC o SYM) >>
     rpt (conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     conj_tac >-
       (qpat_assum `?c3. stmt_lands _ _ raw t /\ _`
          (qx_choose_then `c3` (map_every assume_tac o CONJUNCTS)) >>
        qexists_tac `c3` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "pack_landing"
QED

Resume for_captured_storage_round_from_head_kept[pack_landing]:
  strip_tac >> qexistsl [`sc`,`rest`,`b`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac
  >- (disch_tac >> qpat_assum `b ==> ?c. stmt_lands _ _ _ _ /\ _`
       (drule_then (qx_choose_then `c` strip_assume_tac)) >>
      reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `c = c0` SUBST_ALL_TAC >>
      simp_tac bool_ss [for_array_loop_post_def] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_tac >>
  qpat_x_assum `~b ==> evaluate_type _ _ = _ /\ _` (drule_then strip_assume_tac) >>
  suspend "pack_live"
QED

Resume for_captured_storage_round_from_head_kept[pack_live]:
  conj_tac >- simp[] >>
  conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (
    `ei.storage_trace = es.storage_trace` by simp[Abbr `ei`] >>
    `(ef with scopes := rest).storage_trace =
       em.storage_trace ++ (extra ++ delta')` by simp[APPEND_ASSOC] >>
    `(if raw = INL () then jump_to incr t else t).vs_current_bb = incr /\
     (if raw = INL () then jump_to incr t else t).vs_inst_idx = 0` by simp[] >>
    pure_rewrite_tac[for_captured_storage_live_def] >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    conj_tac >- (qexists `extra ++ delta'` >> first_assum ACCEPT_TAC) >>
    conj_tac >- (qexistsl [`off`,`root`,`path`,`delta`] >>
                 rpt conj_tac >> first_assum ACCEPT_TAC) >>
    rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise for_captured_storage_round_from_head_kept

Theorem for_captured_storage_round_from_head:
  (contract_inv mods exps ctx bc cx /\ module_body_inv mods bc.ce_module tops bc cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmts (main_module mods) bindings stmts /\
  (!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) stmts ==>
      EXISTS (occurs_abi_decode_target target o SND) mods) /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\ well_formed_type_value tyv /\
  32 * type_slot_size tyv <= nb /\
  id NOTIN FDOM env.var_types /\ type_stmts (extend_local env id typ F) ret_ty stmts = SOME env_b /\
  stmts_exprs_ok bc stmts /\
  ~supported_stmts_expr_exists
    (unallocated_bare_global_root bc (extend_local env id typ F)) stmts /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmts stmts) /\
         IS_SOME (FLOOKUP (extend_local env id typ F).bare_global_assignable key) ==>
         IS_SOME (FLOOKUP bc.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmts stmts) /\
  frame_ret_ok_full_mods F mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty /\
  stmts_env bc (InLoop exit incr) ret_ty stmts sb0 = (bc1,sb1) /\
  stmts_env (gas_shadow_env T bc) (InLoop exit incr) ret_ty (MAP gas_shadow_stmt stmts) shadow_sb0 = (gas_shadow_env T bc1,shadow_sb1) /\
  gas_shadow_state sb0 shadow_sb0 /\ gas_shadow_state sb1 shadow_sb1 /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sb0 sb1 func /\ fn_has_code shadow_sb0 shadow_sb1 shadow_func /\
  (!H. dead_lo_ok H (DF H) lo bc cx) /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved bc sb0 /\ local_ptrs_reserved c0 sb0 /\ local_ptrs_reserved c0 sa0 /\
  (!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb0 x) /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa0 x) /\
  (!x sz. c0.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x) /\
  sa0.cs_next_id <= sb0.cs_next_id /\ sa0.cs_next_var <= sb0.cs_next_var /\
  sbExpr.cs_next_var <= sb0.cs_next_var /\
  ~block_is_terminated sb0 /\ not_fresh_at sb0 idx /\ not_fresh_at sb0 p /\
  (!x. lvo = Var x ==> not_fresh_at sb0 x) /\ (!lbl. lvo <> Label lbl) /\
  MEM inst (fn_insts func) /\ inst.inst_outputs = [p] /\ inst.inst_id = sd.cs_next_id /\
  ~not_fresh_at sa0 p /\ ~not_fresh_at sa0 idx /\ ~not_fresh_at sa0 out /\
  emit_jmp_if_not_terminated incr sb1 = ((),sj) /\ fn_has_code sb1 sj func /\
  si.cs_current_bb = incr /\ si.cs_current_insts = [] /\
  sb.cs_current_bb = exit /\ sb.cs_current_insts = [] /\ ~block_is_terminated sb /\
  emit_op ADD [Var idx; Lit 1w] si = (Var out,sk) /\
  emit_inst ASSIGN [Var out] [idx] sk = ((),sl) /\
  emit_inst JMP [Label cond] [] sl = ((),sm) /\ fn_has_code si sm func /\
  not_fresh_at si idx /\ p <> idx /\ p <> out /\
  ~not_fresh_at (SND (FST stage)) idx /\ ~not_fresh_at (SND (FST stage)) out /\
  (!x. not_fresh_at (SND (FST stage)) x ==> not_fresh_at sb0 x) /\
  (!x. lvo = Var x ==> x <> idx /\ x <> out) /\ (!x. bop = Var x ==> x <> idx /\ x <> out) /\
  ~s.vs_halted /\ (!f inst u. frag_reachable ctx func s f inst u ==> dalloca_fmp_headroom inst u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,es,G,tn,s)) /\
  body_const_cells_agree mods cx env es /\
  gas_admissible (eval_for cx tyv id stmts cur (a::rs)) (stmt_res_ok lctx) es /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (es with gas_obs := gs) =
        (INL T,es with gas_obs := gs)) /\
  (storage_trace_domain cx st0 es.storage_trace ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (es,s,G,tn)
      (\H res eb GG tt z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (es with gas_obs := []) v /\
          read_result cx a es = (INL v,es) /\
          for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
            (cx,c0,bc,extend_local env id typ F,sb0,stmts) (e0,sa0,s0,G0,tn0)
            (idx,p,dst,lvo,len,inst,nb) (H,eb,j,z,GG,tt) /\
          bodyFullForArrayRound$nonslot_stage_at stage GG tt z /\
          ghost_sites_placed ctx GG z /\
          eval_operand bop z = SOME slot /\ op_taint tt bop = {} /\ a::rs = DROP j vs)
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r)) ==>
  gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
    (bind (read_result cx a) (\v. ignore_bind (push_scope_with_var id tyv v)
      (finally (try (ignore_bind (eval_stmts cx stmts) (return F)) handle_loop_exception) pop_scope)))
    (es,s,G,tn)
    (\H res ee GG tt z. ee.gas_obs = [] /\ ~z.vs_halted /\
      ?b. res = INL b /\
        (b ==> for_array_loop_post (DF,lo,d,ctx,func) c0 cx lctx
          (e0,sa0,s0,G0,tn0) sb H (INL ()) ee GG tt z /\
          ghost_sites_placed ctx GG z) /\
        (~b ==> body_const_cells_agree mods cx env ee /\
          ghost_sites_placed ctx GG z /\
          ?j. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
          (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
          (lvo,idx,cond) (p,dst,nb,sd,stage) (H,j,rs,ee,GG,tt,z)))
    (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r)
Proof
  strip_tac >>
  mp_tac (Q.INST [`keep_ctor` |-> `F`] for_captured_storage_round_from_head_kept) >>
  pure_rewrite_tac[IMP_CLAUSES,AND_CLAUSES,FORALL_SIMP] >>
  disch_then ho_match_mp_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
