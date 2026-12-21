Theory forCapturedStorageHeadPrefix
Ancestors
  forCapturedStorageLive bodyFullForStorageCapture bodyFullForStorage
  forIterCondition forStorageHeadFrame bodyFullShared
  vyperInterpreter vyperState loweringPosts fragGasOriginPtrLoop
  exprPtrUnwrapRuntimeFrame slotCopyExecution freshWrites
  bodyPtrDefs stmtSimDefs compileEnv emitHelper venomState venomExecSemantics ptrDiscipline
  venomInst vyperStorageFootprint vyperStoragePlaceObserved vyperTypeValues
  words finite_map list rich_list

Theorem captured_live_index[local]:
  for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,loop_body)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,bd,vs,len)
    (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,rs,ei,G,tn,s) ==>
  k = LENGTH vs - LENGTH rs
Proof
  rewrite_tac[for_captured_storage_live_def] >> strip_tac >>
  `LENGTH rs = LENGTH vs - k` by
    (qpat_assum `rs = DROP k vs` (fn th => rewrite_tac[th,LENGTH_DROP])) >>
  map_every (fn q => qpat_assum q mp_tac)
    [`LENGTH rs = LENGTH vs - k`,`k <= len`,`len = LENGTH vs`] >>
  POP_ASSUM_LIST (K decide_tac)
QED

Theorem captured_tail_guard[local]:
  k + LENGTH rs = len ==>
  !live. (k = len \/ live <= k) <=>
    rs = [] \/ ~(len - SUC (PRE (LENGTH rs)) < live)
Proof
  Cases_on `rs` >> simp[] >> decide_tac
QED

Theorem for_captured_storage_checked_condition:
  for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,loop_body)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,Dynamic cap,vs,len)
    (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,rs,ei,G,tn,s) /\
  valid_horizon cx st0 H ei.storage_trace /\ dead_lo_ok H (DF H) lo c0 cx /\
  lookup_block cond func.fn_blocks = SOME bb /\
  bb.bb_instructions = iter_checked_prefix tr iid name bop idx lvo ++
    [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []] /\
  ALL_DISTINCT [idx;name 0;name 1;name 2;name 3;name 4] /\
  (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) ==>
  ?r Gr tnr.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
       (OK r,Gr,tnr)) /\
    (r with vs_vars := s.vs_vars) =
      jump_to (if rs = [] \/
        FST (for_index_in_bounds cx
          (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv (Dynamic cap))),len))
          (PRE (LENGTH rs)) ei) = INL F then exit else bod) s /\
    tnr.t_mem = tn.t_mem /\ tnr.t_stor = tn.t_stor /\
    tnr.t_trans = tn.t_trans /\ tnr.t_imm = tn.t_imm /\
    (!x. ~MEM x (MAP name [0;1;2;3;4]) ==>
         lookup_var x r = lookup_var x s /\ FLOOKUP Gr x = FLOOKUP G x /\
         op_taint tnr (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  drule_then assume_tac captured_live_index >>
  drule_all_then assume_tac for_captured_storage_live_observed >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE[for_captured_storage_live_def]) >>
  drule_all for_storage_iterator_current_length >> strip_tac >>
  `op_prov G (Var idx) = NONE` by simp[op_prov_def] >>
  `allocas_from lo s` by
    (qpat_assum `ghost_inv_at (DF H) _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms, ghost_inv_at_def]) >>
  `k < dimword (:256)` by decide_tac >>
  qabbrev_tac `live = w2n (lookup_storage slot (get_storage cx ei tr))` >>
  `live < dimword (:256) /\ (n2w live:256 word) = lookup_storage slot (get_storage cx ei tr)` by
    simp[Abbr `live`, wordsTheory.w2n_lt] >>
  `(if tr then tload slot s else sload slot s) = n2w live` by simp[] >>
  `k + LENGTH rs = len` by
    (`LENGTH rs = LENGTH vs - k` by
       (qpat_assum `rs = DROP k vs` (fn th => simp[NoAsms,th,LENGTH_DROP])) >>
     map_every (fn q => qpat_assum q mp_tac)
       [`LENGTH rs = LENGTH vs - k`, `k <= len`, `len = LENGTH vs`] >>
     POP_ASSUM_LIST (K decide_tac)) >>
  `(k = len \/ live <= k) <=>
     rs = [] \/ FST (for_index_in_bounds cx
       (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv (Dynamic cap))),len))
       (PRE (LENGTH rs)) ei) = INL F` by
    (drule_then (qspec_then `live` mp_tac) captured_tail_guard >>
     simp[NoAsms, for_storage_iterator_index_guard, Abbr `live`]) >>
  qpat_assum `(k = len \/ live <= k) <=> _` (PURE_REWRITE_TAC o single o SYM) >>
  drule_all_then (qspec_then `PG` ACCEPT_TAC) for_storage_checked_condition
QED

Theorem for_captured_storage_checked_address:
  for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,loop_body)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,Dynamic cap,vs,len)
    (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,ei,G,tn,s) /\
  valid_horizon cx st0 H ei.storage_trace /\ dead_lo_ok H (DF H) lo c0 cx /\
  for_index_in_bounds cx
    (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv (Dynamic cap))),len))
    (LENGTH rs) ei = (INL T,ei) /\
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = iter_checked_prefix tr iid name bop idx lvo ++
    [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []] /\
  ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
  (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
  lookup_block bod func.fn_blocks = SOME bb /\ sa.cs_current_bb = bod /\
  sa.cs_current_insts =
    [mk_inst h MUL [Var idx; Lit (n2w (type_slot_size tyv))] [ov];
     mk_inst (h+1) ADD [Lit 1w; Var ov] [tot];
     mk_inst (h+2) ADD [bop; Var tot] [ep]] /\
  (!j. j < LENGTH sa.cs_current_insts ==>
       get_instruction bb j = SOME (fEL sa.cs_current_insts j)) /\
  ALL_DISTINCT [ov;tot;ep] /\ ~MEM idx [ov;tot;ep] /\
  (!x. bop = Var x ==> ~MEM x [ov;tot;ep]) ==>
  ?u Gu tnu.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tnu)) /\
    u = jump_to bod s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH sa.cs_current_insts|> /\
    eval_operand (Var ep) u = SOME (slot + 1w + n2w (k * type_slot_size tyv)) /\
    op_taint tnu (Var ep) = {} /\
    tnu.t_mem = tn.t_mem /\ tnu.t_stor = tn.t_stor /\
    tnu.t_trans = tn.t_trans /\ tnu.t_imm = tn.t_imm /\
    (!x. ~MEM x (MAP name [0;1;2;3;4] ++ [ov;tot;ep]) ==>
      lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
      op_taint tnu (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  `ALL_DISTINCT [idx;name 0;name 1;name 2;name 3;name 4]` by
    (qpat_assum `ALL_DISTINCT (idx :: MAP name _)` mp_tac >> simp[NoAsms]) >>
  drule_all for_captured_storage_checked_condition >>
  disch_then (qspec_then `PG` (qx_choosel_then [`r`,`Gr`,`tnr`] strip_assume_tac)) >>
  `r = jump_to bod s with vs_vars := r.vs_vars` by
    (qpat_assum `r with vs_vars := s.vs_vars = _`
       (mp_tac o AP_TERM ``λst:venom_state. st with vs_vars := r.vs_vars``) >>
     qpat_assum `for_index_in_bounds _ _ _ _ = _` (fn th => simp[NoAsms, th])) >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ _`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE[for_captured_storage_live_def]) >>
  `allocas_from lo s` by
    (qpat_assum `ghost_inv_at (DF H) _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms,ghost_inv_at_def]) >>
  `r.vs_current_bb = bod /\ r.vs_inst_idx = 0 /\ ~r.vs_halted /\
   allocas_from lo r /\ (ctx_has_dalloca ctx ==> allocas_below_fmp r)` by
    (qpat_assum `r = jump_to bod s with vs_vars := r.vs_vars` (once_rewrite_tac o single) >>
     map_every (fn q => qpat_assum q mp_tac)
       [`~s.vs_halted`, `allocas_from lo s`, `ctx_has_dalloca ctx ==> allocas_below_fmp s`] >>
     simp[NoAsms,jump_to_def,allocas_from_def,allocas_below_fmp_def] >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  `lookup_var idx r = SOME (n2w k) /\ FLOOKUP Gr idx = NONE /\ op_taint tnr (Var idx) = {}` by
    (`~MEM idx (MAP name [0;1;2;3;4])` by
       (qpat_assum `ALL_DISTINCT (idx :: MAP name _)` mp_tac >> simp[NoAsms]) >>
     qpat_assum `!x. ~MEM x (MAP name _) ==> _` (drule_then strip_assume_tac) >> simp[]) >>
  `eval_operand bop r = SOME slot /\ op_taint tnr bop = {}` by
    (Cases_on `bop`
     >- (qpat_assum `eval_operand (Lit _) s = _` mp_tac >>
         simp[NoAsms,eval_operand_def,op_taint_def])
     >- (rename1 `eval_operand (Var saved) r = _ /\ _` >>
         `~MEM saved (MAP name [0;1;2;3;4])` by
           (qpat_assum `!x. _ \/ Var saved = Var x ==> _` (qspec_then `saved` mp_tac) >> simp[NoAsms]) >>
         qpat_assum `!x. ~MEM x (MAP name _) ==> _` (drule_then strip_assume_tac) >>
         fs[eval_operand_def]) >>
     qpat_assum `!lbl. Label _ <> Label lbl` mp_tac >> simp[NoAsms]) >>
  `?u Gu tnu.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (r,Gr,tnr) [] (OK u,Gu,tnu)) /\
    u = update_var ep (slot + 1w + n2w (k * type_slot_size tyv))
          (update_var tot (1w + n2w (k * type_slot_size tyv))
            (update_var ov (n2w (k * type_slot_size tyv)) r)) with
          vs_inst_idx := LENGTH sa.cs_current_insts /\
    eval_operand (Var ep) u = SOME (slot + 1w + n2w (k * type_slot_size tyv)) /\
    op_taint tnu (Var ep) = {} /\
    tnu.t_mem = tnr.t_mem /\ tnu.t_stor = tnr.t_stor /\
    tnu.t_trans = tnr.t_trans /\ tnu.t_imm = tnr.t_imm /\
    (!x. ~MEM x [ov;tot;ep] ==>
       lookup_var x u = lookup_var x r /\ FLOOKUP Gu x = FLOOKUP Gr x /\
       op_taint tnu (Var x) = op_taint tnr (Var x))` by
    (mp_tac (Q.INST [`bd` |-> `Dynamic cap`, `sa` |-> `sa`, `n` |-> `type_slot_size tyv`,
      `s` |-> `r`, `G` |-> `Gr`, `tn` |-> `tnr`, `base_op` |-> `bop`]
      for_storage_array_head_address) >>
     PURE_REWRITE_TAC[vyperASTTheory.bound_case_def] >> BETA_TAC >>
     PURE_REWRITE_TAC[COND_CLAUSES, APPEND] >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then (qx_choosel_then [`u`,`Gu`,`tnu`] strip_assume_tac) >>
     qexistsl [`u`,`Gu`,`tnu`] >>
     qpat_assum `tnu = _` (fn th => simp[th])) >>
  qexistsl [`u`,`Gu`,`tnu`] >>
  conj_tac >- (rpt gen_tac >> irule gas_origin_ptr_path_trans >>
     qexistsl [`Gr`,`r`,`tnr`] >> simp[]) >>
  conj_tac >-
    (qpat_assum `u = _` (once_rewrite_tac o single) >>
     qpat_assum `r = jump_to bod s with vs_vars := r.vs_vars` (once_rewrite_tac o single) >>
     simp[NoAsms,update_var_def]) >>
  simp[] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> simp[]
QED

(* Choose the scalar execution once. Only the child observation and its
   relational frame depend on the current horizon. *)
Theorem for_captured_storage_head_prefix:
  lookup_block cond func.fn_blocks = SOME cb /\
  cb.bb_instructions = (if reread then
    iter_checked_prefix tr iid name bop idx lvo ++
      [mk_inst jid JNZ [Var (name 4); Label exit; Label bod] []]
    else [mk_inst (h - 2) EQ [Var idx;lvo] [dv];
          mk_inst (h - 1) JNZ [Var dv;Label exit;Label bod] []]) /\
  (reread ==> (?cap. bd = Dynamic cap) /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    for_index_in_bounds cx
      (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)) (LENGTH rs) ei = (INL T,ei)) /\
  lookup_block bod func.fn_blocks = SOME bb /\ saCopy.cs_current_bb = bod /\
  saCopy.cs_current_insts =
    [mk_inst h MUL [Var idx;Lit (n2w (type_slot_size tyv))] [ov]] ++
    (if (case bd of Fixed _ => F | Dynamic _ => T)
     then [mk_inst (h + 1) ADD [Lit 1w;Var ov] [tot]] else []) ++
    [mk_inst (h + if (case bd of Fixed _ => F | Dynamic _ => T) then 2 else 1) ADD
       [bop;Var (if (case bd of Fixed _ => F | Dynamic _ => T) then tot else ov)] [ep]] /\
  (!j. j < LENGTH saCopy.cs_current_insts ==>
       get_instruction bb j = SOME (fEL saCopy.cs_current_insts j)) /\
  ALL_DISTINCT (if (case bd of Fixed _ => F | Dynamic _ => T)
                then [dv;ov;tot;ep] else [dv;ov;ep]) /\
  outs = (if reread then MAP name [0;1;2;3;4] else [dv]) ++
    (case bd of Fixed _ => [ov;ep] | Dynamic _ => [ov;tot;ep]) /\
  (!H. dead_lo_ok H (DF H) lo c0 cx) /\
  (!x. MEM x outs ==> ~not_fresh_at sa0 x) /\
  ~MEM idx outs /\ ~MEM p outs /\
  (!x. lvo = Var x ==> ~MEM x outs) /\
  (!x. bop = Var x ==> ~MEM x outs) /\
  sbExpr.cs_next_var <= saCopy.cs_next_var /\
  local_ptrs_reserved c0 sa0 /\
  (!x cap. c0.ce_return_buf = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa0 x) /\
  (!x cap. c0.ce_return_pc = SOME (PtrVar (Var x) cap) ==> not_fresh_at sa0 x) /\
  storage_trace_domain cx st0 ei.storage_trace /\
  (!H. valid_horizon cx st0 H ei.storage_trace ==>
       ?k. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,loop_body)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,bd,vs,len)
         (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,ei,G,tn,s)) ==>
  ?k u Gu tnu.
    a::rs = DROP k vs /\ k < len /\ rs = DROP (SUC k) vs /\
    a = PlaceR (StoragePlace tr
      ((if (case bd of Fixed _ => F | Dynamic _ => T) then slot + 1w else slot) +
       n2w (k * type_slot_size tyv)) tyv) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
         (OK u,Gu,tnu)) /\
    u.vs_current_bb = saCopy.cs_current_bb /\
    u.vs_inst_idx = LENGTH saCopy.cs_current_insts /\ ~u.vs_halted /\
    eval_operand (Var ep) u = SOME
      ((if (case bd of Fixed _ => F | Dynamic _ => T) then slot + 1w else slot) +
       n2w (k * type_slot_size tyv)) /\ op_taint tnu (Var ep) = {} /\
    (eval_operand bop u = SOME slot /\ op_taint tnu bop = {} /\
     slot_copy_external saCopy bop) /\
    !H. valid_horizon cx st0 H ei.storage_trace ==>
      for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,typ,loop_body)
        (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,tyv,bd,vs,len)
        (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,ei,G,tn,s) /\
      storage_place_observed H (StoragePlace tr
        ((if (case bd of Fixed _ => F | Dynamic _ => T) then slot + 1w else slot) +
         n2w (k * type_slot_size tyv)) tyv) /\
      stmt_state_rel H ctx func c0 cx ei u /\
      storage_well_formed_on cx ei (FST H) /\
      ghost_inv_at (DF H) lo d c0 cx ei Gu tnu u /\
      (alloca_history func u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
       s0.vs_alloca_next <= u.vs_alloca_next /\
       (!x w. not_fresh_at sa0 x /\ lookup_var x s0 = SOME w ==>
              lookup_var x u = SOME w) /\
       (!aid b. FLOOKUP s0.vs_allocas aid = SOME b ==>
                FLOOKUP u.vs_allocas aid = SOME b) /\
       (!x. not_fresh_at sa0 x ==>
            FLOOKUP Gu x = FLOOKUP G0 x /\
            op_taint tnu (Var x) = op_taint tn0 (Var x)) /\
       alloca_frame c0 e0 sa0 s0 c0 ei u /\
       !aid off sz i.
         FLOOKUP s0.vs_allocas aid = SOME (off,sz) /\ aid < sa0.cs_next_id /\
         (!name b sz'. local_region c0 e0.scopes s0 name b sz' ==>
                       off + sz <= b \/ b + sz' <= off) /\
         off <= i /\ i < off + sz /\ i IN tnu.t_mem ==> i IN tn0.t_mem) /\
      return_buf_frame d c0 sa0 u /\ ret_pc_ok c0 sa0 u /\
      u.vs_current_bb = saCopy.cs_current_bb /\
      u.vs_inst_idx = LENGTH saCopy.cs_current_insts /\ ~u.vs_halted /\
      allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
      lookup_var idx u = SOME (n2w k) /\ FLOOKUP Gu idx = NONE /\
      op_taint tnu (Var idx) = {} /\ eval_operand lvo u = SOME (n2w len) /\
      op_prov Gu lvo = NONE /\ op_taint tnu lvo = {} /\
      lookup_var p u = SOME dst /\ ptr_covers Gu tnu p u nb /\
      eval_operand (Var ep) u = SOME
        ((if (case bd of Fixed _ => F | Dynamic _ => T) then slot + 1w else slot) +
         n2w (k * type_slot_size tyv)) /\ op_taint tnu (Var ep) = {} /\
      u.vs_allocas = s.vs_allocas /\ u.vs_alloca_next = s.vs_alloca_next /\
      u.vs_memory = s.vs_memory /\ u.vs_immutables = s.vs_immutables /\
      tnu.t_mem = tn.t_mem /\
      (!name b sz. local_region c0 ei.scopes u name b sz <=>
                   local_region c0 ei.scopes s name b sz) /\
      !x. ~MEM x outs ==>
        lookup_var x u = lookup_var x s /\ FLOOKUP Gu x = FLOOKUP G x /\
        op_taint tnu (Var x) = op_taint tn (Var x)
Proof
  strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon ei.storage_trace` >>
  `valid_horizon cx st0 H0 ei.storage_trace` by
    simp[Abbr `H0`, GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?k. _`
    (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `k` assume_tac) >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H0,k,_,_,_,_,_)`
    (mp_then Any assume_tac captured_live_index) >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H0,k,_,_,_,_,_)`
    (mp_then Any (qspec_then `st0` mp_tac) for_captured_storage_live_child) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  CONV_TAC (REDEPTH_CONV (FIRST_CONV [REWR_CONV LET_THM,BETA_CONV])) >> strip_tac >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H0,k,_,_,_,_,_)`
    (strip_assume_tac o REWRITE_RULE[for_captured_storage_live_def]) >>
  `allocas_from lo s` by
    (qpat_assum `ghost_inv_at (DF H0) _ _ _ _ _ _ _ _` mp_tac >>
     simp[NoAsms, ghost_inv_at_def]) >>
  `len < 2 ** 256` by
    (qpat_assum `len < dimword (:256)` mp_tac >> simp[NoAsms, wordsTheory.dimword_def]) >>
  `?u Gu tnu.
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tnu)) /\
    u = jump_to bod s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH saCopy.cs_current_insts|> /\
    u.vs_current_bb = saCopy.cs_current_bb /\
    u.vs_inst_idx = LENGTH saCopy.cs_current_insts /\ ~u.vs_halted /\
    eval_operand (Var ep) u = SOME
      ((if (case bd of Fixed _ => F | Dynamic _ => T) then slot + 1w else slot) +
       n2w (k * type_slot_size tyv)) /\ op_taint tnu (Var ep) = {} /\
    tnu.t_mem = tn.t_mem /\ tnu.t_stor = tn.t_stor /\
    tnu.t_trans = tn.t_trans /\ tnu.t_imm = tn.t_imm /\
    (!x. ~MEM x outs ==> lookup_var x u = lookup_var x s /\
      FLOOKUP Gu x = FLOOKUP G x /\ op_taint tnu (Var x) = op_taint tn (Var x))` by
    (Cases_on `reread` >- suspend "checked" >> suspend "entry_bound") >>
  qexistsl [`k`,`u`,`Gu`,`tnu`] >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qpat_assum `a = PlaceR _` mp_tac >> Cases_on `bd` >> simp[NoAsms]) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "saved_operand" >>
  suspend "framed"
QED

Resume for_captured_storage_head_prefix[checked]:
  qpat_assum `T ==> _` (fn th => strip_assume_tac (MP th TRUTH)) >>
  rename1 `bd = Dynamic cap` >>
  qpat_x_assum `bd = Dynamic cap` SUBST_ALL_TAC >>
  qpat_x_assum `cb.bb_instructions = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `outs = _` (SUBST_ALL_TAC o PURE_REWRITE_RULE[COND_CLAUSES] o
    BETA_RULE o PURE_REWRITE_RULE[vyperASTTheory.bound_case_def]) >>
  `ALL_DISTINCT [ov;tot;ep] /\ ~MEM idx [ov;tot;ep] /\
   (!x. bop = Var x ==> ~MEM x [ov;tot;ep])` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`ALL_DISTINCT (if _ then _ else _)`, `~MEM idx (_ ++ _)`,
        `!x. bop = Var x ==> ~MEM x (_ ++ _)`] >> simp[NoAsms]) >>
  qpat_x_assum `saCopy.cs_current_insts = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])` by
    (qpat_assum `!x. lvo = Var x ==> ~MEM x (_ ++ _)` mp_tac >>
     qpat_assum `!x. bop = Var x ==> ~MEM x (_ ++ _)` mp_tac >>
     simp[NoAsms, MEM_APPEND, DISJ_IMP_THM]) >>
  `dead_lo_ok H0 (DF H0) lo c0 cx` by simp[] >>
  mp_tac (Q.INST [`H` |-> `H0`, `sa` |-> `saCopy`] for_captured_storage_checked_address) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`u`,`Gu`,`tnu`] strip_assume_tac) >>
  `u.vs_current_bb = saCopy.cs_current_bb /\
   u.vs_inst_idx = LENGTH saCopy.cs_current_insts /\ ~u.vs_halted` by
    (qpat_assum `u = jump_to bod s with <|vs_vars := _; vs_inst_idx := _|>`
       (once_rewrite_tac o single) >>
     qpat_assum `saCopy.cs_current_bb = bod` (once_rewrite_tac o single) >>
     qpat_assum `~s.vs_halted` mp_tac >> simp[NoAsms,jump_to_def]) >>
  qexistsl [`u`,`Gu`,`tnu`] >>
  PURE_REWRITE_TAC[vyperASTTheory.bound_case_def] >> BETA_TAC >>
  PURE_REWRITE_TAC[COND_CLAUSES] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_head_prefix[entry_bound]:
  qpat_x_assum `cb.bb_instructions = _` (assume_tac o PURE_REWRITE_RULE[COND_CLAUSES]) >>
  `outs = if (case bd of Fixed _ => F | Dynamic _ => T)
          then [dv;ov;tot;ep] else [dv;ov;ep]` by
    (qpat_assum `outs = _` (once_rewrite_tac o single) >> Cases_on `bd` >> simp[NoAsms]) >>
  qpat_x_assum `outs = _` SUBST_ALL_TAC >>
  drule_all for_storage_array_head_prefix_at_prov >>
  disch_then (qspec_then `PG` (qx_choosel_then [`u`,`Gu`,`tnu`] strip_assume_tac)) >>
  `tnu.t_mem = tn.t_mem /\ tnu.t_stor = tn.t_stor /\
   tnu.t_trans = tn.t_trans /\ tnu.t_imm = tn.t_imm` by
    (qpat_assum `tnu = _` (once_rewrite_tac o single) >> simp[NoAsms]) >>
  `u = jump_to bod s with <|vs_vars := u.vs_vars; vs_inst_idx := LENGTH saCopy.cs_current_insts|>` by
    (qpat_assum `u = _` (once_rewrite_tac o single) >>
     Cases_on `bd` >> simp[NoAsms,update_var_def,jump_to_def]) >>
  qexistsl [`u`,`Gu`,`tnu`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_head_prefix[saved_operand]:
  Cases_on `bop`
  >- (qpat_assum `eval_operand (Lit _) s = _` mp_tac >>
      simp[NoAsms, eval_operand_def, op_taint_def, slot_copy_external_def])
  >- (rename1 `slot_copy_external saCopy (Var x)` >>
      `not_fresh_at sbExpr x` by
        (qpat_assum `!y. Var x = Var y ==> not_fresh_at sbExpr y`
           (qspec_then `x` mp_tac) >> simp[NoAsms]) >>
      `not_fresh_at saCopy x` by
        (irule freshWritesTheory.not_fresh_at_mono >> qexists `sbExpr` >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      `~MEM x outs` by
        (qpat_assum `!y. Var x = Var y ==> ~MEM y _`
           (qspec_then `x` mp_tac) >> simp[NoAsms]) >>
      qpat_assum `!y. ~MEM y _ ==> (lookup_var y u = _) /\ _`
        (qspec_then `x` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      strip_tac >> qpat_assum `eval_operand (Var x) s = _` mp_tac >>
      qpat_assum `op_taint tn (Var x) = {}` mp_tac >>
      qpat_assum `op_taint tnu (Var x) = op_taint tn (Var x)` (rewrite_tac o single) >>
      qpat_assum `lookup_var x u = lookup_var x s`
        (fn th => simp[NoAsms, eval_operand_def, th]) >>
      rpt strip_tac >> irule slot_copy_not_fresh_external >> first_assum ACCEPT_TAC) >>
  qpat_assum `!lbl. Label _ <> Label lbl` mp_tac >> simp[NoAsms]
QED

Resume for_captured_storage_head_prefix[framed]:
  qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?k. _` (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `j` assume_tac) >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H,j,_,_,_,_,_)`
    (mp_then Any assume_tac captured_live_index) >>
  `j = k` by
    (qpat_assum `j = LENGTH vs - LENGTH (a::rs)` (rewrite_tac o single) >>
     qpat_assum `k = LENGTH vs - LENGTH (a::rs)` (rewrite_tac o single)) >>
  qpat_x_assum `j = k` SUBST_ALL_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H,k,_,_,_,_,_)`
        (mp_then Any (qspec_then `st0` mp_tac) for_captured_storage_live_child) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      Cases_on `bd` >> simp[NoAsms, LET_THM]) >>
  qpat_assum `for_captured_storage_live _ _ _ _ _ _ (H,k,_,_,_,_,_)`
    (strip_assume_tac o REWRITE_RULE[for_captured_storage_live_def]) >>
  MATCH_MP_TAC (CONV_RULE (REDEPTH_CONV (FIRST_CONV [REWR_CONV LET_THM,BETA_CONV]))
    for_storage_array_prefix_frame) >>
  qexistsl [`bod`,`bb`] >>
  `!j. j < LENGTH saCopy.cs_current_insts ==>
       ?inst. get_instruction bb j = SOME inst /\ inst.inst_opcode <> ALLOCA` by
    (qx_gen_tac `j` >> disch_tac >> qexists `EL j saCopy.cs_current_insts` >>
     conj_tac >- (first_assum irule >> first_assum ACCEPT_TAC) >>
     qpat_assum `j < LENGTH saCopy.cs_current_insts` mp_tac >>
     qpat_assum `saCopy.cs_current_insts = _` (rewrite_tac o single) >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `bd` >> simp[] >> strip_tac
     >- (`j = 0 \/ j = 1` suffices_by (strip_tac >> simp[EL, mk_inst_def]) >> decide_tac) >>
     `j = 0 \/ j = 1 \/ j = 2` suffices_by (strip_tac >> simp[EL, mk_inst_def]) >> decide_tac) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise for_captured_storage_head_prefix
