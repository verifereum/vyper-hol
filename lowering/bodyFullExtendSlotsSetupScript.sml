Theory bodyFullExtendSlotsSetup
Ancestors
  bodyFullExtendMemory bodyFullStoreSlotsAddresses placeStoreSlots
  exprSimCopy exprLoweringProps freshWrites fragExec fragGasOriginPtrLoop
  fragGasOriginPtrDead typedMemoryCopy stmtSimStoreCopy typedCopyOriginPtrBase
  assignTuplePtrCopyLen bodyPtrDefs ptrDiscipline venomState context
  emitHelper arithmetic words

Triviality extend_slots_header_add:
  emit_op ADD [target;Lit 1w] a = (bop,b) /\ fn_has_code a b func /\
  eval_operand target s = SOME dw /\ op_taint tn target = {} /\
  allocas_from lo s /\ allocas_below_fmp s /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\
  s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?p t H un.
    bop = Var p /\ not_fresh_at b p /\
    eval_operand bop t = SOME (dw+1w) /\ op_taint un bop = {} /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,H,un)) /\
    store_copy_normalize s t = s /\
    allocas_from lo t /\ allocas_below_fmp t /\ ~t.vs_halted /\
    t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts /\
    un.t_mem = tn.t_mem /\ un.t_stor = tn.t_stor /\ un.t_trans = tn.t_trans /\ un.t_imm = tn.t_imm /\
    (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP H x = FLOOKUP G x /\ op_taint un (Var x) = op_taint tn (Var x))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `eval_operand (Lit 1w) s = SOME 1w /\ op_taint tn (Lit 1w) = {} /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp s)` by simp[eval_operand_def,op_taint_def] >>
  drule_all (CONV_RULE (LAND_CONV (SIMP_CONV (srw_ss()) []))
    (Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`] store_address_binop_uniform)) >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`]
    (qx_choosel_then [`p`,`t`,`H`,`un`] (map_every assume_tac o CONJUNCTS))) >>
  qexistsl [`p`,`t`,`H`,`un`] >>
  simp[store_copy_normalize_def, update_var_def, venom_state_component_equality,
    allocas_below_fmp_def] >> fs[allocas_below_fmp_def] >> first_assum ACCEPT_TAC
QED

Triviality extend_slots_setup_taint_operand:
  copy_old_operand a op /\ (!x. not_fresh_at a x ==> op_taint un (Var x) = op_taint tn (Var x)) ==>
  op_taint un op = op_taint tn op
Proof
  Cases_on `op` >> simp[copy_old_operand_def,op_taint_def]
QED

Triviality extend_slots_setup_bounds:
  w2n (old:bytes32)+32+N*ss <= w2n (fmp:bytes32) /\
  w2n (dw:bytes32)+1+(i+N)*ds <= dimword(:256) ==>
  w2n old+32 < dimword(:256) /\
  w2n (n2w (w2n old+32):bytes32) = w2n old+32 /\
  w2n (n2w (w2n old+32):bytes32) + N*ss < dimword(:256) /\
  w2n (dw+n2w (1+i*ds)) + N*ds <= dimword(:256)
Proof
  strip_tac >> `w2n (fmp:bytes32) < dimword(:256)` by simp[w2n_lt] >>
  `w2n old+32 < dimword(:256)` by decide_tac >>
  `w2n (dw+n2w (1+i*ds)) <= w2n dw+1+i*ds` by
    (`dw+n2w (1+i*ds) = n2w (w2n dw+(1+i*ds))` by
       simp[GSYM word_add_n2w] >>
     pop_assum SUBST1_TAC >> PURE_REWRITE_TAC[w2n_n2w,ADD_ASSOC] >>
     irule MOD_LESS_EQ >> simp[]) >>
  simp[w2n_n2w,LESS_MOD] >> fs[RIGHT_ADD_DISTRIB] >> decide_tac
QED

Triviality extend_slots_setup_normalize_fields:
  store_copy_normalize s u = s ==>
  u.vs_memory = s.vs_memory /\ u.vs_labels = s.vs_labels /\
  u.vs_call_ctx = s.vs_call_ctx /\ u.vs_allocas = s.vs_allocas /\
  u.vs_alloca_next = s.vs_alloca_next /\ u.vs_fmp = s.vs_fmp /\
  u.vs_initial_fmp = s.vs_initial_fmp /\
  (allocas_below_fmp u <=> allocas_below_fmp s)
Proof
  simp[store_copy_normalize_def,venom_state_component_equality] >>
  strip_tac >> simp[allocas_below_fmp_def]
QED

Theorem extend_slots_setup_path:
  emit_op ADD [Var scratch;Lit 32w] sa = (src_data,sp) /\
  emit_op ADD [target;Lit 1w] sp = (dst_data,sq) /\
  emit_op MUL [Var old_len;Lit (n2w ds)] sq = (off_op,sr) /\
  emit_op ADD [dst_data;off_op] sr = (dest,su) /\
  fn_has_code sa sp func /\ fn_has_code sp su func /\ fn_inst_ids_distinct func /\
  not_fresh_at sa scratch /\ copy_old_operand sa target /\ not_fresh_at sa old_len /\
  lookup_var old_len s = SOME (n2w i) /\ op_taint tn (Var old_len) = {} /\
  lookup_var scratch s = SOME old /\ ptr_covers G tn scratch s (32+N*ss) /\
  eval_operand target s = SOME dw /\ op_taint tn target = {} /\
  w2n dw+1+(i+N)*ds <= dimword(:256) /\
  w2n s.vs_initial_fmp <= w2n old /\ w2n old+32+N*ss <= w2n s.vs_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?src_ptr dst_ptr u Gu tu.
    src_data = Var src_ptr /\ dest = Var dst_ptr /\
    not_fresh_at su src_ptr /\ not_fresh_at su dst_ptr /\ ci_mono sa su /\
    eval_operand src_data u = SOME (n2w (w2n old+32)) /\
    eval_operand dest u = SOME (dw+n2w (1+i*ds)) /\
    op_taint tu src_data = {} /\ op_taint tu dest = {} /\
    ptr_covers Gu tu src_ptr u (N*ss) /\
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu)) /\
    store_copy_normalize s u = s /\
    (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
      FLOOKUP Gu x = FLOOKUP G x /\ op_taint tu (Var x) = op_taint tn (Var x)) /\
    u.vs_memory = s.vs_memory /\ u.vs_labels = s.vs_labels /\
    u.vs_call_ctx = s.vs_call_ctx /\ u.vs_allocas = s.vs_allocas /\
    u.vs_alloca_next = s.vs_alloca_next /\ u.vs_fmp = s.vs_fmp /\
    u.vs_initial_fmp = s.vs_initial_fmp /\
    tu.t_mem = tn.t_mem /\ tu.t_stor = tn.t_stor /\ tu.t_trans = tn.t_trans /\ tu.t_imm = tn.t_imm /\
    allocas_from lo u /\ lo <= u.vs_alloca_next /\ allocas_below_fmp u /\
    ~u.vs_halted /\ u.vs_current_bb = su.cs_current_bb /\ u.vs_inst_idx = LENGTH su.cs_current_insts /\
    w2n (n2w (w2n old+32):bytes32) = w2n old+32 /\
    w2n (n2w (w2n old+32):bytes32)+N*ss < dimword(:256) /\
    w2n (dw+n2w (1+i*ds))+N*ds <= dimword(:256) /\
    w2n u.vs_initial_fmp <= w2n (n2w (w2n old+32):bytes32) /\
    w2n (n2w (w2n old+32):bytes32)+N*ss <= w2n u.vs_fmp
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all extend_slots_setup_bounds >> disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `d0 = <|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>` >>
  drule_all extend_payload_base >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,`d0`]
    (qx_choosel_then [`src_ptr`,`v`,`Gv`,`tv`] (map_every assume_tac o CONJUNCTS))) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK v,Gv,tv)` by
    (gen_tac >> irule gas_origin_ptr_path_from_no_dead >> fs[Abbr `d0`]) >>
  `store_copy_normalize s v = s` by
    fs[typed_copy_state_frame_def,store_copy_normalize_def,venom_state_component_equality] >>
  `eval_operand target v = SOME dw` by
    metis_tac[typed_copy_state_frame_operand,copy_old_operand_def] >>
  `op_taint tv target = {}` by metis_tac[extend_slots_setup_taint_operand] >>
  `ci_mono sa sp /\ ci_mono sp sq /\ ci_mono sq sr /\ ci_mono sr su` by
    (rpt conj_tac >> metis_tac[ci_mono_emit_op,pairTheory.SND]) >>
  `ci_mono sq su /\ ci_mono sp su /\ ci_mono sa su` by metis_tac[ci_mono_trans] >>
  `fn_has_code sp sq func /\ fn_has_code sq su func` by
    (irule fn_has_code_split >> fs[ci_mono_def]) >>
  `!x. (not_fresh_at sa x ==> not_fresh_at sp x /\ not_fresh_at sq x) /\
    (not_fresh_at sp x ==> not_fresh_at sq x /\ not_fresh_at su x)` by
    metis_tac[ci_mono_trans,ci_mono_def,not_fresh_at_mono] >>
  drule_all extend_slots_header_add >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,`Gv`] strip_assume_tac) >>
  rename1 `gas_origin_ptr_path F _ (v,Gv,tv) [] (OK h,Gh,th)` >>
  `lookup_var old_len h = SOME (n2w i) /\ op_taint th (Var old_len) = {} /\
   not_fresh_at sq old_len /\ (ctx_has_dalloca ctx ==> allocas_below_fmp h)` by metis_tac[] >>
  `!x. dst_data = Var x ==> not_fresh_at sq x` by simp[] >>
  drule_all store_scaled_address_uniform >>
  disch_then (qspecl_then [`explicit`,`PG`,`Gh`] strip_assume_tac) >>
  rename1 `gas_origin_ptr_path F _ (h,Gh,th) [] (OK u,Gu,tu)` >>
  rename1 `dest = Var dst_ptr` >>
  `store_copy_normalize s u = s` by metis_tac[store_slots_normalize_compose] >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tu)` by
    (gen_tac >> irule gas_origin_ptr_path_trans >> qexistsl [`Gv`,`v`,`tv`] >> simp[] >>
     irule gas_origin_ptr_path_trans >> qexistsl [`Gh`,`h`,`th`] >> simp[]) >>
  `!x. not_fresh_at sp x ==> lookup_var x u = lookup_var x v /\
     FLOOKUP Gu x = FLOOKUP Gv x /\ op_taint tu (Var x) = op_taint tv (Var x)` by metis_tac[] >>
  `ptr_covers Gu tu src_ptr u (N*ss)` by (irule ptr_covers_lookup_frame >> metis_tac[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s /\
     FLOOKUP Gu x = FLOOKUP G x /\ op_taint tu (Var x) = op_taint tn (Var x)` by metis_tac[] >>
  `eval_operand src_data u = SOME (n2w (w2n old+32)) /\ op_taint tu src_data = {}` by
    gvs[eval_operand_def,ptr_covers_def] >>
  `eval_operand dest u = SOME (dw+n2w (1+i*ds))` by fs[GSYM word_add_n2w,WORD_ADD_ASSOC] >>
  qpat_assum `store_copy_normalize s u = s`
    (mp_tac o MATCH_MP extend_slots_setup_normalize_fields) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qexistsl [`src_ptr`,`dst_ptr`,`u`,`Gu`,`tu`] >> fs[] >>
  `w2n s.vs_fmp < dimword(:256)` by simp[w2n_lt] >> decide_tac
QED
