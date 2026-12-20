(* Composition of the fixed RawLog data continuation. *)
Theory bodyFullRawLogFixedCompose
Ancestors
  bodyFullIfExpReach bodyFullHashKeccakFixed
  bodyFullRawLogFixedBoundary bodyFullRawLogFixedTransport bodySimFull gasOutcomeFullCompose gasOutcomeFull
  gasOutcomeFullStmts gasOutcomeFullGuarded gasShadowState gasShadow bodyFullShared
  exprLoweringProps exprOperandVar exprSimProps exprSimWordArgs
  stmtSimDefs exprSimMemDefs exprSimDefs gasExemptCert
  vyperStorageTrace vyperStorageFootprint loweringPosts bodyPtrDefs
  loweringShapeDefs vyperInterpreter vyperState vyperValue vyperEvent
  venomState words list rich_list arithmetic finite_map pred_set
  contextRawReachable ptrDiscipline unitMemInv
  exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] gasOutcomeInitialDomainMods
  bodyAugGuardedPrefixMods bodyFullValueBindPath createSizeExit staticWriteExit

(* Reanchor the scalar child's frame across the scratch allocation. *)
Theorem raw_log_fixed_data_reanchor:
  compile_alloc_buffer 32 sa = (buf,sd) /\
  expr_type data = BaseT (BytesT (Fixed 32)) /\
  post_value_type cenv data = expr_type data /\
  expr_post H ctx func cenv cx data es sd sm u ee v op t /\
  stmt_state_rel H ctx func cenv cx es s /\
  local_ptrs_reserved cenv sa /\
  sa.cs_next_var <= sd.cs_next_var /\ sa.cs_next_id <= sd.cs_next_id /\
  u.vs_memory = s.vs_memory /\
  (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s) /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
     FLOOKUP u.vs_allocas aid = SOME entry) ==>
  expr_post H ctx func cenv cx data es sa sm s ee v op t
Proof
  strip_tac >>
  `wb_frame cenv es es sa s u` by
    simp[wb_frame_def, locals_kept_mem] >>
  `wb_frame cenv es ee sa s t` by
    (irule wb_frame_trans >>
     simp[] >> conj_tac
     >- (qexistsl [`es`, `sd`, `u`] >> simp[] >>
         metis_tac[expr_post_frame]) >>
     metis_tac[]) >>
  `~expr_has_effect data ==> pure_frame cenv func es sa s t` by
    (strip_tac >> irule pure_frame_trans >> simp[] >>
     qexistsl [`es`, `sd`, `u`] >>
     fs[expr_post_def, pure_frame_def] >>
     rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
  fs[expr_post_def, wb_frame_def, expr_val_at_def,
     compileEnvTheory.is_word_type_def] >> first_assum MATCH_ACCEPT_TAC
QED

(* Endpoint hypotheses are universally closed: this proof does not depend on
   the independent concrete allocation or MSTORE/LOG publications. *)
Theorem raw_log_fixed_data_full_from_endpoints:
  (!data cenv ret_ty ty topics dflt call_sa vv call_sb sm buf sd func ctx
      cx st0 ee DF lo explicit PG s G tn d.
    expr_type data = BaseT (BytesT (Fixed 32)) /\
    compile_call compile_expr cenv ret_ty ty RawLog [topics;data] dflt call_sa = (vv,call_sb) /\
    compile_alloc_buffer 32 sm = (buf,sd) /\ fn_has_code sm sd func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sm /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ghost_sites_placed ctx G s /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      stmt_state_rel H ctx func cenv cx ee s /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn s /\ return_buf_frame d cenv sm s /\
      alloca_history func s /\ ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
      s.vs_inst_idx = LENGTH sm.cs_current_insts) ==>
    ?u Gu tnu p w. !H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,Gu,tnu) /\
      stmt_state_rel H ctx func cenv cx ee u /\ storage_well_formed_on cx ee (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx ee Gu tnu u /\ return_buf_frame d cenv sd u /\
      ghost_sites_placed ctx Gu u /\
      alloca_history func u /\ s.vs_alloca_next <= u.vs_alloca_next /\
      ~u.vs_halted /\ u.vs_current_bb = sd.cs_current_bb /\
      u.vs_inst_idx = LENGTH sd.cs_current_insts /\ buf.buf_operand = Var p /\
      not_fresh_at sd p /\ eval_operand buf.buf_operand u = SOME w /\ ptr_covers Gu tnu p u 32 /\
      FLOOKUP u.vs_allocas sm.cs_next_id = SOME (w2n w,32) /\ w2n w + 32 < dimword (:256) /\
      u.vs_memory = s.vs_memory /\ tnu.t_mem = tn.t_mem UNION new_site_bytes s u /\
      (!x. not_fresh_at sm x ==> lookup_var x u = lookup_var x s) /\
      (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==> FLOOKUP u.vs_allocas aid = SOME entry) /\
      (!aid b n. aid < sm.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (b,n) ==>
        regions_disjoint (w2n w) 32 b n) /\
      (!name b n. local_region cenv ee.scopes u name b n ==> regions_disjoint (w2n w) 32 b n) /\
      (!i. i < lo /\ i IN tnu.t_mem ==> i IN tn.t_mem) /\
      ghost_kept_at lo cenv ee sm G tn s Gu tnu) ==>
  (!buf data_op sm s1 ops sb alloc_sa data_sa func cenv ctx sa data ann es_call dflt
      cx st0 ee DF lo explicit PG es s0 bs s G tn G0 tn0 d word p w vals.
    ~cx.txn.is_static /\
    emit_void MSTORE [buf.buf_operand;data_op] sm = ((),s1) /\
    emit_inst LOG (Lit (n2w (LENGTH ops)) :: REVERSE ops ++ [Lit 32w;buf.buf_operand]) [] s1 = ((),sb) /\
    compile_alloc_buffer 32 alloc_sa = (buf,data_sa) /\ fn_has_code alloc_sa data_sa func /\
    fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    ghost_sites_placed ctx G s /\
    LENGTH ops < dimword (:256) /\ sa.cs_next_id <= alloc_sa.cs_next_id /\
    sa.cs_next_var <= sm.cs_next_var /\
    EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (buf.buf_operand::data_op::ops) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
    expr_type data = BaseT (BytesT (Fixed 32)) /\ post_value_type cenv data = expr_type data /\
    expr_type (Call ann RawLog es_call dflt) = NoneT /\
    post_value_type cenv (Call ann RawLog es_call dflt) = NoneT /\
    expr_has_effect (Call ann RawLog es_call dflt) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      expr_post H ctx func cenv cx data es sa sm s0 ee (BytesV bs) data_op s /\
      expr_store_bound cx (expr_type data) (BytesV bs) data_op s /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn s /\
      ptr_val_ok cx (post_value_type cenv data) (BytesV bs) data_op G tn s /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\ alloca_history func s /\
      s0.vs_alloca_next <= s.vs_alloca_next /\ LENGTH bs = 32 /\
      eval_operand data_op s = SOME word /\ TAKE 32 (word_to_bytes_be word) = bs /\
      buf.buf_operand = Var p /\ eval_operand buf.buf_operand s = SOME w /\ ptr_covers G tn p s 32 /\
      FLOOKUP s.vs_allocas alloc_sa.cs_next_id = SOME (w2n w,32) /\ w2n w + 32 < dimword (:256) /\
      (!name b n. local_region cenv ee.scopes s name b n ==> regions_disjoint (w2n w) 32 b n) /\
      (!aid b n. aid < sa.cs_next_id /\ FLOOKUP s0.vs_allocas aid = SOME (b,n) ==>
        regions_disjoint (w2n w) 32 b n) /\
      eval_operands ops s = SOME (MAP event_value_to_word vals) /\
      EVERY (\op. op_taint tn op = {}) ops /\ ~s.vs_halted /\
      s.vs_current_bb = sm.cs_current_bb /\ s.vs_inst_idx = LENGTH sm.cs_current_insts) /\
    ((?H. valid_horizon cx st0 H ee.storage_trace) ==>
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 s tn) ==>
    ?u G2 tn2. !H. valid_horizon cx st0 H ee.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK u,G2,tn2) /\
      expr_post H ctx func cenv cx (Call ann RawLog es_call dflt) es sa sb s0
        (ee with logs := ee.logs ++ [encode_raw_event_values cx.txn.target vals bs]) NoneV (Lit 0w) u /\
      expr_store_bound cx (expr_type (Call ann RawLog es_call dflt)) NoneV (Lit 0w) u /\
      u.vs_current_bb = sb.cs_current_bb /\ u.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func u /\ s0.vs_alloca_next <= u.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx
        (ee with logs := ee.logs ++ [encode_raw_event_values cx.txn.target vals bs]) G2 tn2 u /\
      ghost_sites_placed ctx G2 u /\
      ptr_val_ok cx (post_value_type cenv (Call ann RawLog es_call dflt)) NoneV (Lit 0w) G2 tn2 u /\
      (~is_word_type (post_value_type cenv (Call ann RawLog es_call dflt)) ==>
        ptr_buf_ok cenv (Call ann RawLog es_call dflt) (Lit 0w) G2 u) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2 /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 u tn2) ==>
  (!buf data_op sm s1 ops sb alloc_sa data_sa func cenv ctx sa data ann es_call dflt
      cx st0 ee DF lo explicit PG es s0 bs s G tn G0 tn0 d word p w vals.
    cx.txn.is_static /\
    emit_void MSTORE [buf.buf_operand;data_op] sm = ((),s1) /\
    emit_inst LOG (Lit (n2w (LENGTH ops)) :: REVERSE ops ++ [Lit 32w;buf.buf_operand]) [] s1 = ((),sb) /\
    compile_alloc_buffer 32 alloc_sa = (buf,data_sa) /\ fn_has_code alloc_sa data_sa func /\
    fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
    LENGTH ops < dimword (:256) /\ sa.cs_next_id <= alloc_sa.cs_next_id /\
    sa.cs_next_var <= sm.cs_next_var /\
    EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (buf.buf_operand::data_op::ops) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x) /\
    expr_type data = BaseT (BytesT (Fixed 32)) /\ post_value_type cenv data = expr_type data /\
    expr_type (Call ann RawLog es_call dflt) = NoneT /\
    post_value_type cenv (Call ann RawLog es_call dflt) = NoneT /\
    expr_has_effect (Call ann RawLog es_call dflt) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
      expr_post H ctx func cenv cx data es sa sm s0 ee (BytesV bs) data_op s /\
      expr_store_bound cx (expr_type data) (BytesV bs) data_op s /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn s /\
      ptr_val_ok cx (post_value_type cenv data) (BytesV bs) data_op G tn s /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\ alloca_history func s /\
      s0.vs_alloca_next <= s.vs_alloca_next /\ LENGTH bs = 32 /\
      eval_operand data_op s = SOME word /\ TAKE 32 (word_to_bytes_be word) = bs /\
      buf.buf_operand = Var p /\ eval_operand buf.buf_operand s = SOME w /\ ptr_covers G tn p s 32 /\
      FLOOKUP s.vs_allocas alloc_sa.cs_next_id = SOME (w2n w,32) /\ w2n w + 32 < dimword (:256) /\
      (!name b n. local_region cenv ee.scopes s name b n ==> regions_disjoint (w2n w) 32 b n) /\
      (!aid b n. aid < sa.cs_next_id /\ FLOOKUP s0.vs_allocas aid = SOME (b,n) ==>
        regions_disjoint (w2n w) 32 b n) /\
      eval_operands ops s = SOME (MAP event_value_to_word vals) /\
      EVERY (\op. op_taint tn op = {}) ops /\ ~s.vs_halted /\
      s.vs_current_bb = sm.cs_current_bb /\ s.vs_inst_idx = LENGTH sm.cs_current_insts) ==>
    ?u G2 tn2. !H. valid_horizon cx st0 H ee.storage_trace ==>
      u.vs_call_ctx.cc_static /\
      (MEM func ctx.ctx_functions ==>
        static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : value + exception)
          (Abort ExHalt_abort u) /\
        static_write_request_agreement H cx.txn.target ctx ee.requests
          (Abort ExHalt_abort u)) /\
      gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) []
        (Abort ExHalt_abort u,G2,tn2)) ==>
  (!DF lo d ctx shadow_ctx PG func shadow_func cenv cx data es sd data_op sm
      shadow_sd shadow_sm sa shadow_sa s0 G0 tn0 st0 vals ops ann es_call dflt
      buf s1 sb ret_ty ty topics call_sa vv call_sb env es0.
    expr_body_pre_mods mods cenv cx env (Call ann RawLog es_call dflt) es0 /\
    MEM data es_call /\ expr_sim_inv_mods mods cenv cx env es /\
    expr_sim_full bool$F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type data) data es /\
    lower_value compile_expr cenv (expr_type data) data sd = (data_op,sm) /\
    lower_value compile_expr (gas_shadow_env T cenv) (expr_type data)
      (gas_shadow_expr data) shadow_sd = (data_op,shadow_sm) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
    gas_shadow_state sd shadow_sd /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sd func /\ fn_has_code sd sm func /\
    fn_has_code shadow_sa shadow_sd shadow_func /\ fn_has_code shadow_sd shadow_sm shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!fn inst t. frag_reachable ctx func s0 fn inst t ==> dalloca_fmp_headroom inst t) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s0 /\
    !bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
    ghost_sites_placed ctx G0 s0 /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
    gas_admissible (bind (eval_expr cx data) (read_result cx)) expr_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
    gas_admissible
      (bind (bind (eval_expr cx data) (read_result cx))
        (\v. do bs <- lift_option_type (dest_BytesV v) "raw_log data";
                type_check (LENGTH vals <= 4) "raw_log too many topics";
                check_not_static cx;
                push_log (encode_raw_event_values cx.txn.target vals bs);
                return NoneV od)) expr_res_ok es /\
    LENGTH vals <= 4 /\ LENGTH ops = LENGTH vals /\ LENGTH ops < dimword (:256) /\
    EVERY (\op. (!x. op = Var x ==> not_fresh_at sa x) /\ (!l. op <> Label l)) ops /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      eval_operands ops s0 = SOME (MAP event_value_to_word vals) /\
      EVERY (\op. op_taint tn0 op = {}) ops) /\
    expr_type data = BaseT (BytesT (Fixed 32)) /\
    post_value_type cenv data = expr_type data /\
    evaluate_type (get_tenv cx) (expr_type data) = SOME (BaseTV (BytesT (Fixed 32))) /\
    expr_type (Call ann RawLog es_call dflt) = NoneT /\
    post_value_type cenv (Call ann RawLog es_call dflt) = NoneT /\
    expr_has_effect (Call ann RawLog es_call dflt) /\
    compile_alloc_buffer 32 sa = (buf,sd) /\
    compile_alloc_buffer 32 shadow_sa = (buf,shadow_sd) /\
    emit_inst MSTORE [buf.buf_operand;data_op] [] sm = ((),s1) /\
    emit_inst LOG (Lit (n2w (LENGTH ops)) :: REVERSE ops ++ [Lit 32w;buf.buf_operand]) [] s1 = ((),sb) /\
    fn_has_code sm sb func /\
    compile_call compile_expr cenv ret_ty ty RawLog [topics;data] dflt call_sa = (vv,call_sb) ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) cenv.ce_modules cx st0
      (bind (bind (eval_expr cx data) (read_result cx))
        (\v. do bs <- lift_option_type (dest_BytesV v) "raw_log data";
                type_check (LENGTH vals <= 4) "raw_log too many topics";
                check_not_static cx;
                push_log (encode_raw_event_values cx.txn.target vals bs);
                return NoneV od)) (es,s0,G0,tn0)
      (\H res ee G tn t. ?v. res = INL v /\
        expr_post H ctx func cenv cx (Call ann RawLog es_call dflt)
          es sa sb s0 ee v (Lit 0w) t /\
        expr_store_bound cx (expr_type (Call ann RawLog es_call dflt)) v (Lit 0w) t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        ghost_sites_placed ctx G t /\
        alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_val_ok cx (post_value_type cenv (Call ann RawLog es_call dflt)) v (Lit 0w) G tn t /\
        (~is_word_type (post_value_type cenv (Call ann RawLog es_call dflt)) ==>
          ptr_buf_ok cenv (Call ann RawLog es_call dflt) (Lit 0w) G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 t tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r))
Proof
  disch_then (mk_asm "alloc_endpoint") >>
  disch_then (mk_asm "tail_endpoint") >>
  disch_then (mk_asm "static_tail_endpoint") >>
  rpt gen_tac >> strip_tac >>
  irule gas_outcome_full_mods_initial_domain >>
  conj_tac >- suspend "source_frame" >>
  conj_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  `!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s0 /\ storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0 /\ return_buf_frame d cenv sa s0 /\
    alloca_history func s0 /\ ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts` by
    (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s0` by
    (strip_tac >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s0 /\ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  `?u Gu tnu p w. !H. valid_horizon cx st0 H es.storage_trace ==>
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (s0,G0,tn0) [] (OK u,Gu,tnu) /\
      stmt_state_rel H ctx func cenv cx es u /\ storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es Gu tnu u /\ return_buf_frame d cenv sd u /\
      ghost_sites_placed ctx Gu u /\
      alloca_history func u /\ s0.vs_alloca_next <= u.vs_alloca_next /\
      ~u.vs_halted /\ u.vs_current_bb = sd.cs_current_bb /\
      u.vs_inst_idx = LENGTH sd.cs_current_insts /\ buf.buf_operand = Var p /\
      not_fresh_at sd p /\ eval_operand buf.buf_operand u = SOME w /\ ptr_covers Gu tnu p u 32 /\
      FLOOKUP u.vs_allocas sa.cs_next_id = SOME (w2n w,32) /\ w2n w + 32 < dimword (:256) /\
      u.vs_memory = s0.vs_memory /\ tnu.t_mem = tn0.t_mem UNION new_site_bytes s0 u /\
      (!x. not_fresh_at sa x ==> lookup_var x u = lookup_var x s0) /\
      (!aid entry. FLOOKUP s0.vs_allocas aid = SOME entry ==>
         FLOOKUP u.vs_allocas aid = SOME entry) /\
      (!aid b n. aid < sa.cs_next_id /\ FLOOKUP s0.vs_allocas aid = SOME (b,n) ==>
         regions_disjoint (w2n w) 32 b n) /\
      (!name b n. local_region cenv es.scopes u name b n ==>
         regions_disjoint (w2n w) 32 b n) /\
      (!i. i < lo /\ i IN tnu.t_mem ==> i IN tn0.t_mem) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 Gu tnu` by
    (asm "alloc_endpoint" irule >> simp[] >>
     qexistsl [`call_sa`, `call_sb`, `data`, `ARB`, `ret_ty`, `topics`, `ARB`, `vv`] >>
     simp[] >>
     qpat_assum `compile_call _ _ _ _ RawLog _ _ _ = _` mp_tac >>
     pure_rewrite_tac[exprLoweringTheory.compile_call_def] >>
     simp_tac (srw_ss()) [exprLoweringTheory.compile_call_def]) >>
  asm_x "alloc_endpoint" kall_tac >>
  irule augassign_zero_prefix_guarded_mods >>
  conj_tac >- suspend "prefix_frame" >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`Gu`, `u`, `tnu`] >>
  conj_tac >- (rpt strip_tac >> first_x_assum drule >> simp[]) >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `sa.cs_next_var <= sd.cs_next_var /\ sa.cs_next_id <= sd.cs_next_id` by
    (qspec_then `32` (qspec_then `sa` mp_tac) ci_mono_compile_alloc_buffer >>
     fs[ci_mono_def]) >>
  `local_ptrs_reserved cenv sd` by
    (irule local_ptrs_reserved_next_var >> qexists `sa` >> simp[]) >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x` by
    (rpt strip_tac >> irule not_fresh_at_mono >> qexists `sa` >> simp[] >>
     first_x_assum irule >> goal_assum (drule_at Any)) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x` by
    (rpt strip_tac >> irule not_fresh_at_mono >> qexists `sa` >> simp[] >>
     first_x_assum irule >> goal_assum (drule_at Any)) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `stmt_state_rel _ _ _ _ _ es u`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_allocas_below_fmp)) >>
  `!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t` by
    (Cases_on `ctx_has_dalloca ctx`
     >- (`!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by fs[] >>
         qpat_assum `gas_origin_ptr_path F _ (s0,G0,tn0) [] (OK u,Gu,tnu)`
           (fn path =>
             qpat_assum `!bb. MEM bb func.fn_blocks ==> _` (fn no_phi =>
               qpat_assum `!fn inst t. frag_reachable ctx func s0 fn inst t ==> _`
                 (fn safe => ACCEPT_TAC (MATCH_MP gas_origin_ptr_path_dalloca_fmp_headroom
                   (LIST_CONJ [path,no_phi,safe])))))) >>
     rpt strip_tac >> drule_all frag_reachable_members >> strip_tac >>
     simp[unitTransformDefsTheory.dalloca_fmp_headroom_def] >> strip_tac >>
     `ctx_has_dalloca ctx` by
       (simp_tac bool_ss [ctx_has_dalloca_def, EXISTS_MEM] >>
        qexists_tac `fn` >> conj_tac >- first_assum ACCEPT_TAC >>
        qexists_tac `inst` >> simp[]) >> fs[]) >>
  qpat_x_assum `expr_sim_full bool$F _ _ _ _ _ _` mp_tac >>
  rewrite_tac[expr_sim_full_def] >>
  disch_then (qspecl_then [`st0`, `sd`, `sm`, `shadow_sd`, `shadow_sm`, `data_op`,
    `u`, `Gu`, `tnu`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Qdata _` >>
  irule gas_outcome_full_mods_bind_value_path >>
  conj_tac >- simp[] >>
  conj_tac >- suspend "next_frame" >>
  conj_tac >- simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
                   storage_trace_frame_read_result] >>
  qexistsl [`\H res ee gt r. ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s`,
            `Qdata`] >>
  reverse conj_tac >-
    (conj_tac >- (simp[Abbr `Qdata`] >> rpt strip_tac >> goal_assum (drule_at Any)) >>
     BETA_TAC >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> suspend "data_next"
QED

Resume raw_log_fixed_data_full_from_endpoints[source_frame]:
  match_mp_tac storage_trace_frame_bind_all >>
  conj_tac
  >- (match_mp_tac storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  gen_tac >> BETA_TAC >> match_mp_tac storage_trace_frame_bind_all >>
  conj_tac >- simp[storage_trace_frame_lifts] >>
  gen_tac >> BETA_TAC >> match_mp_tac storage_trace_frame_ignore_bind >>
  conj_tac >- simp[storage_trace_frame_checks] >>
  match_mp_tac storage_trace_frame_ignore_bind >>
  conj_tac >- simp[storage_trace_frame_check_not_static] >>
  match_mp_tac storage_trace_frame_ignore_bind >>
  simp[storage_trace_frame_state_updates, storage_trace_frame_return]
QED

Resume raw_log_fixed_data_full_from_endpoints[prefix_frame]:
  match_mp_tac storage_trace_frame_bind_all >> conj_tac
  >- (match_mp_tac storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  gen_tac >> BETA_TAC >> match_mp_tac storage_trace_frame_bind_all >>
  conj_tac >- simp[storage_trace_frame_lifts] >>
  gen_tac >> BETA_TAC >> match_mp_tac storage_trace_frame_ignore_bind >>
  conj_tac >- simp[storage_trace_frame_checks] >>
  match_mp_tac storage_trace_frame_ignore_bind >>
  conj_tac >- simp[storage_trace_frame_check_not_static] >>
  match_mp_tac storage_trace_frame_ignore_bind >>
  simp[storage_trace_frame_state_updates, storage_trace_frame_return]
QED

Resume raw_log_fixed_data_full_from_endpoints[next_frame]:
  rpt gen_tac >> BETA_TAC >> match_mp_tac storage_trace_frame_bind_all >>
  conj_tac >- simp[storage_trace_frame_lifts] >>
  gen_tac >> BETA_TAC >> match_mp_tac storage_trace_frame_ignore_bind >>
  conj_tac >- simp[storage_trace_frame_checks] >>
  match_mp_tac storage_trace_frame_ignore_bind >>
  conj_tac >- simp[storage_trace_frame_check_not_static] >>
  match_mp_tac storage_trace_frame_ignore_bind >>
  simp[storage_trace_frame_state_updates, storage_trace_frame_return]
QED

Resume raw_log_fixed_data_full_from_endpoints[data_next]:
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[storage_trace_domain_def] >>
  `?bs. v = BytesV bs` by
    (Cases_on `dest_BytesV v`
     >- (qpat_x_assum `gas_admissible (bind (bind _ _) _) _ _`
           (mp_tac o REWRITE_RULE [gasContextTheory.gas_admissible_def]) >>
         disch_then (qspec_then `gas_explicit marks u.vs_gas_readings ++ []` mp_tac) >>
         qpat_assum `!tail. bind (eval_expr _ _) _ _ = _`
           (qspec_then `[]` assume_tac) >>
         simp[bind_def, lift_option_type_def, lift_option_def, raise_def,
              expr_res_ok_def]) >>
     qpat_x_assum `dest_BytesV v = SOME _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `v` >> simp[dest_BytesV_def]) >>
  qpat_x_assum `v = BytesV bs` SUBST_ALL_TAC >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      expr_post H ctx func cenv cx data es sd sm u mid (BytesV bs) data_op t /\
      expr_store_bound cx (expr_type data) (BytesV bs) data_op t /\
      t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts /\
      alloca_history func t /\ u.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
      ghost_sites_placed ctx G1 t /\
      ptr_val_ok cx (post_value_type cenv data) (BytesV bs) data_op G1 tn1 t /\
      (~is_word_type (post_value_type cenv data) ==> ptr_buf_ok cenv data data_op G1 t) /\
      ghost_kept_at lo cenv es sd Gu tnu u G1 tn1 /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx u tnu t tn1` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
                         Qdata H (INL _) mid G1 tn1 t`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_tac >> gvs[Abbr `Qdata`]) >>
  `ghost_sites_placed ctx G1 t` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ sd _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then strip_assume_tac)) >>
     first_assum ACCEPT_TAC) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      valid_horizon cx st0 H es.storage_trace` by
    (rpt strip_tac >>
     qpat_assum `!tail. bind (eval_expr _ _) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     `storage_trace_frame (bind (eval_expr cx data) (read_result cx))` by
       simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
            storage_trace_frame_read_result] >>
     drule valid_horizon_frame >> disch_then drule >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      expr_post H ctx func cenv cx data es sa sm s0 mid (BytesV bs) data_op t` by
    (rpt strip_tac >> irule raw_log_fixed_data_reanchor >>
     simp[] >> qexists `u` >> simp[] >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 t tn1` by
    (gen_tac >> strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by simp[] >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ sd _ _ _ _ _ _ /\ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     simp[NoAsms,ctor_immutable_kept_def] >>
     rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
     qpat_assum `ctor_immutable_kept lo _ cenv cx u tnu t tn1`
       (drule_all_then strip_assume_tac o REWRITE_RULE [ctor_immutable_kept_def]) >>
     conj_tac >- simp[] >>
     gen_tac >> strip_tac >>
     qpat_assum `!i. i < lo /\ i IN tnu.t_mem ==> _` irule >>
     conj_tac >- decide_tac >>
     qpat_assum `!i. off <= i /\ _ ==> i IN tnu.t_mem` irule >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    ?word.
      expr_post H ctx func cenv cx data es sa sm s0 mid (BytesV bs) data_op t /\
      expr_store_bound cx (expr_type data) (BytesV bs) data_op t /\
      ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
      ptr_val_ok cx (post_value_type cenv data) (BytesV bs) data_op G1 tn1 t /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
      alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      LENGTH bs = 32 /\ eval_operand data_op t = SOME word /\
      TAKE 32 (word_to_bytes_be word) = bs /\
      buf.buf_operand = Var p /\ eval_operand buf.buf_operand t = SOME w /\
      ptr_covers G1 tn1 p t 32 /\
      FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n w,32) /\
      w2n w + 32 < dimword (:256) /\
      (!name b n. local_region cenv mid.scopes t name b n ==>
         regions_disjoint (w2n w) 32 b n) /\
      (!aid b n. aid < sa.cs_next_id /\ FLOOKUP s0.vs_allocas aid = SOME (b,n) ==>
         regions_disjoint (w2n w) 32 b n) /\
      eval_operands ops t = SOME (MAP event_value_to_word vals) /\
      EVERY (\op. op_taint tn1 op = {}) ops /\ ~t.vs_halted /\
      t.vs_current_bb = sm.cs_current_bb /\ t.vs_inst_idx = LENGTH sm.cs_current_insts` by
    (rpt strip_tac >>
     `valid_horizon cx st0 H es.storage_trace` by simp[] >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ sd _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> strip_tac >>
     asm_x "tail_endpoint" kall_tac >>
     asm_x "static_tail_endpoint" kall_tac >>
     irule raw_log_fixed_child_tail_input >>
     qpat_assum `ptr_covers Gu tnu p u 32` (irule_at Any) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Call _ RawLog _ _) _` (irule_at Any) >>
     qpat_assum `!tail. bind (eval_expr _ _) _ _ = _`
       (qspec_then `[]` (irule_at Any)) >>
     gvs[] >> rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, metis_tac[]]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?word. _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (qpat_assum `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ t`
       (strip_assume_tac o REWRITE_RULE [expr_post_def]) >>
     qpat_assum `stmt_state_rel _ _ _ _ _ mid t`
       (ACCEPT_TAC o MATCH_MP stmt_state_rel_allocas_below_fmp)) >>
  Cases_on `cx.txn.is_static`
  >- (asm_x "tail_endpoint" kall_tac >>
    `?uf Gf tnf. !H. valid_horizon cx st0 H mid.storage_trace ==>
       uf.vs_call_ctx.cc_static /\
       (MEM func ctx.ctx_functions ==>
         static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : value + exception)
           (Abort ExHalt_abort uf) /\
         static_write_request_agreement H cx.txn.target ctx mid.requests
           (Abort ExHalt_abort uf)) /\
       gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (t,G1,tn1) [] (Abort ExHalt_abort uf,Gf,tnf)` by
    (asm "static_tail_endpoint" (fn th => match_mp_tac
       (Q.SPECL [`buf`, `data_op`, `sm`, `s1`, `ops`, `sb`, `sa`, `sd`,
         `func`, `cenv`, `ctx`, `sa`, `data`, `ann`, `es_call`, `dflt`,
         `cx`, `st0`, `mid`, `DF`, `lo`, `gas_explicit_sites ctx shadow_ctx`,
         `PG`, `es`, `s0`, `bs`, `t`, `G1`, `tn1`, `G0`, `tn0`, `d`,
         `word`, `p`, `w`, `vals`] th)) >> simp[] >>
     asm_x "static_tail_endpoint" kall_tac >>
     `sd.cs_next_var <= sm.cs_next_var` by
       (qpat_assum `lower_value compile_expr cenv (expr_type data) data sd = _` mp_tac >>
        mp_tac (Q.SPECL [`cenv`, `expr_type data`, `data`, `sd`] ci_mono_lower_value_compile_expr) >>
        simp[ci_mono_def]) >>
     `sa.cs_next_var <= sm.cs_next_var` by decide_tac >>
     `local_ptrs_reserved cenv sm` by
       (irule local_ptrs_reserved_next_var >> qexists `sd` >> simp[]) >>
     `!x. data_op = Var x ==> not_fresh_at sm x` by
       metis_tac[compile_lower_value_var] >>
     `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
       (rpt strip_tac >> irule not_fresh_at_mono >> goal_assum (drule_at Any) >> simp[]) >>
     `not_fresh_at sm p` by
       (irule not_fresh_at_mono >> qexists `sd` >> simp[]) >>
     `EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) ops` by
       (qpat_assum `EVERY (\op. (!x. op = Var x ==> not_fresh_at sa x) /\ _) ops` mp_tac >>
        qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sm x` mp_tac >>
        rpt (pop_assum kall_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
     gvs[emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def, EVERY_MEM] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
    irule gas_outcome_full_mods_exit >> reverse conj_tac >- simp[] >>
    qexistsl [`Gf`, `mid`, `Abort ExHalt_abort uf`,
      `INR (Error (RuntimeError "write in static context"))`, `tnf`] >>
    simp[bind_def, lift_option_type_def, lift_option_def, dest_BytesV_def,
         ignore_bind_def, type_check_def, assert_def, return_def,
         fragExecTheory.exit_result_def, expr_exit_def, halt_exit_def] >>
    gen_tac >> disch_tac >>
    qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> uf.vs_call_ctx.cc_static /\ _`
      (drule_then strip_assume_tac) >>
    gvs[create_size_exit_ok_static]) >>
  asm_x "static_tail_endpoint" kall_tac >>
  `?uf Gf tnf. !H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (t,G1,tn1) [] (OK uf,Gf,tnf) /\
    expr_post H ctx func cenv cx (Call ann RawLog es_call dflt) es sa sb s0
      (mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs])
      NoneV (Lit 0w) uf /\
    expr_store_bound cx (expr_type (Call ann RawLog es_call dflt)) NoneV (Lit 0w) uf /\
    uf.vs_current_bb = sb.cs_current_bb /\ uf.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func uf /\ s0.vs_alloca_next <= uf.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx
      (mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs]) Gf tnf uf /\
    ghost_sites_placed ctx Gf uf /\
    ptr_val_ok cx (post_value_type cenv (Call ann RawLog es_call dflt)) NoneV (Lit 0w) Gf tnf uf /\
    (~is_word_type (post_value_type cenv (Call ann RawLog es_call dflt)) ==>
      ptr_buf_ok cenv (Call ann RawLog es_call dflt) (Lit 0w) Gf uf) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 Gf tnf /\
    ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 uf tnf` by
    (asm "tail_endpoint" irule >> simp[] >>
     qexists `sa` >>
     qpat_assum `compile_alloc_buffer 32 sa = _` (irule_at Any) >>
     qexistsl [`word`, `w`, `sm`, `s1`, `p`, `ops`, `data_op`] >> simp[] >>
     asm_x "tail_endpoint" kall_tac >>
     `sd.cs_next_var <= sm.cs_next_var` by
       (qpat_assum `lower_value compile_expr cenv (expr_type data) data sd = _` mp_tac >>
        mp_tac (Q.SPECL [`cenv`, `expr_type data`, `data`, `sd`] ci_mono_lower_value_compile_expr) >>
        simp[ci_mono_def]) >>
     `sa.cs_next_var <= sm.cs_next_var` by decide_tac >>
     `local_ptrs_reserved cenv sm` by
       (irule local_ptrs_reserved_next_var >> qexists `sd` >> simp[]) >>
     `!x. data_op = Var x ==> not_fresh_at sm x` by
       metis_tac[compile_lower_value_var] >>
     `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
       (rpt strip_tac >> irule not_fresh_at_mono >> goal_assum (drule_at Any) >> simp[]) >>
     `not_fresh_at sm p` by
       (irule not_fresh_at_mono >> qexists `sd` >> simp[]) >>
     gvs[emitHelperTheory.emit_void_def, emitHelperTheory.emit_inst_def, EVERY_MEM] >>
     conj_tac >-
       (rpt gen_tac >> disch_tac >> conj_tac
        >- (rpt strip_tac >> qpat_assum `!name b n. local_region cenv mid.scopes t name b n ==> _`
              (qspecl_then [`name`, `b`, `n`] mp_tac) >> simp[]) >>
        rpt strip_tac >> qpat_assum `!aid b n. aid < sa.cs_next_id /\ FLOOKUP s0.vs_allocas aid = _ ==> _`
          (qspecl_then [`aid`, `b`, `n`] mp_tac) >> simp[]) >>
     rpt strip_tac >> qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at sm x` irule >>
     metis_tac[]) >>
  asm_x "tail_endpoint" kall_tac >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl [`Gf`, `mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs]`,
    `INL NoneV`, `uf`, `tnf`] >>
  conj_tac >-
    simp[bind_def, lift_option_type_def, lift_option_def, dest_BytesV_def,
         ignore_bind_def, type_check_def, assert_def, push_log_def, return_def,
         evaluation_state_component_equality] >>
  gen_tac >> simp[] >> disch_tac >>
  qpat_x_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> gas_origin_ptr_path F _ (t,G1,tn1) [] (OK uf,Gf,tnf) /\ _`
    (qspec_then `H` mp_tac) >>
  simp[expr_post_def, expr_val_at_def, expr_val_own_def,
       locals_kept_def, ghost_inv_at_def] >>
  strip_tac >>
  `stmt_state_rel H ctx func cenv cx
     (mid with <|logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs]; gas_obs := []|>) uf` by
    (qsuff_tac `stmt_state_rel H ctx func cenv cx
       ((mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs]) with gas_obs := []) uf`
     >- simp[NoAsms, Excl "stmt_state_rel_gas_obs", Excl "stmt_state_rel_start_gas_obs"] >>
     pure_rewrite_tac[stmt_state_rel_start_gas_obs] >> first_assum MATCH_ACCEPT_TAC) >>
  gvs[storage_well_formed_on_def, oneline vyperStorageBackendTheory.get_storage_def] >>
  rpt conj_tac >> first_assum MATCH_ACCEPT_TAC
QED

Finalise raw_log_fixed_data_full_from_endpoints
