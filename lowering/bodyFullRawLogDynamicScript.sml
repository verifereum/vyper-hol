(* Dynamic RawLog continuation, anchored at the successful topic midpoint. *)
Theory bodyFullRawLogDynamic
Ancestors
  bodyFullRawLogDynamicTail bodyFullRawLogDynamicTailPath staticWriteExit
  bodySimFull gasOutcomeFullCompose gasOutcomeFull
  contextRawReachable ptrDiscipline unitMemInv
  gasShadowState gasShadow bodyFullShared exprLoweringProps exprOperandVar
  exprSimMemDefs exprSimDefs gasExemptCert vyperStorageTrace vyperStorageFootprint
  loweringPosts bodyPtrDefs loweringShapeDefs
  vyperInterpreter vyperState vyperValue vyperEvent venomState
  words list rich_list arithmetic
  gasOutcomeFullBindMods gasExemptCertMods[qualified]
  bodyFullHashKeccakFixed[qualified,ignore_grammar]

Theorem raw_log_dynamic_data_full:
  expr_sim_full bool$F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
    cenv cx (expr_type data) data es /\
  lower_value compile_expr cenv (expr_type data) data sa = (data_op,sm) /\
  lower_value compile_expr (gas_shadow_env T cenv) (expr_type data)
    (gas_shadow_expr data) shadow_sa = (data_op,shadow_sm) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  ghost_sites_placed ctx G0 s0 /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
  (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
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
  LENGTH vals <= 4 /\ LENGTH ops = LENGTH vals /\
  LENGTH ops < dimword (:256) /\
  EVERY (\op. (!x. op = Var x ==> not_fresh_at sa x) /\
               (!l. op <> Label l)) ops /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    eval_operands ops s0 = SOME (MAP event_value_to_word vals) /\
    EVERY (\op. op_taint tn0 op = {}) ops) /\
  expr_type data = BaseT (BytesT (Dynamic cap)) /\
  post_value_type cenv data = expr_type data /\
  evaluate_type (get_tenv cx) (expr_type data) = SOME (BaseTV (BytesT (Dynamic cap))) /\
  expr_type (Call ann RawLog es_call dflt) = NoneT /\
  post_value_type cenv (Call ann RawLog es_call dflt) = NoneT /\
  expr_has_effect (Call ann RawLog es_call dflt) /\
  emit_op MLOAD [data_op] sm = (len_op,s1) /\
  emit_op ADD [data_op;Lit 32w] s1 = (ptr_op,s2) /\
  emit_inst LOG (Lit (n2w (LENGTH ops)) :: REVERSE ops ++ [len_op;ptr_op]) [] s2 = ((),sb) /\
  fn_has_code sm sb func ==>
  gas_outcome_full_mods F
    (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0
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
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      ghost_sites_placed ctx G t /\
      alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
      ptr_val_ok cx (post_value_type cenv (Call ann RawLog es_call dflt)) v (Lit 0w) G tn t /\
      (~is_word_type (post_value_type cenv (Call ann RawLog es_call dflt)) ==>
        ptr_buf_ok cenv (Call ann RawLog es_call dflt) (Lit 0w) G t) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 t tn)
    (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r)
Proof
  strip_tac >>
  qpat_x_assum `expr_sim_full bool$F _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `shadow_sm`,
    `data_op`, `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ dataQ dataR` >>
  irule gas_outcome_full_mods_bind_all >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >>
      qpat_x_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _`
        (mp_tac o BETA_RULE) >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- (irule storage_trace_frame_bind_all >>
      simp[evaluate_storage_trace_frame, storage_trace_frame_read_result])
  >~ [`storage_trace_frame _`]
  >- (gen_tac >> BETA_TAC >> irule storage_trace_frame_bind_all >>
      reverse conj_tac >- simp[storage_trace_frame_lifts] >>
      gen_tac >> BETA_TAC >> irule storage_trace_frame_ignore_bind >>
      conj_tac >- simp[storage_trace_frame_checks] >>
      irule storage_trace_frame_ignore_bind >>
      conj_tac >- simp[storage_trace_frame_check_not_static] >>
      irule storage_trace_frame_ignore_bind >>
      simp[storage_trace_frame_state_updates, storage_trace_frame_return]) >>
  qexists_tac `\H res ee G tn t. dataQ H res ee G tn t /\ ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      simp[Abbr `dataR`] >> rpt gen_tac >> Cases_on `res` >>
      simp[expr_exit_def, halt_exit_def]) >>
  suspend "selected"
QED

Resume raw_log_dynamic_data_full[selected]:
  rpt gen_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  fs[Abbr `dataQ`] >>
  qpat_assum `!H. valid_horizon _ _ _ mid.storage_trace ==> _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> gvs[] >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` kall_tac >>
  qpat_x_assum `Abbrev (dataR = _)` kall_tac >>
  `?bs. v = BytesV bs` by
    (Cases_on `dest_BytesV v`
     >- (qpat_x_assum `gas_admissible (bind (bind _ _) _) _ _`
           (mp_tac o REWRITE_RULE [gasContextTheory.gas_admissible_def]) >>
         disch_then (qspec_then `gas_explicit marks s0.vs_gas_readings ++ []` mp_tac) >>
         qpat_assum `!tail. bind (eval_expr _ _) _ _ = _`
           (qspec_then `[]` assume_tac) >>
         simp[bind_def, lift_option_type_def, lift_option_def, raise_def,
              expr_res_ok_def]) >>
     qpat_x_assum `dest_BytesV v = SOME _` mp_tac >>
     rpt (pop_assum kall_tac) >> Cases_on `v` >> simp[dest_BytesV_def]) >>
  qpat_x_assum `v = BytesV bs` SUBST_ALL_TAC >>
  `sa.cs_next_var <= sm.cs_next_var` by
    (qspec_then `sa` mp_tac (Q.SPECL [`cenv`, `BaseT (BytesT (Dynamic cap))`, `data`]
      ci_mono_lower_value_compile_expr) >> simp[ci_mono_def]) >>
  `local_ptrs_reserved cenv sm` by metis_tac[local_ptrs_reserved_next_var] >>
  `!x. data_op = Var x ==> not_fresh_at sm x` by
    metis_tac[compile_lower_value_var] >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
      eval_operands ops t = SOME (MAP event_value_to_word vals) /\
      EVERY (\op. op_taint tn1 op = {}) ops` by
    suspend "topics_kept" >>
  `!x. not_fresh_at sa x ==> not_fresh_at sm x` by
    metis_tac[loweringShapeDefsTheory.not_fresh_at_mono] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x` by
    metis_tac[] >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sm x` by
    metis_tac[] >>
  `EVERY (\op. !x. op = Var x ==> not_fresh_at sm x) (data_op::ops)` by
    (fs[EVERY_MEM] >> metis_tac[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx data es sa sm s0 mid (BytesV bs) data_op t /\
    expr_store_bound cx (expr_type data) (BytesV bs) data_op t /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (post_value_type cenv data) (BytesV bs) data_op G1 tn1 t /\
    ptr_buf_ok cenv data data_op G1 t /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1 /\
    alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    eval_operands ops t = SOME (MAP event_value_to_word vals) /\
    EVERY (\op. op_taint tn1 op = {}) ops /\
    ~t.vs_halted /\ t.vs_current_bb = sm.cs_current_bb /\
    t.vs_inst_idx = LENGTH sm.cs_current_insts` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> eval_operands _ _ = _ /\ _`
       (qspec_then `H` mp_tac) >> simp[compileEnvTheory.is_word_type_def]) >>
  Cases_on `cx.txn.is_static` >- suspend "static" >>
  suspend "normal"
QED

Resume raw_log_dynamic_data_full[topics_kept]:
  gen_tac >> strip_tac >>
  `storage_trace_frame (bind (eval_expr cx data) (read_result cx))` by
    (irule storage_trace_frame_bind_all >>
     simp[evaluate_storage_trace_frame, storage_trace_frame_read_result]) >>
  `valid_horizon cx st0 H es.storage_trace` by
    (qpat_assum `!tail. bind (eval_expr _ _) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     drule valid_horizon_frame >> disch_then drule >> simp[]) >>
  qpat_assum `!H. valid_horizon _ _ _ es.storage_trace ==> eval_operands _ _ = _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ _ mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `!x w. not_fresh_at sa x /\ lookup_var x s0 = SOME w ==>
     lookup_var x t = SOME w` by fs[expr_post_def] >>
  `!x. not_fresh_at sa x ==> op_taint tn1 (Var x) = op_taint tn0 (Var x)` by
    fs[ghost_kept_at_def] >>
  conj_tac
  >- (`!xs ws. EVERY (\op. (!x. op = Var x ==> not_fresh_at sa x) /\
                     (!l. op <> Label l)) xs /\ eval_operands xs s0 = SOME ws ==>
             eval_operands xs t = SOME ws` suffices_by metis_tac[] >>
      Induct_on `xs` >> simp[eval_operands_def] >>
      rpt gen_tac >> Cases_on `h` >>
      simp[eval_operands_def, eval_operand_def, AllCaseEqs()] >>
      metis_tac[]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  Cases_on `op` >> gvs[ptrDisciplineTheory.op_taint_def] >> metis_tac[]
QED

Resume raw_log_dynamic_data_full[static]:
  `?u G2 tn2. !H. valid_horizon cx st0 H mid.storage_trace ==>
      u.vs_call_ctx.cc_static /\
      (MEM func ctx.ctx_functions ==>
        static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : value + exception)
          (Abort ExHalt_abort u) /\
        static_write_request_agreement H cx.txn.target ctx mid.requests
          (Abort ExHalt_abort u)) /\
      gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (t,G1,tn1) [] (Abort ExHalt_abort u,G2,tn2)` by
    (irule raw_log_dynamic_static_tail_path >> conj_tac >- simp[] >>
     qexistsl_tac [`G0`,`ann`,`bs`,`cap`,`cenv`,`d`,`data`,`data_op`,`dflt`,
       `es`,`es_call`,`len_op`,`ops`,`ptr_op`,`s0`,`s1`,`s2`,`sa`,`sb`,`sm`,`tn0`,`vals`] >>
     simp[] >> gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ expr_store_bound _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  irule gas_outcome_full_mods_exit >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G2`, `mid`, `Abort ExHalt_abort u`,
    `INR (Error (RuntimeError "write in static context"))`, `tn2`] >>
  simp[bind_def, lift_option_type_def, lift_option_def, dest_BytesV_def,
       ignore_bind_def, type_check_def, assert_def, return_def,
       fragExecTheory.exit_result_def, expr_exit_def, halt_exit_def] >>
  rpt strip_tac >> res_tac >> simp[]
QED

Resume raw_log_dynamic_data_full[normal]:
  `?u G2 tn2. !H. valid_horizon cx st0 H mid.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (t,G1,tn1) [] (OK u,G2,tn2) /\
    (ghost_sites_placed ctx G1 t ==> ghost_sites_placed ctx G2 u) /\
    expr_post H ctx func cenv cx (Call ann RawLog es_call dflt) es sa sb s0
      (mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs])
      NoneV (Lit 0w) u /\
    expr_store_bound cx (expr_type (Call ann RawLog es_call dflt)) NoneV (Lit 0w) u /\
    u.vs_current_bb = sb.cs_current_bb /\
    u.vs_inst_idx = LENGTH sb.cs_current_insts /\
    alloca_history func u /\ s0.vs_alloca_next <= u.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx
      (mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs]) G2 tn2 u /\
    ptr_val_ok cx (post_value_type cenv (Call ann RawLog es_call dflt)) NoneV (Lit 0w) G2 tn2 u /\
    (~is_word_type (post_value_type cenv (Call ann RawLog es_call dflt)) ==>
      ptr_buf_ok cenv (Call ann RawLog es_call dflt) (Lit 0w) G2 u) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G2 tn2 /\
    ctor_immutable_kept lo (expr_accesses cenv.ce_modules data) cenv cx s0 tn0 u tn2` by
    (irule raw_log_dynamic_tail_full >> simp[] >>
     qexistsl_tac [`data_op`, `len_op`, `ops`, `ptr_op`, `s1`, `s2`, `sm`] >>
     fs[EVERY_DEF, compileEnvTheory.is_word_type_def] >>
     gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> eval_operands _ _ = _ /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  qabbrev_tac `logged = mid with logs := mid.logs ++ [encode_raw_event_values cx.txn.target vals bs]` >>
  `logged with gas_obs := [] = logged` by
    simp[Abbr `logged`, evaluation_state_component_equality] >>
  irule gas_outcome_full_mods_pure >> reverse conj_tac >- simp[] >>
  qexistsl_tac [`G2`, `logged`, `INL NoneV`, `u`, `tn2`] >>
  conj_tac
  >- simp[Abbr `logged`, lift_option_type_def, lift_option_def, dest_BytesV_def,
          bind_def, ignore_bind_def, type_check_def, push_log_def, return_def, assert_def] >>
  qpat_assum `logged with gas_obs := [] = logged` (fn th => pure_rewrite_tac[th]) >>
  qx_gen_tac `H` >> strip_tac >>
  `valid_horizon cx st0 H mid.storage_trace` by fs[Abbr `logged`] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  fs[Abbr `logged`, post_value_type_def, vyperASTTheory.expr_type_def] >>
  qpat_assum `ann = NoneT` SUBST_ALL_TAC >> simp[]
QED

Finalise raw_log_dynamic_data_full
