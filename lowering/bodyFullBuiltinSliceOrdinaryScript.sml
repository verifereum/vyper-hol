(* Full source/capture/start/length composition for ordinary Slice. *)
Theory bodyFullBuiltinSliceOrdinary
Ancestors
  bodyFullShadowBodyInv bodyGhostSiteFragment bodyInvCodeProps[qualified]
  ctorCallFreeMemory[qualified]
  ctorCallFreeRules[qualified] compilerInstructionSuffix[qualified]
  bodyFullBuiltinSliceDynamicCapture bodyFullBuiltinSliceFixedCapture
  bodyFullBuiltinSliceMemoryTail
  bodyFullPreds bodyFullExprsListFacts bodyFullExprsSingleton bodyFullSimProjection
  bodySimFull bodyFullOfVV gasOutcomeFullCompose gasOutcomeFullStmts
  exprSimAbiDecodeEntryTyping[qualified,ignore_grammar]
  exprSimSliceOrdinaryPairedLayout[qualified,ignore_grammar]
  exprSimSliceFixedStartEntry[qualified,ignore_grammar]
  exprSimSliceOrdinary exprSimSliceSource exprSimSliceDynamicStartEntry[qualified,ignore_grammar]
  bodyPtrSignedConvertSourceFixed exprSimSliceMemory builtinBytesMemory
  instSeqPtrLo fragGasSeqPtr bodyPtrDefs venomState venomExecSemantics
  bodyPtrBopOperandRetention bodyPtrPrecompileBuiltinsGhost stmtSimLogArgs
  loweringPosts exprSimWordArgs logTopicFramePtr stmtSimLogTopics abiEncodeOwnership
  exprSimHashBoundary exprSimConvertBytes valueEncodingProofs valueEncodingDefs
  compileEnv vyperValue supportedTypes vyperTypeSystem vyperTyping ptrDiscipline
  bodyPtrBytestringBuiltinsAllocation
  exprSimSliceOrdinaryContext exprSimSliceOrdinaryFrame exprSimSliceOrdinaryEntry
  exprSimSliceOrdinaryContinue exprSimHypsDefs exprSimSource exprLowering
  gasShadowCompileBuiltinBytes gasShadowCompileContext
  gasShadowCompileStmtHelpers gasShadowCompilePure
  bodyPtrBytestringBuiltinsWindowGhost wordArgsPtr exprLoweringProps
  bodyPtrBytestringBuiltinsCalldataReserved loweringStateRelDefs
  exprSimSliceCaptureControl bodyFullUnwrapRun
  bodyFullGhostFrame bodyFullBuiltinWordPowCompose
  exprSimSliceCapture exprOperandVar vyperTypeExprResult
  vyperTypeExprSoundness vyperTypeInvariants
  vyperInterpreter vyperAST list stateRelProj
  bodyFullIfExpReach bodyFullHashKeccakFixed[qualified,ignore_grammar]
  bodyFullPredsMods[qualified] bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified] exprBodyPreProps bodyFullWordNotSource
  bodyFullExprModsProjection gasOutcomeFullBindMods bodyCreateOperandReplay
  gasOutcomeFullZeroPrefixMods gasExemptCertMods bodyCreateOperandSource
  bodySliceOrdinaryOperandPreMods bodySliceDynamicCaptureMods bodySliceUintReadMods
  bodySlicePayloadFrameMods vyperSubscriptOverlap vyperTypeCallGraph vyperReadOnlyEval pred_set

fun slice_use [] rule = mp_tac rule
  | slice_use (premise::rest) rule = qpat_assum premise (mp_then Any (slice_use rest) rule)

fun slice_transport_no_wrap path root =
  qpat_assum path (fn witness =>
    qpat_assum `!bb. MEM bb func.fn_blocks ==> phi_prefix_length _ = _` (fn no_phi =>
      qpat_assum root
        (ACCEPT_TAC o MATCH_MP gas_origin_ptr_path_dalloca_fmp_headroom o
         CONJ witness o CONJ no_phi)))

fun slice_capture_placement captured =
  `alloca_inv t` by
    (qpat_assum `expr_post (storage_trace_horizon _) ctx func cenv cx src es sa st1 s0 mid _ _ t`
       (ACCEPT_TAC o cj 2 o MATCH_MP stmt_state_rel_local_ptrs_alloca o
        MATCH_MP exprSimWordArgsTheory.expr_post_state)) >>
  qpat_assum `!D. gas_origin_ptr_path F _ (t,G1,tn1) [] (OK ^captured,capture_G,capture_tn)`
    (qspec_then `DF (storage_trace_horizon mid.storage_trace)` (fn path =>
      qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
        mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
          (Q.INST [`sa` |-> `st1`, `sb` |-> `sc`]
            ghost_sites_placed_compiled_fragment)) path) inv)))) >>
  asm_rewrite_tac[];

fun slice_endpoint_bound post horizon =
  qpat_assum post (qspec_then horizon mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o
    CONJUNCT1)

fun slice_stmt_state_room related =
  qpat_assum related (fn th =>
    mp_tac (MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp th) >>
    mp_tac (MATCH_MP stateRelProjTheory.stmt_state_rel_fmp_room th)) >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[exprLoweringPropsTheory.fmp_room_def] >> decide_tac

Triviality slice_kept_chain:
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules src) cenv cx s0 tn0 t tn1 /\
  ctor_immutable_kept lo [] cenv cx t tn1 capture capture_tn /\
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules start)
    cenv cx capture capture_tn start_state start_tn /\
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules len)
    cenv cx start_state start_tn length_state length_tn /\
  ctor_immutable_kept lo [] cenv cx length_state length_tn target tm ==>
  ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin a (Slice n) [src;start;len]))
    cenv cx s0 tn0 target tm
Proof
  strip_tac >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules src) cenv cx s0 tn0 capture capture_tn` by
    (irule (REWRITE_RULE [APPEND_NIL] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
     qexistsl_tac [`t`,`tn1`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules len)
     cenv cx start_state start_tn target tm` by
    (irule (REWRITE_RULE [APPEND_NIL] (Q.INST [`as2` |-> `[]`] ctor_immutable_kept_append)) >>
     qexistsl_tac [`length_state`,`length_tn`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules start ++ expr_accesses cenv.ce_modules len)
     cenv cx capture capture_tn target tm` by
    (irule ctor_immutable_kept_append >> qexistsl_tac [`start_state`,`start_tn`] >> simp[]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules src ++
     (expr_accesses cenv.ce_modules start ++ expr_accesses cenv.ce_modules len))
     cenv cx s0 tn0 target tm` by
    (irule ctor_immutable_kept_append >> qexistsl_tac [`capture`,`capture_tn`] >> simp[]) >>
  irule ctor_immutable_kept_accesses_mono >>
  first_assum (irule_at (Pat `ctor_immutable_kept _ _ _ _ _ _ _ _`)) >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[expr_accesses_def,accesses_expr_def,int_calls_expr_def,reached_functions_def,
       risky_call_target_def,MEM_nub,MAP_APPEND,FLAT_APPEND,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  metis_tac[]
QED

Theorem slice_builtin_none_vv_full_from_runs:
  (!sa src len data sb func s p G tn capacity bs lo ctx explicit PG.
    compile_bytestring_src (Var src) sa = ((len,data),sb) /\
    fn_has_code sa sb func /\ not_fresh_at sa src /\
    lookup_var src s = SOME p /\ ptr_covers G tn src s capacity /\
    32 <= capacity /\ w2n p + 32 < dimword (:256) /\
    mload (w2n p) s = n2w (LENGTH bs) /\
    mem_bytes_at (w2n p + 32) (LENGTH bs) s.vs_memory = bs /\
    (!i. w2n p <= i /\ i < w2n p + 32 + LENGTH bs ==> i NOTIN tn.t_mem) /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\
    w2n p + 32 <= s.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    ?u G' tn'.
      run_inst_seq (emitted_insts sa sb) s = OK u /\
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
         (OK (u with vs_inst_idx := LENGTH sb.cs_current_insts),G',tn')) /\
      eval_operand len u = SOME (n2w (LENGTH bs)) /\
      eval_operand data u = SOME (p+32w) /\
      op_taint tn' len = {} /\ op_prov G' len = NONE /\
      mem_bytes_at (w2n p + 32) (LENGTH bs) u.vs_memory = bs /\
      (!i. w2n p <= i /\ i < w2n p + 32 + LENGTH bs ==> i NOTIN tn'.t_mem) /\
      tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
      tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
      u = s with vs_vars := u.vs_vars /\
      (!x. not_fresh_at sa x ==>
         lookup_var x u = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
      (!n. 32+n <= capacity ==>
         ?dp. data = Var dp /\ ptr_covers G' tn' dp u n) /\
      (?lp dp. len = Var lp /\ data = Var dp /\
         not_fresh_at sb lp /\ not_fresh_at sb dp)) /\
  (!sa buf sm src sb func cenv H ctx cx es s w tn lo explicit PG G.
    compile_alloc_buffer 32 sa = (buf,sm) /\
    emit_void MSTORE [buf.buf_operand;src] sm = ((),sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    stmt_state_rel (H:(bool # bytes32 # type_value) list # num list)
      ctx func cenv cx es s /\ alloca_history func s /\
    eval_operand src s = SOME w /\ op_taint tn src = {} /\
    (!x. src = Var x ==> not_fresh_at sa x) /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
       s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
    ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    ?root p u t G' tn'.
      buf.buf_operand = Var root /\ not_fresh_at sb root /\
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
        (OK t,G',tn')) /\
      t = mstore (w2n p) w u with vs_inst_idx := LENGTH sb.cs_current_insts /\
      t.vs_current_bb = sb.cs_current_bb /\
      t.vs_inst_idx = LENGTH sb.cs_current_insts /\ ~t.vs_halted /\
      lookup_var root t = SOME p /\ ptr_covers G' tn' root t 32 /\
      mem_word_at (w2n p) t.vs_memory = w /\
      mem_bytes_at (w2n p) 32 t.vs_memory = word_to_bytes w T /\
      (!i. w2n p <= i /\ i < w2n p+32 ==> i NOTIN tn'.t_mem) /\
      alloca_history func t /\ allocas_from lo t /\
      s.vs_alloca_next <= t.vs_alloca_next /\
      FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n p,32) /\
      w2n p+32 < dimword (:256) /\ w2n p+32 <= t.vs_alloca_next /\
      (!x. not_fresh_at sa x ==>
        lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
        op_taint tn' (Var x) = op_taint tn (Var x)) /\
      u with <|vs_vars := s.vs_vars;vs_allocas := s.vs_allocas;
        vs_alloca_next := s.vs_alloca_next;vs_inst_idx := s.vs_inst_idx|> = s /\
      (!H':(bool # bytes32 # type_value) list # num list.
        stmt_state_rel H' ctx func cenv cx es s ==>
        stmt_state_rel H' ctx func cenv cx es u) /\
      (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
        FLOOKUP t.vs_allocas aid = SOME entry) /\
      (!aid b len. aid < sa.cs_next_id /\ FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
        regions_disjoint (w2n p) 32 b len) /\
      (!name b len. local_region cenv es.scopes u name b len ==>
        regions_disjoint (w2n p) 32 b len) /\
      tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
      (!j. j < s.vs_alloca_next /\ j IN tn'.t_mem ==> j IN tn.t_mem)) /\
  (!limit src start cnt N sa out sb func cenv ctx s bs p G tn i k n a result
    e args cx st0 es DF lo d explicit tops source PG.
    compile_slice_data limit (Var src) start cnt N sa = (out,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    contract_inv cenv.ce_modules exps ctx cenv cx /\ MEM func ctx.ctx_functions /\
    ghost_sites_placed ctx G s /\
    local_ptrs_reserved cenv sa /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
      s.vs_alloca_next + pending_alloca_size func s <= w2n s.vs_initial_fmp) /\
    eval_operand limit s = SOME (n2w (LENGTH bs)) /\
    lookup_var src s = SOME p /\ ptr_covers G tn src s (LENGTH bs) /\
    op_prov G limit = NONE /\ op_taint tn limit = {} /\
    eval_operand start s = SOME (n2w i) /\
    eval_operand cnt s = SOME (n2w k) /\
    op_prov G start = NONE /\ op_taint tn start = {} /\
    op_prov G cnt = NONE /\ op_taint tn cnt = {} /\
    (!op x. MEM op [limit;Var src;start;cnt] /\ op = Var x ==>
      not_fresh_at sa x) /\
    (!l. limit <> Label l /\ start <> Label l /\ cnt <> Label l) /\
    mem_bytes_at (w2n p) (LENGTH bs) s.vs_memory = bs /\
    (!j. w2n p <= j /\ j < w2n p + LENGTH bs ==> j NOTIN tn.t_mem) /\
    w2n p + LENGTH bs < dimword (:256) /\
    w2n p + LENGTH bs <= s.vs_alloca_next /\
    i < dimword (:256) /\ k < dimword (:256) /\
    (i+k <= LENGTH bs ==> k <= n) /\
    ((a = BaseT (BytesT (Dynamic n)) /\
        result = BytesV (TAKE k (DROP i bs))) \/
     (?str. a = BaseT (StringT n) /\ bs = MAP (n2w o ORD) str /\
        result = StringV (TAKE k (DROP i str)))) /\
    e = Builtin a (Slice n) args /\
    N = type_memory_bytes cenv a /\ 32+n <= N /\ N < dimword (:256) /\
    storage_trace_domain cx st0 es.storage_trace /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G tn s) /\
    es.gas_obs = [] /\ alloca_history func s /\ ~s.vs_halted /\
    s.vs_current_bb = sa.cs_current_bb /\
    s.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
      not_fresh_at sa x) /\
    (!tail. source (es with gas_obs := tail) =
      ((if i+k <= LENGTH bs then INL (Value result)
        else INR (Error (RuntimeError "evaluate_slice range"))),
       es with gas_obs := tail)) ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0 source
      (es,s,G,tn)
      (\H res ee HG tm t.
        res = INL (Value result) /\
        vv_post H ctx func cenv cx e es sa sb s ee (Value result)
          (LocatedValue a (mk_ptr out LocMemory)) t /\
        vv_store_bound cx a a ee (Value result)
          (LocatedValue a (mk_ptr out LocMemory)) t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ ghost_sites_placed ctx HG t /\
        s.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee HG tm t /\
        ptr_vv_ok cx a (Value result) (LocatedValue a (mk_ptr out LocMemory)) ee HG tm t /\
        ptr_buf_ok cenv e out HG t /\ ghost_kept_at lo cenv es sa G tn s HG tm /\
        ctor_immutable_kept lo [] cenv cx s tn t tm)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))) ==>

  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a n args es.
    (builtin_args_length_ok (Slice n) (LENGTH args) ==>
       case code_slice_source (Slice n) args of
         NONE => body_exprs_full_ok_mods mods exps cx args
       | SOME (code_ty,addr) =>
           body_exprs_full_ok_mods mods exps cx (TL args) /\
           (!s tail_vs t.
              eval_exprs cx (TL args) s = (INL tail_vs,t) ==>
              body_exprs_full_ok_mods mods exps cx [addr])) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a (Slice n) args) es /\
    code_slice_source (Slice n) args = NONE ==>
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a (Slice n) args) es
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "dynamic_run")
    (CONJUNCTS_THEN2 (mk_asm "fixed_run") (mk_asm "tail_run"))) >>
  rpt gen_tac >> strip_tac >>
  drule_all slice_ordinary_operands_pre_mods >>
  disch_then (qx_choosel_then [`src`,`start`,`len`]
    (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `args = _` SUBST_ALL_TAC >>
  `expr_sim_inv_mods mods cenv cx env es` by
    (drule expr_body_pre_mods_inv >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env src es` by
    (qpat_assum `!e mid. MEM e _ /\ _ ==> _`
       (qspecl_then [`src`,`es`] mp_tac) >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type src) src es` by
    (`body_expr_full_ok_mods mods exps cx src` by
       (qpat_assum `body_exprs_full_ok_mods mods exps cx [src;start;len]`
          (mp_tac o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >> simp[]) >>
     simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`env`,`cenv.ce_module`,`tops`] >> simp[]) >>
  pure_rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `contract_inv mods exps ctx cenv cx`
       (mp_then Any (fn th => qpat_assum `MEM func ctx.ctx_functions`
           (mp_then Any ACCEPT_TAC th)) body_inv_no_phi_mods)) >>
  drule_all exprSimSliceOrdinaryPairedLayoutTheory.slice_ordinary_paired_layout >>
  disch_then (qx_choosel_then
    [`src_op`,`src_len`,`src_data`,`start_op`,`len_op`,`st1`,`sc`,`sd`,`se`,
     `shadow_s1`,`shadow_sc`,`shadow_sd`,`shadow_se`]
    (map_every assume_tac o CONJUNCTS)) >>
  reverse (Cases_on `is_bytestring_type (expr_type src)`)
  >- suspend "fixed_source" >>
  qpat_x_assum `if is_bytestring_type _ then _ else _` mp_tac >> simp[] >> strip_tac >>
  `gas_admissible (bind (eval_expr cx src) (read_result cx)) expr_res_ok es` by
    (irule expr_body_pre_mods_gas_admissible >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ src _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`st1`,`shadow_sa`,`shadow_s1`,
    `src_op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum MATCH_ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ source_post _` >>
  simp[Once slice_eval_ordinary] >>
  simp[eval_exprs_cons_action,vyperStateTheory.bind_assoc] >>
  `eval_exprs cx [] = return []` by simp[FUN_EQ_THM,eval_exprs_nil,vyperStateTheory.return_def] >>
  simp[vyperStateTheory.bind_return,vyperStateTheory.bind_assoc] >>
  once_rewrite_tac[GSYM vyperStateTheory.bind_assoc] >>
  irule gas_outcome_full_mods_bind_all_path >>
  conj_tac >- (rpt gen_tac >> BETA_TAC >>
    rpt (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      (reverse conj_tac >-
        simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result,
          vyperStorageTraceTheory.storage_trace_frame_state_reads,
          vyperStorageTraceTheory.storage_trace_frame_lifts,
          exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
      gen_tac >> BETA_TAC) >>
    simp[vyperStorageTraceTheory.storage_trace_frame_return]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
    qexistsl_tac [`mid`,`t`,`v`] >> fs[]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> fs[]) >>
  conj_tac >- simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame] >>
  qexists_tac `\H res ee G tn t. source_post H res ee G tn t /\
    ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      reverse conj_tac
      >- (rpt strip_tac >> Cases_on `res` >>
          fs[exprSimDefsTheory.expr_exit_INL] >>
          rename1 `expr_exit (INR exc) r` >>
          qspec_then `Value` (qspec_then `INR exc`
            (fn th => simp[SIMP_RULE (srw_ss()) [] th]))
            exprSimDefsTheory.expr_exit_success_map >>
          gvs[exprSimDefsTheory.halt_exit_def]) >> simp[]) >>
  rpt gen_tac >> strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
      mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> source_post _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `source_post`, NoAsms] >> strip_tac >>
  qpat_assum `res = INL v` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `v` >> conj_tac >- REFL_TAC >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid /\
   expr_result_typed env src (Value v)` by
    (qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     drule_all bodyCreateOperandSourceTheory.create_operand_typed_endpoint >> simp[]) >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_sim_inv_mods mods cenv cx env es`
       (mp_then Any ACCEPT_TAC exprSimAbiDecodeEntryTypingTheory.abi_decode_inv_type_env)) >>
  `?vt. evaluate_type (get_tenv cx) (expr_type src) = SOME vt /\
        value_has_type vt v` by
    fs[vyperTypeExprResultTheory.expr_result_typed_def,
       vyperTypeExprSoundnessTheory.expr_runtime_typed_def,
       vyperTypeInvariantsTheory.value_result_typed_def] >>
  `?bt. expr_type src = BaseT bt` by
    (qpat_assum `_ \/ _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `post_value_type cenv src = BaseT bt` by
    (irule EQ_TRANS >> qexists_tac `expr_type src` >> simp[] >>
     irule loweringPostsTheory.post_value_type_bytestring >> simp[]) >>
  `(?cap. bt = BytesT (Dynamic cap) \/ bt = StringT cap)` by
    (qpat_assum `is_bytestring_type (expr_type src)` mp_tac >>
     qpat_assum `expr_type src = BaseT bt` SUBST1_TAC >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `bt` >>
     simp[compileEnvTheory.is_bytestring_type_def] >>
     rename1 `BytesT bound` >> Cases_on `bound` >>
     simp[compileEnvTheory.is_bytestring_type_def]) >>
  `!z. src_op = Var z ==> not_fresh_at st1 z` by
    (qpat_assum `lower_value compile_expr cenv (expr_type src) src sa = _` mp_tac >>
     qpat_assum `local_ptrs_reserved cenv sa` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[exprOperandVarTheory.compile_lower_value_var]) >>
  slice_use [`expr_post (storage_trace_horizon mid.storage_trace) _ _ _ _ src _ _ _ _ _ _ _ _`,
    `expr_type src = BaseT _`, `value_has_type vt v`]
    (GEN_ALL slice_dynamic_input_mods) >>
  disch_then (qspecl_then [`tn1`,`G1`] mp_tac) >>
  (impl_tac >- fs[compileEnvTheory.is_bytestring_type_def]) >>
  disch_then (qx_choosel_then [`src_name`,`src_ptr`,`source_bytes`]
    (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand src_op t = SOME src_ptr` by simp[eval_operand_def] >>
  `sa.cs_next_var <= st1.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at st1 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at st1 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     expr_post H ctx func cenv cx src es sa st1 s0 mid v src_op t /\
     ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> source_post _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> simp[NoAsms] >>
     strip_tac >> asm_rewrite_tac[]) >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t,G1,tn1)`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then assume_tac)) >>
  `!fn inst u. frag_reachable ctx func t fn inst u ==> dalloca_fmp_headroom inst u` by
    slice_transport_no_wrap `gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t,G1,tn1)`
      `!fn i z. frag_reachable ctx func s0 fn i z ==> _` >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[ghost_inv_at_def] >>
  qpat_assum `compile_bytestring_src src_op st1 = ((src_len,src_data),sc)`
    (fn th => qpat_assum `src_op = Var src_name` (fn eq =>
      mp_tac (REWRITE_RULE [eq] th))) >>
  disch_then (fn th => asm "dynamic_run" (fn run => mp_then Any mp_tac run th)) >>
  disch_then (slice_use [`fn_has_code st1 sc func`, `lookup_var src_name t = SOME src_ptr`,
    `ptr_covers G1 tn1 src_name t (32 + LENGTH source_bytes)`,
    `ctx_has_dalloca ctx ==> allocas_below_fmp t`, `allocas_from lo t`]) >>
  disch_then (qspecl_then [`source_bytes`,`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
  (impl_tac >- (simp[] >> decide_tac)) >>
  disch_then (qx_choosel_then [`captured`,`capture_G`,`capture_tn`]
    (map_every assume_tac o CONJUNCTS)) >>
  slice_use [`compile_bytestring_src src_op st1 = ((src_len,src_data),sc)`,
    `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ src _ _ _ _ mid _ _ t /\ _`,
    `!D. gas_origin_ptr_path F _ _ [] (OK _,capture_G,capture_tn)`,
    `eval_operand src_op t = SOME src_ptr`]
    exprSimSliceDynamicStartEntryTheory.slice_dynamic_capture_start_entry >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum MATCH_ACCEPT_TAC)) >>
  disch_then (qx_choose_then `capture_state` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `capture_state = _` SUBST_ALL_TAC >>
  qabbrev_tac `capture_state = captured with vs_inst_idx := LENGTH sc.cs_current_insts` >>
  `ghost_sites_placed ctx capture_G capture_state` by
    (`cs_extends st1 sc` by fs[exprLoweringPropsTheory.ci_mono_def] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts st1 sc)` by
       (rewrite_tac[loweringShapeDefsTheory.added_insts_def,
                    GSYM ctorCallFreeRulesTheory.state_inst_suffix_def] >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts st1)`, `st` |-> `st1`, `src` |-> `src_op`]
          ctorCallFreeMemoryTheory.opcode_every_bytestring_src) >>
        simp[ctorCallFreeRulesTheory.state_inst_suffix_def, rich_listTheory.DROP_LENGTH_NIL]) >>
     slice_capture_placement ``capture_state:venom_state``) >>
  `ctor_immutable_kept lo [] cenv cx t tn1 capture_state capture_tn` by
    (qpat_assum `capture_tn.t_mem = tn1.t_mem` (fn th => rewrite_tac[ctor_immutable_kept_def,th]) >>
     qpat_assum `captured = t with vs_vars := _`
       (mp_tac o AP_TERM ``\ss:venom_state. ss.vs_memory``) >>
     simp[NoAsms,Abbr `capture_state`]) >>
  `eval_operand src_len capture_state = SOME (n2w (LENGTH source_bytes)) /\
   eval_operand src_data capture_state = SOME (src_ptr + 32w) /\
   mem_bytes_at (w2n src_ptr + 32) (LENGTH source_bytes) capture_state.vs_memory = source_bytes /\
   allocas_from lo capture_state /\ lo <= capture_state.vs_alloca_next` by
    (simp[Abbr `capture_state`,instIdxIndepTheory.eval_op_inst_idx,allocas_from_def] >>
     qpat_assum `captured = t with vs_vars := _`
       (mp_tac o AP_TERM ``\s:venom_state. (s.vs_allocas,s.vs_alloca_next)``) >>
     simp[NoAsms] >> strip_tac >>
     qpat_assum `allocas_from lo t` (mp_tac o REWRITE_RULE [allocas_from_def]) >> simp[]) >>
  `!j. j <= LENGTH source_bytes ==>
      ?dp. src_data = Var dp /\ ptr_covers capture_G capture_tn dp capture_state j` by
    (gen_tac >> disch_tac >>
     qpat_assum `!j. 32 + j <= 32 + LENGTH source_bytes ==> _`
       (qspec_then `j` mp_tac) >> (impl_tac >- decide_tac) >>
     simp[Abbr `capture_state`,ptr_covers_def,NoAsms]) >>
  qpat_x_assum `?lp dp. src_len = Var lp /\ _`
    (qx_choosel_then [`limit_name`,`data_name`] (map_every assume_tac o CONJUNCTS)) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    stmt_state_rel H ctx func cenv cx mid capture_state /\
    storage_well_formed_on cx mid (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx mid capture_G capture_tn capture_state` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ [] _ /\ _`
       (qspec_then `H` mp_tac) >> simp[]) >>
  qpat_assum `compile_bytestring_src src_op st1 = ((src_len,src_data),sc)`
    (mp_then Any strip_assume_tac slice_bytestring_src_control) >>
  `body_exprs_full_ok_mods mods exps cx [start;len]` by
    (qpat_assum `body_exprs_full_ok_mods mods exps cx [src;start;len]`
       (mp_tac o cj 2 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     disch_then irule >>
     qpat_assum `!tail. bind _ _ _ = _`
       (qspec_then `[]` (mp_tac o MATCH_MP vyperStatePreservationTheory.bind_split)) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  `body_const_cells_agree mods cx env mid` by
    (`body_const_cells_agree mods cx env (mid with gas_obs := [])`
       suffices_by simp[] >>
     irule slice_read_const_frame >>
     qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
       (qspec_then `[]` (irule_at Any)) >> goal_assum (drule_at Any) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env start mid` by
    (qpat_assum `!e ee. MEM e _ /\ _ ==> _`
       (qspecl_then [`start`,`mid`] mp_tac) >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty start mid` by
    (`body_expr_full_ok_mods mods exps cx start` by
       (qpat_assum `body_exprs_full_ok_mods mods exps cx [start;len]`
          (ACCEPT_TAC o cj 1 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def])) >>
     simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`env`,`cenv.ce_module`,`tops`] >> simp[]) >>
  `sa.cs_next_var <= sc.cs_next_var /\ st1.cs_next_var <= sc.cs_next_var` by
    fs[exprLoweringPropsTheory.ci_mono_def] >>
  `st1.cs_next_id <= sc.cs_next_id` by
    (qpat_assum `ci_mono st1 sc` mp_tac >> simp[NoAsms,exprLoweringPropsTheory.ci_mono_def]) >>
  `s0.vs_alloca_next <= captured.vs_alloca_next` by
    (qpat_assum `captured = t with vs_vars := _`
       (mp_tac o AP_TERM ``\ss:venom_state. ss.vs_alloca_next``) >>
     simp[NoAsms] >> disch_then SUBST1_TAC >> simp[]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x)` by
    (conj_tac >> rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `st1` >> simp[]) >>
  `gas_admissible (bind (eval_expr cx start) (read_result cx)) expr_res_ok mid` by
    (irule expr_body_pre_mods_gas_admissible >>
     first_assum (irule_at Any)) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ start _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sc`,`sd`,`shadow_sc`,`shadow_sd`,
    `start_op`,`capture_state`,`capture_G`,`capture_tn`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ _ (mid,capture_state,capture_G,capture_tn) start_post _` >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`capture_G`,`capture_state`,`capture_tn`] >>
  simp[] >>
  BETA_TAC >>
  once_rewrite_tac[GSYM vyperStateTheory.bind_assoc] >>
  (irule gas_outcome_full_mods_bind_all_path >>
  conj_tac >- (rpt gen_tac >> BETA_TAC >>
    rpt (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      (reverse conj_tac >-
        simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result,
          vyperStorageTraceTheory.storage_trace_frame_state_reads,
          vyperStorageTraceTheory.storage_trace_frame_lifts,
          exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
      gen_tac >> BETA_TAC) >>
    simp[vyperStorageTraceTheory.storage_trace_frame_return]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
    goal_assum (drule_at Any) >> fs[]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> fs[]) >>
  conj_tac >- simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame] >>
  qexists_tac `\H res ee G tn t. start_post H res ee G tn t /\
    ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx start) _) _ _ _`
        (irule_at Any) >>
      reverse conj_tac
      >- (rpt strip_tac >> pop_assum (mp_tac o BETA_RULE) >>
          POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `res` >>
          simp[exprSimDefsTheory.expr_exit_INL] >>
          rename1 `expr_exit (INR exc) r` >>
          qspec_then `Value` (qspec_then `INR exc`
            (fn th => simp[SIMP_RULE (srw_ss()) [] th]))
            exprSimDefsTheory.expr_exit_success_map >>
          gvs[exprSimDefsTheory.halt_exit_def]) >> simp[]) >>
  qx_genl_tac [`start_marks`,`start_res`,`start_mid`,`start_G`,`start_tn`,`start_state`] >>
  strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `!H. valid_horizon cx st0 H start_mid.storage_trace ==>
      gas_origin_ptr_path F _ (capture_state,capture_G,capture_tn) start_marks
        (OK start_state,start_G,start_tn)`
    (mk_asm "start_path") >>
  `valid_horizon cx st0 (storage_trace_horizon start_mid.storage_trace)
      start_mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==> start_post _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon start_mid.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `start_post`,NoAsms] >> strip_tac >>
  rename1 `start_res = INL start_v` >>
  qpat_assum `start_res = INL start_v` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `start_v` >> conj_tac >- REFL_TAC >>
  `start_mid with gas_obs := [] = start_mid` by
    (qpat_assum `start_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env start_mid` by
    (qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     drule_all create_operand_typed_endpoint >> simp[]) >>
  `body_exprs_full_ok_mods mods exps cx [len]` by
    (qpat_assum `body_exprs_full_ok_mods mods exps cx [start;len]`
       (mp_tac o cj 2 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     disch_then irule >>
     qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
       (qspec_then `[]` (mp_tac o MATCH_MP vyperStatePreservationTheory.bind_split)) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  `body_const_cells_agree mods cx env start_mid` by
    (`body_const_cells_agree mods cx env (start_mid with gas_obs := [])`
       suffices_by simp[] >>
     irule slice_read_const_frame >>
     qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
       (qspec_then `[]` (irule_at Any)) >> goal_assum (drule_at Any) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env len start_mid` by
    (qpat_assum `!e ee. MEM e _ /\ _ ==> _`
       (qspecl_then [`len`,`start_mid`] mp_tac) >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty len start_mid` by
    (`body_expr_full_ok_mods mods exps cx len` by
       fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
     simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`env`,`cenv.ce_module`,`tops`] >> simp[]) >>
  `return_buf_frame d cenv sd start_state` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`capture_state`,`sc`] >> simp[] >>
     conj_tac
     >- (qpat_assum `expr_post _ _ _ _ _ start mid sc sd capture_state start_mid start_v start_op start_state`
           (ACCEPT_TAC o MATCH_MP (cj 6 (iffLR loweringPostsTheory.expr_post_def)))) >>
     fs[exprLoweringPropsTheory.ci_mono_def]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x)` by
    (qpat_assum `ci_mono sc sd` mp_tac >>
     qpat_assum `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x` mp_tac >>
     qpat_assum `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sc x` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sc` >>
     fs[exprLoweringPropsTheory.ci_mono_def]) >>
  `!H. valid_horizon cx st0 H start_mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx start_mid start_state /\
     storage_well_formed_on cx start_mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx start_mid start_G start_tn start_state` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[loweringPostsTheory.expr_post_def] >> metis_tac[]) >>
  `gas_admissible (bind (eval_expr cx len) (read_result cx)) expr_res_ok start_mid` by
    (irule expr_body_pre_mods_gas_admissible >>
     first_assum (irule_at Any)) >>
  asm_x "start_path"
    (qspec_then `storage_trace_horizon start_mid.storage_trace` (drule_then assume_tac)) >>
  `!fn inst u. frag_reachable ctx func start_state fn inst u ==> dalloca_fmp_headroom inst u` by
    slice_transport_no_wrap
      `gas_origin_ptr_path F _ (capture_state,capture_G,capture_tn) start_marks
        (OK start_state,start_G,start_tn)`
      `!fn i z. frag_reachable ctx func capture_state fn i z ==> _` >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp start_state` by
    slice_endpoint_bound
      `!H. valid_horizon _ _ H start_mid.storage_trace ==>
        stmt_state_rel H ctx func cenv cx start_mid start_state /\ _`
      `storage_trace_horizon start_mid.storage_trace` >>
  qpat_x_assum `expr_sim_full F _ _ _ _ len _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sd`,`se`,`shadow_sd`,`shadow_se`,
    `len_op`,`start_state`,`start_G`,`start_tn`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ _ (start_mid,start_state,start_G,start_tn) length_post _` >>
  once_rewrite_tac[GSYM vyperStateTheory.bind_assoc] >>
  (irule gas_outcome_full_mods_bind_all >>
   conj_tac >- (rpt gen_tac >> BETA_TAC >>
     rpt (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
       simp[vyperStorageTraceTheory.storage_trace_frame_state_reads,
         vyperStorageTraceTheory.storage_trace_frame_lifts,
         vyperStorageTraceTheory.storage_trace_frame_return,
         exprSimSliceOrdinaryContinueTheory.slice_read_frame] >> rpt gen_tac)) >>
   conj_tac >- (rpt strip_tac >>
     qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
     goal_assum (drule_at Any) >> fs[]) >>
   conj_tac >- (rpt strip_tac >>
     qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> fs[]) >>
   conj_tac >- simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame] >>
   qexists_tac `\H res ee G tn t. length_post H res ee G tn t /\
     ee.gas_obs = [] /\ ~t.vs_halted` >>
   reverse conj_tac
   >- (irule gas_outcome_full_mods_post_source >>
       qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx len) _) _ _ _`
         (irule_at Any) >>
       reverse conj_tac
       >- (rpt strip_tac >> pop_assum (mp_tac o BETA_RULE) >>
           POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `res` >>
           simp[exprSimDefsTheory.expr_exit_INL] >>
           rename1 `expr_exit (INR exc) r` >>
           qspec_then `Value` (qspec_then `INR exc`
             (fn th => simp[SIMP_RULE (srw_ss()) [] th]))
             exprSimDefsTheory.expr_exit_success_map >>
          gvs[exprSimDefsTheory.halt_exit_def]) >> simp[]) >>
   qx_genl_tac [`length_marks`,`length_res`,`length_mid`,`length_G`,`length_tn`,`length_state`] >>
   strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
   `valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace)
       length_mid.storage_trace` by
     fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
   qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==> _`
     (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >>
   (impl_tac >- simp[]) >>
   simp[Abbr `length_post`,NoAsms] >> strip_tac >>
   rename1 `length_res = INL length_v` >>
   qpat_assum `length_res = INL length_v` SUBST_ALL_TAC >>
   disj1_tac >> qexists_tac `length_v` >> conj_tac >- REFL_TAC >>
   `length_mid with gas_obs := [] = length_mid` by
     (qpat_assum `length_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>

   `MAP FDOM mid.scopes = MAP FDOM start_mid.scopes /\
    ?i. start_v = IntV (&i) /\ i < dimword (:256) /\
        eval_operand start_op start_state = SOME (n2w i)` by
     (qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
        (qspec_then `[]` assume_tac) >> fs[] >>
      qpat_assum `expr_post _ _ _ _ _ start _ _ _ _ start_mid start_v start_op start_state`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env _ _`])
          (GEN_ALL slice_uint_read_post_mods)) >>
      disch_then (qspecl_then [`gas_explicit start_marks capture_state.vs_gas_readings`] mp_tac) >>
      `start_mid with gas_obs := [] = start_mid` by
        (qpat_assum `start_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >> simp[]) >>
   rename1 `start_v = IntV (&i)` >>
   qpat_assum `start_v = IntV (&i)` SUBST_ALL_TAC >>
   `MAP FDOM start_mid.scopes = MAP FDOM length_mid.scopes /\
    ?k. length_v = IntV (&k) /\ k < dimword (:256) /\
        eval_operand len_op length_state = SOME (n2w k)` by
     (qpat_assum `!tail. bind (eval_expr cx len) _ _ = _`
        (qspec_then `[]` assume_tac) >> fs[] >>
      qpat_assum `expr_post _ _ _ _ _ len _ _ _ _ length_mid length_v len_op length_state`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env _ _`])
          (GEN_ALL slice_uint_read_post_mods)) >>
      disch_then (qspecl_then [`gas_explicit length_marks start_state.vs_gas_readings`] mp_tac) >> simp[]) >>
   rename1 `length_v = IntV (&k)` >>
   qpat_assum `length_v = IntV (&k)` SUBST_ALL_TAC >>
   `!H. valid_horizon cx st0 H length_mid.storage_trace ==>
        valid_horizon cx st0 H start_mid.storage_trace` by
     (rpt strip_tac >>
      qpat_assum `!tail. bind (eval_expr cx len) _ _ = _`
        (qspec_then `[]`
          (mp_then (Pos (el 2)) mp_tac vyperStorageFootprintTheory.valid_horizon_frame)) >>
      simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
   `!H. valid_horizon cx st0 H start_mid.storage_trace ==>
        valid_horizon cx st0 H mid.storage_trace` by
     (rpt strip_tac >>
      qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
        (qspec_then `[]`
          (mp_then (Pos (el 2)) mp_tac vyperStorageFootprintTheory.valid_horizon_frame)) >>
      simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
   `valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace)
       start_mid.storage_trace /\
    valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace)
       mid.storage_trace` by
     (conj_asm1_tac >> first_assum irule >> first_assum MATCH_ACCEPT_TAC) >>
   qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==> _ /\ start_mid.gas_obs = [] /\ _`
     (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >>
   (impl_tac >- simp[]) >> simp[NoAsms] >> strip_tac >>
   `stmt_state_rel (storage_trace_horizon length_mid.storage_trace)
       ctx func cenv cx mid capture_state` by
     (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
        stmt_state_rel _ _ _ _ _ _ capture_state /\ _`
        (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >> simp[]) >>
   `expr_val_at cenv cx (BaseT bt) sa sc mid v src_op capture_state` by
     (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
        expr_post _ _ _ _ _ src es sa sc s0 mid v src_op captured`
        (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >>
      (impl_tac >- simp[]) >>
      disch_then (mp_tac o MATCH_MP (cj 4 (iffLR loweringPostsTheory.expr_post_def))) >>
      simp[Abbr `capture_state`,slice_capture_value_index]) >>
   `sc.cs_next_var <= sd.cs_next_var /\ sd.cs_next_var <= se.cs_next_var /\
    sc.cs_next_id <= sd.cs_next_id /\ sd.cs_next_id <= se.cs_next_id` by
     fs[exprLoweringPropsTheory.ci_mono_def] >>
   `!x. src_op = Var x ==> not_fresh_at sc x` by
     (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
      qexists_tac `st1` >> simp[]) >>
   `~is_word_type (BaseT bt)` by fs[compileEnvTheory.is_word_type_def] >>
   `!j. w2n src_ptr + 32 <= j /\
        j < w2n src_ptr + 32 + LENGTH source_bytes ==> j NOTIN capture_tn.t_mem` by
     (gen_tac >> disch_tac >>
      qpat_assum `!j. w2n src_ptr <= j /\ _ ==> _` irule >> decide_tac) >>
   `wb_frame cenv mid start_mid sc capture_state start_state` by
     (qpat_assum `expr_post _ _ _ _ _ start mid sc sd capture_state start_mid _ start_op start_state`
        (mp_then Any MATCH_ACCEPT_TAC expr_post_frame)) >>
   `!n b sz. local_region cenv start_mid.scopes start_state n b sz <=>
              local_region cenv mid.scopes capture_state n b sz` by
     (rpt gen_tac >> drule_all log_frame_local_region >> simp[]) >>
   `ghost_kept_at lo cenv mid sc capture_G capture_tn capture_state length_G length_tn` by
     (irule ghost_kept_at_trans >> goal_assum (drule_at Any) >>
      qexistsl_tac [`start_G`,`sd`,`start_tn`] >> simp[] >>
      qpat_assum `expr_post _ _ _ _ _ start mid sc sd capture_state start_mid _ start_op start_state` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[expr_post_def]) >>
   `ghost_kept cenv mid sc capture_G capture_tn capture_state length_G length_tn` by
     (qpat_assum `ghost_kept_at lo cenv mid sc capture_G capture_tn capture_state length_G length_tn`
       mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
       simp[ghost_kept_def,ghost_kept_at_def] >> metis_tac[]) >>
   `log_arg_clear cenv cx (BaseT bt) v` by
     (irule slice_log_arg_clear_base_mods >> goal_assum (drule_at Any)) >>
   `mem_bytes_at (w2n src_ptr + 32) (LENGTH source_bytes) length_state.vs_memory = source_bytes` by
     (slice_use
        [`expr_post _ _ _ _ _ start mid sc sd capture_state start_mid _ start_op start_state`,
         `expr_post _ _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state`,
         `expr_val_at cenv cx (BaseT bt) sa sc mid v src_op capture_state`]
        (GEN_ALL slice_dynamic_payload_from_clear) >>
      disch_then irule >> simp[] >> qexists_tac `vt` >> fs[arithmeticTheory.ADD_COMM]) >>
   `!j. w2n src_ptr + 32 <= j /\ j < w2n src_ptr + 32 + LENGTH source_bytes ==>
        j NOTIN length_tn.t_mem` by
     (rpt strip_tac >> spose_not_then assume_tac >>
      `w2n src_ptr <= j /\ j < w2n src_ptr + val_footprint vt v` by decide_tac >>
      `evaluate_type (get_tenv cx) (BaseT bt) = SOME vt` by fs[] >>
      drule_all bop_argument_taint_kept >> disch_tac >>
      qpat_assum `!j. w2n src_ptr + 32 <= j /\ _ ==> j NOTIN capture_tn.t_mem`
        (qspec_then `j` mp_tac) >> simp[]) >>
   `!op w. (!z. op = Var z ==> not_fresh_at sc z /\ not_fresh_at sd z) /\
           (!l. op <> Label l) /\ eval_operand op capture_state = SOME w ==>
           eval_operand op length_state = SOME w` by
     (qpat_assum `expr_post _ _ _ _ _ start mid sc sd capture_state start_mid _ start_op start_state` mp_tac >>
      qpat_assum `expr_post _ _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[slice_two_posts_operands]) >>
   `!dp n. not_fresh_at sc dp /\ not_fresh_at sd dp /\
           ptr_covers capture_G capture_tn dp capture_state n ==>
           ptr_covers length_G length_tn dp length_state n` by
     (qx_genl_tac [`kept_dp`,`kept_n`] >> strip_tac >>
      `?kept_w. eval_operand (Var kept_dp) capture_state = SOME kept_w` by
        (qpat_assum `ptr_covers capture_G capture_tn kept_dp capture_state kept_n` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >>
         simp[ptr_covers_def,eval_operand_def] >> metis_tac[]) >>
      `eval_operand (Var kept_dp) length_state = SOME kept_w` by
        (qpat_assum `!op w. (!z. op = Var z ==> _ /\ _) /\ _ /\ _ ==> _` irule >> simp[]) >>
      irule ghost_kept_ptr_covers >>
      goal_assum (drule_at (Pat `ghost_kept _ _ _ _ _ _ _ _`)) >>
      qexists_tac `kept_w` >> simp[]) >>
   `(!x. start_op = Var x ==> not_fresh_at sd x) /\
    (!l. start_op <> Label l)` by
     (`is_word_type (expr_type start)` by simp[compileEnvTheory.is_word_type_def] >>
      qpat_assum `lower_value compile_expr cenv ty start sc = _`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env start mid`])
          (GEN_ALL bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape)) >>
      simp[]) >>
   `(!x. len_op = Var x ==> not_fresh_at se x) /\
    (!l. len_op <> Label l)` by
     (`is_word_type (expr_type len)` by simp[compileEnvTheory.is_word_type_def] >>
      qpat_assum `lower_value compile_expr cenv ty len sd = _`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env len start_mid`])
          (GEN_ALL bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape)) >>
      simp[]) >>
   `op_prov start_G start_op = NONE /\ op_taint start_tn start_op = {} /\
    op_prov length_G len_op = NONE /\ op_taint length_tn len_op = {}` by
     (qpat_assum `ptr_val_ok _ _ _ start_op start_G start_tn start_state` mp_tac >>
      qpat_assum `ptr_val_ok _ _ _ len_op length_G length_tn length_state` mp_tac >>
      qpat_assum `expr_type start = BaseT (UintT 256)` mp_tac >>
      qpat_assum `expr_type len = BaseT (UintT 256)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> ntac 2 strip_tac >>
      simp[bodyPtrDefsTheory.ptr_val_ok_def, loweringPostsTheory.post_value_type_word,
        compileEnvTheory.is_word_type_def]) >>
   `eval_operand start_op length_state = SOME (n2w i)` by
     (qpat_assum `expr_post _ _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state`
        (mp_then Any mp_tac exprSimSliceOrdinaryFrameTheory.slice_post_operands) >>
      disch_then (qspecl_then [`start_op`,`n2w i`] mp_tac) >> simp[]) >>
   `op_prov length_G start_op = NONE /\ op_taint length_tn start_op = {}` by
     (qpat_assum `ghost_kept_at lo cenv start_mid sd start_G start_tn start_state length_G length_tn`
        (mp_tac o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
      qpat_assum `!x. start_op = Var x ==> not_fresh_at sd x` mp_tac >>
      qpat_assum `op_prov start_G start_op = NONE` mp_tac >>
      qpat_assum `op_taint start_tn start_op = {}` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `start_op` >>
      simp[ptrDisciplineTheory.op_prov_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
   rename1 `src_len = Var limit_name` >>
   rename1 `src_data = Var data_name` >>
   `not_fresh_at sd limit_name /\ not_fresh_at sd data_name` by
     (conj_tac >> irule freshWritesTheory.not_fresh_at_mono >>
      qexists_tac `sc` >> simp[]) >>
   `eval_operand src_len length_state = SOME (n2w (LENGTH source_bytes)) /\
    eval_operand src_data length_state = SOME (src_ptr+32w)` by
     (conj_tac >>
      qpat_assum `!op w. (!z. op = Var z ==> _ /\ _) /\ _ /\ _ ==> _` irule >>
      simp[] >> metis_tac[]) >>
   `ptr_covers capture_G capture_tn data_name capture_state (LENGTH source_bytes)` by
     (qpat_assum `!j. j <= LENGTH source_bytes ==> ?dp. src_data = Var dp /\ _`
        (qspec_then `LENGTH source_bytes` mp_tac) >>
      qpat_assum `src_data = Var data_name` (fn th => simp[NoAsms,th])) >>
   `ptr_covers length_G length_tn data_name length_state (LENGTH source_bytes)` by
     (qpat_assum `!dp n. not_fresh_at sc dp /\ not_fresh_at sd dp /\ _ ==> _`
        (qspecl_then [`data_name`,`LENGTH source_bytes`] mp_tac) >> simp[]) >>
   `op_prov length_G src_len = NONE /\ op_taint length_tn src_len = {}` by
     (qpat_assum `ghost_kept_at lo cenv mid sc capture_G capture_tn capture_state start_G start_tn`
        (mp_tac o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
      qpat_assum `ghost_kept_at lo cenv start_mid sd start_G start_tn start_state length_G length_tn`
        (mp_tac o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
      qpat_assum `op_prov capture_G src_len = NONE` mp_tac >>
      qpat_assum `op_taint capture_tn src_len = {}` mp_tac >>
      qpat_assum `src_len = Var limit_name` mp_tac >>
      qpat_assum `not_fresh_at sc limit_name` mp_tac >>
      qpat_assum `not_fresh_at sd limit_name` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[ptrDisciplineTheory.op_prov_def] >> metis_tac[]) >>
   `not_fresh_at se limit_name /\ not_fresh_at se data_name` by
     (conj_tac >> irule freshWritesTheory.not_fresh_at_mono >>
      qexists_tac `sd` >> simp[]) >>
   `!x. start_op = Var x ==> not_fresh_at se x` by
     (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
      qexists_tac `sd` >> simp[]) >>
   `w2n src_ptr + 32 + LENGTH source_bytes <= capture_state.vs_alloca_next` by
     (simp[Abbr `capture_state`] >>
      qpat_assum `captured = t with vs_vars := _`
        (mp_tac o AP_TERM ``\s:venom_state. s.vs_alloca_next``) >>
      simp[NoAsms] >> disch_then SUBST1_TAC >> simp[]) >>
   `w2n (src_ptr+32w) = w2n src_ptr+32` by
     (simp[wordsTheory.w2n_add_2,wordsTheory.w2n_n2w] >> decide_tac) >>
   `w2n (src_ptr+32w) + LENGTH source_bytes <= length_state.vs_alloca_next` by
     (qpat_assum `w2n src_ptr + 32 + LENGTH source_bytes <= capture_state.vs_alloca_next` mp_tac >>
      qpat_assum `capture_state.vs_alloca_next <= start_state.vs_alloca_next` mp_tac >>
      qpat_assum `start_state.vs_alloca_next <= length_state.vs_alloca_next` mp_tac >>
      qpat_assum `w2n (src_ptr+32w) = w2n src_ptr+32` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
   `LENGTH source_bytes <= bytelike_type_bound (expr_type src)` by
     (qpat_assum `evaluate_type (get_tenv cx) (expr_type src) = SOME vt` mp_tac >>
      qpat_assum `value_has_type vt v` mp_tac >>
      qpat_assum `expr_type src = BaseT bt` mp_tac >>
      qpat_assum `bt = _` mp_tac >>
      qpat_assum `v = BytesV source_bytes \/
        (?str. v = StringV str /\ source_bytes = MAP (n2w o ORD) str)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      gvs[vyperValueTheory.evaluate_type_def,
        vyperTypingTheory.value_has_type_def,
        vyperTypeSystemTheory.bytelike_type_bound_def]) >>
   `(i+k <= LENGTH source_bytes ==> k <= n)` by
     (drule slice_capacity_alternatives >> strip_tac
      >- (qpat_assum `!tail. bind (eval_expr cx len) _ _ = _`
            (qspec_then `[]` mp_tac) >>
          qpat_assum `len = Literal _ (IntL _)` mp_tac >>
          qpat_assum `_ <= &n` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
          gvs[vyperInterpreterTheory.evaluate_def,
            vyperStateTheory.bind_def,vyperStateTheory.return_def,
            vyperStateTheory.lift_sum_def,vyperStateTheory.read_result_def,
            vyperValueOperationTheory.evaluate_literal_def] >> intLib.ARITH_TAC) >>
      decide_tac) >>
   `?slice_result.
      ((a = BaseT (BytesT (Dynamic n)) /\
         slice_result = BytesV (TAKE k (DROP i source_bytes))) \/
       (?str. a = BaseT (StringT n) /\
         source_bytes = MAP (n2w o ORD) str /\
         slice_result = StringV (TAKE k (DROP i str)))) /\
      !acc. evaluate_builtin cx acc a (Slice n)
        (MAP expr_type [src;start;len]) [v;IntV (&i);IntV (&k)] =
        if i+k <= LENGTH source_bytes then INL slice_result
        else INR (RuntimeError "evaluate_slice range")` by
     (qpat_assum `(a = BaseT (BytesT (Dynamic n)) /\ _) \/ _` mp_tac >>
      qpat_assum `expr_type src = BaseT bt` mp_tac >>
      qpat_assum `bt = _` mp_tac >>
      qpat_assum `evaluate_type (get_tenv cx) (expr_type src) = SOME vt` mp_tac >>
      qpat_assum `value_has_type vt v` mp_tac >>
      qpat_assum `v = BytesV source_bytes \/
        (?str. v = StringV str /\ source_bytes = MAP (n2w o ORD) str)` mp_tac >>
      qpat_assum `i+k <= LENGTH source_bytes ==> k <= n` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      gvs[vyperValueTheory.evaluate_type_def,vyperTypingTheory.value_has_type_def] >>
      simp[vyperContextTheory.evaluate_builtin_def,slice_bytes_nat,slice_string_nat] >>
       Cases_on `i+k <= LENGTH source_bytes` >> fs[] >>
       qmatch_goalsub_rename_tac `StringV (TAKE k (DROP i chars))` >>
       qexists_tac `StringV (TAKE k (DROP i chars))` >> simp[] >>
       qexists_tac `chars` >> simp[]) >>
   `32+n <= type_memory_bytes cenv a` by
     (qpat_assum `a = BaseT _` mp_tac >>
      qspec_then `n` mp_tac valueTypingMemoryPropsTheory.word_size_capacity >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      fs[compileEnvTheory.type_memory_bytes_def,vfmConstantsTheory.word_size_def]) >>
   `type_memory_bytes cenv a < dimword (:256)` by
     (qpat_assum `expr_body_pre_mods mods cenv cx env (Builtin a (Slice n) _) es` mp_tac >>
      qpat_assum `a = BaseT _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      gvs[expr_body_pre_mods_def,allocLimitsTheory.alloc_limits_expr_def,
         allocLimitsTheory.type_alloc_ok_def,compileEnvTheory.is_word_type_def] >>
      simp[wordsTheory.dimword_def] >> decide_tac) >>
   `?out. compile_slice_data src_len src_data start_op len_op
       (type_memory_bytes cenv a) se = (out,sb) /\
     vv = LocatedValue a (mk_ptr out LocMemory)` by
     (qpat_assum `as_ptr_val a LocMemory _ = (vv,sb)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      Cases_on `compile_slice_data src_len src_data start_op len_op
        (type_memory_bytes cenv a) se` >>
      simp[as_ptr_val_def] >> strip_tac >> gvs[]) >>
   `!H. valid_horizon cx st0 H length_mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx length_mid length_state /\
     storage_well_formed_on cx length_mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx length_mid length_G length_tn length_state` by
     (rpt strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
        _ H (INL _) length_mid length_G length_tn length_state /\ _`
        (qspec_then `H` mp_tac) >>
      qpat_assum `valid_horizon cx st0 H length_mid.storage_trace` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[loweringPostsTheory.expr_post_def] >> metis_tac[]) >>
   `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
       not_fresh_at se x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
       not_fresh_at se x)` by
     (`sa.cs_next_var <= se.cs_next_var` by
        (qpat_assum `ci_mono sa st1` mp_tac >>
         qpat_assum `ci_mono st1 sc` mp_tac >>
         qpat_assum `ci_mono sc sd` mp_tac >>
         qpat_assum `ci_mono sd se` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >>
         simp[exprLoweringPropsTheory.ci_mono_def] >> decide_tac) >>
      qpat_assum `!x sz. cenv.ce_return_buf = _ ==> not_fresh_at sa x` mp_tac >>
      qpat_assum `!x sz. cenv.ce_return_pc = _ ==> not_fresh_at sa x` mp_tac >>
      qpat_assum `sa.cs_next_var <= se.cs_next_var` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sa` >>
      metis_tac[]) >>
   `evaluate_slice v (IntV (&i)) (IntV (&k)) n =
      if i+k <= LENGTH source_bytes then INL slice_result
      else INR (RuntimeError "evaluate_slice range")` by
     (qpat_assum `!acc. evaluate_builtin _ _ _ _ _ _ = _`
        (qspec_then `length_mid.accounts` mp_tac) >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[vyperContextTheory.evaluate_builtin_def]) >>
   `compile_slice_data src_len (Var data_name) start_op len_op
       (type_memory_bytes cenv a) se = (out,sb)` by
     (qpat_assum `compile_slice_data _ _ _ _ _ se = (out,sb)` mp_tac >>
      qpat_assum `src_data = Var data_name` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
   `stmt_state_rel (storage_trace_horizon length_mid.storage_trace)
      ctx func cenv cx length_mid length_state` by
     (qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
          stmt_state_rel H ctx func cenv cx length_mid length_state /\ _`
        (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >> simp[]) >>
   `ctx_has_dalloca ctx ==> allocas_below_fmp length_state /\
      length_state.vs_alloca_next + pending_alloca_size func length_state <=
        w2n length_state.vs_initial_fmp` by
     slice_stmt_state_room `stmt_state_rel _ ctx func cenv cx length_mid length_state` >>
   qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ tail_source _ _ _` >>
   `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 tail_source (length_mid,length_state,length_G,length_tn)
      (\H res ee HG tm t.
        res = INL (Value slice_result) /\
        vv_post H ctx func cenv cx (Builtin a (Slice n) [src;start;len])
          length_mid se sb length_state ee (Value slice_result)
          (LocatedValue a (mk_ptr out LocMemory)) t /\
        vv_store_bound cx a a ee (Value slice_result)
          (LocatedValue a (mk_ptr out LocMemory)) t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ ghost_sites_placed ctx HG t /\
        length_state.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee HG tm t /\
        ptr_vv_ok cx a (Value slice_result) (LocatedValue a (mk_ptr out LocMemory)) ee HG tm t /\
        ptr_buf_ok cenv (Builtin a (Slice n) [src;start;len]) out HG t /\
        ghost_kept_at lo cenv length_mid se length_G length_tn length_state HG tm /\
        ctor_immutable_kept lo [] cenv cx length_state length_tn t tm)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))` by
    (qpat_assum `a = BaseT _` SUBST_ALL_TAC >>
     asm "tail_run" irule >>
     `contract_inv cenv.ce_modules exps ctx cenv cx` by
       (qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
          ACCEPT_TAC (REWRITE_RULE [GSYM
            (MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules inv)] inv))) >>
     qpat_assum `compile_slice_data src_len (Var data_name) _ _ _ se = (out,sb)`
       (irule_at Any) >>
     qexistsl_tac [`src_ptr+32w`,`n`,`k`,`i`,`source_bytes`,`[src;start;len]`] >>
     simp[IgnAsm `source_bytes = _`,arithmeticTheory.ADD_COMM,
        venomStateTheory.eval_operand_def] >>
     conj_tac
     >- (qpat_assum `not_fresh_at se limit_name` mp_tac >>
         qpat_assum `not_fresh_at se data_name` mp_tac >>
         qpat_assum `!x. start_op = Var x ==> not_fresh_at se x` mp_tac >>
         qpat_assum `!x. len_op = Var x ==> not_fresh_at se x` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
     reverse conj_tac
     >- (qpat_assum `eval_operand src_data length_state = SOME (src_ptr+32w)` mp_tac >>
         qpat_assum `src_data = Var data_name` mp_tac >>
         rpt (qpat_x_assum `source_bytes = _` mp_tac) >>
         POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
         gvs[venomStateTheory.eval_operand_def] >> metis_tac[]) >>
     qunabbrev_tac `tail_source` >>
     qpat_assum `!acc. evaluate_builtin _ _ _ _ _ _ = _` mp_tac >>
     qpat_assum `slice_result = _` mp_tac >>
     rpt (qpat_x_assum `expr_type src = _` mp_tac) >>
     qpat_assum `bt = _` mp_tac >>
     qpat_assum `expr_type start = _` mp_tac >>
     qpat_assum `expr_type len = _` mp_tac >>
     rpt (qpat_x_assum `source_bytes = _` mp_tac) >>
     qpat_assum `eval_operand src_data length_state = SOME (src_ptr+32w)` mp_tac >>
     qpat_assum `src_data = Var data_name` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     gvs[] >>
     simp[vyperStateTheory.get_accounts_def,vyperStateTheory.bind_def,
       vyperStateTheory.lift_sum_def] >>
     IF_CASES_TAC >>
     simp[vyperStateTheory.return_def,vyperStateTheory.raise_def,
       venomStateTheory.eval_operand_def] >> metis_tac[]) >>
   qunabbrev_tac `tail_source` >>
   (irule gas_outcome_full_mods_post_source >>
   qpat_assum `gas_outcome_full_mods F _ _ _ _ _
     (length_mid,length_state,length_G,length_tn) _ _` (irule_at Any) >>
   reverse conj_tac >- simp[] >>
   qx_genl_tac [`H`,`res`,`ee`,`HG`,`tm`,`target`] >> strip_tac >>
   RULE_ASSUM_TAC BETA_RULE >>
   qpat_x_assum `res = INL _ /\ _` strip_assume_tac >>
   qpat_assum `res = INL _` SUBST_ALL_TAC >>
   `ee with gas_obs := [] = ee` by
     (qpat_assum `ee.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
   `length_mid with gas_obs := [] = length_mid` by
     (qpat_assum `length_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
   `ee = length_mid` by
     (qpat_assum `!tail. bind get_accounts _ _ = _` (qspec_then `[]` mp_tac) >>
      qpat_assum `evaluate_slice v (IntV (&i)) (IntV (&k)) n = _` mp_tac >>
      qpat_assum `ee with gas_obs := [] = ee` mp_tac >>
      qpat_assum `length_mid with gas_obs := [] = length_mid` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      Cases_on `i+k <= LENGTH source_bytes` >>
      fs[vyperStateTheory.get_accounts_def,vyperStateTheory.bind_def,
         vyperStateTheory.lift_sum_def,vyperStateTheory.return_def,
         vyperStateTheory.raise_def,vyperContextTheory.evaluate_builtin_def] >>
      qpat_assum `evaluate_slice v (IntV (&i)) (IntV (&k)) n = _`
        (fn eq => full_simp_tac (srw_ss())
          [eq,vyperStateTheory.return_def,vyperStateTheory.raise_def]) >>
      qpat_assum `length_mid with gas_obs := _ = ee with gas_obs := []`
        (mp_tac o Q.AP_TERM `\st:evaluation_state. st with gas_obs := []`) >> simp[]) >>
   qpat_assum `ee = length_mid` SUBST_ALL_TAC >>
   `valid_horizon cx st0 H start_mid.storage_trace` by
     (qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
        valid_horizon _ _ H start_mid.storage_trace` irule >> simp[]) >>
   `valid_horizon cx st0 H mid.storage_trace` by
     (qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==>
        valid_horizon _ _ H mid.storage_trace` irule >> simp[]) >>
   qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==>
     (?v. INL _ = INL v /\ expr_post H _ _ _ _ start _ _ _ _ _ _ _ _ /\ _) /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >>
   simp[NoAsms] >> strip_tac >>
   qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
     (?v. INL _ = INL v /\ expr_post H _ _ _ _ len _ _ _ _ _ _ _ _ /\ _) /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >>
   simp[NoAsms] >> strip_tac >>
   qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
     stmt_state_rel H _ _ _ _ mid capture_state /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
   `sc.cs_next_var <= sd.cs_next_var /\ sd.cs_next_var <= se.cs_next_var /\
    sc.cs_next_id <= sd.cs_next_id /\ sd.cs_next_id <= se.cs_next_id` by
     (qpat_assum `ci_mono sc sd` mp_tac >>
      qpat_assum `ci_mono sd se` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[exprLoweringPropsTheory.ci_mono_def]) >>
   `vv_post H ctx func cenv cx (Builtin a (Slice n) [src;start;len])
      mid sc sb capture_state length_mid (Value slice_result)
      (LocatedValue a (mk_ptr out LocMemory)) target` by
     (irule exprSimSliceOrdinaryContinueTheory.slice_two_operand_post_rebase >>
      qpat_assum `vv_post H _ _ _ _ _ length_mid se sb length_state length_mid _ _ target`
        (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state`
        (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ start mid sc sd capture_state start_mid _ start_op start_state`
        (irule_at Any) >>
      simp[NoAsms,loweringPostsTheory.expr_has_effect_thm] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
   `valid_horizon cx st0 H es.storage_trace` by
     (qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
        (qspec_then `[]`
          (mp_then (Pos (el 2)) mp_tac vyperStorageFootprintTheory.valid_horizon_frame)) >>
      simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
   qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
   qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
     expr_post H _ _ _ _ src es sa st1 s0 mid v src_op t /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
   `sa.cs_next_id <= st1.cs_next_id` by
     (qpat_assum `ci_mono sa st1` mp_tac >>
      simp[NoAsms,exprLoweringPropsTheory.ci_mono_def]) >>
   `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
     (qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
        (qspec_then `[]` mp_tac) >>
      POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
      drule (SRULE [SF ETA_ss]
        exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom) >> simp[]) >>
   `capture_state = captured with vs_inst_idx := LENGTH sc.cs_current_insts` by
     simp[Abbr `capture_state`] >>
   `vv_post H ctx func cenv cx (Builtin a (Slice n) [src;start;len])
      es sa sb s0 length_mid (Value slice_result)
      (LocatedValue a (mk_ptr out LocMemory)) target` by
     (irule exprSimSliceOrdinaryEntryTheory.slice_bytestring_source_post_rebase >>
      qpat_assum `expr_post H _ _ _ _ src es sa st1 s0 mid v src_op t`
        (irule_at Any) >>
      qpat_assum `compile_bytestring_src src_op st1 = ((src_len,src_data),sc)`
        (irule_at Any) >>
      qpat_assum `run_inst_seq (emitted_insts st1 sc) t = OK captured`
        (irule_at Any) >>
      qpat_assum `eval_operand src_op t = SOME src_ptr` (irule_at Any) >>
      qpat_assum `capture_state = captured with vs_inst_idx := _`
        (fn eq => pure_rewrite_tac[GSYM eq]) >>
      simp[NoAsms,loweringPostsTheory.expr_has_effect_thm] >>
      rpt conj_tac >> simp[] >> decide_tac) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 capture_G capture_tn` by
     (qpat_assum `ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` mp_tac >>
      qpat_assum `!x. not_fresh_at st1 x ==> _ /\ _ /\ _` mp_tac >>
      qpat_assum `capture_tn.t_mem = tn1.t_mem` mp_tac >>
      qpat_assum `sa.cs_next_var <= st1.cs_next_var` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      fs[bodyPtrDefsTheory.ghost_kept_at_def] >>
      metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
   `wb_frame cenv es mid sa s0 capture_state` by
     (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
        expr_post H _ _ _ _ src es sa sc s0 mid v src_op captured`
        (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >>
      qpat_assum `capture_state = captured with vs_inst_idx := _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      gvs[loweringPostsTheory.expr_post_def,loweringPostsTheory.wb_frame_def,
        venomStateTheory.lookup_var_def,exprSimPropsTheory.locals_kept_inst_idx] >>
      metis_tac[]) >>
   `sa.cs_next_id <= sc.cs_next_id` by decide_tac >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 start_G start_tn` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`capture_G`,`capture_tn`,
          `mid`,`sc`,`start_G`,`start_tn`,`capture_state`,`mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `wb_frame cenv mid start_mid sc capture_state start_state` by
     (qpat_assum `expr_post H _ _ _ _ start _ _ _ _ _ _ _ _`
        (mp_then Any ACCEPT_TAC exprSimWordArgsTheory.expr_post_frame)) >>
   `wb_frame cenv start_mid length_mid sd start_state length_state` by
     (qpat_assum `expr_post H _ _ _ _ len _ _ _ _ _ _ _ _`
        (mp_then Any ACCEPT_TAC exprSimWordArgsTheory.expr_post_frame)) >>
   `wb_frame cenv es start_mid sa s0 start_state` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`sa`,`mid`,`start_mid`,`sc`,
          `capture_state`,`start_state`] mp_tac)
          exprSimWordArgsTheory.wb_frame_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `sa.cs_next_var <= sd.cs_next_var /\ sa.cs_next_id <= sd.cs_next_id /\
    sa.cs_next_var <= se.cs_next_var /\ sa.cs_next_id <= se.cs_next_id` by decide_tac >>
   `wb_frame cenv es length_mid sa s0 length_state` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`sa`,`start_mid`,`length_mid`,`sd`,
          `start_state`,`length_state`] mp_tac)
          exprSimWordArgsTheory.wb_frame_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 length_G length_tn` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`start_G`,`start_tn`,
          `start_mid`,`sd`,`length_G`,`length_tn`,`start_state`,`start_mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 HG tm` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`length_G`,`length_tn`,
          `length_mid`,`se`,`HG`,`tm`,`length_state`,`length_mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `s0.vs_alloca_next <= target.vs_alloca_next` by
     (`s0.vs_alloca_next <= capture_state.vs_alloca_next` by
        (qpat_assum `s0.vs_alloca_next <= captured.vs_alloca_next` mp_tac >>
         qpat_assum `capture_state = captured with vs_inst_idx := _` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >> decide_tac) >>
   `ctx_has_dalloca ctx ==> allocas_below_fmp target` by
     qpat_assum `vv_post H ctx func cenv cx _ es sa sb s0 length_mid _ _ target`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o
        CONJUNCT1 o REWRITE_RULE[loweringPostsTheory.vv_post_def]) >>
   qpat_assum `vv_post H ctx func cenv cx _ es sa sb s0 length_mid _ _ target`
     (assume_tac o REWRITE_RULE[contextTheory.mk_ptr_def]) >>
   qpat_assum `vv_store_bound cx _ _ length_mid _ _ target`
     (assume_tac o REWRITE_RULE[contextTheory.mk_ptr_def]) >>
   qpat_assum `ptr_vv_ok cx _ _ _ length_mid HG tm target`
     (assume_tac o REWRITE_RULE[contextTheory.mk_ptr_def]) >>
   simp[vyperASTTheory.expr_type_def,exprLoweringTheory.lowered_value_type_def,
     contextTheory.mk_ptr_def,contextTheory.vv_location_def] >>
   qpat_assum `vv_post H ctx func cenv cx _ es sa sb s0 length_mid _ _ target` mp_tac >>
   qpat_assum `vv_store_bound cx _ _ length_mid _ _ target` mp_tac >>
   qpat_assum `ptr_vv_ok cx _ _ _ length_mid HG tm target` mp_tac >>
   qpat_assum `ptr_buf_ok cenv _ out HG target` mp_tac >>
   `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin a (Slice n) [src;start;len]))
      cenv cx s0 tn0 target tm` by
     (MATCH_MP_TAC (Q.INST [`capture` |-> `capture_state`,
         `t` |-> `t`,`tn1` |-> `tn1`,`capture_tn` |-> `capture_tn`,
         `start_state` |-> `start_state`,`start_tn` |-> `start_tn`,
         `length_state` |-> `length_state`,`length_tn` |-> `length_tn`] slice_kept_chain) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
   qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin a (Slice n) [src;start;len]))
      cenv cx s0 tn0 target tm` mp_tac >>
   qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp target` mp_tac >>
   qpat_assum `ghost_sites_placed ctx HG target` mp_tac >>
   qpat_assum `a = BaseT _` mp_tac >>
   qpat_assum `slice_result = _` mp_tac >>
   POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
   gvs[contextTheory.mk_ptr_def,compileEnvTheory.is_bytestring_type_def])))
QED

Resume slice_builtin_none_vv_full_from_runs[fixed_source]:
  qpat_x_assum `if is_bytestring_type _ then _ else _` mp_tac >> simp[] >>
  disch_then (qx_choosel_then [`buf`,`sm`,`shadow_sm`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `src_len = _` SUBST_ALL_TAC >>
  qpat_x_assum `src_data = _` SUBST_ALL_TAC >>
  `?m. expr_type src = BaseT (BytesT (Fixed m)) /\
       a = BaseT (BytesT (Dynamic n))` by
    (qpat_assum `(a = BaseT (BytesT (Dynamic n)) /\ _) \/ _` mp_tac >>
     qpat_assum `~is_bytestring_type (expr_type src)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     gvs[compileEnvTheory.is_bytestring_type_def] >>
     Cases_on `bd` >> gvs[compileEnvTheory.is_bytestring_type_def]) >>
  rename1 `expr_type src = BaseT (BytesT (Fixed m))` >>
  `gas_admissible (bind (eval_expr cx src) (read_result cx)) expr_res_ok es` by
    (irule expr_body_pre_mods_gas_admissible >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ src _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sa`,`st1`,`shadow_sa`,`shadow_s1`,
    `src_op`,`s0`,`G0`,`tn0`] mp_tac) >>
  (impl_tac >- (simp[] >> first_assum MATCH_ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ source_post _` >>
  simp[Once slice_eval_ordinary] >>
  simp[eval_exprs_cons_action,vyperStateTheory.bind_assoc] >>
  `eval_exprs cx [] = return []` by simp[FUN_EQ_THM,eval_exprs_nil,vyperStateTheory.return_def] >>
  simp[vyperStateTheory.bind_return,vyperStateTheory.bind_assoc] >>
  once_rewrite_tac[GSYM vyperStateTheory.bind_assoc] >>
  irule gas_outcome_full_mods_bind_all_path >>
  conj_tac >- (rpt gen_tac >> BETA_TAC >>
    rpt (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      (reverse conj_tac >-
        simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result,
          vyperStorageTraceTheory.storage_trace_frame_state_reads,
          vyperStorageTraceTheory.storage_trace_frame_lifts,
          exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
      gen_tac >> BETA_TAC) >>
    simp[vyperStorageTraceTheory.storage_trace_frame_return]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
    qexistsl_tac [`mid`,`t`,`v`] >> fs[]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> fs[]) >>
  conj_tac >- simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame] >>
  qexists_tac `\H res ee G tn t. source_post H res ee G tn t /\
    ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
      reverse conj_tac
      >- (rpt strip_tac >> Cases_on `res` >>
          fs[exprSimDefsTheory.expr_exit_INL] >>
          rename1 `expr_exit (INR exc) r` >>
          qspec_then `Value` (qspec_then `INR exc`
            (fn th => simp[SIMP_RULE (srw_ss()) [] th]))
            exprSimDefsTheory.expr_exit_success_map >>
          gvs[exprSimDefsTheory.halt_exit_def]) >> simp[]) >>
  rpt gen_tac >> strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
      mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> source_post _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `source_post`, NoAsms] >> strip_tac >>
  qpat_assum `res = INL v` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `v` >> conj_tac >- REFL_TAC >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env mid /\
   expr_result_typed env src (Value v)` by
    (qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     drule_all bodyCreateOperandSourceTheory.create_operand_typed_endpoint >> simp[]) >>
  `env.type_defs = get_tenv cx` by
    (qpat_assum `expr_sim_inv_mods mods cenv cx env es`
       (mp_then Any ACCEPT_TAC exprSimAbiDecodeEntryTypingTheory.abi_decode_inv_type_env)) >>
  `?vt. evaluate_type (get_tenv cx) (expr_type src) = SOME vt /\
        value_has_type vt v` by
    fs[vyperTypeExprResultTheory.expr_result_typed_def,
       vyperTypeExprSoundnessTheory.expr_runtime_typed_def,
       vyperTypeInvariantsTheory.value_result_typed_def] >>
  `?bs. v = BytesV bs /\ LENGTH bs = m /\ m <= 32` by
    (qpat_assum `expr_type src = BaseT (BytesT (Fixed m))` mp_tac >>
     qpat_assum `evaluate_type (get_tenv cx) (expr_type src) = SOME vt` mp_tac >>
     qpat_assum `value_has_type vt v` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     Cases_on `v` >>
     gvs[vyperValueTheory.evaluate_type_def,vyperTypingTheory.value_has_type_def]) >>
  rename1 `v = BytesV source_bytes` >>
  qpat_assum `v = BytesV source_bytes` SUBST_ALL_TAC >>
  `LENGTH source_bytes <= 32` by
    (qpat_assum `LENGTH source_bytes = m` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `post_value_type cenv src = BaseT (BytesT (Fixed m))` by
    (qpat_assum `expr_type src = BaseT (BytesT (Fixed m))` mp_tac >>
     qpat_assum `m <= 32` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     simp[loweringPostsTheory.post_value_type_word,compileEnvTheory.is_word_type_def]) >>
  `value_has_type (BaseTV (BytesT (Fixed m))) (BytesV source_bytes)` by
    fs[vyperTypingTheory.value_has_type_def] >>
  `!x. src_op = Var x ==> not_fresh_at st1 x` by
    (qpat_assum `lower_value compile_expr cenv (expr_type src) src sa = _` mp_tac >>
     qpat_assum `local_ptrs_reserved cenv sa` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     metis_tac[exprOperandVarTheory.compile_lower_value_var]) >>
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
     expr_post H ctx func cenv cx src es sa st1 s0 mid
       (BytesV source_bytes) src_op t /\
     ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t` by
    (rpt strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> source_post _ _ _ _ _ _ /\ _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> simp[NoAsms] >>
     strip_tac >> asm_rewrite_tac[]) >>
  `allocas_from lo t /\ lo <= t.vs_alloca_next` by fs[bodyPtrDefsTheory.ghost_inv_at_def] >>
  `sa.cs_next_var <= st1.cs_next_var` by fs[exprLoweringPropsTheory.ci_mono_def] >>
  `!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at st1 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at st1 x` by
    (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sa` >> simp[]) >>
  `return_buf_frame d cenv st1 t` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`s0`,`sa`] >> simp[] >>
     qpat_assum `expr_post (storage_trace_horizon mid.storage_trace) _ _ _ _ src _ _ _ _ _ _ _ _`
       (ACCEPT_TAC o MATCH_MP (cj 6 (iffLR loweringPostsTheory.expr_post_def)))) >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==>
      gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t,G1,tn1)`
    (qspec_then `storage_trace_horizon mid.storage_trace` (drule_then assume_tac)) >>
  `!fn inst u. frag_reachable ctx func t fn inst u ==> dalloca_fmp_headroom inst u` by
    slice_transport_no_wrap `gas_origin_ptr_path F _ (s0,G0,tn0) marks (OK t,G1,tn1)`
      `!fn i z. frag_reachable ctx func s0 fn i z ==> _` >>
  slice_use
    [`!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ src _ _ _ _ mid _ _ t /\ _`,
     `compile_alloc_buffer 32 st1 = _`, `emit_void MSTORE [buf.buf_operand;src_op] sm = _`,
     `expr_type src = BaseT (BytesT (Fixed m))`]
    exprSimSliceFixedStartEntryTheory.slice_fixed_capture_start_entry >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] mp_tac) >>
  (impl_tac >- (conj_tac
    >- (rpt gen_tac >> strip_tac >> asm "fixed_run" drule_all >>
        disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`,`G1`] ACCEPT_TAC)) >>
    simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then
    [`data_name`,`src_ptr`,`src_word`,`captured`,`capture_G`,`capture_tn`]
    (map_every assume_tac o CONJUNCTS)) >>
  `ghost_sites_placed ctx capture_G captured` by
    (`cs_extends st1 sc` by fs[exprLoweringPropsTheory.ci_mono_def] >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts st1 sc)` by
       (qpat_assum `compile_alloc_buffer 32 st1 = (buf,sm)`
          (strip_assume_tac o MATCH_MP compilerInstructionSuffixTheory.added_insts_allocate) >>
        qpat_assum `emit_void MSTORE [buf.buf_operand;src_op] sm = ((),sc)`
          (strip_assume_tac o MATCH_MP compilerInstructionSuffixTheory.added_insts_emit_void) >>
        `cs_extends st1 sm /\ cs_extends sm sc` by
          fs[exprLoweringPropsTheory.ci_mono_def] >>
        drule_all compilerInstructionSuffixTheory.added_insts_append >>
        disch_then SUBST1_TAC >> simp[venomInstTheory.mk_inst_def]) >>
     slice_capture_placement ``captured:venom_state``) >>
  `lo <= w2n src_ptr` by
    (qpat_assum `allocas_from lo captured` (irule o REWRITE_RULE [allocas_from_def]) >>
     qexistsl_tac [`st1.cs_next_id`,`32`] >> first_assum ACCEPT_TAC) >>
  `ctor_immutable_kept lo [] cenv cx t tn1 captured capture_tn` by
    (simp[NoAsms,ctor_immutable_kept_def] >> rpt gen_tac >> strip_tac >> conj_tac
     >- (qpat_assum `!off sz. regions_disjoint (w2n src_ptr) 32 off sz ==> _` irule >>
         simp[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
     gen_tac >> strip_tac >>
     qpat_assum `!j. j < t.vs_alloca_next /\ j IN capture_tn.t_mem ==> _` irule >>
     conj_tac
     >- (qpat_assum `lo <= t.vs_alloca_next` mp_tac >>
         qpat_assum `off + type_memory_size itv <= lo` mp_tac >>
         qpat_assum `i < off + type_memory_size itv` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> decide_tac) >>
     first_assum ACCEPT_TAC) >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace) ctx func cenv cx mid t` by
    (qpat_assum `expr_post (storage_trace_horizon _) _ _ _ _ src _ _ _ _ mid _ _ t`
       (mp_then Any ACCEPT_TAC exprSimWordArgsTheory.expr_post_state)) >>
  `!name b sz. local_region cenv mid.scopes t name b sz ==>
     mem_bytes_at b sz captured.vs_memory = mem_bytes_at b sz t.vs_memory /\
     (!j. b <= j /\ j < b+sz /\ j IN capture_tn.t_mem ==> j IN tn1.t_mem)` by
    (rpt gen_tac >> disch_tac >> conj_tac
     >- (qpat_assum `!off sz. regions_disjoint _ _ _ _ ==> _` irule >>
         qpat_assum `!name b len. local_region cenv mid.scopes t name b len ==> _`
           (qspecl_then [`name`,`b`,`sz`] match_mp_tac) >> simp[]) >>
     rpt strip_tac >>
     qpat_assum `!j. j < t.vs_alloca_next /\ j IN capture_tn.t_mem ==> _` irule >>
     simp[] >>
     `b+sz <= t.vs_alloca_next` by
       (drule_all bodyMemoryDefsTheory.body_local_region_frontier >> simp[]) >>
     irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac `b + sz` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `!j. j < lo /\ j IN capture_tn.t_mem ==> j IN tn1.t_mem` by
    (rpt strip_tac >>
     qpat_assum `!j. j < t.vs_alloca_next /\ j IN capture_tn.t_mem ==> _` irule >>
     simp[] >> decide_tac) >>
  `!x w. not_fresh_at st1 x /\ lookup_var x t = SOME w ==>
     lookup_var x captured = SOME w` by
    (qpat_assum `!x. not_fresh_at st1 x ==> lookup_var x captured = _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  `!x. not_fresh_at st1 x ==>
     FLOOKUP capture_G x = FLOOKUP G1 x /\
     op_taint capture_tn (Var x) = op_taint tn1 (Var x)` by
    (qpat_assum `!x. not_fresh_at st1 x ==> lookup_var x captured = _ /\ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  `body_exprs_full_ok_mods mods exps cx [start;len]` by
    (qpat_assum `body_exprs_full_ok_mods mods exps cx [src;start;len]`
       (mp_tac o cj 2 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     disch_then irule >>
     qpat_assum `!tail. bind _ _ _ = _`
       (qspec_then `[]` (mp_tac o MATCH_MP vyperStatePreservationTheory.bind_split)) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  `body_const_cells_agree mods cx env mid` by
    (`body_const_cells_agree mods cx env (mid with gas_obs := [])`
       suffices_by simp[] >>
     irule slice_read_const_frame >>
     qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
       (qspec_then `[]` (irule_at Any)) >> goal_assum (drule_at Any) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env start mid` by
    (qpat_assum `!e ee. MEM e _ /\ _ ==> _`
       (qspecl_then [`start`,`mid`] mp_tac) >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty start mid` by
    (`body_expr_full_ok_mods mods exps cx start` by
       (qpat_assum `body_exprs_full_ok_mods mods exps cx [start;len]`
          (ACCEPT_TAC o cj 1 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def])) >>
     simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`env`,`cenv.ce_module`,`tops`] >> simp[]) >>
  `st1.cs_next_var <= sc.cs_next_var /\ sa.cs_next_var <= sc.cs_next_var` by
    fs[exprLoweringPropsTheory.ci_mono_def] >>
  `s0.vs_alloca_next <= captured.vs_alloca_next` by
    (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `t.vs_alloca_next` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `gas_admissible (bind (eval_expr cx start) (read_result cx)) expr_res_ok mid` by
    (irule expr_body_pre_mods_gas_admissible >>
     first_assum (irule_at Any)) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ start _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sc`,`sd`,`shadow_sc`,`shadow_sd`,
    `start_op`,`captured`,`capture_G`,`capture_tn`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ _ (mid,captured,capture_G,capture_tn) start_post _` >>
  irule gasOutcomeFullZeroPrefixModsTheory.gas_outcome_full_mods_zero_prefix >>
  qexistsl_tac [`capture_G`,`captured`,`capture_tn`] >>
  conj_tac >- (gen_tac >> first_assum (MATCH_ACCEPT_TAC o SPEC_ALL)) >>
  BETA_TAC >>
  once_rewrite_tac[GSYM vyperStateTheory.bind_assoc] >>
  (irule gas_outcome_full_mods_bind_all_path >>
  conj_tac >- (rpt gen_tac >> BETA_TAC >>
    rpt (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
      (reverse conj_tac >-
        simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result,
          vyperStorageTraceTheory.storage_trace_frame_state_reads,
          vyperStorageTraceTheory.storage_trace_frame_lifts,
          exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
      gen_tac >> BETA_TAC) >>
    simp[vyperStorageTraceTheory.storage_trace_frame_return]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
    goal_assum (drule_at Any) >> fs[]) >>
  conj_tac >- (rpt strip_tac >>
    qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
    irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> fs[]) >>
  conj_tac >- simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame] >>
  qexists_tac `\H res ee G tn t. start_post H res ee G tn t /\
    ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx start) _) _ _ _`
        (irule_at Any) >>
      reverse conj_tac
      >- (rpt strip_tac >> pop_assum (mp_tac o BETA_RULE) >>
          POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `res` >>
          simp[exprSimDefsTheory.expr_exit_INL] >>
          rename1 `expr_exit (INR exc) r` >>
          qspec_then `Value` (qspec_then `INR exc`
            (fn th => simp[SIMP_RULE (srw_ss()) [] th]))
            exprSimDefsTheory.expr_exit_success_map >>
          gvs[exprSimDefsTheory.halt_exit_def]) >> simp[]) >>
  qx_genl_tac [`start_marks`,`start_res`,`start_mid`,`start_G`,`start_tn`,`start_state`] >>
  strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `!H. valid_horizon cx st0 H start_mid.storage_trace ==>
      gas_origin_ptr_path F _ (captured,capture_G,capture_tn) start_marks
        (OK start_state,start_G,start_tn)`
    (mk_asm "start_path") >>
  `valid_horizon cx st0 (storage_trace_horizon start_mid.storage_trace)
      start_mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==> start_post _ _ _ _ _ _ /\ _`
    (qspec_then `storage_trace_horizon start_mid.storage_trace` mp_tac) >>
  (impl_tac >- simp[]) >>
  simp[Abbr `start_post`,NoAsms] >> strip_tac >>
  rename1 `start_res = INL start_v` >>
  qpat_assum `start_res = INL start_v` SUBST_ALL_TAC >>
  disj1_tac >> qexists_tac `start_v` >> conj_tac >- REFL_TAC >>
  `start_mid with gas_obs := [] = start_mid` by
    (qpat_assum `start_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  `expr_sim_inv_mods mods cenv cx env start_mid` by
    (qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
       (qspec_then `[]` assume_tac) >>
     drule_all create_operand_typed_endpoint >> simp[]) >>
  `body_exprs_full_ok_mods mods exps cx [len]` by
    (qpat_assum `body_exprs_full_ok_mods mods exps cx [start;len]`
       (mp_tac o cj 2 o ONCE_REWRITE_RULE [bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
     disch_then irule >>
     qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
       (qspec_then `[]` (mp_tac o MATCH_MP vyperStatePreservationTheory.bind_split)) >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  `body_const_cells_agree mods cx env start_mid` by
    (`body_const_cells_agree mods cx env (start_mid with gas_obs := [])`
       suffices_by simp[] >>
     irule slice_read_const_frame >>
     qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
       (qspec_then `[]` (irule_at Any)) >> goal_assum (drule_at Any) >> simp[]) >>
  `expr_body_pre_mods mods cenv cx env len start_mid` by
    (qpat_assum `!e ee. MEM e _ /\ _ ==> _`
       (qspecl_then [`len`,`start_mid`] mp_tac) >> simp[]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty len start_mid` by
    (`body_expr_full_ok_mods mods exps cx len` by
       fs[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def] >>
     simp[GSYM bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     irule (cj 1 body_expr_full_ok_mods_simulations) >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`env`,`cenv.ce_module`,`tops`] >> simp[]) >>
  `return_buf_frame d cenv sd start_state` by
    (irule bodyMemoryDefsTheory.return_buf_frame_frame >>
     qexistsl_tac [`cenv`,`captured`,`sc`] >> simp[] >>
     conj_tac
     >- (qpat_assum `expr_post _ _ _ _ _ start mid sc sd captured start_mid start_v start_op start_state`
           (ACCEPT_TAC o MATCH_MP (cj 6 (iffLR loweringPostsTheory.expr_post_def)))) >>
     fs[exprLoweringPropsTheory.ci_mono_def]) >>
  `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x) /\
   (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sd x)` by
    (conj_tac >> rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
     qexists_tac `sc` >> fs[exprLoweringPropsTheory.ci_mono_def]) >>
  `!H. valid_horizon cx st0 H start_mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx start_mid start_state /\
     storage_well_formed_on cx start_mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx start_mid start_G start_tn start_state` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- simp[]) >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[loweringPostsTheory.expr_post_def] >> metis_tac[]) >>
  `gas_admissible (bind (eval_expr cx len) (read_result cx)) expr_res_ok start_mid` by
    (irule expr_body_pre_mods_gas_admissible >>
     first_assum (irule_at Any)) >>
  asm_x "start_path"
    (qspec_then `storage_trace_horizon start_mid.storage_trace` (drule_then assume_tac)) >>
  `!fn inst u. frag_reachable ctx func start_state fn inst u ==> dalloca_fmp_headroom inst u` by
    slice_transport_no_wrap
      `gas_origin_ptr_path F _ (captured,capture_G,capture_tn) start_marks
        (OK start_state,start_G,start_tn)`
      `!fn i z. frag_reachable ctx func captured fn i z ==> _` >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp start_state` by
    slice_endpoint_bound
      `!H. valid_horizon _ _ H start_mid.storage_trace ==>
        stmt_state_rel H ctx func cenv cx start_mid start_state /\ _`
      `storage_trace_horizon start_mid.storage_trace` >>
  qpat_x_assum `expr_sim_full F _ _ _ _ len _`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`,`sd`,`se`,`shadow_sd`,`shadow_se`,
    `len_op`,`start_state`,`start_G`,`start_tn`] mp_tac) >>
  (impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qmatch_asmsub_abbrev_tac
    `gas_outcome_full_mods F _ _ _ _ _ (start_mid,start_state,start_G,start_tn) length_post _` >>
  once_rewrite_tac[GSYM vyperStateTheory.bind_assoc] >>
  (irule gas_outcome_full_mods_bind_all >>
   conj_tac >- (rpt gen_tac >> BETA_TAC >>
     rpt (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
       simp[vyperStorageTraceTheory.storage_trace_frame_state_reads,
         vyperStorageTraceTheory.storage_trace_frame_lifts,
         vyperStorageTraceTheory.storage_trace_frame_return,
         exprSimSliceOrdinaryContinueTheory.slice_read_frame] >> rpt gen_tac)) >>
   conj_tac >- (rpt strip_tac >>
     qpat_assum `gas_marked_exec _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
     goal_assum (drule_at Any) >> fs[]) >>
   conj_tac >- (rpt strip_tac >>
     qpat_assum `gas_exempt_cert_mods _ _ _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> fs[]) >>
   conj_tac >- simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame] >>
   qexists_tac `\H res ee G tn t. length_post H res ee G tn t /\
     ee.gas_obs = [] /\ ~t.vs_halted` >>
   reverse conj_tac
   >- (irule gas_outcome_full_mods_post_source >>
       qpat_assum `gas_outcome_full_mods F _ _ _ _ (bind (eval_expr cx len) _) _ _ _`
         (irule_at Any) >>
       reverse conj_tac
       >- (rpt strip_tac >> pop_assum (mp_tac o BETA_RULE) >>
           POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `res` >>
           simp[exprSimDefsTheory.expr_exit_INL] >>
           rename1 `expr_exit (INR exc) r` >>
           qspec_then `Value` (qspec_then `INR exc`
             (fn th => simp[SIMP_RULE (srw_ss()) [] th]))
             exprSimDefsTheory.expr_exit_success_map >>
          gvs[exprSimDefsTheory.halt_exit_def]) >> simp[]) >>
   qx_genl_tac [`length_marks`,`length_res`,`length_mid`,`length_G`,`length_tn`,`length_state`] >>
   strip_tac >> RULE_ASSUM_TAC BETA_RULE >>
   `valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace)
       length_mid.storage_trace` by
     fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
   qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==> _`
     (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >>
   (impl_tac >- simp[]) >>
   simp[Abbr `length_post`,NoAsms] >> strip_tac >>
   rename1 `length_res = INL length_v` >>
   qpat_assum `length_res = INL length_v` SUBST_ALL_TAC >>
   disj1_tac >> qexists_tac `length_v` >> conj_tac >- REFL_TAC >>
   `length_mid with gas_obs := [] = length_mid` by
     (qpat_assum `length_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>

   `MAP FDOM mid.scopes = MAP FDOM start_mid.scopes /\
    ?i. start_v = IntV (&i) /\ i < dimword (:256) /\
        eval_operand start_op start_state = SOME (n2w i)` by
     (qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
        (qspec_then `[]` assume_tac) >> fs[] >>
      qpat_assum `expr_post _ _ _ _ _ start _ _ _ _ start_mid start_v start_op start_state`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env _ _`])
          (GEN_ALL slice_uint_read_post_mods)) >>
      disch_then (qspecl_then [`gas_explicit start_marks captured.vs_gas_readings`] mp_tac) >>
      `start_mid with gas_obs := [] = start_mid` by
        (qpat_assum `start_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >> simp[]) >>
   rename1 `start_v = IntV (&i)` >>
   qpat_assum `start_v = IntV (&i)` SUBST_ALL_TAC >>
   `MAP FDOM start_mid.scopes = MAP FDOM length_mid.scopes /\
    ?k. length_v = IntV (&k) /\ k < dimword (:256) /\
        eval_operand len_op length_state = SOME (n2w k)` by
     (qpat_assum `!tail. bind (eval_expr cx len) _ _ = _`
        (qspec_then `[]` assume_tac) >> fs[] >>
      qpat_assum `expr_post _ _ _ _ _ len _ _ _ _ length_mid length_v len_op length_state`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env _ _`])
          (GEN_ALL slice_uint_read_post_mods)) >>
      disch_then (qspecl_then [`gas_explicit length_marks start_state.vs_gas_readings`] mp_tac) >> simp[]) >>
   rename1 `length_v = IntV (&k)` >>
   qpat_assum `length_v = IntV (&k)` SUBST_ALL_TAC >>
   `!H. valid_horizon cx st0 H length_mid.storage_trace ==>
        valid_horizon cx st0 H start_mid.storage_trace` by
     (rpt strip_tac >>
      qpat_assum `!tail. bind (eval_expr cx len) _ _ = _`
        (qspec_then `[]`
          (mp_then (Pos (el 2)) mp_tac vyperStorageFootprintTheory.valid_horizon_frame)) >>
      simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
   `!H. valid_horizon cx st0 H start_mid.storage_trace ==>
        valid_horizon cx st0 H mid.storage_trace` by
     (rpt strip_tac >>
      qpat_assum `!tail. bind (eval_expr cx start) _ _ = _`
        (qspec_then `[]`
          (mp_then (Pos (el 2)) mp_tac vyperStorageFootprintTheory.valid_horizon_frame)) >>
      simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
   `valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace)
       start_mid.storage_trace /\
    valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace)
       mid.storage_trace` by
     (qpat_assum `!H. valid_horizon cx st0 H length_mid.storage_trace ==> valid_horizon cx st0 H start_mid.storage_trace` mp_tac >>
      qpat_assum `!H. valid_horizon cx st0 H start_mid.storage_trace ==> valid_horizon cx st0 H mid.storage_trace` mp_tac >>
      qpat_assum `valid_horizon cx st0 (storage_trace_horizon length_mid.storage_trace) length_mid.storage_trace` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
   qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==> _ /\ start_mid.gas_obs = [] /\ _`
     (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >>
   (impl_tac >- simp[]) >> simp[NoAsms] >> strip_tac >>
   `stmt_state_rel (storage_trace_horizon length_mid.storage_trace)
       ctx func cenv cx mid captured` by
     (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
        stmt_state_rel _ _ _ _ _ _ captured /\ _`
        (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >> simp[]) >>
   `sc.cs_next_var <= sd.cs_next_var /\ sd.cs_next_var <= se.cs_next_var /\
    sc.cs_next_id <= sd.cs_next_id /\ sd.cs_next_id <= se.cs_next_id` by
     fs[exprLoweringPropsTheory.ci_mono_def] >>
   `st1.cs_next_id < sc.cs_next_id /\ st1.cs_next_id < sd.cs_next_id` by
     (`sm.cs_next_id < sc.cs_next_id` by
        (qpat_assum `emit_void MSTORE _ sm = ((),sc)` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >>
         simp[emitHelperTheory.emit_void_def,compileEnvTheory.comp_bind_def,
           compileEnvTheory.comp_ignore_bind_def,compileEnvTheory.comp_return_def,
           compileEnvTheory.fresh_id_def,compileEnvTheory.emit_def] >>
         strip_tac >> gvs[]) >>
      `ci_mono st1 sm` by
        (qspecl_then [`32`,`st1`] mp_tac exprLoweringPropsTheory.ci_mono_compile_alloc_buffer >>
         simp[]) >>
      fs[exprLoweringPropsTheory.ci_mono_def] >> decide_tac) >>
   `!name off sz. local_region cenv mid.scopes captured name off sz ==>
      w2n src_ptr + 32 <= off \/ off + sz <= w2n src_ptr` by
     (qpat_assum `!name b len. local_region cenv mid.scopes captured name b len ==> _`
        mp_tac >> simp[NoAsms,loweringStateRelDefsTheory.regions_disjoint_def]) >>
   `mem_bytes_at (w2n src_ptr) (LENGTH source_bytes) length_state.vs_memory = source_bytes` by
     (irule (INST_TYPE [alpha |-> ``:256``] slice_fixed_payload_two_operands) >>
      qpat_assum `expr_post _ _ _ _ _ start mid sc sd captured start_mid _ start_op start_state`
        (irule_at Any) >>
      qpat_assum `expr_post _ _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state`
        (irule_at Any) >>
      qexists_tac `st1.cs_next_id` >> simp[] >> first_assum MATCH_ACCEPT_TAC) >>
   `wb_frame cenv mid start_mid sc captured start_state` by
     (qpat_assum `expr_post _ _ _ _ _ start mid sc sd captured start_mid _ start_op start_state`
        (ACCEPT_TAC o MATCH_MP exprSimWordArgsTheory.expr_post_frame)) >>
   `!name off sz. local_region cenv start_mid.scopes start_state name off sz <=>
      local_region cenv mid.scopes captured name off sz` by
     (rpt gen_tac >> drule_all stmtSimLogArgsTheory.log_frame_local_region >> simp[]) >>
   `!aid entry. FLOOKUP captured.vs_allocas aid = SOME entry ==>
      FLOOKUP start_state.vs_allocas aid = SOME entry` by
     (qpat_assum `wb_frame cenv mid start_mid sc captured start_state`
        (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
          REWRITE_RULE [loweringPostsTheory.wb_frame_def])) >>
   `ghost_kept_at lo cenv mid sc capture_G capture_tn captured length_G length_tn` by
     (irule wordArgsPtrTheory.ghost_kept_at_trans >>
      qexistsl_tac [`start_G`,`start_mid`,`start_state`,`sd`,`start_tn`] >>
      rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
   `ghost_kept cenv mid sc capture_G capture_tn captured length_G length_tn` by
     (qpat_assum `ghost_kept_at lo cenv mid sc capture_G capture_tn captured length_G length_tn`
        mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[bodyPtrDefsTheory.ghost_kept_def,bodyPtrDefsTheory.ghost_kept_at_def] >> metis_tac[]) >>
   `!j. w2n src_ptr <= j /\ j < w2n src_ptr + LENGTH source_bytes ==>
      j NOTIN length_tn.t_mem` by
     (`w2n src_ptr + LENGTH source_bytes <= w2n src_ptr + 32` by simp[] >>
      `!j. w2n src_ptr <= j /\ j < w2n src_ptr + LENGTH source_bytes ==>
         j NOTIN capture_tn.t_mem` by
        (gen_tac >> disch_tac >>
         qpat_assum `!i. w2n src_ptr <= i /\ i < w2n src_ptr + 32 ==> _` irule >>
         (conj_tac
          >- (irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
              qexists_tac `w2n src_ptr + LENGTH source_bytes` >> fs[]) >> fs[])) >>
      gen_tac >> disch_tac >>
      irule (INST_TYPE [alpha |-> ``:num # num``]
        bodyPtrPrecompileBuiltinsGhostTheory.ghost_kept_alloca_clean) >>
      qpat_assum `ghost_kept cenv mid sc capture_G capture_tn captured length_G length_tn`
        (irule_at Any) >>
      qpat_assum `FLOOKUP captured.vs_allocas st1.cs_next_id = SOME (w2n src_ptr,32)`
        (irule_at Any) >>
      qexistsl_tac [`LENGTH source_bytes`,`w2n src_ptr`] >>
      simp[] >> rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
   `not_fresh_at sd data_name` by
     (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sc` >> simp[]) >>
   `eval_operand (Var data_name) captured = SOME src_ptr` by
     simp[venomStateTheory.eval_operand_def] >>
   `eval_operand (Var data_name) length_state = SOME src_ptr` by
     (qpat_assum `expr_post _ _ _ _ _ start mid sc sd captured start_mid _ start_op start_state`
        (mp_then Any mp_tac slice_two_posts_operands) >>
      disch_then drule >>
      disch_then (qspecl_then [`Var data_name`,`src_ptr`] mp_tac) >> simp[]) >>
   `ptr_covers length_G length_tn data_name length_state 32` by
     (irule bodyPtrPrecompileBuiltinsGhostTheory.ghost_kept_ptr_covers >>
      goal_assum (drule_at (Pat `ghost_kept _ _ _ _ _ _ _ _`)) >>
      qexists_tac `src_ptr` >> simp[]) >>
   `(!x. start_op = Var x ==> not_fresh_at sd x) /\
    (!l. start_op <> Label l)` by
     (`is_word_type (expr_type start)` by simp[compileEnvTheory.is_word_type_def] >>
      qpat_assum `lower_value compile_expr cenv ty start sc = _`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env start mid`])
          (GEN_ALL bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape)) >>
      simp[]) >>
   `(!x. len_op = Var x ==> not_fresh_at se x) /\
    (!l. len_op <> Label l)` by
     (`is_word_type (expr_type len)` by simp[compileEnvTheory.is_word_type_def] >>
      qpat_assum `lower_value compile_expr cenv ty len sd = _`
        (mp_then Any (slice_use [`expr_body_pre_mods mods cenv cx env len start_mid`])
          (GEN_ALL bodyFullWordNotSourceTheory.expr_body_pre_mods_lower_value_word_shape)) >>
      simp[]) >>
   `op_prov start_G start_op = NONE /\ op_taint start_tn start_op = {} /\
    op_prov length_G len_op = NONE /\ op_taint length_tn len_op = {}` by
     (qpat_assum `ptr_val_ok _ _ _ start_op start_G start_tn start_state` mp_tac >>
      qpat_assum `ptr_val_ok _ _ _ len_op length_G length_tn length_state` mp_tac >>
      qpat_assum `expr_type start = BaseT (UintT 256)` mp_tac >>
      qpat_assum `expr_type len = BaseT (UintT 256)` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> ntac 2 strip_tac >>
      simp[bodyPtrDefsTheory.ptr_val_ok_def, loweringPostsTheory.post_value_type_word,
        compileEnvTheory.is_word_type_def]) >>
   `eval_operand start_op length_state = SOME (n2w i)` by
     (qpat_assum `expr_post _ _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state`
        (mp_then Any mp_tac exprSimSliceOrdinaryFrameTheory.slice_post_operands) >>
      disch_then (qspecl_then [`start_op`,`n2w i`] mp_tac) >> simp[]) >>
   `op_prov length_G start_op = NONE /\ op_taint length_tn start_op = {}` by
     (qpat_assum `ghost_kept_at lo cenv start_mid sd start_G start_tn start_state length_G length_tn`
        (mp_tac o CONJUNCT1 o REWRITE_RULE [bodyPtrDefsTheory.ghost_kept_at_def]) >>
      qpat_assum `!x. start_op = Var x ==> not_fresh_at sd x` mp_tac >>
      qpat_assum `op_prov start_G start_op = NONE` mp_tac >>
      qpat_assum `op_taint start_tn start_op = {}` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `start_op` >>
      simp[ptrDisciplineTheory.op_prov_def,ptrDisciplineTheory.op_taint_def] >> metis_tac[]) >>
   `not_fresh_at se data_name` by
     (irule freshWritesTheory.not_fresh_at_mono >> qexists_tac `sd` >> simp[]) >>
   `!x. start_op = Var x ==> not_fresh_at se x` by
     (rpt strip_tac >> irule freshWritesTheory.not_fresh_at_mono >>
      qexists_tac `sd` >> simp[]) >>
   `!x. x = data_name \/ Var x = start_op \/ Var x = len_op ==>
      not_fresh_at se x` by
     (qpat_assum `not_fresh_at se data_name` mp_tac >>
      qpat_assum `!x. start_op = Var x ==> not_fresh_at se x` mp_tac >>
      qpat_assum `!x. len_op = Var x ==> not_fresh_at se x` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
   `ptr_covers length_G length_tn data_name length_state (LENGTH source_bytes)` by
     (irule reasonCopySourcePtrTheory.ptr_covers_mono >> qexists_tac `32` >> simp[]) >>
   `lookup_var data_name length_state = SOME src_ptr` by
     (qpat_assum `eval_operand (Var data_name) length_state = SOME src_ptr`
        (ACCEPT_TAC o REWRITE_RULE [venomStateTheory.eval_operand_def])) >>
   `w2n src_ptr + LENGTH source_bytes < dimword (:256)` by
     (irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `w2n src_ptr + 32` >> simp[]) >>
   `w2n src_ptr + LENGTH source_bytes <= length_state.vs_alloca_next` by
     (qpat_assum `w2n src_ptr + 32 <= captured.vs_alloca_next` mp_tac >>
      qpat_assum `captured.vs_alloca_next <= start_state.vs_alloca_next` mp_tac >>
      qpat_assum `start_state.vs_alloca_next <= length_state.vs_alloca_next` mp_tac >>
      qpat_assum `LENGTH source_bytes = m` mp_tac >>
      qpat_assum `m <= 32` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
   `LENGTH source_bytes <= bytelike_type_bound (expr_type src)` by
     simp[vyperTypeSystemTheory.bytelike_type_bound_def] >>
   `(i+k <= LENGTH source_bytes ==> k <= n)` by
     (drule slice_capacity_alternatives >> strip_tac
      >- (qpat_assum `!tail. bind (eval_expr cx len) _ _ = _`
            (qspec_then `[]` mp_tac) >>
          qpat_assum `len = Literal _ (IntL _)` mp_tac >>
          qpat_assum `_ <= &n` mp_tac >>
          POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
          gvs[vyperInterpreterTheory.evaluate_def,
            vyperStateTheory.bind_def,vyperStateTheory.return_def,
            vyperStateTheory.lift_sum_def,vyperStateTheory.read_result_def,
            vyperValueOperationTheory.evaluate_literal_def] >> intLib.ARITH_TAC) >>
      qpat_assum `LENGTH source_bytes <= bytelike_type_bound (expr_type src)` mp_tac >>
      qpat_assum `bytelike_type_bound (expr_type src) <= n` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
   qabbrev_tac `slice_result = BytesV (TAKE k (DROP i source_bytes))` >>
   `evaluate_slice (BytesV source_bytes) (IntV (&i)) (IntV (&k)) n =
      if i+k <= LENGTH source_bytes then INL slice_result
      else INR (RuntimeError "evaluate_slice range")` by
     (simp[slice_bytes_nat,Abbr `slice_result`] >>
      Cases_on `i+k <= LENGTH source_bytes` >> fs[]) >>
   `32+n <= type_memory_bytes cenv a` by
     (qpat_assum `a = BaseT _` mp_tac >>
      qspec_then `n` mp_tac valueTypingMemoryPropsTheory.word_size_capacity >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      fs[compileEnvTheory.type_memory_bytes_def,vfmConstantsTheory.word_size_def]) >>
   `type_memory_bytes cenv a < dimword (:256)` by
     (qpat_assum `expr_body_pre_mods mods cenv cx env (Builtin a (Slice n) _) es` mp_tac >>
      qpat_assum `a = BaseT _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      gvs[expr_body_pre_mods_def,allocLimitsTheory.alloc_limits_expr_def,
         allocLimitsTheory.type_alloc_ok_def,compileEnvTheory.is_word_type_def] >>
      simp[wordsTheory.dimword_def] >> decide_tac) >>
   `?out. compile_slice_data (Lit (n2w m)) (Var data_name) start_op len_op
       (type_memory_bytes cenv a) se = (out,sb) /\
     vv = LocatedValue a (mk_ptr out LocMemory)` by
     (qpat_assum `as_ptr_val a LocMemory _ = (vv,sb)` mp_tac >>
      qpat_assum `buf.buf_operand = Var data_name` mp_tac >>
      qpat_assum `expr_type src = BaseT (BytesT (Fixed m))` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      Cases_on `compile_slice_data (Lit (n2w m)) (Var data_name) start_op len_op
        (type_memory_bytes cenv a) se` >>
      gvs[as_ptr_val_def,exprLoweringTheory.fixed_bytes_size_def]) >>
   `!H. valid_horizon cx st0 H length_mid.storage_trace ==>
     stmt_state_rel H ctx func cenv cx length_mid length_state /\
     storage_well_formed_on cx length_mid (FST H) /\
     ghost_inv_at (DF H) lo d cenv cx length_mid length_G length_tn length_state` by
     (rpt strip_tac >>
      qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
        _ H (INL _) length_mid length_G length_tn length_state /\ _`
        (qspec_then `H` mp_tac) >>
      qpat_assum `valid_horizon cx st0 H length_mid.storage_trace` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >>
      simp[loweringPostsTheory.expr_post_def] >> metis_tac[]) >>
   `(!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
       not_fresh_at se x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
       not_fresh_at se x)` by
     (qpat_assum `!x sz. cenv.ce_return_buf = _ ==> not_fresh_at sd x` mp_tac >>
      qpat_assum `!x sz. cenv.ce_return_pc = _ ==> not_fresh_at sd x` mp_tac >>
      qpat_assum `sd.cs_next_var <= se.cs_next_var` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
   `stmt_state_rel (storage_trace_horizon length_mid.storage_trace)
      ctx func cenv cx length_mid length_state` by
     (qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
          stmt_state_rel H ctx func cenv cx length_mid length_state /\ _`
        (qspec_then `storage_trace_horizon length_mid.storage_trace` mp_tac) >> simp[]) >>
   `ctx_has_dalloca ctx ==> allocas_below_fmp length_state /\
      length_state.vs_alloca_next + pending_alloca_size func length_state <=
        w2n length_state.vs_initial_fmp` by
     slice_stmt_state_room `stmt_state_rel _ ctx func cenv cx length_mid length_state` >>
   qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ tail_source _ _ _` >>
   `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 tail_source (length_mid,length_state,length_G,length_tn)
      (\H res ee HG tm t.
        res = INL (Value slice_result) /\
        vv_post H ctx func cenv cx (Builtin a (Slice n) [src;start;len])
          length_mid se sb length_state ee (Value slice_result)
          (LocatedValue a (mk_ptr out LocMemory)) t /\
        vv_store_bound cx a a ee (Value slice_result)
          (LocatedValue a (mk_ptr out LocMemory)) t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ ghost_sites_placed ctx HG t /\
        length_state.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee HG tm t /\
        ptr_vv_ok cx a (Value slice_result) (LocatedValue a (mk_ptr out LocMemory)) ee HG tm t /\
        ptr_buf_ok cenv (Builtin a (Slice n) [src;start;len]) out HG t /\
        ghost_kept_at lo cenv length_mid se length_G length_tn length_state HG tm /\
        ctor_immutable_kept lo [] cenv cx length_state length_tn t tm)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))` by
     (qpat_assum `a = BaseT _` SUBST_ALL_TAC >>
      asm "tail_run" irule >>
      `contract_inv cenv.ce_modules exps ctx cenv cx` by
       (qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
          ACCEPT_TAC (REWRITE_RULE [GSYM
            (MATCH_MP bodyInvCodePropsTheory.contract_inv_cenv_modules inv)] inv))) >>
      qpat_assum `compile_slice_data (Lit (n2w m)) (Var data_name) _ _ _ se = (out,sb)`
        (irule_at Any) >>
      qexistsl_tac [`src_ptr`,`n`,`k`,`i`,`source_bytes`,`[src;start;len]`] >>
      simp[MEM,venomStateTheory.eval_operand_def,
        ptrDisciplineTheory.op_prov_def,ptrDisciplineTheory.op_taint_def,
        Abbr `tail_source`,vyperStateTheory.get_accounts_def,vyperStateTheory.bind_def,
        vyperStateTheory.lift_sum_def,vyperStateTheory.return_def,
        vyperStateTheory.raise_def,vyperContextTheory.evaluate_builtin_def,
        Abbr `slice_result`] >>
      Cases_on `i+k <= LENGTH source_bytes` >>
      simp[slice_bytes_nat,vyperStateTheory.return_def,vyperStateTheory.raise_def] >>
      rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
   qunabbrev_tac `tail_source` >>
   irule gas_outcome_full_mods_post_source >>
   qpat_assum `gas_outcome_full_mods F _ _ _ _ _
     (length_mid,length_state,length_G,length_tn) _ _` (irule_at Any) >>
   reverse conj_tac >- simp[] >>
   qx_genl_tac [`H`,`res`,`ee`,`HG`,`tm`,`target`] >> strip_tac >>
   RULE_ASSUM_TAC BETA_RULE >>
   qpat_x_assum `res = INL _ /\ _` strip_assume_tac >>
   qpat_assum `res = INL _` SUBST_ALL_TAC >>
   `ee with gas_obs := [] = ee` by
     (qpat_assum `ee.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
   `length_mid with gas_obs := [] = length_mid` by
     (qpat_assum `length_mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
   `ee = length_mid` by
     (qpat_assum `!tail. bind get_accounts _ _ = _` (qspec_then `[]` mp_tac) >>
      qpat_assum `evaluate_slice (BytesV source_bytes) (IntV (&i)) (IntV (&k)) n = _` mp_tac >>
      qpat_assum `ee with gas_obs := [] = ee` mp_tac >>
      qpat_assum `length_mid with gas_obs := [] = length_mid` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
      Cases_on `i+k <= LENGTH source_bytes` >>
      fs[vyperStateTheory.get_accounts_def,vyperStateTheory.bind_def,
         vyperStateTheory.lift_sum_def,vyperStateTheory.return_def,
         vyperStateTheory.raise_def,vyperContextTheory.evaluate_builtin_def] >>
      qpat_assum `evaluate_slice (BytesV source_bytes) (IntV (&i)) (IntV (&k)) n = _`
        (fn eq => full_simp_tac (srw_ss())
          [eq,vyperStateTheory.return_def,vyperStateTheory.raise_def]) >>
      qpat_assum `length_mid with gas_obs := _ = ee with gas_obs := []`
        (mp_tac o Q.AP_TERM `\st:evaluation_state. st with gas_obs := []`) >> simp[]) >>
   qpat_assum `ee = length_mid` SUBST_ALL_TAC >>
   `valid_horizon cx st0 H start_mid.storage_trace` by
     (qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
        valid_horizon _ _ H start_mid.storage_trace` irule >> simp[]) >>
   `valid_horizon cx st0 H mid.storage_trace` by
     (qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==>
        valid_horizon _ _ H mid.storage_trace` irule >> simp[]) >>
   qpat_assum `!H. valid_horizon _ _ H start_mid.storage_trace ==>
     (?v. INL _ = INL v /\ expr_post H _ _ _ _ start _ _ _ _ _ _ _ _ /\ _) /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >>
   simp[NoAsms] >> strip_tac >>
   qpat_assum `!H. valid_horizon _ _ H length_mid.storage_trace ==>
     (?v. INL _ = INL v /\ expr_post H _ _ _ _ len _ _ _ _ _ _ _ _ /\ _) /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >>
   simp[NoAsms] >> strip_tac >>
   qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
     stmt_state_rel H _ _ _ _ mid captured /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
   `sc.cs_next_var <= sd.cs_next_var /\ sd.cs_next_var <= se.cs_next_var /\
    sc.cs_next_id <= sd.cs_next_id /\ sd.cs_next_id <= se.cs_next_id` by
     (qpat_assum `ci_mono sc sd` mp_tac >>
      qpat_assum `ci_mono sd se` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[exprLoweringPropsTheory.ci_mono_def]) >>
   `vv_post H ctx func cenv cx (Builtin a (Slice n) [src;start;len])
      mid sc sb captured length_mid (Value slice_result)
      (LocatedValue a (mk_ptr out LocMemory)) target` by
     (irule exprSimSliceOrdinaryContinueTheory.slice_two_operand_post_rebase >>
      qpat_assum `vv_post H _ _ _ _ _ length_mid se sb length_state length_mid _ _ target`
        (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ len start_mid sd se start_state length_mid _ len_op length_state`
        (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ start mid sc sd capture_state start_mid _ start_op start_state`
        (irule_at Any) >>
      simp[NoAsms,loweringPostsTheory.expr_has_effect_thm] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
   `valid_horizon cx st0 H es.storage_trace` by
     (qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
        (qspec_then `[]`
          (mp_then (Pos (el 2)) mp_tac vyperStorageFootprintTheory.valid_horizon_frame)) >>
      simp[exprSimSliceOrdinaryContinueTheory.slice_read_frame]) >>
   qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
   qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==>
     expr_post H _ _ _ _ src es sa st1 s0 mid (BytesV source_bytes) src_op t /\ _`
     (qspec_then `H` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
   `sa.cs_next_id <= st1.cs_next_id` by
     (qpat_assum `ci_mono sa st1` mp_tac >>
      simp[NoAsms,exprLoweringPropsTheory.ci_mono_def]) >>
   `MAP FDOM es.scopes = MAP FDOM mid.scopes` by
     (qpat_assum `!tail. bind (eval_expr cx src) _ _ = _`
        (qspec_then `[]` mp_tac) >>
      POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
      drule (SRULE [SF ETA_ss]
        exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom) >> simp[]) >>
   `!name off sz. local_region cenv mid.scopes t name off sz ==>
      mem_bytes_at off sz captured.vs_memory = mem_bytes_at off sz t.vs_memory` by
     (qpat_assum `!name b sz. local_region cenv mid.scopes t name b sz ==> _ /\ _`
        mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
   `!aid off sz. FLOOKUP t.vs_allocas aid = SOME (off,sz) /\
      aid < st1.cs_next_id ==>
      mem_bytes_at off sz captured.vs_memory = mem_bytes_at off sz t.vs_memory` by
     (rpt gen_tac >> strip_tac >>
      qpat_assum `!off sz. regions_disjoint (w2n src_ptr) 32 off sz ==> _` irule >>
      qpat_assum `!aid b len. aid < st1.cs_next_id /\ _ ==> _`
        (qspecl_then [`aid`,`off`,`sz`] mp_tac) >> simp[]) >>
   `wb_frame cenv mid mid st1 t captured` by
     (simp[NoAsms,loweringPostsTheory.wb_frame_def] >> rpt conj_tac
      >- first_assum MATCH_ACCEPT_TAC
      >- first_assum MATCH_ACCEPT_TAC
      >- (rpt strip_tac >>
          qpat_assum `!aid off sz. FLOOKUP t.vs_allocas aid = _ /\ _ ==> _` irule >>
          qexists_tac `aid` >> simp[]) >>
      irule exprSimPropsTheory.locals_kept_regions >> first_assum MATCH_ACCEPT_TAC) >>
   `!off sz. regions_disjoint off sz (w2n src_ptr) 32 ==>
      mem_bytes_at off sz captured.vs_memory = mem_bytes_at off sz t.vs_memory` by
     (rpt strip_tac >>
      qpat_assum `!off sz. regions_disjoint (w2n src_ptr) 32 off sz ==> _` irule >>
      fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
   `st1.cs_next_id <= sc.cs_next_id` by
     (qpat_assum `ci_mono st1 sc` mp_tac >> simp[NoAsms,exprLoweringPropsTheory.ci_mono_def]) >>
   `pure_frame cenv func mid st1 t captured` by
     (qspecl_then [`cenv`,`func`,`mid`,`st1`,`t`,`captured`,
        `st1.cs_next_id`,`[Lit 32w]`,
        `[STRING #"%" (toString st1.cs_next_var)]`,`w2n src_ptr`,`32`]
        match_mp_tac exprSimPropsTheory.pure_frame_fresh_alloca >>
      simp[NoAsms] >> rpt conj_tac >> first_assum MATCH_ACCEPT_TAC) >>
   `vv_post H ctx func cenv cx (Builtin a (Slice n) [src;start;len])
      es sa sb s0 length_mid (Value slice_result)
      (LocatedValue a (mk_ptr out LocMemory)) target` by
     (irule exprSimSliceOrdinaryEntryTheory.slice_source_capture_post_rebase >>
      qpat_assum `vv_post H _ _ _ _ _ mid sc sb captured length_mid _ _ target`
        (irule_at Any) >>
      qpat_assum `expr_post H _ _ _ _ src es sa st1 s0 mid _ src_op t`
        (irule_at Any) >>
      simp[loweringPostsTheory.expr_has_effect_thm]) >>
   `!aid off sz. FLOOKUP t.vs_allocas aid = SOME (off,sz) ==>
      off+sz <= t.vs_alloca_next` by
     (qpat_assum `expr_post H _ _ _ _ src es sa st1 s0 mid _ src_op t`
        (mp_tac o MATCH_MP (cj 2 (iffLR venomMemDefsTheory.alloca_inv_def)) o
         MATCH_MP (cj 2 stmt_state_rel_local_ptrs_alloca) o
         MATCH_MP exprSimWordArgsTheory.expr_post_state) >>
      simp[venomMemDefsTheory.alloca_next_valid_def]) >>
   `ghost_kept_at lo cenv mid st1 G1 tn1 t capture_G capture_tn` by
     (qpat_assum `!x. not_fresh_at st1 x ==> FLOOKUP capture_G x = _ /\ _` mp_tac >>
      qpat_assum `!j. j < t.vs_alloca_next /\ j IN capture_tn.t_mem ==> _` mp_tac >>
      qpat_assum `!name b sz. local_region cenv mid.scopes t name b sz ==> _ /\ _` mp_tac >>
      qpat_assum `!j. j < lo /\ j IN capture_tn.t_mem ==> _` mp_tac >>
      qpat_assum `!aid off sz. FLOOKUP t.vs_allocas aid = SOME (off,sz) ==> _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[bodyPtrDefsTheory.ghost_kept_at_def] >>
      rpt strip_tac >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
   `wb_frame cenv es mid sa s0 t` by
     (qpat_assum `expr_post H _ _ _ _ src es sa st1 s0 mid _ src_op t`
        (ACCEPT_TAC o MATCH_MP exprSimWordArgsTheory.expr_post_frame)) >>
   `wb_frame cenv es mid sa s0 captured` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`sa`,`mid`,`mid`,`st1`,`t`,`captured`] mp_tac)
          exprSimWordArgsTheory.wb_frame_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 capture_G capture_tn` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`G1`,`tn1`,
          `mid`,`st1`,`capture_G`,`capture_tn`,`t`,`mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `sa.cs_next_id <= sc.cs_next_id` by
     (irule arithmeticTheory.LESS_EQ_TRANS >> qexists_tac `st1.cs_next_id` >>
      conj_tac >> first_assum ACCEPT_TAC) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 start_G start_tn` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`capture_G`,`capture_tn`,
          `mid`,`sc`,`start_G`,`start_tn`,`captured`,`mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `wb_frame cenv mid start_mid sc captured start_state` by
     (qpat_assum `expr_post H _ _ _ _ start _ _ _ _ _ _ _ _`
        (mp_then Any ACCEPT_TAC exprSimWordArgsTheory.expr_post_frame)) >>
   `wb_frame cenv start_mid length_mid sd start_state length_state` by
     (qpat_assum `expr_post H _ _ _ _ len _ _ _ _ _ _ _ _`
        (mp_then Any ACCEPT_TAC exprSimWordArgsTheory.expr_post_frame)) >>
   `wb_frame cenv es start_mid sa s0 start_state` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`sa`,`mid`,`start_mid`,`sc`,
          `captured`,`start_state`] mp_tac)
          exprSimWordArgsTheory.wb_frame_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `sa.cs_next_var <= sd.cs_next_var /\ sa.cs_next_id <= sd.cs_next_id /\
    sa.cs_next_var <= se.cs_next_var /\ sa.cs_next_id <= se.cs_next_id` by
     (qpat_assum `sa.cs_next_var <= sc.cs_next_var` mp_tac >>
      qpat_assum `sa.cs_next_id <= sc.cs_next_id` mp_tac >>
      qpat_assum `sc.cs_next_var <= sd.cs_next_var` mp_tac >>
      qpat_assum `sc.cs_next_id <= sd.cs_next_id` mp_tac >>
      qpat_assum `sd.cs_next_var <= se.cs_next_var` mp_tac >>
      qpat_assum `sd.cs_next_id <= se.cs_next_id` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
   `wb_frame cenv es length_mid sa s0 length_state` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`sa`,`start_mid`,`length_mid`,`sd`,
          `start_state`,`length_state`] mp_tac)
          exprSimWordArgsTheory.wb_frame_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 length_G length_tn` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`start_G`,`start_tn`,
          `start_mid`,`sd`,`length_G`,`length_tn`,`start_state`,`start_mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `ghost_kept_at lo cenv es sa G0 tn0 s0 HG tm` by
     (qpat_assum `stmt_state_rel H ctx func cenv cx es s0`
        (mp_then Any (qspecl_then [`lo`,`sa`,`G0`,`tn0`,`length_G`,`length_tn`,
          `length_mid`,`se`,`HG`,`tm`,`length_state`,`length_mid`] mp_tac)
          wordArgsPtrTheory.ghost_kept_at_wb_trans) >>
      (impl_tac >- simp[]) >> disch_then ACCEPT_TAC) >>
   `s0.vs_alloca_next <= target.vs_alloca_next` by
     (qpat_assum `s0.vs_alloca_next <= captured.vs_alloca_next` mp_tac >>
      qpat_assum `captured.vs_alloca_next <= start_state.vs_alloca_next` mp_tac >>
      qpat_assum `start_state.vs_alloca_next <= length_state.vs_alloca_next` mp_tac >>
      qpat_assum `length_state.vs_alloca_next <= target.vs_alloca_next` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
   `ctx_has_dalloca ctx ==> allocas_below_fmp target` by
     qpat_assum `vv_post H ctx func cenv cx _ es sa sb s0 length_mid _ _ target`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o
        CONJUNCT1 o REWRITE_RULE[loweringPostsTheory.vv_post_def]) >>
   qpat_assum `vv_post H ctx func cenv cx _ es sa sb s0 length_mid _ _ target`
     (assume_tac o REWRITE_RULE[contextTheory.mk_ptr_def]) >>
   qpat_assum `vv_store_bound cx _ _ length_mid _ _ target`
     (assume_tac o REWRITE_RULE[contextTheory.mk_ptr_def]) >>
   qpat_assum `ptr_vv_ok cx _ _ _ length_mid HG tm target`
     (assume_tac o REWRITE_RULE[contextTheory.mk_ptr_def]) >>
   simp[vyperASTTheory.expr_type_def,exprLoweringTheory.lowered_value_type_def,
     contextTheory.mk_ptr_def,contextTheory.vv_location_def] >>
   qpat_assum `vv_post H ctx func cenv cx _ es sa sb s0 length_mid _ _ target` mp_tac >>
   qpat_assum `vv_store_bound cx _ _ length_mid _ _ target` mp_tac >>
   qpat_assum `ptr_vv_ok cx _ _ _ length_mid HG tm target` mp_tac >>
   qpat_assum `ptr_buf_ok cenv _ out HG target` mp_tac >>
   `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin a (Slice n) [src;start;len]))
      cenv cx s0 tn0 target tm` by
     (MATCH_MP_TAC (Q.INST [`capture` |-> `captured`,
         `t` |-> `t`,`tn1` |-> `tn1`,`capture_tn` |-> `capture_tn`,
         `start_state` |-> `start_state`,`start_tn` |-> `start_tn`,
         `length_state` |-> `length_state`,`length_tn` |-> `length_tn`] slice_kept_chain) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
   qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin a (Slice n) [src;start;len]))
      cenv cx s0 tn0 target tm` mp_tac >>
   qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp target` mp_tac >>
   qpat_assum `ghost_sites_placed ctx HG target` mp_tac >>
   qpat_assum `a = BaseT _` mp_tac >>
   POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
   gvs[contextTheory.mk_ptr_def,compileEnvTheory.is_bytestring_type_def]))
QED

Finalise slice_builtin_none_vv_full_from_runs

Theorem slice_builtin_none_vv_full:
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty a n args es.
    (builtin_args_length_ok (Slice n) (LENGTH args) ==>
       case code_slice_source (Slice n) args of
         NONE => body_exprs_full_ok_mods mods exps cx args
       | SOME (code_ty,addr) =>
           body_exprs_full_ok_mods mods exps cx (TL args) /\
           (!s tail_vs t.
              eval_exprs cx (TL args) s = (INL tail_vs,t) ==>
              body_exprs_full_ok_mods mods exps cx [addr])) /\
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin a (Slice n) args) es /\
    code_slice_source (Slice n) args = NONE ==>
    expr_vv_sim_full F (DF, lo, d, ctx, shadow_ctx, PG, func, shadow_func)
      cenv cx ty (Builtin a (Slice n) args) es
Proof
  mp_tac slice_builtin_none_vv_full_from_runs >>
  (impl_tac >-
    (conj_tac
     >- (rpt gen_tac >> MATCH_ACCEPT_TAC slice_dynamic_capture_full_run) >>
     conj_tac
     >- (rpt gen_tac >> MATCH_ACCEPT_TAC slice_fixed_capture_full_run) >>
     rpt gen_tac >> MATCH_ACCEPT_TAC slice_memory_tail_full_mods)) >>
  disch_then ACCEPT_TAC
QED
