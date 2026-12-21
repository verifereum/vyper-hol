(* MethodId child composition, conditional on the joint suffix boundary. *)
Theory bodyFullBuiltinEnvMethodIdRuntime
Ancestors exprSimDefs[qualified,ignore_grammar]
  bodyFullPreds bodySimFull bodyFullExprGeneric exprSimHash exprSimSource
  exprSimHypsDefs gasOutcomeFull gasOutcomeFullCompose gasExemptCert gasShadowCompileStmtHelpers
  gasShadowState gasShadow exprLowering exprLoweringProps exprSimWordArgs
  exprSimMemoryStack vyperTyping vyperTypeSystem builtinHashing
  vyperContext builtinSimple bodyFullGhostFrame vyperStorageTrace vyperStorageFootprint compileEnv
  loweringPosts bodyPtrDefs venomState fragGasSeqPtr vyperAST list exprSimHyps
  bodyFullHashKeccakFixed[qualified,ignore_grammar]
  contextRawReachable[qualified,ignore_grammar] ptrDiscipline[qualified,ignore_grammar]
  unitTransformDefs[qualified,ignore_grammar]
  bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified]
  gasOutcomeFullMods[qualified] gasOutcomeFullBindMods gasOutcomeFullMapMods[qualified] bodyFullPostsMods[qualified] bodyLiteralWordOperandPre[qualified] exprBodyPreProps[qualified] bodyFullBopOperandEntry[qualified] gasExemptCertMods bodyFullWordNotSource[qualified] forArrayIteratorSource[qualified]
  bodyGhostSiteFragment loweringShapeDefs ctorCallFreeRules ctorCallFreeMemory stateRelProj fragExec ptrSafeRun
Libs pairLib

Theorem method_id_runtime_joint_outcome_from_suffix:
  (!DF lo d explicit ctx func PG tops cenv cx env ann e es sa sm sb s0 st0 mid v x s G0 tn0 G tn fixed op.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    expr_body_pre_mods mods cenv cx env (Builtin ann MethodId [e]) es /\
    ann = BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4)) /\
    lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    compile_method_id_runtime (expr_type e) x fixed sm = (op,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    local_ptrs_reserved cenv sa /\
    (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    return_buf_frame d cenv sa s0 /\
    storage_trace_domain cx st0 mid.storage_trace /\
    (?xs. !tail.
      bind (eval_expr cx e) (read_result cx) (es with gas_obs := xs ++ tail) =
        (INL v, mid with gas_obs := tail)) /\
    mid.gas_obs = [] /\ ~s.vs_halted /\
    s.vs_current_bb = sm.cs_current_bb /\
    s.vs_inst_idx = LENGTH sm.cs_current_insts /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      expr_post H ctx func cenv cx e es sa sm s0 mid v x s /\
      expr_store_bound cx (expr_type e) v x s /\
      alloca_history func s /\ s0.vs_alloca_next <= s.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx mid G tn s /\
      ptr_val_ok cx (post_value_type cenv e) v x G tn s /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e x G s) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn)
    ==>
    ?r z G' tn'.
      builtin_result cx mid.accounts ann MethodId [expr_type e] [v] = INL r /\
      ~z.vs_halted /\
      z.vs_current_bb = sb.cs_current_bb /\
      z.vs_inst_idx = LENGTH sb.cs_current_insts /\
      alloca_history func z /\ s.vs_alloca_next <= z.vs_alloca_next /\
      local_ptrs_reserved cenv sb /\ return_buf_frame d cenv sb z /\
      (!H. valid_horizon cx st0 H mid.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
          (s,G,tn) [] (OK z,G',tn') /\
        expr_post H ctx func cenv cx (Builtin ann MethodId [e]) es sa sb s0 mid r op z /\
        expr_store_bound cx (expr_type (Builtin ann MethodId [e])) r op z /\
        vv_post H ctx func cenv cx (Builtin ann MethodId [e]) es sa sb s0 mid (Value r) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) z /\
        vv_store_bound cx (expr_type (Builtin ann MethodId [e])) (lowered_value_type cenv (Builtin ann MethodId [e]))
          mid (Value r) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) z /\
        s0.vs_alloca_next <= z.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx mid G' tn' z /\
        ptr_val_ok cx (post_value_type cenv (Builtin ann MethodId [e])) r op G' tn' z /\
        ptr_vv_ok cx (post_value_type cenv (Builtin ann MethodId [e])) (Value r) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) mid G' tn' z /\
        (~fixed ==> ptr_buf_ok cenv (Builtin ann MethodId [e]) op G' z) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
        ctor_immutable_kept lo [] cenv cx s tn z tn'))
  ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ann e es
    st0 sa sm sb shadow_sa ss shadow_sb x op fixed s0 G0 tn0.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin ann MethodId [e]) es /\
    method_id_literal e = NONE /\
    ann = BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4)) /\
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx (expr_type e) e es /\
    lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    lower_value compile_expr (gas_shadow_env T cenv) (expr_type e) (gas_shadow_expr e) shadow_sa = (x,ss) /\
    compile_method_id_runtime (expr_type e) x fixed sm = (op,sb) /\
    compile_method_id_runtime (expr_type e) x fixed ss = (op,shadow_sb) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    (!fn inst z. frag_reachable ctx func s0 fn inst z ==> dalloca_fmp_headroom inst z) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\ ghost_sites_placed ctx G0 s0 /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es /\
    return_buf_frame d cenv sa s0 /\ alloca_history func s0 /\
    (!H. valid_horizon cx st0 H es.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es s0 /\
      storage_well_formed_on cx es (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es G0 tn0 s0) /\
    ~s0.vs_halted /\ s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (bind (eval_expr cx (Builtin ann MethodId [e])) (read_result cx)) (es,s0,G0,tn0)
      (\H res ee G tn t. ?v. res = INL v /\
        expr_post H ctx func cenv cx (Builtin ann MethodId [e]) es sa sb s0 ee v op t /\
        expr_store_bound cx (expr_type (Builtin ann MethodId [e])) v op t /\
        t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
        alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
        ghost_sites_placed ctx G t /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t /\
        ptr_val_ok cx (post_value_type cenv (Builtin ann MethodId [e])) v op G tn t /\
        (~is_word_type (post_value_type cenv (Builtin ann MethodId [e])) ==> ptr_buf_ok cenv (Builtin ann MethodId [e]) op G t) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G tn /\
        vv_post H ctx func cenv cx (Builtin ann MethodId [e]) es sa sb s0 ee (Value v) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) t /\
        vv_store_bound cx (expr_type (Builtin ann MethodId [e])) (lowered_value_type cenv (Builtin ann MethodId [e])) ee (Value v) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) t /\
        ptr_vv_ok cx (post_value_type cenv (Builtin ann MethodId [e])) (Value v) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) ee G tn t /\
        (~fixed ==> ptr_buf_ok cenv (Builtin ann MethodId [e]) op G t) /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin ann MethodId [e]))
          cenv cx s0 tn0 t tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))
Proof
  disch_then (mk_asm "suffix") >> rpt gen_tac >> strip_tac >>
  simp_tac std_ss [LET_THM] >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _`
       (mp_then Any irule bodyFullWordNotSourceTheory.expr_body_pre_mods_builtin_arg) >>
     simp[] >> drule exprBodyPrePropsTheory.expr_body_pre_mods_inv >> simp[]) >>
  `post_value_type cenv e = expr_type e` by
    (`is_bytes_or_string_type (expr_type e)` by
       (qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ _ _) _`
          (mp_then Any mp_tac exprBodyPrePropsTheory.expr_body_pre_mods_well_typed) >>
        simp[cj 9 well_typed_expr_def] >> strip_tac >>
        fs[well_typed_builtin_app_def]) >>
     drule forArrayIteratorSourceTheory.linked_post_value_type_widens >> strip_tac >>
     Cases_on `expr_type e` >> gvs[is_bytes_or_string_type_def] >>
     rename1 `expr_type e = BaseT bt` >> Cases_on `bt` >>
     gvs[is_bytes_or_string_type_def, is_bytestring_type_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def] >>
     Cases_on `post_value_type cenv e` >>
     gvs[type_widens_to_def, arg_type_fits_def] >>
     rename1 `BaseT physical` >> Cases_on `physical` >>
     gvs[arg_type_fits_def] >>
     rename1 `BytesT physical_bytes` >> Cases_on `physical_bytes` >>
     gvs[arg_type_fits_def]) >>
  `cs_appends (compile_method_id_runtime (expr_type e) x fixed)` by
    simp[cj 5 hash_suffix_appends] >>
  drule_all hash_unary_suffix_cut >> strip_tac >>
  `gas_shadow_state sm ss` by
    (`x = x /\ gas_shadow_state sm ss` suffices_by simp[] >>
     irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = (x,sm)` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _`
       (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  `fn_has_code shadow_sa ss shadow_func` by
    (`cs_extends shadow_sa ss` by
       (qpat_assum `lower_value _ _ _ _ shadow_sa = (x,ss)`
          (mp_tac o MATCH_MP (cj 2 compile_expr_grows)) >> simp[]) >>
     `cs_extends ss shadow_sb` by
       (qpat_assum `cs_appends (compile_method_id_runtime _ _ _)`
          (qspecl_then [`ss`, `op`, `shadow_sb`] mp_tac o
           REWRITE_RULE [fragExecTheory.cs_appends_def]) >> simp[]) >>
     drule_all fragExecTheory.fn_has_code_split >> simp[]) >>
  qpat_x_assum `expr_sim_full F _ _ _ _ e es`
    (mp_tac o REWRITE_RULE [expr_sim_full_def]) >>
  disch_then (qspecl_then [`st0`, `sa`, `sm`, `shadow_sa`, `ss`, `x`,
    `s0`, `G0`, `tn0`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]])) >>
  strip_tac >> suspend "bind_composition"
QED

Resume method_id_runtime_joint_outcome_from_suffix[bind_composition]:
  `bind (eval_expr cx (Builtin ann MethodId [e])) (read_result cx) =
    bind (bind (eval_expr cx e) (read_result cx))
      (\v mid. (builtin_result cx mid.accounts ann MethodId [expr_type e] [v],mid))` by
    (mp_tac (Q.INST [`bi` |-> `MethodId`, `ann` |-> `ann`, `e` |-> `e`, `cx` |-> `cx`]
       exprSimUnopComposePropsTheory.eval_expr_unop_action_general) >>
     simp[builtin_args_length_ok_def, is_self_codesize_def, builtin_result_def,
          exprSimUnopPropsTheory.unop_result_def,
          vyperInterpreterTheory.precompile_builtin_def]) >>
  pop_assum SUBST1_TAC >>
  qmatch_assum_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all >> BETA_TAC >> rpt conj_tac
  >~ [`gas_marked_exec _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_value >>
      goal_assum (drule_at Any) >> BETA_TAC >> first_assum ACCEPT_TAC)
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_value >> simp[])
  >~ [`storage_trace_frame (bind (eval_expr _ _) _)`]
  >- simp[storage_trace_frame_bind_all, evaluate_storage_trace_frame,
          storage_trace_frame_read_result]
  >~ [`storage_trace_frame _`] >- simp[storage_trace_frame_def] >>
  qexists `\H res ee G tn t. childQ H res ee G tn t /\ ~t.vs_halted /\ ee.gas_obs = []` >>
  reverse conj_tac
  >- (qunabbrev_tac `childR` >>
      irule gas_outcome_full_mods_post_source >>
      qpat_assum `gas_outcome_full_mods F _ _ _ _ _ _ childQ _` (irule_at Any) >>
      simp[exprSimDefsTheory.expr_exit_def] >>
      rpt strip_tac >> Cases_on `res` >> gvs[exprSimDefsTheory.expr_exit_def]) >>
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`t`] >> BETA_TAC >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     mid.storage_trace` by fs[storage_trace_domain_def] >>
  qunabbrev_tac `childQ` >>
  qpat_x_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
    (fn th => assume_tac (BETA_RULE th) >>
              drule_then strip_assume_tac (BETA_RULE th)) >>
  qpat_x_assum `res = INL _` SUBST_ALL_TAC >>
  disj1_tac >> qexists `v` >> conj_tac >- REFL_TAC >>
  suspend "successful_suffix"
QED

Resume method_id_runtime_joint_outcome_from_suffix[successful_suffix]:
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    expr_post H ctx func cenv cx e es sa sm s0 mid v x t /\
    expr_store_bound cx (expr_type e) v x t /\
    alloca_history func t /\ s0.vs_alloca_next <= t.vs_alloca_next /\
    ghost_inv_at (DF H) lo d cenv cx mid G1 tn1 t /\
    ptr_val_ok cx (post_value_type cenv e) v x G1 tn1 t /\
    (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e x G1 t) /\
    ghost_kept_at lo cenv es sa G0 tn0 s0 G1 tn1` by
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> _`
       (qspec_then `H` mp_tac) >> gvs[]) >>
  Q.SUBGOAL_THEN `?xs. !tail. bind (eval_expr cx e) (read_result cx)
    (es with gas_obs := xs ++ tail) = (INL v, mid with gas_obs := tail)` assume_tac
  >- (qexists `gas_explicit marks s0.vs_gas_readings` >> first_assum ACCEPT_TAC) >>
  asm_x "suffix"
    (drule_all_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`, `PG`] strip_assume_tac)) >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`G'`, `mid`, `INL r`, `z`, `tn'`] >>
  `mid with gas_obs := [] = mid` by
    (qpat_assum `mid.gas_obs = []` (SUBST1_TAC o SYM) >> simp[]) >>
  conj_tac >- (gen_tac >> gvs[]) >>
  qx_gen_tac `H` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `H` mp_tac) >> simp[] >> strip_tac >>
  `gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    (t,G1,tn1) [] (OK z,G',tn')` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
       (qspec_then `H` (drule_then (ACCEPT_TAC o CONJUNCT1)))) >>
  `ghost_sites_placed ctx G' z` by
    (`alloca_inv t` by
       (qpat_assum `expr_post _ ctx func cenv cx e es sa sm s0 mid v x t`
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca o
           MATCH_MP (SPEC_ALL expr_post_state))) >>
     `EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
       (rewrite_tac[added_insts_def, GSYM state_inst_suffix_def] >>
        mp_tac (Q.INST [`allow_params` |-> `F`, `P` |-> `\opc. opc <> PARAM`,
          `prefix_len` |-> `LENGTH (state_insts sm)`, `st` |-> `sm`,
          `ty` |-> `expr_type e`, `v` |-> `x`, `bytes4` |-> `fixed`]
          opcode_every_method_id_runtime) >>
        simp[state_inst_suffix_def, DROP_LENGTH_NIL]) >>
     qpat_assum `gas_origin_ptr_path F _ (t,G1,tn1) [] (OK z,G',tn')`
       (fn path => qpat_assum `contract_inv mods exps ctx cenv cx` (fn inv =>
          mp_tac (MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
            (Q.INST [`sa` |-> `sm`,`sb` |-> `sb`] ghost_sites_placed_compiled_fragment))
            path) inv))) >>
     asm_rewrite_tac []) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules (Builtin ann MethodId [e]))
      cenv cx s0 tn0 z tn'` by
    (qpat_assum `ctor_immutable_kept _ _ _ _ s0 tn0 t tn1` (fn before_suffix =>
       qpat_assum `ctor_immutable_kept _ [] _ _ t tn1 z tn'` (fn suffix =>
         mp_tac (MATCH_MP ctor_immutable_kept_append (CONJ before_suffix suffix)))) >>
     simp[vyperSubscriptOverlapTheory.expr_accesses_def,
          vyperSubscriptOverlapTheory.accesses_expr_def,
          vyperSubscriptOverlapTheory.risky_builtin_def,
          vyperSubscriptOverlapTheory.reached_functions_def,
          vyperTypeCallGraphTheory.int_calls_expr_def]) >>
  Cases_on `fixed` >> gvs[expr_type_def, is_word_type_def]
QED

Finalise method_id_runtime_joint_outcome_from_suffix

Theorem method_id_runtime_sim_full_from_suffix:
  (!DF lo d explicit ctx func PG tops cenv cx env ann e es sa sm sb s0 st0 mid v x s G0 tn0 G tn fixed op.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    expr_body_pre_mods mods cenv cx env (Builtin ann MethodId [e]) es /\
    ann = BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4)) /\
    lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    compile_method_id_runtime (expr_type e) x fixed sm = (op,sb) /\
    fn_has_code sa sb func /\ fn_inst_ids_distinct func /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    local_ptrs_reserved cenv sa /\
    (!p sz. cenv.ce_return_buf = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    (!p sz. cenv.ce_return_pc = SOME (PtrVar (Var p) sz) ==> not_fresh_at sa p) /\
    return_buf_frame d cenv sa s0 /\ storage_trace_domain cx st0 mid.storage_trace /\
    (?xs. !tail. bind (eval_expr cx e) (read_result cx) (es with gas_obs := xs ++ tail) =
      (INL v, mid with gas_obs := tail)) /\
    mid.gas_obs = [] /\ ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
    s.vs_inst_idx = LENGTH sm.cs_current_insts /\
    (!H. valid_horizon cx st0 H mid.storage_trace ==>
      expr_post H ctx func cenv cx e es sa sm s0 mid v x s /\
      expr_store_bound cx (expr_type e) v x s /\ alloca_history func s /\
      s0.vs_alloca_next <= s.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx mid G tn s /\
      ptr_val_ok cx (post_value_type cenv e) v x G tn s /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e x G s) /\
      ghost_kept_at lo cenv es sa G0 tn0 s0 G tn) ==>
    ?r z G' tn'.
      builtin_result cx mid.accounts ann MethodId [expr_type e] [v] = INL r /\
      ~z.vs_halted /\ z.vs_current_bb = sb.cs_current_bb /\
      z.vs_inst_idx = LENGTH sb.cs_current_insts /\ alloca_history func z /\
      s.vs_alloca_next <= z.vs_alloca_next /\ local_ptrs_reserved cenv sb /\
      return_buf_frame d cenv sb z /\
      (!H. valid_horizon cx st0 H mid.storage_trace ==>
        gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK z,G',tn') /\
        expr_post H ctx func cenv cx (Builtin ann MethodId [e]) es sa sb s0 mid r op z /\
        expr_store_bound cx (expr_type (Builtin ann MethodId [e])) r op z /\
        vv_post H ctx func cenv cx (Builtin ann MethodId [e]) es sa sb s0 mid (Value r) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) z /\
        vv_store_bound cx (expr_type (Builtin ann MethodId [e])) (lowered_value_type cenv (Builtin ann MethodId [e])) mid (Value r) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) z /\
        s0.vs_alloca_next <= z.vs_alloca_next /\ ghost_inv_at (DF H) lo d cenv cx mid G' tn' z /\
        ptr_val_ok cx (post_value_type cenv (Builtin ann MethodId [e])) r op G' tn' z /\
        ptr_vv_ok cx (post_value_type cenv (Builtin ann MethodId [e])) (Value r) (if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)) mid G' tn' z /\
        (~fixed ==> ptr_buf_ok cenv (Builtin ann MethodId [e]) op G' z) /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 G' tn' /\
        ctor_immutable_kept lo [] cenv cx s tn z tn')) ==>
  !DF lo d ctx shadow_ctx PG tops func shadow_func cenv env cx ty ann e es.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    body_const_cells_agree mods cx env es /\
    expr_body_pre_mods mods cenv cx env (Builtin ann MethodId [e]) es /\
    body_expr_full_ok_mods mods exps cx e /\ method_id_literal e = NONE ==>
    expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin ann MethodId [e]) es /\
    expr_vv_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
      cenv cx ty (Builtin ann MethodId [e]) es
Proof
  disch_tac >> rpt gen_tac >> strip_tac >>
  `expr_body_pre_mods mods cenv cx env e es` by
    (irule bodyLiteralWordOperandPreTheory.expr_body_pre_mods_builtin_arg >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ MethodId _) _` (irule_at Any) >>
     simp[] >> metis_tac[exprBodyPrePropsTheory.expr_body_pre_mods_inv]) >>
  qabbrev_tac `fixed = (ann = BaseT (BytesT (Fixed 4)))` >>
  `ann = BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4))` by
    (`ann = BaseT (BytesT (Fixed 4)) \/ ann = BaseT (BytesT (Dynamic 4))` suffices_by
       (simp[Abbr `fixed`] >> metis_tac[]) >>
     qpat_assum `expr_body_pre_mods _ _ _ _ (Builtin _ MethodId _) _`
       (mp_tac o MATCH_MP exprBodyPrePropsTheory.expr_body_pre_mods_well_typed) >>
     simp[cj 9 well_typed_expr_def] >>
     metis_tac[hash_builtin_types]) >>
  `expr_sim_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
     cenv cx (expr_type e) e es` by
    (qpat_x_assum `body_expr_full_ok_mods _ _ _ _` mp_tac >>
     simp[Once bodyFullPredsModsTheory.body_expr_full_ok_mods_def,
          bodyFullPostsModsTheory.expr_sim_full_mods_widened] >>
     strip_tac >>
     qpat_assum `!DF lo d PG src tops ctx shctx fn shfn ce en ty st. _`
       (qspecl_then [`DF`,`lo`,`d`,`PG`,`cenv.ce_module`,`tops`,`ctx`,
          `shadow_ctx`,`func`,`shadow_func`,`cenv`,`env`,`expr_type e`,`es`] mp_tac) >>
     simp[]) >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    (irule bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
     goal_assum (drule_at Any)) >>
  conj_tac >- suspend "value_run" >> suspend "vv_run"
QED

Resume method_id_runtime_sim_full_from_suffix[value_run]:
  rewrite_tac[expr_sim_full_def] >> rpt gen_tac >> strip_tac >>
  `?x sm op'. lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    compile_method_id_runtime (expr_type e) x fixed sm = (op',sb) /\ op = op'` by
    (qpat_x_assum `lower_value _ _ _ (Builtin _ MethodId _) _ = _` mp_tac >>
     simp[Once lower_value_def, comp_bind_def, compile_method_id_singleton_runtime] >>
     Cases_on `lower_value compile_expr cenv (expr_type e) e sa` >>
     rename1 `lower_value compile_expr cenv (expr_type e) e sa = (x,sm)` >>
     Cases_on `compile_method_id_runtime (expr_type e) x fixed sm` >>
     Cases_on `fixed` >>
     gvs[as_stack_val_def, as_ptr_val_def, comp_bind_def,
         unwrap_value_def, comp_return_def, expr_type_def, is_word_type_def,
         contextTheory.mk_ptr_def]) >>
  qpat_x_assum `op = op'` SUBST_ALL_TAC >>
  Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
    (gas_shadow_expr e) shadow_sa` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (sx,ss)` >>
  `sx = x /\ gas_shadow_state sm ss` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = (x,sm)` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `sx = x` SUBST_ALL_TAC >>
  Cases_on `compile_method_id_runtime (expr_type e) x fixed ss` >>
  rename1 `compile_method_id_runtime _ _ _ ss = (sop,ssb)` >>
  `sop = op' /\ ssb = shadow_sb` by
    (qpat_x_assum `lower_value _ _ _ (gas_shadow_expr (Builtin _ MethodId _)) _ = _`
       mp_tac >>
     simp[gas_shadow_expr_def, gas_shadow_builtin_def,
          Once lower_value_def, comp_bind_def, compile_method_id_singleton_runtime] >>
     Cases_on `fixed` >>
     gvs[as_stack_val_def, as_ptr_val_def, comp_bind_def,
         unwrap_value_def, comp_return_def, expr_type_def, is_word_type_def,
         contextTheory.mk_ptr_def]) >>
  qpat_x_assum `sop = op'` SUBST_ALL_TAC >>
  qpat_x_assum `ssb = shadow_sb` SUBST_ALL_TAC >>
  drule_all method_id_runtime_joint_outcome_from_suffix >>
  disch_then assume_tac >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _` (irule_at Any) >>
  simp[] >> qx_genl_tac [`H`,`res`,`ee`,`G'`,`tn'`,`t`] >>
  disch_then (qx_choose_then `v` strip_assume_tac) >>
  qexists_tac `v` >> simp[] >>
  qpat_assum `expr_post _ _ _ _ _ (Builtin _ MethodId _) _ _ _ _ _ _ _ _`
    (ACCEPT_TAC o MATCH_MP (SPEC_ALL bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) o
     MATCH_MP (SPEC_ALL expr_post_state))
QED

Resume method_id_runtime_sim_full_from_suffix[vv_run]:
  rewrite_tac[expr_vv_sim_full_def] >> rpt gen_tac >> strip_tac >>
  `?x sm op. lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    compile_method_id_runtime (expr_type e) x fixed sm = (op,sb) /\
    vv = if fixed then StackValue ann op else LocatedValue ann (mk_ptr op LocMemory)` by
    (qpat_x_assum `compile_expr _ _ (Builtin _ MethodId _) _ = _` mp_tac >>
     simp[compile_method_id_singleton_runtime] >>
     Cases_on `lower_value compile_expr cenv (expr_type e) e sa` >>
     rename1 `lower_value compile_expr cenv (expr_type e) e sa = (x,sm)` >>
     Cases_on `compile_method_id_runtime (expr_type e) x fixed sm` >>
     Cases_on `fixed` >>
     gvs[as_stack_val_def, as_ptr_val_def, comp_bind_def, comp_return_def]) >>
  qpat_x_assum `vv = _` SUBST_ALL_TAC >>
  Cases_on `lower_value compile_expr (gas_shadow_env T cenv) (expr_type e)
    (gas_shadow_expr e) shadow_sa` >>
  rename1 `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = (sx,ss)` >>
  `sx = x /\ gas_shadow_state sm ss` by
    (irule bodyFullSharedTheory.gas_shadow_step >>
     qpat_assum `lower_value _ _ _ e sa = (x,sm)` (irule_at Any) >>
     qpat_assum `lower_value _ _ _ (gas_shadow_expr e) shadow_sa = _` (irule_at Any) >>
     simp[] >> irule gas_shadow_stmt_lower_value_env) >>
  qpat_x_assum `sx = x` SUBST_ALL_TAC >>
  Cases_on `compile_method_id_runtime (expr_type e) x fixed ss` >>
  rename1 `compile_method_id_runtime _ _ _ ss = (sop,ssb)` >>
  `sop = op /\ ssb = shadow_sb` by
    (qpat_x_assum `compile_expr _ _ (gas_shadow_expr (Builtin _ MethodId _)) _ = _` mp_tac >>
     simp[gas_shadow_expr_def, gas_shadow_builtin_def, compile_method_id_singleton_runtime] >>
     Cases_on `fixed` >>
     gvs[as_stack_val_def, as_ptr_val_def, comp_bind_def, comp_return_def,
         contextTheory.mk_ptr_def]) >>
  qpat_x_assum `sop = op` SUBST_ALL_TAC >>
  qpat_x_assum `ssb = shadow_sb` SUBST_ALL_TAC >>
  drule_all method_id_runtime_joint_outcome_from_suffix >> disch_then assume_tac >>
  dxrule_at Any gasOutcomeFullMapModsTheory.gas_outcome_full_mods_force_value >>
  (impl_tac >- metis_tac[eval_expr_builtin_value]) >>
  disch_then (fn th => irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
    irule_at Any th) >>
  BETA_TAC >> conj_tac
  >- (qx_genl_tac [`H`,`res`,`ee`,`Gresult`,`tnt`,`t`] >> disch_then (qx_choose_then `raw` strip_assume_tac) >> gvs[] >>
      `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
        (qpat_assum `expr_post _ _ _ _ _ (Builtin _ MethodId _) _ _ _ _ _ _ _ _`
           (ACCEPT_TAC o MATCH_MP (SPEC_ALL bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp) o
            MATCH_MP (SPEC_ALL expr_post_state))) >>
      Cases_on `fixed` >>
      gvs[expr_type_def, is_word_type_def, is_bytestring_type_def,
          contextTheory.vv_location_def, contextTheory.mk_ptr_def]) >>
  rpt gen_tac >> disch_then (qx_choose_then `raw_exit` strip_assume_tac) >>
  Cases_on `raw_exit` >>
  gvs[oneline exprSimDefsTheory.expr_exit_def, AllCaseEqs(), exprSimDefsTheory.halt_exit_def]
QED

Finalise method_id_runtime_sim_full_from_suffix
