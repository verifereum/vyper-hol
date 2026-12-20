(* Request-prefix companion to bodyFullIntCallArgs. *)
Theory s1PrefixIntCallArgs
Ancestors
  s1PrefixPreds bodyFullIntCallArgs s1PrefixDefs s1PrefixCompose
  s1PrefixInvalidTraceDomain s1PrefixIntCallStageList
  s1PrefixIntCallArgsSource bodyFullIntCallArgsTrace vyperStorageTrace stateRelProj[qualified]
  exprSimSliceCompose stmtSimForRounds exprBodyPreProps s1PrefixFrame s1PrefixProps
  vyperState vyperStorageFootprint vyperInterpreter vyperTypeSystem vyperContext
  vyperTypeEvalProofs bodyFullIntCallDefs compileEnv loweringPosts
  exprSimWordArgs bodyFullIfExpReach contextRawReachable exprLowering bodyPtrDefs

Theorem intcall_args_prefix:
  !DF lo d ctx shadow_ctx PG func shadow_func tops cenv cx tenv ty ann name
 es dflt es0 mut nr args ret ss rr dflts abstract.
  body_inv tops ctx cenv cx /\
  shadow_body_inv tops ctx shadow_ctx /\
  body_const_cells_agree [(NONE,tops)] cx tenv es0 /\
  expr_body_pre cenv cx tenv (Call ann (IntCall abstract (NONE,name)) es dflt) es0 /\
  lookup_callable_function cx.in_deploy name tops =
    SOME (mut,nr,args,dflts,ret,ss) /\
  MEM (FunctionDecl Internal mut nr rr name args dflts ret ss) tops /\
  LENGTH args - LENGTH dflts <= LENGTH es /\
  LENGTH es <= LENGTH args /\
  (~MEM (NONE,name) cx.stk ==> body_exprs_full_ok cx es) /\
  (~MEM (NONE,name) cx.stk ==> body_exprs_prefix_ok cx es) /\
  (!s1 vs t1.
     ~MEM (NONE,name) cx.stk /\
     eval_exprs cx es s1 = (INL vs,t1) ==>
     body_exprs_full_ok (cx with stk updated_by CONS (NONE,name))
       (DROP (LENGTH dflts - (LENGTH args - LENGTH es))
         (subst_consts_exprs (module_consts_env tops []) dflts))) /\
  (!s1 vs t1.
     ~MEM (NONE,name) cx.stk /\
     eval_exprs cx es s1 = (INL vs,t1) ==>
     body_exprs_prefix_ok (cx with stk updated_by CONS (NONE,name))
       (DROP (LENGTH dflts - (LENGTH args - LENGTH es))
         (subst_consts_exprs (module_consts_env tops []) dflts))) ==>
  !st0 sa sb shadow_sa shadow_sb s0 G0 tn0 kc out f P Q R.
    (!v. storage_trace_frame (f v)) /\
    (!v. cs_appends (kc v)) /\
    comp_bind (compile_expr cenv ty (Call ann (IntCall abstract (NONE,name)) es dflt))
      kc sa = (out, sb) /\
    comp_bind
      (compile_expr (gas_shadow_env T cenv) ty
         (gas_shadow_expr (Call ann (IntCall abstract (NONE,name)) es dflt)))
      kc shadow_sa = (out, shadow_sb) /\
    gas_shadow_state sa shadow_sa /\
    gas_shadow_state sb shadow_sb /\
    gas_shadow_context ctx shadow_ctx /\
    ctx_inst_ids_distinct ctx /\
    gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\
    MEM shadow_func shadow_ctx.ctx_functions /\
    fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\
    fn_inst_ids_distinct func /\
    local_ptrs_reserved cenv sa /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
            not_fresh_at sa x) /\
    gas_admissible
      (bind (eval_expr cx (Call ann (IntCall abstract (NONE,name)) es dflt)) f)
      P es0 /\
    (!e. P (INR e) ==> expr_vv_res_ok (INR e)) /\
    return_buf_frame d cenv sa s0 /\
    alloca_history func s0 /\
    ghost_sites_placed ctx G0 s0 /\
    (!H. valid_horizon cx st0 H es0.storage_trace ==>
      stmt_state_rel H ctx func cenv cx es0 s0 /\
      storage_well_formed_on cx es0 (FST H) /\
      ghost_inv_at (DF H) lo d cenv cx es0 G0 tn0 s0) /\
    ~s0.vs_halted /\
    s0.vs_current_bb = sa.cs_current_bb /\
    s0.vs_inst_idx = LENGTH sa.cs_current_insts /\
    (!H res ee gt r.
       expr_exit res r /\ halt_exit H cx ee res r /\
       (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s) ==>
       R H res ee gt r) /\
    (!vv sm prev penv rtv es1 t G tn.
       compile_expr cenv ty (Call ann (IntCall abstract (NONE,name)) es dflt) sa =
         (vv, sm) /\
       kc vv sm = (out, sb) /\
       (!H. valid_horizon cx st0 H es1.storage_trace ==>
          intcall_entry_full (DF, lo, d) H tops ctx func cenv cx tenv name
            es sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv
            es1 t G tn) /\
       body_const_cells_agree [(NONE,tops)] cx tenv es1 /\
       (!i. active_inst func i t ==> frag_reachable ctx func s0 func i t) /\
       (?H. valid_horizon cx st0 H es1.storage_trace) /\
       gas_admissible (bind (intcall_rest cx name mut nr ss prev rtv) f)
         P es1 ==>
       gas_outcome_full F
         (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
         (cx_tops cx) cx st0
         (bind (intcall_rest cx name mut nr ss prev rtv) f) (es1, t, G, tn)
         Q R) /\
    (!vv sm prev penv rtv es1 t G tn.
       compile_expr cenv ty (Call ann (IntCall abstract (NONE,name)) es dflt) sa =
         (vv, sm) /\
       kc vv sm = (out, sb) /\
       (!H. valid_horizon cx st0 H es1.storage_trace ==>
          intcall_entry_full (DF, lo, d) H tops ctx func cenv cx tenv name
            es sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv
            es1 t G tn) /\
       body_const_cells_agree [(NONE,tops)] cx tenv es1 /\
       (!i. active_inst func i t ==> frag_reachable ctx func s0 func i t) /\
       (?H. valid_horizon cx st0 H es1.storage_trace) /\
       gas_admissible (bind (intcall_rest cx name mut nr ss prev rtv) f)
         P es1 ==>
      gas_prefix_full (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
    cx st0 (bind (intcall_rest cx name mut nr ss prev rtv) f)
    (es1, t, G, tn)) ==>
  gas_prefix_full (DF, lo, gas_explicit_sites ctx shadow_ctx, ctx, func, PG)
    cx st0 (bind (eval_expr cx (Call ann (IntCall abstract (NONE,name)) es dflt)) f)
    (es0, s0, G0, tn0)
Proof
  rpt strip_tac >>
  `storage_trace_frame
     (bind (eval_expr cx (Call ann (IntCall abstract (NONE,name)) es dflt)) f)` by
    (irule storage_trace_frame_bind_all >> simp[evaluate_storage_trace_frame]) >>
  reverse (Cases_on `storage_trace_domain cx st0 es0.storage_trace`)
  >- (irule gas_prefix_full_invalid_trace_domain >> simp[]) >>
  drule_all_then assume_tac body_inv_expr_body_pre_mods >>
  drule_then strip_assume_tac (iffLR bodySimTheory.body_inv_split_def) >>
  drule_then strip_assume_tac (iffLR bodySimTheory.cenv_module_pins_def) >>
  drule_then strip_assume_tac bodyInvCodePropsTheory.body_inv_main_code >>
  drule_then assume_tac contractInvContextPropsTheory.contract_inv_singleton_source_modules >>
  drule_all_then assume_tac bodySimModsPropsTheory.body_inv_immutable_section_layout_mods >>
  mp_tac (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
    `src` |-> `NONE`, `caller_src` |-> `NONE`, `caller_tops` |-> `tops`,
    `vis` |-> `Internal`] intcall_args_supplied_stage_setup) >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[]))) >>
  disch_then (qx_choosel_then [`compiled_dflts`,`ds`,`vv`,`sm`,
    `shadow_vv`,`shadow_sm`,`rc'`,`rbs`,`pvs`,`buf_n`,`st2`,`st2a`,`st3`,
    `sh_st2`,`sh_st2a`,`sh_st3`,`sup_ops`,`def_ops`,`sh_def_ops`,`entry`,`Ga`,`tna`,`pin`]
    (map_every assume_tac o CONJUNCTS)) >>
  `valid_horizon cx st0 (storage_trace_horizon es0.storage_trace) es0.storage_trace` by
    fs[storage_trace_domain_def] >>
  `alloca_inv s0` by
    (qpat_assum `valid_horizon cx st0 (storage_trace_horizon es0.storage_trace) es0.storage_trace`
       (fn horizon => first_assum
          (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stateRelProjTheory.stmt_state_rel_local_ptrs_alloca o
           CONJUNCT1 o C MATCH_MP horizon o SPEC_ALL))) >>
  `ghost_sites_placed ctx Ga entry` by
    (irule intcall_args_preallocation_placement >>
     qpat_assum `!D. gas_origin_ptr_path _ _ (s0,G0,tn0) [] (OK entry,Ga,tna)`
       (qspec_then `DF (storage_trace_horizon es0.storage_trace)` (irule_at Any)) >>
     qpat_assum `contract_inv [(NONE,tops)] [] ctx cenv cx` (irule_at Any) >>
     qpat_assum `fn_has_code sa st2 func` (irule_at Any) >>
     asm_rewrite_tac[] >>
     Cases_on `0 < rc' \/ 0 < rbs`
     >- (qpat_assum `0 < rc' \/ 0 < rbs ==> ?rb q w. compile_alloc_buffer _ _ = _ /\ _`
           (drule_then strip_assume_tac) >> metis_tac[]) >>
     `rc' = 0 /\ rbs = 0` by decide_tac >>
     qpat_assum `rc' = 0 /\ rbs = 0 ==> ?u. st2 = sa /\ _`
       (drule_all_then strip_assume_tac) >> simp[]) >>
  irule gas_prefix_full_zero_prefix_guarded >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`Ga`,`entry`,`tna`] >>
  conj_tac >- (rpt strip_tac >> first_assum MATCH_ACCEPT_TAC) >>
  drule_all intcall_args_supplied_source >>
  disch_then (qspecl_then [`dflt`,`ann`,`abstract`] SUBST_ALL_TAC) >>
  pure_rewrite_tac[bind_assoc] >>
  qpat_x_assum `gas_admissible _ P es0`
    (assume_tac o PURE_REWRITE_RULE [bind_assoc]) >>
  qmatch_goalsub_abbrev_tac `bind (eval_exprs cx es) supplied_tail` >>
  suspend "supplied_arguments"
QED

Resume intcall_args_prefix[supplied_arguments]:
  `gas_admissible (eval_exprs cx es)
       (\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)) es0` by
    (qpat_assum `gas_admissible (bind (eval_exprs cx es) _) P es0`
       (mp_then Any mp_tac slice_gas_admissible_bind_head) >>
     disch_then (qspec_then `\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)` mp_tac) >>
     qpat_assum `!e. P (INR e) ==> expr_vv_res_ok (INR e)` (fn th => simp[NoAsms,th])) >>
  `!c y e env u. ALOOKUP y.sources y.txn.target = SOME [(NONE,tops)] /\
      c.ce_module = NONE /\ immutable_section_layout_mods [(NONE,tops)] c /\
      expr_body_pre_mods [(NONE,tops)] c y env e u ==>
      expr_body_pre c y env e u` by
    (rpt gen_tac >> strip_tac >>
     `cx_tops y = tops` by
       simp[gasContextTheory.cx_tops_def, get_module_code_def, alistTheory.ALOOKUP_def] >>
     `expr_sim_inv c y env u` by
       (drule_then assume_tac expr_body_pre_mods_inv >>
        mp_tac (Q.INST [`cx` |-> `y`, `cenv` |-> `c`, `es` |-> `u`]
                bodyFullPostsModsTheory.expr_sim_inv_mods_singleton) >> simp[]) >>
     `EVERY (\k. FST k = NONE) (int_calls_expr e)` by
       (drule_then mp_tac expr_body_pre_mods_int_calls >>
        qpat_assum `ALOOKUP y.sources y.txn.target = _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp[listTheory.EVERY_MEM, pairTheory.FORALL_PROD,
             bodyCallSupportTheory.source_body_call_supported_def,
             get_module_code_def, alistTheory.ALOOKUP_def] >>
        rpt strip_tac >> res_tac >> gvs[AllCaseEqs()]) >>
     simp[exprSimHypsDefsTheory.expr_body_pre_split_def] >>
     qpat_assum `expr_body_pre_mods _ c y env e u`
       (strip_assume_tac o SIMP_RULE (srw_ss())
         [exprSimHypsDefsTheory.expr_body_pre_mods_def, type_env_def,
          type_env_all_modules_def, finite_mapTheory.FUNION_FEMPTY_2]) >>
     simp[type_env_def]) >>
  `EVERY (\e. expr_body_pre cenv cx tenv e es0) es` by
    (simp[listTheory.EVERY_MEM] >> rpt strip_tac >>
     first_x_assum irule >> simp[] >> fs[listTheory.EVERY_MEM]) >>
  `expr_sim_inv cenv cx tenv es0` by
    (drule expr_body_pre_static_facts >> simp[]) >>
  drule_then assume_tac (iffLR bodyFullShadowBodyInvTheory.shadow_body_inv_split_def) >>
  `body_exprs_full_ok cx es /\ body_exprs_prefix_ok cx es` by simp[] >>
  `body_exprs_full_ok_mods [(NONE,tops)] [] cx es` by
    simp[bodyFullPredsModsTheory.body_expr_full_ok_mods_singleton] >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by simp[] >>
  `LENGTH (TAKE (LENGTH es) pvs) = LENGTH es /\
   LENGTH (TAKE (LENGTH es) (MAP SND args)) = LENGTH es` by
    (qpat_assum `LENGTH pvs = LENGTH args` mp_tac >>
     qpat_assum `LENGTH es <= LENGTH args` mp_tac >>
     simp[NoAsms,listTheory.LENGTH_TAKE_EQ]) >>
  `!j. j < LENGTH es /\ EL j (TAKE (LENGTH es) pvs) ==>
       is_word_type (EL j (TAKE (LENGTH es) (MAP SND args)))` by
    (qx_gen_tac `j` >> strip_tac >>
     `j < LENGTH args` by decide_tac >>
     qpat_assum `!i. i < LENGTH args /\ EL i pvs ==> _` (qspec_then `j` mp_tac) >>
     qpat_assum `EL j (TAKE _ pvs)` mp_tac >>
     qpat_assum `j < LENGTH es` mp_tac >> simp_tac std_ss [listTheory.EL_TAKE] >> simp[]) >>
  suspend "run_supplied"
QED

Resume intcall_args_prefix[run_supplied]:
  `gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (cx_tops cx) cx st0 (eval_exprs cx es) (es0,entry,Ga,tna)
      (\H res ee G1 tn1 t.
        intcall_args_stage_post (DF,lo,d,ctx,func,cenv,cx,tenv,[])
          (es,sa,s0,es0,G0,tn0,st2a)
          (TAKE (LENGTH es) pvs,TAKE (LENGTH es) (MAP SND args),sup_ops,
           [],[],[],[],pin,T,T)
        H res ee G1 tn1 t /\ ghost_sites_placed ctx G1 t)
      (\H res ee gt r. (?err. res = INR err) /\
        expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s)) /\
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (eval_exprs cx es) (es0,entry,Ga,tna)` by
    (conj_tac >>> TACS_TO_LT
      [(qpat_assum `cenv.ce_modules = _` (fn m =>
           qpat_assum `cx_tops cx = _` (fn t =>
             REWRITE_TAC [gasOutcomeFullTheory.gas_outcome_full_singleton_def,t,GSYM m])) >>
         MATCH_MP_TAC (Q.SPECL [`es`,`DF`,`lo`,`d`,`ctx`,`shadow_ctx`,`PG`,
           `func`,`shadow_func`,`tops`,`cenv`,`cx`,`tenv`,`st0`,`sa`,`s0`,`es0`,`G0`,`tn0`,
           `[]`,`st2`,`st2a`,`sh_st2`,`sh_st2a`,`es0`,`entry`,`Ga`,`tna`,
           `TAKE (LENGTH (es:expr list)) pvs`,`TAKE (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
           `sup_ops`,`[]`,`[]`,`[]`,`[]`,`[]`,`pin`,`T`,`T`,
           `\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)`]
           (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`] intcall_args_stage_left_outcome))),
       MATCH_MP_TAC (Q.SPECL [`es`,`DF`,`lo`,`d`,`ctx`,`shadow_ctx`,`PG`,
           `func`,`shadow_func`,`tops`,`cenv`,`cx`,`tenv`,`st0`,`sa`,`s0`,`es0`,`G0`,`tn0`,
           `[]`,`st2`,`st2a`,`sh_st2`,`sh_st2a`,`es0`,`entry`,`Ga`,`tna`,
           `TAKE (LENGTH (es:expr list)) pvs`,`TAKE (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
           `sup_ops`,`[]`,`[]`,`[]`,`[]`,`[]`,`pin`,`T`,`T`,
           `\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)`]
           intcall_stage_list_prefix)] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
     TRY (qmatch_goalsub_rename_tac `EVERY _ (TAKE _ _)` >>
          irule rich_listTheory.EVERY_TAKE >> first_assum ACCEPT_TAC >> NO_TAC) >>
     TRY (qmatch_goalsub_rename_tac `vv_type _ = lowered_value_type _ _` >>
          MATCH_ACCEPT_TAC (Q.GENL [`e`,`dty`,`esi`,`si`,`vv`,`sm`]
             intcall_args_aggregate_physical_type_mods) >> NO_TAC) >>
     TRY (qpat_assum `body_inv tops ctx cenv cx` (fn inv =>
          MATCH_ACCEPT_TAC (Q.GENL [`e`,`dty`,`ee`,`ci`,`vv`,`cm`]
            (SIMP_RULE bool_ss [inv] intcall_args_aggregate_physical_type))) >> NO_TAC) >>
     simp[NoAsms,venomStateTheory.eval_operands_def]) >>
  irule gas_prefix_full_bind_path >>
  qpat_assum `gas_outcome_full F _ _ _ _ (eval_exprs cx es) _ _ _` (irule_at Any) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  simp[NoAsms,evaluate_storage_trace_frame,evaluate_requests_outcomes_frame,
       GSYM quantHeuristicsTheory.ISR_exists] >>
  TRY (qmatch_goalsub_rename_tac `storage_trace_frame (supplied_tail _)` >>
      qunabbrev_tac `supplied_tail` >> gen_tac >> BETA_TAC >>
      simp_tac bool_ss [bind_assoc] >>
      irule storage_trace_frame_bind_all >>
      simp_tac bool_ss [storage_trace_frame_state_reads] >> gen_tac >>
      irule storage_trace_frame_bind_all >> conj_tac
      >- (gen_tac >> BETA_TAC >>
          irule (SIMP_RULE bool_ss [bind_assoc] intcall_after_defaults_storage_trace_frame) >>
          first_assum ACCEPT_TAC) >>
      irule storage_trace_frame_finally >>
      simp_tac bool_ss [storage_trace_frame_state_updates] >>
      irule storage_trace_frame_ignore_bind >>
      simp_tac bool_ss [storage_trace_frame_state_updates, evaluate_storage_trace_frame] >> NO_TAC) >>
  map_every qx_gen_tac [`marks`,`xs`,`ee`,`G1`,`tn1`,`t`] >> strip_tac >>
  suspend "prepare_defaults"
QED

Resume intcall_args_prefix[prepare_defaults]:
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> intcall_args_stage_post _ _ _ H _ _ _ _ _ /\ _`
    (drule_then (strip_assume_tac o SIMP_RULE bool_ss
       [intcall_args_stage_post_def, listTheory.APPEND, sumTheory.INL_11, UNWIND_THM2])) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    stmt_state_rel H ctx func cenv cx ee t /\
    storage_well_formed_on cx ee (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx ee G1 tn1 t` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> intcall_args_stage_post _ _ _ H _ _ _ _ _ /\ _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss
         [intcall_args_stage_post_def, listTheory.APPEND, sumTheory.INL_11, UNWIND_THM2])) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `!tail. eval_exprs cx es _ = _` (qspec_then `[]` assume_tac) >>
  qabbrev_tac `cxd = cx with stk updated_by CONS (NONE,name)` >>
  qabbrev_tac `length_skip = LENGTH dflts - (LENGTH args - LENGTH es)` >>
  `ds = DROP length_skip (subst_consts_exprs_mods (consts_env_mods [(NONE,tops)]) dflts)` by
    (qpat_assum `ds = DROP _ compiled_dflts` mp_tac >>
     qpat_assum `compiled_dflts = _` (fn th => simp_tac bool_ss [th, Abbr `length_skip`])) >>
  `ds = DROP length_skip (subst_consts_exprs (module_consts_env tops []) dflts)` by
    (qpat_assum `ds = DROP length_skip (subst_consts_exprs_mods _ _)` mp_tac >>
     simp[NoAsms,constSubstModsTheory.consts_env_mods_singleton,
          constSubstModsTheory.subst_consts_mods_singleton]) >>
  `body_exprs_full_ok cxd ds /\ body_exprs_prefix_ok cxd ds` by
    (simp_tac bool_ss [Abbr `cxd`] >>
     qpat_assum `ds = DROP length_skip (subst_consts_exprs _ _)` SUBST1_TAC >>
     simp_tac bool_ss [Abbr `length_skip`] >> conj_tac >>
     first_assum irule >> qpat_assum `eval_exprs cx es _ = (INL xs,_)` (irule_at Any) >> simp[]) >>
  `compile_stage_intcall_args compile_expr
      (gas_shadow_env T (cenv_without_defaults cenv (nsid_to_string (NONE,name))))
      (MAP gas_shadow_expr ds) (DROP (LENGTH es) pvs)
      (DROP (LENGTH es) (TAKE (LENGTH args)
        (cenv.ce_func_param_types (nsid_to_string (NONE,name))))) sh_st2a = (def_ops,sh_st3)` by
    (qpat_assum `sh_def_ops = def_ops` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `!H. dead_lo_ok_mods H (DF H) lo cenv cx` by
    (simp[bodyFullShadowBodyInvTheory.dead_lo_ok_mods_singleton]) >>
  `cenv = cenv with ce_module := NONE` by
    simp[compileEnvTheory.compile_env_component_equality] >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cx tenv ee` by
    (qpat_assum `cenv.ce_modules = [(NONE,tops)]` (fn m =>
       qpat_assum `expr_sim_inv_mods _ cenv cx tenv ee`
         (ACCEPT_TAC o PURE_REWRITE_RULE [m]))) >>
  mp_tac (intcall_args_defaults_stage_setup
    |> Q.INST_TYPE [`:'r` |-> `:'b`]
    |> Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`, `src` |-> `NONE`,
                `caller_src` |-> `NONE`, `caller_tops` |-> `tops`, `vis` |-> `Internal`,
                `supplied_flags` |-> `TAKE (LENGTH (es:expr list)) pvs`,
                `supplied_tys` |-> `TAKE (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
                `flags` |-> `DROP (LENGTH (es:expr list)) pvs`,
                `obs` |-> `gas_explicit marks entry.vs_gas_readings ++ []`,
                `dc` |-> `cenv`, `G` |-> `G1`, `tn` |-> `tn1`]) >>
  (impl_tac >-
    (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
      simp_tac bool_ss [Abbr `cxd`, Abbr `length_skip`, compileEnvTheory.compile_env_accessors]) >>
     first_assum ACCEPT_TAC)) >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  suspend "replay_defaults"
QED

Resume intcall_args_prefix[replay_defaults]:
  qabbrev_tac `after_defaults = \prev dvs.
    bind
      (bind (lift_option_type (bind_arguments (get_tenv cx) args (xs ++ dvs))
                "IntCall bind_arguments") (\penv.
       bind (lift_option_type (evaluate_type (get_tenv cx) ret)
                "IntCall eval ret") (\rtv.
       ignore_bind (lock_if_nr cx nr (is_view_mut mut))
         (bind (push_function (NONE,name) penv cx) (\cxf.
          bind (finally_unless_halt
            (finally
              (try (ignore_bind (eval_stmts cxf ss) (return NoneV)) handle_function)
              (pop_function prev))
            (unlock_if_nr cx nr (is_view_mut mut))) (\rv.
           bind (lift_option_type (safe_cast rtv rv) "IntCall cast ret")
                (\crv. return (Value crv)))))))) f` >>
  qabbrev_tac `next = \dvs src. after_defaults src.scopes dvs src` >>
  `!gs. supplied_tail xs (ee with gas_obs := gs) =
        bind (eval_exprs cxd ds) next (ee with gas_obs := gs)` by
    (`supplied_tail xs = bind get_scopes (\prev.
       bind (finally (ignore_bind (set_scopes [FEMPTY])
               (eval_exprs cxd (DROP length_skip dflts))) (set_scopes prev))
            (after_defaults prev))` by
       simp_tac bool_ss [Abbr `supplied_tail`, Abbr `after_defaults`,
                         Abbr `cxd`, Abbr `length_skip`, bind_assoc] >>
     pop_assum SUBST1_TAC >>
     qpat_assum `!k. (!gs. _ = _) /\ _` (qspec_then `after_defaults` (mp_tac o CONJUNCT1)) >>
     simp_tac bool_ss [Abbr `next`]) >>
  `gas_admissible (bind (eval_exprs cxd ds) next) P ee` by
    (qpat_assum `gas_admissible (bind (eval_exprs cx es) supplied_tail) P es0`
       (mp_then Any mp_tac gas_admissible_bind_tail) >>
     disch_then (qspecl_then [`gas_explicit marks entry.vs_gas_readings`,`xs`,`ee`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `!gs. supplied_tail xs _ = _` (fn th =>
       simp[NoAsms, gasContextTheory.gas_admissible_def, th])) >>
  `gas_admissible (eval_exprs cxd ds)
       (\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)) ee` by
    (qpat_assum `gas_admissible (bind (eval_exprs cxd ds) next) P ee`
       (mp_then Any mp_tac slice_gas_admissible_bind_head) >>
     disch_then (qspec_then `\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)` mp_tac) >>
     qpat_assum `!e. P (INR e) ==> expr_vv_res_ok (INR e)` (fn th => simp[NoAsms,th])) >>
  `!dvs. storage_trace_frame (next dvs)` by
    (`!prev dvs. storage_trace_frame (after_defaults prev dvs)` by
       (qunabbrev_tac `after_defaults` >> rpt gen_tac >> BETA_TAC >>
        irule intcall_after_defaults_storage_trace_frame >> first_assum ACCEPT_TAC) >>
     simp_tac bool_ss [Abbr `next`, storage_trace_frame_def, evaluation_state_accfupds] >>
     map_every qx_gen_tac [`dvs`,`src`,`obs`] >>
     qpat_assum `!prev dvs. storage_trace_frame (after_defaults prev dvs)`
       (qspecl_then [`src.scopes`,`dvs`] (qspecl_then [`src`,`obs`] ACCEPT_TAC o
          REWRITE_RULE [storage_trace_frame_def]))) >>
  `(gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 (supplied_tail xs) (ee,t,G1,tn1) =
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 (bind (eval_exprs cxd ds) next) (ee,t,G1,tn1))` by
    (irule intcall_args_prefix_source_replay >>
     rpt conj_tac >> (REFL_TAC ORELSE first_assum ACCEPT_TAC)) >>
  pop_assum SUBST1_TAC >>
  `(gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cxd st0 (bind (eval_exprs cxd ds) next) (ee,t,G1,tn1) =
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (bind (eval_exprs cxd ds) next) (ee,t,G1,tn1))` by
    simp[NoAsms, Abbr `cxd`, intcall_args_prefix_stack] >>
  pop_assum (fn th => once_rewrite_tac[GSYM th]) >>
  suspend "defaults_stage_invariants"
QED

Resume intcall_args_prefix[defaults_stage_invariants]:
  (* The stack changes, but compilation and immutable layout stay pinned. *)
  qabbrev_tac `envd = tenv with current_src := NONE` >>
  `body_inv tops ctx cenv cxd` by
    (pure_rewrite_tac[bodySimTheory.body_inv_split_def] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ALOOKUP cxd.sources cxd.txn.target = SOME [(NONE,tops)]` by
    simp[Abbr `cxd`,evaluation_context_accfupds] >>
  `expr_sim_inv cenv cxd envd ee` by
    (mp_tac (Q.INST [`cx` |-> `cxd`, `env` |-> `envd`, `es` |-> `ee`]
        bodyFullPostsModsTheory.expr_sim_inv_mods_singleton) >> simp[]) >>
  `EVERY (\e. expr_body_pre cenv cxd envd e ee) ds` by
    (simp_tac bool_ss [listTheory.EVERY_MEM] >> rpt strip_tac >>
     qpat_assum `!c y e env u. _ ==> expr_body_pre c y env e u` irule >>
     simp[] >>
     qpat_assum `EVERY (\e. expr_body_pre_mods _ _ cxd envd e ee) ds`
       (MATCH_MP_TAC o BETA_RULE o REWRITE_RULE [listTheory.EVERY_MEM]) >>
     first_assum ACCEPT_TAC) >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cxd` by simp[] >>
  `body_exprs_full_ok_mods [(NONE,tops)] [] cxd ds` by
    simp[bodyFullPredsModsTheory.body_expr_full_ok_mods_singleton] >>
  `!H. dead_lo_ok H (DF H) lo cenv cxd` by
    (`cenv.ce_modules = [(NONE,cx_tops cxd)]` by
       (qpat_assum `cx_tops cxd = cx_tops cx` (fn th => pure_rewrite_tac[th]) >> simp[]) >>
     drule_then (fn th =>
       qpat_assum `!H. dead_lo_ok_mods H (DF H) lo cenv cxd`
         (ACCEPT_TAC o PURE_REWRITE_RULE [th]))
       bodyFullShadowBodyInvTheory.dead_lo_ok_mods_singleton) >>
  `LENGTH ds = LENGTH args - LENGTH es` by
    (qpat_assum `ds = DROP length_skip compiled_dflts` SUBST1_TAC >>
     simp[NoAsms, Abbr `length_skip`] >>
     qpat_assum `LENGTH args - LENGTH es <= LENGTH dflts` mp_tac >>
     qpat_assum `LENGTH compiled_dflts = LENGTH dflts` mp_tac >> decide_tac) >>
  `well_typed_expr tenv (Call ann (IntCall abstract (NONE,name)) es dflt)` by
    (drule expr_body_pre_static_facts >> strip_tac >> first_assum ACCEPT_TAC) >>
  `IS_SOME (FLOOKUP tenv.fn_sigs (NONE,name))` by
    (qpat_assum `well_typed_expr tenv (Call _ _ _ _)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[Once well_typed_expr_def, optionTheory.IS_SOME_EXISTS] >> metis_tac[]) >>
  qpat_assum `expr_sim_inv_mods [(NONE,tops)] cenv cx tenv ee`
    (strip_assume_tac o MATCH_MP args_stage_source_typing) >>
  drule_all vyperTypeEvalProofsTheory.callable_body_typing_from_env_consistent >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`env_body`,`ret_tv`,`env_after`]
      (map_every assume_tac o CONJUNCTS))) >>
  `LIST_REL (type_widens_to (get_tenv cx)) (MAP expr_type ds)
      (DROP (LENGTH es) (MAP SND args))` by
    (`LENGTH args - LENGTH es <= LENGTH dflts` by decide_tac >>
     qpat_assum `ds = DROP length_skip compiled_dflts` SUBST1_TAC >>
     simp_tac bool_ss [Abbr `length_skip`] >>
     match_mp_tac (Q.INST [`dflts` |-> `dflts`]
       bodyIntCallSuppliedDefaultsPropsTheory.compiled_defaults_widen) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `get_tenv cxd = get_tenv cx` by
    simp[Abbr `cxd`,vyperTypeEvalProofsTheory.get_tenv_stk_irrelevant] >>
  `!accs v tv. ctor_immutable_kept lo accs cenv cxd s0 tn0 v tv <=>
              ctor_immutable_kept lo accs cenv cx s0 tn0 v tv` by
    (qpat_assum `get_tenv cxd = get_tenv cx` (fn th =>
       simp[NoAsms, ctor_immutable_kept_def, th])) >>
  `ctor_immutable_kept lo (FLAT (MAP (expr_accesses cenv.ce_modules) es))
        cenv cxd s0 tn0 t tn1` by
    (qpat_assum `!accs v tv. ctor_immutable_kept lo accs cenv cxd s0 tn0 v tv <=> _`
       (pure_rewrite_tac o single) >> first_assum ACCEPT_TAC) >>
  `LENGTH (DROP (LENGTH es) pvs) = LENGTH ds /\
   LENGTH (DROP (LENGTH es) (MAP SND args)) = LENGTH ds` by
    (qpat_assum `LENGTH pvs = LENGTH args` mp_tac >>
     qpat_assum `LENGTH ds = LENGTH args - LENGTH es` mp_tac >> simp[NoAsms]) >>
  `LIST_REL (type_widens_to (get_tenv cxd)) (MAP expr_type ds)
      (DROP (LENGTH es) (MAP SND args))` by
    (qpat_assum `get_tenv cxd = get_tenv cx` (PURE_REWRITE_TAC o single) >>
     first_assum ACCEPT_TAC) >>
  `!j. j < LENGTH ds /\ EL j (DROP (LENGTH es) pvs) ==>
       is_word_type (EL j (DROP (LENGTH es) (MAP SND args)))` by
    (qx_gen_tac `j` >> strip_tac >>
     `j + LENGTH es < LENGTH args` by decide_tac >>
     qpat_assum `!i. i < LENGTH args /\ EL i pvs ==> _`
       (qspec_then `j + LENGTH es` mp_tac) >>
     qpat_assum `EL j (DROP (LENGTH es) pvs)` mp_tac >>
     qpat_assum `j + LENGTH es < LENGTH args` mp_tac >>
     qpat_assum `LENGTH pvs = LENGTH args` mp_tac >>
     simp[NoAsms, listTheory.EL_DROP]) >>
  suspend "run_defaults"
QED

Resume intcall_args_prefix[run_defaults]:
  `gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     (cx_tops cxd) cxd st0 (eval_exprs cxd ds) (ee,t,G1,tn1)
     (\H res ee G1 tn1 t.
       intcall_args_stage_post (DF,lo,d,ctx,func,cenv,cxd,envd,
          FLAT (MAP (expr_accesses cenv.ce_modules) es))
          (ds,sa,s0,es0,G0,tn0,st3)
          (DROP (LENGTH es) pvs,DROP (LENGTH es) (MAP SND args),def_ops,
           sup_ops,xs,TAKE (LENGTH es) (MAP SND args),TAKE (LENGTH es) pvs,pin,T,T)
       H res ee G1 tn1 t /\ ghost_sites_placed ctx G1 t)
      (\H res ee gt r. (?err. res = INR err) /\
        expr_exit res r /\ halt_exit H cxd ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s)) /\
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cxd st0 (eval_exprs cxd ds) (ee,t,G1,tn1)` by
    (conj_tac >>> TACS_TO_LT
      [(qpat_assum `cenv.ce_modules = [(NONE,tops)]` (fn m =>
           qpat_assum `cx_tops cxd = cx_tops cx` (fn t =>
             qpat_assum `cx_tops cx = tops` (fn tc =>
               REWRITE_TAC [gasOutcomeFullTheory.gas_outcome_full_singleton_def,t,tc,GSYM m]))) >>
         MATCH_MP_TAC (Q.SPECL [`ds`,`DF`,`lo`,`d`,`ctx`,`shadow_ctx`,`PG`,
           `func`,`shadow_func`,`tops`,`cenv`,`cxd`,`envd`,`st0`,`sa`,`s0`,`es0`,`G0`,`tn0`,
           `FLAT (MAP (expr_accesses cenv.ce_modules) es)`,`st2a`,`st3`,`sh_st2a`,`sh_st3`,`ee`,`t`,`G1`,`tn1`,
           `DROP (LENGTH (es:expr list)) pvs`,`DROP (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
           `def_ops`,`sup_ops`,`ws1`,`xs`,`TAKE (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
           `TAKE (LENGTH (es:expr list)) pvs`,`pin`,`T`,`T`,
           `\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)`]
           (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`] intcall_args_stage_left_outcome))),
       MATCH_MP_TAC (Q.SPECL [`ds`,`DF`,`lo`,`d`,`ctx`,`shadow_ctx`,`PG`,
           `func`,`shadow_func`,`tops`,`cenv`,`cxd`,`envd`,`st0`,`sa`,`s0`,`es0`,`G0`,`tn0`,
           `FLAT (MAP (expr_accesses cenv.ce_modules) es)`,`st2a`,`st3`,`sh_st2a`,`sh_st3`,`ee`,`t`,`G1`,`tn1`,
           `DROP (LENGTH (es:expr list)) pvs`,`DROP (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
           `def_ops`,`sup_ops`,`ws1`,`xs`,`TAKE (LENGTH (es:expr list)) (MAP SND (args:(string # type) list))`,
           `TAKE (LENGTH (es:expr list)) pvs`,`pin`,`T`,`T`,
           `\r:value list + exception. !err. r = INR err ==> expr_vv_res_ok (INR err)`]
           intcall_stage_list_prefix)] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE
       simp_tac bool_ss [Abbr `envd`, listTheory.APPEND, combinTheory.K_THM]) >>
     (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
     TRY (qmatch_goalsub_rename_tac `EVERY _ (DROP _ _)` >>
          irule rich_listTheory.EVERY_DROP >> first_assum ACCEPT_TAC >> NO_TAC) >>
     TRY (qmatch_goalsub_rename_tac `vv_type _ = lowered_value_type _ _` >>
          MATCH_ACCEPT_TAC (Q.GENL [`e`,`dty`,`esi`,`si`,`vv`,`sm`]
             intcall_args_aggregate_physical_type_mods) >> NO_TAC) >>
     TRY (qpat_assum `body_inv tops ctx cenv cxd` (fn inv =>
          MATCH_ACCEPT_TAC (Q.GENL [`e`,`dty`,`ee`,`ci`,`vv`,`cm`]
            (SIMP_RULE bool_ss [inv]
              (Q.INST [`cx` |-> `cxd`] intcall_args_aggregate_physical_type)))) >> NO_TAC) >>
     qpat_assum `get_tenv cxd = get_tenv cx` (fn th => pure_rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  irule gas_prefix_full_bind_path >>
  qpat_assum `gas_outcome_full F _ _ _ _ (eval_exprs cxd ds) _ _ _` (irule_at Any) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC) >>
  simp[NoAsms,evaluate_storage_trace_frame,evaluate_requests_outcomes_frame,
       GSYM quantHeuristicsTheory.ISR_exists] >>
  map_every qx_gen_tac [`dm`,`dvs`,`ed`,`Gd`,`tnd`,`u`] >> strip_tac >>
  `valid_horizon cxd st0 (storage_trace_horizon ed.storage_trace) ed.storage_trace` by
    (qpat_assum `storage_trace_domain cxd st0 ed.storage_trace`
       (ACCEPT_TAC o REWRITE_RULE [storage_trace_domain_def])) >>
  qpat_assum `!H. valid_horizon cxd _ H _ ==> intcall_args_stage_post _ _ _ H _ _ _ _ _ /\ _`
    (drule_then (strip_assume_tac o SIMP_RULE bool_ss
       [intcall_args_stage_post_def, listTheory.APPEND, sumTheory.INL_11, UNWIND_THM2])) >>
  rename1 `eval_operands (sup_ops ++ def_ops) u = SOME wd` >>
  `!H. valid_horizon cxd st0 H ed.storage_trace ==>
    stmt_state_rel H ctx func cenv cxd ed u /\
    storage_well_formed_on cxd ed (FST H) /\
    ghost_inv_at (DF H) lo d cenv cxd ed Gd tnd u` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon cxd _ H _ ==> intcall_args_stage_post _ _ _ H _ _ _ _ _ /\ _`
       (drule_then (strip_assume_tac o SIMP_RULE bool_ss
         [intcall_args_stage_post_def,listTheory.APPEND,sumTheory.INL_11,UNWIND_THM2])) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `gas_admissible (next dvs) P ed` by
    (qpat_assum `gas_admissible (bind (eval_exprs cxd ds) next) P ee`
       (mp_then Any mp_tac gas_admissible_bind_tail) >>
     disch_then (qspecl_then [`gas_explicit dm t.vs_gas_readings`,`dvs`,`ed`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     simp[NoAsms,gasContextTheory.gas_admissible_def]) >>
  suspend "entry_data"
QED

Resume intcall_args_prefix[entry_data]:
  `int_calls_exprs ds = int_calls_exprs (DROP length_skip dflts)` by
    (qpat_assum `ds = DROP length_skip compiled_dflts` (pure_rewrite_tac o single) >>
     qpat_assum `!k. int_calls_exprs (DROP k compiled_dflts) = _`
       (qspec_then `length_skip` ACCEPT_TAC)) >>
  `contract_inv [(NONE,tops)] [] ctx cenv cx` by
    (drule_then ACCEPT_TAC bodySimTheory.body_inv_contract) >>
  `get_module_code cx NONE = SOME tops` by
    (drule bodyInvCodePropsTheory.contract_inv_module_codes >>
     disch_then (qspec_then `NONE` SUBST1_TAC) >> simp[]) >>
  `ctor_immutable_kept lo
     (expr_accesses cenv.ce_modules (Call NoneT (IntCall abstract (NONE,name)) es NONE))
     cenv cx s0 tn0 u tnd` by
    (irule ctor_immutable_kept_accesses_mono >>
     qexists_tac `FLAT (MAP (expr_accesses cenv.ce_modules) es) ++
                   FLAT (MAP (expr_accesses cenv.ce_modules) ds)` >>
     reverse conj_tac >-
       (qpat_assum `!accs v tv. ctor_immutable_kept lo accs cenv cxd s0 tn0 v tv <=> _`
          (fn frame => qpat_assum `ctor_immutable_kept lo _ cenv cxd s0 tn0 u tnd`
            (ACCEPT_TAC o PURE_REWRITE_RULE [frame]))) >>
     qpat_assum `cenv.ce_modules = [(NONE,tops)]` (pure_rewrite_tac o single) >>
     MATCH_MP_TAC (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`,
       `src` |-> `NONE`, `n` |-> `length_skip`, `env` |-> `envd`,
       `cxd` |-> `cxd`, `ee` |-> `ee`, `ctx` |-> `ctx`, `cenv` |-> `cenv`,
       `cx` |-> `cx`, `mut` |-> `mut`, `nr` |-> `nr`, `args` |-> `args`,
       `dflts` |-> `dflts`, `ret` |-> `ret`, `ss` |-> `ss`]
       intcall_args_accesses_subset) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `ds = omitted_defaults cenv (nsid_to_string (NONE,name)) (LENGTH es)` by
    (qpat_assum `ds = DROP _ compiled_dflts` (once_rewrite_tac o single) >>
     qpat_assum `omitted_defaults _ _ _ = DROP _ compiled_dflts`
       (once_rewrite_tac o single) >> REFL_TAC) >>
  `well_typed_exprs envd ds` by
    (pure_rewrite_tac[constSubstCorrectTheory.frame_well_typed_exprs_every, listTheory.EVERY_MEM] >>
     gen_tac >> disch_tac >>
     irule expr_body_pre_mods_well_typed >> qexistsl_tac [`cenv`,`cxd`,`ee`,`[(NONE,tops)]`] >>
     qpat_assum `EVERY (\e. expr_body_pre_mods _ _ cxd envd e ee) ds`
       (MATCH_MP_TAC o BETA_RULE o REWRITE_RULE [listTheory.EVERY_MEM]) >>
     first_assum ACCEPT_TAC) >>
  `gas_admissible (\src. after_defaults src.scopes dvs src) P ed` by
    (qpat_assum `gas_admissible (next dvs) P ed` mp_tac >>
     simp_tac bool_ss [Abbr `next`]) >>
  `expr_sim_inv_mods [(NONE,tops)] cenv cxd envd ed` by
    (qpat_assum `cenv.ce_modules = [(NONE,tops)]` (fn m =>
       qpat_assum `expr_sim_inv_mods cenv.ce_modules cenv cxd envd ed`
         (ACCEPT_TAC o PURE_REWRITE_RULE [m]))) >>
  `0 < rc' \/ 0 < rbs ==> ?rb q (w:bytes32).
       compile_alloc_buffer (if 0 < rc' then 32 * rc' else rbs) sa = (rb,st2) /\
       rb.buf_operand = Var q /\ rb.buf_size = (if 0 < rc' then 32 * rc' else rbs) /\
       pin = SOME (q,w2n w,(if 0 < rc' then 32 * rc' else rbs))` by
    (qpat_assum `0 < rc' \/ 0 < rbs ==> ?rb q w. compile_alloc_buffer buf_n sa = (rb,st2) /\ _`
       (fn bufrun => qpat_assum `buf_n = (if _ then _ else _)`
         (fn size => ACCEPT_TAC (PURE_REWRITE_RULE [size] bufrun)))) >>
  qpat_assum `cenv = cenv with ce_module := NONE` (fn eq =>
    mp_tac (intcall_args_after_defaults_data
      |> Q.INST_TYPE [`:'a` |-> `:'b`, `:'b` |-> `:'a`]
      |> Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`, `src` |-> `NONE`,
           `caller_src` |-> `NONE`, `caller_tops` |-> `tops`, `vis` |-> `Internal`,
           `rtv` |-> `ret_tv`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
           `ilabel` |-> `internal_fn_label (cenv.ce_func_ids (nsid_to_string (NONE,name)))
               (nsid_to_string (NONE,name)) (cenv.ce_func_param_types (nsid_to_string (NONE,name)))
               cenv.ce_is_ctor`]
      |> PURE_REWRITE_RULE [listTheory.APPEND, GSYM eq,
                           GSYM bodyIntCallSeamsTheory.intcall_rest_singleton_def])) >>
  (impl_tac >-
    (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC ORELSE
      simp_tac bool_ss [Abbr `cxd`,Abbr `envd`,Abbr `length_skip`,Abbr `after_defaults`]) >>
     first_assum (ACCEPT_TAC o BETA_RULE))) >>
  disch_then (qx_choosel_then [`penv`,`rtv`] (map_every assume_tac o CONJUNCTS)) >>
  `!H. valid_horizon cx st0 H ed.storage_trace ==>
    intcall_entry_full (DF,lo,d) H tops ctx func cenv cx tenv name es sa sm
      vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) ed.scopes penv rtv
      (ed with scopes := [penv]) u Gd tnd` by
    (drule_all_then (fn th =>
       qpat_assum `!H. _ ==> intcall_entry_full_mods _ H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gd tnd`
         (ACCEPT_TAC o PURE_REWRITE_RULE [th]))
       bodyFullIntCallDefsTheory.intcall_entry_full_mods_singleton) >>
  suspend "invoke"
QED

Resume intcall_args_prefix[invoke]:
  qunabbrev_tac `next` >>
  BETA_TAC >>
  `(gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cxd st0 (\src. after_defaults src.scopes dvs src) (ed,u,Gd,tnd) =
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (\src. after_defaults src.scopes dvs src) (ed,u,Gd,tnd))` by
    simp[NoAsms,Abbr `cxd`,intcall_args_prefix_stack] >>
  pop_assum (fn th => pure_once_rewrite_tac[th]) >>
  Cases_on `lock_if_nr cx nr (is_view_mut mut) ed` >>
  rename1 `lock_if_nr cx nr (is_view_mut mut) ed = (result,locked)` >>
  Cases_on `result`
  >- (rename1 `lock_if_nr _ _ _ _ = (INL unit,locked)` >>
      Cases_on `unit` >>
      `(gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          cx st0 (\src. after_defaults src.scopes dvs src) (ed,u,Gd,tnd) =
        gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          cx st0 (bind (intcall_rest cx name mut nr ss ed.scopes rtv) f)
          (ed with scopes := [penv],u,Gd,tnd))` by
        (irule intcall_args_prefix_source_replay >>
         simp_tac bool_ss [evaluation_state_accfupds] >>
         qpat_assum `!other. (INL (),locked) = (INL (),other) ==> _`
           (qspec_then `locked` mp_tac) >>
         simp_tac bool_ss []) >>
      pop_assum SUBST1_TAC >>
      qpat_assum `!v m prev penv rtv es1 t G tn. _ ==> gas_prefix_full _ _ _ _ _`
        (qspecl_then [`vv`,`sm`,`ed.scopes`,`penv`,`rtv`,
                      `ed with scopes := [penv]`,`u`,`Gd`,`tnd`] mp_tac) >>
      simp_tac bool_ss [evaluation_state_accfupds] >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
  rename1 `lock_if_nr _ _ _ _ = (INR err,failed)` >>
  irule intcall_args_failed_lock_prefix >>
  qpat_assum `lock_if_nr cx nr _ ed = (INR err,failed)` (irule_at Any) >>
  simp_tac bool_ss [evaluation_state_accfupds] >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE ALL_TAC)
  >- (qpat_assum `!dvs. storage_trace_frame ((\dvs src. _) dvs)`
        (qspec_then `dvs` (ACCEPT_TAC o BETA_RULE))) >>
  qpat_assum `!e s. (INR err,failed) = (INR e,s) ==> _`
    (qspecl_then [`err`,`failed`] mp_tac) >>
  simp_tac bool_ss []
QED

Finalise intcall_args_prefix
