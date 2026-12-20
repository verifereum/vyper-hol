Theory bodyFullIntCallReturnUnwrap
Ancestors
  bodyFullIntCallDefs bodyIntCallSeams bodyFullUnwrap gasOutcomeFullCompose
  bodyFullOfVV bodyFullPreds bodySimFull gasShadowCompile exprSimMemorySource
  aggregateEvaluatedLayout bodyFullIntCallReturnTyping
  exprLoweringProps loweringPosts bodyFullHashKeccakFixed compileEnv context vyperTypeSystem
  vyperAST vyperInterpreter vyperState venomState
  bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] bodyFullPostsMods[qualified]
  gasOutcomeFullBindMods gasExemptCertMods[qualified] bodyIntCallRestReadMods
  bodyFullAssignImmutableFrontier bodySimFullMainWidenedFacts[qualified]

val _ = Parse.hide "body";

Theorem intcall_return_unwrap_kept:
  !kept DF lo d ctx shadow_ctx PG func shadow_func mods exps caller_src caller_tops
   src callee_tops vis cenv cx tenv ty ann name
   es dflt es0 st0 sa sm shadow_sa shadow_sm vv s0 G0 tn0 mut nr args ret ss
   rr prev penv rtv es1 t G tn rc rbs pvs dflts abstract.
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods caller_src caller_tops cenv cx) /\
  ALOOKUP mods src = SOME callee_tops /\
  expr_body_pre_mods mods cenv cx tenv (Call ann (IntCall abstract (src,name)) es dflt) es0 /\
  lookup_callable_function cx.in_deploy name callee_tops = SOME (mut,nr,args,dflts,ret,ss) /\
  (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) callee_tops /\
  compile_expr cenv ty (Call ann (IntCall abstract (src,name)) es dflt) sa = (vv,sm) /\
  compile_expr (gas_shadow_env T cenv) ty
    (gas_shadow_expr (Call ann (IntCall abstract (src,name)) es dflt)) shadow_sa = (vv,shadow_sm) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    intcall_entry_full_mods (DF,lo,d) H mods src callee_tops ctx func cenv cx tenv name es
      sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn) /\
  (?H. valid_horizon cx st0 H es1.storage_trace) /\
  cenv.ce_func_info (nsid_to_string (src,name)) = (rc,rbs,pvs) /\
  (!s tn u tu. kept s tn /\
    (!off len. off + len <= lo ==>
      mem_bytes_at off len u.vs_memory = mem_bytes_at off len s.vs_memory) /\
    (!i. i < lo /\ i IN tu.t_mem ==> i IN tn.t_mem) ==> kept u tu) /\
  (fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0 (intcall_rest_at cx src name mut nr ss prev rtv) (es1,t,G,tn)
      (\H res ee G tn t'. kept t' tn /\ ?tv. res = INL tv /\
        vv_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
          es0 sa sm s0 ee tv vv t' /\
        vv_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
          (lowered_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ee tv vv t' /\
        t'.vs_current_bb = sm.cs_current_bb /\ t'.vs_inst_idx = LENGTH sm.cs_current_insts /\
        ghost_sites_placed ctx G t' /\
        alloca_history func t' /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\ s0.vs_alloca_next <= t'.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
        ptr_vv_ok cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) tv vv ee G tn t' /\
        (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          ?val. read_result cx tv ee = (INL val,ee) /\
            !rt w. evaluate_type (get_tenv cx) (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) = SOME rt /\
              eval_operand (vv_operand vv) t' = SOME w ==>
              w2n w + type_memory_size rt <= lo /\
              (!mem. mem_agree_outside tn.t_mem t'.vs_memory mem ==> val_in_memory rt val (w2n w) mem)) /\
        (!ty' op. vv = StackValue ty' op /\ ~is_word_type (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
          ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
        (!ty' p. vv = LocatedValue ty' p /\ p.ptr_location = LocMemory ==>
          ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) p.ptr_operand G t') /\
        ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))) ==>
  !op sb shadow_sb.
    unwrap_value cenv vv sm = (op,sb) /\
    unwrap_value cenv vv shadow_sm = (op,shadow_sb) /\
    gas_shadow_state sb shadow_sb /\ fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\
    gas_admissible (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx)) expr_res_ok es1 ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0
      (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx)) (es1,t,G,tn)
      (\H res ee G tn t'. kept t' tn /\ ?v. res = INL v /\
        expr_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
          es0 sa sb s0 ee v op t' /\
        expr_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op t' /\
        t'.vs_current_bb = sb.cs_current_bb /\ t'.vs_inst_idx = LENGTH sb.cs_current_insts /\
        ghost_sites_placed ctx G t' /\
        alloca_history func t' /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\ s0.vs_alloca_next <= t'.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
        ptr_val_ok cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op G tn t' /\
        (~is_word_type (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
          ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
        ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
  qpat_x_assum `?H. valid_horizon _ _ H es1.storage_trace`
    (qx_choose_then `H` assume_tac) >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `compile_expr cenv ty (Call _ _ _ _) sa = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.compile_expr_extends) >>
  qpat_assum `unwrap_value cenv vv sm = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.unwrap_value_extends) >>
  qpat_assum `compile_expr _ _ (gas_shadow_expr _) _ = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.compile_expr_extends) >>
  qpat_assum `unwrap_value _ _ shadow_sm = _`
    (strip_assume_tac o MATCH_MP exprSimUnwrapTheory.unwrap_value_extends) >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    (qspecl_then [`sa`,`sm`,`sb`,`func`] mp_tac fragExecTheory.fn_has_code_split >> simp[]) >>
  `fn_has_code shadow_sa shadow_sm shadow_func` by
    (qspecl_then [`shadow_sa`,`shadow_sm`,`shadow_sb`,`shadow_func`] mp_tac
       fragExecTheory.fn_has_code_split >> simp[]) >>
  qpat_x_assum `fn_has_code sa sm func /\ _ ==> _` mp_tac >>
  (impl_tac >- simp[]) >> strip_tac >>
  `evaluate_type (get_tenv cx) ret = SOME rtv` by
    (qpat_assum `!H. valid_horizon _ _ H es1.storage_trace ==> _`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     pure_rewrite_tac[intcall_entry_full_mods_def] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` >>
  irule gas_outcome_full_mods_bind_all >> rpt conj_tac
  >~ [`storage_trace_frame (intcall_rest_at _ _ _ _ _ _ _ _)`]
  >- simp[intcall_rest_at_storage_trace_frame]
  >~ [`!v. storage_trace_frame (read_result cx v)`]
  >- simp[vyperStorageTraceTheory.storage_trace_frame_read_result]
  >~ [`gas_marked_exec _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> drule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_result >> simp[] >>
      disch_then irule >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ _ _ _ _ _`]
  >- (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_result >> first_assum ACCEPT_TAC) >>
  qexists `\H res ee G tn t. childQ H res ee G tn t /\ ee.gas_obs = [] /\ ~t.vs_halted` >>
  reverse conj_tac
  >- (irule gas_outcome_full_mods_post_source >> first_assum (irule_at Any) >>
      simp[Abbr `childR`] >> rpt strip_tac >> Cases_on `res`
      >- (Cases_on `r` >> fs[exprSimDefsTheory.expr_exit_def]) >>
      qpat_x_assum `halt_exit _ _ _ (INR _) r` mp_tac >>
      qpat_x_assum `expr_exit (INR _) r` mp_tac >>
      Cases_on `r` >> Cases_on `y` >>
      simp[exprSimDefsTheory.expr_exit_def, exprSimDefsTheory.halt_exit_def] >>
      rename1 `expr_exit (INR (Error err)) _ ==> _` >>
      Cases_on `err` >> simp[exprSimDefsTheory.expr_exit_def]) >>
  suspend "read"
QED

Resume intcall_return_unwrap_kept[read]:
  qx_genl_tac [`marks`,`res`,`ee`,`G1`,`tn1`,`s`] >> BETA_TAC >> strip_tac >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ childQ childR` kall_tac >>
  qpat_x_assum `Abbrev (childR = _)` kall_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace) ee.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _ /\ _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  qunabbrev_tac `childQ` >> disch_then (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `vis = Internal \/ _` kall_tac >>
  gvs[Excl "post_value_type_def"] >>
  qpat_assum `!tail. intcall_rest_at _ _ _ _ _ _ _ _ _ = _`
    (qspec_then `[]` (assume_tac o SIMP_RULE (srw_ss()) [listTheory.APPEND_NIL])) >>
  `ee with gas_obs := [] = ee` by
    simp[vyperStateTheory.evaluation_state_component_equality] >>
  drule_all intcall_rest_at_read_post_typed >> strip_tac >>
  `!v. read_result cx tv ee = (INL v,ee) ==> value_has_type rt v` by
    (rpt strip_tac >>
     qpat_assum `!prev start tv ee v. _` (qspecl_then [`prev`, `es1 with gas_obs := gas_explicit marks t.vs_gas_readings`] mp_tac) >>
     simp[]) >>
  drule_then assume_tac body_post_type_allocation_bound_mods >>
  drule_all local_ptrs_reserved_next_var >> strip_tac >>
  `!x. vv_operand vv = Var x ==> not_fresh_at sm x` by
    metis_tac[cj 1 exprOperandVarTheory.compiler_compile_var] >>
  `!HH. valid_horizon cx st0 HH ee.storage_trace ==>
     vv_post HH ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
       es0 sa sm s0 ee tv vv s /\ ghost_inv_at (DF HH) lo d cenv cx ee G1 tn1 s` by
    (gen_tac >> strip_tac >>
     qpat_assum `!HH. valid_horizon _ _ HH ee.storage_trace ==> vv_post_mods _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `HH` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     (reverse conj_tac >- first_assum ACCEPT_TAC) >>
     irule intcall_return_vv_post >>
     first_assum (irule_at Any) >> first_assum (irule_at Any) >> qexists `exps` >> simp[]) >>
  `MAP FDOM es0.scopes = MAP FDOM ee.scopes` by
    (qpat_assum `!HH. valid_horizon _ _ HH ee.storage_trace ==> vv_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     pure_rewrite_tac[vv_post_def, locals_kept_def] >>
     strip_tac >> sym_tac >> first_assum ACCEPT_TAC) >>
  qmatch_asmsub_abbrev_tac `compile_expr cenv ty call sa = (vv,sm)` >>
  mp_tac (Q.INST [`sb` |-> `sm`, `sc` |-> `sb`, `e` |-> `call`,
      `G` |-> `G1`, `tn` |-> `tn1`, `Gi` |-> `G0`, `ti` |-> `tn0`, `es` |-> `es0`,
      `rty` |-> `rt`, `explicit` |-> `gas_explicit_sites ctx shadow_ctx`]
      (SPEC_ALL unwrap_value_origin_ptr_lo_frame)) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp[Excl "post_value_type_def", arithmeticTheory.ADD_COMM] >>
      disch_then (fn location =>
        qpat_assum `cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==> _`
          (qx_choose_then `decoded` strip_assume_tac o C MATCH_MP location)) >>
      qexists_tac `decoded` >> simp[] >>
      qpat_assum `!rt w. evaluate_type (get_tenv cx) (post_value_type cenv call) = SOME rt /\ _ ==> _`
        (qspec_then `rt` mp_tac) >>
      simp[Excl "post_value_type_def", arithmeticTheory.ADD_COMM]) >>
  disch_then (qx_choosel_then [`v`,`z`,`G'`,`tn'`] strip_assume_tac) >>
  `kept z tn'` by
    (first_assum irule >> qexistsl_tac [`s`,`tn1`] >> simp[]) >>
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl_tac [`G'`,`ee`,`INL v`,`z`,`tn'`] >>
  conj_tac >- (drule read_result_gas_obs >> simp[]) >>
  qx_gen_tac `HH` >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> gas_origin_ptr_path F _ _ _ _ /\ _`
    (qspec_then `HH` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  simp[bodyFullPostsModsTheory.linked_expr_post] >>
  `stmt_state_rel HH ctx func cenv cx ee z` by fs[expr_post_def] >>
  drule stmt_state_rel_allocas_below_fmp >> simp[]
QED

Finalise intcall_return_unwrap_kept

Theorem intcall_return_unwrap:
  !DF lo d ctx shadow_ctx PG func shadow_func mods exps caller_src caller_tops
   src callee_tops vis cenv cx tenv ty ann name
   es dflt es0 st0 sa sm shadow_sa shadow_sm vv s0 G0 tn0 mut nr args ret ss
   rr prev penv rtv es1 t G tn rc rbs pvs dflts abstract.
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods caller_src caller_tops cenv cx) /\
  ALOOKUP mods src = SOME callee_tops /\
  expr_body_pre_mods mods cenv cx tenv (Call ann (IntCall abstract (src,name)) es dflt) es0 /\
  lookup_callable_function cx.in_deploy name callee_tops = SOME (mut,nr,args,dflts,ret,ss) /\
  (vis = Internal \/ (cx.in_deploy /\ src <> NONE /\ vis = Deploy)) /\
  MEM (FunctionDecl vis mut nr rr name args dflts ret ss) callee_tops /\
  compile_expr cenv ty (Call ann (IntCall abstract (src,name)) es dflt) sa = (vv,sm) /\
  compile_expr (gas_shadow_env T cenv) ty
    (gas_shadow_expr (Call ann (IntCall abstract (src,name)) es dflt)) shadow_sa = (vv,shadow_sm) /\
  gas_shadow_state sa shadow_sa /\ gas_shadow_state sm shadow_sm /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s0) /\
    (!fn inst s. frag_reachable ctx func s0 fn inst s ==> dalloca_fmp_headroom inst s) /\
  (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
    intcall_entry_full_mods (DF,lo,d) H mods src callee_tops ctx func cenv cx tenv name es
      sa sm vv s0 es0 G0 tn0 (mut,nr,args,ret,ss,rr) prev penv rtv es1 t G tn) /\
  (?H. valid_horizon cx st0 H es1.storage_trace) /\
  cenv.ce_func_info (nsid_to_string (src,name)) = (rc,rbs,pvs) /\
  (fn_has_code sa sm func /\ fn_has_code shadow_sa shadow_sm shadow_func ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0 (intcall_rest_at cx src name mut nr ss prev rtv) (es1,t,G,tn)
      (\H res ee G tn t'. ?tv. res = INL tv /\
        vv_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
          es0 sa sm s0 ee tv vv t' /\
        vv_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt))
          (lowered_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ee tv vv t' /\
        t'.vs_current_bb = sm.cs_current_bb /\ t'.vs_inst_idx = LENGTH sm.cs_current_insts /\
        ghost_sites_placed ctx G t' /\
        alloca_history func t' /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\ s0.vs_alloca_next <= t'.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
        ptr_vv_ok cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) tv vv ee G tn t' /\
        (cenv.ce_is_ctor /\ vv_location vv = SOME LocCode ==>
          ?val. read_result cx tv ee = (INL val,ee) /\
            !rt w. evaluate_type (get_tenv cx) (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) = SOME rt /\
              eval_operand (vv_operand vv) t' = SOME w ==>
              w2n w + type_memory_size rt <= lo /\
              (!mem. mem_agree_outside tn.t_mem t'.vs_memory mem ==> val_in_memory rt val (w2n w) mem)) /\
        (!ty' op. vv = StackValue ty' op /\ ~is_word_type (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
          ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
        (!ty' p. vv = LocatedValue ty' p /\ p.ptr_location = LocMemory ==>
          ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) p.ptr_operand G t') /\
        ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))) ==>
  !op sb shadow_sb.
    unwrap_value cenv vv sm = (op,sb) /\
    unwrap_value cenv vv shadow_sm = (op,shadow_sb) /\
    gas_shadow_state sb shadow_sb /\ fn_has_code sa sb func /\
    fn_has_code shadow_sa shadow_sb shadow_func /\
    gas_admissible (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx)) expr_res_ok es1 ==>
    gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      mods cx st0
      (bind (intcall_rest_at cx src name mut nr ss prev rtv) (read_result cx)) (es1,t,G,tn)
      (\H res ee G tn t'. ?v. res = INL v /\
        expr_post_mods H ctx func cenv cx (Call ann (IntCall abstract (src,name)) es dflt)
          es0 sa sb s0 ee v op t' /\
        expr_store_bound cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op t' /\
        t'.vs_current_bb = sb.cs_current_bb /\ t'.vs_inst_idx = LENGTH sb.cs_current_insts /\
        ghost_sites_placed ctx G t' /\
        alloca_history func t' /\
        (ctx_has_dalloca ctx ==> allocas_below_fmp t') /\ s0.vs_alloca_next <= t'.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee G tn t' /\
        ptr_val_ok cx (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) v op G tn t' /\
        (~is_word_type (post_value_type cenv (Call ann (IntCall abstract (src,name)) es dflt)) ==>
          ptr_buf_ok cenv (Call ann (IntCall abstract (src,name)) es dflt) op G t') /\
        ghost_kept_at lo cenv es0 sa G0 tn0 s0 G tn)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  ACCEPT_TAC
    (SIMP_RULE bool_ss [BETA_THM]
       (Q.SPEC `\(s:venom_state) (tn:taint). T` intcall_return_unwrap_kept))
QED
