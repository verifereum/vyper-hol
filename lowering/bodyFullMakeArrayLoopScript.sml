(* Full-H composition of the MakeArray store loop. *)
Theory bodyFullMakeArrayLoop
Ancestors exprSimDefs[qualified,ignore_grammar]
  bodyFullPreds bodyFullMakeArrayStore exprSimAggregateLoops exprSimAggregateSource
  exprSimWordArgs gasOutcomeFullCompose exprSimSource exprLowering compileEnv
  valueEncoding gasShadowCompileHelpers gasShadowState gasShadow
  gasShadowCompileStmtHelpers gasShadowCompileContext gasShadowCompileConvert
  forPtrAllocationFrame stateRelProj bodyFullIfExpReach
  bodyFullPredsMods[qualified] bodyFullShadowBodyInv[qualified] bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] gasOutcomeFullBindMods[qualified]
  gasExemptCertMods[qualified] bodyFullBopOperandEntry[qualified]
  bodySimStmtFacts[qualified] exprSimAbiDecodeCompose[qualified]
  exprBodyPreProps[qualified]

val _ = Parse.hide "base";

Theorem make_array_loop_full:
  !args tys dtvs off ps sa sb shadow_sa shadow_sb es s G tn.
    (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\ expr_sim_inv_mods mods cenv cx env ebase /\
    csbase.cs_next_id <= aid /\ csbase.cs_next_id <= sa.cs_next_id /\
    csbase.cs_next_var <= sa.cs_next_var /\
    local_ptrs_reserved cenv csbase /\ local_ptrs_reserved cenv sa /\
    ctx_inst_ids_distinct ctx /\ fn_inst_ids_distinct func /\
    gas_shadow_context ctx shadow_ctx /\ gas_shadow_function func shadow_func /\
    MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
    (!fn inst z. frag_reachable ctx func s fn inst z ==> dalloca_fmp_headroom inst z) /\
    (!H. dead_lo_ok H (DF H) lo cenv cx) /\
    (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==>
           not_fresh_at csbase x) /\
    (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==>
           not_fresh_at csbase x) /\
    (!H. valid_horizon cx st0 H ebase.storage_trace ==>
         stmt_state_rel H ctx func cenv cx ebase sbase) /\
    body_const_cells_agree mods cx env es /\
    body_exprs_full_ok_mods mods exps cx args /\
    (!e ee. MEM e args /\ expr_sim_inv_mods mods cenv cx env ee ==>
            expr_body_pre_mods mods cenv cx env e ee) /\
    expr_sim_inv_mods mods cenv cx env es /\
    EVERY (assignable_type (get_tenv cx)) tys /\
    LIST_REL (\ty e. arg_type_fits (expr_type e) ty) tys args /\
    OPT_MMAP (evaluate_type (get_tenv cx)) tys = SOME dtvs /\
    LIST_REL (\ty tv. type_memory_bytes cenv ty = type_memory_size tv) tys dtvs /\
    off + type_memory_size_list dtvs <= cap /\
    ((\cs ee s G tn.
    (?events. ee.storage_trace = ebase.storage_trace ++ events) /\
    ghost_sites_placed ctx G s /\
    FLOOKUP s.vs_allocas aid = SOME (base,cap) /\
    lookup_var q s = SOME (n2w base) /\
    ptr_covers G tn q s cap /\ not_fresh_at cs q /\
    aid < cs.cs_next_id /\ base+cap < dimword (:256) /\
    base+cap <= s.vs_alloca_next /\
    (!name b n. local_region cenv ee.scopes s name b n ==>
                loweringStateRelDefs$regions_disjoint base cap b n) /\
    alloca_history func s /\ sbase.vs_alloca_next <= s.vs_alloca_next /\
    (!a b. FLOOKUP sbase.vs_allocas a = SOME b ==>
           FLOOKUP s.vs_allocas a = SOME b) /\
    MAP FDOM ebase.scopes = MAP FDOM ee.scopes /\
    wb_frame cenv ebase ee csbase sbase s /\
    ghost_kept_at lo cenv ebase csbase Gbase tnbase sbase G tn /\
    return_buf_frame d cenv cs s /\ ~s.vs_halted /\
    s.vs_current_bb = cs.cs_current_bb /\
    s.vs_inst_idx = LENGTH cs.cs_current_insts /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
         stmt_state_rel H ctx func cenv cx ee s /\
         storage_well_formed_on cx ee (FST H) /\
         ghost_inv_at (DF H) lo d cenv cx ee G tn s))) sa es s G tn /\ ((\ps off s tn.
        EVERY (\(rt,v,p,n).
          val_wf rt v /\ val_footprint rt v <= n /\
          base <= p /\ p+n <= base+off /\
          (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
               val_in_memory rt v p m)) ps)) ps off s tn /\
    compile_make_tuple compile_expr cenv args tys (Var q) off sa = (Var q,sb) /\
    compile_make_tuple compile_expr (gas_shadow_env T cenv) (MAP gas_shadow_expr args) tys
      (Var q) off shadow_sa = (Var q,shadow_sb) /\
    gas_shadow_state sa shadow_sa /\ gas_shadow_state sb shadow_sb /\
    fn_has_code sa sb func /\ fn_has_code shadow_sa shadow_sb shadow_func ==>
    gas_outcome_full_mods F
      (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cenv.ce_modules cx st0 (eval_exprs cx args) (es,s,G,tn)
      (\H res ee Gf tnf t.
        ?vs. res = INL vs /\ LIST_REL value_has_type dtvs vs /\
          LIST_REL val_wf dtvs vs /\ expr_sim_inv_mods mods cenv cx env ee /\
          ((\cs ee s G tn.
    (?events. ee.storage_trace = ebase.storage_trace ++ events) /\
    ghost_sites_placed ctx G s /\
    FLOOKUP s.vs_allocas aid = SOME (base,cap) /\
    lookup_var q s = SOME (n2w base) /\
    ptr_covers G tn q s cap /\ not_fresh_at cs q /\
    aid < cs.cs_next_id /\ base+cap < dimword (:256) /\
    base+cap <= s.vs_alloca_next /\
    (!name b n. local_region cenv ee.scopes s name b n ==>
                loweringStateRelDefs$regions_disjoint base cap b n) /\
    alloca_history func s /\ sbase.vs_alloca_next <= s.vs_alloca_next /\
    (!a b. FLOOKUP sbase.vs_allocas a = SOME b ==>
           FLOOKUP s.vs_allocas a = SOME b) /\
    MAP FDOM ebase.scopes = MAP FDOM ee.scopes /\
    wb_frame cenv ebase ee csbase sbase s /\
    ghost_kept_at lo cenv ebase csbase Gbase tnbase sbase G tn /\
    return_buf_frame d cenv cs s /\ ~s.vs_halted /\
    s.vs_current_bb = cs.cs_current_bb /\
    s.vs_inst_idx = LENGTH cs.cs_current_insts /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
         stmt_state_rel H ctx func cenv cx ee s /\
         storage_well_formed_on cx ee (FST H) /\
         ghost_inv_at (DF H) lo d cenv cx ee G tn s))) sb ee t Gf tnf /\ ((\ps off s tn.
        EVERY (\(rt,v,p,n).
          val_wf rt v /\ val_footprint rt v <= n /\
          base <= p /\ p+n <= base+off /\
          (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
               val_in_memory rt v p m)) ps)) ps off t tnf /\
          (!m. mem_agree_outside tnf.t_mem t.vs_memory m ==>
               tuple_in_memory vs dtvs (base+off) m) /\
          (!p n. base+off+type_memory_size_list dtvs <= p /\ p+n <= base+cap ==>
                 mem_bytes_at p n t.vs_memory = mem_bytes_at p n s.vs_memory) /\
          (~EXISTS expr_has_effect args ==>
            (!name b n. local_region cenv es.scopes s name b n ==>
              mem_bytes_at b n t.vs_memory = mem_bytes_at b n s.vs_memory) /\
            !p n. (p+n <= base \/ base+cap <= p) /\
              (!inst b sz. MEM inst (fn_insts func) /\
                inst.inst_opcode = ALLOCA /\ sa.cs_next_id <= inst.inst_id /\
                FLOOKUP t.vs_allocas inst.inst_id = SOME (b,sz) ==>
                loweringStateRelDefs$regions_disjoint p n b sz) ==>
              mem_bytes_at p n t.vs_memory = mem_bytes_at p n s.vs_memory) /\
          ctor_immutable_kept lo (FLAT (MAP (expr_accesses cenv.ce_modules) args))
            cenv cx s tn t tnf)
      (\H res ee gt r. expr_exit res r /\ halt_exit H cx ee res r /\
        (ctx_has_dalloca ctx ==> !s. r = Halt s ==> allocas_below_fmp s))
Proof
  qabbrev_tac `packet = (\cs ee s G tn.
    (?events. ee.storage_trace = ebase.storage_trace ++ events) /\
    ghost_sites_placed ctx G s /\
    FLOOKUP s.vs_allocas aid = SOME (base,cap) /\
    lookup_var q s = SOME (n2w base) /\
    ptr_covers G tn q s cap /\ not_fresh_at cs q /\
    aid < cs.cs_next_id /\ base+cap < dimword (:256) /\
    base+cap <= s.vs_alloca_next /\
    (!name b n. local_region cenv ee.scopes s name b n ==>
                loweringStateRelDefs$regions_disjoint base cap b n) /\
    alloca_history func s /\ sbase.vs_alloca_next <= s.vs_alloca_next /\
    (!a b. FLOOKUP sbase.vs_allocas a = SOME b ==>
           FLOOKUP s.vs_allocas a = SOME b) /\
    MAP FDOM ebase.scopes = MAP FDOM ee.scopes /\
    wb_frame cenv ebase ee csbase sbase s /\
    ghost_kept_at lo cenv ebase csbase Gbase tnbase sbase G tn /\
    return_buf_frame d cenv cs s /\ ~s.vs_halted /\
    s.vs_current_bb = cs.cs_current_bb /\
    s.vs_inst_idx = LENGTH cs.cs_current_insts /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
         stmt_state_rel H ctx func cenv cx ee s /\
         storage_well_formed_on cx ee (FST H) /\
         ghost_inv_at (DF H) lo d cenv cx ee G tn s))` >>
  qabbrev_tac `prefix = (\ps off s tn.
    EVERY (\(rt,v,p,n). val_wf rt v /\ val_footprint rt v <= n /\
      base <= p /\ p+n <= base+off /\
      (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
           val_in_memory rt v p m)) ps)` >>
  Induct_on `args` >- suspend "nil" >>
  rpt gen_tac >> strip_tac >>
  Cases_on `tys` >- gvs[] >> gvs[] >>
  qpat_assum `body_exprs_full_ok_mods mods exps cx (h::args)`
    (strip_assume_tac o REWRITE_RULE[bodyFullPredsModsTheory.body_exprs_full_ok_mods_def]) >>
  rename1 `evaluate_type (get_tenv cx) mty = SOME dtv` >>
  qpat_assum `compile_make_tuple _ _ (h::args) _ _ _ sa = _`
    (strip_assume_tac o MATCH_MP compile_make_tuple_cons) >>
  qpat_assum `compile_make_tuple _ _ (gas_shadow_expr h::_) _ _ _ shadow_sa = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP compile_make_tuple_cons) >>
  suspend "compile_slot"
QED

Resume make_array_loop_full[nil]:
  rpt gen_tac >> simp[Abbr `packet`,Abbr `prefix`] >> strip_tac >>
  Cases_on `tys` >> gvs[] >>
  gvs[compile_make_tuple_def, comp_return_def] >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`G`,`es`,`INL []`,`s`,`tn`] >>
  simp[eval_exprs_nil, wb_frame_gas_obs,
       bodyPtrDefsTheory.ctor_immutable_kept_def,
       exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs,
       fragGasOriginPtrTheory.gas_origin_ptr_path_rules,
       valueEncodingDefsTheory.val_in_memory_def] >> rpt strip_tac
  >~ [`regions_disjoint base cap b n`]
  >- (first_x_assum irule >> goal_assum (drule_at Any))
  >~ [`storage_well_formed_on _ _ _`]
  >- (qpat_x_assum `!H. valid_horizon _ _ H _ ==> _ /\ _ /\ _` drule >>
      simp[bodyPtrDefsTheory.ghost_inv_at_def,
           vyperStorageFootprintTheory.storage_well_formed_on_def,
           oneline vyperStorageBackendTheory.get_storage_def])
  >~ [`ghost_inv_at _ _ _ _ _ _ _ _ _`]
  >- (qpat_x_assum `!H. valid_horizon _ _ H _ ==> _ /\ _ /\ _` drule >> strip_tac >>
      gvs[bodyPtrDefsTheory.ghost_inv_at_def] >> first_assum ACCEPT_TAC)
  >> (qpat_x_assum `!H. valid_horizon _ _ H _ ==> _ /\ _ /\ _` drule >>
      simp[bodyPtrDefsTheory.ghost_inv_at_def,
           fragGasOriginPtrTheory.gas_origin_ptr_path_rules])
QED

Resume make_array_loop_full[compile_slot]:
  `vv = vv' /\ gas_shadow_state sm sm'` by
    (`gas_shadow_compiles (compile_expr cenv (expr_type h) h)
        (compile_expr (gas_shadow_env T cenv) (expr_type h) (gas_shadow_expr h))` by
       irule gas_shadow_stmt_compile_expr_env >>
     pop_assum (qspecl_then [`sa`,`shadow_sa`] mp_tac o
                REWRITE_RULE [gas_shadow_compiles_def]) >> simp[]) >> gvs[] >>
  `dst = dst' /\ gas_shadow_state sn sn'` by
    (mp_tac (Q.INST [`opc` |-> `ADD`, `ops` |-> `[Var q; Lit (n2w off)]`]
      gas_shadow_compiles_emit_op_same) >>
     rewrite_tac[gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`sm`,`sm'`] mp_tac) >> simp[]) >> gvs[] >>
  `op = op' /\ gas_shadow_state su su'` by
    (mp_tac gasShadowCompileConvertTheory.gas_shadow_compiles_unwrap_value >>
     simp[gas_shadow_compiles_def] >> disch_then drule >> simp[] >> metis_tac[]) >> gvs[] >>
  `gas_shadow_state st st'` by
    (mp_tac (Q.INST [`src` |-> `op`, `dst_ty` |-> `mty`,
        `src_ty` |-> `lowered_value_type cenv h`]
        gas_shadow_compiles_store_memory) >>
     rewrite_tac[gas_shadow_compiles_def] >>
     disch_then (qspecl_then [`su`,`su'`] mp_tac) >> simp[]) >>
  `cs_extends sa sm /\ cs_extends shadow_sa sm'` by
    metis_tac[exprSimUnwrapTheory.compile_expr_extends] >>
  `cs_extends sm sn /\ cs_extends sm' sn'` by
    (mp_tac (cj 2 fragExecTheory.cs_appends_emit_helpers) >>
     simp[fragExecTheory.cs_appends_def] >> metis_tac[]) >>
  `cs_extends sn su /\ cs_extends sn' su'` by
    metis_tac[exprSimUnwrapTheory.unwrap_value_extends] >>
  `cs_extends su st /\ cs_extends su' st'` by
    (qpat_assum `compile_store_memory _ _ _ _ _ su = _` mp_tac >>
     qpat_assum `compile_store_memory _ _ _ _ _ su' = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     metis_tac[externalEntryShapeTheory.compile_store_memory_labels,pairTheory.SND]) >>
  `cs_extends sa st /\ cs_extends shadow_sa st'` by
    metis_tac[compileEnvTheory.cs_extends_trans] >>
  `cs_extends st sb /\ cs_extends st' shadow_sb` by
    (mp_tac externalEntryShapeTheory.compile_make_tuple_labels >>
     disch_then (qspecl_then [`compile_expr`,`cenv`,`args`,`t`,`Var q`,
                             `off + type_memory_size dtv`,`st`] mp_tac) >>
     simp[externalEntryShapeTheory.compile_expr_labels] >> strip_tac >>
     mp_tac externalEntryShapeTheory.compile_make_tuple_labels >>
     disch_then (qspecl_then [`compile_expr`,`gas_shadow_env T cenv`,`MAP gas_shadow_expr args`,`t`,`Var q`,
                             `off + type_memory_size dtv`,`st'`] mp_tac) >>
     simp[externalEntryShapeTheory.compile_expr_labels]) >>
  `fn_has_code sa st func /\ fn_has_code st sb func /\
   fn_has_code shadow_sa st' shadow_func /\ fn_has_code st' shadow_sb shadow_func` by
    metis_tac[fragExecTheory.fn_has_code_split] >>
  suspend "slot"
QED

Resume make_array_loop_full[slot]:
  `expr_body_pre_mods mods cenv cx env h es` by metis_tac[] >>
  `gas_admissible (bind (eval_expr cx h) (read_result cx)) expr_res_ok es` by
    drule_then ACCEPT_TAC bodyFullBopOperandEntryTheory.expr_body_pre_mods_value_admissible >>
  mp_tac (Q.INST [`e` |-> `h`, `dty` |-> `mty`,
                   `sb` |-> `st`, `shadow_sb` |-> `st'`]
      make_array_slot_full) >>
  (impl_tac >-
    (qunabbrev_tac `packet` >> qunabbrev_tac `prefix` >>
     simp[comp_bind_def, arithmeticTheory.ADD_COMM] >>
     gvs[typeLayoutPropsTheory.type_memory_size_list_sum] >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ Qslot _` >>
  rewrite_tac[eval_exprs_cons_action] >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all_path >>
  conj_tac >-
    (gen_tac >> BETA_TAC >> irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[cj 6 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_return]) >>
  conj_tac >-
    (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_value >>
     goal_assum (drule_at Any) >> gvs[]) >>
  conj_tac >-
    (rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_value >> simp[]) >>
  conj_tac >-
    (irule vyperStorageTraceTheory.storage_trace_frame_bind_all >>
     simp[cj 5 vyperStorageTraceTheory.evaluate_storage_trace_frame,
          vyperStorageTraceTheory.storage_trace_frame_read_result]) >>
  qexists_tac `Qslot` >>
  reverse conj_tac >- suspend "exit_packet" >>
  suspend "continuation"
QED

Resume make_array_loop_full[exit_packet]:
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  POP_ASSUM_LIST (K all_tac) >>
  qx_genl_tac [`Hexit`,`res_exit`,`ee_exit`,`r_exit`] >>
  Cases_on `res_exit` >- simp[exprSimDefsTheory.expr_exit_INL] >>
  Cases_on `r_exit` >> Cases_on `y` >>
  simp[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  simp[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def]
QED

Resume make_array_loop_full[continuation]:
  qx_genl_tac [`marks`,`res`,`mid`,`G1`,`tn1`,`u1`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace` by
    fs[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> Qslot _ _ _ _ _ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >>
  simp[Abbr `Qslot`] >> strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> gas_origin_ptr_path F _ _ _ _`
    (qspec_then `storage_trace_horizon mid.storage_trace` mp_tac) >> simp[] >> strip_tac >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> irule bodyFullIfExpReachTheory.body_inv_no_phi_mods >>
     goal_assum (drule_at Any) >> metis_tac[]) >>
  `!fn i z. frag_reachable ctx func u1 fn i z ==> dalloca_fmp_headroom i z` by
    (rpt strip_tac >>
     drule bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom >>
     disch_then irule >> rpt conj_tac >> asm_rewrite_tac[] >> metis_tac[]) >>
  qpat_assum `!tail. bind _ _ _ = _`
    (qspec_then `[]` (assume_tac o SRULE [listTheory.APPEND_NIL])) >>
  `expr_body_pre_mods mods cenv cx env h
     (es with gas_obs := gas_explicit marks s.vs_gas_readings)` by
    simp[exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `expr_sim_inv_mods mods cenv cx env mid` by
    (drule_all (REWRITE_RULE [ETA_AX] bodySimStmtFactsTheory.expr_body_pre_eval_mods) >>
     simp[exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs]) >>
  `well_typed_expr env h` by
    (drule exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >> simp[]) >>
  `body_const_cells_agree mods cx env mid` by
    (`body_const_cells_agree mods cx env (mid with gas_obs := [])`
       suffices_by simp[] >>
     irule body_const_cells_agree_expr_read >>
     goal_assum (drule_at Any) >> simp[]) >>
  `body_exprs_full_ok_mods mods exps cx args` by
    (qpat_assum `(?e0 tv e1 e2 v e3. _ /\ _) ==> body_exprs_full_ok_mods mods exps cx args` irule >>
     qpat_assum `bind (eval_expr cx h) (read_result cx) _ = (res,_)` mp_tac >>
     qpat_assum `res = INL v` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[vyperStateTheory.bind_def,AllCaseEqs()] >> rpt strip_tac >> metis_tac[]) >>
  `prefix ((dtv,v,base+off,type_memory_size dtv)::ps)
      (off+type_memory_size dtv) u1 tn1` by
    (simp[Abbr `prefix`, exprSimPropsTheory.val_footprint_le] >>
     qpat_x_assum `prefix ps off u1 tn1` mp_tac >>
     simp[listTheory.EVERY_MEM] >>
     strip_tac >> gen_tac >> PairCases_on `e` >> simp[] >>
     strip_tac >> first_x_assum drule >> simp[]) >>
  suspend "tail_induct"
QED

Resume make_array_loop_full[tail_induct]:
  `sa.cs_next_var <= st.cs_next_var /\ sa.cs_next_id <= st.cs_next_id` by
    (mp_tac (Q.SPECL [`cenv`,`expr_type h`,`h`,`sa`]
       (cj 1 exprLoweringPropsTheory.compile_expr_ci_mono)) >>
     mp_tac (Q.SPECL [`ADD`,`[Var q; Lit (n2w off)]`,`sm`]
       exprLoweringPropsTheory.ci_mono_emit_op) >>
     mp_tac (Q.SPECL [`cenv`,`vv`,`sn`]
       exprLoweringPropsTheory.ci_mono_unwrap_value) >>
     mp_tac (Q.SPECL [`cenv`,`op`,`dst`,`mty`,`lowered_value_type cenv h`,`su`]
       exprLoweringPropsTheory.ci_mono_compile_store_memory) >>
     simp[exprLoweringPropsTheory.ci_mono_def] >> decide_tac) >>
  `local_ptrs_reserved cenv st` by
    metis_tac[exprLoweringPropsTheory.local_ptrs_reserved_next_var] >>
  qpat_assum `!tys dtvs off ps sa sb shadow_sa shadow_sb es s G tn. _`
    (qspecl_then [`t`,`t'`,`off+type_memory_size dtv`,
    `(dtv,v,base+off,type_memory_size dtv)::ps`,`st`,`sb`,`st'`,`shadow_sb`,
    `mid`,`u1`,`G1`,`tn1`] mp_tac) >>
  (impl_tac >- suspend "tail_entry") >>
  disch_then assume_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ (eval_exprs cx args) _ Qtail0 _` >>
  `gas_outcome_full_mods F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    cenv.ce_modules cx st0 (eval_exprs cx args) (mid,u1,G1,tn1)
    (\hh rr fin Gf tf out. Qtail0 hh rr fin Gf tf out /\
      !id entry. FLOOKUP u1.vs_allocas id = SOME entry ==>
        FLOOKUP out.vs_allocas id = SOME entry)
    (\hh rr fin gt r. expr_exit rr r /\ halt_exit hh cx fin rr r /\
      (ctx_has_dalloca ctx ==> !u. r = Halt u ==> allocas_below_fmp u))` by
    (qpat_assum `gas_outcome_full_mods F _ _ _ _ (eval_exprs cx args) _ Qtail0 _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp_tac bool_ss [gasOutcomeFullModsTheory.gas_outcome_full_mods_def] >>
     rpt strip_tac >> qexists_tac `marks`
     >- metis_tac[]
     >- (disj2_tac >> disj1_tac >>
         qexistsl_tac [`res`,`ee`,`r`,`G'`,`tn'`] >> simp[] >>
         rpt strip_tac >> res_tac >> gvs[] >>
         metis_tac[fragGasOriginPtrTheory.gas_origin_ptr_path_projections,
           forPtrAllocationFrameTheory.gas_path_ptr_old_allocations]) >>
     disj2_tac >> disj2_tac >> metis_tac[]) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ (eval_exprs cx args) _ Qtail0 _` kall_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ (eval_exprs cx args) _ Qtail _` >>
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_bind_all >>
  conj_tac >- simp[vyperStorageTraceTheory.storage_trace_frame_return] >>
  conj_tac >-
    (BETA_TAC >> rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_bind_values >>
     goal_assum (drule_at Any) >> gvs[]) >>
  conj_tac >-
    (BETA_TAC >> rpt strip_tac >> irule gasExemptCertModsTheory.gas_exempt_cert_mods_error_values >> simp[]) >>
  conj_tac >- simp[cj 6 vyperStorageTraceTheory.evaluate_storage_trace_frame] >>
  qexists_tac `Qtail` >>
  reverse conj_tac >- suspend "tail_exit" >>
  suspend "tail_return"
QED

Resume make_array_loop_full[tail_entry]:
  simp[] >> rpt conj_tac
  >~ [`!fn inst z. frag_reachable ctx func u1 fn inst z ==> dalloca_fmp_headroom inst z`]
  >- first_assum ACCEPT_TAC >>
  gvs[typeLayoutPropsTheory.type_memory_size_list_sum] >> decide_tac
QED

Resume make_array_loop_full[tail_exit]:
  irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_mono >>
  goal_assum (drule_at Any) >> simp[] >>
  POP_ASSUM_LIST (K all_tac) >>
  qx_genl_tac [`Hexit`,`res_exit`,`ee_exit`,`r_exit`] >>
  Cases_on `res_exit` >- simp[exprSimDefsTheory.expr_exit_INL] >>
  Cases_on `r_exit` >> Cases_on `y` >>
  simp[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >>
  simp[exprSimDefsTheory.expr_exit_def,exprSimDefsTheory.halt_exit_def]
QED

Resume make_array_loop_full[tail_return]:
  qx_genl_tac [`tailmarks`,`tailres`,`ee`,`G2`,`tn2`,`u`] >> BETA_TAC >> strip_tac >>
  `Qtail (storage_trace_horizon ee.storage_trace) tailres ee G2 tn2 u` by
    metis_tac[vyperStorageFootprintTheory.storage_trace_domain_def] >>
  qpat_x_assum `Qtail _ _ _ _ _ _` mp_tac >>
  simp[Abbr `Qtail`,Abbr `Qtail0`] >> strip_tac >>
  disj1_tac >> goal_assum (drule_at Any) >> BETA_TAC >>
  `~u.vs_halted` by
    (Q.UNDISCH_TAC `packet sb ee u G2 tn2` >> simp[Abbr `packet`]) >>
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl_tac [`G2`,`ee`,`INL (v::vs)`,`u`,`tn2`] >>
  simp[vyperStateTheory.return_def,fragGasOriginPtrTheory.gas_origin_ptr_path_rules,
       exprSimHypsDefsTheory.expr_sim_inv_mods_gas_obs] >>
  suspend "tail_post"
QED

Resume make_array_loop_full[tail_post]:
  gen_tac >> disch_tac >> conj_tac
  >- (Q.UNDISCH_TAC `packet sb ee u G2 tn2` >>
      simp[Abbr `packet`,wb_frame_gas_obs] >>
      POP_ASSUM_LIST (K all_tac) >> rpt strip_tac
      >~ [`storage_well_formed_on _ _ _`]
      >- (res_tac >>
          gvs[vyperStorageFootprintTheory.storage_well_formed_on_def,
              oneline vyperStorageBackendTheory.get_storage_def] >> first_assum ACCEPT_TAC)
      >> (res_tac >> gvs[bodyPtrDefsTheory.ghost_inv_at_def,
            vyperStorageFootprintTheory.storage_well_formed_on_def,
            oneline vyperStorageBackendTheory.get_storage_def] >> first_assum ACCEPT_TAC)) >>
  conj_tac
  >- (Q.UNDISCH_TAC `prefix ps off s tn` >>
      Q.UNDISCH_TAC
        `prefix ((dtv,v,base+off,type_memory_size dtv)::ps)
           (off+type_memory_size dtv) u tn2` >>
      simp[Abbr `prefix`] >> POP_ASSUM_LIST (K all_tac) >>
      simp[listTheory.EVERY_MEM,pairTheory.FORALL_PROD] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> simp[Once valueEncodingDefsTheory.val_in_memory_def] >>
      Q.UNDISCH_TAC
        `prefix ((dtv,v,base+off,type_memory_size dtv)::ps)
           (off+type_memory_size dtv) u tn2` >>
      simp[Abbr `prefix`] >> strip_tac >> res_tac) >>
  conj_tac
  >- (simp[typeLayoutPropsTheory.type_memory_size_list_sum] >> first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "tail_pure" >>
  simp[Once listTheory.MAP,Once listTheory.FLAT] >>
  irule bodyPtrDefsTheory.ctor_immutable_kept_append >>
  qexistsl_tac [`u1`,`tn1`] >> asm_rewrite_tac[]
QED

Resume make_array_loop_full[tail_pure]:
  disch_then (CONJUNCTS_THEN assume_tac) >>
  qpat_assum `~expr_has_effect h ==> _` mp_tac >> simp[] >> strip_tac >>
  qpat_assum `EVERY ($~ o expr_has_effect) args ==> _` mp_tac >> simp[] >> strip_tac >>
  Q.UNDISCH_TAC `packet sa es s G tn` >>
  Q.UNDISCH_TAC `packet st mid u1 G1 tn1` >>
  simp[Abbr `packet`] >> strip_tac >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace)
     ebase.storage_trace` by
    metis_tac[gasOutcomeFullTheory.valid_horizon_append] >>
  `stmt_state_rel (storage_trace_horizon mid.storage_trace)
     ctx func cenv cx ebase sbase` by metis_tac[] >>
  `local_ptrs_rel func cenv ebase.scopes sbase` by
    (qpat_assum `stmt_state_rel (storage_trace_horizon mid.storage_trace)
       ctx func cenv cx ebase sbase`
       (mp_then (Pos hd) mp_tac stmt_state_rel_local_ptrs_alloca) >> simp[]) >>
  `!x w. not_fresh_at csbase x /\ lookup_var x sbase = SOME w ==>
     lookup_var x s = SOME w` by
    (Q.UNDISCH_TAC `wb_frame cenv ebase es csbase sbase s` >>
     POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def]) >>
  `!x w. not_fresh_at csbase x /\ lookup_var x sbase = SOME w ==>
     lookup_var x u1 = SOME w` by
    (Q.UNDISCH_TAC `wb_frame cenv ebase mid csbase sbase u1` >>
     POP_ASSUM_LIST (K all_tac) >> simp[loweringPostsTheory.wb_frame_def]) >>
  `!name b n. local_region cenv es.scopes s name b n ==>
     local_region cenv mid.scopes u1 name b n` by
    (rpt strip_tac >>
     `local_region cenv ebase.scopes sbase name b n` by
       (mp_tac (Q.SPECL [`func`,`cenv`,`ebase.scopes`,`sbase`,`csbase`,
           `es.scopes`,`s`,`name`,`b`,`n`]
           exprSimPropsTheory.local_region_frame) >>
        (impl_tac >- simp[]) >> simp[]) >>
     mp_tac (Q.SPECL [`cenv`,`ebase.scopes`,`csbase`,`mid.scopes`,
        `sbase`,`u1`,`name`,`b`,`n`]
        exprSimPropsTheory.local_region_frame_fwd) >>
     (impl_tac >- simp[]) >> simp[]) >>
  conj_tac
  >- (Q.UNDISCH_TAC `!name b n. local_region cenv es.scopes s name b n ==>
        local_region cenv mid.scopes u1 name b n` >>
      Q.UNDISCH_TAC `!name b n. local_region cenv es.scopes s name b n ==>
        mem_bytes_at b n u1.vs_memory = mem_bytes_at b n s.vs_memory` >>
      Q.UNDISCH_TAC `!name b n. local_region cenv mid.scopes u1 name b n ==>
        mem_bytes_at b n u.vs_memory = mem_bytes_at b n u1.vs_memory` >>
      POP_ASSUM_LIST (K all_tac) >> metis_tac[]) >>
  suspend "tail_exterior"
QED

Resume make_array_loop_full[tail_exterior]:
  Q.UNDISCH_TAC `!p n. (n+p <= base \/ base+cap <= p) /\
    (!inst b sz. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
      sa.cs_next_id <= inst.inst_id /\
      FLOOKUP u1.vs_allocas inst.inst_id = SOME (b,sz) ==>
      loweringStateRelDefs$regions_disjoint p n b sz) ==>
    mem_bytes_at p n u1.vs_memory = mem_bytes_at p n s.vs_memory` >>
  Q.UNDISCH_TAC `!p n. (n+p <= base \/ base+cap <= p) /\
    (!inst b sz. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
      st.cs_next_id <= inst.inst_id /\
      FLOOKUP u.vs_allocas inst.inst_id = SOME (b,sz) ==>
      loweringStateRelDefs$regions_disjoint p n b sz) ==>
    mem_bytes_at p n u.vs_memory = mem_bytes_at p n u1.vs_memory` >>
  Q.UNDISCH_TAC `!id entry. FLOOKUP u1.vs_allocas id = SOME entry ==>
    FLOOKUP u.vs_allocas id = SOME entry` >>
  Q.UNDISCH_TAC `sa.cs_next_id <= st.cs_next_id` >>
  POP_ASSUM_LIST (K all_tac) >> disch_tac >> disch_tac >>
  disch_then (fn tail_frame => disch_then (fn head_frame =>
    qx_genl_tac [`p`,`n`] >>
    disch_then (CONJUNCTS_THEN2 assume_tac (fn final_disjoint =>
      `mem_bytes_at p n u.vs_memory = mem_bytes_at p n u1.vs_memory` by
        (irule (Q.SPECL [`p`,`n`] tail_frame) >> reverse conj_tac
         >- first_assum ACCEPT_TAC >>
         rpt gen_tac >> strip_tac >> irule final_disjoint >>
         qexists_tac `inst` >> simp[] >> decide_tac) >>
      `mem_bytes_at p n u1.vs_memory = mem_bytes_at p n s.vs_memory` by
        (irule (Q.SPECL [`p`,`n`] head_frame) >> reverse conj_tac
         >- first_assum ACCEPT_TAC >>
         rpt gen_tac >> strip_tac >> irule final_disjoint >>
         qexists_tac `inst` >> simp[] >> metis_tac[]) >> simp[]))))
QED

Finalise make_array_loop_full
