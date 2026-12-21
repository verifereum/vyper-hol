(* Compose a scoped head, a cleaned body, and the zero-mark backedge over
   the same linked module table. *)
Theory forCapturedStorageStagesMods
Ancestors
  forCapturedStorageLive gasOutcomeFullBindMods gasOutcomeInitialDomainMods
  gasOutcomeIfSuffixMods gasContext gasExemptCertMods bodyFullIfExpReach
  exprSimMemorySource stmtSimForParts stmtSimDefs fragExec fragGasOriginPtr
  vyperStorageTrace vyperStorageFootprint vyperInterpreter vyperState finite_map
  forConsBodyGas bodyFullPredsMods stmtSimForRounds gasOutcomeFullCompose

Theorem for_captured_storage_cons_from_stages_mods_kept:
  ~s.vs_halted /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!f inst u. frag_reachable ctx func s f inst u ==> dalloca_fmp_headroom inst u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,es,G,tn,s)) /\
  gas_admissible (eval_for cx tyv id stmts cur (a::rs)) (stmt_res_ok lctx) es /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (es with gas_obs := gs) =
        (INL T,es with gas_obs := gs)) /\
  (storage_trace_domain cx st0 es.storage_trace ==>
   gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
     (bind (read_result cx a) (push_scope_with_var id tyv)) (es,s,G,tn)
     (\H (res:unit + exception) eb G1 tn1 z.
       res = INL () /\ eb.gas_obs = [] /\
       ?v. eb = es with <| scopes := (FEMPTY |+ (id,
             <|assignable := F; type := tyv; value := v|>)) :: es.scopes;
             gas_obs := [] |> /\ read_result cx a es = (INL v,es) /\
           Entry H (es with gas_obs := []) v k z G1 tn1 /\
           eval_operand bop z = SOME slot /\ op_taint tn1 bop = {})
     (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)) /\
  (!v eb G1 tn1 z.
     eb = es with <| scopes := (FEMPTY |+ (id,
       <|assignable := F; type := tyv; value := v|>)) :: es.scopes;
       gas_obs := [] |> /\ read_result cx a es = (INL v,es) /\ k < len /\
     eval_operand bop z = SOME slot /\ op_taint tn1 bop = {} /\
     (!H. valid_horizon cx st0 H eb.storage_trace ==>
          Entry H (es with gas_obs := []) v k z G1 tn1) /\
     gas_admissible (eval_stmts cx stmts) (stmt_res_ok (InLoop exit incr)) eb /\
     (!f inst u. frag_reachable ctx func z f inst u ==> dalloca_fmp_headroom inst u) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
       (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                     handle_loop_exception) pop_scope) (eb,z,G1,tn1)
       (\H (res:bool + exception) ee G1 tn1 t.
         ee.gas_obs = [] /\ ~t.vs_halted /\
         ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
             (~b ==> Guard ee /\ Keep G1 tn1 t /\ for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
               (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
               (lvo,idx,incr) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G1,tn1,t) /\
               k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts))
       (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)) /\
  (!ee G1 tn1 t.
     k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts /\ Keep G1 tn1 t /\
     (!H. valid_horizon cx st0 H ee.storage_trace ==>
       for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
         (lvo,idx,incr) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G1,tn1,t)) ==>
     ?u G2 tn2. !H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,G1,tn1) [] (OK u,G2,tn2) /\
       for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
         (lvo,idx,cond) (p,dst,nb,sd,stage) (H,SUC k,rs,ee,G2,tn2,u) /\ Keep G2 tn2 u) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (read_result cx a) (\v. ignore_bind (push_scope_with_var id tyv v)
      (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                    handle_loop_exception) pop_scope)))
    (es,s,G,tn)
    (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
          (~b ==> Guard ee /\ Keep G1 tn1 t /\ ?j. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
            (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
            (lvo,idx,cond) (p,dst,nb,sd,stage) (H,j,rs,ee,G1,tn1,t)))
    (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)
Proof
  qabbrev_tac `Live = for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
    (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)` >>
  qabbrev_tac `head = bind (read_result cx a) (push_scope_with_var id tyv)` >>
  qabbrev_tac `clean = finally (try (ignore_bind (eval_stmts cx stmts) (return F))
     handle_loop_exception) pop_scope` >>
  strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ head _ Qhead _` >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ clean _ Qclean _` >>
  `storage_trace_frame head` by
    (simp[Abbr `head`] >> irule storage_trace_frame_bind_all >>
     simp[storage_trace_frame_read_result,storage_trace_frame_state_updates]) >>
  `storage_trace_frame clean` by
    (simp[Abbr `clean`] >> irule storage_trace_frame_finally >>
     simp[storage_trace_frame_pop_scope] >> irule storage_trace_frame_try >>
     simp[storage_trace_frame_loop_handler] >> irule storage_trace_frame_ignore_bind >>
     simp[storage_trace_frame_return, evaluate_storage_trace_frame]) >>
  `bind head (\u:unit. clean) =
    bind (read_result cx a) (\v. ignore_bind (push_scope_with_var id tyv v) clean)` by
    simp[Abbr `head`,bind_assoc,ignore_bind_def] >>
  pop_assum (SUBST1_TAC o SYM) >>
  irule gas_outcome_full_mods_initial_domain >>
  conj_tac >- (irule storage_trace_frame_bind_all >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  irule gas_outcome_full_mods_zero_suffix_mono >>
  qexistsl [`Qclean`,`\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r`] >>
  conj_tac >- simp[] >>
  reverse conj_tac >- suspend "bind_head" >> suspend "increment"
QED

Resume for_captured_storage_cons_from_stages_mods_kept[bind_head]:
  irule gas_outcome_full_mods_bind_all_path >> simp[] >> rpt conj_tac
  >~ [`gas_marked_exec`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_bind_unit >>
      qexistsl [`mid`,`t`] >> simp[])
  >~ [`gas_exempt_cert_mods _ _ _ (bind head _)`]
  >- (rpt strip_tac >> irule gas_exempt_cert_mods_error_unit >> simp[]) >>
  qexists `Qhead` >> reverse conj_tac >- simp[] >>
  suspend "body_entry"
QED

Resume for_captured_storage_cons_from_stages_mods_kept[body_entry]:
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `Hm = storage_trace_horizon mid.storage_trace` >>
  `valid_horizon cx st0 Hm mid.storage_trace` by
    simp[Abbr `Hm`, GSYM storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> Qhead H _ _ _ _ _`
    (qspec_then `Hm` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> simp[NoAsms,Abbr `Qhead`] >> strip_tac >>
  rename1 `read_result cx a es = (INL v,es)` >>
  `mid.storage_trace = es.storage_trace` by
    (qpat_assum `mid = es with <| scopes := _; gas_obs := [] |>` SUBST1_TAC >> simp[]) >>
  `Live (lvo,idx,cond) (p,dst,nb,sd,stage) (Hm,k,a::rs,es,G,tn,s)` by
    (qpat_assum `!H. valid_horizon _ _ H es.storage_trace ==> Live _ _ _`
       (qspec_then `Hm` irule) >>
     qpat_assum `mid.storage_trace = es.storage_trace` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  `k < len /\ lookup_scopes id es.scopes = NONE` by
    (qpat_assum `Live (lvo,idx,cond) _ (Hm,k,_,_,_,_,_)` mp_tac >>
     qpat_assum `Abbrev (Live = _)` (SUBST1_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     pure_rewrite_tac[for_captured_storage_live_def] >>
     strip_tac >> conj_tac
     >- (qpat_assum `len = LENGTH vs` SUBST1_TAC >>
         qpat_assum `a::rs = DROP k vs`
           (ACCEPT_TAC o CONJUNCT1 o MATCH_MP DROP_EQ_CONS o SYM)) >>
     first_assum ACCEPT_TAC) >>
  suspend "entry_inputs"
QED

Resume for_captured_storage_cons_from_stages_mods_kept[entry_inputs]:
  `!H. valid_horizon cx st0 H mid.storage_trace ==>
    Entry H (es with gas_obs := []) v k t G1 tn1` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> Qhead H res mid G1 tn1 t`
       (qspec_then `H` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> BETA_TAC >>
     strip_tac >> rename1 `Entry H _ v' k t G1 tn1` >>
     `v' = v` by
       (qpat_assum `read_result cx a es = (INL v',es)` mp_tac >>
        qpat_assum `read_result cx a es = (INL v,es)` (fn th => simp[NoAsms,th])) >>
     gvs[]) >>
  `!f inst u. frag_reachable ctx func t f inst u ==> dalloca_fmp_headroom inst u` by
    (qpat_assum `!H. valid_horizon _ _ H mid.storage_trace ==> gas_origin_ptr_path F _ _ _ _`
       (qspec_then `Hm` (drule_then assume_tac)) >>
     qpat_assum `gas_origin_ptr_path F _ (s,G,tn) _ (OK t,G1,tn1)`
       (mp_tac o MATCH_MP (CONV_RULE (REWR_CONV (GSYM AND_IMP_INTRO))
                            gas_origin_ptr_path_dalloca_fmp_headroom)) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
  `gas_admissible (eval_stmts cx stmts) (stmt_res_ok (InLoop exit incr)) mid` by
    (qpat_assum `mid = es with <| scopes := _; gas_obs := [] |>` SUBST1_TAC >>
     irule captured_storage_body_admissible >>
     simp[] >>
     goal_assum (drule_at (Pat `gas_admissible _ _ _`)) >>
     qexists_tac `lctx` >> simp[]) >>
  qpat_assum `!v eb G1 tn1 z. _ ==> gas_outcome_full_mods F _ _ _ _ clean _ _ _`
    (qspecl_then [`v`,`mid`,`G1`,`tn1`,`t`] mp_tac) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC
QED

Resume for_captured_storage_cons_from_stages_mods_kept[increment]:
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `H0 = storage_trace_horizon ee.storage_trace` >>
  `valid_horizon cx st0 H0 ee.storage_trace` by
    simp[Abbr `H0`, GSYM storage_trace_domain_def] >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> Qclean H _ _ _ _ _`
    (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[NoAsms,Abbr `Qclean`] >> strip_tac >>
  first_assum (qspec_then `H0` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  Cases_on `b`
  >- (qexistsl [`t`,`G1`,`tn1`] >> qx_gen_tac `H` >> disch_tac >>
      simp[] >> conj_tac
      >- (irule (cj 1 gas_origin_ptr_path_rules) >> first_assum ACCEPT_TAC) >>
      qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _ /\ _ /\ (?b. _)`
        (qspec_then `H` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
      qpat_assum `res = INL T` (fn th => simp[NoAsms,th])) >>
  `!H. valid_horizon cx st0 H ee.storage_trace ==>
    Live (lvo,idx,incr) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G1,tn1,t)` by
    (qx_gen_tac `H` >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==> _ /\ _ /\ (?b. _)`
       (qspec_then `H` mp_tac) >> (impl_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `res = INL F` (fn th => simp[NoAsms,th]) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `Guard ee /\ Keep G1 tn1 t /\ k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts` by
    (qpat_assum `~F ==> Guard ee /\ _` mp_tac >> simp[]) >>
  qpat_assum `!ee G1 tn1 t. _ ==> ?u G2 tn2. _`
    (qspecl_then [`ee`,`G1`,`tn1`,`t`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  qexistsl [`u`,`G2`,`tn2`] >> qx_gen_tac `H` >> disch_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ Live (lvo,idx,cond) _ _ /\ _` drule >>
  strip_tac >> simp[] >>
  conj_tac
  >- (qpat_assum `Live (lvo,idx,cond) _ _` mp_tac >>
      simp[NoAsms,Abbr `Live`,for_captured_storage_live_def]) >>
  qexists `SUC k` >> first_assum ACCEPT_TAC
QED

Finalise for_captured_storage_cons_from_stages_mods_kept

Theorem for_captured_storage_cons_from_stages_mods:
  ~s.vs_halted /\
  (!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0) /\
  (!f inst u. frag_reachable ctx func s f inst u ==> dalloca_fmp_headroom inst u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
      (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd,stage) (H,k,a::rs,es,G,tn,s)) /\
  gas_admissible (eval_for cx tyv id stmts cur (a::rs)) (stmt_res_ok lctx) es /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (es with gas_obs := gs) =
        (INL T,es with gas_obs := gs)) /\
  (storage_trace_domain cx st0 es.storage_trace ==>
   gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
     (bind (read_result cx a) (push_scope_with_var id tyv)) (es,s,G,tn)
     (\H (res:unit + exception) eb G1 tn1 z.
       res = INL () /\ eb.gas_obs = [] /\
       ?v. eb = es with <| scopes := (FEMPTY |+ (id,
             <|assignable := F; type := tyv; value := v|>)) :: es.scopes;
             gas_obs := [] |> /\ read_result cx a es = (INL v,es) /\
           Entry H (es with gas_obs := []) v k z G1 tn1 /\
           eval_operand bop z = SOME slot /\ op_taint tn1 bop = {})
     (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)) /\
  (!v eb G1 tn1 z.
     eb = es with <| scopes := (FEMPTY |+ (id,
       <|assignable := F; type := tyv; value := v|>)) :: es.scopes;
       gas_obs := [] |> /\ read_result cx a es = (INL v,es) /\ k < len /\
     eval_operand bop z = SOME slot /\ op_taint tn1 bop = {} /\
     (!H. valid_horizon cx st0 H eb.storage_trace ==>
          Entry H (es with gas_obs := []) v k z G1 tn1) /\
     gas_admissible (eval_stmts cx stmts) (stmt_res_ok (InLoop exit incr)) eb /\
     (!f inst u. frag_reachable ctx func z f inst u ==> dalloca_fmp_headroom inst u) ==>
     gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
       (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                     handle_loop_exception) pop_scope) (eb,z,G1,tn1)
       (\H (res:bool + exception) ee G1 tn1 t.
         ee.gas_obs = [] /\ ~t.vs_halted /\
         ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
             (~b ==> Guard ee /\ for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
               (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
               (lvo,idx,incr) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G1,tn1,t) /\
               k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts))
       (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)) /\
  (!ee G1 tn1 t.
     k < len /\ body_stmts_full_ok_mods F c0.ce_modules exps cx stmts /\
     (!H. valid_horizon cx st0 H ee.storage_trace ==>
       for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
         (lvo,idx,incr) (p,dst,nb,sd,stage) (H,k,a::rs,ee,G1,tn1,t)) ==>
     ?u G2 tn2. !H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,G1,tn1) [] (OK u,G2,tn2) /\
       for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
         (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
         (lvo,idx,cond) (p,dst,nb,sd,stage) (H,SUC k,rs,ee,G2,tn2,u)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (bind (read_result cx a) (\v. ignore_bind (push_scope_with_var id tyv v)
      (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                    handle_loop_exception) pop_scope)))
    (es,s,G,tn)
    (\H res ee G1 tn1 t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee G1 tn1 t) /\
          (~b ==> Guard ee /\ ?j. for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c0,id,env,sty,stmts)
            (e0,sa0,s0,G0,tn0) (em,sbExpr,bop,tr,slot,stv,bd,vs,len)
            (lvo,idx,cond) (p,dst,nb,sd,stage) (H,j,rs,ee,G1,tn1,t)))
    (\H res ee gt r. ?ex. res = INR ex /\ R H ex ee gt r)
Proof
  strip_tac >>
  mp_tac (Q.INST [`Keep` |-> `\G tn st. T`]
    for_captured_storage_cons_from_stages_mods_kept) >>
  BETA_TAC >> pure_rewrite_tac[AND_CLAUSES] >> disch_then ho_match_mp_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem for_captured_storage_guarded_round:
  ~s.vs_halted /\
  (!gs. for_index_in_bounds cx cur (LENGTH rs) (es with gas_obs := gs) =
        (INL more,es with gas_obs := gs)) /\
  (more ==>
   gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
     (bind (read_result cx a) (\v. ignore_bind (push_scope_with_var id tyv v)
       (finally (try (ignore_bind (eval_stmts cx stmts) (return F))
                     handle_loop_exception) pop_scope)))
     (es,s,G,tn) Q R) /\
  (~more ==> ?t G' tn'. !H. valid_horizon cx st0 H es.storage_trace ==>
     gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,G',tn') /\
     Q H (INL T) (es with gas_obs := []) G' tn' t) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) mods cx st0
    (eval_for_round cx tyv id stmts cur a rs) (es,s,G,tn) Q R
Proof
  Cases_on `more` >> simp[] >> strip_tac
  >- (irule gasOutcomeFullTheory.gas_outcome_full_mods_source_cong >>
      goal_assum (drule_at (Pat `gas_outcome_full_mods F _ _ _ _ _ _ _ _`)) >>
      asm_simp_tac bool_ss
        [eval_for_round_def,bind_def,pairTheory.pair_case_def,sumTheory.sum_case_def,
         ignore_bind_def]) >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G'`,`es`,`INL T`,`t`,`tn'`] >>
  asm_simp_tac bool_ss
    [eval_for_round_def,bind_def,pairTheory.pair_case_def,sumTheory.sum_case_def,return_def]
QED
