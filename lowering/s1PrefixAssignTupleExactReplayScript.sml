(* Prefix replay of the remaining exact-layout tuple stores. *)
Theory s1PrefixAssignTupleExactReplay
Ancestors
  s1PrefixAssignTupleExactHead s1PrefixCompose s1PrefixFrame s1PrefixProps
  s1PrefixPreds bodyFullPreds bodyFullAssignTuple bodyTupleExactStoreCursor
  bodyFullTargetDefs bodyFullTupleTargetProjection stmtSimForRounds vyperStorageFootprint vyperTypeDefaults
  vyperInterpreter vyperStorageTrace vyperState valueEncoding list
  bodyGhostSiteFragment bodyFullIfExpReach[qualified] externalEntryShape[qualified]
  fragExec stateRelProj compileEnv loweringShapeDefs

Theorem exact_replay_cursor_shape[local]:
  tuple_exact_store_cursor (cenv,cx,env,tops,bindings)
    (DF,lo,d,ctx,func,shadow_func,st0) (sa,sb,shadow_sb)
    (es,s0,G0,tn0) (tys,tvs,vs) (todo,tys1,tvs1,vs1,ops1,k,p)
    (cur,shadow_cur,src,u,Gu,tu) ==>
  LENGTH tys1 = LENGTH todo /\ LENGTH tvs1 = LENGTH todo /\
  LENGTH vs1 = LENGTH todo /\ LENGTH ops1 = LENGTH todo /\
  EVERY (\g. ?bt. g = BaseTarget bt) todo
Proof
  pure_rewrite_tac[tuple_exact_store_cursor_def,tuple_exact_cursor_common_def,
                   values_have_types_LIST_REL] >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  imp_res_tac LIST_REL_LENGTH >>
  `LENGTH tys1 = LENGTH todo /\ LENGTH tvs1 = LENGTH todo /\
   LENGTH vs1 = LENGTH todo /\ LENGTH ops1 = LENGTH todo` by gvs[] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[EVERY_MEM] >> qx_gen_tac `g` >> strip_tac >>
  qpat_assum `EVERY (\g. case g of BaseTarget _ => _ | TupleTarget _ => F) todo`
    (qspec_then `g` mp_tac o REWRITE_RULE[EVERY_MEM]) >>
  Cases_on `g` >> simp[NoAsms] >> first_assum ACCEPT_TAC
QED

Theorem tuple_assign_exact_residual_store_prefix:
  body_inv tops ctx cenv cx /\ shadow_body_inv tops ctx shadow_ctx /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\
  MEM func ctx.ctx_functions /\ MEM shadow_func shadow_ctx.ctx_functions /\
  fn_inst_ids_distinct func /\ (!H. dead_lo_ok H (DF H) lo cenv cx) /\
  evaluate_type (get_tenv cx) (TupleT tys) = SOME (TupleTV tvs) /\
  values_have_types tvs vs /\ val_wf (TupleTV tvs) (ArrayV (TupleV vs)) ==>
  !todo tys1 tvs1 vs1 ops1 k cur shadow_cur src u Gu tu.
    tuple_exact_store_cursor (cenv,cx,env,tops,bindings)
      (DF,lo,d,ctx,func,shadow_func,st0) (sa,sb,shadow_sb)
      (es,s0,G0,tn0) (tys,tvs,vs) (todo,tys1,tvs1,vs1,ops1,k,p)
      (cur,shadow_cur,src,u,Gu,tu) /\
    ghost_sites_placed ctx Gu u /\
    EVERY (\i. i.inst_opcode <> PARAM) (added_insts cur sb) /\
    ~u.vs_halted /\ gas_admissible (assign_tuple_target_list cx todo vs1) ok src /\
    body_tuple_targets_full_ok cx todo vs1 /\ body_tuple_targets_prefix_ok cx todo vs1 ==>
    gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      cx st0 (assign_tuple_target_list cx todo vs1) (src,u,Gu,tu)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> Induct
  >- (rpt gen_tac >> strip_tac >>
      drule_then strip_assume_tac exact_replay_cursor_shape >>
      Cases_on `vs1` >> fs[] >>
      simp[Once evaluate_def] >> irule gas_prefix_full_no_outcome >>
      simp[storage_trace_frame_return,return_def]) >>
  rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac exact_replay_cursor_shape >>
  Cases_on `tys1` >> fs[] >> Cases_on `tvs1` >> fs[] >>
  Cases_on `vs1` >> fs[] >> Cases_on `ops1` >> fs[] >>
  qmatch_asmsub_rename_tac `tuple_exact_store_cursor _ _ _ _ _
     (BaseTarget bt::todo,sty::tys_tail,stv::tvs_tail,vi::vs_tail,op0::ops_tail,k,p) _` >>
  qpat_assum `body_inv tops ctx cenv cx`
    (strip_assume_tac o REWRITE_RULE[bodySimTheory.body_inv_split_def,
                                    bodySimTheory.cenv_module_pins_def]) >>
  drule_then assume_tac contractInvContextPropsTheory.contract_inv_singleton_source_modules >>
  drule_then assume_tac bodyInvSplitTheory.contract_inv_immutable_section_layout >>
  qpat_assum `shadow_body_inv _ _ _`
    (assume_tac o REWRITE_RULE[bodyFullShadowBodyInvTheory.shadow_body_inv_split_def]) >>
  qpat_x_assum `body_tuple_targets_full_ok _ (_::_) (_::_)`
    (strip_assume_tac o ONCE_REWRITE_RULE[body_tuple_target_full_ok_def]) >>
  qpat_x_assum `body_tuple_targets_prefix_ok _ (_::_) (_::_)`
    (strip_assume_tac o ONCE_REWRITE_RULE[body_tuple_target_prefix_ok_def]) >>
  `body_base_target_full_ok_mods [(NONE,tops)] [] cx bt` by
    (`body_tuple_target_full_ok_mods [(NONE,tops)] [] cx (BaseTarget bt) vi` by
       simp[bodyFullPredsModsTheory.body_tuple_target_full_ok_mods_singleton] >>
     drule_then ACCEPT_TAC body_tuple_target_full_ok_base) >>
  `gas_prefix_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
     cx st0 (assign_tuple_targets cx (BaseTarget bt) vi) (src,u,Gu,tu)` by
    (drule_all tuple_assign_exact_store_head_prefix >> simp[]) >>
  suspend "head_outcome"
QED

Resume tuple_assign_exact_residual_store_prefix[head_outcome]:
  `!key. IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP cenv.ce_module_vars key)` by
    (qx_gen_tac `key` >> strip_tac >>
     irule bodySingletonAllocationGuardsTheory.expr_sim_inv_assignable_global_allocated >>
     qexistsl_tac [`cx`,`env`,`src`] >>
     qpat_assum `tuple_exact_store_cursor _ _ _ _ _ _ _`
       (mp_tac o PURE_REWRITE_RULE[tuple_exact_store_cursor_def,tuple_exact_cursor_common_def]) >>
     simp[bodyFullPostsModsTheory.expr_sim_inv_mods_singleton]) >>
  `module_body_inv [(NONE,tops)] cenv.ce_module tops cenv cx` by simp[] >>
  `alloca_inv u` by
    (qpat_assum `tuple_exact_store_cursor _ _ _ _ _ _ _`
       (strip_assume_tac o PURE_REWRITE_RULE[tuple_exact_store_cursor_def,
                                            tuple_exact_cursor_common_def]) >>
     `valid_horizon cx st0 (storage_trace_horizon src.storage_trace) src.storage_trace` by
       simp[GSYM storage_trace_domain_def] >>
     qpat_assum `!H. valid_horizon cx st0 H src.storage_trace ==>
         tuple_exact_cursor_at _ _ H src u Gu tu`
       (drule_then (strip_assume_tac o REWRITE_RULE[tuple_exact_cursor_at_def])) >>
     qpat_assum `stmt_state_rel _ ctx func cenv cx src u`
       (ACCEPT_TAC o CONJUNCT2 o MATCH_MP stmt_state_rel_local_ptrs_alloca)) >>
  qpat_assum `tuple_exact_store_cursor _ _ _ _ _ _ _`
    (mp_then Any (qspecl_then [`shadow_ctx`,`[]`,`ARB`,`PG`] mp_tac)
       (Q.INST [`mods` |-> `[(NONE,tops)]`] tuple_assign_exact_store_head_outcome)) >>
  (impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, ALL_TAC] >>
     rpt strip_tac >> first_x_assum irule >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`sm`,`shadow_sm`] strip_assume_tac) >>
  qpat_x_assum `gas_outcome_full_mods F _ _ _ _ _ _ _ _`
    (mp_tac o PURE_REWRITE_RULE [GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def]) >>
  asm_rewrite_tac[GSYM gasOutcomeFullTheory.gas_outcome_full_singleton_def] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `gas_outcome_full F _ _ _ _ _ _ headQ headR` >>
  `gas_outcome_full F (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) tops cx st0
     (assign_tuple_targets cx (BaseTarget bt) vi) (src,u,Gu,tu)
     (\H res mid G tn t. headQ H res mid G tn t /\
       ?marks. gas_origin_ptr_path F (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
         (u,Gu,tu) marks (OK t,G,tn)) headR` by
    (irule bodyFullIfExpReachTheory.gas_outcome_full_post_path >>
     qpat_assum `gas_outcome_full F _ _ _ _ _ _ headQ headR` (irule_at Any) >>
     simp[] >> metis_tac[]) >>
  qpat_x_assum `gas_outcome_full F _ _ _ _ _ _ headQ headR` kall_tac >>
  `assign_tuple_target_list cx (BaseTarget bt::todo) (vi::vs_tail) =
     ignore_bind (assign_tuple_targets cx (BaseTarget bt) vi)
       (assign_tuple_target_list cx todo vs_tail)` by simp[Once evaluate_def] >>
  qpat_assum `assign_tuple_target_list _ (_::_) (_::_) = _` (pure_rewrite_tac o single) >>
  qpat_assum `gas_outcome_full F _ _ _ _ _ _ _ _` (mp_then Any irule gas_prefix_full_ignore_bind) >>
  simp[evaluate_storage_trace_frame,evaluate_requests_outcomes_frame] >> conj_tac
  >- suspend "tail" >>
  simp[Abbr `headR`,quantHeuristicsTheory.ISR_exists]
QED

Resume tuple_assign_exact_residual_store_prefix[tail]:
  map_every qx_gen_tac [`marks`,`mid`,`G1`,`tn1`,`t`] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon mid.storage_trace) mid.storage_trace`
    by fs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> headQ _ _ _ _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  qunabbrev_tac `headQ` >>
  RULE_ASSUM_TAC BETA_RULE >>
  qpat_x_assum `INL () = INL () /\ mid.gas_obs = [] /\ _`
    (map_every assume_tac o CONJUNCTS) >>
  suspend "tail_placement"
QED

Resume tuple_assign_exact_residual_store_prefix[tail_placement]:
  qpat_assum `tuple_exact_store_cursor _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE[tuple_exact_store_cursor_def,
                                                         tuple_exact_cursor_common_def]) >>
  qpat_assum `tuple_exact_cursor_common _ _ _ _ _ _ (sm,shadow_sm,mid,t,G1,tn1)`
    (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE[tuple_exact_cursor_common_def]) >>
  `cs_extends cur sm` by
    (mp_tac (Q.SPECL [`cenv`,`[sty]`,`[BaseTarget bt]`,`[op0]`,`cur`]
       (cj 5 externalEntryShapeTheory.stmt_list_helpers_labels)) >> simp[]) >>
  `cs_extends sm sb` by
    (mp_tac (Q.SPECL [`cenv`,`tys_tail`,`todo`,`ops_tail`,`sm`]
       (cj 5 externalEntryShapeTheory.stmt_list_helpers_labels)) >> simp[]) >>
  `fn_has_code cur sm func` by metis_tac[fn_has_code_split] >>
  `EVERY (\i. i.inst_opcode <> PARAM) (added_insts cur sm) /\
   EVERY (\i. i.inst_opcode <> PARAM) (added_insts sm sb)` by
    (conj_tac
     >- (mp_tac (Q.INST [`a` |-> `cur`, `b` |-> `cur`, `c` |-> `sm`, `d` |-> `sb`]
           tuple_code_interval_no_param) >> simp[cs_extends_refl]) >>
     mp_tac (Q.INST [`a` |-> `cur`, `b` |-> `sm`, `c` |-> `sb`, `d` |-> `sb`]
       tuple_code_interval_no_param) >> simp[cs_extends_refl]) >>
  `ghost_sites_placed ctx G1 t` by
    (qpat_assum `gas_origin_ptr_path _ _ (u,Gu,tu) _ (OK t,G1,tn1)` (fn path =>
       qpat_assum `contract_inv _ _ ctx cenv cx` (fn inv =>
         qpat_assum `cs_extends cur sm`
           (mp_then (Pat `cs_extends _ _`) mp_tac (MATCH_MP (MATCH_MP
             (REWRITE_RULE[GSYM AND_IMP_INTRO] ghost_sites_placed_compiled_fragment)
             path) inv)))) >>
     asm_rewrite_tac[]) >>
  suspend "tail_replay"
QED

Resume tuple_assign_exact_residual_store_prefix[tail_replay]:
  `?ee x ee'. assign_tuple_targets cx (BaseTarget bt) vi ee = (INL x,ee')` by
    (qpat_assum `!tail. assign_tuple_targets _ _ _ _ = _`
       (qspec_then `[]` assume_tac) >> metis_tac[]) >>
  qpat_assum `assign_tuple_target_list _ (_::_) (_::_) = _`
    (fn th => qpat_x_assum `gas_admissible _ _ src`
       (assume_tac o REWRITE_RULE[th,ignore_bind_def])) >>
  drule_all gas_admissible_bind_tail >> simp[] >> strip_tac >>
  `tuple_exact_store_cursor (cenv,cx,env,tops,bindings)
     (DF,lo,d,ctx,func,shadow_func,st0) (sa,sb,shadow_sb)
     (es,s0,G0,tn0) (tys,tvs,vs) (todo,tys_tail,tvs_tail,vs_tail,ops_tail,SUC k,p)
     (sm,shadow_sm,mid,t,G1,tn1)` by
    (pure_rewrite_tac[tuple_exact_store_cursor_def] >> conj_tac
     >- first_assum ACCEPT_TAC >>
     rpt strip_tac >>
     qpat_assum `!H. valid_horizon cx st0 H mid.storage_trace ==> _`
       (drule_then strip_assume_tac) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!tys1 tvs1 vs1 ops1 k cur shadow_cur src u Gu tu.
     _ ==> gas_prefix_full _ _ _ (assign_tuple_target_list cx todo vs1) (src,u,Gu,tu)`
    (qspecl_then [`tys_tail`,`tvs_tail`,`vs_tail`,`ops_tail`,`SUC k`,`sm`,
                  `shadow_sm`,`mid`,`t`,`G1`,`tn1`] MATCH_MP_TAC) >>
  rpt conj_tac >>
  FIRST
    [first_assum ACCEPT_TAC,
     qpat_assum `(vs_tail:value list) = DROP (SUC k) vs`
       (pure_rewrite_tac o single o GSYM) >>
       FIRST [first_assum ACCEPT_TAC, first_assum irule >> metis_tac[]]]
QED

Finalise tuple_assign_exact_residual_store_prefix
