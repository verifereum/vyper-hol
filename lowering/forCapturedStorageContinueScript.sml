(* Continuation of a storage-array For after evaluating its iterator place. *)
Theory forCapturedStorageContinue
Ancestors
  compileUnit
  vyperSubscriptOverlap[qualified]
  bodyInvExecutionProps bodyInvSplit bodyFullPredsMods[qualified] bodyFullPostsMods[qualified]
  contractInvContextProps[qualified] exprBodyPreProps[qualified]
  bodyFullForExprCut bodyFullForArrayRound[qualified] bodyFullForFacts
  bodyFullForArrayComposeMods bodyAugGuardedPrefixMods
  gasOutcomeInitialDomainMods gasOutcomeFullBindMods
  forCapturedStorageCode forCapturedStorageEntry forCapturedStorageHead forCapturedStorageRound
  bodyFullForStorage bodyFullForStorageCapture bodyFullForRange bodyFullIfExpReach
  forIterCondition forCapturedStorageStagesMods stmtSimForRounds forCapturedStorageLive
  bodyFullShared bodySim bodySimFull bodyFullPreds bodyFullShadowBodyInv
  exprSimSource exprSimHyps exprSimProps exprSimHypsDefs exprSimCopy loweringPosts
  loweringStateRelDefs stmtSimDefs stmtSimProps bodyPtrDefs bodyMemoryDefs
  bodyExprPreFacts reasonEndpointResourcesPtr typedMemoryCopy slotCopyExecution
  gasOutcomeFullCompose gasOutcomeFullGuarded gasOutcomeFull gasContext gasExemptCert gasExplicitSites
  vyperStorageFootprint vyperStorageTrace vyperTypeInvariants vyperInterpreter vyperState
  vyperStorageBackend vyperTypeValues vyperTyping vyperAST vyperValue
  supportedStmts compileEnv stmtLowering context freshWrites exprLoweringProps
  emitHelper emitHelperProps fragExec fragGasOriginPtr ptrDiscipline
  venomState venomInst venomExecSemantics words finite_map list arithmetic
  vyperTypeContract[qualified,ignore_grammar]
Libs monadsyntax

Theorem storage_for_expr_accesses[local]:
  MEM acc (expr_accesses mods e) ==>
  MEM acc (stmts_accesses mods [For id typ (Array e) n loop_body])
Proof
  simp[vyperSubscriptOverlapTheory.expr_accesses_def,vyperSubscriptOverlapTheory.reached_functions_def,
       stmts_accesses_def,vyperSubscriptOverlapTheory.accesses_stmt_def,
       vyperSubscriptOverlapTheory.accesses_iterator_def,vyperTypeCallGraphTheory.int_calls_stmt_def,
       vyperTypeCallGraphTheory.int_calls_iterator_def,MEM_APPEND,MEM_nub,MEM_FLAT,MEM_MAP] >>
  metis_tac[]
QED

Theorem storage_for_body_accesses[local]:
  MEM acc (stmts_accesses mods loop_body) ==>
  MEM acc (stmts_accesses mods [For id typ (Array e) n loop_body])
Proof
  simp[stmts_accesses_def,vyperSubscriptOverlapTheory.accesses_stmt_def,
       vyperTypeCallGraphTheory.int_calls_stmt_def,MEM_APPEND,MEM_nub,MEM_FLAT,MEM_MAP] >>
  metis_tac[]
QED

fun with_storage_abbrev q f =
  qpat_assum q (f o REWRITE_RULE [markerTheory.Abbrev_def]);

fun finish_storage_stop_tac g =
  (disch_then (qx_choosel_then [`t`,`G1`,`tn1`] assume_tac) >>
   qexistsl [`t`,`G1`,`tn1`] >> gen_tac >> disch_tac >>
   qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> _ /\ _ /\ _`
     (drule_then strip_assume_tac) >>
   rpt (conj_tac >- first_assum ACCEPT_TAC) >>
   with_storage_abbrev `Abbrev (Keep = _)` (fn keep =>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Keep s tt`
       (drule_then (mp_tac o BETA_RULE o PURE_REWRITE_RULE [keep]))) >>
   simp[NoAsms,Abbr `Keep`,ctor_immutable_kept_def] >>
   map_every (fn q => qpat_assum q (pure_rewrite_tac o single))
     [`t.vs_memory = s.vs_memory`,`tn1.t_mem = tt.t_mem`] >>
   simp[NoAsms]) g;

(* The full round and Extra use the same live suffix, target entry and
   guarded read/push replay. The callback does not depend on the backedge. *)
Theorem for_captured_storage_continue_rounds_cut_kept:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  (contract_inv mods exps ctx c cx /\ module_body_inv mods c.ce_module tops c cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists
    (unallocated_bare_global_root c env) (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) /\
  (!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
                  (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) /\
  (!a rs ei s G tn bc bc1 env_b exit incr sb0 sb1 shadow_sb0 shadow_sb1
     idx p dst lvo len inst nb bop vs cur.
    (contract_inv mods exps ctx bc cx /\ module_body_inv mods bc.ce_module tops bc cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmts (main_module mods) bindings loop_body /\
    (!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) loop_body ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    type_stmts (extend_local env id typ F) ret_ty loop_body = SOME env_b /\
    stmts_exprs_ok bc loop_body /\ call_evaluation_safe cx (int_calls_stmts loop_body) /\
    frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty /\
    stmts_env bc (InLoop exit incr) ret_ty loop_body sb0 = (bc1,sb1) /\
    stmts_env (gas_shadow_env T bc) (InLoop exit incr) ret_ty (MAP gas_shadow_stmt loop_body)
      shadow_sb0 = (gas_shadow_env T bc1,shadow_sb1) /\
    gas_shadow_state sb0 shadow_sb0 /\ gas_shadow_state sb1 shadow_sb1 /\
    fn_has_code sb0 sb1 func /\ fn_has_code shadow_sb0 shadow_sb1 shadow_func /\
    (!H. dead_lo_ok H (DF H) lo bc cx) /\ local_ptrs_reserved bc sb0 /\
    (!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb0 x) /\
    ~block_is_terminated sb0 /\ not_fresh_at sb0 idx /\ not_fresh_at sb0 p /\
    (!x. lvo = Var x ==> not_fresh_at sb0 x) /\ (!lbl. lvo <> Label lbl) /\
    ~s.vs_halted /\ (!f i t. frag_reachable ctx func s f i t ==> dalloca_fmp_headroom i t) /\
    body_const_cells_agree mods cx env ei /\
    gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) (stmt_res_ok lctx) ei /\
    (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
      (INL T,ei with gas_obs := gs)) /\
    storage_trace_domain cx st0 ei.storage_trace /\
    lookup_scopes id ei.scopes = NONE /\
    gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (ei,s,G,tn)
      (\H res eb GG tt z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (ei with gas_obs := []) v /\
          read_result cx a ei = (INL v,ei) /\
          for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
            (cx,c,bc,extend_local env id typ F,sb0,loop_body)
            (es with gas_obs := obs,sa,s0,G0,tn0) (idx,p,dst,lvo,len,inst,nb) (H,eb,j,z,GG,tt) /\
          eval_operand bop z = SOME slot /\ op_taint tt bop = {} /\ a::rs = DROP j vs)
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r) ==>
    Extra a rs ei s G tn) ==>
  ?vs cur z G tn Inv Done.
    cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
        (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
        (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
    em.gas_obs = [] /\ ~u.vs_halted /\ ~z.vs_halted /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (u,Gu,tu) [] (OK z,G,tn) /\ Inv H vs em G tn z) /\
    (!H ee GG tt t. Done H ee GG tt t ==>
      for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb H (INL ()) ee GG tt t /\
      (keep_ctor ==> ctor_immutable_kept lo
        (stmts_accesses mods [For id typ (Array e) n loop_body]) c cx s0 tn0 t tt)) /\
    (!a rs ei s G tn.
      ~s.vs_halted /\ storage_trace_domain cx st0 ei.storage_trace /\
      (!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H (a::rs) ei G tn s) /\
      gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) (stmt_res_ok lctx) ei /\
      (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
        (INL T,ei with gas_obs := gs)) ==>
      gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
        (do v <- read_result cx a; push_scope_with_var id tyv v;
            finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
        (ei,s,G,tn)
        (\H res ee GG tt t. ee.gas_obs = [] /\ ~t.vs_halted /\
          ?b. res = INL b /\ (b ==> Done H ee GG tt t) /\ (~b ==> Inv H rs ee GG tt t))
        (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
          (!ir t. r = IntRet ir t ==> keep_ctor ==> ctor_immutable_kept lo
            (stmts_accesses mods [For id typ (Array e) n loop_body]) c cx s0 tn0 t (SND gt))) /\
      Extra a rs ei s G tn) /\
    (!rs ei s G tn.
      ~s.vs_halted /\ storage_trace_domain cx st0 ei.storage_trace /\
      (!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H rs ei G tn s) /\
      (rs = [] \/ FST (for_index_in_bounds cx cur (PRE (LENGTH rs)) ei) = INL F) ==>
      ?t G1 tn1. !H. valid_horizon cx st0 H ei.storage_trace ==>
        gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (s,G,tn) [] (OK t,G1,tn1) /\ Done H (ei with gas_obs := []) G1 tn1 t)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`sty` |-> `typ`, `fty` |-> `typ`]
    bodyFullForArrayRoundTheory.for_nonslot_array_layout_full_with_increment) >>
  disch_then (qx_choosel_then [`vv0`,`se0`,`she`,`loc`,`lvo`,`sd`,`bc`,`saD`,`saA`,`p`,`nb`,`aidItem`,
     `entry`,`cond`,`bod`,`incr`,`exit`,`idx`,`invalid`,`valid`,`dv`,`next_var`,`shead`,
     `stride`,`off_op`,`sMul`,`sum_op`,`sAdd`,`addr`,`saCopy`,`sbCopy`,
     `sbBody`,`sj`,`shadow_sbCopy`,`shadow_sbBody`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `for_nonslot_layout _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE bool_ss
      [bodyFullForArrayRoundTheory.for_nonslot_layout_def,
       bodyFullForArrayRoundTheory.nonslot_iter_stage_def, punnable_reflexive,
       comp_return_def, LET_THM, pairTheory.FST, pairTheory.SND, optionTheory.option_case_def]) >>
  `vv0 = vv /\ se0 = se` by metis_tac[pairTheory.PAIR_EQ] >>
  qpat_x_assum `vv0 = vv` SUBST_ALL_TAC >> qpat_x_assum `se0 = se` SUBST_ALL_TAC >>
  qabbrev_tac `H0 = storage_trace_horizon em.storage_trace` >>
  `valid_horizon cx st0 H0 em.storage_trace` by fs[Abbr `H0`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS o
       REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  qabbrev_tac `start = es with gas_obs := obs` >>
  `eval_expr cx e start = (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em)` by
    (drule_all_then mp_tac (cj 1 for_array_replay_empty) >> simp[Abbr `start`]) >>
  `c.ce_modules = mods` by drule_then ACCEPT_TAC bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  `expr_body_pre_mods mods c cx env e start` by
    simp[Abbr `start`,exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `body_const_cells_agree mods cx env em` by
    (irule body_const_cells_agree_expr >>
     qpat_assum `eval_expr cx e start = _`
       (irule_at (Pat `eval_expr _ _ _ = _`)) >>
     drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[Abbr `start`]) >>
  suspend "capture"
QED

Resume for_captured_storage_continue_rounds_cut_kept[capture]:
  `!H. valid_horizon cx st0 H em.storage_trace ==>
    vv_post H ctx func c cx e start sa se s0 em (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) vv u /\
    storage_well_formed_on cx start (FST H) /\ storage_well_formed_on cx em (FST H) /\
    stmt_state_rel H ctx func c cx em u /\ ghost_inv_at (DF H) lo d c cx em Gu tu u` by
    suspend "horizon" >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ start _ _ _ _ _ _ _ /\ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  drule_at_then (Pat `vv_post _ _ _ _ _ _ start _ _ _ _ _ _ _`) drule_all for_storage_iterator_operand >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?p. vv = LocatedValue _ _ /\ _` strip_assume_tac >>
  `loc = slot_loc tr` by fs[vv_location_def] >>
  drule_all_then (map_every assume_tac o CONJUNCTS) for_captured_storage_code >>
  qpat_x_assum `?ov tot ep cb bb. _`
    (strip_assume_tac o SIMP_RULE bool_ss
      [bodyFullForArrayRoundTheory.nonslot_iter_stage_def, punnable_reflexive,
       comp_return_def, pairTheory.FST, optionTheory.option_case_def]) >>
  qabbrev_tac `bop = vv_operand vv` >>
  qabbrev_tac `reread = array_iter_rereads_length c bd (slot_loc tr) loop_body` >>
  `!x. bop = Var x ==> not_fresh_at se x` by
    (simp[NoAsms, Abbr `bop`] >> drule_all_then (ACCEPT_TAC o REWRITE_RULE [copy_old_operand_def])
       reasonEndpointResourcesPtrTheory.compile_expr_old_operand) >>
  suspend "guard_code"
QED

Resume for_captured_storage_continue_rounds_cut_kept[guard_code]:
  qabbrev_tac `name = λi. STRING #"%" (toString (shead.cs_next_var - 5 + i))` >>
  `reread ==> (?cap. bd = Dynamic cap) /\
    cb.bb_instructions = iter_checked_prefix tr (shead.cs_next_id - 6) name bop idx lvo ++
      [mk_inst (shead.cs_next_id - 1) JNZ [Var (name 4); Label exit; Label bod] []] /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\ ~MEM p (MAP name [0;1;2;3;4]) /\
    (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
    (!x. MEM x (MAP name [0;1;2;3;4]) ==> ~not_fresh_at sa x)` by
    (strip_tac >>
     `array_iter_rereads_length c bd loc loop_body` by
       (qpat_assum `loc = slot_loc tr` (rewrite_tac o single) >> simp[Abbr `reread`]) >>
     drule_all for_captured_storage_guard_code >>
     disch_then (CONJUNCTS_THEN2 (qx_choose_then `cap` assume_tac)
       (qx_choosel_then [`checked_block`,`checked_name`] strip_assume_tac)) >>
     `checked_block = cb` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `checked_block = cb` SUBST_ALL_TAC >>
     `checked_name = name` by simp[Abbr `name`] >>
     qpat_x_assum `checked_name = name` SUBST_ALL_TAC >>
     conj_tac >- (qexists `cap` >> first_assum ACCEPT_TAC) >>
     qpat_assum `Abbrev (bop = _)` (SUBST1_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. MEM x (MAP name _) ==> _ /\ _` (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  `cb.bb_instructions = (if reread then
    iter_checked_prefix tr (shead.cs_next_id - 6) name bop idx lvo ++
       [mk_inst (shead.cs_next_id - 1) JNZ [Var (name 4);Label exit;Label bod] []]
    else [mk_inst (shead.cs_next_id - 2) EQ [Var idx;lvo] [dv];
          mk_inst (shead.cs_next_id - 1) JNZ [Var dv;Label exit;Label bod] []])` by
    (ASM_CASES_TAC ``reread:bool``
     >- (asm_simp_tac bool_ss [boolTheory.COND_CLAUSES]) >>
     qpat_assum `~reread` (fn th => simp[NoAsms,th]) >>
     qpat_assum `cb.bb_instructions = iter_condition_insts _ _ _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `Abbrev (reread <=> _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     asm_simp_tac bool_ss [iter_condition_insts_def, boolTheory.COND_CLAUSES, listTheory.APPEND,
                           Abbr `bop`]) >>
  suspend "guard_vars"
QED

Resume for_captured_storage_continue_rounds_cut_kept[guard_vars]:
  qabbrev_tac `writes = (if reread then MAP name [0;1;2;3;4] else [dv]) ++
    (case bd of Fixed _ => [ov;ep] | Dynamic _ => [ov;tot;ep])` >>
  qabbrev_tac `legacy = if (case bd of Fixed _ => F | Dynamic _ => T)
    then [dv;ov;tot;ep] else [dv;ov;ep]` >>
  `!x. MEM x writes ==> MEM x legacy \/ (reread /\ MEM x (MAP name [0;1;2;3;4]))` by
    (map_every (fn q => qpat_assum q mp_tac) [`Abbrev (writes = _)`,`Abbrev (legacy = _)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[markerTheory.Abbrev_def] >> rpt strip_tac >>
     Cases_on `reread` >> Cases_on `bd` >> fs[MEM_APPEND] >> metis_tac[]) >>
  `reread ==> ~MEM idx (MAP name [0;1;2;3;4]) /\ ~MEM p (MAP name [0;1;2;3;4]) /\
    (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
    (!x. MEM x (MAP name [0;1;2;3;4]) ==> ~not_fresh_at sa x)` by
    (strip_tac >>
     qpat_assum `reread ==> (?cap. _) /\ _` (drule_then strip_assume_tac) >>
     conj_tac >-
       (qpat_assum `ALL_DISTINCT (idx :: MAP name _)` mp_tac >>
        rewrite_tac[listTheory.ALL_DISTINCT] >> strip_tac >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!x. MEM x writes ==> ~not_fresh_at sa x` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!x. MEM x writes ==> _`,`!x. MEM x legacy ==> _`,
        `reread ==> ~MEM idx (MAP name _) /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `~MEM idx writes /\ ~MEM p writes` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!x. MEM x writes ==> MEM x legacy \/ _`,`~MEM idx legacy`,`~MEM p legacy`,
        `reread ==> ~MEM idx (MAP name _) /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `!x. lvo = Var x \/ bop = Var x ==> ~MEM x writes` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!x. MEM x writes ==> MEM x legacy \/ _`,
        `!x. lvo = Var x \/ bop = Var x ==> ~MEM x legacy`,
        `reread ==> ~MEM idx (MAP name _) /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  suspend "initial"
QED

Resume for_captured_storage_continue_rounds_cut_kept[horizon]:
  gen_tac >> disch_tac >>
  `valid_horizon cx st0 H es.storage_trace` by
    (`valid_horizon cx st0 H start.storage_trace` suffices_by simp[Abbr `start`] >>
     irule (Q.ISPEC `eval_expr cx e` (Q.GEN `f` valid_horizon_frame)) >>
     qexistsl [`e`,`INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)))`,`em`] >>
     simp[cj 5 evaluate_storage_trace_frame]) >>
  qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS o
       REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  qpat_assum `vv_post H _ _ _ _ _ es _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vv_post_def]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[Abbr `start`,vv_post_initial_gas] >>
  conj_tac >-
    (`storage_well_formed_on cx es (FST H)` by simp[] >>
     `storage_well_formed_on cx (es with gas_obs := obs) (FST H) =
      storage_well_formed_on cx es (FST H)` by
       (irule storage_well_formed_on_backends >> simp[]) >>
     simp[Abbr `start`]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut_kept[initial]:
  drule_then strip_assume_tac type_stmt_for_projection >>
  `expr_sim_inv_mods mods c cx env em` by
    (irule bodySimStmtFactsTheory.expr_body_pre_eval_result_mods >>
     qpat_assum `eval_expr cx e start = _` (irule_at Any) >> first_assum ACCEPT_TAC) >>
  `env_consistent env cx em` by
    (irule exprBodyPrePropsTheory.expr_sim_inv_mods_env >> goal_assum (drule_at Any)) >>
  `lookup_scopes id em.scopes = NONE` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`env_consistent env cx em`, `id NOTIN FDOM env.var_types`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `lookup_scopes id em.scopes` >>
     simp[env_consistent_def,env_scopes_consistent_def,FLOOKUP_DEF] >> metis_tac[]) >>
  `expr_body_pre_mods c.ce_modules c cx env e start /\ expr_sim_inv_mods c.ce_modules c cx env em` by
    simp[] >>
  `stride = type_slot_size tyv /\ type_memory_bytes c typ = 32 * type_slot_size tyv` by
    (qpat_assum `stride = elem_size_in_location c (slot_loc tr) typ` SUBST1_TAC >>
     simp[slot_loc_def,NoAsms] >>
     conj_tac >- (irule (cj 1 for_storage_element_layout) >> qexistsl [`cx`,`env`,`em`,`mods`] >>
                   rpt conj_tac >> first_assum ACCEPT_TAC) >>
     irule (cj 2 for_storage_element_layout) >> qexistsl [`cx`,`env`,`em`,`mods`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `bound_length bd < dimword (:256)` by
    (qpat_assum `evaluate_type _ (expr_type e) = SOME _` mp_tac >>
     qpat_assum `expr_type e = ArrayT typ bd` (rewrite_tac o single) >>
     MATCH_ACCEPT_TAC typed_copy_array_count_bound) >>
  `type_memory_bytes c typ < 2 ** 64` by
    (qhdtm_assum `stmt_exprs_ok` mp_tac >> simp[NoAsms,stmt_exprs_ok_def,Once allocLimitsTheory.alloc_limits_stmt_def]) >>
  `nb < dimword (:256) /\ 32 * type_slot_size tyv <= nb` by
    (reverse conj_tac >- simp[] >> irule LESS_TRANS >> qexists `2 ** 64` >>
     conj_tac >- (qpat_assum `nb = type_memory_bytes c typ` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     simp[dimword_def,NoAsms]) >>
  `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    (qpat_assum `return_buf_frame d c sa s0` (fn th => POP_ASSUM_LIST (K (mp_tac th))) >>
     Cases_on `d` >> simp[return_buf_frame_def,pairTheory.FORALL_PROD,pairTheory.EXISTS_PROD] >>
     PairCases_on `x` >> rw[return_buf_frame_def] >> gvs[]) >>
  `!x sz. c.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by fs[ret_pc_ok_def] >>
  qpat_assum `vv_post H0 _ _ _ _ _ start _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vv_post_def]) >>
  `alloca_frame c start sa s0 c em u /\ ghost_kept_at lo c start sa G0 tn0 s0 Gu tu` by
    (conj_tac >- simp[Abbr `start`] >>
     qpat_assum `ghost_kept_at lo c es sa G0 tn0 s0 Gu tu` (mp_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     simp[NoAsms,Abbr `start`,ghost_kept_at_def] >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `bop = vv_operand vv` by simp[Abbr `bop`] >>
  drule_all for_captured_storage_initial_full_kept >>
  disch_then (qspecl_then [`exps`,`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choosel_then [`vs`,`len`,`dst`,`z`,`G`,`tn`] (map_every assume_tac o CONJUNCTS))) >>
  suspend "source"
QED

Resume for_captured_storage_continue_rounds_cut_kept[source]:
  qabbrev_tac `items = array_iterator_results cx (expr_type e)
    (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)))` >>
  `items em = (INL vs,em)` by
    (qpat_assum `eval_iterator cx (Array e) start = _` mp_tac >>
     simp[NoAsms,Once evaluate_def,bind_def] >>
     qpat_assum `eval_expr cx e start = _` (fn th => simp[NoAsms,th]) >>
     qpat_assum `Abbrev (items = _)` (fn th =>
       rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     Cases_on `items em` >> rename1 `items em = (res,st)` >>
     Cases_on `res` >> simp[return_def]) >>
  `!tail. items (em with gas_obs := tail) = (INL vs,em with gas_obs := tail)` by
    (qpat_assum `items em = _` mp_tac >>
     Cases_on `bd` >> Cases_on `tr` >>
     simp[NoAsms,Abbr `items`,array_iterator_results_storage,result_array_length_def,
          get_storage_backend_eq,get_storage_def,bind_def,ignore_bind_def,
          check_def,assert_def,return_def,AllCaseEqs()]) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    (qpat_assum `len = LENGTH vs` (rewrite_tac o single o SYM) >>
     `len <= n` by decide_tac >> simp[FUN_EQ_THM,compatible_bound_def,check_def,assert_def,return_def]) >>
  qabbrev_tac `cur = if reread then SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)
                      else NONE` >>
  `cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE)` by simp[Abbr `cur`,Abbr `reread`] >>
  `body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
   gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em` by
    (qpat_assum `!vs cur. _ ==> body_for_full_ok_mods _ _ _ _ _ _ vs /\ _` irule >>
     simp[return_def]) >>
  `body_for_full_ok_mods c.ce_modules exps cx tyv id loop_body vs` by simp[] >>
  suspend "rounds"
QED

Resume for_captured_storage_continue_rounds_cut_kept[rounds]:
  drule_all bodyFullForArrayRoundTheory.for_nonslot_increment_slice >>
  disch_then (qx_choosel_then [`si`,`sk`,`sl`,`sm`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all range_body_compiler_pair >>
  disch_then (qx_choosel_then [`bc1`,`shadow_body_end`] (map_every assume_tac o CONJUNCTS)) >>
  `shadow_body_end = shadow_sbBody` by metis_tac[pairTheory.PAIR_EQ] >>
  pop_assum SUBST_ALL_TAC >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all body_inv_no_phi_mods >> simp[]) >>
  qabbrev_tac `Live = \H k rs ee GG tt s.
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c,id,env,typ,loop_body)
      (start,sa,s0,G0,tn0) (em,se,bop,tr,slot,tyv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd) (H,k,rs,ee,GG,tt,s)` >>
  qabbrev_tac `Keep = \s tn. keep_ctor ==> ctor_immutable_kept lo
    (stmts_accesses mods [For id typ (Array e) n loop_body]) c cx s0 tn0 s tn` >>
  qabbrev_tac `Step = \s tn t tt. keep_ctor ==>
    ctor_immutable_kept lo (stmts_accesses mods loop_body) c cx s tn t tt` >>
  qabbrev_tac `Inv = \H rs ee GG tt s.
    body_const_cells_agree mods cx env ee /\ (?k. Live H k rs ee GG tt s) /\
    (!fn inst u. frag_reachable ctx func s fn inst u ==> dalloca_fmp_headroom inst u) /\
    Keep s tt` >>
  qabbrev_tac `Done = \H ee GG tt t.
    for_array_loop_post (DF,lo,d,ctx,func) c cx lctx
      (start,sa,s0,G0,tn0) sb H (INL ()) ee GG tt t /\ Keep t tt` >>
  suspend "static"
QED

Resume for_captured_storage_continue_rounds_cut_kept[static]:
  `~z.vs_halted` by
    (qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ _ /\ for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `H0` (drule_then (strip_assume_tac o
         REWRITE_RULE [forCapturedStorageLiveTheory.for_captured_storage_live_def] o cj 3))) >>
     first_assum ACCEPT_TAC) >>
  `sa.cs_next_var <= sd.cs_next_var /\ sd.cs_next_var <= saCopy.cs_next_var /\
    shead.cs_next_var <= saCopy.cs_next_var /\ saCopy.cs_next_var <= sbCopy.cs_next_var /\
    saCopy.cs_next_var <= si.cs_next_var /\ sa.cs_next_var <= sb.cs_next_var /\
    se.cs_next_var <= saCopy.cs_next_var /\ sa.cs_next_id <= sbCopy.cs_next_id /\
    sa.cs_next_var <= sbCopy.cs_next_var /\ se.cs_next_var <= sbCopy.cs_next_var` by suspend "ages" >>
  `!x. not_fresh_at sa x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x /\ not_fresh_at sb x` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`sa.cs_next_var <= sd.cs_next_var`,`sd.cs_next_var <= saCopy.cs_next_var`,
        `saCopy.cs_next_var <= sbCopy.cs_next_var`,`sa.cs_next_var <= sb.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[not_fresh_at_def] >> metis_tac[LESS_EQ_TRANS]) >>
  `~not_fresh_at sa p /\ ~not_fresh_at sd p` by suspend "item_age" >>
  `~not_fresh_at sa idx /\ ~not_fresh_at sa dv /\ ~not_fresh_at sa next_var /\
    p <> idx /\ p <> next_var /\
    (!x. lvo = Var x ==> x <> idx /\ x <> next_var) /\
    (!x. bop = Var x ==> x <> idx /\ x <> next_var)` by suspend "fresh" >>
  `~reread ==> shead.cs_next_id - 1 = (shead.cs_next_id - 2) + 1` by suspend "cond_ids" >>
  `~block_is_terminated sb` by
    (qpat_assum `sb.cs_current_insts = []` (fn th => simp[NoAsms,th,block_is_terminated_def])) >>
  suspend "prepare_body"
QED

Resume for_captured_storage_continue_rounds_cut_kept[ages]:
  `ci_mono se sd` by
    (qpat_assum `(case bd of Fixed _ => comp_return _ | Dynamic _ => _) se = (lvo,sd)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `bd` >> simp[comp_return_def]
     >- simp[ci_mono_def,cs_extends_def] >>
     metis_tac[ci_mono_compile_ptr_load,pairTheory.SND]) >>
  map_every (fn q => qpat_assum q (mp_tac o CONJUNCT2 o REWRITE_RULE [ci_mono_def]))
    [`ci_mono sa sd`,`ci_mono se sd`,`ci_mono sd saA`,`ci_mono saA shead`,
     `ci_mono shead saCopy`,`ci_mono saCopy sbCopy`,`ci_mono sbCopy sbBody`,
     `ci_mono sbBody sj`,`ci_mono sj sb`] >>
  qpat_assum `si.cs_next_var = sj.cs_next_var` SUBST1_TAC >>
  POP_ASSUM_LIST (K ALL_TAC) >> decide_tac
QED

Resume for_captured_storage_continue_rounds_cut_kept[item_age]:
  `p = STRING #"%" (toString sd.cs_next_var)` by
    (qpat_assum `compile_alloc_buffer nb sd = _`
       (mp_tac o cj 1 o MATCH_MP loweringHaltTheory.compile_alloc_buffer_insts) >> simp[NoAsms]) >>
  map_every (fn q => qpat_assum q mp_tac)
    [`p = STRING _ _`,`sa.cs_next_var <= sd.cs_next_var`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[not_fresh_at_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Resume for_captured_storage_continue_rounds_cut_kept[fresh]:
  map_every (fn q => qpat_assum q mp_tac)
    [`EVERY (\p. ~not_fresh_at sd p) [idx;dv;next_var]`,
     `ALL_DISTINCT [p;idx;dv;next_var]`, `sa.cs_next_var <= sd.cs_next_var`,
     `!x. bop = Var x \/ lvo = Var x ==> not_fresh_at sd x`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[DISJ_IMP_THM,FORALL_AND_THM] >>
  metis_tac[not_fresh_at_mono]
QED

Resume for_captured_storage_continue_rounds_cut_kept[cond_ids]:
  disch_tac >>
  `cb.bb_instructions = [mk_inst (shead.cs_next_id - 2) EQ [Var idx;lvo] [dv];
     mk_inst (shead.cs_next_id - 1) JNZ [Var dv;Label exit;Label bod] []]` by
    (qpat_assum `cb.bb_instructions = if _ then _ else _` (rewrite_tac o single) >>
     qpat_assum `~reread` (fn th => simp[NoAsms,th])) >>
  `MEM cb func.fn_blocks` by
    (qpat_assum `lookup_block cond func.fn_blocks = SOME cb`
       (ACCEPT_TAC o MATCH_MP venomExecPropsTheory.lookup_block_MEM)) >>
  drule_all mmWfProofsTheory.fn_inst_ids_distinct_block >>
  qpat_assum `cb.bb_instructions = [mk_inst _ EQ _ _; _]`
    (fn th => simp[NoAsms,th,mk_inst_def]) >> decide_tac
QED

Resume for_captured_storage_continue_rounds_cut_kept[prepare_body]:
  `FLOOKUP c.ce_vars id = NONE` by
    (irule bodySimDeclCasesTheory.declared_name_unbound >>
     goal_assum (drule_at (Pat `type_stmt _ _ _ = _`)) >> simp[NoAsms] >> first_assum ACCEPT_TAC) >>
  `!l. FLOOKUP c.ce_vars id = SOME l ==> ?q sz. l = PtrVar q sz` by
    (qpat_assum `FLOOKUP c.ce_vars id = NONE` (fn th => simp[NoAsms,th])) >>
  drule_all_then assume_tac bodySimDeclCasesTheory.declare_local_same_frame >>
  drule_all_then (map_every assume_tac o CONJUNCTS) declare_local_ptr >>
  `bc.ce_return_buf = c.ce_return_buf /\ bc.ce_imm_alloca = c.ce_imm_alloca` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (fn th => conj_tac
         >- (mp_tac (AP_TERM ``\c. c.ce_return_buf`` th) >> simp[NoAsms]) >>
         mp_tac (AP_TERM ``\c. c.ce_imm_alloca`` th) >> simp[NoAsms])) >>
  `!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sbCopy x` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `bc.ce_return_buf = c.ce_return_buf` (SUBST_ALL_TAC o SYM) >>
     qpat_assum `!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
       (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then (ACCEPT_TAC o cj 2))) >>
  `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x` by
    (rpt strip_tac >>
     qpat_assum `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
       (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then (ACCEPT_TAC o cj 3))) >>
  `bc.ce_module_vars = c.ce_module_vars` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (mp_tac o AP_TERM ``\env. env.ce_module_vars``) >> simp[NoAsms]) >>
  drule_all_then strip_assume_tac for_body_allocation_guards >>
  `bc.ce_modules = c.ce_modules` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (mp_tac o AP_TERM ``\env. env.ce_modules``) >> simp[NoAsms]) >>
  `!H. dead_lo_ok H (DF H) lo bc cx` by
    (gen_tac >> qpat_assum `same_frame c bc`
       (fn th => rewrite_tac[dead_lo_ok_def,MATCH_MP bodyPtrDefsTheory.same_frame_is_ctor th]) >>
     qpat_assum `bc.ce_modules = c.ce_modules` (rewrite_tac o single) >>
     qpat_assum `!H. dead_lo_ok H (DF H) lo c cx`
       (qspec_then `H` (ACCEPT_TAC o REWRITE_RULE [dead_lo_ok_def]))) >>
  `frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty` by suspend "ret_frame" >>
  suspend "source_body"
QED

Resume for_captured_storage_continue_rounds_cut_kept[ret_frame]:
  qpat_assum `frame_ret_ok_full_mods mods _ _ _ c _`
    (mk_asm "original_ret" o REWRITE_RULE [bodyFullPostsModsTheory.frame_ret_ok_full_mods_def]) >>
  rewrite_tac[bodyFullPostsModsTheory.frame_ret_ok_full_mods_def] >>
  rpt gen_tac >> strip_tac >> asm "original_ret" irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (irule same_frame_trans >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> (metisTools.METIS_TAC [])
QED

Resume for_captured_storage_continue_rounds_cut_kept[source_body]:
  `bc.ce_module = c.ce_module` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (mp_tac o AP_TERM ``\env. env.ce_module``) >> simp[NoAsms]) >>
  `contract_inv mods exps ctx bc cx /\ module_body_inv mods bc.ce_module tops bc cx` by
    (qpat_assum `bc.ce_module = c.ce_module` (rewrite_tac o single) >>
     drule_all_then ACCEPT_TAC body_inv_same_frame_mods) >>
  drule_then assume_tac supportedStmtsTheory.supported_loop_body_contract >>
  drule_then assume_tac bodySimDeclCasesTheory.body_for_exprs_ok >>
  drule_all_then assume_tac bodyExprPreFactsTheory.for_declare_stmts_exprs_ok >>
  `!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) loop_body ==>
     EXISTS (occurs_abi_decode_target target o SND) mods` by
    (gen_tac >> disch_tac >>
     qpat_assum `!target. supported_stmt_expr_exists _ (For _ _ _ _ _) ==> _` irule >>
     simp[NoAsms,supportedStmtTraverseTheory.supported_stmt_expr_exists_def] >>
     disj2_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `IS_SOME (type_stmts _ _ _)`
    (qx_choose_then `env_b` assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  qpat_assum `call_evaluation_safe cx (int_calls_stmt (For _ _ _ _ _))`
    (assume_tac o MATCH_MP vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_right o
     REWRITE_RULE [vyperTypeCallGraphTheory.int_calls_stmt_def]) >>
  suspend "prepare_head"
QED

Resume for_captured_storage_continue_rounds_cut_kept[prepare_head]:
  `0 < type_slot_size tyv` by
    (irule vyperTypeSystemTheory.assignable_type_slot_size_pos >>
     qexistsl [`get_tenv cx`,`typ`] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `env_consistent env cx em`
       (SUBST1_TAC o SYM o MATCH_MP vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv) >>
     first_assum ACCEPT_TAC) >>
  `!l. lvo <> Label l` by
    (qpat_assum `(case bd of Fixed _ => _ | Dynamic _ => _) se = (lvo,sd)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `bd` >> simp[comp_return_def]
     >- (disch_then (SUBST1_TAC o SYM o CONJUNCT1) >> simp[]) >>
     disch_then (ACCEPT_TAC o MATCH_MP fragFuelExprHelpersTheory.compile_ptr_load_not_label)) >>
  `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!p. bop = Var p \/ lvo = Var p ==> not_fresh_at sd p`,
        `sd.cs_next_var <= saCopy.cs_next_var`,`saCopy.cs_next_var <= sbCopy.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono,LESS_EQ_TRANS]) >>
  `not_fresh_at saCopy idx /\ not_fresh_at saCopy p /\
   not_fresh_at sbCopy idx /\ not_fresh_at sbCopy p /\ not_fresh_at si idx` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`not_fresh_at shead idx`,`not_fresh_at shead p`,`shead.cs_next_var <= saCopy.cs_next_var`,
        `saCopy.cs_next_var <= sbCopy.cs_next_var`,`saCopy.cs_next_var <= si.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono,LESS_EQ_TRANS]) >>
  `local_ptrs_reserved c sbCopy /\ local_ptrs_reserved bc saCopy` by
    (conj_tac >- (irule local_ptrs_reserved_next_var >> qexists `saCopy` >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >> suspend "bc_reserved") >>
  `!scs. lookup_scopes id scs = NONE ==> not_local_ptr bc (FEMPTY::scs) p` by
    (rpt strip_tac >> irule localPtrsPropsTheory.not_local_ptr_name_update >>
     qexistsl [`c`,`id`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     irule exprSimOperandsTheory.fresh_not_local_ptr >> qexists `sd` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "head_code"
QED

Resume for_captured_storage_continue_rounds_cut_kept[bc_reserved]:
  `local_ptrs_reserved bc saD` by drule_all_then ACCEPT_TAC declare_local_reserved >>
  irule local_ptrs_reserved_next_var >> qexists `saD` >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  map_every (fn q => qpat_assum q mp_tac)
    [`saD = sd with cs_next_var := sd.cs_next_var + 1`,
     `compile_alloc_buffer nb sd = _`, `ci_mono saA shead`, `ci_mono shead saCopy`] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[compile_alloc_buffer_def,emit_op_def,fresh_var_def,comp_bind_def,comp_return_def,
       emit_inst_def,fresh_id_def,comp_ignore_bind_def,emit_def,ci_mono_def] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Resume for_captured_storage_continue_rounds_cut_kept[head_code]:
  qabbrev_tac `ai = mk_inst sd.cs_next_id ALLOCA [Lit (n2w nb)] [p]` >>
  `MEM ai (fn_insts func) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [p] /\
    ai.inst_id = sd.cs_next_id /\ sa.cs_next_id <= ai.inst_id` by
    (conj_tac >-
       (irule compileAllocaProvenanceTheory.fn_has_code_current_member >>
        qexistsl [`sd`,`saA`] >> reverse conj_tac >- first_assum ACCEPT_TAC >>
        qpat_assum `compile_alloc_buffer nb sd = _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP loweringHaltTheory.compile_alloc_buffer_insts) >>
        qpat_assum `saA.cs_current_insts = _` SUBST1_TAC >> simp[Abbr `ai`]) >>
     simp[NoAsms,Abbr `ai`,mk_inst_def] >>
     qpat_assum `aidItem = sd.cs_next_id` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `compile_iter_elem_copy bc (Var ep) (Var p) (type_slot_size tyv) (slot_loc tr) T typ typ saCopy = ((),sbCopy)` by
    (simp[NoAsms,compile_iter_elem_copy_def,comp_ignore_bind_def,comp_bind_def,comp_return_def] >>
     qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >>
     qpat_assum `compile_slot_to_memory (Var ep) _ _ _ _ = _` (fn th => simp[NoAsms,th])) >>
  qpat_assum `fn_has_code saCopy sbCopy func` mp_tac >>
  qpat_assum `sbCopy = slot_copy_final _ _ _ _ _` (fn th => rewrite_tac[th]) >>
  disch_then (strip_assume_tac o MATCH_MP copyExecutionTheory.slot_copy_lookup) >>
  `~block_is_terminated sbCopy` by
    (qpat_assum `sbCopy = slot_copy_final _ _ _ _ _` SUBST1_TAC >>
     simp[NoAsms,copyExecutionTheory.slot_copy_final_def,block_is_terminated_def]) >>
  suspend "package"
QED

Resume for_captured_storage_continue_rounds_cut_kept[package]:
  `Keep z tn` by
    (simp[NoAsms,Abbr `Keep`] >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ _ /\
         for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `H0` (drule_then strip_assume_tac)) >>
     qpat_assum `ctor_immutable_kept lo (expr_accesses _ e) c cx s0 tn0 u tu` (fn entry =>
       qpat_assum `ctor_immutable_kept lo [] c cx u tu z tn` (fn setup =>
         MATCH_MP ctor_immutable_kept_append (CONJ entry setup)
         |> REWRITE_RULE [APPEND_NIL]
         |> (fn frame => irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
               ctor_immutable_kept_accesses_mono) frame)))) >>
     qpat_assum `c.ce_modules = mods`
       (fn eq => simp[NoAsms,eq,storage_for_expr_accesses])) >>
  qexistsl [`vs`,`cur`,`z`,`G`,`tn`,`Inv`,`Done`] >>
  conj_tac >-
    (qpat_assum `cur = if array_iter_rereads_length _ _ _ _ then _ else _` mp_tac >>
     simp[NoAsms,Abbr `reread`]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ _ /\ for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     conj_tac >- first_assum ACCEPT_TAC >> simp[NoAsms,Abbr `Inv`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qexists `0` >> simp[NoAsms,Abbr `Live`] >> first_assum ACCEPT_TAC) >>
     conj_tac >-
       (qpat_assum `gas_origin_ptr_path _ (u,Gu,tu) [] (OK z,G,tn)`
          (mp_then (Pos hd) mp_tac gas_origin_ptr_path_dalloca_fmp_headroom) >>
        asm_rewrite_tac[]) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >-
    (rpt gen_tac >> simp[NoAsms,Abbr `Done`,Abbr `Keep`,for_array_loop_post_def,Abbr `start`] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "cons" >>
  suspend "nil"
QED

Resume for_captured_storage_continue_rounds_cut_kept[cons]:
  rpt gen_tac >> strip_tac >>
  rename1 `!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H (a::rs) ei g tt s` >>
  `reread ==> (?cap. bd = Dynamic cap) /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    for_index_in_bounds cx (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len))
      (LENGTH rs) ei = (INL T,ei)` by
    (strip_tac >>
     qpat_assum `reread ==> (?cap. _) /\ _` (drule_then strip_assume_tac) >>
     conj_tac >- (qexists `cap` >> first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!gs. for_index_in_bounds cx cur _ _ = _` (qspec_then `ei.gas_obs` mp_tac) >>
     qpat_assum `reread:bool` (fn flag =>
       qpat_assum `len = LENGTH vs` (fn size =>
         simp[NoAsms,flag,size,Abbr `cur`,evaluation_state_component_equality]))) >>
  `!H. valid_horizon cx st0 H ei.storage_trace ==> ?k. Live H k (a::rs) ei g tt s` by
    (qx_gen_tac `H` >> disch_tac >> qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `H` (drule_then mp_tac)) >> simp[NoAsms,Abbr `Inv`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `body_const_cells_agree mods cx env ei` by
    (qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace` mp_tac) >>
     qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
       (fn th => simp[NoAsms,Abbr `Inv`,REWRITE_RULE [storage_trace_domain_def] th]) >>
     disch_then (ACCEPT_TAC o cj 1)) >>
  `!fn inst u. frag_reachable ctx func s fn inst u ==> dalloca_fmp_headroom inst u` by
    (qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace` mp_tac) >>
     qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
       (fn th => simp[NoAsms,Abbr `Inv`,REWRITE_RULE [storage_trace_domain_def] th]) >>
     disch_then (ACCEPT_TAC o cj 3)) >>
  `Keep s tt` by
    (qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace` mp_tac) >>
     qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
       (fn th => simp[NoAsms,Abbr `Inv`,REWRITE_RULE [storage_trace_domain_def] th]) >>
     disch_then (ACCEPT_TAC o cj 4)) >>
  `!t tn. Step s tt t tn ==> Keep t tn` by
    (simp[NoAsms,Abbr `Step`,Abbr `Keep`] >> rpt strip_tac >>
     with_storage_abbrev `Abbrev (Keep = _)` (fn keep =>
       qpat_assum `Keep s tt` (mp_tac o BETA_RULE o PURE_REWRITE_RULE [keep])) >>
     qpat_assum `keep_ctor:bool` (fn flag => simp[NoAsms,flag]) >> disch_tac >>
     qpat_assum `keep_ctor ==> ctor_immutable_kept lo _ c cx s tt t _`
       (drule_then (fn frame =>
         qpat_assum `ctor_immutable_kept lo _ c cx s0 tn0 s tt` (fn prev =>
           MATCH_MP ctor_immutable_kept_append (CONJ prev frame)
           |> (fn combined => irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
                 ctor_immutable_kept_accesses_mono) combined))))) >>
     simp[NoAsms,MEM_APPEND,DISJ_IMP_THM,storage_for_body_accesses]) >>
  qabbrev_tac `RoundExit = \H (res:bool + vyperState$exception) ee gt r. ?ex. res = INR ex /\
    for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
    (!ir t. r = IntRet ir t ==> Keep t (SND gt))` >>
  `gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0
    (do v <- read_result cx a; push_scope_with_var id tyv v;
        finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
    (ei,s,g,tt)
    (\H res ee GG tn t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee GG tn t) /\
        (~b ==> body_const_cells_agree mods cx env ee /\ Keep t tn /\ ?j. Live H j rs ee GG tn t))
    RoundExit /\
    Extra a rs ei s g tt`
  suffices_by
    (strip_tac >> reverse conj_tac >- first_assum ACCEPT_TAC >>
     irule gasOutcomeFullPostPathModsTheory.gas_outcome_full_mods_post_path >>
     with_storage_abbrev `Abbrev (Keep = _)` (fn keep =>
       with_storage_abbrev `Abbrev (RoundExit = _)` (fn exit =>
         qpat_assum `gas_outcome_full_mods _ _ _ _ _ (ei,s,g,tt) _ RoundExit`
           (irule_at Any o BETA_RULE o PURE_REWRITE_RULE [keep,exit]))) >>
     rpt gen_tac >> BETA_TAC >> strip_tac >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >> rename1 `_ = INL b` >> qexists `b` >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     disch_tac >> simp[NoAsms,Abbr `Inv`] >>
     qpat_assum `~b ==> body_const_cells_agree _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qpat_assum `Live H _ rs ee _ _ _` (irule_at Any)) >>
     reverse conj_tac >- (simp[NoAsms,Abbr `Keep`] >> first_assum ACCEPT_TAC) >>
     qpat_assum `gas_origin_ptr_path _ (s,g,tt) _ (OK _,_,_)`
       (mp_then (Pos hd) mp_tac gas_origin_ptr_path_dalloca_fmp_headroom) >> asm_rewrite_tac[]) >>
  suspend "cons_stages"
QED

Resume for_captured_storage_continue_rounds_cut_kept[cons_stages]:
  `!H. valid_horizon cx st0 H ei.storage_trace ==> Live H (len - LENGTH (a::rs)) (a::rs) ei g tt s` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> ?k. Live _ _ _ _ _ _ _`
       (drule_then (qx_choose_then `k` assume_tac)) >>
     `len - LENGTH (a::rs) = k` by
       (qpat_assum `Abbrev (Live = _)` (fn def =>
          qpat_assum `Live H k _ _ _ _ _`
            (mp_tac o BETA_RULE o PURE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] def])) >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        rewrite_tac[forCapturedStorageLiveTheory.for_captured_storage_live_def] >> strip_tac >>
        `LENGTH (a::rs) = LENGTH vs - k` by
          (qpat_assum `a::rs = DROP k vs` (fn th => rewrite_tac[th,LENGTH_DROP])) >>
        qpat_assum `k <= len` mp_tac >> qpat_assum `len = LENGTH vs` mp_tac >>
        qpat_assum `LENGTH (a::rs) = LENGTH vs - k` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  with_storage_abbrev `Abbrev (Live = _)` (fn live =>
    qpat_x_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Live _ _ _ _ _ _ _`
      (assume_tac o BETA_RULE o PURE_REWRITE_RULE [live,LENGTH])) >>
  `storage_trace_domain cx st0 ei.storage_trace ==>
    gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (ei,s,g,tt)
      (\H res eb GG tz z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (ei with gas_obs := []) v /\
          read_result cx a ei = (INL v,ei) /\
          for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
            (cx,c,bc,extend_local env id typ F,sbCopy,loop_body)
            (start,sa,s0,G0,tn0) (idx,p,dst,lvo,len,ai,nb) (H,eb,j,z,GG,tz) /\
          eval_operand bop z = SOME slot /\ op_taint tz bop = {} /\ a::rs = DROP j vs /\
          (keep_ctor ==> ctor_immutable_kept lo [] c cx s tt z tz))
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
        (!ir t. r = IntRet ir t ==> keep_ctor ==>
          ctor_immutable_kept lo (stmts_accesses mods loop_body) c cx s tt t (SND gt)))` by
    suspend "head_cut" >>
  reverse conj_tac >- suspend "extra" >>
  `gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0
    (do v <- read_result cx a; push_scope_with_var id tyv v;
        finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
    (ei,s,g,tt)
    (\H res ee GG tn t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\
        (b ==> for_array_loop_post (DF,lo,d,ctx,func) c cx lctx
          (start,sa,s0,G0,tn0) sb H (INL ()) ee GG tn t /\ Step s tt t tn) /\
        (~b ==> body_const_cells_agree mods cx env ee /\ Step s tt t tn /\
          ?j. Live H j rs ee GG tn t))
    (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
      (!ir t. r = IntRet ir t ==> Step s tt t (SND gt)))`
  suffices_by suspend "round_outcome" >>
  simp[NoAsms,Abbr `Live`,Abbr `Step`] >>
  irule (Q.INST [`keep_ctor` |-> `keep_ctor`] for_captured_storage_round_from_head_kept) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `len - SUC (LENGTH rs)` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `cur` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `bindings` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bc`,`bc1`,`env_b`,`exit`,`incr`,`ai`,`next_var`,`ret_ty`,
    `sbCopy`,`sbBody`,`shadow_func`,`shadow_sbCopy`,`shadow_sbBody`,`si`,`sj`,`sk`,`sl`,`sm`,`tops`] >>
  qpat_assum `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x`
    (strip_assume_tac o SIMP_RULE bool_ss [IMP_CONJ_THM,FORALL_AND_THM]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut_kept[round_outcome]:
  disch_tac >> irule gas_outcome_full_mods_post_mono >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ (ei,s,g,tt) _ _` (irule_at Any) >>
  BETA_TAC >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qexists `b` >>
      qpat_assum `res = INL b` (fn eq => simp[NoAsms,Abbr `Done`,eq]) >>
      conj_tac >-
        (disch_tac >>
         qpat_assum `b ==> for_array_loop_post _ _ _ _ _ _ _ _ _ _ _ _ /\ _`
           (drule_then strip_assume_tac) >>
         conj_tac >- first_assum ACCEPT_TAC >>
         first_assum (drule_then ACCEPT_TAC)) >>
      disch_tac >>
      qpat_assum `~b ==> body_const_cells_agree _ _ _ _ /\ _`
        (drule_then strip_assume_tac) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum (drule_then ACCEPT_TAC) >>
      goal_assum (drule_at Any)) >>
  simp[NoAsms,Abbr `RoundExit`] >> rpt strip_tac >>
  qexists `ex` >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt strip_tac >>
  qpat_assum `!t tn. Step s tt t tn ==> Keep t tn` irule >>
  qpat_assum `!ir t. r = IntRet ir t ==> Step s tt t _` (drule_then ACCEPT_TAC)
QED

Resume for_captured_storage_continue_rounds_cut_kept[extra]:
  qpat_assum `storage_trace_domain _ _ _ ==> gas_outcome_full_mods _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!a rs ei ss gg tt bc bc1 env_b exit incr sb0 sb1 sh0 sh1 idx p dst lvo len inst nb bop vs cur. _ ==> _`
    irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (`valid_horizon cx st0 (storage_trace_horizon ei.storage_trace) ei.storage_trace` by
       (qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
          (ACCEPT_TAC o REWRITE_RULE [storage_trace_domain_def])) >>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace`
          (drule_then (strip_assume_tac o
            REWRITE_RULE [forCapturedStorageLiveTheory.for_captured_storage_live_def]))) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `env_b` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `cur` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bc`,`bc1`,`bop`,`dst`,`exit`,`idx`,`incr`,`ai`,`len`,`lvo`,`nb`,`p`,
            `sbCopy`,`sbBody`,`shadow_sbCopy`,`shadow_sbBody`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x`
       (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  irule gas_outcome_full_mods_post_mono >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ _ (ei,s,g,tt) _ _` (irule_at Any) >>
  BETA_TAC >> conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qexistsl [`v`,`j`] >> asm_rewrite_tac[]) >>
  rpt gen_tac >> strip_tac >> qexists `ex` >> asm_rewrite_tac[]
QED

Resume for_captured_storage_continue_rounds_cut_kept[head_cut]:
  disch_tac >>
  qpat_assum `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x`
    (strip_assume_tac o SIMP_RULE bool_ss [IMP_CONJ_THM,FORALL_AND_THM]) >>
  qpat_assum `c.ce_modules = mods` (pure_rewrite_tac o single o SYM) >>
  irule gas_outcome_full_mods_post_mono >>
  mp_tac (Q.INST [`c0` |-> `c`,`sa0` |-> `sa`,`e0` |-> `start`,`sbExpr` |-> `se`,
    `sa` |-> `saCopy`,`sb0` |-> `sbCopy`,`h` |-> `shead.cs_next_id`,`st` |-> `saD`,
    `inst` |-> `ai`,`G` |-> `g`,`tn` |-> `tt`,`explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
    `iid` |-> `shead.cs_next_id - 6`,`jid` |-> `shead.cs_next_id - 1`,
`outs` |-> `writes`]
    (CONV_RULE (REDEPTH_CONV (FIRST_CONV [REWR_CONV LET_THM,BETA_CONV]))
      (Q.SPEC `loop_body` for_captured_storage_head_full_kept))) >>
  impl_keep_tac >- suspend "head_static" >>
  disch_then (irule_at Any o REWRITE_RULE [ETA_AX] o CONJUNCT2) >> BETA_TAC >>
  reverse conj_tac >- simp[] >>
  rpt gen_tac >> strip_tac >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rename [`read_result cx a ei = (INL v,ei)`,`a::rs = DROP k vs`] >> qexistsl [`v`,`k`] >>
  pure_rewrite_tac[for_captured_storage_round_scope_def,for_captured_storage_round_entry_def] >>
  qpat_x_assum `ee = (ei with <|scopes := _; gas_obs := []|>)` SUBST_ALL_TAC >>
  conj_tac >- REFL_TAC >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disch_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut_kept[head_static]:
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >>
     qpat_assum `saCopy.cs_current_insts = _` (fn th => simp[NoAsms,th])) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `ALL_DISTINCT legacy` mp_tac >> simp[NoAsms,Abbr `legacy`]) >>
  conj_tac >-
    (qpat_assum `Abbrev (writes = _)` (ACCEPT_TAC o REWRITE_RULE[markerTheory.Abbrev_def])) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >> qpat_assum `!x. lvo = Var x \/ bop = Var x ==> ~MEM x writes` irule >>
     disj1_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >> qpat_assum `!x. lvo = Var x \/ bop = Var x ==> ~MEM x writes` irule >>
     disj2_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >> qexists `len - SUC (LENGTH rs)` >>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> for_captured_storage_live _ _ _ _ _ _ _`
       (drule_then ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut_kept[nil]:
  map_every qx_gen_tac [`rs`,`ei`,`s`,`gg`,`tt`] >>
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!H. valid_horizon cx st0 H _ ==> Inv H _ _ _ _ _` mp_tac >>
  simp[NoAsms,Abbr `Inv`,Abbr `Live`,Abbr `Done`] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [IMP_CONJ_THM,FORALL_AND_THM]) >>
  ASM_CASES_TAC ``reread:bool`` >- suspend "checked_stop" >>
  suspend "entry_bound_stop"
QED

Resume for_captured_storage_continue_rounds_cut_kept[entry_bound_stop]:
  `rs = []` by
    (qpat_assum `rs = [] \/ _` mp_tac >>
     qpat_assum `~reread` (fn th => simp[NoAsms,th,Abbr `cur`,for_index_in_bounds_def,return_def])) >>
  qpat_x_assum `rs = []` SUBST_ALL_TAC >>
  `?t G1 tn1. !H. valid_horizon cx st0 H ei.storage_trace ==>
    gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s,gg,tt) [] (OK t,G1,tn1) /\
    for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (start,sa,s0,G0,tn0)
      sb H (INL ()) (ei with gas_obs := []) G1 tn1 t /\ t.vs_memory = s.vs_memory /\
    tn1.t_mem = tt.t_mem`
  suffices_by finish_storage_stop_tac >>
  irule for_captured_storage_nil_full_frame >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`cb`,`bd`,`bod`,`bop`,`cond`,`dst`,`dv`,`shead.cs_next_id - 2`,
    `em`,`env`,`exit`,`exps`,`id`,`idx`,`len`,`lvo`,`nb`,`p`,`se`,`sd`,`slot`,`loop_body`,`tr`,`typ`,`tyv`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `cb.bb_instructions = if _ then _ else _` (fn insts =>
    qpat_assum `~reread` (fn flag => simp[NoAsms,insts,flag,get_instruction_def])) >>
  AP_THM_TAC >> AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  qpat_assum `~reread ==> _` (drule_then ACCEPT_TAC)
QED

Resume for_captured_storage_continue_rounds_cut_kept[checked_stop]:
  qpat_assum `reread ==> (?cap. _) /\ _` (drule_then strip_assume_tac) >>
  qpat_x_assum `bd = Dynamic cap` SUBST_ALL_TAC >>
  qpat_assum `rs = [] \/ _` mp_tac >>
  qpat_assum `reread:bool` (fn th => simp[NoAsms,th,Abbr `cur`]) >>
  disch_tac >>
  `?t G1 tn1. !H. valid_horizon cx st0 H ei.storage_trace ==>
    gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
      (s,gg,tt) [] (OK t,G1,tn1) /\
    for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (start,sa,s0,G0,tn0)
      sb H (INL ()) (ei with gas_obs := []) G1 tn1 t /\ t.vs_memory = s.vs_memory /\
    tn1.t_mem = tt.t_mem`
  suffices_by finish_storage_stop_tac >>
  irule for_captured_storage_checked_stop_frame >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`bod`,`bop`,`cap`,`cb`,`cond`,`dst`,`em`,`env`,`exit`,`exps`,`id`,
    `idx`,`shead.cs_next_id - 6`,`shead.cs_next_id - 1`,`len`,`lvo`,`name`,`nb`,
    `p`,`rs`,`se`,`sd`,`slot`,`loop_body`,`tr`,`typ`,`tyv`,`vs`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise for_captured_storage_continue_rounds_cut_kept

Theorem for_captured_storage_continue_rounds_cut:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  (contract_inv mods exps ctx c cx /\ module_body_inv mods c.ce_module tops c cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists
    (unallocated_bare_global_root c env) (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) /\
  (!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
                  (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) /\
  (!a rs ei s G tn bc bc1 env_b exit incr sb0 sb1 shadow_sb0 shadow_sb1
     idx p dst lvo len inst nb bop vs cur.
    (contract_inv mods exps ctx bc cx /\ module_body_inv mods bc.ce_module tops bc cx) /\
    shadow_body_inv_mods mods exps ctx shadow_ctx /\
    supported_stmts (main_module mods) bindings loop_body /\
    (!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) loop_body ==>
       EXISTS (occurs_abi_decode_target target o SND) mods) /\
    type_stmts (extend_local env id typ F) ret_ty loop_body = SOME env_b /\
    stmts_exprs_ok bc loop_body /\ call_evaluation_safe cx (int_calls_stmts loop_body) /\
    frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty /\
    stmts_env bc (InLoop exit incr) ret_ty loop_body sb0 = (bc1,sb1) /\
    stmts_env (gas_shadow_env T bc) (InLoop exit incr) ret_ty (MAP gas_shadow_stmt loop_body)
      shadow_sb0 = (gas_shadow_env T bc1,shadow_sb1) /\
    gas_shadow_state sb0 shadow_sb0 /\ gas_shadow_state sb1 shadow_sb1 /\
    fn_has_code sb0 sb1 func /\ fn_has_code shadow_sb0 shadow_sb1 shadow_func /\
    (!H. dead_lo_ok H (DF H) lo bc cx) /\ local_ptrs_reserved bc sb0 /\
    (!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb0 x) /\
    ~block_is_terminated sb0 /\ not_fresh_at sb0 idx /\ not_fresh_at sb0 p /\
    (!x. lvo = Var x ==> not_fresh_at sb0 x) /\ (!lbl. lvo <> Label lbl) /\
    ~s.vs_halted /\ (!f i t. frag_reachable ctx func s f i t ==> dalloca_fmp_headroom i t) /\
    body_const_cells_agree mods cx env ei /\
    gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) (stmt_res_ok lctx) ei /\
    (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
      (INL T,ei with gas_obs := gs)) /\
    storage_trace_domain cx st0 ei.storage_trace /\
    lookup_scopes id ei.scopes = NONE /\
    gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (ei,s,G,tn)
      (\H res eb GG tt z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (ei with gas_obs := []) v /\
          read_result cx a ei = (INL v,ei) /\
          for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
            (cx,c,bc,extend_local env id typ F,sb0,loop_body)
            (es with gas_obs := obs,sa,s0,G0,tn0) (idx,p,dst,lvo,len,inst,nb) (H,eb,j,z,GG,tt) /\
          eval_operand bop z = SOME slot /\ op_taint tt bop = {} /\ a::rs = DROP j vs)
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r) ==>
    Extra a rs ei s G tn) ==>
  ?vs cur z G tn Inv Done.
    cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
        (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
        (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
    em.gas_obs = [] /\ ~u.vs_halted /\ ~z.vs_halted /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (u,Gu,tu) [] (OK z,G,tn) /\ Inv H vs em G tn z) /\
    (!H ee GG tt t. Done H ee GG tt t ==>
      for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb H (INL ()) ee GG tt t) /\
    (!a rs ei s G tn.
      ~s.vs_halted /\ storage_trace_domain cx st0 ei.storage_trace /\
      (!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H (a::rs) ei G tn s) /\
      gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) (stmt_res_ok lctx) ei /\
      (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
        (INL T,ei with gas_obs := gs)) ==>
      gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
        (do v <- read_result cx a; push_scope_with_var id tyv v;
            finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
        (ei,s,G,tn)
        (\H res ee GG tt t. ee.gas_obs = [] /\ ~t.vs_halted /\
          ?b. res = INL b /\ (b ==> Done H ee GG tt t) /\ (~b ==> Inv H rs ee GG tt t))
        (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r) /\
      Extra a rs ei s G tn) /\
    (!rs ei s G tn.
      ~s.vs_halted /\ storage_trace_domain cx st0 ei.storage_trace /\
      (!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H rs ei G tn s) /\
      (rs = [] \/ FST (for_index_in_bounds cx cur (PRE (LENGTH rs)) ei) = INL F) ==>
      ?t G1 tn1. !H. valid_horizon cx st0 H ei.storage_trace ==>
        gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (s,G,tn) [] (OK t,G1,tn1) /\ Done H (ei with gas_obs := []) G1 tn1 t)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`sty` |-> `typ`, `fty` |-> `typ`]
    bodyFullForArrayRoundTheory.for_nonslot_array_layout_full_with_increment) >>
  disch_then (qx_choosel_then [`vv0`,`se0`,`she`,`loc`,`lvo`,`sd`,`bc`,`saD`,`saA`,`p`,`nb`,`aidItem`,
     `entry`,`cond`,`bod`,`incr`,`exit`,`idx`,`invalid`,`valid`,`dv`,`next_var`,`shead`,
     `stride`,`off_op`,`sMul`,`sum_op`,`sAdd`,`addr`,`saCopy`,`sbCopy`,
     `sbBody`,`sj`,`shadow_sbCopy`,`shadow_sbBody`] (map_every assume_tac o CONJUNCTS)) >>
  qpat_assum `for_nonslot_layout _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o SIMP_RULE bool_ss
      [bodyFullForArrayRoundTheory.for_nonslot_layout_def,
       bodyFullForArrayRoundTheory.nonslot_iter_stage_def, punnable_reflexive,
       comp_return_def, LET_THM, pairTheory.FST, pairTheory.SND, optionTheory.option_case_def]) >>
  `vv0 = vv /\ se0 = se` by metis_tac[pairTheory.PAIR_EQ] >>
  qpat_x_assum `vv0 = vv` SUBST_ALL_TAC >> qpat_x_assum `se0 = se` SUBST_ALL_TAC >>
  qabbrev_tac `H0 = storage_trace_horizon em.storage_trace` >>
  `valid_horizon cx st0 H0 em.storage_trace` by fs[Abbr `H0`,storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon cx st0 H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS o
       REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  qabbrev_tac `start = es with gas_obs := obs` >>
  `eval_expr cx e start = (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em)` by
    (drule_all_then mp_tac (cj 1 for_array_replay_empty) >> simp[Abbr `start`]) >>
  `c.ce_modules = mods` by drule_then ACCEPT_TAC bodyInvCodePropsTheory.contract_inv_cenv_modules >>
  `expr_body_pre_mods mods c cx env e start` by
    simp[Abbr `start`,exprSimAbiDecodeComposeTheory.abi_decode_pre_mods_gas_obs] >>
  `body_const_cells_agree mods cx env em` by
    (irule body_const_cells_agree_expr >>
     qpat_assum `eval_expr cx e start = _`
       (irule_at (Pat `eval_expr _ _ _ = _`)) >>
     drule_then assume_tac exprBodyPrePropsTheory.expr_body_pre_mods_well_typed >>
     simp[Abbr `start`]) >>
  suspend "capture"
QED

Resume for_captured_storage_continue_rounds_cut[capture]:
  `!H. valid_horizon cx st0 H em.storage_trace ==>
    vv_post H ctx func c cx e start sa se s0 em (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) vv u /\
    storage_well_formed_on cx start (FST H) /\ storage_well_formed_on cx em (FST H) /\
    stmt_state_rel H ctx func c cx em u /\ ghost_inv_at (DF H) lo d c cx em Gu tu u` by
    suspend "horizon" >>
  qpat_assum `!H. valid_horizon _ _ _ _ ==> vv_post _ _ _ _ _ _ start _ _ _ _ _ _ _ /\ _`
    (qspec_then `H0` (drule_then (map_every assume_tac o CONJUNCTS))) >>
  drule_at_then (Pat `vv_post _ _ _ _ _ _ start _ _ _ _ _ _ _`) drule_all for_storage_iterator_operand >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?p. vv = LocatedValue _ _ /\ _` strip_assume_tac >>
  `loc = slot_loc tr` by fs[vv_location_def] >>
  drule_all_then (map_every assume_tac o CONJUNCTS) for_captured_storage_code >>
  qpat_x_assum `?ov tot ep cb bb. _`
    (strip_assume_tac o SIMP_RULE bool_ss
      [bodyFullForArrayRoundTheory.nonslot_iter_stage_def, punnable_reflexive,
       comp_return_def, pairTheory.FST, optionTheory.option_case_def]) >>
  qabbrev_tac `bop = vv_operand vv` >>
  qabbrev_tac `reread = array_iter_rereads_length c bd (slot_loc tr) loop_body` >>
  `!x. bop = Var x ==> not_fresh_at se x` by
    (simp[NoAsms, Abbr `bop`] >> drule_all_then (ACCEPT_TAC o REWRITE_RULE [copy_old_operand_def])
       reasonEndpointResourcesPtrTheory.compile_expr_old_operand) >>
  suspend "guard_code"
QED

Resume for_captured_storage_continue_rounds_cut[guard_code]:
  qabbrev_tac `name = λi. STRING #"%" (toString (shead.cs_next_var - 5 + i))` >>
  `reread ==> (?cap. bd = Dynamic cap) /\
    cb.bb_instructions = iter_checked_prefix tr (shead.cs_next_id - 6) name bop idx lvo ++
      [mk_inst (shead.cs_next_id - 1) JNZ [Var (name 4); Label exit; Label bod] []] /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\ ~MEM p (MAP name [0;1;2;3;4]) /\
    (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
    (!x. MEM x (MAP name [0;1;2;3;4]) ==> ~not_fresh_at sa x)` by
    (strip_tac >>
     `array_iter_rereads_length c bd loc loop_body` by
       (qpat_assum `loc = slot_loc tr` (rewrite_tac o single) >> simp[Abbr `reread`]) >>
     drule_all for_captured_storage_guard_code >>
     disch_then (CONJUNCTS_THEN2 (qx_choose_then `cap` assume_tac)
       (qx_choosel_then [`checked_block`,`checked_name`] strip_assume_tac)) >>
     `checked_block = cb` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `checked_block = cb` SUBST_ALL_TAC >>
     `checked_name = name` by simp[Abbr `name`] >>
     qpat_x_assum `checked_name = name` SUBST_ALL_TAC >>
     conj_tac >- (qexists `cap` >> first_assum ACCEPT_TAC) >>
     qpat_assum `Abbrev (bop = _)` (SUBST1_TAC o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     gen_tac >> strip_tac >>
     qpat_assum `!x. MEM x (MAP name _) ==> _ /\ _` (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  `cb.bb_instructions = (if reread then
    iter_checked_prefix tr (shead.cs_next_id - 6) name bop idx lvo ++
       [mk_inst (shead.cs_next_id - 1) JNZ [Var (name 4);Label exit;Label bod] []]
    else [mk_inst (shead.cs_next_id - 2) EQ [Var idx;lvo] [dv];
          mk_inst (shead.cs_next_id - 1) JNZ [Var dv;Label exit;Label bod] []])` by
    (ASM_CASES_TAC ``reread:bool``
     >- (asm_simp_tac bool_ss [boolTheory.COND_CLAUSES]) >>
     qpat_assum `~reread` (fn th => simp[NoAsms,th]) >>
     qpat_assum `cb.bb_instructions = iter_condition_insts _ _ _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `Abbrev (reread <=> _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     asm_simp_tac bool_ss [iter_condition_insts_def, boolTheory.COND_CLAUSES, listTheory.APPEND,
                           Abbr `bop`]) >>
  suspend "guard_vars"
QED

Resume for_captured_storage_continue_rounds_cut[guard_vars]:
  qabbrev_tac `writes = (if reread then MAP name [0;1;2;3;4] else [dv]) ++
    (case bd of Fixed _ => [ov;ep] | Dynamic _ => [ov;tot;ep])` >>
  qabbrev_tac `legacy = if (case bd of Fixed _ => F | Dynamic _ => T)
    then [dv;ov;tot;ep] else [dv;ov;ep]` >>
  `!x. MEM x writes ==> MEM x legacy \/ (reread /\ MEM x (MAP name [0;1;2;3;4]))` by
    (map_every (fn q => qpat_assum q mp_tac) [`Abbrev (writes = _)`,`Abbrev (legacy = _)`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[markerTheory.Abbrev_def] >> rpt strip_tac >>
     Cases_on `reread` >> Cases_on `bd` >> fs[MEM_APPEND] >> metis_tac[]) >>
  `reread ==> ~MEM idx (MAP name [0;1;2;3;4]) /\ ~MEM p (MAP name [0;1;2;3;4]) /\
    (!x. lvo = Var x \/ bop = Var x ==> ~MEM x (MAP name [0;1;2;3;4])) /\
    (!x. MEM x (MAP name [0;1;2;3;4]) ==> ~not_fresh_at sa x)` by
    (strip_tac >>
     qpat_assum `reread ==> (?cap. _) /\ _` (drule_then strip_assume_tac) >>
     conj_tac >-
       (qpat_assum `ALL_DISTINCT (idx :: MAP name _)` mp_tac >>
        rewrite_tac[listTheory.ALL_DISTINCT] >> strip_tac >> first_assum ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!x. MEM x writes ==> ~not_fresh_at sa x` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!x. MEM x writes ==> _`,`!x. MEM x legacy ==> _`,
        `reread ==> ~MEM idx (MAP name _) /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `~MEM idx writes /\ ~MEM p writes` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!x. MEM x writes ==> MEM x legacy \/ _`,`~MEM idx legacy`,`~MEM p legacy`,
        `reread ==> ~MEM idx (MAP name _) /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `!x. lvo = Var x \/ bop = Var x ==> ~MEM x writes` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!x. MEM x writes ==> MEM x legacy \/ _`,
        `!x. lvo = Var x \/ bop = Var x ==> ~MEM x legacy`,
        `reread ==> ~MEM idx (MAP name _) /\ _`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  suspend "initial"
QED

Resume for_captured_storage_continue_rounds_cut[horizon]:
  gen_tac >> disch_tac >>
  `valid_horizon cx st0 H es.storage_trace` by
    (`valid_horizon cx st0 H start.storage_trace` suffices_by simp[Abbr `start`] >>
     irule (Q.ISPEC `eval_expr cx e` (Q.GEN `f` valid_horizon_frame)) >>
     qexistsl [`e`,`INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)))`,`em`] >>
     simp[cj 5 evaluate_storage_trace_frame]) >>
  qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> for_array_expr_endpoint _ _ _ _ _ _ _ _ _ _ _ _`
    (qspec_then `H` (drule_then (map_every assume_tac o CONJUNCTS o
       REWRITE_RULE [for_array_expr_endpoint_def]))) >>
  qpat_assum `vv_post H _ _ _ _ _ es _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vv_post_def]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[Abbr `start`,vv_post_initial_gas] >>
  conj_tac >-
    (`storage_well_formed_on cx es (FST H)` by simp[] >>
     `storage_well_formed_on cx (es with gas_obs := obs) (FST H) =
      storage_well_formed_on cx es (FST H)` by
       (irule storage_well_formed_on_backends >> simp[]) >>
     simp[Abbr `start`]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut[initial]:
  drule_then strip_assume_tac type_stmt_for_projection >>
  `expr_sim_inv_mods mods c cx env em` by
    (irule bodySimStmtFactsTheory.expr_body_pre_eval_result_mods >>
     qpat_assum `eval_expr cx e start = _` (irule_at Any) >> first_assum ACCEPT_TAC) >>
  `env_consistent env cx em` by
    (irule exprBodyPrePropsTheory.expr_sim_inv_mods_env >> goal_assum (drule_at Any)) >>
  `lookup_scopes id em.scopes = NONE` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`env_consistent env cx em`, `id NOTIN FDOM env.var_types`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `lookup_scopes id em.scopes` >>
     simp[env_consistent_def,env_scopes_consistent_def,FLOOKUP_DEF] >> metis_tac[]) >>
  `expr_body_pre_mods c.ce_modules c cx env e start /\ expr_sim_inv_mods c.ce_modules c cx env em` by
    simp[] >>
  `stride = type_slot_size tyv /\ type_memory_bytes c typ = 32 * type_slot_size tyv` by
    (qpat_assum `stride = elem_size_in_location c (slot_loc tr) typ` SUBST1_TAC >>
     simp[slot_loc_def,NoAsms] >>
     conj_tac >- (irule (cj 1 for_storage_element_layout) >> qexistsl [`cx`,`env`,`em`,`mods`] >>
                   rpt conj_tac >> first_assum ACCEPT_TAC) >>
     irule (cj 2 for_storage_element_layout) >> qexistsl [`cx`,`env`,`em`,`mods`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `bound_length bd < dimword (:256)` by
    (qpat_assum `evaluate_type _ (expr_type e) = SOME _` mp_tac >>
     qpat_assum `expr_type e = ArrayT typ bd` (rewrite_tac o single) >>
     MATCH_ACCEPT_TAC typed_copy_array_count_bound) >>
  `type_memory_bytes c typ < 2 ** 64` by
    (qhdtm_assum `stmt_exprs_ok` mp_tac >> simp[NoAsms,stmt_exprs_ok_def,Once allocLimitsTheory.alloc_limits_stmt_def]) >>
  `nb < dimword (:256) /\ 32 * type_slot_size tyv <= nb` by
    (reverse conj_tac >- simp[] >> irule LESS_TRANS >> qexists `2 ** 64` >>
     conj_tac >- (qpat_assum `nb = type_memory_bytes c typ` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
     simp[dimword_def,NoAsms]) >>
  `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by
    (qpat_assum `return_buf_frame d c sa s0` (fn th => POP_ASSUM_LIST (K (mp_tac th))) >>
     Cases_on `d` >> simp[return_buf_frame_def,pairTheory.FORALL_PROD,pairTheory.EXISTS_PROD] >>
     PairCases_on `x` >> rw[return_buf_frame_def] >> gvs[]) >>
  `!x sz. c.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x` by fs[ret_pc_ok_def] >>
  qpat_assum `vv_post H0 _ _ _ _ _ start _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [vv_post_def]) >>
  `alloca_frame c start sa s0 c em u /\ ghost_kept_at lo c start sa G0 tn0 s0 Gu tu` by
    (conj_tac >- simp[Abbr `start`] >>
     qpat_assum `ghost_kept_at lo c es sa G0 tn0 s0 Gu tu` (mp_tac o REWRITE_RULE [ghost_kept_at_def]) >>
     simp[NoAsms,Abbr `start`,ghost_kept_at_def] >>
     strip_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
  `bop = vv_operand vv` by simp[Abbr `bop`] >>
  drule_all for_captured_storage_initial_full >>
  disch_then (qspecl_then [`exps`,`gas_explicit_sites ctx shadow_ctx`,`PG`]
    (qx_choosel_then [`vs`,`len`,`dst`,`z`,`G`,`tn`] (map_every assume_tac o CONJUNCTS))) >>
  suspend "source"
QED

Resume for_captured_storage_continue_rounds_cut[source]:
  qabbrev_tac `items = array_iterator_results cx (expr_type e)
    (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)))` >>
  `items em = (INL vs,em)` by
    (qpat_assum `eval_iterator cx (Array e) start = _` mp_tac >>
     simp[NoAsms,Once evaluate_def,bind_def] >>
     qpat_assum `eval_expr cx e start = _` (fn th => simp[NoAsms,th]) >>
     qpat_assum `Abbrev (items = _)` (fn th =>
       rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
     Cases_on `items em` >> rename1 `items em = (res,st)` >>
     Cases_on `res` >> simp[return_def]) >>
  `!tail. items (em with gas_obs := tail) = (INL vs,em with gas_obs := tail)` by
    (qpat_assum `items em = _` mp_tac >>
     Cases_on `bd` >> Cases_on `tr` >>
     simp[NoAsms,Abbr `items`,array_iterator_results_storage,result_array_length_def,
          get_storage_backend_eq,get_storage_def,bind_def,ignore_bind_def,
          check_def,assert_def,return_def,AllCaseEqs()]) >>
  `check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return ()` by
    (qpat_assum `len = LENGTH vs` (rewrite_tac o single o SYM) >>
     `len <= n` by decide_tac >> simp[FUN_EQ_THM,compatible_bound_def,check_def,assert_def,return_def]) >>
  qabbrev_tac `cur = if reread then SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)
                      else NONE` >>
  `cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE)` by simp[Abbr `cur`,Abbr `reread`] >>
  `body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
   gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em` by
    (qpat_assum `!vs cur. _ ==> body_for_full_ok_mods _ _ _ _ _ _ vs /\ _` irule >>
     simp[return_def]) >>
  `body_for_full_ok_mods c.ce_modules exps cx tyv id loop_body vs` by simp[] >>
  suspend "rounds"
QED

Resume for_captured_storage_continue_rounds_cut[rounds]:
  drule_all bodyFullForArrayRoundTheory.for_nonslot_increment_slice >>
  disch_then (qx_choosel_then [`si`,`sk`,`sl`,`sm`] (map_every assume_tac o CONJUNCTS)) >>
  drule_all range_body_compiler_pair >>
  disch_then (qx_choosel_then [`bc1`,`shadow_body_end`] (map_every assume_tac o CONJUNCTS)) >>
  `shadow_body_end = shadow_sbBody` by metis_tac[pairTheory.PAIR_EQ] >>
  pop_assum SUBST_ALL_TAC >>
  `!bb. MEM bb func.fn_blocks ==> phi_prefix_length bb.bb_instructions = 0` by
    (rpt strip_tac >> drule_all body_inv_no_phi_mods >> simp[]) >>
  qabbrev_tac `Live = \H k rs ee GG tt s.
    for_captured_storage_live exps (DF,lo,d,ctx,func,cx,c,id,env,typ,loop_body)
      (start,sa,s0,G0,tn0) (em,se,bop,tr,slot,tyv,bd,vs,len)
      (lvo,idx,cond) (p,dst,nb,sd) (H,k,rs,ee,GG,tt,s)` >>
  qabbrev_tac `Inv = \H rs ee GG tt s.
    body_const_cells_agree mods cx env ee /\ (?k. Live H k rs ee GG tt s) /\
    (!fn inst u. frag_reachable ctx func s fn inst u ==> dalloca_fmp_headroom inst u)` >>
  qabbrev_tac `Done = \H ee GG tt t.
    for_array_loop_post (DF,lo,d,ctx,func) c cx lctx
      (start,sa,s0,G0,tn0) sb H (INL ()) ee GG tt t` >>
  suspend "static"
QED

Resume for_captured_storage_continue_rounds_cut[static]:
  `~z.vs_halted` by
    (qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `H0` (drule_then (strip_assume_tac o
         REWRITE_RULE [forCapturedStorageLiveTheory.for_captured_storage_live_def] o CONJUNCT2))) >>
     first_assum ACCEPT_TAC) >>
  `sa.cs_next_var <= sd.cs_next_var /\ sd.cs_next_var <= saCopy.cs_next_var /\
    shead.cs_next_var <= saCopy.cs_next_var /\ saCopy.cs_next_var <= sbCopy.cs_next_var /\
    saCopy.cs_next_var <= si.cs_next_var /\ sa.cs_next_var <= sb.cs_next_var /\
    se.cs_next_var <= saCopy.cs_next_var /\ sa.cs_next_id <= sbCopy.cs_next_id /\
    sa.cs_next_var <= sbCopy.cs_next_var /\ se.cs_next_var <= sbCopy.cs_next_var` by suspend "ages" >>
  `!x. not_fresh_at sa x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x /\ not_fresh_at sb x` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`sa.cs_next_var <= sd.cs_next_var`,`sd.cs_next_var <= saCopy.cs_next_var`,
        `saCopy.cs_next_var <= sbCopy.cs_next_var`,`sa.cs_next_var <= sb.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[not_fresh_at_def] >> metis_tac[LESS_EQ_TRANS]) >>
  `~not_fresh_at sa p /\ ~not_fresh_at sd p` by suspend "item_age" >>
  `~not_fresh_at sa idx /\ ~not_fresh_at sa dv /\ ~not_fresh_at sa next_var /\
    p <> idx /\ p <> next_var /\
    (!x. lvo = Var x ==> x <> idx /\ x <> next_var) /\
    (!x. bop = Var x ==> x <> idx /\ x <> next_var)` by suspend "fresh" >>
  `~reread ==> shead.cs_next_id - 1 = (shead.cs_next_id - 2) + 1` by suspend "cond_ids" >>
  `~block_is_terminated sb` by
    (qpat_assum `sb.cs_current_insts = []` (fn th => simp[NoAsms,th,block_is_terminated_def])) >>
  suspend "prepare_body"
QED

Resume for_captured_storage_continue_rounds_cut[ages]:
  `ci_mono se sd` by
    (qpat_assum `(case bd of Fixed _ => comp_return _ | Dynamic _ => _) se = (lvo,sd)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `bd` >> simp[comp_return_def]
     >- simp[ci_mono_def,cs_extends_def] >>
     metis_tac[ci_mono_compile_ptr_load,pairTheory.SND]) >>
  map_every (fn q => qpat_assum q (mp_tac o CONJUNCT2 o REWRITE_RULE [ci_mono_def]))
    [`ci_mono sa sd`,`ci_mono se sd`,`ci_mono sd saA`,`ci_mono saA shead`,
     `ci_mono shead saCopy`,`ci_mono saCopy sbCopy`,`ci_mono sbCopy sbBody`,
     `ci_mono sbBody sj`,`ci_mono sj sb`] >>
  qpat_assum `si.cs_next_var = sj.cs_next_var` SUBST1_TAC >>
  POP_ASSUM_LIST (K ALL_TAC) >> decide_tac
QED

Resume for_captured_storage_continue_rounds_cut[item_age]:
  `p = STRING #"%" (toString sd.cs_next_var)` by
    (qpat_assum `compile_alloc_buffer nb sd = _`
       (mp_tac o cj 1 o MATCH_MP loweringHaltTheory.compile_alloc_buffer_insts) >> simp[NoAsms]) >>
  map_every (fn q => qpat_assum q mp_tac)
    [`p = STRING _ _`,`sa.cs_next_var <= sd.cs_next_var`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[not_fresh_at_def] >>
  metis_tac[arithmeticTheory.LESS_EQ_REFL]
QED

Resume for_captured_storage_continue_rounds_cut[fresh]:
  map_every (fn q => qpat_assum q mp_tac)
    [`EVERY (\p. ~not_fresh_at sd p) [idx;dv;next_var]`,
     `ALL_DISTINCT [p;idx;dv;next_var]`, `sa.cs_next_var <= sd.cs_next_var`,
     `!x. bop = Var x \/ lvo = Var x ==> not_fresh_at sd x`] >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[DISJ_IMP_THM,FORALL_AND_THM] >>
  metis_tac[not_fresh_at_mono]
QED

Resume for_captured_storage_continue_rounds_cut[cond_ids]:
  disch_tac >>
  `cb.bb_instructions = [mk_inst (shead.cs_next_id - 2) EQ [Var idx;lvo] [dv];
     mk_inst (shead.cs_next_id - 1) JNZ [Var dv;Label exit;Label bod] []]` by
    (qpat_assum `cb.bb_instructions = if _ then _ else _` (rewrite_tac o single) >>
     qpat_assum `~reread` (fn th => simp[NoAsms,th])) >>
  `MEM cb func.fn_blocks` by
    (qpat_assum `lookup_block cond func.fn_blocks = SOME cb`
       (ACCEPT_TAC o MATCH_MP venomExecPropsTheory.lookup_block_MEM)) >>
  drule_all mmWfProofsTheory.fn_inst_ids_distinct_block >>
  qpat_assum `cb.bb_instructions = [mk_inst _ EQ _ _; _]`
    (fn th => simp[NoAsms,th,mk_inst_def]) >> decide_tac
QED

Resume for_captured_storage_continue_rounds_cut[prepare_body]:
  `FLOOKUP c.ce_vars id = NONE` by
    (irule bodySimDeclCasesTheory.declared_name_unbound >>
     goal_assum (drule_at (Pat `type_stmt _ _ _ = _`)) >> simp[NoAsms] >> first_assum ACCEPT_TAC) >>
  `!l. FLOOKUP c.ce_vars id = SOME l ==> ?q sz. l = PtrVar q sz` by
    (qpat_assum `FLOOKUP c.ce_vars id = NONE` (fn th => simp[NoAsms,th])) >>
  drule_all_then assume_tac bodySimDeclCasesTheory.declare_local_same_frame >>
  drule_all_then (map_every assume_tac o CONJUNCTS) declare_local_ptr >>
  `bc.ce_return_buf = c.ce_return_buf /\ bc.ce_imm_alloca = c.ce_imm_alloca` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (fn th => conj_tac
         >- (mp_tac (AP_TERM ``\c. c.ce_return_buf`` th) >> simp[NoAsms]) >>
         mp_tac (AP_TERM ``\c. c.ce_imm_alloca`` th) >> simp[NoAsms])) >>
  `!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sbCopy x` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `bc.ce_return_buf = c.ce_return_buf` (SUBST_ALL_TAC o SYM) >>
     qpat_assum `!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
       (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then (ACCEPT_TAC o cj 2))) >>
  `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb x` by
    (rpt strip_tac >>
     qpat_assum `!x sz. c.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x`
       (drule_then assume_tac) >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then (ACCEPT_TAC o cj 3))) >>
  `bc.ce_module_vars = c.ce_module_vars` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (mp_tac o AP_TERM ``\env. env.ce_module_vars``) >> simp[NoAsms]) >>
  drule_all_then strip_assume_tac for_body_allocation_guards >>
  `bc.ce_modules = c.ce_modules` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (mp_tac o AP_TERM ``\env. env.ce_modules``) >> simp[NoAsms]) >>
  `!H. dead_lo_ok H (DF H) lo bc cx` by
    (gen_tac >> qpat_assum `same_frame c bc`
       (fn th => rewrite_tac[dead_lo_ok_def,MATCH_MP bodyPtrDefsTheory.same_frame_is_ctor th]) >>
     qpat_assum `bc.ce_modules = c.ce_modules` (rewrite_tac o single) >>
     qpat_assum `!H. dead_lo_ok H (DF H) lo c cx`
       (qspec_then `H` (ACCEPT_TAC o REWRITE_RULE [dead_lo_ok_def]))) >>
  `frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty` by suspend "ret_frame" >>
  suspend "source_body"
QED

Resume for_captured_storage_continue_rounds_cut[ret_frame]:
  qpat_assum `frame_ret_ok_full_mods mods _ _ _ c _`
    (mk_asm "original_ret" o REWRITE_RULE [bodyFullPostsModsTheory.frame_ret_ok_full_mods_def]) >>
  rewrite_tac[bodyFullPostsModsTheory.frame_ret_ok_full_mods_def] >>
  rpt gen_tac >> strip_tac >> asm "original_ret" irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (irule same_frame_trans >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  rpt conj_tac >> (metisTools.METIS_TAC [])
QED

Resume for_captured_storage_continue_rounds_cut[source_body]:
  `bc.ce_module = c.ce_module` by
    (qpat_assum `bc with <|ce_vars := _; ce_var_type := _; ce_dynarray_capacity := _|> = c`
       (mp_tac o AP_TERM ``\env. env.ce_module``) >> simp[NoAsms]) >>
  `contract_inv mods exps ctx bc cx /\ module_body_inv mods bc.ce_module tops bc cx` by
    (qpat_assum `bc.ce_module = c.ce_module` (rewrite_tac o single) >>
     drule_all_then ACCEPT_TAC body_inv_same_frame_mods) >>
  drule_then assume_tac supportedStmtsTheory.supported_loop_body_contract >>
  drule_then assume_tac bodySimDeclCasesTheory.body_for_exprs_ok >>
  drule_all_then assume_tac bodyExprPreFactsTheory.for_declare_stmts_exprs_ok >>
  `!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) loop_body ==>
     EXISTS (occurs_abi_decode_target target o SND) mods` by
    (gen_tac >> disch_tac >>
     qpat_assum `!target. supported_stmt_expr_exists _ (For _ _ _ _ _) ==> _` irule >>
     simp[NoAsms,supportedStmtTraverseTheory.supported_stmt_expr_exists_def] >>
     disj2_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `IS_SOME (type_stmts _ _ _)`
    (qx_choose_then `env_b` assume_tac o REWRITE_RULE [optionTheory.IS_SOME_EXISTS]) >>
  qpat_assum `call_evaluation_safe cx (int_calls_stmt (For _ _ _ _ _))`
    (assume_tac o MATCH_MP vyperTypeCallStackSoundnessTheory.call_evaluation_safe_append_right o
     REWRITE_RULE [vyperTypeCallGraphTheory.int_calls_stmt_def]) >>
  suspend "prepare_head"
QED

Resume for_captured_storage_continue_rounds_cut[prepare_head]:
  `0 < type_slot_size tyv` by
    (irule vyperTypeSystemTheory.assignable_type_slot_size_pos >>
     qexistsl [`get_tenv cx`,`typ`] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `env_consistent env cx em`
       (SUBST1_TAC o SYM o MATCH_MP vyperTypeEvalCaseProofsTheory.env_consistent_type_defs_get_tenv) >>
     first_assum ACCEPT_TAC) >>
  `!l. lvo <> Label l` by
    (qpat_assum `(case bd of Fixed _ => _ | Dynamic _ => _) se = (lvo,sd)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `bd` >> simp[comp_return_def]
     >- (disch_then (SUBST1_TAC o SYM o CONJUNCT1) >> simp[]) >>
     disch_then (ACCEPT_TAC o MATCH_MP fragFuelExprHelpersTheory.compile_ptr_load_not_label)) >>
  `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`!p. bop = Var p \/ lvo = Var p ==> not_fresh_at sd p`,
        `sd.cs_next_var <= saCopy.cs_next_var`,`saCopy.cs_next_var <= sbCopy.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono,LESS_EQ_TRANS]) >>
  `not_fresh_at saCopy idx /\ not_fresh_at saCopy p /\
   not_fresh_at sbCopy idx /\ not_fresh_at sbCopy p /\ not_fresh_at si idx` by
    (map_every (fn q => qpat_assum q mp_tac)
       [`not_fresh_at shead idx`,`not_fresh_at shead p`,`shead.cs_next_var <= saCopy.cs_next_var`,
        `saCopy.cs_next_var <= sbCopy.cs_next_var`,`saCopy.cs_next_var <= si.cs_next_var`] >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[not_fresh_at_mono,LESS_EQ_TRANS]) >>
  `local_ptrs_reserved c sbCopy /\ local_ptrs_reserved bc saCopy` by
    (conj_tac >- (irule local_ptrs_reserved_next_var >> qexists `saCopy` >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >> suspend "bc_reserved") >>
  `!scs. lookup_scopes id scs = NONE ==> not_local_ptr bc (FEMPTY::scs) p` by
    (rpt strip_tac >> irule localPtrsPropsTheory.not_local_ptr_name_update >>
     qexistsl [`c`,`id`] >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     irule exprSimOperandsTheory.fresh_not_local_ptr >> qexists `sd` >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "head_code"
QED

Resume for_captured_storage_continue_rounds_cut[bc_reserved]:
  `local_ptrs_reserved bc saD` by drule_all_then ACCEPT_TAC declare_local_reserved >>
  irule local_ptrs_reserved_next_var >> qexists `saD` >> reverse conj_tac >- first_assum ACCEPT_TAC >>
  map_every (fn q => qpat_assum q mp_tac)
    [`saD = sd with cs_next_var := sd.cs_next_var + 1`,
     `compile_alloc_buffer nb sd = _`, `ci_mono saA shead`, `ci_mono shead saCopy`] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  simp[compile_alloc_buffer_def,emit_op_def,fresh_var_def,comp_bind_def,comp_return_def,
       emit_inst_def,fresh_id_def,comp_ignore_bind_def,emit_def,ci_mono_def] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Resume for_captured_storage_continue_rounds_cut[head_code]:
  qabbrev_tac `ai = mk_inst sd.cs_next_id ALLOCA [Lit (n2w nb)] [p]` >>
  `MEM ai (fn_insts func) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [p] /\
    ai.inst_id = sd.cs_next_id /\ sa.cs_next_id <= ai.inst_id` by
    (conj_tac >-
       (irule compileAllocaProvenanceTheory.fn_has_code_current_member >>
        qexistsl [`sd`,`saA`] >> reverse conj_tac >- first_assum ACCEPT_TAC >>
        qpat_assum `compile_alloc_buffer nb sd = _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP loweringHaltTheory.compile_alloc_buffer_insts) >>
        qpat_assum `saA.cs_current_insts = _` SUBST1_TAC >> simp[Abbr `ai`]) >>
     simp[NoAsms,Abbr `ai`,mk_inst_def] >>
     qpat_assum `aidItem = sd.cs_next_id` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `compile_iter_elem_copy bc (Var ep) (Var p) (type_slot_size tyv) (slot_loc tr) T typ typ saCopy = ((),sbCopy)` by
    (simp[NoAsms,compile_iter_elem_copy_def,comp_ignore_bind_def,comp_bind_def,comp_return_def] >>
     qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >>
     qpat_assum `compile_slot_to_memory (Var ep) _ _ _ _ = _` (fn th => simp[NoAsms,th])) >>
  qpat_assum `fn_has_code saCopy sbCopy func` mp_tac >>
  qpat_assum `sbCopy = slot_copy_final _ _ _ _ _` (fn th => rewrite_tac[th]) >>
  disch_then (strip_assume_tac o MATCH_MP copyExecutionTheory.slot_copy_lookup) >>
  `~block_is_terminated sbCopy` by
    (qpat_assum `sbCopy = slot_copy_final _ _ _ _ _` SUBST1_TAC >>
     simp[NoAsms,copyExecutionTheory.slot_copy_final_def,block_is_terminated_def]) >>
  suspend "package"
QED

Resume for_captured_storage_continue_rounds_cut[package]:
  qexistsl [`vs`,`cur`,`z`,`G`,`tn`,`Inv`,`Done`] >>
  conj_tac >-
    (qpat_assum `cur = if array_iter_rereads_length _ _ _ _ then _ else _` mp_tac >>
     simp[NoAsms,Abbr `reread`]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `H` (drule_then strip_assume_tac)) >>
     conj_tac >- first_assum ACCEPT_TAC >> simp[NoAsms,Abbr `Inv`] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qexists `0` >> simp[NoAsms,Abbr `Live`] >> first_assum ACCEPT_TAC) >>
     qpat_assum `gas_origin_ptr_path _ (u,Gu,tu) [] (OK z,G,tn)`
       (mp_then (Pos hd) mp_tac gas_origin_ptr_path_dalloca_fmp_headroom) >>
     asm_rewrite_tac[]) >>
  conj_tac >-
    (rpt gen_tac >> simp[NoAsms,Abbr `Done`,for_array_loop_post_def,Abbr `start`] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- suspend "cons" >>
  suspend "nil"
QED

Resume for_captured_storage_continue_rounds_cut[cons]:
  rpt gen_tac >> strip_tac >>
  rename1 `!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H (a::rs) ei g tt s` >>
  `reread ==> (?cap. bd = Dynamic cap) /\
    ALL_DISTINCT (idx :: MAP name [0;1;2;3;4]) /\
    for_index_in_bounds cx (SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len))
      (LENGTH rs) ei = (INL T,ei)` by
    (strip_tac >>
     qpat_assum `reread ==> (?cap. _) /\ _` (drule_then strip_assume_tac) >>
     conj_tac >- (qexists `cap` >> first_assum ACCEPT_TAC) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `!gs. for_index_in_bounds cx cur _ _ = _` (qspec_then `ei.gas_obs` mp_tac) >>
     qpat_assum `reread:bool` (fn flag =>
       qpat_assum `len = LENGTH vs` (fn size =>
         simp[NoAsms,flag,size,Abbr `cur`,evaluation_state_component_equality]))) >>
  `!H. valid_horizon cx st0 H ei.storage_trace ==> ?k. Live H k (a::rs) ei g tt s` by
    (qx_gen_tac `H` >> disch_tac >> qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `H` (drule_then mp_tac)) >> simp[NoAsms,Abbr `Inv`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `body_const_cells_agree mods cx env ei` by
    (qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace` mp_tac) >>
     qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
       (fn th => simp[NoAsms,Abbr `Inv`,REWRITE_RULE [storage_trace_domain_def] th]) >>
     disch_then (ACCEPT_TAC o cj 1)) >>
  `!fn inst u. frag_reachable ctx func s fn inst u ==> dalloca_fmp_headroom inst u` by
    (qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Inv _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace` mp_tac) >>
     qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
       (fn th => simp[NoAsms,Abbr `Inv`,REWRITE_RULE [storage_trace_domain_def] th]) >>
     disch_then (ACCEPT_TAC o cj 3)) >>
  `gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0
    (do v <- read_result cx a; push_scope_with_var id tyv v;
        finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
    (ei,s,g,tt)
    (\H res ee GG tn t. ee.gas_obs = [] /\ ~t.vs_halted /\
      ?b. res = INL b /\ (b ==> Done H ee GG tn t) /\
        (~b ==> body_const_cells_agree mods cx env ee /\ ?j. Live H j rs ee GG tn t))
    (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r) /\
    Extra a rs ei s g tt`
  suffices_by
    (strip_tac >> reverse conj_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `gas_outcome_full_mods _ _ _ _ _ (ei,s,g,tt) _ _`
       (mp_then Any irule gasOutcomeFullPostPathModsTheory.gas_outcome_full_mods_post_path) >>
     rpt gen_tac >> BETA_TAC >> strip_tac >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >> rename1 `_ = INL b` >> qexists `b` >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     disch_tac >> simp[NoAsms,Abbr `Inv`] >>
     qpat_assum `~b ==> body_const_cells_agree _ _ _ _ /\ _`
       (drule_then strip_assume_tac) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- (qpat_assum `Live H _ rs ee _ _ _` (irule_at Any)) >>
     qpat_assum `gas_origin_ptr_path _ (s,g,tt) _ (OK _,_,_)`
       (mp_then (Pos hd) mp_tac gas_origin_ptr_path_dalloca_fmp_headroom) >> asm_rewrite_tac[]) >>
  suspend "cons_stages"
QED

Resume for_captured_storage_continue_rounds_cut[cons_stages]:
  `!H. valid_horizon cx st0 H ei.storage_trace ==> Live H (len - LENGTH (a::rs)) (a::rs) ei g tt s` by
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> ?k. Live _ _ _ _ _ _ _`
       (drule_then (qx_choose_then `k` assume_tac)) >>
     `len - LENGTH (a::rs) = k` by
       (qpat_assum `Abbrev (Live = _)` (fn def =>
          qpat_assum `Live H k _ _ _ _ _`
            (mp_tac o BETA_RULE o PURE_REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def] def])) >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        rewrite_tac[forCapturedStorageLiveTheory.for_captured_storage_live_def] >> strip_tac >>
        `LENGTH (a::rs) = LENGTH vs - k` by
          (qpat_assum `a::rs = DROP k vs` (fn th => rewrite_tac[th,LENGTH_DROP])) >>
        qpat_assum `k <= len` mp_tac >> qpat_assum `len = LENGTH vs` mp_tac >>
        qpat_assum `LENGTH (a::rs) = LENGTH vs - k` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> decide_tac) >>
     pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!H. valid_horizon _ _ H ei.storage_trace ==> Live _ _ _ _ _ _ _` mp_tac >>
  simp[NoAsms,Abbr `Live`,Abbr `Done`] >> disch_tac >>
  `storage_trace_domain cx st0 ei.storage_trace ==>
    gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) mods cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (ei,s,g,tt)
      (\H res eb GG tt z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (ei with gas_obs := []) v /\
          read_result cx a ei = (INL v,ei) /\
          for_captured_storage_round_entry exps (DF,lo,d,ctx,func)
            (cx,c,bc,extend_local env id typ F,sbCopy,loop_body)
            (start,sa,s0,G0,tn0) (idx,p,dst,lvo,len,ai,nb) (H,eb,j,z,GG,tt) /\
          eval_operand bop z = SOME slot /\ op_taint tt bop = {} /\ a::rs = DROP j vs)
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r)` by
    suspend "head_cut" >>
  reverse conj_tac >- suspend "extra" >>
  irule for_captured_storage_round_from_head >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `len - SUC (LENGTH rs)` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `cur` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `bindings` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bc`,`bc1`,`env_b`,`exit`,`incr`,`ai`,`next_var`,`ret_ty`,
    `sbCopy`,`sbBody`,`shadow_func`,`shadow_sbCopy`,`shadow_sbBody`,`si`,`sj`,`sk`,`sl`,`sm`,`tops`] >>
  qpat_assum `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x`
    (strip_assume_tac o SIMP_RULE bool_ss [IMP_CONJ_THM,FORALL_AND_THM]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut[extra]:
  qpat_assum `storage_trace_domain _ _ _ ==> gas_outcome_full_mods _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!a rs ei ss gg tt bc bc1 env_b exit incr sb0 sb1 sh0 sh1 idx p dst lvo len inst nb bop vs cur. _ ==> _`
    irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (`valid_horizon cx st0 (storage_trace_horizon ei.storage_trace) ei.storage_trace` by
       (qpat_assum `storage_trace_domain cx st0 ei.storage_trace`
          (ACCEPT_TAC o REWRITE_RULE [storage_trace_domain_def])) >>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> for_captured_storage_live _ _ _ _ _ _ _`
       (qspec_then `storage_trace_horizon ei.storage_trace`
          (drule_then (strip_assume_tac o
            REWRITE_RULE [forCapturedStorageLiveTheory.for_captured_storage_live_def]))) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `env_b` >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists `cur` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`bc`,`bc1`,`bop`,`dst`,`exit`,`idx`,`incr`,`ai`,`len`,`lvo`,`nb`,`p`,
            `sbCopy`,`sbBody`,`shadow_sbCopy`,`shadow_sbBody`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x`
       (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut[head_cut]:
  disch_tac >>
  qpat_assum `!x. lvo = Var x ==> not_fresh_at saCopy x /\ not_fresh_at sbCopy x`
    (strip_assume_tac o SIMP_RULE bool_ss [IMP_CONJ_THM,FORALL_AND_THM]) >>
  qpat_assum `c.ce_modules = mods` (pure_rewrite_tac o single o SYM) >>
  irule gas_outcome_full_mods_post_mono >>
  mp_tac (Q.INST [`c0` |-> `c`,`sa0` |-> `sa`,`e0` |-> `start`,`sbExpr` |-> `se`,
    `sa` |-> `saCopy`,`sb0` |-> `sbCopy`,`h` |-> `shead.cs_next_id`,`st` |-> `saD`,
    `inst` |-> `ai`,`G` |-> `g`,`tn` |-> `tt`,`explicit` |-> `gas_explicit_sites ctx shadow_ctx`,
    `iid` |-> `shead.cs_next_id - 6`,`jid` |-> `shead.cs_next_id - 1`,
`outs` |-> `writes`]
    (CONV_RULE (REDEPTH_CONV (FIRST_CONV [REWR_CONV LET_THM,BETA_CONV]))
      (Q.SPEC `loop_body` for_captured_storage_head_full))) >>
  impl_keep_tac >- suspend "head_static" >>
  disch_then (irule_at Any o REWRITE_RULE [ETA_AX] o CONJUNCT2) >> BETA_TAC >>
  reverse conj_tac >-
    (POP_ASSUM_LIST (K ALL_TAC) >> pure_rewrite_tac[for_array_loop_exit_def] >>
     metis_tac[haltExitProjTheory.halt_exit_INR_type]) >>
  rpt gen_tac >> strip_tac >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  rename [`read_result cx a ei = (INL v,ei)`,`a::rs = DROP k vs`] >> qexistsl [`v`,`k`] >>
  pure_rewrite_tac[for_captured_storage_round_scope_def,for_captured_storage_round_entry_def] >>
  qpat_x_assum `ee = (ei with <|scopes := _; gas_obs := []|>)` SUBST_ALL_TAC >>
  conj_tac >- REFL_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut[head_static]:
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at sa x ==> _` (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `stride = type_slot_size tyv` (SUBST1_TAC o SYM) >>
     qpat_assum `saCopy.cs_current_insts = _` (fn th => simp[NoAsms,th])) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `ALL_DISTINCT legacy` mp_tac >> simp[NoAsms,Abbr `legacy`]) >>
  conj_tac >-
    (qpat_assum `Abbrev (writes = _)` (ACCEPT_TAC o REWRITE_RULE[markerTheory.Abbrev_def])) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >> qpat_assum `!x. lvo = Var x \/ bop = Var x ==> ~MEM x writes` irule >>
     disj1_tac >> first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >> qpat_assum `!x. lvo = Var x \/ bop = Var x ==> ~MEM x writes` irule >>
     disj2_tac >> first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (gen_tac >> disch_tac >> qexists `len - SUC (LENGTH rs)` >>
     qpat_assum `!H. valid_horizon _ _ H ei.storage_trace ==> for_captured_storage_live _ _ _ _ _ _ _`
       (drule_then ACCEPT_TAC)) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume for_captured_storage_continue_rounds_cut[nil]:
  rpt gen_tac >> DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `!H. valid_horizon cx st0 H _ ==> Inv H _ _ _ _ _` mp_tac >>
  simp[NoAsms,Abbr `Inv`,Abbr `Live`,Abbr `Done`] >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [IMP_CONJ_THM,FORALL_AND_THM]) >>
  ASM_CASES_TAC ``reread:bool`` >- suspend "checked_stop" >>
  suspend "entry_bound_stop"
QED

Resume for_captured_storage_continue_rounds_cut[entry_bound_stop]:
  `rs = []` by
    (qpat_assum `rs = [] \/ _` mp_tac >>
     qpat_assum `~reread` (fn th => simp[NoAsms,th,Abbr `cur`,for_index_in_bounds_def,return_def])) >>
  qpat_x_assum `rs = []` SUBST_ALL_TAC >>
  irule for_captured_storage_nil_full >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`cb`,`bd`,`bod`,`bop`,`cond`,`dst`,`dv`,`shead.cs_next_id - 2`,
    `em`,`env`,`exit`,`exps`,`id`,`idx`,`len`,`lvo`,`nb`,`p`,`se`,`sd`,`slot`,`loop_body`,`tr`,`typ`,`tyv`,`vs`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `cb.bb_instructions = if _ then _ else _` (fn insts =>
    qpat_assum `~reread` (fn flag => simp[NoAsms,insts,flag,get_instruction_def])) >>
  AP_THM_TAC >> AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  qpat_assum `~reread ==> _` (drule_then ACCEPT_TAC)
QED

Resume for_captured_storage_continue_rounds_cut[checked_stop]:
  qpat_assum `reread ==> (?cap. _) /\ _` (drule_then strip_assume_tac) >>
  qpat_x_assum `bd = Dynamic cap` SUBST_ALL_TAC >>
  qpat_assum `rs = [] \/ _` mp_tac >>
  qpat_assum `reread:bool` (fn th => simp[NoAsms,th,Abbr `cur`]) >>
  disch_tac >>
  irule for_captured_storage_checked_stop >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  reverse conj_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qexistsl [`bod`,`bop`,`cap`,`cb`,`cond`,`dst`,`em`,`env`,`exit`,`exps`,`id`,
    `idx`,`shead.cs_next_id - 6`,`shead.cs_next_id - 1`,`len`,`lvo`,`name`,`nb`,
    `p`,`rs`,`se`,`sd`,`slot`,`loop_body`,`tr`,`typ`,`tyv`,`vs`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise for_captured_storage_continue_rounds_cut

Theorem for_captured_storage_continue_rounds_cut_singleton:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  body_inv tops ctx c cx /\ shadow_body_inv tops ctx shadow_ctx /\
  supported_stmt tops bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> occurs_abi_decode_target target tops) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre c cx env e es /\
  body_const_cells_agree [(NONE,tops)] cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) /\
  (!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
                  (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) /\
  (!a rs ei s G tn bc bc1 env_b exit incr sb0 sb1 shadow_sb0 shadow_sb1
     idx p dst lvo len inst nb bop vs cur.
    body_inv tops ctx bc cx /\ shadow_body_inv tops ctx shadow_ctx /\
    supported_stmts tops bindings loop_body /\
    (!target. supported_stmts_expr_exists (expr_abi_decode_target_root target) loop_body ==>
       occurs_abi_decode_target target tops) /\
    type_stmts (extend_local env id typ F) ret_ty loop_body = SOME env_b /\
    stmts_exprs_ok bc loop_body /\ call_evaluation_safe cx (int_calls_stmts loop_body) /\
    frame_ret_ok_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ bc ret_ty /\
    stmts_env bc (InLoop exit incr) ret_ty loop_body sb0 = (bc1,sb1) /\
    stmts_env (gas_shadow_env T bc) (InLoop exit incr) ret_ty (MAP gas_shadow_stmt loop_body)
      shadow_sb0 = (gas_shadow_env T bc1,shadow_sb1) /\
    gas_shadow_state sb0 shadow_sb0 /\ gas_shadow_state sb1 shadow_sb1 /\
    fn_has_code sb0 sb1 func /\ fn_has_code shadow_sb0 shadow_sb1 shadow_func /\
    (!H. dead_lo_ok H (DF H) lo bc cx) /\ local_ptrs_reserved bc sb0 /\
    (!x sz. bc.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sb0 x) /\
    ~block_is_terminated sb0 /\ not_fresh_at sb0 idx /\ not_fresh_at sb0 p /\
    (!x. lvo = Var x ==> not_fresh_at sb0 x) /\ (!lbl. lvo <> Label lbl) /\
    ~s.vs_halted /\ (!f i t. frag_reachable ctx func s f i t ==> dalloca_fmp_headroom i t) /\
    body_const_cells_agree [(NONE,tops)] cx env ei /\
    gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) (stmt_res_ok lctx) ei /\
    (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
      (INL T,ei with gas_obs := gs)) /\
    storage_trace_domain cx st0 ei.storage_trace /\
    lookup_scopes id ei.scopes = NONE /\
    gas_outcome_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) tops cx st0
      (bind (read_result cx a) (push_scope_with_var id tyv)) (ei,s,G,tn)
      (\H res eb GG tt z. res = INL () /\ eb.gas_obs = [] /\
        ?v j. eb = for_captured_storage_round_scope id tyv (ei with gas_obs := []) v /\
          read_result cx a ei = (INL v,ei) /\
          for_captured_storage_round_entry [] (DF,lo,d,ctx,func)
            (cx,c,bc,extend_local env id typ F,sb0,loop_body)
            (es with gas_obs := obs,sa,s0,G0,tn0) (idx,p,dst,lvo,len,inst,nb) (H,eb,j,z,GG,tt) /\
          eval_operand bop z = SOME slot /\ op_taint tt bop = {} /\ a::rs = DROP j vs)
      (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r) ==>
    Extra a rs ei s G tn) ==>
  ?vs cur z G tn Inv Done.
    cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
        (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
        (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" = return () /\
    em.gas_obs = [] /\ ~u.vs_halted /\ ~z.vs_halted /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em /\
    (!H. valid_horizon cx st0 H em.storage_trace ==>
      gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
        (u,Gu,tu) [] (OK z,G,tn) /\ Inv H vs em G tn z) /\
    (!H ee GG tt t. Done H ee GG tt t ==>
      for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb H (INL ()) ee GG tt t) /\
    (!a rs ei s G tn.
      ~s.vs_halted /\ storage_trace_domain cx st0 ei.storage_trace /\
      (!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H (a::rs) ei G tn s) /\
      gas_admissible (eval_for cx tyv id loop_body cur (a::rs)) (stmt_res_ok lctx) ei /\
      (!gs. for_index_in_bounds cx cur (LENGTH rs) (ei with gas_obs := gs) =
        (INL T,ei with gas_obs := gs)) ==>
      gas_outcome_full (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG) (cx_tops cx) cx st0
        (do v <- read_result cx a; push_scope_with_var id tyv v;
            finally (try (do eval_stmts cx loop_body; return F od) handle_loop_exception) pop_scope od)
        (ei,s,G,tn)
        (\H res ee GG tt t. ee.gas_obs = [] /\ ~t.vs_halted /\
          ?b. res = INL b /\ (b ==> Done H ee GG tt t) /\ (~b ==> Inv H rs ee GG tt t))
        (\H res ee gt r. ?ex. res = INR ex /\ for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r) /\
      Extra a rs ei s G tn) /\
    (!rs ei s G tn.
      ~s.vs_halted /\ storage_trace_domain cx st0 ei.storage_trace /\
      (!H. valid_horizon cx st0 H ei.storage_trace ==> Inv H rs ei G tn s) /\
      (rs = [] \/ FST (for_index_in_bounds cx cur (PRE (LENGTH rs)) ei) = INL F) ==>
      ?t G1 tn1. !H. valid_horizon cx st0 H ei.storage_trace ==>
        gas_origin_ptr_path (DF H,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
          (s,G,tn) [] (OK t,G1,tn1) /\ Done H (ei with gas_obs := []) G1 tn1 t)
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)] /\ cx_tops cx = tops` by
    metis_tac[contractInvContextPropsTheory.contract_inv_singleton_source_modules,
              body_inv_contract, bodyInvCodePropsTheory.body_inv_main_code] >>
  `!ce. (contract_inv [(NONE,tops)] [] ctx ce cx /\
          module_body_inv [(NONE,tops)] ce.ce_module tops ce cx) <=>
        body_inv tops ctx ce cx` by
    (`!ce. contract_inv [(NONE,tops)] [] ctx ce cx ==>
           cenv_module_pins_mods [(NONE,tops)] ce` by simp[contract_inv_def] >>
     simp[body_inv_split_def, module_body_inv_def, alistTheory.ALOOKUP_def,
          cenv_module_pins_split_def, SF CONJ_ss]) >>
  `!ce. body_inv tops ctx ce cx ==>
    (frame_ret_ok_full_mods [(NONE,tops)] (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func)
       cx RetQ ce ret_ty <=>
     frame_ret_ok_full (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ ce ret_ty)` by
    (gen_tac >> disch_tac >> irule bodyFullPostsModsTheory.frame_ret_ok_full_mods_singleton >>
     metis_tac[body_inv_contract, body_inv_module, module_body_inv_def,
               bodyInvCodePropsTheory.contract_inv_cenv_modules,
               contract_inv_immutable_section_layout]) >>
  qpat_assum `expr_body_pre c cx env e es`
    (strip_assume_tac o REWRITE_RULE [expr_body_pre_split_def]) >>
  drule_all_then strip_assume_tac singleton_for_allocation_guards >>
  drule_all_then assume_tac exprBodyPrePropsTheory.body_inv_expr_body_pre_mods >>
  qpat_assum `!ce. _ <=> body_inv tops ctx ce cx` (fn inv_eq =>
    qpat_assum `ALOOKUP cx.sources cx.txn.target = SOME [(NONE,tops)]` (fn sources =>
      mp_tac (PURE_REWRITE_RULE [inv_eq, GSYM shadow_body_inv_split_def,
        GSYM gas_outcome_full_singleton_def,
        listTheory.EXISTS_DEF, combinTheory.o_THM, pairTheory.SND, boolTheory.OR_CLAUSES,
        MATCH_MP bodyFullPredsModsTheory.body_for_full_ok_mods_singleton sources]
        (Q.INST [`mods` |-> `[(NONE,tops)]`, `exps` |-> `[]`]
          for_captured_storage_continue_rounds_cut)))) >>
  impl_tac >- suspend "singleton_premises" >>
  disch_then (fn result =>
    qpat_assum `cx_tops cx = tops` (rewrite_tac o single) >> ACCEPT_TAC result)
QED

Resume for_captured_storage_continue_rounds_cut_singleton[singleton_premises]:
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- simp[main_module_def, alistTheory.ALOOKUP_def] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >-
    (qpat_assum `!ce. body_inv tops ctx ce cx ==> _` (drule_then SUBST1_TAC) >>
     first_assum ACCEPT_TAC) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `!a rs ei s G tn bc bc1 env_b exit incr sb0 sb1 shadow_sb0 shadow_sb1
    idx p dst lvo len inst nb bop vs cur. _ ==> Extra a rs ei s G tn` mp_tac >>
  qpat_assum `!ce. body_inv tops ctx ce cx ==> _` (fn frame_eq =>
    asm_simp_tac bool_ss [main_module_def, alistTheory.ALOOKUP_def,
      pairTheory.FST, pairTheory.SND, optionTheory.option_case_def, frame_eq, SF CONJ_ss])
QED

Finalise for_captured_storage_continue_rounds_cut_singleton

Theorem for_captured_storage_round_guard:
  cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),len)
     else NONE) ==>
  ?more. !gs. for_index_in_bounds cx cur rest (es with gas_obs := gs) =
    (INL more,es with gas_obs := gs)
Proof
  disch_then SUBST1_TAC >>
  Cases_on `array_iter_rereads_length c bd (slot_loc tr) loop_body`
  >- (`?cap. bd = Dynamic cap` by
        (Cases_on `bd` >> fs[array_iter_rereads_length_def]) >>
      qpat_x_assum `bd = Dynamic cap` SUBST_ALL_TAC >>
      qexists `len - SUC rest < w2n (lookup_storage slot (get_storage cx es tr))` >>
      simp[for_storage_iterator_index_guard,stmtSimAppendStorageComposeTheory.get_storage_gas_obs]) >>
  simp[for_index_in_bounds_def,return_def]
QED

Theorem for_captured_storage_continue_full_mods_kept:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  (contract_inv mods exps ctx c cx /\ module_body_inv mods c.ce_module tops c cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists
    (unallocated_bare_global_root c env) (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) /\
  (!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
                  (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) ==>
  gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0
    (bind (array_iterator_results cx (expr_type e) (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))))
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body
                           (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
                              SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH items)
                            else NONE) items)))
    (em,u,Gu,tu)
    (\H res ee GG tt t. for_array_loop_post (DF,lo,d,ctx,func) c cx lctx
      (es,sa,s0,G0,tn0) sb H res ee GG tt t /\
      (keep_ctor ==> ctor_immutable_kept lo
        (stmts_accesses mods [For id typ (Array e) n loop_body]) c cx s0 tn0 t tt))
    (\H res ee gt r. for_array_loop_exit ctx cx RetQ H res ee gt r /\
      (!ir t. r = IntRet ir t ==> keep_ctor ==> ctor_immutable_kept lo
        (stmts_accesses mods [For id typ (Array e) n loop_body]) c cx s0 tn0 t (SND gt)))
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  mp_tac (BETA_RULE (Q.INST [`Extra` |-> `\a rs ei s G tn. T`,`keep_ctor` |-> `keep_ctor`]
    for_captured_storage_continue_rounds_cut_kept)) >>
  pure_rewrite_tac[boolTheory.FORALL_SIMP, boolTheory.IMP_CLAUSES, boolTheory.AND_CLAUSES] >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choosel_then [`vs`,`cur`,`z`,`G`,`tn`,`Inv`,`Done`] strip_assume_tac) >>
  irule gas_outcome_full_mods_source_cong >>
  qexists_tac `eval_for cx tyv id loop_body cur vs` >>
  conj_tac >-
    (qx_gen_tac `gs` >>
     qpat_assum `!tail. array_iterator_results _ _ _ _ = _` (qspec_then `gs` assume_tac) >>
     asm_simp_tac bool_ss [bind_def, sumTheory.sum_case_def, pairTheory.pair_case_def,
       ignore_bind_def, return_def]) >>
  irule augassign_zero_prefix_guarded_mods >>
  conj_tac >- simp[cj 4 evaluate_storage_trace_frame] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`G`,`z`,`tn`] >>
  conj_tac >-
    (gen_tac >> disch_tac >>
     qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ Inv _ _ _ _ _ _`
       (drule_then (ACCEPT_TAC o CONJUNCT1))) >>
  qabbrev_tac `Round = λa (rs:eval_result list). eval_for_round cx tyv id loop_body cur a rs` >>
  qabbrev_tac `Exit = \H ex ee gt r. for_array_loop_exit ctx cx RetQ H (INR ex) ee gt r /\
    (!ir t. r = IntRet ir t ==> keep_ctor ==> ctor_immutable_kept lo
      (stmts_accesses mods [For id typ (Array e) n loop_body]) c cx s0 tn0 t (SND gt))` >>
  `gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0 (eval_for cx tyv id loop_body cur vs) (em,z,G,tn)
    (\H res ee GG tt t. res = INL () /\ Done H ee GG tt t)
    (\H res ee gt r. ?ex. res = INR ex /\ Exit H ex ee gt r)` by
    (irule eval_for_rounds_full_mods_guarded >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`Inv`,`stmt_res_ok lctx`,`Round`] >>
     conj_tac >-
       (rpt gen_tac >> strip_tac >> irule gas_outcome_full_mods_initial_domain >>
        conj_tac >- simp[Abbr `Round`,eval_for_round_storage_trace_frame] >>
        conj_tac >- first_assum ACCEPT_TAC >> strip_tac >>
        simp[NoAsms,Abbr `Round`,Abbr `Exit`] >>
        drule for_captured_storage_round_guard >>
        disch_then (qspecl_then [`LENGTH rs`,`es'`,`cx`] strip_assume_tac) >>
        irule for_captured_storage_guarded_round >>
        conj_tac >- first_assum ACCEPT_TAC >>
        qexists `more` >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
        conj_tac >-
          (disch_then (SUBST_ALL_TAC o EQT_INTRO) >>
           qpat_assum `!a rs ei s G tn. _ ==> gas_outcome_full_mods _ _ _ _ _ _ _ _`
             (qspecl_then [`a`,`rs`,`es'`,`s`,`G'`,`tn'`] mp_tac) >>
           (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
           simp[NoAsms,ignore_bind_def]) >>
        disch_then (SUBST_ALL_TAC o EQF_INTRO) >>
        qpat_assum `!gs. for_index_in_bounds _ _ _ _ = _`
          (qspec_then `es'.gas_obs` mp_tac) >>
        simp[NoAsms,evaluation_state_component_equality] >> disch_tac >>
        Q.SUBGOAL_THEN `a::rs = [] \/ FST (for_index_in_bounds cx cur
          (PRE (LENGTH (a::rs))) es') = INL F` ASSUME_TAC
        >- (qpat_assum `for_index_in_bounds cx cur (LENGTH rs) es' = _`
             (fn th => simp[NoAsms,th])) >>
        qpat_assum `!rs ei s G tn. _ ==> ?t G1 tn1. _`
          (qspecl_then [`a::rs`,`es'`,`s`,`G'`,`tn'`] mp_tac) >>
        (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
        strip_tac >> qexistsl [`t`,`G1`,`tn1`] >> gen_tac >> strip_tac >>
        qpat_assum `!H. valid_horizon _ _ H _ ==> _ /\ Done H _ _ _ _`
          (drule_then strip_assume_tac) >>
        conj_tac >- first_assum ACCEPT_TAC >>
        `~t.vs_halted` by
          (qpat_assum `!H ee GG tt t. Done H ee GG tt t ==> _` (drule_then mp_tac) >>
           simp[NoAsms,for_array_loop_post_def] >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
        simp[]) >>
     conj_tac >- simp[Abbr `Round`] >>
     conj_tac >-
       (rpt gen_tac >> strip_tac >>
        qpat_assum `!rs ei s G tn. _ ==> ?t G1 tn1. _` (irule o SRULE [] o Q.SPEC `[]`) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     conj_tac >-
       (gen_tac >> disch_tac >>
        qpat_assum `!H. valid_horizon _ _ H em.storage_trace ==> _ /\ Inv _ _ _ _ _ _`
          (drule_then (ACCEPT_TAC o CONJUNCT2))) >>
     first_assum ACCEPT_TAC) >>
  irule gas_outcome_full_mods_post_mono >>
  qpat_assum `gas_outcome_full_mods _ _ _ _ (eval_for _ _ _ _ _ _) (em,z,G,tn) _ _`
    (irule_at Any) >>
  BETA_TAC >> conj_tac >-
    (rpt gen_tac >> strip_tac >> qpat_x_assum `res = INL ()` SUBST_ALL_TAC >>
     first_assum (drule_then ACCEPT_TAC)) >>
  simp[NoAsms,Abbr `Exit`] >> rpt strip_tac >>
  qpat_x_assum `res = INR _` SUBST_ALL_TAC >>
  TRY (first_assum ACCEPT_TAC) >>
  qpat_assum `!ir t. r = IntRet ir t ==> keep_ctor ==> _` (drule_all_then ACCEPT_TAC)
QED

Theorem for_captured_storage_continue_full_mods:
  compile_stmt c lctx ret_ty (For id typ (Array e) n loop_body) sa = ((),sb) /\
  compile_stmt (gas_shadow_env T c) lctx ret_ty (gas_shadow_stmt (For id typ (Array e) n loop_body))
    sha = ((),shb) /\
  compile_expr c (expr_type e) e sa = (vv,se) /\
  gas_shadow_state sa sha /\ fn_has_code sa sb func /\ fn_has_code sha shb shadow_func /\
  gas_shadow_context ctx shadow_ctx /\ ctx_inst_ids_distinct ctx /\
  gas_shadow_function func shadow_func /\ MEM func ctx.ctx_functions /\
  MEM shadow_func shadow_ctx.ctx_functions /\ fn_inst_ids_distinct func /\
  (contract_inv mods exps ctx c cx /\ module_body_inv mods c.ce_module tops c cx) /\
  shadow_body_inv_mods mods exps ctx shadow_ctx /\
  supported_stmt (main_module mods) bindings (For id typ (Array e) n loop_body) /\
  type_stmt env ret_ty (For id typ (Array e) n loop_body) = SOME env' /\
  stmt_exprs_ok c (For id typ (Array e) n loop_body) /\
  (!target. supported_stmt_expr_exists (expr_abi_decode_target_root target)
      (For id typ (Array e) n loop_body) ==> EXISTS (occurs_abi_decode_target target o SND) mods) /\
  ~supported_stmt_expr_exists
    (unallocated_bare_global_root c env) (For id typ (Array e) n loop_body) /\
  (!key. MEM (vyperSubscriptOverlap$WriteAcc (vyperSubscriptOverlap$StateRef key))
              (vyperSubscriptOverlap$accesses_stmt (For id typ (Array e) n loop_body)) /\
         IS_SOME (FLOOKUP env.bare_global_assignable key) ==>
         IS_SOME (FLOOKUP c.ce_module_vars key)) /\
  call_evaluation_safe cx (int_calls_stmt (For id typ (Array e) n loop_body)) /\
  frame_ret_ok_full_mods mods (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx RetQ c ret_ty /\
  c.ce_alloca_locals /\ local_ptrs_reserved c sa /\
  ret_pc_ok c sa s0 /\ return_buf_frame d c sa s0 /\ return_buf_sep d c em u /\
  (!H. dead_lo_ok H (DF H) lo c cx) /\
  (!fn inst t. frag_reachable ctx func u fn inst t ==> dalloca_fmp_headroom inst t) /\
  ce_locals_declared c env /\ locals_alloc_ok c env /\ expr_body_pre_mods mods c cx env e es /\
  body_const_cells_agree mods cx env es /\
  expr_type e = ArrayT typ bd /\ bound_length bd <= n /\
  evaluate_type (get_tenv cx) typ = SOME tyv /\
  storage_trace_domain cx st0 em.storage_trace /\
  (!tail. eval_expr cx e (es with gas_obs := obs ++ tail) =
     (INL (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))),em with gas_obs := tail)) /\
  (!H. valid_horizon cx st0 H em.storage_trace ==>
     for_array_expr_endpoint (DF,lo,d,ctx,func) c cx e (es,sa,s0,G0,tn0)
       (vv,se) H (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) em Gu tu u) /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
     storage_well_formed_on cx es (FST H)) /\
  alloca_frame c es sa s0 c em u /\
  ((?w. vv_operand vv = Lit w) \/
   (?tgt nid. loop_iterator_place e = SOME tgt /\ target_root tgt = TopLevelNameTarget nid /\
             ~(?ty i. e = TopLevelName ty i))) /\
  (!vs cur. cur = (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
       SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH vs)
     else NONE) /\
    (!tail. array_iterator_results cx (expr_type e)
                  (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))) (em with gas_obs := tail) =
                  (INL vs,em with gas_obs := tail)) /\
    check (compatible_bound (Dynamic n) (LENGTH vs)) "For too long" em = (INL (),em) ==>
    body_for_full_ok_mods mods exps cx tyv id loop_body vs /\
    gas_admissible (eval_for cx tyv id loop_body cur vs) (stmt_res_ok lctx) em) ==>
  gas_outcome_full_mods (DF,lo,gas_explicit_sites ctx shadow_ctx,ctx,func,PG)
    mods cx st0
    (bind (array_iterator_results cx (expr_type e) (PlaceR (StoragePlace tr slot (ArrayTV tyv bd))))
      (\items. ignore_bind (check (compatible_bound (Dynamic n) (LENGTH items)) "For too long")
                         (eval_for cx tyv id loop_body
                           (if array_iter_rereads_length c bd (slot_loc tr) loop_body then
                              SOME (PlaceR (StoragePlace tr slot (ArrayTV tyv bd)),LENGTH items)
                            else NONE) items)))
    (em,u,Gu,tu) (for_array_loop_post (DF,lo,d,ctx,func) c cx lctx (es,sa,s0,G0,tn0) sb)
    (for_array_loop_exit ctx cx RetQ)
Proof
  disch_tac >> irule gas_outcome_full_mods_post_mono >>
  qpat_assum `compile_stmt _ _ _ _ _ = _ /\ _`
    (irule_at Any o MATCH_MP
      (Q.INST [`keep_ctor` |-> `F`] for_captured_storage_continue_full_mods_kept)) >>
  BETA_TAC >> simp[NoAsms]
QED
