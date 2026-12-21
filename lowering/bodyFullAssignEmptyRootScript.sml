(* Source evaluation and frames for assignments of an empty value to a
   qualified immutable root. *)
Theory bodyFullAssignEmptyRoot
Ancestors
  immutableAssignEmpty bodyImmutableAugAssignExec bodyImmutableAugAssignStore
  vyperTypeInvariants vyperPlaceFrames memoryLocalRhsProps exprSimHypsDefs
  immutableDeployAssignSourceFrame vyperInterpreter vyperState vyperTyping
  exprSimSource finite_map alist
  immSectionDead bodyFullAssignImmutableEmpty valueEncodingDefs valueEncodingProps
  abiEncoderMemory byte words rich_list list arithmetic pred_set valueEncodingProofs
  bodyPtrDefs immutableRootLinkedPost immutableRegionWriteProps[qualified,ignore_grammar]
  bodyInvSplit bodyFullShadowBodyInv bodyGhostWindowPrefix
  loweringStateRelDefs stateRelProj exprLoweringProps ptrDiscipline
  robustCopyTransportPtr memoryValueEncoding exprSimProps
  venomState venomInst venomMemProps context compileEnv emitHelper
  bodySimFull bodyFullShared bodyMemoryDefs stmtSimDefs loweringPosts
  immutableAssignCode immutableWordStorePath fragExec bodyBinopFragMemory
  stmtReasonLitFragMemory gasOutcomeFullCompose gasOutcomeInitialDomainMods
  vyperStorageTrace vyperStorageFootprint exprLowering stmtLowering stmtSimProps exprBodyPreProps
  stmtSimDeclMem gasStorage gasShadow gasShadowCompileStmtBase fragGasOriginPtr
  gasOriginGhostSitePlacement
Libs
  monadsyntax

Theorem assign_empty_immutable_source_linked[local]:
  env_consistent env cx es /\ FLOOKUP env.bare_globals (src,id) = SOME ity /\
  well_typed_expr env e /\ is_empty_value_expr e /\ has_length_word (expr_type e) /\
  type_widens_to env.type_defs (expr_type e) ity /\
  evaluate_type (get_tenv cx) ity = SOME tv ==>
  ?ee. write_place cx (ImmutablePlace src id []) (default_value tv) es = (INL (),ee) /\
       ee.scopes = es.scopes /\ ee.storage_trace = es.storage_trace /\
       ee.accounts = es.accounts /\ ee.tStorage = es.tStorage /\
       !tail. eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src,id))) e)
                (es with gas_obs := tail) = (INL (),ee with gas_obs := tail)
Proof
  strip_tac >>
  `env.type_defs = get_tenv cx` by fs[env_consistent_def, env_context_consistent_def] >>
  drule_all_then strip_assume_tac env_consistent_bare_global_find_NONE >>
  `?imms old. ALOOKUP es.immutables cx.txn.target = SOME imms /\
     FLOOKUP (get_source_immutables src imms) id = SOME (tv,old)` by
    (fs[env_consistent_def,env_immutables_consistent_def] >>
     first_assum (drule_then assume_tac) >>
     Cases_on `ALOOKUP es.immutables cx.txn.target` >>
     gvs[get_source_immutables_def] >>
     metis_tac[optionTheory.IS_SOME_EXISTS, pairTheory.pair_CASES]) >>
  drule_all_then strip_assume_tac immutable_augassign_prefix_obs >>
  drule_all immutable_augassign_write_source >>
  disch_then (qspec_then `default_value tv` assume_tac) >>
  qmatch_asmsub_abbrev_tac `write_place _ _ _ _ = (INL (),ee)` >>
  qexists `ee` >> simp[] >>
  `?cells. ee = es with immutables := cells` by
    (drule write_immutable_place_frame >> simp[]) >>
  simp[] >> qx_gen_tac `tail` >>
  `(do r <- eval_expr cx e; read_result cx r od) (es with gas_obs := tail) =
     (INL (default_value tv), es with gas_obs := tail)` by
    (irule memory_rhs_empty_read_destination >> simp[] >>
     qexistsl [`env`,`ity`] >> simp[]) >>
  `!gs. write_place cx (ImmutablePlace src id []) (default_value tv)
           (es with gas_obs := gs) = (INL (),ee with gas_obs := gs)` by
    (irule immutable_write_place_gas_obs >> simp[]) >>
  simp[Once evaluate_def] >>
  Cases_on `eval_expr cx e (es with gas_obs := tail)` >> Cases_on `q` >>
  gvs[bind_def]
QED

(* An empty value is represented by a zero header; bytes outside that
   header are not visited by its representation. *)
Theorem assign_empty_root_state[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  stmt_state_rel H ctx func ce cx es s /\ local_ptrs_reserved ce sa /\
  ce.ce_is_ctor /\ FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\ has_length_word ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  write_place cx (ImmutablePlace owner id []) (default_value tv) es = (INL (),fin) /\
  q.vs_memory = (mstore off 0w s).vs_memory /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) ==>
  stmt_state_rel H ctx func ce cx fin q
Proof
  strip_tac >>
  `mem_word_at off q.vs_memory = 0w` by simp[mstore_mem_word_at_same] >>
  drule_all_then strip_assume_tac immutable_assign_empty_representation >>
  `LENGTH s.vs_memory <= LENGTH q.vs_memory` by simp[LENGTH_mstore_eq] >>
  `!b n. regions_disjoint b n off (type_memory_size tv) ==>
          mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory` by
    (rpt strip_tac >> simp[] >> irule mstore_mem_bytes_at_disjoint >>
     fs[regions_disjoint_def] >> decide_tac) >>
  irule immutable_root_linked_state >> simp[] >>
  qexistsl [`env`,`es`,`exps`,`id`,`mods`,`off`,`owner`,`s`,`sa`,`tv`,`ty`,`default_value tv`] >>
  gvs[combinTheory.UPDATE_COMMUTES, venom_state_component_equality]
QED

Theorem section_zero_word_mono[local]:
  w2n (mem_word_at a (mem_bytes_at 0 lo (mstore p 0w s).vs_memory)) <=
  w2n (mem_word_at a (mem_bytes_at 0 lo s.vs_memory))
Proof
  irule mem_word_at_bytewise_mono >>
  simp[LIST_REL_EL_EQN] >> qx_gen_tac `j` >> strip_tac >>
  `!m. EL j (mem_bytes_at a 32 (mem_bytes_at 0 lo m)) =
      if a+j < lo then EL (a+j) (mem_bytes_at 0 lo m) else 0w` by
    metis_tac[EL_mem_bytes_at, LENGTH_mem_bytes_at] >>
  Cases_on `a+j < lo` >> asm_rewrite_tac[] >> simp[] >>
  `!m. EL (a+j) (mem_bytes_at 0 lo m) = EL 0 (mem_bytes_at (a+j) 1 m)` by
    simp[EL_mem_bytes_at] >>
  asm_rewrite_tac[] >>
  Cases_on `p <= a+j /\ a+j < p+32`
  >- (`a+j-p + 1 <= 32` by decide_tac >>
      drule abi_encoder_zero_subwindow >>
      disch_then (qspecl_then [`s`, `p`] mp_tac) >>
      `p+(a+j-p) = a+j` by decide_tac >>
      `REPLICATE 1 (0w:byte) = [0w]` by EVAL_TAC >>
      asm_rewrite_tac[] >> simp[w2n_n2w]) >>
  `a+j+1 <= p \/ p+32 <= a+j` by decide_tac >>
  simp[mstore_mem_bytes_at_disjoint]
QED

Theorem linked_section_dead_zero_header:
  imm_section_dead_mods ce (mem_bytes_at 0 lo s.vs_memory) i ==>
  imm_section_dead_mods ce (mem_bytes_at 0 lo (mstore p 0w s).vs_memory) i
Proof
  Cases_on `ce.ce_modules` >> gvs[imm_section_dead_mods_def] >>
  rename1 `ce.ce_modules = h::t` >> PairCases_on `h` >> Cases_on `h0` >>
  Cases_on `t` >> gvs[imm_section_dead_mods_def] >>
  metis_tac[imm_section_dead_mstore_zero, cj 1 mem_dead_bytes_lengths_decrease, section_zero_word_mono]
QED

Theorem assign_empty_root_post[local]:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  stmt_state_rel H ctx func ce cx es s /\ ghost_inv_at D lo d ce cx es G tn s /\
  dead_lo_ok H D lo ce cx /\ local_ptrs_reserved ce sa /\
  ret_pc_ok ce sa s /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  return_buf_sep d ce es s /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\ has_length_word ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\
  write_place cx (ImmutablePlace owner id []) (default_value tv) es = (INL (),fin) /\
  q.vs_memory = (mstore off 0w s).vs_memory /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s /\
    FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
  tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_mem SUBSET tn.t_mem ==>
  stmt_state_rel H ctx func ce cx fin q /\
  alloca_frame ce es sa s ce fin q /\ return_buf_sep d ce fin q /\
  ghost_inv_at D lo d ce cx fin Gf tf q
Proof
  strip_tac >>
  `!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s` by metis_tac[] >>
  conj_tac
  >- (irule assign_empty_root_state >> simp[] >>
      qexistsl [`env`,`es`,`exps`,`id`,`mods`,`off`,`owner`,`s`,`sa`,`tv`,`ty`] >>
      gvs[venom_state_component_equality]) >>
  `?cells. fin = es with immutables := cells` by
    (drule write_immutable_place_frame >> simp[]) >>
  `q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next /\
   q.vs_accounts = s.vs_accounts /\ q.vs_call_ctx = s.vs_call_ctx /\
   q.vs_transient = s.vs_transient` by
    (qpat_assum `q with <|vs_vars := _; vs_memory := _; vs_immutables := _;
                          vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|> = s` mp_tac >>
     simp[venom_state_component_equality]) >>
  `32 <= type_memory_size tv` by
    (`mem_word_at off q.vs_memory = 0w` by simp[mstore_mem_word_at_same] >>
     drule_all immutable_assign_empty_representation >> simp[]) >>
  drule_all_then strip_assume_tac immutable_assign_declared_region_linked >>
  `!b n. regions_disjoint off (type_memory_size tv) b n ==>
          mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory` by
    (rpt strip_tac >> simp[] >> irule mstore_mem_bytes_at_disjoint >>
     fs[regions_disjoint_def] >> decide_tac) >>
  conj_tac
  >- (irule alloca_frame_of_mem_frame >> simp[] >> metis_tac[]) >>
  conj_tac
  >- (irule return_buf_sep_locals_kept >> conj_tac
      >- (Cases_on `d` >> fs[return_buf_sep_def] >> PairCases_on `x` >>
          fs[return_buf_sep_def, allocas_from_def] >> first_assum ACCEPT_TAC) >>
      qexistsl [`H`,`ctx`,`cx`,`es`,`func`,`s`,`sa`] >> simp[]) >>
  `!im. D.d_imm im = UNIV` by fs[dead_lo_ok_def] >>
  `stor_taint_ok_at D tf q` by
    (`stor_taint_ok_at D tn s` by fs[ghost_inv_at_def] >>
     fs[stor_taint_ok_at_def]) >>
  `allocas_from lo q /\ lo <= q.vs_alloca_next` by
    (fs[ghost_inv_at_def,allocas_from_def] >> first_assum ACCEPT_TAC) >>
  `local_ptrs_rel func ce es.scopes s` by metis_tac[stmt_state_rel_local_ptrs_alloca] >>
  `!i. i < lo /\ i IN tf.t_mem ==> imm_section_dead_mods ce (mem_bytes_at 0 lo q.vs_memory) i` by
    (rpt strip_tac >> simp[] >> irule linked_section_dead_zero_header >>
     fs[ghost_inv_at_def,SUBSET_DEF] >> metis_tac[]) >>
  irule ghost_inv_at_local_window_with_dead_prefix >> simp[] >>
  qexistsl [`G`,`es`,`func`,`s`,`sa`,`tn`] >>
  fs[ret_pc_ok_def] >> metis_tac[]
QED

Theorem assign_empty_root_machine[local]:
  compile_imm_store_word ce.ce_imm_alloca (Lit (n2w off)) (Lit 0w) sa = ((),sb) /\
  off + 32 <= lo /\ off < dimword (:256) /\
  stmt_state_rel H ctx func ce cx es s /\ ghost_inv_at D lo d ce cx es G tn s /\
  fn_has_code sa sb func /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  return_buf_frame d ce sa s /\ alloca_history func s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ~block_is_terminated sb /\ ?q Gf tf.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK q,Gf,tf)) /\
    q.vs_memory = (mstore off 0w s).vs_memory /\
    (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
      vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
      vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s /\
      FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
    tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\ tf.t_mem SUBSET tn.t_mem /\
    ~q.vs_halted /\ q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next /\
    q.vs_current_bb = sb.cs_current_bb /\ q.vs_inst_idx = LENGTH sb.cs_current_insts /\
    return_buf_frame d ce sb q /\ alloca_history func q /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp q) /\
    (ghost_sites_placed ctx G s ==> ghost_sites_placed ctx Gf q)
Proof
  strip_tac >>
  `lo <> 0` by decide_tac >>
  `allocas_from lo s /\ lo <= s.vs_alloca_next` by fs[ghost_inv_at_def] >>
  `!reg. ce.ce_imm_alloca = SOME reg ==>
     eval_operand reg s = SOME 0w /\ op_taint tn reg = {} /\ op_prov G reg = NONE` by
    (gen_tac >> disch_tac >> conj_tac
     >- (drule stmt_state_rel_immutable_base_zero >> simp[immutable_base_zero_def]) >>
     Cases_on `reg` >> fs[op_taint_def,op_prov_def,ghost_inv_at_def]) >>
  `w2n (n2w off : bytes32) = off` by simp[w2n_n2w_compute] >>
  drule_at (Pat `compile_imm_store_word _ _ _ _ = _`) immutable_word_store_path_clean >>
  disch_then (qspecl_then [`0w`,`tn`,`s`,`lo`,`func`,`explicit`,`ctx`,`n2w off`,`PG`,`G`] mp_tac) >>
  simp[eval_operand_def,op_taint_def,op_prov_def] >> strip_tac >>
  qabbrev_tac `q = u with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `q.vs_allocas = s.vs_allocas /\ q.vs_alloca_next = s.vs_alloca_next /\
   q.vs_current_bb = s.vs_current_bb /\ ~q.vs_halted /\
   (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
      vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
      vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s` by
    (qpat_assum `u with <|vs_memory := _; vs_vars := _; vs_immutables := _|> = s` mp_tac >>
     simp[Abbr `q`,venom_state_component_equality]) >>
  `alloca_history func q` by
    (drule_all fn_has_code_code >> strip_tac >>
     `?rest. DROP s.vs_inst_idx bb.bb_instructions = emitted_insts sa sb ++ rest` by
       metis_tac[IS_PREFIX_APPEND] >>
     `lookup_block s.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
     drule_all alloca_history_no_alloca_slice >> simp[Abbr `q`,LENGTH_APPEND]) >>
  `return_buf_frame d ce sb q` by
    (`ci_mono sa sb` by
       (qpat_assum `compile_imm_store_word _ _ _ sa = ((),sb)`
          (mp_tac o AP_TERM ``SND : unit # compile_state -> compile_state``) >>
        simp[NoAsms] >> disch_then (SUBST1_TAC o SYM) >> simp[NoAsms,ci_mono_compile_imm_store_word]) >>
     qpat_assum `return_buf_frame d ce sa s` (mp_then Any irule return_buf_frame_frame) >>
     fs[ci_mono_def,Abbr `q`,lookup_var_def]) >>
  simp[] >> qexistsl [`q`,`Gf`,`tf`] >>
  fs[Abbr `q`,lookup_var_def,op_taint_def,allocas_below_fmp_def,DIFF_SUBSET,venom_state_component_equality] >>
  first_assum ACCEPT_TAC
QED

Theorem assign_empty_immutable_fragment_linked:
  contract_inv mods exps ctx ce cx /\ expr_sim_inv_mods mods ce cx env es /\
  ce.ce_is_ctor /\ FLOOKUP env.bare_globals (src,id) = SOME ity /\
  FLOOKUP ce.ce_module_vars (src,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (src,id) = SOME ity /\ has_length_word ity /\
  evaluate_type (get_tenv cx) ity = SOME tv /\ off + type_memory_size tv < dimword (:256) /\
  well_typed_expr env e /\ type_widens_to env.type_defs (expr_type e) ity /\
  has_length_word (expr_type e) /\ is_empty_value_expr e /\
  compile_get_target_ptr compile_expr ce (TopLevelNameTarget (src,id)) =
    comp_return (Lit (n2w off),SOME LocCode,SOME (ValPT ity)) ==>
  stmt_frag_full F (DF,lo,d,ctx,shadow_ctx,PG,func,shadow_func) cx lctx RetQ ce
    (bodyPtrDefs$stmts_accesses ce.ce_modules [Assign (BaseTarget (TopLevelNameTarget (src,id))) e]) (stmt_env ce lctx ret_ty (Assign (BaseTarget (TopLevelNameTarget (src,id))) e))
    (stmt_env (gas_shadow_env T ce) lctx ret_ty
      (gas_shadow_stmt (Assign (BaseTarget (TopLevelNameTarget (src,id))) e)))
    (eval_stmt cx (Assign (BaseTarget (TopLevelNameTarget (src,id))) e)) es
Proof
  strip_tac >> drule_then assume_tac expr_sim_inv_mods_env >>
  drule_all_then strip_assume_tac assign_empty_immutable_source_linked >>
  simp[stmt_frag_full_def] >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac immutable_assign_empty_code >>
  `compile_imm_store_word ce.ce_imm_alloca (Lit (n2w off)) (Lit 0w) sa = ((),sb)` by
    fs[compile_store_at_loc_def] >>
  irule gas_outcome_full_mods_initial_domain >>
  simp[cj 1 evaluate_storage_trace_frame] >> strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon es.storage_trace) es.storage_trace` by
    fs[storage_trace_domain_def] >>
  first_assum (drule_then strip_assume_tac) >>
  rename1 `stmt_state_rel H0 ctx func ce cx es s0` >>
  `dead_lo_ok_mods H0 (DF H0) lo ce cx` by
    fs[dead_lo_ok_def,dead_lo_ok_mods_def] >>
  drule_all_then strip_assume_tac immutableRegionWritePropsTheory.immutable_slot_span_mods >>
  `32 <= type_memory_size tv` by
    (`mem_word_at off (mstore off 0w s0).vs_memory = 0w` by simp[mstore_mem_word_at_same] >>
     drule_all immutable_assign_empty_representation >> simp[]) >>
  `off + 32 <= lo /\ off < dimword (:256)` by decide_tac >>
  drule_all assign_empty_root_machine >>
  disch_then (qspecl_then [`gas_explicit_sites ctx shadow_ctx`,`PG`] strip_assume_tac) >>
  irule gas_outcome_full_mods_pure >> simp[] >>
  qexistsl [`Gf`,`ee`,`INL ()`,`q`,`tf`] >> simp[] >>
  qx_gen_tac `H` >> strip_tac >>
  `stmt_state_rel H ctx func ce cx es s0 /\ storage_well_formed_on cx es (FST H) /\
   ghost_inv_at (DF H) lo d ce cx es G0 tn0 s0` by metis_tac[] >>
  `dead_lo_ok H (DF H) lo ce cx` by simp[] >>
  drule_all_then strip_assume_tac assign_empty_root_post >>
  `storage_well_formed_on cx (ee with gas_obs := []) (FST H)` by
    (irule (iffRL storage_well_formed_on_backends) >> qexists `es` >> simp[]) >>
  `ghost_inv_at (DF H) lo d ce cx (ee with gas_obs := []) Gf tf q` by
    (qpat_assum `ghost_inv_at (DF H) lo d ce cx ee Gf tf q` mp_tac >>
     rewrite_tac[ghost_inv_at_def, evaluation_state_accfupds]) >>
  `ctor_immutable_kept lo
     (stmts_accesses ce.ce_modules [Assign (BaseTarget (TopLevelNameTarget (src,id))) e])
     ce cx s0 tn0 q tf` by
    (rewrite_tac[ctor_immutable_kept_def] >>
     qx_genl_tac [`owner`,`other`,`b`,`ty'`,`rt`] >> strip_tac >>
     `(src,id) <> (owner,other)` by
       (strip_tac >> gvs[stmts_accesses_def,vyperSubscriptOverlapTheory.accesses_stmt_def,
         vyperSubscriptOverlapTheory.accesses_atarget_def,
         vyperSubscriptOverlapTheory.accesses_expr_def, MEM_APPEND]) >>
     `immutable_region_mods mods owner other b (type_memory_size rt)` by
       (mp_tac (Q.INST [`src` |-> `owner`,`id` |-> `other`,`off` |-> `b`,
                         `ty` |-> `ty'`,`tv` |-> `rt`,`cenv` |-> `ce`,
                         `H` |-> `H : (bool # 256 word # type_value) list # num list`,
                         `D` |-> `DF (H : (bool # 256 word # type_value) list # num list)`]
          (INST_TYPE [alpha |-> ``:256``]
            immutableRegionWritePropsTheory.immutable_slot_span_mods)) >>
        fs[dead_lo_ok_def,dead_lo_ok_mods_def]) >>
     drule_then (strip_assume_tac o REWRITE_RULE [immutable_section_layout_mods_def])
       contract_inv_immutable_section_layout >>
     `regions_disjoint off (type_memory_size tv) b (type_memory_size rt)` by
       (qpat_assum `!src name off size src' name' off' size'. _ ==> regions_disjoint _ _ _ _`
        (qspecl_then [`src`,`id`,`off`,`type_memory_size tv`,
                     `owner`,`other`,`b`,`type_memory_size rt`] mp_tac) >> simp[]) >>
     conj_tac >- (simp[] >> irule mstore_mem_bytes_at_disjoint >>
       fs[regions_disjoint_def] >> decide_tac) >>
     fs[SUBSET_DEF]) >>
  simp[stmt_lands_def,cenv_top_ext_refl,return_buf_sep_gas_obs] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED
