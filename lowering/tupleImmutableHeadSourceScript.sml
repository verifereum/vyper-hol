(* Source replay and framing for a tuple store into a linked immutable. *)
Theory tupleImmutableHeadSource
Ancestors
  immutableAssignMetadata immutableRootLinkedPost bodyImmutableAugAssignStore
  bodyImmutableAugAssignExec bodyImmutableAugAssignFacts
  exprBodyPreProps exprSimHypsDefs stmtSimDefs
  vyperPlaceFrames vyperTypeEnv vyperTypeInvariants vyperInterpreter
  vyperState vyperContext vyperAST vyperValue finite_map list option
  compileEnv stmtLowering loweringStateRelDefs venomState
  exprLoweringProps exprLowering
Libs
  monadsyntax

Theorem tuple_immutable_head_layout:
  expr_sim_inv_mods mods ce cx env st /\
  FLOOKUP env.bare_globals (src,id) = SOME ty /\
  ~cx_const_name_mods mods (src,id) /\
  IS_SOME (FLOOKUP ce.ce_module_vars (src,id)) ==>
  ce.ce_module_var_type (src,id) = SOME ty /\
  ?off. FLOOKUP ce.ce_module_vars (src,id) = SOME (ImmutableLoc off)
Proof
  simp[expr_sim_inv_mods_def,bare_globals_layout_def] >> strip_tac >>
  qpat_assum `!src id ty. FLOOKUP _ _ = _ /\ _ ==> _`
    (qspecl_then [`src`,`id`,`ty`] mp_tac) >>
  (impl_tac >- simp[]) >> disch_then (mp_tac o CONJUNCT2) >>
  (impl_tac >- simp[]) >> strip_tac >> qexists_tac `off` >> simp[]
QED

Theorem tuple_immutable_head_source:
  env_consistent env cx st /\ FLOOKUP env.bare_globals (src,id) = SOME ty ==>
  ?fin. eval_target_place cx (TopLevelNameTarget (src,id)) st =
          (INL (ImmutablePlace src id []),st) /\
        write_place cx (ImmutablePlace src id []) vi st = (INL (),fin) /\
        (!tail. assign_tuple_targets cx (BaseTarget (TopLevelNameTarget (src,id))) vi
          (st with gas_obs := tail) = (INL (),fin with gas_obs := tail)) /\
        fin.scopes = st.scopes /\ fin.gas_obs = st.gas_obs /\
        fin.storage_trace = st.storage_trace
Proof
  strip_tac >>
  drule_all_then strip_assume_tac env_consistent_bare_global_find_NONE >>
  drule_all_then strip_assume_tac env_consistent_bare_global_ready_src >>
  Cases_on `ALOOKUP st.immutables cx.txn.target`
  >- fs[get_source_immutables_def] >>
  fs[IS_SOME_EXISTS] >>
  rename1 `FLOOKUP _ id = SOME entry` >> PairCases_on `entry` >> gvs[] >>
  drule_all_then strip_assume_tac immutable_augassign_source_prefix >>
  drule_all_then (map_every assume_tac o CONJUNCTS o REWRITE_RULE [FORALL_AND_THM])
    immutable_augassign_prefix_obs >>
  drule_all immutable_augassign_write_source >>
  disch_then (qspec_then `vi` assume_tac) >>
  qmatch_asmsub_abbrev_tac `write_place _ _ _ _ = (INL (),fin)` >>
  `fin.scopes = st.scopes /\ fin.gas_obs = st.gas_obs /\
   fin.storage_trace = st.storage_trace` by simp[Abbr `fin`] >>
  drule_then assume_tac immutable_write_place_gas_obs >>
  qexists_tac `fin` >> asm_rewrite_tac[] >>
  gen_tac >> simp[Once evaluate_def,bind_def]
QED

Theorem immutable_assign_suffix_alloca_frame_linked:
  contract_inv mods exps ctx ce cx /\ stmt_state_rel H ctx func ce cx es s /\
  local_ptrs_reserved ce sa /\ ce.ce_is_ctor /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  ce.ce_module_var_type (owner,id) = SOME ty /\
  evaluate_type (get_tenv cx) ty = SOME tv /\ fin.scopes = es.scopes /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) /\
  (!a k. regions_disjoint a k off (type_memory_size tv) ==>
    mem_bytes_at a k q.vs_memory = mem_bytes_at a k s.vs_memory) ==>
  alloca_frame ce es sa s ce fin q
Proof
  strip_tac >> drule_all_then strip_assume_tac immutable_assign_declared_region_linked >>
  irule alloca_frame_of_mem_frame >> simp[] >>
  reverse conj_tac >- (qexistsl_tac [`H`,`ctx`,`cx`,`func`] >> simp[]) >>
  rpt strip_tac >>
  qpat_assum `!a k. regions_disjoint a k _ _ ==> _` irule >>
  qpat_assum `!aid b sz. FLOOKUP _ aid = _ ==> regions_disjoint off _ b sz`
    (drule_then mp_tac) >> simp[regions_disjoint_def,DISJ_COMM]
QED

(* A write below the allocation floor cannot change the taint of the
   saved tuple window or of a pre-existing allocation. *)
Theorem immutable_assign_suffix_taint_frame:
  !off hi new old lo s.
  (!i:num. ~(off <= i /\ i < hi) ==> (i IN new <=> i IN old)) /\
  allocas_from lo s /\ hi <= lo ==>
  (!p k i. lo <= p /\ p <= i /\ i < p+k ==> (i IN new <=> i IN old)) /\
  (!aid a len i. FLOOKUP s.vs_allocas aid = SOME (a,len) /\
    a <= i /\ i < a+len /\ i IN new ==> i IN old)
Proof
  rpt strip_tac
  >- (`~(i < hi)` by decide_tac >> simp[]) >>
  `lo <= a` by
    (qpat_assum `allocas_from lo s` (mp_tac o REWRITE_RULE [ptrDisciplineTheory.allocas_from_def]) >>
     disch_then (drule_then ACCEPT_TAC)) >>
  `~(i < hi)` by decide_tac >>
  qpat_assum `!j. _ ==> (j IN new <=> j IN old)` (qspec_then `i` mp_tac) >>
  simp[]
QED
