Theory bodyFullBopBytestringHash
Ancestors
  bodyFullHashKeccakFixed[qualified,ignore_grammar] exprSimBopBytestring[qualified]
  bodySimFull bodyFullGhostFrame bodyPtrBopTypedSource bodyPtrBopHashRun
  bodyPtrBopHashSemantic bodyPtrBopHashCompile bodyPtrBopHashFootprint
  bodyPtrBopHashSuffix bodyPtrBopHashFrame bodyMemBopHeldHash
  bodyPtrIfExpBytesFrame abiEncodeOwnership venomInst loweringStateRelDefs
  externalEntryShape fragExec fragGasCopyLoop fragGasSeqPtr gasOutcomeFullCompose
  fragGasCopySeqLiftProps ghostSitePlacement gasOriginGhostSitePlacement
  exprSimWordArgs bytestringHashProps exprSimHashBoundary exprSimHash exprSimHyps exprLoweringProps
  exprSimProps bodyFullPreds bodyPtrDefs gasStorage vyperStorageTrace
  loweringPosts exprSimMemDefs allocaHistoryFragment bodyFullUnwrapRun
  gasOutcomeFull exprOperandVar exprLowering compileEnv vyperTyping
  vyperValue vyperInterpreter venomState words list vyperStorageFootprint
  bodyInvSplit[qualified] exprSimHypsDefs[qualified]
  gasOutcomeFullMods[qualified] gasOutcomeFullBindMods[qualified]
  gasOutcomeIfSuffixMods[qualified]
Libs pairLib

Theorem bop_bytestring_hash_post_view:
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  lower_value compile_expr cenv ty e sa = (m,cb) /\
  compile_bytestring_hash m cb = (h,sz) /\
  fn_has_code sa sz func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    ?v. res = INL v /\
      expr_post H ctx func cenv cx e es sa cb s ee v m t /\
      expr_store_bound cx (expr_type e) v m t /\
      t.vs_current_bb = cb.cs_current_bb /\
      t.vs_inst_idx = LENGTH cb.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
      ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
      ghost_kept_at lo cenv es sa G tn s HG un) /\
  (?gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
        (res,ee)) ==>
  ?v tv p w contents b.
    res = INL v /\ m = Var p /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v /\
    ~is_word_type (expr_type e) /\
    expr_val_at cenv cx (expr_type e) sa cb ee v (Var p) t /\
    ptr_val_ok cx (expr_type e) v (Var p) HG un t /\
    lookup_var p t = SOME w /\ not_fresh_at cb p /\
    (v = BytesV contents \/
     ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
    w = n2w b /\ mem_word_at b t.vs_memory = n2w (LENGTH contents) /\
    mem_bytes_at (b + 32) (LENGTH contents) t.vs_memory = contents /\
    b + 32 < dimword(:256) /\ LENGTH contents < dimword(:256)
Proof
  strip_tac >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace)
      ee.storage_trace` by gvs[storage_trace_domain_def] >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> gvs[] >>
  `?tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
        value_has_type tv v` by
    (drule_then strip_assume_tac
       exprBodyPreTypingPropsTheory.expr_body_pre_mods_runtime_typing >>
     drule_then assume_tac
       exprBodyPreCallSafetyPropsTheory.expr_body_pre_mods_call_evaluation_safe >>
     fs[vyperTypeExprSoundnessTheory.runtime_consistent_def] >>
     drule_at (Pat `vyperState$bind _ _ _ = _`)
       (REWRITE_RULE [ETA_AX] vyperTypeEvalSoundnessTheory.eval_expr_read_type_sound) >>
     disch_then (qspec_then `env` mp_tac) >>
     simp[vyperTypeInvariantsTheory.gas_obs_type_invariants] >> strip_tac >>
     `env.type_defs = get_tenv cx` by
       fs[vyperTypeInvariantsTheory.env_consistent_def,
          vyperTypeInvariantsTheory.env_context_consistent_def] >>
     fs[vyperTypeExprSoundnessTheory.value_runtime_typed_def]) >>
  `~is_word_type (expr_type e)` by
    (Cases_on `expr_type e` >> gvs[is_bytestring_type_def, is_word_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     gvs[is_bytestring_type_def, is_word_type_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def, is_word_type_def]) >>
  `expr_val_at cenv cx (expr_type e) sa cb ee v m t` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     gvs[expr_post_def, post_value_type_bytestring]) >>
  `?w. eval_operand m t = SOME w` by metis_tac[expr_val_at_def] >>
  `val_footprint tv v <> 0` by
    (Cases_on `expr_type e` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >> gvs[is_bytestring_type_def] >>
     Cases_on `v` >> gvs[evaluate_type_def, value_has_type_def, val_footprint_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def, evaluate_type_def, value_has_type_def, val_footprint_def]) >>
  `?p. m = Var p` by
    metis_tac[ptr_val_ok_def, ptr_mem_ok_def, post_value_type_bytestring] >>
  gvs[] >>
  `lookup_var p t = SOME w` by gvs[eval_operand_def] >>
  `not_fresh_at cb p` by metis_tac[compile_lower_value_var] >>
  `?contents b.
     (v = BytesV contents \/ ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
     w = n2w b /\ mem_word_at b t.vs_memory = n2w (LENGTH contents) /\
     mem_bytes_at (b + 32) (LENGTH contents) t.vs_memory = contents /\
     b + 32 < dimword(:256) /\ LENGTH contents < dimword(:256)` by
    (Cases_on `expr_type e` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >> gvs[is_bytestring_type_def]
     >- (gvs[evaluate_type_def] >> Cases_on `v` >> gvs[value_has_type_def] >>
         qpat_assum `!H. valid_horizon _ _ H _ ==> _`
           (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
         impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
         drule hash_string_post_view >> simp[evaluate_type_def] >> strip_tac >>
         metis_tac[optionTheory.SOME_11, LENGTH_MAP]) >>
     rename1 `BytesT bd` >> Cases_on `bd` >> gvs[is_bytestring_type_def] >>
     gvs[evaluate_type_def] >> Cases_on `v` >> gvs[value_has_type_def] >>
     qpat_assum `!H. valid_horizon _ _ H _ ==> _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     drule hash_dynamic_post_view >> simp[evaluate_type_def] >> strip_tac >>
     metis_tac[optionTheory.SOME_11]) >>
  qexistsl_tac [`contents`, `b`] >> simp[]
QED

Theorem bop_bytestring_hash_operational_certificate:
  ~t.vs_halted /\
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  lower_value compile_expr cenv ty e sa = (m,cb) /\
  compile_bytestring_hash m cb = (h,sz) /\
  fn_has_code sa sz func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    ?v. res = INL v /\
      expr_post H ctx func cenv cx e es sa cb s ee v m t /\
      expr_store_bound cx (expr_type e) v m t /\
      t.vs_current_bb = cb.cs_current_bb /\
      t.vs_inst_idx = LENGTH cb.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
      ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
      ghost_kept_at lo cenv es sa G tn s HG un) /\
  (?gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
        (res,ee)) /\
  (?v tv p w contents b.
    res = INL v /\ m = Var p /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v /\
    ~is_word_type (expr_type e) /\
    expr_val_at cenv cx (expr_type e) sa cb ee v (Var p) t /\
    ptr_val_ok cx (expr_type e) v (Var p) HG un t /\
    lookup_var p t = SOME w /\ not_fresh_at cb p /\
    (v = BytesV contents \/
     ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
    w = n2w b /\ mem_word_at b t.vs_memory = n2w (LENGTH contents) /\
    mem_bytes_at (b + 32) (LENGTH contents) t.vs_memory = contents /\
    b + 32 < dimword(:256) /\ LENGTH contents < dimword(:256)) ==>
  ?raw u HG' un'.
    u = (raw with vs_inst_idx := LENGTH sz.cs_current_insts) /\
    run_inst_seq (emitted_insts cb sz) t = OK raw /\
    (raw with vs_vars := t.vs_vars) = t /\
    (!x. not_fresh_at cb x ==>
       lookup_var x raw = lookup_var x t /\ FLOOKUP HG' x = FLOOKUP HG x /\
       FLOOKUP un'.t_var x = FLOOKUP un.t_var x) /\
    un'.t_mem = un.t_mem /\ un'.t_stor = un.t_stor /\
    un'.t_trans = un.t_trans /\ un'.t_imm = un.t_imm /\
    op_prov HG' h = NONE /\ op_taint un' h = {} /\
    (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
    (?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h u = SOME (word_of_bytes_be (Keccak_256_w64 contents))) /\
    (ghost_sites_placed ctx HG t ==> ghost_sites_placed ctx HG' u) /\
    (!H. valid_horizon cx st0 H ee.storage_trace ==>
       gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,HG,un) []
         (OK u,HG',un'))
Proof
  strip_tac >> qpat_x_assum `m = Var _` SUBST_ALL_TAC >>
  drule compile_bytestring_hash_run_nofresh >>
  disch_then (qspecl_then [`t`, `contents`, `b`] mp_tac) >>
  simp[eval_operand_def] >>
  disch_then (qx_choose_then `hash_end` strip_assume_tac) >>
  `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace)
      ee.storage_trace` by gvs[storage_trace_domain_def] >>
  (qpat_assum `!H. valid_horizon _ _ H _ ==> _`
    (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
   (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac) >>
  `cs_extends sa cb /\ sa.cs_next_var <= cb.cs_next_var /\
    sa.cs_next_id <= cb.cs_next_id` by
    (drule (CONJUNCT2 compile_expr_grows) >> simp[]) >>
  `cs_extends cb sz` by
    (mp_tac (Q.SPECL [`Var p`, `cb`, `\x. T`] compile_bytestring_hash_labels) >>
     simp[]) >>
  `fn_has_code cb sz func` by
    (irule fn_has_code_mid >> simp[] >> qexistsl_tac [`sz`, `sa`] >>
     simp[cs_extends_refl]) >>
  `stmt_state_rel (storage_trace_horizon ee.storage_trace) ctx func cenv cx ee t` by
    metis_tac[expr_post_state] >>
  `32 + LENGTH contents <= val_footprint tv v` by
    (Cases_on `expr_type e` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     gvs[is_bytestring_type_def, evaluate_type_def, value_has_type_def,
         val_footprint_def] >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def, evaluate_type_def, value_has_type_def,
         val_footprint_def]) >>
  drule_all bop_hash_semantic_ranges >> strip_tac >>
  `ptr_mem_ok cx (expr_type e) v (Var p) HG un t` by
    gvs[ptr_val_ok_def] >>
  `eval_operand (Var p) t = SOME w` by simp[eval_operand_def] >>
  `(!i. w2n w <= i /\ i < w2n w + 32 ==> i NOTIN un.t_mem) /\
   (!i. w2n w + 32 <= i /\ i < w2n w + 32 + LENGTH contents ==>
        i NOTIN un.t_mem)` by
    (Cases_on `expr_type e` >> gvs[is_bytestring_type_def] >>
     rename1 `BaseT bt` >> Cases_on `bt` >>
     gvs[is_bytestring_type_def, evaluate_type_def] >-
       (gvs[value_has_type_def] >> drule ptr_mem_ok_string_clean >>
        simp[evaluate_type_def]) >>
     rename1 `BytesT bd` >> Cases_on `bd` >>
     gvs[is_bytestring_type_def, evaluate_type_def, value_has_type_def] >>
     drule ptr_mem_ok_bytes_clean >> simp[evaluate_type_def]) >>
  `w2n (w + 32w) = w2n w + 32` by
    (qpat_assum `w = n2w b` (fn th => rewrite_tac[th]) >>
     simp[word_add_n2w]) >>
  `!i. w2n (w + 32w) <= i /\
        i < w2n (w + 32w) + LENGTH contents ==> i NOTIN un.t_mem` by simp[] >>
  `mem_word_at (w2n w) t.vs_memory = n2w (LENGTH contents)` by
    (qpat_assum `w = n2w b` (fn th => rewrite_tac[th]) >> simp[]) >>
  drule_all bop_hash_compile_emission >> strip_tac >>
  qpat_assum `emitted_insts _ _ = _` (fn th =>
    rule_assum_tac (PURE_REWRITE_RULE [th]) >> assume_tac th) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    (qpat_assum `!H. valid_horizon _ _ H _ ==> ?v. _`
       (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_assum `expr_post _ ctx func cenv cx e es sa cb s ee _ _ t`
       (ACCEPT_TAC o MATCH_MP bodyFullHashKeccakFixedTheory.stmt_state_rel_allocas_below_fmp o
        MATCH_MP expr_post_state)) >>
  drule_all (GEN_ALL (REWRITE_RULE [REFL_CLAUSE, AND_CLAUSES]
    (Q.INST [`h` |-> `h'`,
             `iA` |-> `mk_inst aId ADD [Var p; Lit 32w] [q]`,
             `iL` |-> `mk_inst lId MLOAD [Var p] [l]`,
             `iH` |-> `mk_inst hId SHA3 [Var q; Var l] [h']`]
      (SPEC_ALL bop_hash_run_checked)))) >>
  disch_then (fn th => assume_tac th >>
    qspecl_then [`func`, `PG`, `DF (storage_trace_horizon ee.storage_trace)`]
      strip_assume_tac th) >>
  rename1 `inst_seq_ptr F _ 0 ctx func PG HG un _ t HGf unf` >>
  `!D. inst_seq_ptr F D 0 ctx func PG HG un
     [mk_inst aId ADD [Var p; Lit 32w] [q];
      mk_inst lId MLOAD [Var p] [l];
      mk_inst hId SHA3 [Var q; Var l] [h']] t HGf unf` by
    (gen_tac >>
     qpat_assum `!fn PG D. _` (qspecl_then [`func`, `PG`, `D`] strip_assume_tac) >>
     qpat_x_assum `!fn PG D. _` kall_tac >>
     `G' = HGf /\ tn' = unf` by metis_tac[inst_seq_ptr_ghost_unique] >>
     gvs[]) >>
  `unf.t_imm = un.t_imm` by
    (qpat_assum `inst_seq_ptr F _ 0 _ _ _ _ _ _ _ HGf unf`
       (mp_then Any mp_tac inst_seq_ptr_immutable_frame) >>
     simp[mk_inst_def]) >>
  `allocas_from lo t` by gvs[ghost_inv_at_def] >>
  `!D. inst_seq_ptr F D lo ctx func PG HG un
     [mk_inst aId ADD [Var p; Lit 32w] [q];
      mk_inst lId MLOAD [Var p] [l];
      mk_inst hId SHA3 [Var q; Var l] [h']] t HGf unf` by
    (gen_tac >> irule inst_seq_ptr_lower_bound_transport >>
     conj_tac >- simp[mk_inst_def] >>
     simp[] >> qexists_tac `0` >> simp[]) >>
  `b + 32 + LENGTH contents <= t.vs_alloca_next` by
    (drule_all abi_encode_owned_footprint_frontier >>
     gvs[] >> decide_tac) >>
  `run_inst_seq_mem_ok (emitted_insts cb sz) t` by
    (irule held_hash_mem_ok >> goal_assum (drule_at Any) >>
     simp[eval_operand_def] >> qexistsl_tac [`h`, `Var p`] >>
     simp[eval_operand_def] >> gvs[] >> decide_tac) >>
  drule_all bop_hash_compile_placement >> strip_tac >>
  drule bop_hash_compile_layout >> strip_tac >>
  drule compile_bytestring_hash_shape >> strip_tac >>
  `ghost_sites_placed ctx HG t ==> ghost_sites_placed ctx HGf hash_end` by
    (strip_tac >>
     irule inst_seq_ptr_ghost_sites_placed >>
     qexistsl_tac [`DF (storage_trace_horizon ee.storage_trace)`, `HG`, `PG`,
       `emitted_insts cb sz`, `func`, `lo`, `F`, `t`, `un`, `unf`] >>
     simp[mk_inst_def, is_terminator_def] >>
     RULE_ASSUM_TAC (REWRITE_RULE [mk_inst_def]) >> simp[]) >>
  qexistsl_tac [`hash_end`, `HGf`, `unf`] >>
  simp[] >>
  rpt strip_tac >>
  qspecl_then [`DF H`, `emitted_insts cb sz`, `t`, `hash_end`] mp_tac
    (Q.GEN `D` (Q.INST [`retaint` |-> `F`] run_inst_seq_gas_origin_ptr_path)) >>
  simp[] >>
  disch_then (qspecl_then [`HG`, `un`, `HGf`, `unf`] mp_tac) >>
  simp[] >> disch_then irule >> simp[] >>
  (conj_tac >-
    (rpt strip_tac >> irule memSafeRunTheory.dalloca_no_wrap_non_dalloca >>
     `EVERY (\j. j.inst_opcode <> DALLOCA) ((pre ++ [i]) ++ post)` by
       (qpat_assum `_ = (pre ++ [i]) ++ post`
          (fn th => pure_once_rewrite_tac[GSYM th]) >> simp[mk_inst_def]) >>
     fs[EVERY_APPEND])) >>
  qexists_tac `bb` >>
  qpat_x_assum `isPREFIX _ _` mp_tac >> simp[] >> metis_tac[]
QED

Theorem bop_bytestring_hash_suffix_frame_from_certificate:
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  lower_value compile_expr cenv ty e sa = (m,cb) /\
  compile_bytestring_hash m cb = (h,sz) /\
  fn_has_code sa sz func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    ?v. res = INL v /\
      expr_post H ctx func cenv cx e es sa cb s ee v m t /\
      expr_store_bound cx (expr_type e) v m t /\
      t.vs_current_bb = cb.cs_current_bb /\
      t.vs_inst_idx = LENGTH cb.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
      ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
      ghost_kept_at lo cenv es sa G tn s HG un) /\
  (?gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (res,ee)) /\
  (?v tv p w contents b.
    res = INL v /\ m = Var p /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v /\
    ~is_word_type (expr_type e) /\
    expr_val_at cenv cx (expr_type e) sa cb ee v (Var p) t /\
    ptr_val_ok cx (expr_type e) v (Var p) HG un t /\
    lookup_var p t = SOME w /\ not_fresh_at cb p /\
    (v = BytesV contents \/
     ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
    w = n2w b /\ mem_word_at b t.vs_memory = n2w (LENGTH contents) /\
    mem_bytes_at (b + 32) (LENGTH contents) t.vs_memory = contents /\
    b + 32 < dimword(:256) /\ LENGTH contents < dimword(:256)) /\
  u = (raw with vs_inst_idx := LENGTH sz.cs_current_insts) /\
  run_inst_seq (emitted_insts cb sz) t = OK raw /\
  (raw with vs_vars := t.vs_vars) = t /\
  (!x. not_fresh_at cb x ==>
     lookup_var x raw = lookup_var x t /\ FLOOKUP HG' x = FLOOKUP HG x /\
     FLOOKUP un'.t_var x = FLOOKUP un.t_var x) /\
  un'.t_mem = un.t_mem /\ un'.t_stor = un.t_stor /\
  un'.t_trans = un.t_trans /\ un'.t_imm = un.t_imm /\
  op_prov HG' h = NONE /\ op_taint un' h = {} /\
  (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
  (?v contents. res = INL v /\
    (v = BytesV contents \/
     ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
    eval_operand h u = SOME (word_of_bytes_be (Keccak_256_w64 contents))) /\
  (ghost_sites_placed ctx HG t ==> ghost_sites_placed ctx HG' u) /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,HG,un) []
       (OK u,HG',un')) ==>
  !H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,HG,un) [] (OK u,HG',un') /\
    ?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h u = SOME (word_of_bytes_be (Keccak_256_w64 contents)) /\
      op_prov HG' h = NONE /\ op_taint un' h = {} /\
      (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
      stmt_state_rel H ctx func cenv cx ee u /\
      ghost_inv_at (DF H) lo d cenv cx ee HG' un' u /\ ~u.vs_halted /\
      u.vs_current_bb = sz.cs_current_bb /\ u.vs_inst_idx = LENGTH sz.cs_current_insts /\
          alloca_history func u /\ s.vs_alloca_next <= u.vs_alloca_next /\
      wb_frame cenv es ee sa s u /\
      ghost_kept_at lo cenv es sa G tn s HG' un' /\
      (~expr_has_effect e ==> pure_frame cenv func es sa s u)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> ?v. _`
    (qspec_then `H` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  `cs_extends sa cb /\ sa.cs_next_var <= cb.cs_next_var` by
    (drule (CONJUNCT2 compile_expr_grows) >> simp[]) >>
  `local_ptrs_reserved cenv cb` by metis_tac[local_ptrs_reserved_next_var] >>
  `!x. not_fresh_at sa x ==> not_fresh_at cb x` by
    (gvs[not_fresh_at_def] >> rpt strip_tac >> decide_tac) >>
  `stmt_state_rel H ctx func cenv cx ee t` by metis_tac[expr_post_state] >>
  `stmt_state_rel H ctx func cenv cx ee u` by
    (qpat_assum `m = Var _` SUBST_ALL_TAC >>
     qpat_assum `u = _` SUBST1_TAC >>
     irule bop_hash_compile_state_rel >> metis_tac[]) >>
  `u.vs_memory = t.vs_memory /\ u.vs_allocas = t.vs_allocas /\
   u.vs_alloca_next = t.vs_alloca_next /\ u.vs_call_ctx = t.vs_call_ctx /\
   u.vs_accounts = t.vs_accounts /\ u.vs_transient = t.vs_transient /\
   u.vs_immutables = t.vs_immutables /\ u.vs_current_bb = t.vs_current_bb` by
    (qpat_assum `raw with vs_vars := _ = _` mp_tac >>
     simp[venom_state_component_equality] >> rpt strip_tac >> gvs[]) >>
  `!x. not_fresh_at sa x ==>
     lookup_var x u = lookup_var x t /\ FLOOKUP HG' x = FLOOKUP HG x /\
     op_taint un' (Var x) = op_taint un (Var x)` by
    (rpt strip_tac >> simp[ptrDisciplineTheory.op_taint_def] >>
     qpat_assum `u = _` SUBST1_TAC >> simp[lookup_var_def] >>
     metis_tac[lookup_var_def]) >>
  `ghost_inv_at (DF H) lo d cenv cx ee HG' un' u` by
    (irule ghost_inv_at_exterior_frame >>
     qexistsl_tac [`HG`, `ee`, `t`, `sa`, `un`] >> simp[]) >>
  `gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,HG,un) [] (OK u,HG',un')` by
    metis_tac[] >>
  `~u.vs_halted` by
    (drule fragGasOriginPtrTheory.gas_origin_ptr_path_projections >> strip_tac >>
     drule gas_path_ptr_ok_not_halted >> simp[]) >>
  `wb_frame cenv es ee sa s t` by metis_tac[expr_post_frame] >>
  `wb_frame cenv es ee sa s u` by
    (irule wb_frame_readonly_tail >> qexistsl_tac [`sa`, `t`] >>
     simp[] >> metis_tac[]) >>
  `ghost_kept_at lo cenv es sa G tn s HG' un'` by
    (gvs[ghost_kept_at_def] >> metis_tac[]) >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s u` by
    (strip_tac >> irule pure_frame_mem_tail >> qexists_tac `t` >>
     simp[] >> metis_tac[expr_post_pure_frame]) >>
  drule bop_hash_compile_layout >> strip_tac >>
  `alloca_history func u` by
    (qpat_assum `u = _` SUBST1_TAC >>
     irule emitted_alloca_history >> conj_tac >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`emitted_insts cb sz`, `t`, `cb`] >>
     simp[] >>
     drule bytestringHashPropsTheory.compile_bytestring_hash_shape >>
     strip_tac >> simp[] >>
     conj_tac >- gvs[stmt_state_rel_def] >>
     conj_tac >- (gvs[EVERY_MEM] >> metis_tac[]) >>
     metis_tac[fn_has_code_split]) >>
  gvs[] >> metis_tac[]
QED

Theorem bop_bytestring_hash_suffix_from_view:
  ~t.vs_halted /\
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  lower_value compile_expr cenv ty e sa = (m,cb) /\
  compile_bytestring_hash m cb = (h,sz) /\
  fn_has_code sa sz func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    ?v. res = INL v /\
      expr_post H ctx func cenv cx e es sa cb s ee v m t /\
      expr_store_bound cx (expr_type e) v m t /\
      t.vs_current_bb = cb.cs_current_bb /\
      t.vs_inst_idx = LENGTH cb.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
      ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
      ghost_kept_at lo cenv es sa G tn s HG un) /\
  (?gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (res,ee)) /\
  (?v tv p w contents b.
    res = INL v /\ m = Var p /\
    evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\ value_has_type tv v /\
    ~is_word_type (expr_type e) /\
    expr_val_at cenv cx (expr_type e) sa cb ee v (Var p) t /\
    ptr_val_ok cx (expr_type e) v (Var p) HG un t /\
    lookup_var p t = SOME w /\ not_fresh_at cb p /\
    (v = BytesV contents \/
     ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
    w = n2w b /\ mem_word_at b t.vs_memory = n2w (LENGTH contents) /\
    mem_bytes_at (b + 32) (LENGTH contents) t.vs_memory = contents /\
    b + 32 < dimword(:256) /\ LENGTH contents < dimword(:256)) ==>
  ?u HG' un'. !H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,HG,un) [] (OK u,HG',un') /\
    ?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h u = SOME (word_of_bytes_be (Keccak_256_w64 contents)) /\
      op_prov HG' h = NONE /\ op_taint un' h = {} /\
      (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
      stmt_state_rel H ctx func cenv cx ee u /\
      ghost_inv_at (DF H) lo d cenv cx ee HG' un' u /\ ~u.vs_halted /\
      u.vs_current_bb = sz.cs_current_bb /\ u.vs_inst_idx = LENGTH sz.cs_current_insts /\
      (ghost_sites_placed ctx HG t ==> ghost_sites_placed ctx HG' u) /\
      alloca_history func u /\ s.vs_alloca_next <= u.vs_alloca_next /\
      wb_frame cenv es ee sa s u /\
      ghost_kept_at lo cenv es sa G tn s HG' un' /\
      (~expr_has_effect e ==> pure_frame cenv func es sa s u) /\
      u.vs_memory = t.vs_memory /\ un'.t_mem = un.t_mem
Proof
  disch_then (fn th => assume_tac th >>
    (qx_choose_then `raw` (qx_choose_then `u` (qx_choose_then `HG'`
      (qx_choose_then `un'` (map_every assume_tac o CONJUNCTS)))))
      (MATCH_MP bop_bytestring_hash_operational_certificate th)) >>
  `u.vs_memory = t.vs_memory` by
    (qpat_assum `raw with vs_vars := _ = t` mp_tac >>
     qpat_assum `u = _` (fn th => simp_tac (srw_ss()) [th, venom_state_component_equality])) >>
  qexistsl_tac [`u`, `HG'`, `un'`] >>
  qpat_x_assum `~t.vs_halted /\ _` (map_every assume_tac o CONJUNCTS) >>
  mp_tac (Q.INST [`ty` |-> `ty`] bop_bytestring_hash_suffix_frame_from_certificate) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then assume_tac >> gen_tac >> disch_tac >>
  first_x_assum (drule_then (CONJUNCTS_THEN2 assume_tac
    (qx_choosel_then [`v`, `contents`] (map_every assume_tac o CONJUNCTS)))) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`v`, `contents`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem bop_bytestring_hash_suffix_full:
  ~t.vs_halted /\
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\
  lower_value compile_expr cenv ty e sa = (m,cb) /\
  compile_bytestring_hash m cb = (h,sz) /\
  fn_has_code sa sz func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  storage_trace_domain cx st0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    ?v. res = INL v /\
      expr_post H ctx func cenv cx e es sa cb s ee v m t /\
      expr_store_bound cx (expr_type e) v m t /\
      t.vs_current_bb = cb.cs_current_bb /\
      t.vs_inst_idx = LENGTH cb.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
      ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
      (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
      ghost_kept_at lo cenv es sa G tn s HG un) /\
  (?gs. bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) = (res,ee)) ==>
  ?u HG' un'. !H. valid_horizon cx st0 H ee.storage_trace ==>
    gas_origin_ptr_path F (DF H,lo,explicit,ctx,func,PG) (t,HG,un) [] (OK u,HG',un') /\
    ?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h u = SOME (word_of_bytes_be (Keccak_256_w64 contents)) /\
      op_prov HG' h = NONE /\ op_taint un' h = {} /\
      (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
      stmt_state_rel H ctx func cenv cx ee u /\
      ghost_inv_at (DF H) lo d cenv cx ee HG' un' u /\ ~u.vs_halted /\
      u.vs_current_bb = sz.cs_current_bb /\ u.vs_inst_idx = LENGTH sz.cs_current_insts /\
      (ghost_sites_placed ctx HG t ==> ghost_sites_placed ctx HG' u) /\
      alloca_history func u /\ s.vs_alloca_next <= u.vs_alloca_next /\
      wb_frame cenv es ee sa s u /\
      ghost_kept_at lo cenv es sa G tn s HG' un' /\
      (~expr_has_effect e ==> pure_frame cenv func es sa s u) /\
      u.vs_memory = t.vs_memory /\ un'.t_mem = un.t_mem
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  MATCH_MP_TAC (Q.INST [`ty` |-> `ty`] bop_bytestring_hash_suffix_from_view) >>
  reverse (rpt conj_tac)
  >- (MATCH_MP_TAC (Q.INST [`ty` |-> `ty`] bop_bytestring_hash_post_view) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

fun selected_hash_exit_tac finish_hash g = (
  strip_tac >> Cases_on `bytestring_literal_hash e`
  >- (Cases_on `lower_value compile_expr cenv ty e sa` >>
      rename1 `lower_value compile_expr cenv ty e sa = (m,cb)` >> gvs[] >>
      qmatch_asmsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ J R` >>
      qmatch_goalsub_abbrev_tac `gas_outcome_full_mods F _ _ _ _ _ _ PostHash R` >>
      `gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
        (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
        (\H res ee HG un t. J H res ee HG un t /\ ~t.vs_halted /\
          ee.gas_obs = [] /\ ?xs. !tail. bind (eval_expr cx e) (read_result cx)
            (es with gas_obs := xs ++ tail) = (res,ee with gas_obs := tail)) R` by
        (irule gasOutcomeFullBindModsTheory.gas_outcome_full_mods_post_source >>
         qexistsl_tac [`J`,`R`] >> simp[] >> metis_tac[]) >>
      pop_assum (mp_then Any mp_tac
        gasOutcomeIfSuffixModsTheory.gas_outcome_full_mods_zero_suffix_mono) >>
      disch_then irule >> conj_tac >- (rpt strip_tac >> simp[]) >>
      qx_genl_tac [`res`, `ee`, `G1`, `tn1`, `t`] >> strip_tac >>
      `valid_horizon cx st0 (storage_trace_horizon ee.storage_trace)
         ee.storage_trace` by gvs[storage_trace_domain_def] >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> _`
        (qspec_then `storage_trace_horizon ee.storage_trace` mp_tac) >>
      (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (strip_assume_tac o BETA_RULE) >>
      `?gs. bind (eval_expr cx e) (read_result cx)
        (es with gas_obs := gs) = (res,ee)` by
        (qexists_tac `xs` >>
         qpat_x_assum `!tail. _` (qspec_then `[]` mp_tac) >>
         simp[vyperStateTheory.evaluation_state_component_equality]) >>
      simp[Abbr `PostHash`] >>
      mp_tac (Q.INST [`HG` |-> `G1`, `un` |-> `tn1`, `ty` |-> `ty`]
        bop_bytestring_hash_suffix_full) >>
      (impl_tac >-
        (rpt conj_tac >> simp[post_value_type_bytestring, Abbr `J`] >>
         metis_tac[])) >>
      disch_then (qx_choosel_then [`u`, `HG'`, `un'`] assume_tac) >>
      qexistsl_tac [`u`, `HG'`, `un'`] >>
      gen_tac >> disch_tac >>
      qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==>
          gas_origin_ptr_path F _ _ [] (OK u,HG',un') /\ _`
        (qspec_then `H` (drule_then (CONJUNCTS_THEN2 assume_tac
          (qx_choosel_then [`hash_value`, `contents`] (map_every assume_tac o CONJUNCTS))))) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl_tac [`hash_value`, `contents`] >>
      finish_hash) >>
  gvs[] >>
  drule exprSimBopBytestringTheory.comparison_hash_literal >>
  disch_then (qspec_then `cx` (qx_choose_then `v`
    (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  irule gas_outcome_full_mods_pure >>
  reverse conj_tac >- simp[] >>
  qexistsl_tac [`G`, `es`, `INL v`, `s`, `tn`] >>
  simp[] >> gen_tac >> disch_tac >>
  conj_tac >- (irule (cj 1 fragGasOriginPtrTheory.gas_origin_ptr_path_rules) >> simp[]) >>
  `ghost_inv_at (DF H) lo d cenv cx es G tn s` by metis_tac[] >>
  qpat_x_assum `(?bs. v = BytesV bs /\ _) \/ _` strip_assume_tac >>
  gvs[byteTheory.word_of_bytes_be_def, eval_operand_def, wb_frame_gas_obs,
      ptrDisciplineTheory.op_taint_def, wb_frame_refl,
      ghost_kept_at_def, ghost_inv_at_def, ctor_immutable_kept_def] >>
  first_assum ACCEPT_TAC
) g;

Theorem bop_bytestring_selected_hash_full_exit:
  (case bytestring_literal_hash e of
     NONE => compile_bytestring_hash (FST (lower_value compile_expr cenv ty e sa))
       (SND (lower_value compile_expr cenv ty e sa))
   | SOME digest => (Lit digest,sa)) = (h,sz) /\
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ fn_has_code sa sz func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  alloca_history func s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G tn s) /\
  (!m cb. bytestring_literal_hash e = NONE /\
    lower_value compile_expr cenv ty e sa = (m,cb) ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
      (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
      (\H res ee HG un t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa cb s ee v m t /\
        expr_store_bound cx (expr_type e) v m t /\
        t.vs_current_bb = cb.cs_current_bb /\
        t.vs_inst_idx = LENGTH cb.cs_current_insts /\
        alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
        ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
        ghost_kept_at lo cenv es sa G tn s HG un)
      R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee HG un t. ?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h t = SOME (word_of_bytes_be (Keccak_256_w64 contents)) /\
      op_prov HG h = NONE /\ op_taint un h = {} /\
      (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
      stmt_state_rel H ctx func cenv cx ee t /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\ ~t.vs_halted /\
      t.vs_current_bb = sz.cs_current_bb /\ t.vs_inst_idx = LENGTH sz.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      wb_frame cenv es ee sa s t /\ ghost_kept_at lo cenv es sa G tn s HG un /\
      (~expr_has_effect e ==> pure_frame cenv func es sa s t))
    R
Proof
  selected_hash_exit_tac (rpt conj_tac >> first_assum ACCEPT_TAC)
QED

Theorem bop_bytestring_selected_hash_full_exit_kept:
  (case bytestring_literal_hash e of
     NONE => compile_bytestring_hash (FST (lower_value compile_expr cenv ty e sa))
       (SND (lower_value compile_expr cenv ty e sa))
   | SOME digest => (Lit digest,sa)) = (h,sz) /\
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ fn_has_code sa sz func /\
  fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  alloca_history func s /\ ~s.vs_halted /\
  ghost_sites_placed ctx G s /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G tn s) /\
  (!m cb. bytestring_literal_hash e = NONE /\
    lower_value compile_expr cenv ty e sa = (m,cb) ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
      (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
      (\H res ee HG un t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa cb s ee v m t /\
        expr_store_bound cx (expr_type e) v m t /\
        t.vs_current_bb = cb.cs_current_bb /\
        t.vs_inst_idx = LENGTH cb.cs_current_insts /\
        ghost_sites_placed ctx HG t /\
        alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
        ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
        ghost_kept_at lo cenv es sa G tn s HG un /\
        ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s tn t un)
      R) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee HG un t. ?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h t = SOME (word_of_bytes_be (Keccak_256_w64 contents)) /\
      op_prov HG h = NONE /\ op_taint un h = {} /\
      (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
      stmt_state_rel H ctx func cenv cx ee t /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\ ~t.vs_halted /\
      t.vs_current_bb = sz.cs_current_bb /\ t.vs_inst_idx = LENGTH sz.cs_current_insts /\
      ghost_sites_placed ctx HG t /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      wb_frame cenv es ee sa s t /\ ghost_kept_at lo cenv es sa G tn s HG un /\
      (~expr_has_effect e ==> pure_frame cenv func es sa s t) /\
      ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s tn t un)
    R
Proof
  selected_hash_exit_tac (
  `ghost_sites_placed ctx G1 t` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==>
        (\H res ee HG un t. J H res ee HG un t /\ _) H res ee G1 tn1 t`
       (qspec_then `H` (drule_then (mp_tac o CONJUNCT1 o BETA_RULE))) >>
     simp[Abbr `J`]) >>
  `ghost_sites_placed ctx HG' u` by simp[] >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s tn t tn1` by
    (qpat_assum `!H. valid_horizon _ _ H ee.storage_trace ==>
        (\H res ee HG un t. J H res ee HG un t /\ _) H res ee G1 tn1 t`
       (qspec_then `H` (drule_then (mp_tac o CONJUNCT1 o BETA_RULE))) >>
     simp[Abbr `J`]) >>
  `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s tn u un'` by
    (qpat_assum `ctor_immutable_kept lo (expr_accesses cenv.ce_modules e) cenv cx s tn t tn1` mp_tac >>
     qpat_assum `u.vs_memory = t.vs_memory` (fn me =>
       qpat_assum `un'.t_mem = tn1.t_mem` (fn te =>
         simp_tac (srw_ss()) [ctor_immutable_kept_def, me, te]))) >>
  rpt conj_tac >> first_assum ACCEPT_TAC)
QED

Theorem bop_bytestring_selected_hash_full:
  (case bytestring_literal_hash e of
     NONE => compile_bytestring_hash (FST (lower_value compile_expr cenv (expr_type e) e sa))
       (SND (lower_value compile_expr cenv (expr_type e) e sa))
   | SOME digest => (Lit digest,sa)) = (h,sz) /\
  is_bytestring_type (expr_type e) /\ expr_body_pre_mods mods cenv cx env e es /\
  (contract_inv mods exps ctx cenv cx /\
     module_body_inv mods cenv.ce_module tops cenv cx) /\ fn_has_code sa sz func /\
  fn_inst_ids_distinct func /\ ~ctx_has_dalloca ctx /\ local_ptrs_reserved cenv sa /\
  (!x n. cenv.ce_return_buf = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  (!x n. cenv.ce_return_pc = SOME (PtrVar (Var x) n) ==> not_fresh_at sa x) /\
  alloca_history func s /\ ~s.vs_halted /\
  s.vs_current_bb = sa.cs_current_bb /\ s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  (!H. valid_horizon cx st0 H es.storage_trace ==>
    stmt_state_rel H ctx func cenv cx es s /\
    storage_well_formed_on cx es (FST H) /\
    ghost_inv_at (DF H) lo d cenv cx es G tn s) /\
  (!m cb. bytestring_literal_hash e = NONE /\
    lower_value compile_expr cenv (expr_type e) e sa = (m,cb) ==>
    gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
      (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
      (\H res ee HG un t. ?v. res = INL v /\
        expr_post H ctx func cenv cx e es sa cb s ee v m t /\
        expr_store_bound cx (expr_type e) v m t /\
        t.vs_current_bb = cb.cs_current_bb /\
        t.vs_inst_idx = LENGTH cb.cs_current_insts /\
        alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
        ghost_inv_at (DF H) lo d cenv cx ee HG un t /\
        ptr_val_ok cx (post_value_type cenv e) v m HG un t /\
        (~is_word_type (post_value_type cenv e) ==> ptr_buf_ok cenv e m HG t) /\
        ghost_kept_at lo cenv es sa G tn s HG un)
      (\H res ee gt r. expr_exit res r)) ==>
  gas_outcome_full_mods F (DF,lo,explicit,ctx,func,PG) cenv.ce_modules cx st0
    (bind (eval_expr cx e) (read_result cx)) (es,s,G,tn)
    (\H res ee HG un t. ?v contents. res = INL v /\
      (v = BytesV contents \/
       ?str. v = StringV str /\ contents = MAP (n2w o ORD) str) /\
      eval_operand h t = SOME (word_of_bytes_be (Keccak_256_w64 contents)) /\
      op_prov HG h = NONE /\ op_taint un h = {} /\
      (!z. h = Var z ==> not_fresh_at sz z) /\ (!l. h <> Label l) /\
      stmt_state_rel H ctx func cenv cx ee t /\
      ghost_inv_at (DF H) lo d cenv cx ee HG un t /\ ~t.vs_halted /\
      t.vs_current_bb = sz.cs_current_bb /\ t.vs_inst_idx = LENGTH sz.cs_current_insts /\
      alloca_history func t /\ s.vs_alloca_next <= t.vs_alloca_next /\
      wb_frame cenv es ee sa s t /\ ghost_kept_at lo cenv es sa G tn s HG un /\
      (~expr_has_effect e ==> pure_frame cenv func es sa s t))
    (\H res ee gt r. expr_exit res r)
Proof
  strip_tac >>
  irule (Q.INST [`ty` |-> `expr_type e`] bop_bytestring_selected_hash_full_exit) >>
  fs[post_value_type_bytestring] >> metis_tac[]
QED
