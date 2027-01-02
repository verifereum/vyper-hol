Theory bodyFullAssignImmutableEmpty
Ancestors
  vfmBuffer[qualified,ignore_grammar]
  ctorDeployDeadSection immSectionDead gasContext valueEncodingDefs valueEncodingProps
  valueEncodingProofs abiEncoderMemory cv_std byte words divides arithmetic list
  ptrDiscipline context emitHelper fragExec
  venomState venomInst venomExecSemantics loweringStateRelDefs
  string ASCIInumbers rich_list pred_set
  bodyFullMemoryFrames bodyPtrBytestringBuiltinsWindowGhost vyperPlaceFrames
  stmtSimAugAssignPlaceMemory vyperPlaceWriteSoundness
  immutableAssignEmpty immutableDeployAssignRestore immutableDeployAssignMemoryFrame
  exprSimProps alist compileEnv exprLoweringProps
  bodySim bodyInvCodeProps bodyStorageMetadata immutableRelation
  ctorDeployDeadSectionFrame compileVyper venomMemProps stateRelProj
  bodyPtrDefs stmtSimDefs vyperState vyperTyping vyperTypeEnv vyperTypeValues
  exprSimHypsDefs vyperContext finite_map
  bodyInvSplit[qualified] bodyGhostWindowPrefix placeMemoryProtectedFrame
  bodyFullShadowBodyInv immutableRegionDeadProps
  immutableRegionTypingProps[qualified] immutableRootLinkedPost[qualified]


Theorem num_of_bytes_mono[local]:
  !xs ys. LIST_REL (\x y. w2n x <= w2n y) xs ys ==>
    num_of_bytes xs <= num_of_bytes ys
Proof
  Induct >> Cases_on `ys` >> simp[num_of_bytes_def] >>
  rpt strip_tac >> res_tac >> decide_tac
QED

Theorem mem_word_at_bytewise_mono:
  LIST_REL (\x y. w2n x <= w2n y) (mem_bytes_at a 32 sec') (mem_bytes_at a 32 sec) ==>
  w2n (mem_word_at a sec') <= w2n (mem_word_at a sec)
Proof
  strip_tac >>
  drule LIST_REL_REVERSE >>
  disch_then (assume_tac o MATCH_MP num_of_bytes_mono) >>
  `!m. num_of_bytes (REVERSE (mem_bytes_at a 32 m)) < dimword (:256)` by
    (gen_tac >> mp_tac (Q.SPEC `REVERSE (mem_bytes_at a 32 m)` vfmBufferTheory.num_of_bytes_lt) >>
     simp[dimword_def]) >>
  `!m. mem_word_at a m = word_of_bytes_be (mem_bytes_at a 32 m)` by
    simp[mem_word_at_def, mem_bytes_at_def, word_of_bytes_be_def] >>
  asm_rewrite_tac[] >>
  simp[word_of_bytes_be_eq_num_of_bytes, dividesTheory.compute_divides,
       be_bytes_thm, TAKE_APPEND1, TAKE_LENGTH_ID_rwt, w2n_n2w_compute]
QED

(* Decreasing length words can only make more bytes dead. *)
Theorem mem_dead_bytes_lengths_decrease:
  (!sec off tv i. mem_dead_bytes sec off tv i ==>
    !sec'. (!a. w2n (mem_word_at a sec') <= w2n (mem_word_at a sec)) ==>
      mem_dead_bytes sec' off tv i) /\
  (!sec off tvs i. mem_dead_bytes_list sec off tvs i ==>
    !sec'. (!a. w2n (mem_word_at a sec') <= w2n (mem_word_at a sec)) ==>
      mem_dead_bytes_list sec' off tvs i) /\
  (!sec off fields i. mem_dead_bytes_fields sec off fields i ==>
    !sec'. (!a. w2n (mem_word_at a sec') <= w2n (mem_word_at a sec)) ==>
      mem_dead_bytes_fields sec' off fields i)
Proof
  ho_match_mp_tac mem_dead_bytes_ind >>
  simp[mem_dead_bytes_def] >>
  rpt conj_tac >> rpt gen_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `off` assume_tac) >> decide_tac)
  >- (first_x_assum (qspec_then `off` assume_tac) >> decide_tac)
  >- (qexists_tac `k` >> simp[] >> metis_tac[])
  >- (qexists_tac `k` >> simp[] >>
      qpat_assum `!a. w2n (mem_word_at a sec') <= _`
        (qspec_then `off` assume_tac) >>
      Cases_on `k < w2n (mem_word_at off sec')`
      >- (`k < w2n (mem_word_at off sec)` by decide_tac >>
          fs[] >> metis_tac[]) >>
      Cases_on `k < w2n (mem_word_at off sec)` >> fs[] >>
      drule (cj 1 mem_dead_bytes_range) >>
      simp[ADD1, LEFT_ADD_DISTRIB] >> decide_tac)
  >> metis_tac[]
QED

Theorem imm_section_dead_lengths_decrease:
  (!a. w2n (mem_word_at a sec') <= w2n (mem_word_at a sec)) /\
  imm_section_dead tops sec i ==>
  imm_section_dead tops sec' i
Proof
  simp[imm_section_dead_def] >>
  metis_tac[cj 1 mem_dead_bytes_lengths_decrease]
QED

Theorem imm_section_dead_mstore_zero:
  imm_section_dead tops (mem_bytes_at 0 lo s.vs_memory) i ==>
  imm_section_dead tops (mem_bytes_at 0 lo (mstore p 0w s).vs_memory) i
Proof
  strip_tac >> irule imm_section_dead_lengths_decrease >>
  goal_assum (drule_at Any) >> gen_tac >>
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

Theorem immutable_empty_store_ghost:
  ghost_inv_at D lo d ce cx es G tn s /\
  dead_lo_ok H D lo ce cx /\ ce.ce_is_ctor /\
  (contract_inv mods exps ctx ce cx /\
     module_body_inv mods ce.ce_module tops ce cx) /\
  expr_sim_inv_mods mods ce cx env es /\ stmt_state_rel H ctx func ce cx es s /\
  local_ptrs_reserved ce sa /\
  (!x sz. ce.ce_return_buf = SOME (PtrVar (Var x) sz) ==>
     not_fresh_at sa x) /\
  (!x sz. ce.ce_return_pc = SOME (PtrVar (Var x) sz) ==>
     not_fresh_at sa x) /\
  ee.scopes = es.scopes /\ off+32 <= lo /\
  q.vs_memory = (mstore off 0w s).vs_memory /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==>
     lookup_var x q = lookup_var x s /\ FLOOKUP Gf x = FLOOKUP G x /\
     op_taint tf (Var x) = op_taint tn (Var x)) /\
  tf.t_stor = tn.t_stor /\ tf.t_trans = tn.t_trans /\
  tf.t_mem SUBSET tn.t_mem ==>
  ghost_inv_at D lo d ce cx ee Gf tf q
Proof
  strip_tac >>
  drule_then strip_assume_tac stmt_state_rel_local_ptrs_alloca >>
  `bodyInvSplit$immutable_decl_sep_mods ce cx es.scopes
      s.vs_vars s.vs_allocas s.vs_alloca_next` by
    (rw[bodyInvSplitTheory.immutable_decl_sep_mods_def] >>
     `immutable_alloca_sep func (ce with ce_module := src) cx es s` by
       (irule stmt_state_rel_immutable_alloca_sep_source >>
        simp[] >> qexistsl [`H`,`ctx`] >> simp[]) >>
     fs[immutable_alloca_sep_def]) >>
  `dead_lo_ok_mods H D lo ce cx` by fs[dead_lo_ok_mods_def, dead_lo_ok_def] >>
  `!name b len. local_region ce es.scopes s name b len ==>
     mem_bytes_at b len q.vs_memory = mem_bytes_at b len s.vs_memory` by
    (rpt strip_tac >> Cases_on `len = 0` >- simp[mem_bytes_at_def] >>
     `0 < len` by decide_tac >>
     drule_all_then assume_tac body_full_local_region_lower_bound_mods >>
     simp[] >> irule mstore_mem_bytes_at_disjoint >> decide_tac) >>
  `q.vs_accounts = s.vs_accounts /\ q.vs_transient = s.vs_transient /\
   q.vs_call_ctx = s.vs_call_ctx /\ q.vs_allocas = s.vs_allocas /\
   q.vs_alloca_next = s.vs_alloca_next` by
    (qpat_assum `_ with <|vs_vars := _; vs_memory := _; vs_immutables := _;
        vs_prev_bb := _; vs_current_bb := _; vs_inst_idx := _|> = _` mp_tac >>
     simp[venom_state_component_equality]) >>
  qpat_assum `ghost_inv_at _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ghost_inv_at_def]) >>
  `stor_taint_ok_at D tf q` by
    (`!im. D.d_imm im = UNIV` by fs[dead_lo_ok_def] >>
     fs[stor_taint_ok_at_def]) >>
  (* Every header word in the linked prefix can only decrease. *)
  `!a. w2n (mem_word_at a (mem_bytes_at 0 lo q.vs_memory)) <=
       w2n (mem_word_at a (mem_bytes_at 0 lo s.vs_memory))` by
    (simp[] >> gen_tac >> irule mem_word_at_bytewise_mono >>
     simp[LIST_REL_EL_EQN] >> qx_gen_tac `j` >> strip_tac >>
     `!m. EL j (mem_bytes_at a 32 (mem_bytes_at 0 lo m)) =
       if a+j < lo then EL (a+j) (mem_bytes_at 0 lo m) else 0w` by
       metis_tac[EL_mem_bytes_at, LENGTH_mem_bytes_at] >>
     Cases_on `a+j < lo` >> asm_rewrite_tac[] >> simp[] >>
     `!m. EL (a+j) (mem_bytes_at 0 lo m) = EL 0 (mem_bytes_at (a+j) 1 m)` by
       simp[EL_mem_bytes_at] >>
     asm_rewrite_tac[] >>
     Cases_on `off <= a+j /\ a+j < off+32`
     >- (`a+j-off+1 <= 32` by decide_tac >>
         drule abi_encoder_zero_subwindow >>
         disch_then (qspecl_then [`s`, `off`] mp_tac) >>
         `off+(a+j-off) = a+j` by decide_tac >>
         `REPLICATE 1 (0w:byte) = [0w]` by EVAL_TAC >>
         simp[w2n_n2w]) >>
     `a+j+1 <= off \/ off+32 <= a+j` by decide_tac >>
     simp[mstore_mem_bytes_at_disjoint]) >>
  `!i. i < lo /\ i IN tf.t_mem ==>
       imm_section_dead_mods ce (mem_bytes_at 0 lo q.vs_memory) i` by
    (rpt strip_tac >>
     `i IN tn.t_mem` by metis_tac[SUBSET_DEF] >>
     `imm_section_dead_mods ce (mem_bytes_at 0 lo s.vs_memory) i` by
       (first_x_assum irule >> simp[]) >>
     drule_all_then (fn th =>
       qpat_assum `imm_section_dead_mods _ _ _`
         (strip_assume_tac o REWRITE_RULE [th]) >> REWRITE_TAC [th])
       imm_section_dead_mods_regions >>
     qexistsl [`src`,`id`,`off'`,`ty`,`tv`] >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     irule (cj 1 mem_dead_bytes_lengths_decrease) >>
     qexists `mem_bytes_at 0 lo s.vs_memory` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `allocas_from lo q` by (fs[allocas_from_def] >> first_assum ACCEPT_TAC) >>
  `lo <= q.vs_alloca_next` by simp[] >>
  irule ghost_inv_at_local_window_with_dead_prefix >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`G`,`es`,`func`,`s`,`sa`,`tn`] >>
  conj_tac >- (rpt strip_tac >> fs[]) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (rpt strip_tac >> fs[]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem immutable_empty_path_store_restore:
  contract_inv mods exps ctx ce cx /\
  stmt_state_rel H ctx func ce cx es s /\ expr_sim_inv_mods mods ce cx env es /\
  local_ptrs_reserved ce sa /\ ce.ce_is_ctor /\
  FLOOKUP env.bare_globals (owner,id) = SOME root_ty /\
  FLOOKUP ce.ce_module_vars (owner,id) = SOME (ImmutableLoc off) /\
  evaluate_type (get_tenv cx) root_ty = SOME itv /\
  ALOOKUP es.immutables cx.txn.target = SOME imms /\
  FLOOKUP (get_source_immutables owner imms) id = SOME (itv,iv) /\
  mem_path_offset itv path = SOME (k,ptv) /\
  assign_subscripts itv iv path (Replace (default_value ptv)) = INL new /\
  write_place cx (ImmutablePlace owner id []) new es = (INL (),ee) /\
  has_length_word ty /\ evaluate_type (get_tenv cx) ty = SOME ptv /\
  q.vs_memory = (mstore (off+k) 0w s).vs_memory /\
  (q with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory;
    vs_immutables := s.vs_immutables; vs_prev_bb := s.vs_prev_bb;
    vs_current_bb := s.vs_current_bb; vs_inst_idx := s.vs_inst_idx|>) = s /\
  (!x. not_fresh_at sa x ==> lookup_var x q = lookup_var x s) ==>
  stmt_state_rel H ctx func ce cx ee q
Proof
  strip_tac >>
  `?bytes. bodyInvSplit$immutable_region_mods mods owner id off bytes` by
    (drule_then (mp_tac o REWRITE_RULE [bodyInvSplitTheory.immutable_section_layout_mods_def])
       bodyInvSplitTheory.contract_inv_immutable_section_layout >> metis_tac[]) >>
  drule_all_then strip_assume_tac immutableRegionTypingPropsTheory.immutable_region_mods_type >>
  `ce.ce_module_var_type (owner,id) = SOME root_ty` by metis_tac[optionTheory.SOME_11] >>
  `?ts. ALOOKUP ce.ce_modules owner = SOME ts` by metis_tac[contract_inv_cenv_modules] >>
  `immutables_rel ce cx.txn.target owner ce.ce_is_ctor es s` by
    (drule_then (strip_assume_tac o REWRITE_RULE [state_rel_def]) stmt_state_rel_state_rel >>
     first_assum (drule_then ACCEPT_TAC)) >>
  `val_in_memory itv iv off s.vs_memory` by
    (qpat_assum `immutables_rel _ _ owner _ es s`
       (mp_tac o Q.SPECL [`id`,`itv`,`iv`,`off`] o BETA_RULE o
        REWRITE_RULE [immutables_rel_def, LET_THM]) >> simp[]) >>
  `state_well_typed es` by fs[expr_sim_inv_mods_def] >>
  drule_all state_well_typed_immutables_ALOOKUP >> strip_tac >>
  drule_all imms_well_typed_get_source_immutables >> strip_tac >>
  `mem_word_at (off+k) q.vs_memory = 0w` by simp[mstore_mem_word_at_same] >>
  drule_all immutable_assign_empty_representation >> strip_tac >>
  `value_has_type ptv (default_value ptv)` by
    metis_tac[default_value_well_typed,evaluate_type_well_formed_type_value] >>
  drule_all mem_path_offset_sound >> strip_tac >>
  `!b n. off <= b /\ b+n <= off+type_memory_size itv /\
      (b+n <= off+k \/ off+k+type_memory_size ptv <= b) ==>
      mem_bytes_at b n q.vs_memory = mem_bytes_at b n s.vs_memory` by
    (rpt strip_tac >> simp[] >> irule mstore_mem_bytes_at_disjoint >> decide_tac) >>
  drule_all_then strip_assume_tac immutable_path_result_typed >>
  `value_no_inf itv new` by metis_tac[valueInfMemoryTheory.evaluated_typed_memory_no_inf] >>
  drule_all immutable_value_bytes_rel_replace_path >> strip_tac >>
  `LENGTH s.vs_memory <= LENGTH q.vs_memory` by simp[LENGTH_mstore_eq] >>
  `!a n. regions_disjoint a n off (type_memory_size itv) ==>
      mem_bytes_at a n q.vs_memory = mem_bytes_at a n s.vs_memory` by
    (rpt strip_tac >> simp[] >> irule mstore_mem_bytes_at_disjoint >>
     fs[regions_disjoint_def] >> decide_tac) >>
  irule immutableRootLinkedPostTheory.immutable_root_linked_state >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl [`env`,`es`,`exps`,`id`,`mods`,`off`,`owner`,`s`,`sa`,`itv`,`root_ty`,`new`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED
