Theory exprSimPopStorage
Ancestors
  exprSimDefs exprSimProps loweringPosts
  exprSimPop exprSimLen accountsRelProps
  vyperInterpreter vyperState vyperValueOperation finite_map
  vyperTypeAssignContext vyperPlaceResultTyping vyperTypeEnv vyperTypeInvariants
  vyperStorageBackend vyperStorage
  exprLowering compileEnv loweringStateRelDefs vyperAST emitHelper
  exprSimHyps exprSimHypsDefs exprSimAttributeFields exprSimFieldLayout vfmState
  exprLoweringProps venomState vyperLookupStorage list
  emitHelperProps venomExecSemantics venomInst exprSimVVFrame
  gasOutcome gasSummary fragExec fragGasMode fragGasPath fragGasSeq fragGasSeqAbort
  exprSimTopLevelProps vyperFiniteStoragePreservation

Theorem pop_storage_positive_source:
  len = w2n (lookup_storage slot (get_storage cx es tr)) /\ 0 < len /\
  ~cx.txn.is_static ==>
  pop_place cx (StoragePlace tr slot (ArrayTV tv (Dynamic cap))) es =
    (INL (PlaceR (StoragePlace tr
       (slot + n2w (1 + (len - 1) * type_slot_size tv)) tv)),
     set_storage cx es tr
       (apply_writes slot [(0,n2w (len - 1))] (get_storage cx es tr)))
Proof
  strip_tac >>
  simp[pop_place_def, get_storage_backend_eq, bind_def, ignore_bind_def,
       check_def, assert_def, return_def, raise_def, write_storage_slot_eq,
       encode_value_def, encode_base_to_slot_def, integer_wordTheory.i2w_def]
QED

Theorem pop_storage_element_size:
  expr_sim_inv cenv cx env es /\
  evaluate_type (get_tenv cx) et = SOME tv ==>
  elem_size_in_location cenv (if tr then LocTransient else LocStorage) et =
    type_slot_size tv
Proof
  strip_tac >> drule_all expr_sim_inv_memory_size >> strip_tac >>
  Cases_on `tr` >>
  simp[elem_size_in_location_def, is_slot_addressed_def,
       slot_count_of_memory_size]
QED

(* Shortening the header preserves deadness if the element area is unchanged. *)
Theorem dead_bytes_dynarray_shorten:
  !st st' bs n tv.
  w2n (lookup_storage (n2w bs) st') <=
    w2n (lookup_storage (n2w bs) st) /\
  (!i. bs + 1 <= i /\ i < bs + 1 + n * type_slot_size tv ==>
       lookup_storage (n2w i) st' = lookup_storage (n2w i) st) ==>
  !j b. dead_bytes st bs (ArrayTV tv (Dynamic n)) j b ==>
        dead_bytes st' bs (ArrayTV tv (Dynamic n)) j b
Proof
  rpt gen_tac >> strip_tac >> simp[dead_bytes_def] >> rpt strip_tac >>
  qexists_tac `i` >> simp[] >>
  `dead_bytes st' (bs + 1 + i * type_slot_size tv) tv j b <=>
   dead_bytes st (bs + 1 + i * type_slot_size tv) tv j b` suffices_by simp[] >>
  irule (cj 1 dead_bytes_frame) >> rpt strip_tac >>
  first_x_assum irule >>
  `i * type_slot_size tv + type_slot_size tv <= n * type_slot_size tv` by
    (qpat_x_assum `i < n` (strip_assume_tac o MATCH_MP arithmeticTheory.LESS_ADD_1) >>
     simp[arithmeticTheory.RIGHT_ADD_DISTRIB, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  decide_tac
QED

Theorem dead_bytes_pop_header:
  !st (slot:bytes32) tv n.
  w2n slot + type_slot_size (ArrayTV tv (Dynamic n)) <= dimword (:256) ==>
  !j b. dead_bytes st (w2n slot) (ArrayTV tv (Dynamic n)) j b ==>
    dead_bytes
      (update_storage slot (n2w (w2n (lookup_storage slot st) - 1)) st)
      (w2n slot) (ArrayTV tv (Dynamic n)) j b
Proof
  rpt gen_tac >> strip_tac >> match_mp_tac dead_bytes_dynarray_shorten >>
  conj_tac
  >- (`w2n (lookup_storage slot st) - 1 < dimword (:256)` by
        (qspec_then `lookup_storage slot st` mp_tac wordsTheory.w2n_lt >> decide_tac) >>
      gvs[lookup_storage_def, update_storage_def, combinTheory.APPLY_UPDATE_THM,
          wordsTheory.w2n_n2w]) >>
  rpt strip_tac >>
  `i < dimword (:256) /\ i <> w2n slot` by
    gvs[vyperValueTheory.type_slot_size_def] >>
  `(n2w i:bytes32) <> slot` by
    (strip_tac >>
     `w2n (n2w i:bytes32) = w2n slot` by simp[] >>
     gvs[wordsTheory.w2n_n2w]) >>
  simp[lookup_storage_def, update_storage_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem storage_range_agree_dyn_last:
  storage_range_agree st st' w (ArrayTV tv (Dynamic n)) /\
  len = w2n (lookup_storage w st) /\ 0 < len /\ len <= n ==>
  storage_range_agree st st' (w + n2w (1 + (len - 1) * type_slot_size tv)) tv
Proof
  strip_tac >> Cases_on `type_slot_size tv = 0`
  >- (simp[storage_range_agree_def] >>
      metis_tac[wordsTheory.w2n_lt, arithmeticTheory.LESS_IMP_LESS_OR_EQ,
                arithmeticTheory.LESS_EQ_LESS_TRANS, prim_recTheory.LESS_REFL]) >>
  `(len - 1) * type_slot_size tv + type_slot_size tv <= n * type_slot_size tv` by
    (`len - 1 < n` by decide_tac >>
     pop_assum (strip_assume_tac o MATCH_MP arithmeticTheory.LESS_ADD_1) >>
     qpat_x_assum `n = _` SUBST1_TAC >>
     pure_rewrite_tac[arithmeticTheory.RIGHT_ADD_DISTRIB, arithmeticTheory.MULT_CLAUSES] >>
     decide_tac) >>
  fs[storage_range_agree_def, vyperValueTheory.type_slot_size_def] >>
  `w2n w + (1 + (len - 1) * type_slot_size tv) < dimword (:256)` by decide_tac >>
  `w2n (w + n2w (1 + (len - 1) * type_slot_size tv)) =
   w2n w + (1 + (len - 1) * type_slot_size tv)` by
    (Cases_on `w` >> gvs[wordsTheory.word_add_n2w]) >>
  `w2n (w + n2w (type_slot_size tv * (w2n (lookup_storage w st) - 1) + 1)) =
   w2n w + (1 + (len - 1) * type_slot_size tv)` by
    (qpat_x_assum `len = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     qpat_x_assum `w2n (w + _) = _` mp_tac >>
     simp_tac bool_ss [arithmeticTheory.ADD_COMM, arithmeticTheory.MULT_COMM]) >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  conj_tac >- decide_tac >>
  rpt strip_tac >> qpat_x_assum `!k b. _` irule >>
  reverse conj_tac >- decide_tac >> strip_tac >>
  qpat_x_assum `~dead_bytes _ _ _ _ _` mp_tac >>
  qpat_x_assum `len = _` (fn th => pure_rewrite_tac[GSYM th]) >>
  simp_tac bool_ss [arithmeticTheory.ADD_ASSOC] >>
  irule dyn_array_elem_dead >>
  simp[arithmeticTheory.MULT_COMM] >>
  qexists_tac `n` >> simp[] >> decide_tac
QED

Theorem storage_range_agree_frame:
  storage_range_agree st st' w tv /\
  (!i. w2n w <= i /\ i < w2n w + type_slot_size tv ==>
       lookup_storage (n2w i) su = lookup_storage (n2w i) st /\
       lookup_storage (n2w i) su' = lookup_storage (n2w i) st') ==>
  storage_range_agree su su' w tv
Proof
  strip_tac >> fs[storage_range_agree_def] >> rpt strip_tac >>
  `dead_bytes su (w2n w) tv (w2n k) b <=>
   dead_bytes st (w2n w) tv (w2n k) b` by
    (irule (cj 1 dead_bytes_frame) >> simp[]) >>
  `lookup_storage k su = lookup_storage k st /\
   lookup_storage k su' = lookup_storage k st'` by
    (first_x_assum (qspec_then `w2n k` mp_tac) >> simp[]) >>
  gvs[]
QED

(* A header write cannot affect a non-wrapping element interval above it. *)
Theorem storage_pop_element_frame:
  storage_range_agree st st' elem tv /\
  (type_slot_size tv = 0 \/ w2n header < w2n elem) ==>
  storage_range_agree
    (apply_writes header [(0,v)] st)
    (apply_writes header [(0,v')] st') elem tv
Proof
  strip_tac >> irule storage_range_agree_frame >>
  qexistsl_tac [`st`, `st'`] >> simp[] >> rpt strip_tac >>
  `n2w i <> header` by
    (strip_tac >>
     `i < dimword(:256)` by
       (fs[storage_range_agree_def] >> decide_tac) >>
     `w2n (n2w i : bytes32) = i` by simp[] >>
     `w2n header = i` by metis_tac[] >> decide_tac) >>
  simp[apply_writes_def, lookup_storage_def, update_storage_def,
       combinTheory.APPLY_UPDATE_THM]
QED

Theorem pop_element_slots_frame:
  slots_in_range st (w2n elem) tv /\
  w2n elem + type_slot_size tv <= dimword(:256) /\
  (type_slot_size tv = 0 \/ w2n header < w2n elem) ==>
  slots_in_range (apply_writes header [(0,v)] st) (w2n elem) tv
Proof
  strip_tac >>
  `slots_in_range (apply_writes header [(0,v)] st) (w2n elem) tv =
   slots_in_range st (w2n elem) tv` suffices_by simp[] >>
  irule (cj 1 slots_in_range_read_agree) >> rpt strip_tac >>
  `w2n elem + i < dimword(:256)` by decide_tac >>
  `n2w (w2n elem + i) <> header` by
    (strip_tac >>
     `w2n (n2w (w2n elem + i) : bytes32) = w2n elem + i` by simp[] >>
     `w2n header = w2n elem + i` by metis_tac[] >> decide_tac) >>
  fs[read_slot_def, apply_writes_def, lookup_storage_def,
       update_storage_def, combinTheory.APPLY_UPDATE_THM, arithmeticTheory.ADD_COMM]
QED

Theorem pop_storage_holds:
  evaluate_type (get_tenv cx) ann = SOME tv /\
  well_formed_type_value tv /\
  slots_in_range (get_storage cx es tr) (w2n elem) tv /\
  storage_range_agree (get_storage cx es tr)
    (if tr then contract_transient s else contract_storage s) elem tv ==>
  storage_holds cx tr ann (PlaceR (StoragePlace tr elem tv)) elem es s
Proof
  strip_tac >> drule_all decode_value_from_slots_in_range >> strip_tac >>
  simp[loweringPostsTheory.storage_holds_def, read_storage_slot_eq, read_result_def,
       read_place_def]
QED

Theorem storage_pop_step_load[local]:
  step_inst_base (mk_inst id (if tr then TLOAD else SLOAD) [Lit slot] [out]) s =
    OK (update_var out (if tr then tload slot s else sload slot s) s)
Proof
  Cases_on `tr` >>
  simp[step_inst_base_opcode_eqs, exec_read1_def, mk_inst_def, eval_operand_def]
QED

Theorem storage_pop_step_store[local]:
  IS_SOME (lookup_var x s) /\ ~s.vs_call_ctx.cc_static ==>
  step_inst_base (mk_inst id (if tr then TSTORE else SSTORE) [Lit slot; Var x] []) s =
    OK (if tr then tstore slot (THE (lookup_var x s)) s
        else sstore slot (THE (lookup_var x s)) s)
Proof
  Cases_on `tr` >> Cases_on `lookup_var x s` >>
  simp[step_inst_base_opcode_eqs, exec_write2_def, mk_inst_def, eval_operand_def]
QED

Theorem storage_pop_step_add_literals[local]:
  step_inst_base (mk_inst id ADD [Lit a; Lit b] [out]) s =
    OK (update_var out (a+b) s)
Proof
  irule step_ADD >> simp[eval_operand_def]
QED

Theorem storage_pop_vars[local]:
  (sstore a v s).vs_vars = s.vs_vars /\
  (tstore a v s).vs_vars = s.vs_vars /\
  sstore a v (s with vs_vars := X) = sstore a v s with vs_vars := X /\
  tstore a v (s with vs_vars := X) = tstore a v s with vs_vars := X
Proof
  simp[sstore_def, tstore_def]
QED

val storage_pop_run_simps =
  [run_inst_seq_def, storage_pop_step_load, storage_pop_step_store,
   storage_pop_step_add_literals, pop_step_ISZERO, pop_step_ASSERT,
   pop_step_SUB_lit, pop_step_MUL_lit, pop_step_ADD_var, storage_pop_vars, lookup_var_def, update_var_def,
   FLOOKUP_UPDATE, bool_to_word_def];

Theorem pop_array_length_bound:
  slots_in_range st (w2n w) (ArrayTV tv (Dynamic n)) ==>
  w2n (lookup_storage w st) <= n
Proof
  simp[Once slots_in_range_def, read_slot_def]
QED

Theorem pop_array_last_slots:
  slots_in_range st (w2n w) (ArrayTV tv (Dynamic n)) /\
  len = w2n (lookup_storage w st) /\ 0 < len ==>
  slots_in_range st
    (w2n (w + n2w (1 + (len - 1) * type_slot_size tv))) tv
Proof
  strip_tac >>
  `len <= n` by metis_tac[pop_array_length_bound] >>
  `dyn_slots_in_range st (w2n w + 1) tv n` by
    gvs[Once slots_in_range_def, read_slot_def] >>
  `len - 1 < n` by decide_tac >>
  drule_all vyperStorageWritePreservationTheory.dyn_slots_in_range_index >>
  strip_tac >>
  `slots_in_range st
      (w2n (w + n2w (1 + (len - 1) * type_slot_size tv))) tv =
    slots_in_range st (w2n w + 1 + (len - 1) * type_slot_size tv) tv` by
    (irule (cj 1 slots_in_range_offset_cong) >>
     Cases_on `w` >> simp[wordsTheory.word_add_n2w,
                          arithmeticTheory.MOD_PLUS]) >>
  simp[]
QED


Theorem pop_array_last_bounds:
  0 < len /\ len <= n /\
  w2n (w:bytes32) + type_slot_size (ArrayTV tv (Dynamic n)) <= dimword(:256) ==>
  w2n (w + n2w (1 + (len - 1) * type_slot_size tv)) + type_slot_size tv <=
    dimword(:256) /\
  (type_slot_size tv = 0 \/
   w2n w < w2n (w + n2w (1 + (len - 1) * type_slot_size tv)))
Proof
  strip_tac >> Cases_on `type_slot_size tv = 0`
  >- (simp[] >> metis_tac[wordsTheory.w2n_lt, arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  `(len - 1) * type_slot_size tv + type_slot_size tv <= n * type_slot_size tv` by
    (`len - 1 < n` by decide_tac >>
     pop_assum (strip_assume_tac o MATCH_MP arithmeticTheory.LESS_ADD_1) >>
     qpat_x_assum `n = _` SUBST1_TAC >>
     pure_rewrite_tac[arithmeticTheory.RIGHT_ADD_DISTRIB, arithmeticTheory.MULT_CLAUSES] >>
     decide_tac) >>
  fs[vyperValueTheory.type_slot_size_def] >>
  `w2n w + (1 + (len - 1) * type_slot_size tv) < dimword(:256)` by decide_tac >>
  `w2n (w + n2w (type_slot_size tv * (len - 1) + 1)) =
   w2n w + (type_slot_size tv * (len - 1) + 1)` by
    (Cases_on `w` >> gvs[wordsTheory.word_add_n2w]) >>
  PURE_ASM_REWRITE_TAC [] >> decide_tac
QED

Theorem pop_storage_gas_obs:
  get_storage cx (es with gas_obs := g) tr = get_storage cx es tr /\
  set_storage cx (es with gas_obs := g) tr X =
    set_storage cx es tr X with gas_obs := g
Proof
  Cases_on `tr` >> simp[get_storage_def, set_storage_def]
QED

Theorem pop_storage_holds_gas_obs:
  storage_holds cx tr t (PlaceR (StoragePlace tr' sl tvv)) w es s ==>
  storage_holds cx tr t (PlaceR (StoragePlace tr' sl tvv)) w
    (es with gas_obs := g) s
Proof
  rw[loweringPostsTheory.storage_holds_def, read_result_def, read_place_def] >>
  qexistsl_tac [`tvt`, `v`] >> simp[len_rss_obs, pop_storage_gas_obs]
QED

