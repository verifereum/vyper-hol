Theory ctorDeployMemoryRunPtrPrefixEntryRegisterOrigins
Ancestors
  loweringStateRelDefs
 ctorDeployMemoryRunPtrPrefixEntryRegisterSizes ctorRegisterArgs
 abiEncoderRegisteredEffect abiEncoderProps venomMemDefs ptrDiscipline pred_set
 compileVyper moduleLowering compileEnv abiDecoderLoop abiDecoderMembers abiDecoderCounters
 emitHelperProps loweringHalt list rich_list arithmetic finite_map
  ctorDeployMemoryRunPtrPrefixRegisterList fragGasPathMem bodyPtrDefs
  fragGasOriginPtr fragGasOriginPtrLoop
  ctorDeployMemoryRunPtrPrefixEntryRegisterAddress
  ctorDeployMemoryRunPtrPrefixEntryRegisterAlloc ctorDeployLoweringEntryRegisterRun
  ctorDeployLoweringEntryRegisterSizes ctorDeployMemoryRunMemEntryShiftedFrame
  abiDecoderTypedContract ctorAbiActualFrame
  ctorDeployMemoryRunMemEntryCheckedStep ctorDeployMemoryRunMemEntryRegistration
  abiDecoderAppend abiDecoderCode abiDecoderContract abiDecoderCoherence exprLowering exprLoweringProps
  emitHelper context words venomState allocaFrontierRoom allocaFrontierBound
  fragExec localPtrsProps entryArgPtrs ptrSafeRun
  ctorDeployMemoryRunPtrPrefixRegisterOne ctorAbiActualSites



(* Retain the lower frontier of every freshly registered argument slot.
   All other outputs are the literal-size paired registration interface. *)
val RegisterSuffixOriginsMode = ``\checked.
  !rest ce0 vars env fargs avs atys encoded scope i st ce st' ctx func site initial G tn D lo PG k.
    rest = DROP i fargs /\ i <= LENGTH fargs /\
    ALL_DISTINCT (MAP FST rest) /\ LENGTH avs = LENGTH fargs /\
    atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
    encoded = enc (Tuple atys) (ListV avs) /\
    LENGTH encoded < dimword (:256) /\
    mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
    EVERY (\a. ?off. FLOOKUP vars (FST a) =
      SOME (MemLoc off (type_memory_bytes ce0 (SND a)))) rest /\
    EVERY (\a. type_memory_bytes ce0 (SND a) < dimword (:256)) rest /\
    (!j. j < LENGTH fargs ==>
      ?entry. lookup_scopes (FST (EL j fargs)) [scope] = SOME entry /\
        val_wf entry.type entry.value /\
        type_memory_size entry.type <= type_memory_bytes ce0 (SND (EL j fargs)) /\
        abi_decoder_coherent ce0 env ce0.ce_struct_fields
          (SND (EL j fargs)) entry.type /\
        abi_decoder_metadata ce0 env (SND (EL j fargs)) entry.type
          (type_to_abi_dec_info ce0.ce_struct_fields ce0 (SND (EL j fargs)))
          (EL j avs) entry.value) /\
    compile_register_constructor_args (ce0 with ce_vars := vars)
      (build_positional_args ce0 rest)
      (SUM (MAP abi_member_head_size (TAKE i atys))) 0 st = (ce,st') /\
    local_ptrs_rel func (ce0 with ce_vars := vars) [scope] initial /\ fresh_vars_wrt st initial /\
    fn_has_code st st' func /\ fn_inst_ids_distinct func /\
    (st.cs_blocks = st'.cs_blocks \/
      !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
        phi_prefix_length bb.bb_instructions = 0) /\
    alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
    k + unit_alloca_budget ctx < dimword (:256) /\
    (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
    ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
    initial.vs_inst_idx = LENGTH st.cs_current_insts /\
    allocas_from lo initial /\ lo <= initial.vs_alloca_next /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp initial /\
      initial.vs_alloca_next + pending_alloca_size func initial <= w2n initial.vs_initial_fmp) /\
    (!inst b sz n. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
      inst.inst_operands = [Lit n] /\
      FLOOKUP initial.vs_allocas inst.inst_id = SOME (b,sz) ==> sz = w2n n) /\
    (checked ==> LENGTH encoded <= LENGTH initial.vs_data_section /\
      alloca_history func initial) ==>
    ?actual H qt.
      (!inst b sz n. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
        inst.inst_operands = [Lit n] /\
        FLOOKUP actual.vs_allocas inst.inst_id = SOME (b,sz) ==> sz = w2n n) /\
      local_ptrs_rel func ce [scope] actual /\
      abi_encoder_registered_effect (frag_ids st st') [] initial actual /\
      alloca_inv actual /\ alloca_frontier_inv_from k ctx func site actual /\
      fresh_vars_wrt st' actual /\
      (!aid. st'.cs_next_id <= aid ==> FLOOKUP actual.vs_allocas aid = NONE) /\
      actual.vs_data_section = initial.vs_data_section /\
      actual.vs_call_ctx = initial.vs_call_ctx /\ actual.vs_labels = initial.vs_labels /\
      (!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==>
        lookup_var x actual = SOME w) /\
      ~actual.vs_halted /\ actual.vs_current_bb = st'.cs_current_bb /\
      actual.vs_inst_idx = LENGTH st'.cs_current_insts /\
      abi_decode_sim ctx func initial actual /\
      allocas_from lo actual /\ lo <= actual.vs_alloca_next /\
      (ctx_has_dalloca ctx ==> allocas_below_fmp actual /\
        actual.vs_alloca_next + pending_alloca_size func actual <= w2n actual.vs_initial_fmp) /\
      initial.vs_alloca_next <= actual.vs_alloca_next /\
      actual.vs_code = initial.vs_code /\ actual.vs_outcomes = initial.vs_outcomes /\
      actual.vs_tx_ctx = initial.vs_tx_ctx /\ actual.vs_block_ctx = initial.vs_block_ctx /\
      actual.vs_gas_readings = initial.vs_gas_readings /\
      actual.vs_fmp = initial.vs_fmp /\
      (!a. a < lo ==> read_byte a actual.vs_memory = read_byte a initial.vs_memory) /\
      qt.t_mem SUBSET (tn.t_mem UNION
        {j | initial.vs_alloca_next <= j /\ j < actual.vs_alloca_next}) /\
      (!j. j < initial.vs_alloca_next /\ j IN qt.t_mem ==> j IN tn.t_mem) /\
      (!C. (!j. j IN C ==> j < initial.vs_alloca_next) /\ DISJOINT C tn.t_mem ==>
        DISJOINT C qt.t_mem) /\
      qt.t_stor = tn.t_stor /\ qt.t_trans = tn.t_trans /\ qt.t_imm = tn.t_imm /\
      (!x. not_fresh_at st x ==> FLOOKUP H x = FLOOKUP G x /\
        op_taint qt (Var x) = op_taint tn (Var x)) /\
      ((!fuel. ptr_safe_run F D lo fuel ctx func PG H qt actual) ==>
        !fuel. ptr_safe_run F D lo fuel ctx func PG G tn initial) /\
      (!j. i <= j /\ j < LENGTH fargs ==>
        ?entry d B.
          lo <= d /\
          lookup_scopes (FST (EL j fargs)) [scope] = SOME entry /\
          local_region ce [scope] actual (FST (EL j fargs)) d
            (type_memory_bytes ce0 (SND (EL j fargs))) /\
          (?p. FLOOKUP ce.ce_vars (FST (EL j fargs)) =
             SOME (PtrVar (Var p) (type_memory_bytes ce0 (SND (EL j fargs)))) /\
             not_fresh_at st' p /\
             ptr_covers H qt p actual (type_memory_bytes ce0 (SND (EL j fargs)))) /\
          FINITE B /\ B SUBSET range_bytes [(d,type_memory_bytes ce0 (SND (EL j fargs)))] /\
          DISJOINT B qt.t_mem /\ (!a. a IN B ==> a < actual.vs_alloca_next) /\
          (!mem. (!a. a IN B ==> mem_bytes_at a 1 mem = mem_bytes_at a 1 actual.vs_memory) ==>
            val_in_memory entry.type entry.value d mem)) /\
      ((!name p sz. FLOOKUP vars name = SOME (PtrVar (Var p) sz) ==>
          not_fresh_at st p /\ ptr_covers G tn p initial sz) ==>
       !name p sz. FLOOKUP ce.ce_vars name = SOME (PtrVar (Var p) sz) ==>
          not_fresh_at st' p /\ ptr_covers H qt p actual sz) /\
      (checked ==> !D explicit. gas_origin_ptr_path F (D, lo, explicit, ctx, func, PG) (initial, G, tn) [] (OK actual, H, qt)) /\
      (checked ==> gas_path_mem ctx func initial 0 (OK actual) /\ alloca_history func actual)``;

Theorem prefix_entry_register_suffix_origins_coverage_mode:
  !checked. (^RegisterSuffixOriginsMode) checked
Proof
  gen_tac >> BETA_TAC >> Induct
  >- (rpt gen_tac >> strip_tac >>
      gvs[build_positional_args_def, compile_register_constructor_args_def, comp_return_def] >>
      qexistsl [`initial`,`G`,`tn`] >>
      (conj_tac >- first_assum ACCEPT_TAC) >>
      simp[abi_encoder_registered_effect_refl, abi_decode_sim_refl,
           gas_path_mem_rules, gas_origin_ptr_path_rules] >>
      `i = LENGTH fargs` by (fs[DROP_EQ_NIL] >> decide_tac) >> simp[] >> metis_tac[]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "cons"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[cons]:
  PairCases_on `h` >>
  `i < LENGTH fargs` by
    (`LENGTH ((h0,h1)::rest) = LENGTH (DROP i fargs)` by
       (qpat_assum `_::rest = DROP i fargs` (fn th => rewrite_tac[th])) >>
     qpat_x_assum `LENGTH (_::rest) = LENGTH (DROP i fargs)` mp_tac >>
     pure_rewrite_tac [LENGTH, LENGTH_DROP] >> decide_tac) >>
  `EL i fargs = (h0,h1) /\ rest = DROP (SUC i) fargs` by
    (qspecl_then [`fargs`,`i`] mp_tac DROP_EL_CONS >>
     (impl_tac >- simp[]) >> pure_rewrite_tac[GSYM ADD1] >>
     disch_then (fn th => qpat_assum `_::rest = DROP i fargs`
       (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
  qpat_assum `!j. j < LENGTH fargs ==> _` (qspec_then `i` mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `entry` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!ce0 vars env fargs avs atys encoded scope i st ce st' ctx func site initial G tn D lo PG k. _`
    (mk_asm "suffix_ih") >>
  qpat_x_assum `EVERY (\a. ?off. _) (_::rest)` mp_tac >>
  simp_tac pure_ss [EVERY_DEF, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  qpat_x_assum `EVERY _ (_::rest)` mp_tac >>
  simp_tac pure_ss [EVERY_DEF, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  `FLOOKUP (ce0 with ce_vars := vars).ce_vars h0 =
     SOME (MemLoc off (type_memory_bytes (ce0 with ce_vars := vars) h1))` by simp[] >>
  drule ctor_register_cons >>
  disch_then (fn th => qpat_x_assum `compile_register_constructor_args _ _ _ _ st = _`
    (mp_tac o PURE_REWRITE_RULE [SRULE[] th])) >>
  Cases_on `compile_register_abi_arg (ce0 with ce_vars := vars) h0 (is_word_type h1)
    (is_abi_dynamic ce0.ce_struct_fields h1)
    (type_to_abi_dec_info ce0.ce_struct_fields ce0 h1)
    (type_memory_bytes ce0 h1) (SUM (MAP abi_member_head_size (TAKE i atys)))
    DLOAD (Lit 0w) 0 st` >>
  rename1 `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = (next,sd)` >>
  simp[IgnAsm `atys = _`, IgnAsm `rest = _`, comp_bind_def] >>
  strip_tac >>
  `compile_register_constructor_args (ce0 with ce_vars := vars)
    [build_positional_arg ce0 (h0,h1)]
    (SUM (MAP abi_member_head_size (TAKE i atys))) 0 st = (next,sd)` by
    (simp[Once compile_register_constructor_args_def, build_positional_arg_def,
         var_location_memory_size_def, comp_bind_def, comp_return_def,
         IgnAsm `atys = _`] >>
     simp[compile_register_constructor_args_def, comp_return_def]) >>
  drule_all ctor_registration_singleton_cut >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `lookup_scopes h0 [scope] = SOME entry /\
   type_memory_size entry.type <= type_memory_bytes (ce0 with ce_vars := vars) h1 /\
   abi_decoder_coherent (ce0 with ce_vars := vars) env
     (ce0 with ce_vars := vars).ce_struct_fields h1 entry.type /\
   abi_decoder_metadata (ce0 with ce_vars := vars) env h1 entry.type
     (type_to_abi_dec_info (ce0 with ce_vars := vars).ce_struct_fields
       (ce0 with ce_vars := vars) h1) (EL i avs) entry.value` by
    (qpat_assum `EL i fargs = _` (fn th => fs[th])) >>
  `compile_register_abi_arg (ce0 with ce_vars := vars) h0 (is_word_type h1)
    (is_abi_dynamic (ce0 with ce_vars := vars).ce_struct_fields h1)
    (type_to_abi_dec_info (ce0 with ce_vars := vars).ce_struct_fields
       (ce0 with ce_vars := vars) h1)
    (type_memory_bytes (ce0 with ce_vars := vars) h1)
    (SUM (MAP abi_member_head_size (TAKE i atys))) DLOAD (Lit 0w) 0 st = (next,sd)` by
    simp[IgnAsm `atys = _`] >>
  drule (SRULE [] (Q.INST [`data_size` |-> `0`]
    ctor_arg_registration_phases)) >>
  disch_then (qx_choosel_then [`head`,`first`,`src`,`before_alloc`,`buf`,`sa`]
    (map_every assume_tac o CONJUNCTS)) >>
  drule_all ctor_arg_address_code >> strip_tac >>
  `cs_extends before_alloc sa` by
    (irule compile_alloc_buffer_extends >> goal_assum (drule_at Any)) >>
  `sa.cs_blocks = before_alloc.cs_blocks` by
    gvs[compile_alloc_buffer_def, emit_op_def, comp_bind_def,
        comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def, emit_def] >>
  `cs_extends sa sd` by
    (irule cs_extends_abi_decode >> goal_assum (drule_at Any)) >>
  `cs_extends before_alloc sd` by
    (irule cs_extends_trans >> qexists_tac `sa` >> simp[]) >>
  drule_all (Q.SPECL [`st`,`before_alloc`,`sd`,`func`] fn_has_code_split) >>
  strip_tac >>
  drule_all (Q.SPECL [`before_alloc`,`sa`,`sd`,`func`] fn_has_code_split) >>
  strip_tac >>
  `sa.cs_blocks = sd.cs_blocks \/
   !bb. lookup_block sd.cs_current_bb func.fn_blocks = SOME bb ==>
      phi_prefix_length bb.bb_instructions = 0` by
    (qpat_assum `sa.cs_blocks = before_alloc.cs_blocks` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `st.cs_blocks = before_alloc.cs_blocks` (fn th => pure_rewrite_tac[GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `abi_decode_source_opcode DLOAD` by simp[abi_decode_source_opcode_def] >>
  `sa.cs_next_id <= sd.cs_next_id` by
    (drule abi_decoder_to_buf_code >> simp[abi_decoder_code_def]) >>
  `sa.cs_next_var <= sd.cs_next_var` by
    (irule abi_decoder_variable_counter >> goal_assum (drule_at Any)) >>
  drule compile_alloc_buffer_parts >> strip_tac >>
  `LENGTH atys = LENGTH fargs /\ EL i atys = vyper_to_abi_type env h1` by
    simp[vyper_to_abi_types_MAP, MAP_COMPOSE, EL_MAP] >>
  suspend "address"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[address]:
  markerLib.RESUME_TAC >>
  qabbrev_tac `head_off = SUM (MAP abi_member_head_size (TAKE i atys))` >>
  `is_abi_dynamic (ce0 with ce_vars := vars).ce_struct_fields h1 =
     is_abi_dynamic ce0.ce_struct_fields h1` by simp[] >>
  qpat_x_assum `if _ then (?offset second. _) else _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qabbrev_tac `dynamic = (is_abi_dynamic ce0.ce_struct_fields h1 /\ ~is_word_type h1)` >>
  `checked ==> alloca_history func initial` by (strip_tac >> fs[]) >>
  `checked ==> dynamic ==> head_off < dimword (:256) /\
    head_off + 32 <= LENGTH initial.vs_data_section` by
    (rpt strip_tac >>
     qpat_assum `checked ==> LENGTH encoded <= _ /\ _` drule >> strip_tac >>
     `is_dynamic (EL i atys)` by
       (drule abi_decoder_coherent_header >>
        simp[abi_decoder_header_def, Abbr `dynamic`]) >>
     `head_off + 32 <= LENGTH initial.vs_data_section /\ head_off < dimword (:256)`
       suffices_by simp[] >>
     irule ctor_checked_arg_dynamic_head_section >>
     qexistsl [`atys`,`avs`,`i`] >>
     qpat_assum `encoded = _` (fn th => pure_rewrite_tac[GSYM th]) >>
     asm_simp_tac bool_ss [Abbr `head_off`]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp initial` by
    (strip_tac >> qpat_assum `ctx_has_dalloca ctx ==> _ /\ _` drule >> simp[]) >>
  `?prepared PG' pt.
    eval_operand src prepared = SOME
      (if dynamic then abi_decode_load DLOAD (n2w head_off : bytes32) initial
       else n2w head_off) /\
    op_taint pt src = {} /\ fresh_vars_wrt before_alloc prepared /\
    prepared.vs_memory = initial.vs_memory /\ prepared.vs_allocas = initial.vs_allocas /\
    prepared.vs_fmp = initial.vs_fmp /\ prepared.vs_initial_fmp = initial.vs_initial_fmp /\
    prepared.vs_alloca_next = initial.vs_alloca_next /\
    prepared.vs_data_section = initial.vs_data_section /\
    prepared.vs_call_ctx = initial.vs_call_ctx /\ prepared.vs_labels = initial.vs_labels /\
    abi_encoder_registered_effect {} [] initial prepared /\
    (!x v. not_fresh_at st x /\ lookup_var x initial = SOME v ==>
      lookup_var x prepared = SOME v) /\
    (!x. not_fresh_at st x ==> FLOOKUP PG' x = FLOOKUP G x /\
      op_taint pt (Var x) = op_taint tn (Var x)) /\
    pt.t_mem = tn.t_mem /\ pt.t_stor = tn.t_stor /\ pt.t_trans = tn.t_trans /\ pt.t_imm = tn.t_imm /\
    ~prepared.vs_halted /\ prepared.vs_current_bb = before_alloc.cs_current_bb /\
    prepared.vs_inst_idx = LENGTH before_alloc.cs_current_insts /\
    abi_decode_sim ctx func initial prepared /\
    prepared.vs_code = initial.vs_code /\ prepared.vs_outcomes = initial.vs_outcomes /\
    prepared.vs_tx_ctx = initial.vs_tx_ctx /\ prepared.vs_block_ctx = initial.vs_block_ctx /\
    prepared.vs_gas_readings = initial.vs_gas_readings /\
    ((!fuel. ptr_safe_run F D lo fuel ctx func PG PG' pt prepared) ==>
      !fuel. ptr_safe_run F D lo fuel ctx func PG G tn initial) /\
    (checked ==> !D explicit. gas_origin_ptr_path F (D, lo, explicit, ctx, func, PG)
      (initial,G,tn) [] (OK prepared,PG',pt)) /\
    (checked ==> gas_path_mem ctx func initial 0 (OK prepared) /\ alloca_history func prepared)` by
    (Cases_on `dynamic`
     >- (`?offset second. emit_op DLOAD [head] first = (offset,second) /\
             emit_op ADD [Lit 0w;offset] second = (src,before_alloc)` by
           (qpat_assum `if _ then (?offset second. _) else _`
               (ACCEPT_TAC o REWRITE_RULE [COND_CLAUSES])) >>
         pop_assum strip_assume_tac >>
         `checked ==> head_off < dimword (:256) /\
            head_off + 32 <= LENGTH initial.vs_data_section /\ alloca_history func initial`
           by (strip_tac >>
               qpat_assum `checked ==> _ ==> head_off < _ /\ _` drule >>
               qpat_assum `checked ==> alloca_history func initial` drule >>
               simp[]) >>
         drule_all (BETA_RULE (Q.SPEC `checked` prefix_entry_register_address_dynamic_actual_mode)) >>
         pure_rewrite_tac[COND_CLAUSES] >>
         disch_then (qspecl_then [`tn`,`PG`,`G`,`D`] ACCEPT_TAC)) >>
     `src = head /\ before_alloc = first` by
       (qpat_assum `if _ then (?offset second. _) else _`
               (ACCEPT_TAC o REWRITE_RULE [COND_CLAUSES])) >>
     pop_assum strip_assume_tac >>
     qpat_x_assum `before_alloc = first` SUBST_ALL_TAC >>
     qpat_x_assum `src = head` SUBST_ALL_TAC >>
     mp_tac (Q.INST [`a` |-> `Lit 0w`, `b` |-> `Lit (n2w head_off)`,
       `u` |-> `0w`, `v` |-> `n2w head_off`, `out` |-> `head`, `middle` |-> `first`,
       `lo` |-> `lo`, `ctx` |-> `ctx`, `st` |-> `st`,
       `initial` |-> `initial`, `func` |-> `func`]
       (BETA_RULE (Q.SPEC `checked` prefix_entry_register_address_add_actual_mode))) >>
     (impl_tac >- simp[eval_operand_def, op_taint_def]) >>
     asm_rewrite_tac[COND_CLAUSES, WORD_ADD_0]) >>
  suspend "allocate"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[allocate]:
  markerLib.RESUME_TAC >>
  `alloca_frontier_inv_from k ctx func site prepared` by
    (mp_tac (Q.SPECL [`k`,`ctx`,`func`,`site`,`initial`,`prepared`,`site`]
       alloca_frontier_inv_from_frame) >> asm_rewrite_tac[]) >>
  `alloca_inv prepared` by
    (mp_tac (Q.SPECL [`initial`,`prepared`] alloca_inv_fields) >> asm_rewrite_tac[]) >>
  `allocas_from lo prepared` by
    (qpat_assum `prepared.vs_allocas = initial.vs_allocas`
       (fn th => pure_rewrite_tac[allocas_from_def, th]) >>
     qpat_assum `allocas_from lo initial` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `lo <= prepared.vs_alloca_next` by asm_rewrite_tac[] >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp prepared /\
     prepared.vs_alloca_next + pending_alloca_size func prepared <= w2n prepared.vs_initial_fmp)` by
    (qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp initial /\ _` mp_tac >>
     PURE_REWRITE_TAC [allocas_below_fmp_def,pending_alloca_size_def] >>
     qpat_assum `prepared.vs_allocas = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `prepared.vs_fmp = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `prepared.vs_initial_fmp = _` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `prepared.vs_alloca_next = _` (fn th => pure_rewrite_tac[th]) >>
     REWRITE_TAC []) >>
  `local_ptrs_rel func (ce0 with ce_vars := vars) [scope] prepared` by
    (mp_tac (Q.SPECL [`func`,`ce0 with ce_vars := vars`,`[scope]`,`initial`,`prepared`]
       local_ptrs_rel_frame) >>
     (impl_tac >- (asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> conj_tac
       >- (map_every qx_gen_tac [`slot`,`slot_entry`,`slot_ptr`,`slot_size`] >> strip_tac >>
       `not_fresh_at st slot_ptr` by
         (mp_tac (Q.SPECL [`func`,`ce0 with ce_vars := vars`,`[scope]`,`initial`,`st`,
                          `slot`,`slot_entry`,`slot_ptr`,`slot_size`] entry_live_ptrs_not_fresh) >>
          simp[]) >>
       qpat_assum `local_ptrs_rel func _ _ initial`
         (mp_tac o SIMP_RULE (srw_ss()) [] o CONJUNCT1 o REWRITE_RULE [local_ptrs_rel_def]) >>
       disch_then (qspecl_then [`slot`,`slot_entry`,`slot_ptr`,`slot_size`] mp_tac) >>
       asm_rewrite_tac[] >>
       disch_then (qx_choose_then `w` strip_assume_tac) >>
       qpat_assum `!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==> _`
         (qspecl_then [`slot_ptr`,`w`] (fn frame =>
           qpat_assum `not_fresh_at st slot_ptr` (fn fresh =>
             qpat_assum `lookup_var slot_ptr initial = SOME w` (fn lookup =>
               ACCEPT_TAC (TRANS (MATCH_MP frame (CONJ fresh lookup)) (SYM lookup))))))) >>
       rpt strip_tac >> fs[])) >>
     REWRITE_TAC []) >>
  `!aid. before_alloc.cs_next_id <= aid ==> FLOOKUP prepared.vs_allocas aid = NONE` by
    (asm_rewrite_tac[] >> rpt strip_tac >>
     qpat_assum `!aid. st.cs_next_id <= aid ==> _` irule >> decide_tac) >>
  `FLOOKUP prepared.vs_allocas before_alloc.cs_next_id = NONE` by simp[] >>
  `checked ==> alloca_history func prepared` by
    (strip_tac >> qpat_assum `checked ==> gas_path_mem _ _ _ _ _ /\ _` drule >> simp[]) >>
  qpat_assum `compile_alloc_buffer _ before_alloc = _`
    (assume_tac o REWRITE_RULE [ctor_type_memory_bytes_vars]) >>
  mp_tac (Q.INST [`n` |-> `type_memory_bytes ce0 h1`, `st` |-> `before_alloc`,
    `initial` |-> `prepared`, `tn` |-> `pt`, `G` |-> `PG'`]
    prefix_entry_register_alloc_actual_mode) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`a`,`AG`,`atn`] (map_every assume_tac o CONJUNCTS)) >>
  `prepared.vs_alloca_next < dimword (:256)` by decide_tac >>
  mp_tac (Q.INST [`st` |-> `before_alloc`, `initial` |-> `prepared`,
    `n` |-> `type_memory_bytes ce0 h1`, `ce` |-> `ce0 with ce_vars := vars`,
    `scopes` |-> `[scope]`] ctor_alloc_buffer_state_props) >>
  (impl_tac >- simp[]) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  suspend "decode"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[decode]:
  markerLib.RESUME_TAC >>
  qunabbrev_tac `dynamic` >>
  qunabbrev_tac `head_off` >>
  `eval_operand src prepared = SOME
     (if is_abi_dynamic (ce0 with ce_vars := vars).ce_struct_fields h1 /\ ~is_word_type h1
      then abi_decode_load DLOAD (n2w (SUM (MAP abi_member_head_size (TAKE i atys))) : bytes32) initial
      else n2w (SUM (MAP abi_member_head_size (TAKE i atys))))` by simp[] >>
  qpat_assum `EL i fargs = (h0,h1)` (fn item =>
    map_every (fn pat => Q.PAT_ASSUM pat (assume_tac o SIMP_RULE (srw_ss()) [item]))
      [`abi_decoder_coherent ce0 env _ (SND (EL i fargs)) _`,
       `abi_decoder_metadata ce0 env (SND (EL i fargs)) _ _ _ _`]) >>
  mp_tac (Q.INST [`name` |-> `h0:string`, `ty` |-> `h1`, `ce` |-> `ce0`,
    `tv` |-> `entry.type`, `off` |-> `SUM (MAP abi_member_head_size (TAKE i atys))`]
    (INST_TYPE [alpha |-> ``:string``] deploy_ctor_prepared_member)) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `sb` (map_every assume_tac o CONJUNCTS)) >>
  qabbrev_tac `p = STRING #"%" (toString before_alloc.cs_next_var)` >>
  `a.vs_labels = prepared.vs_labels` by simp[update_var_def] >>
  `eval_operand src a = SOME (n2w sb)` by
    (`eval_operand src a = eval_operand src prepared` by
       (mp_tac (Q.INST [`v` |-> `n2w sb:bytes32`] deploy_ctor_prepared_operand_after_alloc) >>
        asm_rewrite_tac[]) >>
     asm_rewrite_tac[]) >>
  `op_taint atn src = {}` by
    (Cases_on `src` >> fs[op_taint_def, FLOOKUP_UPDATE] >> rw[]) >>
  `lookup_var p a = SOME (n2w initial.vs_alloca_next) /\
   FLOOKUP AG p = SOME (initial.vs_alloca_next,type_memory_bytes ce0 h1) /\
   op_taint atn (Var p) = {}` by
    simp[Abbr `p`, update_var_def, lookup_var_def, op_taint_def, FLOOKUP_UPDATE] >>
  `eval_operand (Var p) a = SOME (n2w initial.vs_alloca_next)` by simp[eval_operand_def] >>
  `!x. src = Var x \/ Var p = Var x \/ Lit 0w = Var x ==> not_fresh_at sa x` by
    (qpat_assum `eval_operand src a = SOME (n2w sb)` (fn ev =>
       qpat_assum `fresh_vars_wrt sa a` (fn fresh =>
         mp_tac (MATCH_MP ctor_eval_operand_not_fresh (CONJ ev fresh)))) >>
     simp[operand_distinct, operand_11] >>
     disch_then (fn fresh => gen_tac >> DISCH_THEN DISJ_CASES_TAC
       >- (irule fresh >> asm_rewrite_tac[]) >>
       qpat_assum `p = x` (fn th => rewrite_tac[SYM th]) >> first_assum ACCEPT_TAC)) >>
  `!inst b sz n. MEM inst (fn_insts func) /\ inst.inst_opcode = ALLOCA /\
    inst.inst_operands = [Lit n] /\
    FLOOKUP a.vs_allocas inst.inst_id = SOME (b,sz) ==> sz = w2n n` by
    (`a.vs_allocas = prepared.vs_allocas |+
       (before_alloc.cs_next_id,(prepared.vs_alloca_next,type_memory_bytes ce0 h1))` by
       simp[update_var_def] >>
     mp_tac (Q.INST [`st` |-> `before_alloc`, `sa` |-> `sa`, `initial` |-> `prepared`,
       `a` |-> `a`, `func` |-> `func`, `cap` |-> `type_memory_bytes ce0 h1`, `buf` |-> `buf`]
       deploy_ctor_register_alloc_literal_sizes) >> asm_rewrite_tac[] >>
     disch_then (fn sizes => rpt strip_tac >> irule sizes >>
       qexistsl [`b`,`inst`] >> asm_rewrite_tac[])) >>
  `abi_decoder_coherent ce0 env ce0.ce_struct_fields h1 entry.type /\
   abi_decoder_metadata ce0 env h1 entry.type
     (type_to_abi_dec_info ce0.ce_struct_fields ce0 h1) (EL i avs) entry.value` by simp[] >>
  `compile_abi_decode_to_buf (Var p) src DLOAD (Lit 0w) (Lit 0w)
    (type_to_abi_dec_info ce0.ce_struct_fields ce0 h1) sa = ((),sd)` by
    qpat_assum `buf.buf_operand = Var p` (fn ptr =>
      qpat_assum `compile_abi_decode_to_buf buf.buf_operand src _ _ _ _ sa = _`
        (ACCEPT_TAC o SIMP_RULE (srw_ss()) [ptr,ctor_dec_info_vars])) >>
  `a.vs_data_section = initial.vs_data_section` by simp[update_var_def] >>
  `mem_bytes_at sb (LENGTH (enc (vyper_to_abi_type env h1) (EL i avs)))
     a.vs_data_section = enc (vyper_to_abi_type env h1) (EL i avs)` by simp[] >>
  `sb + LENGTH (enc (vyper_to_abi_type env h1) (EL i avs)) < dimword (:256)` by decide_tac >>
  `checked ==> sb + LENGTH (enc (vyper_to_abi_type env h1) (EL i avs)) <=
    LENGTH a.vs_data_section /\ alloca_history func a` by
    (strip_tac >> conj_tac
     >- (qpat_assum `checked ==> LENGTH encoded <= _ /\ _` drule >> fs[] >> decide_tac) >>
     qpat_assum `checked ==> gas_path_mem _ _ prepared _ _ /\ _` drule >> simp[]) >>
  `initial.vs_alloca_next + type_memory_bytes ce0 h1 <= a.vs_alloca_next` by simp[] >>
  mp_tac (Q.INST [`dst` |-> `p`, `ce` |-> `ce0`, `ty` |-> `h1`,
    `tv` |-> `entry.type`, `av` |-> `EL i avs`, `v` |-> `entry.value`,
    `st` |-> `sa`, `last` |-> `sd`, `initial` |-> `a`, `G` |-> `AG`, `tn` |-> `atn`,
    `d` |-> `initial.vs_alloca_next`, `b` |-> `initial.vs_alloca_next`,
    `sz` |-> `type_memory_bytes ce0 h1`]
    (BETA_RULE (Q.SPEC `checked` prefix_entry_register_decode_sizes_mode))) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  disch_then (qx_choosel_then [`middle`,`MG`,`mt`,`B`] (map_every assume_tac o CONJUNCTS)) >>
  suspend "head_finish"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[head_finish]:
  markerLib.RESUME_TAC >>
  `value_has_type entry.type entry.value` by
    qpat_assum `abi_decoder_metadata ce0 _ _ _ _ _ _`
      (ACCEPT_TAC o cj 2 o REWRITE_RULE [abiDecoderTypedContractTheory.abi_decoder_metadata_def]) >>
  `next = ce0 with ce_vars := vars |+ (h0,PtrVar (Var p) (type_memory_bytes ce0 h1))` by
    simp[Abbr `p`] >>
  qpat_assum `EL i fargs = (h0,h1)` (fn item =>
    qpat_assum `type_memory_size entry.type <= type_memory_bytes ce0 (SND (EL i fargs))`
      (assume_tac o SIMP_RULE (srw_ss()) [item])) >>
  `local_ptrs_rel func next [scope] middle` by
    (qpat_assum `next = ce0 with ce_vars := vars |+ (h0,PtrVar (Var p) _)` SUBST1_TAC >>
     irule (Q.INST [`ce` |-> `ce0 with ce_vars := vars`] ctor_scratch_decode_bind_ptr
       |> SRULE [compile_env_component_equality]) >>
     conj_tac >- simp[] >>
     qexistsl [`initial.vs_alloca_next`,`entry`,`frag_ids sa sd`,`a`,`sa`,
       `n2w initial.vs_alloca_next : bytes32`] >>
     `initial.vs_alloca_next < dimword (:256)` by decide_tac >>
     qpat_assum `prepared.vs_alloca_next = initial.vs_alloca_next` (fn eq =>
       qpat_assum `local_backed func p a prepared.vs_alloca_next _`
         (assume_tac o REWRITE_RULE [eq]) >>
       qpat_assum `!nm b sz. local_region _ _ a nm b sz ==> _`
         (assume_tac o REWRITE_RULE [eq])) >>
     asm_rewrite_tac[] >> simp[w2n_n2w]) >>
  `abi_encoder_registered_effect (frag_ids st sd) [] prepared middle` by
    (irule ctor_registered_alloc_decode_effect >>
     qexistsl [`a`,`before_alloc.cs_next_id`,`frag_ids before_alloc sa`,
       `initial.vs_alloca_next`,`ctor_actual_sites func (frag_ids sa sd)`,`type_memory_bytes ce0 h1`] >>
     asm_rewrite_tac[] >>
     simp[frag_ids_def, ctor_actual_sites_def, SUBSET_DEF, update_var_def, FLOOKUP_UPDATE] >>
     rpt strip_tac >> decide_tac) >>
  `abi_encoder_registered_effect (frag_ids st sd) [] initial middle` by
    (irule abi_encoder_registered_effect_trans >> qexists_tac `prepared` >> simp[] >>
     irule abi_encoder_registered_effect_enlarge >>
     qexistsl [`{}:num set`,`[]:(num#num) list`] >> simp[]) >>
  `!aid. sd.cs_next_id <= aid ==> FLOOKUP middle.vs_allocas aid = NONE` by
    (rpt strip_tac >>
     `aid NOTIN ctor_actual_sites func (frag_ids sa sd)` by
       simp[ctor_actual_sites_def, frag_ids_def, NOT_LESS] >>
     qpat_assum `abi_encoder_registered_effect _ _ a middle` mp_tac >>
     simp_tac bool_ss [abi_encoder_registered_effect_def] >> strip_tac >>
     qpat_assum `!i. i NOTIN _ ==> FLOOKUP middle.vs_allocas i = _`
       (qspec_then `aid` (fn frame =>
         qpat_assum `aid NOTIN ctor_actual_sites func (frag_ids sa sd)`
           (SUBST1_TAC o MATCH_MP frame))) >>
     qpat_assum `!i. sa.cs_next_id <= i ==> FLOOKUP a.vs_allocas i = NONE` irule >>
     decide_tac) >>
  suspend "head_slot"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[head_slot]:
  markerLib.RESUME_TAC >>
  `before_alloc.cs_next_id NOTIN ctor_actual_sites func (frag_ids sa sd)` by
    (simp[ctor_actual_sites_def, frag_ids_def] >> decide_tac) >>
  `FLOOKUP a.vs_allocas before_alloc.cs_next_id =
     SOME (initial.vs_alloca_next,type_memory_bytes ce0 h1)` by
    simp[update_var_def, FLOOKUP_UPDATE] >>
  `FLOOKUP middle.vs_allocas before_alloc.cs_next_id =
     SOME (initial.vs_alloca_next,type_memory_bytes ce0 h1)` by
    (irule abi_encoder_registered_effect_allocated >>
     qexistsl [`ctor_actual_sites func (frag_ids sa sd)`,
       `[(initial.vs_alloca_next,type_memory_bytes ce0 h1)]`,`a`] >> asm_rewrite_tac[]) >>
  `not_fresh_at sa p` by simp[Abbr `p`] >>
  `not_fresh_at sd p` by
    (qpat_assum `not_fresh_at sa p` mp_tac >> simp_tac bool_ss [not_fresh_at_def] >>
     strip_tac >> gen_tac >> strip_tac >>
     qpat_assum `!n. sa.cs_next_var <= n ==> p <> _` irule >> decide_tac) >>
  qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x a = SOME w ==> _`
    (qspecl_then [`p`,`n2w initial.vs_alloca_next`] (fn frame =>
      qpat_assum `not_fresh_at sa p` (fn fresh =>
        qpat_assum `lookup_var p a = SOME (n2w initial.vs_alloca_next)`
          (assume_tac o MATCH_MP frame o CONJ fresh)))) >>
  qpat_assum `!x. not_fresh_at sa x ==> FLOOKUP MG x = _ /\ _`
    (qspec_then `p` (fn frame =>
      qpat_assum `not_fresh_at sa p` (strip_assume_tac o MATCH_MP frame))) >>
  `FLOOKUP MG p = SOME (initial.vs_alloca_next,type_memory_bytes ce0 h1) /\
       op_taint mt (Var p) = {}` by asm_rewrite_tac[] >>
  `initial.vs_alloca_next < dimword (:256)` by decide_tac >>
  `local_region next [scope] middle h0 initial.vs_alloca_next (type_memory_bytes ce0 h1)` by
    (simp_tac bool_ss [local_region_def] >>
     qexistsl [`entry`,`p`,`n2w initial.vs_alloca_next`] >>
     simp[FLOOKUP_UPDATE,w2n_n2w]) >>
  `!j. j IN B ==> j < middle.vs_alloca_next` by
    (qpat_assum `B SUBSET _` mp_tac >>
     simp_tac (srw_ss()) [SUBSET_DEF, range_bytes_def] >>
     disch_tac >> gen_tac >> disch_tac >>
     qpat_x_assum `!x. x IN B ==> _` drule >> strip_tac >> decide_tac) >>
  suspend "head_frame"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[head_frame]:
  markerLib.RESUME_TAC >>
  `!x. not_fresh_at st x ==> not_fresh_at before_alloc x /\ not_fresh_at sa x /\ x <> p` by
    (simp[not_fresh_at_def, Abbr `p`] >> rpt strip_tac >>
     first_x_assum irule >> decide_tac) >>
  `!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==> lookup_var x middle = SOME w` by
    (rpt strip_tac >>
     qpat_assum `!x. not_fresh_at st x ==> not_fresh_at before_alloc x /\ _`
       (qspec_then `x` (fn fresh =>
         qpat_assum `not_fresh_at st x` (strip_assume_tac o MATCH_MP fresh))) >>
     qpat_assum `!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==> lookup_var x prepared = SOME w`
       (qspecl_then [`x`,`w`] (fn frame =>
         qpat_assum `not_fresh_at st x` (fn fresh =>
           qpat_assum `lookup_var x initial = SOME w`
             (assume_tac o MATCH_MP frame o CONJ fresh)))) >>
     qpat_assum `!x w. not_fresh_at before_alloc x /\ lookup_var x prepared = SOME w ==> _`
       (qspecl_then [`x`,`w`] (fn frame =>
         qpat_assum `not_fresh_at before_alloc x` (fn fresh =>
           qpat_assum `lookup_var x prepared = SOME w`
             (assume_tac o MATCH_MP frame o CONJ fresh)))) >>
     qpat_assum `!x w. not_fresh_at sa x /\ lookup_var x a = SOME w ==> _`
       (qspecl_then [`x`,`w`] irule) >> asm_rewrite_tac[]) >>
  `!x. not_fresh_at st x ==> FLOOKUP MG x = FLOOKUP G x /\
    op_taint mt (Var x) = op_taint tn (Var x)` by
    (gen_tac >> disch_tac >>
     qpat_assum `!x. not_fresh_at st x ==> not_fresh_at before_alloc x /\ _`
       (qspec_then `x` (fn fresh =>
         qpat_assum `not_fresh_at st x` (strip_assume_tac o MATCH_MP fresh))) >>
     qpat_assum `!x. not_fresh_at sa x ==> FLOOKUP MG x = _ /\ _`
       (qspec_then `x` (fn frame =>
         qpat_assum `not_fresh_at sa x` (strip_assume_tac o MATCH_MP frame))) >>
     `FLOOKUP AG x = FLOOKUP PG' x /\ op_taint atn (Var x) = op_taint pt (Var x)` by
       qpat_assum `AG = PG' |+ _` (fn ghost =>
         qpat_assum `atn = pt with <|t_var := _; t_mem := _|>` (fn taint =>
           qpat_assum `x <> p` (fn distinct =>
             simp[NoAsms,ghost,taint,distinct,op_taint_def,FLOOKUP_UPDATE]))) >>
     qpat_assum `!x. not_fresh_at st x ==> FLOOKUP PG' x = _ /\ _`
       (qspec_then `x` (fn frame =>
         qpat_assum `not_fresh_at st x` (strip_assume_tac o MATCH_MP frame))) >>
     asm_rewrite_tac[]) >>
  `mt.t_mem SUBSET (tn.t_mem UNION {j | initial.vs_alloca_next <= j /\ j < middle.vs_alloca_next}) /\
    (!j. j < initial.vs_alloca_next /\ j IN mt.t_mem ==> j IN tn.t_mem) /\
    (!C. (!j. j IN C ==> j < initial.vs_alloca_next) /\ DISJOINT C tn.t_mem ==>
      DISJOINT C mt.t_mem)` by
    (irule prefix_register_taint_compose >>
     qexistsl [`a.vs_alloca_next`,`atn`] >> asm_rewrite_tac[] >> simp[]) >>
  `(!fuel. ptr_safe_run F D lo fuel ctx func PG MG mt middle) ==>
     !fuel. ptr_safe_run F D lo fuel ctx func PG G tn initial` by
    (strip_tac >>
     qpat_assum `(!fuel. ptr_safe_run F _ _ _ _ _ _ MG mt middle) ==> _` drule >>
     qpat_assum `(!fuel. ptr_safe_run F _ _ _ _ _ _ AG atn a) ==> _`
       (fn th => disch_then (mp_tac o MATCH_MP th)) >>
     qpat_assum `(!fuel. ptr_safe_run F _ _ _ _ _ _ PG' pt prepared) ==> _`
       (fn th => disch_then (ACCEPT_TAC o MATCH_MP th))) >>
  `abi_decode_sim ctx func initial middle` by
    (qpat_x_assum `abi_decode_sim ctx func initial prepared` mp_tac >>
     qpat_x_assum `abi_decode_sim ctx func prepared a` mp_tac >>
     qpat_x_assum `abi_decode_sim ctx func a middle` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[abi_decode_sim_trans]) >>
  `checked ==> !D explicit. gas_origin_ptr_path F (D, lo, explicit, ctx, func, PG)
    (initial,G,tn) [] (OK middle,MG,mt)` by
    (qpat_assum `checked ==> !D explicit. gas_origin_ptr_path F _ (initial,_,_) _ _` mp_tac >>
     qpat_assum `checked ==> !D explicit. gas_origin_ptr_path F _ (prepared,_,_) _ _` mp_tac >>
     qpat_assum `checked ==> !D explicit. gas_origin_ptr_path F _ (a,_,_) _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[gas_origin_ptr_path_trans]) >>
  `checked ==> gas_path_mem ctx func initial 0 (OK middle) /\ alloca_history func middle` by
    (disch_tac >>
     qpat_assum `checked ==> gas_path_mem _ _ initial _ _ /\ _` drule >>
     qpat_assum `checked ==> gas_path_mem _ _ prepared _ _ /\ _` drule >>
     qpat_assum `checked ==> gas_path_mem _ _ a _ _ /\ _` drule >>
     rpt (disch_then strip_assume_tac) >>
     conj_tac >-
       (qpat_x_assum `gas_path_mem ctx func initial 0 (OK prepared)` mp_tac >>
        qpat_x_assum `gas_path_mem ctx func prepared 0 (OK a)` mp_tac >>
        qpat_x_assum `gas_path_mem ctx func a 0 (OK middle)` mp_tac >>
        rpt (pop_assum kall_tac) >>
        metis_tac[REWRITE_RULE [ADD_CLAUSES]
          (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_mem_then)]) >>
     first_assum ACCEPT_TAC) >>
  `middle.vs_fmp = initial.vs_fmp /\ middle.vs_call_ctx = initial.vs_call_ctx /\
   middle.vs_labels = initial.vs_labels /\ middle.vs_code = initial.vs_code /\
   middle.vs_outcomes = initial.vs_outcomes /\ middle.vs_tx_ctx = initial.vs_tx_ctx /\
   middle.vs_block_ctx = initial.vs_block_ctx /\ middle.vs_gas_readings = initial.vs_gas_readings /\
   mt.t_stor = tn.t_stor /\ mt.t_trans = tn.t_trans /\ mt.t_imm = tn.t_imm` by simp[update_var_def] >>
  `initial.vs_alloca_next <= middle.vs_alloca_next` by decide_tac >>
  `!a. a < lo ==> read_byte a middle.vs_memory = read_byte a initial.vs_memory` by
    (rpt strip_tac >> res_tac >> simp[]) >>
  suspend "recurse"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[recurse]:
  markerLib.RESUME_TAC >>
  `next = ce0 with ce_vars := vars |+ (h0,PtrVar buf.buf_operand (type_memory_bytes ce0 h1))` by
    qpat_assum `buf.buf_operand = Var p` (fn ptr =>
      qpat_assum `next = ce0 with ce_vars := vars |+ (h0,PtrVar (Var p) _)`
        (ACCEPT_TAC o REWRITE_RULE [GSYM ptr])) >>
  `abi_embedded_static_size ce0.ce_struct_fields h1 = abi_member_head_size (EL i atys)` by
    (drule ctor_coherent_head_size >> simp[]) >>
  `SUM (MAP abi_member_head_size (TAKE (SUC i) atys)) =
    SUM (MAP abi_member_head_size (TAKE i atys)) +
    abi_embedded_static_size ce0.ce_struct_fields h1` by
    (irule EQ_TRANS >> irule_at Any ctor_canonical_offset_step >> simp[]) >>
  `EVERY (\a. ?off. FLOOKUP
     (vars |+ (h0,PtrVar buf.buf_operand (type_memory_bytes ce0 h1))) (FST a) =
     SOME (MemLoc off (type_memory_bytes ce0 (SND a)))) rest` by
    (qpat_assum `EVERY (\a. ?off. _) rest` mp_tac >>
     qpat_assum `ALL_DISTINCT (MAP FST (_::rest))` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[EVERY_MEM, MEM_MAP, FLOOKUP_UPDATE] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >>
     `FST a <> h0` by metis_tac[] >> simp[]) >>
  `compile_register_constructor_args
    (ce0 with ce_vars := vars |+ (h0,PtrVar buf.buf_operand (type_memory_bytes ce0 h1)))
    (build_positional_args ce0 rest)
    (SUM (MAP abi_member_head_size (TAKE (SUC i) atys))) 0 sd = (ce,st')` by
    (qpat_assum `compile_register_constructor_args next _ _ _ sd = _` mp_tac >>
     qpat_assum `SUM (MAP abi_member_head_size (TAKE (SUC i) atys)) = _`
       (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `next = ce0 with ce_vars := vars |+ (h0,PtrVar buf.buf_operand _)`
       (fn th => simp[NoAsms,th,ctor_positional_args_vars])) >>
  `local_ptrs_rel func
    (ce0 with ce_vars := vars |+ (h0,PtrVar buf.buf_operand (type_memory_bytes ce0 h1)))
    [scope] middle` by
    (qpat_assum `next = ce0 with ce_vars := vars |+ (h0,PtrVar buf.buf_operand _)`
       (fn th => qpat_assum `local_ptrs_rel func next _ middle`
         (ACCEPT_TAC o REWRITE_RULE [th]))) >>
  `mem_bytes_at 0 (LENGTH encoded) middle.vs_data_section = encoded` by
    (qpat_assum `middle.vs_data_section = a.vs_data_section` (rewrite_tac o single) >>
     qpat_assum `a.vs_data_section = initial.vs_data_section` (rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (MAP FST rest)` by
    (qpat_assum `ALL_DISTINCT (MAP FST (_::rest))` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[MAP, ALL_DISTINCT]) >>
  `checked ==> LENGTH encoded <= LENGTH middle.vs_data_section /\
    alloca_history func middle` by
    (strip_tac >>
     qpat_assum `checked ==> LENGTH encoded <= _ /\ _` drule >>
     qpat_assum `checked ==> gas_path_mem _ _ initial 0 (OK middle) /\ _` drule >>
     rpt strip_tac >>
     qpat_assum `middle.vs_data_section = a.vs_data_section` (rewrite_tac o single) >>
     qpat_assum `a.vs_data_section = initial.vs_data_section` (rewrite_tac o single) >>
     first_assum ACCEPT_TAC) >>
  asm "suffix_ih" (qspecl_then [`ce0`,
    `vars |+ (h0,PtrVar buf.buf_operand (type_memory_bytes ce0 h1))`,
    `env`,`fargs`,`avs`,`atys`,`encoded`,`scope`,`SUC i`,`sd`,`ce`,`st'`,
    `ctx`,`func`,`site`,`middle`,`MG`,`mt`,`D`,`lo`,`PG`,`k`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[NoAsms] >> decide_tac)) >>
  disch_then (qx_choose_then `actual` (qx_choose_then `H` (qx_choose_then `qt`
    (map_every assume_tac o CONJUNCTS)))) >>
  asm_x "suffix_ih" kall_tac >> suspend "finish"
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[finish]:
  markerLib.RESUME_TAC >>
  `sd.cs_next_id <= st'.cs_next_id` by metis_tac[ctor_registration_next_id] >>
  `!x. not_fresh_at st x ==> not_fresh_at sd x` by
    (simp[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `checked ==> gas_path_mem ctx func initial 0 (OK actual) /\
    alloca_history func actual` by
    (strip_tac >>
     qpat_assum `checked ==> gas_path_mem _ _ initial _ _ /\ _` drule >>
     qpat_assum `checked ==> gas_path_mem _ _ middle _ _ /\ _` drule >>
     strip_tac >> strip_tac >> conj_tac
     >- (irule (SRULE [ADD] (Q.INST [`n` |-> `0`, `m` |-> `0`] gas_path_mem_then)) >>
         qexists_tac `middle` >> simp[]) >>
     first_assum ACCEPT_TAC) >>
  `checked ==> !D explicit. gas_origin_ptr_path F (D, lo, explicit, ctx, func, PG)
     (initial, G, tn) [] (OK actual, H, qt)` by
    (qpat_x_assum `checked ==> !D explicit. gas_origin_ptr_path F _ (initial,_,_) _ _` mp_tac >>
     qpat_x_assum `checked ==> !D explicit. gas_origin_ptr_path F _ (middle,_,_) _ _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[gas_origin_ptr_path_trans]) >>
  `actual.vs_fmp = initial.vs_fmp` by asm_rewrite_tac[] >>
  qexistsl [`actual`,`H`,`qt`] >> asm_rewrite_tac[] >>
  (rpt conj_tac THENL
   [suspend "effect",
    (qpat_x_assum `!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==> lookup_var x middle = SOME w` mp_tac >>
     qpat_x_assum `!x w. not_fresh_at sd x /\ lookup_var x middle = SOME w ==> _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at st x ==> not_fresh_at sd x` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]),
    (irule abi_decode_sim_trans >> qexists_tac `middle` >> asm_rewrite_tac[]),
    decide_tac,
    (qpat_x_assum `!a. a < lo ==> read_byte a actual.vs_memory = _` mp_tac >>
     qpat_x_assum `!a. a < lo ==> read_byte a middle.vs_memory = read_byte a initial.vs_memory` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]),
    suspend "window",
    (qpat_x_assum `!j. j < middle.vs_alloca_next /\ j IN qt.t_mem ==> _` mp_tac >>
     qpat_x_assum `!j. j < initial.vs_alloca_next /\ j IN mt.t_mem ==> _` mp_tac >>
     qpat_x_assum `initial.vs_alloca_next <= middle.vs_alloca_next` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[LESS_LESS_EQ_TRANS]),
    (qpat_x_assum `!C. _ /\ DISJOINT C mt.t_mem ==> DISJOINT C qt.t_mem` mp_tac >>
     qpat_x_assum `!C. _ /\ DISJOINT C tn.t_mem ==> DISJOINT C mt.t_mem` mp_tac >>
     qpat_x_assum `initial.vs_alloca_next <= middle.vs_alloca_next` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[LESS_LESS_EQ_TRANS]),
    (qpat_x_assum `!x. not_fresh_at st x ==> FLOOKUP MG x = _ /\ _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at sd x ==> FLOOKUP H x = _ /\ _` mp_tac >>
     qpat_x_assum `!x. not_fresh_at st x ==> not_fresh_at sd x` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]),
    (qpat_x_assum `(!fuel. ptr_safe_run F _ _ _ _ _ _ H qt actual) ==> _` mp_tac >>
     qpat_x_assum `(!fuel. ptr_safe_run F _ _ _ _ _ _ MG mt middle) ==> _` mp_tac >>
     rpt (pop_assum kall_tac) >> metis_tac[]),
    suspend "supports",
    suspend "coverage"])
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[effect]:
  markerLib.RESUME_TAC >>
  `abi_encoder_registered_effect (frag_ids st st') [] initial middle` by
    (irule abi_encoder_registered_effect_enlarge >>
     qexistsl [`frag_ids st sd`,`[]`] >> simp[] >>
     simp[frag_ids_def, SUBSET_DEF] >> rpt strip_tac >> decide_tac) >>
  `abi_encoder_registered_effect (frag_ids st st') [] middle actual` by
    (irule abi_encoder_registered_effect_enlarge >>
     qexistsl [`frag_ids sd st'`,`[]`] >> simp[]) >>
  metis_tac[abi_encoder_registered_effect_trans]
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[window]:
  markerLib.RESUME_TAC >>
  qpat_x_assum `qt.t_mem SUBSET _` mp_tac >>
  qpat_x_assum `mt.t_mem SUBSET _` mp_tac >>
  qpat_x_assum `initial.vs_alloca_next <= middle.vs_alloca_next` mp_tac >>
  qpat_x_assum `middle.vs_alloca_next <= actual.vs_alloca_next` mp_tac >>
  POP_ASSUM_LIST (K all_tac) >>
  simp_tac (srw_ss()) [SUBSET_DEF] >> rpt strip_tac >>
  metis_tac[LESS_EQ_TRANS, LESS_LESS_EQ_TRANS]
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[supports]:
  markerLib.RESUME_TAC >>
  rpt strip_tac >>
  (Cases_on `j = i` THENL
   [suspend "head_support",
    `SUC i <= j` by decide_tac >>
    qpat_x_assum `!j. SUC i <= j /\ _ ==> _` (qspec_then `j` mp_tac) >> simp[]])
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[head_support]:
  markerLib.RESUME_TAC >>
  qpat_assum `j = i` (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `EL i fargs = _` (fn th => pure_rewrite_tac[th]) >>
  simp_tac pure_ss [pairTheory.FST, pairTheory.SND] >>
  `~MEM h0 (MAP FST rest)` by
    (qpat_assum `ALL_DISTINCT (MAP FST (_::rest))` mp_tac >>
     simp_tac (srw_ss()) []) >>
  `FLOOKUP ce.ce_vars h0 = SOME (PtrVar buf.buf_operand (type_memory_bytes ce0 h1))` by
    (drule_at (Pat `compile_register_constructor_args _ _ _ _ sd = _`)
       ctorDeployMemoryRunPtrPrefixRegisterListTheory.prefix_register_unmentioned_var >>
     disch_then (qspec_then `h0` mp_tac) >>
     asm_rewrite_tac[] >> simp[FLOOKUP_UPDATE]) >>
  qpat_assum `!x w. not_fresh_at sd x /\ lookup_var x middle = SOME w ==> _`
    (qspecl_then [`p`,`n2w initial.vs_alloca_next`] (fn frame =>
      qpat_assum `not_fresh_at sd p` (fn fresh =>
        qpat_assum `lookup_var p middle = SOME (n2w initial.vs_alloca_next)`
          (assume_tac o MATCH_MP frame o CONJ fresh)))) >>
  `local_region ce [scope] actual h0 initial.vs_alloca_next (type_memory_bytes ce0 h1)` by
    (pure_rewrite_tac[local_region_def] >>
     qexistsl [`entry`,`p`,`n2w initial.vs_alloca_next`] >>
     asm_rewrite_tac[] >> simp[w2n_n2w]) >>
  `before_alloc.cs_next_id < sd.cs_next_id` by
    (spose_not_then assume_tac >>
     `sd.cs_next_id <= before_alloc.cs_next_id` by decide_tac >>
     qpat_assum `!aid. sd.cs_next_id <= aid ==> _` (qspec_then `before_alloc.cs_next_id` mp_tac) >>
     asm_rewrite_tac[] >> fs[]) >>
  `before_alloc.cs_next_id NOTIN frag_ids sd st'` by simp[frag_ids_def] >>
  `B SUBSET range_bytes [(initial.vs_alloca_next,type_memory_bytes ce0 h1)]` by fs[] >>
  `!a. a IN B ==> mem_bytes_at a 1 actual.vs_memory = mem_bytes_at a 1 middle.vs_memory` by
    (mp_tac (Q.INST [`ids` |-> `frag_ids sd st'`, `s` |-> `middle`, `t` |-> `actual`,
       `aid` |-> `before_alloc.cs_next_id`, `d` |-> `initial.vs_alloca_next`,
       `n` |-> `type_memory_bytes ce0 h1`] prefix_register_retained_slot_bytes) >>
     asm_rewrite_tac[]) >>
  `sd.cs_next_var <= st'.cs_next_var` by metis_tac[ctor_registration_next_var] >>
  `not_fresh_at st' p` by
    (qpat_x_assum `not_fresh_at sd p` mp_tac >>
     simp_tac bool_ss [not_fresh_at_def] >> rpt strip_tac >>
     qpat_x_assum `!n. sd.cs_next_var <= n ==> _` (qspec_then `n` mp_tac) >>
     `sd.cs_next_var <= n` by decide_tac >> simp[]) >>
  `ptr_covers H qt p actual (type_memory_bytes ce0 h1)` by
    (`initial.vs_alloca_next < dimword (:256)` by
       (qpat_assum `alloca_frontier_inv_from k ctx func site initial` mp_tac >>
        simp_tac bool_ss [allocaFrontierRoomTheory.alloca_frontier_inv_from_def] >>
        strip_tac >> decide_tac) >>
     simp[ptr_covers_def, wordsTheory.w2n_n2w]) >>
  qexistsl [`entry`,`initial.vs_alloca_next`,`B`] >> asm_rewrite_tac[] >>
  (rpt conj_tac THENL
   [qexists `p` >> asm_rewrite_tac[],
    qpat_assum `!C. _ /\ DISJOINT C mt.t_mem ==> DISJOINT C qt.t_mem` irule >>
    asm_rewrite_tac[],
    qx_gen_tac `addr` >> disch_tac >>
    qpat_assum `!j. j IN B ==> j < middle.vs_alloca_next`
      (qspec_then `addr` (fn bound => qpat_assum `addr IN B` (assume_tac o MATCH_MP bound))) >>
    decide_tac,
    gen_tac >> disch_tac >>
    qpat_assum `!mem. _ ==> val_in_memory _ _ _ _` irule >>
    qx_gen_tac `addr` >> disch_tac >>
    qpat_assum `addr IN B` (fn mem_addr =>
      qpat_assum `!a. a IN B ==> mem_bytes_at a 1 mem = _` (qspec_then `addr` (fn from_mem =>
        qpat_assum `!a. a IN B ==> mem_bytes_at a 1 actual.vs_memory = _`
          (qspec_then `addr` (fn from_actual =>
            ACCEPT_TAC (TRANS (MATCH_MP from_mem mem_addr) (MATCH_MP from_actual mem_addr)))))))])
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[coverage]:
  markerLib.RESUME_TAC >>
  disch_tac >>
  qpat_x_assum `(!name p sz. FLOOKUP (vars |+ _) name = _ ==> _) ==> _` mp_tac >>
  (impl_tac THENL
   [map_every qx_gen_tac [`name`,`slot_ptr`,`sz`] >>
    simp_tac (srw_ss()) [FLOOKUP_UPDATE] >>
    (Cases_on `name = h0` THENL [suspend "fresh_coverage", suspend "old_coverage"]),
    simp[]])
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[fresh_coverage]:
  markerLib.RESUME_TAC >>
  simp[FLOOKUP_UPDATE,operand_11] >> strip_tac >>
  qpat_assum `p = slot_ptr` (fn th => rewrite_tac[SYM th]) >>
  qpat_assum `type_memory_bytes ce0 h1 = sz` (fn th => rewrite_tac[SYM th]) >>
  asm_rewrite_tac[ptr_covers_def] >>
  qexistsl [`n2w initial.vs_alloca_next`,`initial.vs_alloca_next`,
    `type_memory_bytes ce0 h1`] >>
  asm_rewrite_tac[] >> simp[wordsTheory.w2n_n2w]
QED

Resume prefix_entry_register_suffix_origins_coverage_mode[old_coverage]:
  markerLib.RESUME_TAC >>
  simp[] >> strip_tac >>
  qpat_x_assum `!name p sz. FLOOKUP vars name = _ ==> _` drule >> strip_tac >>
  conj_tac >- metis_tac[] >>
  qpat_x_assum `ptr_covers G tn slot_ptr initial sz` mp_tac >>
  simp_tac bool_ss [ptr_covers_def] >> disch_then strip_assume_tac >>
  qpat_assum `not_fresh_at st slot_ptr` (fn fresh =>
    qpat_assum `!x. not_fresh_at st x ==> FLOOKUP MG x = _ /\ _`
      (qspec_then `slot_ptr` (strip_assume_tac o C MATCH_MP fresh)) >>
    qpat_assum `!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==> lookup_var x middle = SOME w`
      (qspecl_then [`slot_ptr`,`w`] (fn frame =>
        qpat_assum `lookup_var slot_ptr initial = SOME w`
          (assume_tac o MATCH_MP frame o CONJ fresh)))) >>
  simp[ptr_covers_def]
QED

Finalise prefix_entry_register_suffix_origins_coverage_mode


