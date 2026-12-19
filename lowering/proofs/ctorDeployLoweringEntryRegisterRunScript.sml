(* Shifted constructor registration, retaining observations of the actual run. *)
Theory ctorDeployLoweringEntryRegisterRun
Ancestors
  loweringStateRelDefs
 ctorDeployLoweringEntryCanonical abiDecoderCounters abiDecoderCode abiDecoderContract abiDecoderAppend abiDecoderMembers
 abiDecoderCoherence abiDecoderTypedContract abiDecoderReentryAddress abiEncoder
 ctorDeployLoweringEntryDecoder ctorDeployLoweringEntryAllocation ctorRegisterArgs
 ctorDeployLoweringEntryAddress
 ctorDeployMemoryFrontier allocaFrontierRoom ctorAbiActualFrame ctorAbiActualSites ctorAbiActualArrayRun
 actualAllocCredit actualAllocExec allocaFrontierBound allocaBudgetProps
 entryArgPtrs localPtrsProps compileEnv exprLowering exprLoweringProps
 abiDecoderVarSequence abiDecoderLoop abiEncoderRegisteredEffect abiEncoderProps
 context emitHelper emitHelperProps loweringHalt fragExec instIdxIndep venomExecSemantics venomState venomInst venomMemDefs
 compileVyper moduleLowering rich_list vyperABI vyperCompiler words list finite_map pred_set arithmetic

Theorem deploy_ctor_register_alloc_state_props[local]:
 compile_alloc_buffer n st = (buf,sa) /\ fn_has_code st sa func /\
 n < dimword (:256) /\ initial.vs_alloca_next < dimword (:256) /\
 local_ptrs_rel func ce scopes initial /\ fresh_vars_wrt st initial /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 a = (update_var (STRING #"%" (toString st.cs_next_var))
     (n2w initial.vs_alloca_next)
     (initial with <| vs_allocas := initial.vs_allocas |+
       (st.cs_next_id,(initial.vs_alloca_next,n));
       vs_alloca_next := initial.vs_alloca_next+n |>))
     with vs_inst_idx := LENGTH sa.cs_current_insts ==>
 buf.buf_operand = Var (STRING #"%" (toString st.cs_next_var)) /\
 local_ptrs_rel func ce scopes a /\
 local_backed func (STRING #"%" (toString st.cs_next_var)) a initial.vs_alloca_next n /\
 fresh_vars_wrt sa a /\ not_fresh_at sa (STRING #"%" (toString st.cs_next_var)) /\
 (!aid. sa.cs_next_id <= aid ==> FLOOKUP a.vs_allocas aid = NONE) /\
 (!name b sz. local_region ce scopes a name b sz ==>
   loweringStateRelDefs$regions_disjoint initial.vs_alloca_next n b sz) /\
 (!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==>
   lookup_var x a = SOME w) /\
 abi_encoder_registered_effect (frag_ids st sa) [] initial a
Proof
 strip_tac >>
 `not_scope_ptr ce scopes (STRING #"%" (toString st.cs_next_var))` by
   (irule local_ptrs_rel_fresh_not_scope_ptr >>
    qexistsl [`func`, `initial`, `st`] >> simp[GREATER_EQ]) >>
 `exec_alloca (mk_inst st.cs_next_id ALLOCA [Lit (n2w n)]
    [STRING #"%" (toString st.cs_next_var)]) initial (n2w n : bytes32) =
    OK (a with vs_inst_idx := initial.vs_inst_idx)` by
   gvs[exec_alloca_def, mk_inst_def, update_var_def, w2n_n2w,
       venom_state_component_equality] >>
 drule local_ptrs_rel_exec_alloca_fresh >> simp[mk_inst_def] >>
 disch_then (qspecl_then [`func`, `ce`, `scopes`] mp_tac) >>
 simp[local_ptrs_rel_inst_idx] >> strip_tac >>
 drule compile_alloc_buffer_parts >> strip_tac >> simp[] >>
 conj_tac
 >- (simp[local_backed_def] >> disj1_tac >>
     qexists `mk_inst st.cs_next_id ALLOCA [Lit (n2w n)]
       [STRING #"%" (toString st.cs_next_var)]` >>
     drule_all entry_alloc_buffer_inst >> gvs[mk_inst_def]) >>
 conj_tac
 >- (fs[fresh_vars_wrt_def, update_var_def, GREATER_EQ] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
 conj_tac
 >- (simp[FLOOKUP_UPDATE] >> rpt strip_tac >>
     IF_CASES_TAC >> gvs[] >> first_x_assum irule >> decide_tac) >>
 conj_tac
 >- (rpt strip_tac >> qpat_x_assum `!name b sz. local_region _ _ _ _ _ _ ==> _` mp_tac >>
     fs[local_region_def, lookup_var_def] >> metis_tac[]) >>
 conj_tac
 >- (rpt strip_tac >> simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
     IF_CASES_TAC >> gvs[lookup_var_def]) >>
 simp[abi_encoder_registered_effect_def, frag_ids_def, GSPECIFICATION,
      update_var_def, FLOOKUP_UPDATE] >>
 rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
 `FLOOKUP initial.vs_allocas st.cs_next_id = NONE` by simp[] >> gvs[]
QED

Theorem deploy_ctor_register_alloc_run:
 compile_alloc_buffer n st = (buf,sa) /\ fn_has_code st sa func /\
 n < dimword (:256) /\ alloca_inv initial /\
 alloca_frontier_inv_from k ctx func site initial /\ fn_inst_ids_distinct func /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 FLOOKUP initial.vs_allocas st.cs_next_id = NONE /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?a. a = (update_var (STRING #"%" (toString st.cs_next_var))
     (n2w initial.vs_alloca_next)
     (initial with <| vs_allocas := initial.vs_allocas |+
       (st.cs_next_id,(initial.vs_alloca_next,n));
       vs_alloca_next := initial.vs_alloca_next+n |>))
     with vs_inst_idx := LENGTH sa.cs_current_insts /\
 alloca_inv a /\ alloca_frontier_inv_from k ctx func site a /\
 initial.vs_alloca_next+n < dimword (:256) /\
 ~a.vs_halted /\ a.vs_current_bb = sa.cs_current_bb /\
 abi_decode_sim ctx func initial a
Proof
 strip_tac >>
 `MEM (mk_inst st.cs_next_id ALLOCA [Lit (n2w n)]
   [STRING #"%" (toString st.cs_next_var)]) (fn_insts func)` by
   (drule_all entry_alloc_buffer_inst >> simp[]) >>
 `initial.vs_alloca_next + n < dimword (:256)` by
   (drule deploy_ctor_alloca_frontier_credit >>
    disch_then drule >>
    simp[mk_inst_def, alloca_size_def, w2n_n2w] >> strip_tac >> decide_tac) >>
 qabbrev_tac `raw = update_var (STRING #"%" (toString st.cs_next_var))
   (n2w initial.vs_alloca_next)
   (initial with <|vs_allocas := initial.vs_allocas |+
     (st.cs_next_id,(initial.vs_alloca_next,n));
     vs_alloca_next := initial.vs_alloca_next+n |>)` >>
 `exec_alloca (mk_inst st.cs_next_id ALLOCA [Lit (n2w n)]
    [STRING #"%" (toString st.cs_next_var)]) initial (n2w n : bytes32) = OK raw` by
   simp[exec_alloca_def, mk_inst_def, w2n_n2w, Abbr `raw`] >>
 `alloca_inv raw` by metis_tac[alloca_inv_exec_alloca] >>
 `alloca_frontier_inv_from k ctx func site raw` by
   (irule deploy_ctor_alloca_frontier_preserved >>
    conj_tac >- metis_tac[ctor_actual_function_ids] >>
    qexistsl [`mk_inst st.cs_next_id ALLOCA [Lit (n2w n)]
      [STRING #"%" (toString st.cs_next_var)]`, `initial`, `site`] >>
    fs[mk_inst_def, step_inst_base_def]) >>
 `frag_exec ctx st sa (\u. u = initial)
    (\u. u = raw with vs_inst_idx := LENGTH sa.cs_current_insts) (K F)` by
   (irule compile_alloc_buffer_fresh_frag >> qexistsl [`buf`, `n`] >>
    simp[Abbr `raw`]) >>
 qpat_x_assum `frag_exec _ _ _ _ _ _` mp_tac >>
 simp[frag_exec_def] >> disch_then (qspec_then `func` mp_tac) >>
 simp[] >> strip_tac >>
 simp[abi_decode_sim_def] >>
 irule deploy_ctor_alloca_frontier_fields >>
 goal_assum (drule_at Any) >> simp[]
QED

Theorem deploy_ctor_register_alloc_actual:
 compile_alloc_buffer n st = (buf,sa) /\ fn_has_code st sa func /\
 n < dimword (:256) /\ local_ptrs_rel func ce scopes initial /\
 fresh_vars_wrt st initial /\ alloca_inv initial /\
 alloca_frontier_inv_from k ctx func site initial /\ fn_inst_ids_distinct func /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?a. buf.buf_operand = Var (STRING #"%" (toString st.cs_next_var)) /\
   local_ptrs_rel func ce scopes a /\
   lookup_var (STRING #"%" (toString st.cs_next_var)) a =
     SOME (n2w initial.vs_alloca_next) /\
   local_backed func (STRING #"%" (toString st.cs_next_var)) a initial.vs_alloca_next n /\
   FLOOKUP a.vs_allocas st.cs_next_id = SOME (initial.vs_alloca_next,n) /\
   a.vs_alloca_next = initial.vs_alloca_next+n /\
   a.vs_alloca_next < dimword (:256) /\
   alloca_inv a /\ alloca_frontier_inv_from k ctx func site a /\
   fresh_vars_wrt sa a /\ not_fresh_at sa (STRING #"%" (toString st.cs_next_var)) /\
   (!aid. sa.cs_next_id <= aid ==> FLOOKUP a.vs_allocas aid = NONE) /\
   (!name b sz. local_region ce scopes a name b sz ==>
     loweringStateRelDefs$regions_disjoint initial.vs_alloca_next n b sz) /\
   a.vs_memory = initial.vs_memory /\
   a.vs_data_section = initial.vs_data_section /\
   a.vs_call_ctx = initial.vs_call_ctx /\ a.vs_labels = initial.vs_labels /\
   a.vs_gas_readings = initial.vs_gas_readings /\ a.vs_code = initial.vs_code /\
   (!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==>
     lookup_var x a = SOME w) /\
   abi_encoder_registered_effect (frag_ids st sa) [] initial a /\
   ~a.vs_halted /\ a.vs_current_bb = sa.cs_current_bb /\
   a.vs_inst_idx = LENGTH sa.cs_current_insts /\
   abi_decode_sim ctx func initial a
Proof
 strip_tac >>
 `FLOOKUP initial.vs_allocas st.cs_next_id = NONE` by simp[] >>
 drule_all deploy_ctor_register_alloc_run >> strip_tac >>
 `initial.vs_alloca_next < dimword (:256)` by decide_tac >>
 drule_all deploy_ctor_register_alloc_state_props >> strip_tac >>
 qexists `a` >> asm_rewrite_tac[] >>
 gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem deploy_ctor_decode_buffer_old_prefix[local]:
 !k dst src hi ce env ty tv av v st st' ctx func site initial sb d.
 compile_abi_decode_to_buf dst src DLOAD (Lit 0w) hi
   (type_to_abi_dec_info ce.ce_struct_fields ce ty) st = ((),st') /\
 abi_decoder_coherent ce env ce.ce_struct_fields ty tv /\
 abi_decoder_metadata ce env ty tv
   (type_to_abi_dec_info ce.ce_struct_fields ce ty) av v /\
 eval_operand src initial = SOME (n2w sb) /\
 eval_operand dst initial = SOME (n2w d) /\
 sb + LENGTH (enc (vyper_to_abi_type env ty) av) < dimword (:256) /\
 mem_bytes_at sb (LENGTH (enc (vyper_to_abi_type env ty) av))
   initial.vs_data_section = enc (vyper_to_abi_type env ty) av /\
 (hi = Lit 0w \/ ?h. eval_operand hi initial = SOME (n2w h) /\
   sb + LENGTH (enc (vyper_to_abi_type env ty) av) <= h /\ h < dimword (:256)) /\
 (!x. src = Var x \/ dst = Var x \/ hi = Var x ==> not_fresh_at st x) /\
 fresh_vars_wrt st initial /\ fn_has_code st st' func /\ fn_inst_ids_distinct func /\
 (st.cs_blocks = st'.cs_blocks \/
   !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0) /\
 alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 d + type_memory_bytes ce ty <= initial.vs_alloca_next /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?actual.
   val_in_memory tv v d actual.vs_memory /\
   abi_encoder_registered_effect (ctor_actual_sites func (frag_ids st st'))
     [(d,type_memory_bytes ce ty)] initial actual /\
   ctor_actual_scratch func (frag_ids st st') 0 initial.vs_alloca_next actual /\
   initial.vs_alloca_next <= actual.vs_alloca_next /\
   alloca_inv actual /\ alloca_frontier_inv_from k ctx func site actual /\
   fresh_vars_wrt st' actual /\
   actual.vs_data_section = initial.vs_data_section /\
   actual.vs_call_ctx = initial.vs_call_ctx /\ actual.vs_labels = initial.vs_labels /\
   (!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==>
     lookup_var x actual = SOME w) /\
   ~actual.vs_halted /\ actual.vs_current_bb = st'.cs_current_bb /\
   actual.vs_inst_idx = LENGTH st'.cs_current_insts /\
   abi_decode_sim ctx func initial actual /\
   actual.vs_gas_readings = initial.vs_gas_readings /\ actual.vs_code = initial.vs_code
Proof
 rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
 `st.cs_next_var <= st'.cs_next_var` by
   (drule abi_decoder_variable_counter >> simp[]) >>
 `fresh_vars_wrt st' initial` by
   (irule fresh_vars_wrt_mono >> qexists `st` >> simp[GREATER_EQ]) >>
 `ctor_actual_scratch func (frag_ids st st') 0 initial.vs_alloca_next initial` by
   (simp_tac bool_ss [ctor_actual_scratch_def, frag_ids_def, GSPECIFICATION] >>
    rpt strip_tac >> res_tac >> gvs[]) >>
 drule (BETA_RULE deploy_ctor_coherent_run) >>
 disch_then (drule_at Any) >>
 disch_then (drule_at (Pat `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`)) >>
 disch_then (drule_at (Pat `eval_operand dst initial = _`)) >>
 disch_then (drule_at (Pat `fresh_vars_wrt _ _`)) >>
 simp_tac bool_ss [LESS_EQ_REFL, SUBSET_REFL] >>
 disch_then (qspecl_then [`k`, `ctx`, `site`, `d`] mp_tac) >>
 simp_tac bool_ss [ADD, ZERO_LESS_EQ, LESS_EQ_REFL] >>
 disch_then drule_all >> strip_tac >>
 qexists `actual` >> asm_rewrite_tac[]
QED

Theorem deploy_ctor_effect_scratch_extend[local]:
 abi_encoder_registered_effect (ctor_actual_sites fn child) outs s t /\
 ctor_actual_scratch fn child d n t /\
 (!i. i IN full /\ i NOTIN child ==> FLOOKUP s.vs_allocas i = NONE) ==>
 ctor_actual_scratch fn full d n t
Proof
 simp_tac bool_ss [ctor_actual_scratch_def, abi_encoder_registered_effect_def] >>
 strip_tac >> rpt gen_tac >> strip_tac >> Cases_on `inst.inst_id IN child`
 >- metis_tac[] >>
 `inst.inst_id NOTIN ctor_actual_sites fn child` by simp[ctor_actual_sites_def] >>
 metis_tac[optionTheory.NOT_NONE_SOME]
QED

Theorem deploy_ctor_effect_future_absent[local]:
 abi_encoder_registered_effect ids outs s t /\
 (!i. k <= i ==> FLOOKUP s.vs_allocas i = NONE) /\
 (!i. k <= i ==> i NOTIN ids) ==>
 !i. k <= i ==> FLOOKUP t.vs_allocas i = NONE
Proof
 simp_tac bool_ss [abi_encoder_registered_effect_def] >> metis_tac[]
QED

Theorem deploy_ctor_decode_constructor_arg_old_prefix:
 !k ce env fargs avs atys encoded i name ty tv v off data_size
  pvar d st st' ctx func site initial.
 i < LENGTH fargs /\ LENGTH avs = LENGTH fargs /\
 EL i fargs = (name,ty) /\
 atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
 encoded = enc (Tuple atys) (ListV avs) /\
 off = SUM (MAP abi_member_head_size (TAKE i atys)) /\
 LENGTH encoded < dimword (:256) /\
 mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
 (data_size = 0 \/ LENGTH encoded <= data_size /\ data_size < dimword (:256)) /\
 compile_decode_args ce [build_positional_arg ce (name,ty)] off
   DLOAD (Lit (n2w data_size)) 0 st = ((),st') /\
 FLOOKUP ce.ce_vars name = SOME (PtrVar (Var pvar) (type_memory_bytes ce ty)) /\
 lookup_var pvar initial = SOME (n2w d) /\ not_fresh_at st pvar /\
 abi_decoder_coherent ce env ce.ce_struct_fields ty tv /\
 abi_decoder_metadata ce env ty tv
   (type_to_abi_dec_info ce.ce_struct_fields ce ty) (EL i avs) v /\
 fresh_vars_wrt st initial /\ fn_has_code st st' func /\ fn_inst_ids_distinct func /\
 (st.cs_blocks = st'.cs_blocks \/
   !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0) /\
 alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 d + type_memory_bytes ce ty <= initial.vs_alloca_next /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?actual.
 val_in_memory tv v d actual.vs_memory /\
 abi_encoder_registered_effect (frag_ids st st')
   [(d,type_memory_bytes ce ty)] initial actual /\
 abi_encoder_registered_effect (ctor_actual_sites func (frag_ids st st'))
   [(d,type_memory_bytes ce ty)] initial actual /\
 ctor_actual_scratch func (frag_ids st st') 0 initial.vs_alloca_next actual /\
 initial.vs_alloca_next <= actual.vs_alloca_next /\
 alloca_inv actual /\ alloca_frontier_inv_from k ctx func site actual /\
 d + type_memory_bytes ce ty <= actual.vs_alloca_next /\
 fresh_vars_wrt st' actual /\
 (!aid. st'.cs_next_id <= aid ==> FLOOKUP actual.vs_allocas aid = NONE) /\
 actual.vs_data_section = initial.vs_data_section /\
 actual.vs_call_ctx = initial.vs_call_ctx /\ actual.vs_labels = initial.vs_labels /\
 (!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==>
   lookup_var x actual = SOME w) /\
 ~actual.vs_halted /\ actual.vs_current_bb = st'.cs_current_bb /\
 actual.vs_inst_idx = LENGTH st'.cs_current_insts /\
 abi_decode_sim ctx func initial actual /\
 actual.vs_gas_readings = initial.vs_gas_readings /\ actual.vs_code = initial.vs_code
Proof
 rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
 `!tys. vyper_to_abi_types env tys = MAP (vyper_to_abi_type env) tys` by
   (Induct >> simp[vyper_to_abi_type_def]) >>
 `LENGTH atys = LENGTH fargs /\ EL i atys = vyper_to_abi_type env ty` by
   simp[MAP_COMPOSE, EL_MAP] >>
 `i < LENGTH atys /\ LENGTH avs = LENGTH atys` by metis_tac[] >>
 drule_all deploy_ctor_canonical_singleton_prefix >>
 disch_then (qspec_then `ctx`
   (qx_choose_then `src` (qx_choose_then `middle`
     (qx_choose_then `prepared` (qx_choose_then `sb` (map_every assume_tac o CONJUNCTS)))))) >>
 `alloca_inv prepared /\ alloca_frontier_inv_from k ctx func site prepared` by
   (qpat_assum `alloca_inv initial` mp_tac >>
    qpat_assum `alloca_frontier_inv_from _ _ _ _ initial` mp_tac >>
    pure_rewrite_tac [alloca_inv_def, allocas_non_overlapping_def, alloca_next_valid_def,
      alloca_frontier_inv_from_def, remaining_alloca_budget_def] >>
    asm_simp_tac bool_ss []) >>
 `!aid. middle.cs_next_id <= aid ==> FLOOKUP prepared.vs_allocas aid = NONE` by
   metis_tac[LESS_EQ_TRANS] >>
 `d + type_memory_bytes ce ty <= prepared.vs_alloca_next` by metis_tac[] >>
 drule deploy_ctor_decode_buffer_old_prefix >>
 disch_then (drule_at (Pat `abi_decoder_metadata _ _ _ _ _ _ _`)) >>
 disch_then (drule_at (Pat `eval_operand src prepared = _`)) >>
 disch_then (drule_at (Pat `alloca_frontier_inv_from _ _ _ _ prepared`)) >>
 disch_then (qspec_then `sb` mp_tac) >>
 `mem_bytes_at sb (LENGTH (enc (vyper_to_abi_type env ty) (EL i avs))) initial.vs_data_section =
   enc (vyper_to_abi_type env ty) (EL i avs)` by metis_tac[] >>
 asm_rewrite_tac[] >>
 (impl_tac
  >- (Cases_on `data_size = 0` >- simp[] >>
      disj2_tac >> qexists `data_size` >>
      `data_size < dimword (:256)` by metis_tac[] >>
      simp[eval_operand_def, w2n_n2w])) >>
 disch_then (qx_choose_then `actual` (map_every assume_tac o CONJUNCTS)) >>
 `abi_encoder_registered_effect (ctor_actual_sites func (frag_ids middle st'))
    [(d,type_memory_bytes ce ty)] initial prepared` by
   (irule abi_encoder_registered_effect_enlarge >>
    qexistsl [`{}:num set`, `[]:(num#num) list`] >> simp[]) >>
 `abi_encoder_registered_effect (ctor_actual_sites func (frag_ids middle st'))
    [(d,type_memory_bytes ce ty)] initial actual` by
   metis_tac[abi_encoder_registered_effect_trans] >>
 `ctor_actual_sites func (frag_ids middle st') SUBSET ctor_actual_sites func (frag_ids st st')` by
   metis_tac[ctor_actual_sites_mono] >>
 `abi_encoder_registered_effect (ctor_actual_sites func (frag_ids st st'))
    [(d,type_memory_bytes ce ty)] initial actual` by
   (irule abi_encoder_registered_effect_enlarge >>
    qexistsl [`ctor_actual_sites func (frag_ids middle st')`, `[(d,type_memory_bytes ce ty)]`] >> simp[]) >>
 `abi_encoder_registered_effect (frag_ids st st')
    [(d,type_memory_bytes ce ty)] initial actual` by
   (irule abi_encoder_registered_effect_enlarge >>
    qexistsl [`ctor_actual_sites func (frag_ids st st')`, `[(d,type_memory_bytes ce ty)]`] >>
    simp[ctor_actual_sites_subset]) >>
 `ctor_actual_scratch func (frag_ids st st') 0 initial.vs_alloca_next actual` by
   (irule deploy_ctor_effect_scratch_extend >>
    qexistsl [`frag_ids middle st'`, `[(d,type_memory_bytes ce ty)]`, `initial`] >>
    asm_rewrite_tac[] >> rpt gen_tac >> strip_tac >>
    `st.cs_next_id <= i'` by fs[frag_ids_def] >> metis_tac[]) >>
 `middle.cs_next_id <= st'.cs_next_id` by
   (drule abi_decoder_to_buf_code >> simp[abi_decode_source_opcode_def, abi_decoder_code_def]) >>
 `!aid. st'.cs_next_id <= aid ==> FLOOKUP actual.vs_allocas aid = NONE` by
   (gen_tac >> strip_tac >> irule deploy_ctor_effect_future_absent >>
    qexistsl [`ctor_actual_sites func (frag_ids middle st')`, `st'.cs_next_id`, `[(d,type_memory_bytes ce ty)]`, `initial`] >>
    asm_rewrite_tac[] >> conj_tac
    >- simp[ctor_actual_sites_def, frag_ids_def] >>
    rpt strip_tac >> first_x_assum irule >> decide_tac) >>
 qexists `actual` >> asm_rewrite_tac[] >>
 conj_tac >- decide_tac >>
 conj_tac
 >- (rpt strip_tac >>
     `not_fresh_at middle x` by
       (fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
     metis_tac[]) >>
 metis_tac[abi_decode_sim_trans]
QED

Theorem deploy_ctor_register_one_actual:
 !k ce env fargs avs atys encoded i name ty entry off data_size old
  buf sa ce' st st' ctx func site initial.
 i < LENGTH fargs /\ LENGTH avs = LENGTH fargs /\
 EL i fargs = (name,ty) /\
 atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
 encoded = enc (Tuple atys) (ListV avs) /\
 off = SUM (MAP abi_member_head_size (TAKE i atys)) /\
 LENGTH encoded < dimword (:256) /\
 mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
 (data_size = 0 \/ LENGTH encoded <= data_size /\ data_size < dimword (:256)) /\
 FLOOKUP ce.ce_vars name = SOME (MemLoc old (type_memory_bytes ce ty)) /\
 lookup_scopes name [scope] = SOME entry /\
 val_wf entry.type entry.value /\
 type_memory_size entry.type <= type_memory_bytes ce ty /\
 abi_decoder_coherent ce env ce.ce_struct_fields ty entry.type /\
 abi_decoder_metadata ce env ty entry.type
   (type_to_abi_dec_info ce.ce_struct_fields ce ty) (EL i avs) entry.value /\
 type_memory_bytes ce ty < dimword (:256) /\
 compile_alloc_buffer (type_memory_bytes ce ty) st = (buf,sa) /\
 ce' = (ce with ce_vars := ce.ce_vars |+
   (name,PtrVar buf.buf_operand (type_memory_bytes ce ty))) /\
 compile_decode_args ce' [build_positional_arg ce (name,ty)] off
   DLOAD (Lit (n2w data_size)) 0 sa = ((),st') /\
 local_ptrs_rel func ce [scope] initial /\ fresh_vars_wrt st initial /\
 fn_has_code st sa func /\ fn_has_code sa st' func /\ fn_inst_ids_distinct func /\
 (sa.cs_blocks = st'.cs_blocks \/
   !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0) /\
 alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?actual.
 local_ptrs_rel func ce' [scope] actual /\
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
 actual.vs_gas_readings = initial.vs_gas_readings /\ actual.vs_code = initial.vs_code
Proof
 rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
 drule_all deploy_ctor_register_alloc_actual >>
 disch_then (qx_choose_then `a` (map_every assume_tac o CONJUNCTS)) >>
 `ce' = ce with ce_vars := ce.ce_vars |+
   (name,PtrVar (Var (STRING #"%" (toString st.cs_next_var))) (type_memory_bytes ce ty))` by simp[] >>
 `abi_decoder_coherent ce' env ce'.ce_struct_fields ty entry.type /\
  abi_decoder_metadata ce' env ty entry.type
    (type_to_abi_dec_info ce'.ce_struct_fields ce' ty) (EL i avs) entry.value` by simp[] >>
 `compile_decode_args ce' [build_positional_arg ce' (name,ty)] off
     DLOAD (Lit (n2w data_size)) 0 sa = ((),st')` by gnvs[] >>
 `FLOOKUP ce'.ce_vars name = SOME (PtrVar
   (Var (STRING #"%" (toString st.cs_next_var))) (type_memory_bytes ce' ty))` by simp[FLOOKUP_UPDATE] >>
 `initial.vs_alloca_next + type_memory_bytes ce' ty <= a.vs_alloca_next` by simp[] >>
 `mem_bytes_at 0 (LENGTH encoded) a.vs_data_section = encoded` by
   (qpat_assum `a.vs_data_section = _` (fn th => pure_rewrite_tac[th]) >>
    first_assum ACCEPT_TAC) >>
 drule_all deploy_ctor_decode_constructor_arg_old_prefix >>
 disch_then (qx_choose_then `actual` (map_every assume_tac o CONJUNCTS)) >>
 `type_memory_bytes ce' ty = type_memory_bytes ce ty` by simp[] >>
 `value_has_type entry.type entry.value` by
   first_assum (fn th => ACCEPT_TAC (el 2 (CONJUNCTS (REWRITE_RULE [abiDecoderTypedContractTheory.abi_decoder_metadata_def] th)))) >>
 ntac 10 (pop_last_assum kall_tac) >>
 qpat_x_assum `abi_decoder_coherent ce _ _ _ _` kall_tac >>
 qpat_x_assum `abi_decoder_metadata ce _ _ _ _ _ _` kall_tac >>
 qpat_x_assum `abi_decoder_coherent ce' _ _ _ _` kall_tac >>
 qpat_x_assum `abi_decoder_metadata ce' _ _ _ _ _ _` kall_tac >>
 qpat_x_assum `mem_bytes_at _ _ a.vs_data_section = _` kall_tac >>
 suspend "finish"
QED

Resume deploy_ctor_register_one_actual[finish]:
 drule compile_alloc_buffer_parts >> strip_tac >>
 `st.cs_next_id <= sa.cs_next_id /\ st.cs_next_var <= sa.cs_next_var` by decide_tac >>
 `sa.cs_next_id <= st'.cs_next_id` by
   (qpat_assum `compile_decode_args ce' [build_positional_arg ce' _] _ _ _ _ _ = _` mp_tac >>
    metis_tac[ctor_decode_args_next_id, pairTheory.SND]) >>
 qexists `actual` >> asm_rewrite_tac[] >>
 conj_tac >- suspend "locals" >>
 conj_tac >- suspend "effect" >>
 conj_tac >- suspend "registers" >>
 metis_tac[abi_decode_sim_trans]
QED

Resume deploy_ctor_register_one_actual[locals]:
 qpat_assum `ce' = ce with ce_vars := ce.ce_vars |+ (name,PtrVar (Var _) _)`
   (fn th => pure_once_rewrite_tac[th]) >>
 irule ctor_scratch_decode_bind_ptr >>
 conj_tac >- simp[] >>
 qexistsl [`initial.vs_alloca_next`, `entry`, `frag_ids sa st'`, `a`, `sa`,
   `n2w initial.vs_alloca_next : bytes32`] >>
 asm_rewrite_tac[] >>
 `initial.vs_alloca_next < dimword (:256)` by decide_tac >>
 simp[w2n_n2w] >> gnvs[]
QED

Resume deploy_ctor_register_one_actual[effect]:
 irule ctor_registered_alloc_decode_effect >>
 qexistsl [`a`, `st.cs_next_id`, `frag_ids st sa`, `initial.vs_alloca_next`,
   `frag_ids sa st'`, `type_memory_bytes ce' ty`] >>
 asm_rewrite_tac[] >> simp[frag_ids_def, SUBSET_DEF] >> decide_tac
QED

Resume deploy_ctor_register_one_actual[registers]:
 rpt strip_tac >>
 `not_fresh_at sa x` by
   (fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
 metis_tac[]
QED

Finalise deploy_ctor_register_one_actual

Theorem deploy_ctor_register_arg_prepare:
  compile_register_abi_arg ce name (is_word_type ty)
    (is_abi_dynamic ce.ce_struct_fields ty)
    (type_to_abi_dec_info ce.ce_struct_fields ce ty)
    (type_memory_bytes ce ty) off DLOAD (Lit (n2w data_size)) 0 st = (ce',st') /\
  local_ptrs_rel func ce [scope] initial /\ fresh_vars_wrt st initial /\
  fn_has_code st st' func /\
  (st.cs_blocks = st'.cs_blocks \/
    !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
      phi_prefix_length bb.bb_instructions = 0) /\
  alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
  (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
  ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
  initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?src before_alloc buf allocated prepared.
    compile_alloc_buffer (type_memory_bytes ce ty) before_alloc = (buf,allocated) /\
    compile_abi_decode_to_buf buf.buf_operand src DLOAD (Lit 0w) (Lit (n2w data_size))
      (type_to_abi_dec_info ce.ce_struct_fields ce ty) allocated = ((),st') /\
    ce' = (ce with ce_vars := ce.ce_vars |+
      (name,PtrVar buf.buf_operand (type_memory_bytes ce ty))) /\
    st.cs_next_id <= before_alloc.cs_next_id /\ st.cs_next_var <= before_alloc.cs_next_var /\
    before_alloc.cs_next_id < allocated.cs_next_id /\ before_alloc.cs_next_var <= allocated.cs_next_var /\
    allocated.cs_next_id <= st'.cs_next_id /\ allocated.cs_next_var <= st'.cs_next_var /\
    fn_has_code before_alloc allocated func /\ fn_has_code allocated st' func /\
    (allocated.cs_blocks = st'.cs_blocks \/
      !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
        phi_prefix_length bb.bb_instructions = 0) /\
    local_ptrs_rel func ce [scope] prepared /\ fresh_vars_wrt before_alloc prepared /\
    alloca_inv prepared /\ alloca_frontier_inv_from k ctx func site prepared /\
    (!aid. before_alloc.cs_next_id <= aid ==> FLOOKUP prepared.vs_allocas aid = NONE) /\
    eval_operand src prepared =
      SOME (if is_abi_dynamic ce.ce_struct_fields ty /\ ~is_word_type ty
            then abi_decode_load DLOAD (n2w off : bytes32) initial else n2w off) /\
    ~prepared.vs_halted /\ prepared.vs_current_bb = before_alloc.cs_current_bb /\
    prepared.vs_inst_idx = LENGTH before_alloc.cs_current_insts /\
    gas_path ctx func initial 0 (OK prepared) /\
    abi_decode_sim ctx func initial prepared /\
    abi_encoder_registered_effect {} [] initial prepared /\
    (!x w. not_fresh_at st x /\ lookup_var x initial = SOME w ==> lookup_var x prepared = SOME w) /\
    prepared.vs_memory = initial.vs_memory /\ prepared.vs_allocas = initial.vs_allocas /\
    prepared.vs_alloca_next = initial.vs_alloca_next /\
    prepared.vs_data_section = initial.vs_data_section /\
    prepared.vs_call_ctx = initial.vs_call_ctx /\ prepared.vs_labels = initial.vs_labels /\
    prepared.vs_gas_readings = initial.vs_gas_readings /\ prepared.vs_code = initial.vs_code /\
    prepared.vs_outcomes = initial.vs_outcomes /\ prepared.vs_tx_ctx = initial.vs_tx_ctx /\
    prepared.vs_block_ctx = initial.vs_block_ctx
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule ctor_arg_registration_phases >> strip_tac >>
  drule_all ctor_arg_address_code >> strip_tac >>
  `cs_extends before_alloc allocated` by
    metis_tac[compile_alloc_buffer_extends] >>
  `allocated.cs_blocks = before_alloc.cs_blocks` by
    gvs[compile_alloc_buffer_def, emit_op_def, comp_bind_def,
        comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def, emit_def] >>
  `cs_extends st allocated /\ allocated.cs_blocks = st.cs_blocks` by
    metis_tac[cs_extends_trans] >>
  `abi_decode_source_opcode DLOAD` by simp[abi_decode_source_opcode_def] >>
  drule_all compile_alloc_buffer_parts >> strip_tac >>
  `st.cs_next_id <= allocated.cs_next_id` by decide_tac >>
  `cs_extends allocated st'` by metis_tac[cs_extends_abi_decode] >>
  `fn_has_code st allocated func /\ fn_has_code allocated st' func /\
   fn_has_code st before_alloc func /\ fn_has_code before_alloc allocated func` by
    metis_tac[fn_has_code_split] >>
  `allocated.cs_next_id <= st'.cs_next_id` by
    (drule abi_decoder_to_buf_code >> simp[abi_decoder_code_def]) >>
  `allocated.cs_next_var <= st'.cs_next_var` by
    (drule abi_decoder_variable_counter >> simp[]) >>
  drule_all deploy_ctor_arg_address_gas_path >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  `prepared.vs_memory = initial.vs_memory /\ prepared.vs_allocas = initial.vs_allocas /\
   prepared.vs_alloca_next = initial.vs_alloca_next /\
   prepared.vs_data_section = initial.vs_data_section /\
   prepared.vs_call_ctx = initial.vs_call_ctx /\ prepared.vs_labels = initial.vs_labels /\
   prepared.vs_gas_readings = initial.vs_gas_readings /\ prepared.vs_code = initial.vs_code /\
   prepared.vs_outcomes = initial.vs_outcomes /\ prepared.vs_tx_ctx = initial.vs_tx_ctx /\
   prepared.vs_block_ctx = initial.vs_block_ctx` by
    (qpat_x_assum `_ with <|vs_vars := _; vs_inst_idx := _|> = initial` mp_tac >>
     simp[venom_state_component_equality]) >>
  `local_ptrs_rel func ce [scope] prepared` by
    (irule local_ptrs_rel_frame >> qexists_tac `initial` >> simp[] >>
     conj_tac
     >- (rpt strip_tac >>
         qpat_assum `local_ptrs_rel _ _ _ initial`
           (mp_tac o CONJUNCT1 o REWRITE_RULE [local_ptrs_rel_def]) >>
         disch_then (drule_at (Pat `FLOOKUP ce.ce_vars _ = SOME (PtrVar (Var p) _)`)) >>
         disch_then drule >> strip_tac >>
         `eval_operand (Var p) initial = SOME w` by simp[eval_operand_def] >>
         qpat_assum `fresh_vars_wrt st initial`
           (fn fresh => qpat_assum `eval_operand (Var p) initial = SOME w`
             (fn ev => mp_tac (MATCH_MP ctor_eval_operand_not_fresh (CONJ ev fresh)))) >>
         disch_then (qspec_then `p` mp_tac) >> simp[] >> strip_tac >> res_tac >> fs[]) >>
     rpt strip_tac >> fs[]) >>
  `alloca_inv prepared /\ alloca_frontier_inv_from k ctx func site prepared` by
    metis_tac[alloca_inv_fields, deploy_ctor_alloca_frontier_fields] >>
  `!aid. before_alloc.cs_next_id <= aid ==> FLOOKUP prepared.vs_allocas aid = NONE` by
    metis_tac[LESS_EQ_TRANS] >>
  qexistsl [`src`, `before_alloc`, `buf`, `allocated`, `prepared`] >>
  asm_rewrite_tac[] >> rpt conj_tac
  >- decide_tac >- decide_tac >> metis_tac[]
QED

Theorem deploy_ctor_prepared_member:
  i < LENGTH fargs /\ LENGTH avs = LENGTH fargs /\
  EL i fargs = (name,ty) /\
  atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
  encoded = enc (Tuple atys) (ListV avs) /\
  off = SUM (MAP abi_member_head_size (TAKE i atys)) /\
  LENGTH encoded < dimword (:256) /\
  mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
  abi_decoder_coherent ce env ce.ce_struct_fields ty tv /\
  eval_operand src prepared =
    SOME (if is_abi_dynamic ce.ce_struct_fields ty /\ ~is_word_type ty
          then abi_decode_load DLOAD (n2w off : bytes32) initial else n2w off) ==>
  ?sb. eval_operand src prepared = SOME (n2w sb) /\
    mem_bytes_at sb (LENGTH (enc (vyper_to_abi_type env ty) (EL i avs))) initial.vs_data_section =
      enc (vyper_to_abi_type env ty) (EL i avs) /\
    sb + LENGTH (enc (vyper_to_abi_type env ty) (EL i avs)) <= LENGTH encoded
Proof
  strip_tac >>
  `LENGTH atys = LENGTH fargs /\ EL i atys = vyper_to_abi_type env ty` by
    simp[vyper_to_abi_types_MAP, MAP_COMPOSE, EL_MAP] >>
  `i < LENGTH atys /\ LENGTH avs = LENGTH atys` by metis_tac[] >>
  mp_tac (Q.INST [`atys` |-> `atys`, `avs` |-> `avs`, `i` |-> `i`,
                  `encoded` |-> `encoded`, `initial` |-> `initial`]
    ctor_canonical_member_source) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule abi_decoder_coherent_header >>
  simp_tac bool_ss [abi_decoder_header_def] >> strip_tac >>
  qabbrev_tac `sb = abi_tuple_child_offset atys avs i` >>
  `eval_operand src prepared = SOME (n2w sb)` by
    (`is_dynamic (EL i atys) = is_abi_dynamic ce.ce_struct_fields ty` by simp[] >>
     qunabbrev_tac `sb` >>
     qpat_x_assum `atys = _` SUBST_ALL_TAC >>
     Cases_on `is_abi_dynamic ce.ce_struct_fields ty`
     >- (`~is_word_type ty` by metis_tac[ctor_word_type_static] >> fs[]) >>
     fs[]) >>
  qexists_tac `sb` >> asm_rewrite_tac[] >> metis_tac[]
QED

Theorem deploy_ctor_prepared_operand_after_alloc:
  eval_operand src prepared = SOME v /\ fresh_vars_wrt before_alloc prepared /\
  a.vs_labels = prepared.vs_labels /\
  (!x w. not_fresh_at before_alloc x /\ lookup_var x prepared = SOME w ==> lookup_var x a = SOME w) ==>
  eval_operand src a = eval_operand src prepared
Proof
  strip_tac >>
  Cases_on `src` >> simp_tac bool_ss [eval_operand_def]
     >- (qpat_assum `eval_operand (Var _) prepared = SOME v`
           (fn ev => qpat_assum `fresh_vars_wrt before_alloc prepared`
             (fn fresh => mp_tac (MATCH_MP ctor_eval_operand_not_fresh (CONJ ev fresh)))) >>
         disch_then (qspec_then `s` mp_tac) >> simp_tac (srw_ss()) [] >>
         strip_tac >>
         qpat_assum `eval_operand (Var s) prepared = SOME v`
           (assume_tac o REWRITE_RULE [eval_operand_def]) >>
         res_tac >> asm_rewrite_tac[]) >>
     asm_rewrite_tac[]
QED

Theorem deploy_ctor_register_arg_actual:
  !k ce env fargs avs atys encoded i name ty entry off data_size old
   ce' st st' ctx func site initial.
    i < LENGTH fargs /\ LENGTH avs = LENGTH fargs /\
    EL i fargs = (name,ty) /\
    atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
    encoded = enc (Tuple atys) (ListV avs) /\
    off = SUM (MAP abi_member_head_size (TAKE i atys)) /\
    LENGTH encoded < dimword (:256) /\
    mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
    (data_size = 0 \/ LENGTH encoded <= data_size /\ data_size < dimword (:256)) /\
    FLOOKUP ce.ce_vars name = SOME (MemLoc old (type_memory_bytes ce ty)) /\
    lookup_scopes name [scope] = SOME entry /\
    val_wf entry.type entry.value /\
    type_memory_size entry.type <= type_memory_bytes ce ty /\
    abi_decoder_coherent ce env ce.ce_struct_fields ty entry.type /\
    abi_decoder_metadata ce env ty entry.type
      (type_to_abi_dec_info ce.ce_struct_fields ce ty) (EL i avs) entry.value /\
    type_memory_bytes ce ty < dimword (:256) /\
    compile_register_abi_arg ce name (is_word_type ty)
      (is_abi_dynamic ce.ce_struct_fields ty)
      (type_to_abi_dec_info ce.ce_struct_fields ce ty)
      (type_memory_bytes ce ty) off DLOAD (Lit (n2w data_size)) 0 st = (ce',st') /\
    local_ptrs_rel func ce [scope] initial /\ fresh_vars_wrt st initial /\
    fn_has_code st st' func /\ fn_inst_ids_distinct func /\
    (st.cs_blocks = st'.cs_blocks \/
      !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
        phi_prefix_length bb.bb_instructions = 0) /\
    alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
    k + unit_alloca_budget ctx < dimword (:256) /\
    (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
    ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
    initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
    ?buf actual.
      ce' = ce with ce_vars := ce.ce_vars |+
        (name,PtrVar buf (type_memory_bytes ce ty)) /\
      local_ptrs_rel func ce' [scope] actual /\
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
      actual.vs_gas_readings = initial.vs_gas_readings /\ actual.vs_code = initial.vs_code
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all deploy_ctor_register_arg_prepare >>
  disch_then (qx_choose_then `src` (qx_choose_then `before_alloc`
    (qx_choose_then `buf` (qx_choose_then `allocated`
      (qx_choose_then `prepared` (map_every assume_tac o CONJUNCTS)))))) >>
  mp_tac (Q.INST [`st` |-> `before_alloc`, `sa` |-> `allocated`,
    `n` |-> `type_memory_bytes ce ty`, `buf` |-> `buf`, `func` |-> `func`,
    `ce` |-> `ce`, `scopes` |-> `[scope]`, `initial` |-> `prepared`,
    `k` |-> `k`, `ctx` |-> `ctx`, `site` |-> `site`]
    deploy_ctor_register_alloc_actual) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `a` (map_every assume_tac o CONJUNCTS)) >>
  suspend "decode"
QED

Resume deploy_ctor_register_arg_actual[decode]:
  drule_all deploy_ctor_prepared_member >>
  disch_then (qx_choose_then `sb` (map_every assume_tac o CONJUNCTS)) >>
  `eval_operand src a = eval_operand src prepared` by
    (irule deploy_ctor_prepared_operand_after_alloc >>
     simp[] >> qexists_tac `before_alloc` >> simp[]) >>
  `eval_operand src a = SOME (n2w sb)` by
    (qpat_assum `eval_operand src a = eval_operand src prepared`
      (fn eq => qpat_assum `eval_operand src prepared = SOME (n2w sb)`
        (ACCEPT_TAC o TRANS eq))) >>
  `eval_operand buf.buf_operand a = SOME (n2w initial.vs_alloca_next)` by
    simp[eval_operand_def] >>
  `!x. src = Var x \/ buf.buf_operand = Var x \/ Lit (n2w data_size) = Var x ==>
     not_fresh_at allocated x` by metis_tac[ctor_eval_operand_not_fresh, operand_distinct] >>
  `mem_bytes_at sb (LENGTH (enc (vyper_to_abi_type env ty) (EL i avs))) a.vs_data_section =
     enc (vyper_to_abi_type env ty) (EL i avs)` by metis_tac[] >>
  `sb + LENGTH (enc (vyper_to_abi_type env ty) (EL i avs)) <= LENGTH encoded` by metis_tac[] >>
  drule deploy_ctor_decode_buffer_old_prefix >>
  disch_then (drule_at (Pat `abi_decoder_metadata _ _ _ _ _ _ _`)) >>
  disch_then (drule_at (Pat `eval_operand src a = _`)) >>
  disch_then (drule_at (Pat `alloca_frontier_inv_from _ _ _ _ a`)) >>
  disch_then (qspec_then `sb` mp_tac) >>
  (impl_tac >-
    (asm_simp_tac bool_ss [LESS_EQ_REFL] >> conj_tac >- decide_tac >>
     conj_tac
     >- (Cases_on `data_size = 0` >- simp[] >>
         disj2_tac >> qexists_tac `data_size` >>
         `data_size < dimword (:256)` by metis_tac[] >>
         simp[eval_operand_def, w2n_n2w] >> decide_tac) >>
     qpat_assum `!x. src = Var x \/ _ ==> not_fresh_at allocated x` mp_tac >>
     simp[])) >>
  disch_then (qx_choose_then `actual` (map_every assume_tac o CONJUNCTS)) >>
  suspend "frame"
QED

Resume deploy_ctor_register_arg_actual[frame]:
  `abi_encoder_registered_effect (frag_ids st st') [] prepared actual` by
    (`frag_ids before_alloc allocated SUBSET frag_ids st st'` by
       (simp[frag_ids_def, SUBSET_DEF] >> decide_tac) >>
     `ctor_actual_sites func (frag_ids allocated st') SUBSET frag_ids st st'` by
       (irule SUBSET_TRANS >> qexists_tac `frag_ids allocated st'` >>
        simp[ctor_actual_sites_subset, frag_ids_def, SUBSET_DEF] >> decide_tac) >>
     `before_alloc.cs_next_id IN frag_ids st st'` by
       (simp[frag_ids_def] >> decide_tac) >>
     irule ctor_registered_alloc_decode_effect >>
     qexistsl [`a`, `before_alloc.cs_next_id`, `frag_ids before_alloc allocated`,
       `initial.vs_alloca_next`, `ctor_actual_sites func (frag_ids allocated st')`,
       `type_memory_bytes ce ty`] >>
     asm_rewrite_tac[]) >>
  `abi_encoder_registered_effect (frag_ids st st') [] initial prepared` by
    (irule abi_encoder_registered_effect_enlarge >>
     qexistsl [`{}:num set`, `[]:(num#num) list`] >> simp[]) >>
  `abi_encoder_registered_effect (frag_ids st st') [] initial actual` by
    metis_tac[abi_encoder_registered_effect_trans] >>
  `!aid. st'.cs_next_id <= aid ==> FLOOKUP actual.vs_allocas aid = NONE` by
    (gen_tac >> strip_tac >> irule deploy_ctor_effect_future_absent >>
     qexistsl [`frag_ids st st'`, `st'.cs_next_id`, `[]:(num#num) list`, `initial`] >>
     simp[frag_ids_def] >> rpt strip_tac >> res_tac >> simp[]) >>
  `value_has_type entry.type entry.value` by
    (qpat_x_assum `abi_decoder_metadata _ _ _ _ _ _ _` mp_tac >>
     simp[abi_decoder_metadata_def]) >>
  qexistsl [`buf.buf_operand`, `actual`] >> asm_rewrite_tac[] >>
  conj_tac >- suspend "locals" >>
  conj_tac >- suspend "registers" >>
  metis_tac[abi_decode_sim_trans]
QED

Resume deploy_ctor_register_arg_actual[locals]:
  qpat_assum `ce' = ce with ce_vars := ce.ce_vars |+ _` (fn th => pure_once_rewrite_tac[th]) >>
  asm_rewrite_tac[] >>
  irule ctor_scratch_decode_bind_ptr >>
  conj_tac >- simp[] >>
  qexistsl [`initial.vs_alloca_next`, `entry`, `frag_ids allocated st'`, `a`, `allocated`,
    `n2w initial.vs_alloca_next : bytes32`] >>
  asm_rewrite_tac[] >>
  `initial.vs_alloca_next < dimword (:256)` by decide_tac >>
  simp[w2n_n2w] >> gnvs[] >>
  qpat_assum `!nm b sz. local_region ce [scope] a nm b sz ==>
    loweringStateRelDefs$regions_disjoint _ _ b sz` mp_tac >>
  simp[loweringStateRelDefsTheory.regions_disjoint_def,
       venomMemDefsTheory.regions_disjoint_def]
QED

Resume deploy_ctor_register_arg_actual[registers]:
  rpt strip_tac >>
  `not_fresh_at before_alloc x /\ not_fresh_at allocated x` by
    (fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  metis_tac[]
QED

Finalise deploy_ctor_register_arg_actual

Theorem deploy_ctor_register_suffix_actual:
 !rest k ce0 vars env fargs avs atys encoded scope i data_size st ce st' ctx func site initial.
 rest = DROP i fargs /\ i <= LENGTH fargs /\
 ALL_DISTINCT (MAP FST rest) /\ LENGTH avs = LENGTH fargs /\
 atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
 encoded = enc (Tuple atys) (ListV avs) /\
 LENGTH encoded < dimword (:256) /\
 mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
 (data_size = 0 \/ LENGTH encoded <= data_size /\ data_size < dimword (:256)) /\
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
   (SUM (MAP abi_member_head_size (TAKE i atys))) data_size st = (ce,st') /\
 local_ptrs_rel func (ce0 with ce_vars := vars) [scope] initial /\ fresh_vars_wrt st initial /\
 fn_has_code st st' func /\ fn_inst_ids_distinct func /\
 (st.cs_blocks = st'.cs_blocks \/
   !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0) /\
 alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?actual.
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
 actual.vs_gas_readings = initial.vs_gas_readings /\ actual.vs_code = initial.vs_code
Proof
  Induct >- (rpt gen_tac >> strip_tac >>
    gvs[build_positional_args_def, compile_register_constructor_args_def, comp_return_def] >>
    qexists `initial` >> simp[abi_encoder_registered_effect_refl, abi_decode_sim_refl]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  PairCases_on `h` >>
  `i < LENGTH fargs` by
    (`LENGTH ((h0,h1)::rest) = LENGTH (DROP i fargs)` by metis_tac[] >>
     fs[LENGTH_DROP] >> decide_tac) >>
  `EL i fargs = (h0,h1) /\ rest = DROP (SUC i) fargs` by
    (qspecl_then [`fargs`, `i`] mp_tac DROP_EL_CONS >>
     (impl_tac >- simp[]) >>
     pure_rewrite_tac[GSYM ADD1] >>
     disch_then (fn th => qpat_assum `_::rest = DROP i fargs`
       (mp_tac o REWRITE_RULE [th])) >> simp[]) >>
  qpat_assum `!j. j < LENGTH fargs ==> _` (qspec_then `i` mp_tac) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choose_then `entry` (map_every assume_tac o CONJUNCTS)) >>
  qpat_x_assum `!k ce0 vars env fargs avs atys encoded scope i data_size st ce st' ctx func site initial. _`
    (mk_asm "suffix_ih") >>
  qpat_x_assum `EVERY (\a. ?off. _) (_::rest)` mp_tac >>
  SIMP_TAC pure_ss [EVERY_DEF, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  qpat_x_assum `EVERY _ (_::rest)` mp_tac >>
  SIMP_TAC pure_ss [EVERY_DEF, pairTheory.FST, pairTheory.SND] >> strip_tac >>
  `FLOOKUP (ce0 with ce_vars := vars).ce_vars h0 =
     SOME (MemLoc off (type_memory_bytes (ce0 with ce_vars := vars) h1))` by simp[] >>
  drule ctor_register_cons >>
  disch_then (fn th => qpat_x_assum `compile_register_constructor_args _ _ _ _ st = _`
    (mp_tac o PURE_REWRITE_RULE [SRULE[] th])) >>
  Cases_on `compile_register_abi_arg (ce0 with ce_vars := vars) h0 (is_word_type h1)
    (is_abi_dynamic ce0.ce_struct_fields h1)
    (type_to_abi_dec_info ce0.ce_struct_fields ce0 h1)
    (type_memory_bytes ce0 h1) (SUM (MAP abi_member_head_size (TAKE i atys)))
    DLOAD (Lit (n2w data_size)) 0 st` >>
  rename1 `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = (next,sd)` >>
  simp[IgnAsm `atys = _`, IgnAsm `rest = _`, comp_bind_def] >>
  strip_tac >>
  `compile_register_constructor_args (ce0 with ce_vars := vars)
    [build_positional_arg ce0 (h0,h1)]
    (SUM (MAP abi_member_head_size (TAKE i atys))) data_size st = (next,sd)` by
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
    (SUM (MAP abi_member_head_size (TAKE i atys))) DLOAD (Lit (n2w data_size)) 0 st = (next,sd)` by
    simp[IgnAsm `atys = _`] >>
  drule_at (Pat `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = _`) deploy_ctor_register_arg_actual >>
  disch_then (drule_at (Pat `EL _ _ = _`)) >>
  disch_then (drule_at (Pat `_ = enc _ _`)) >>
  disch_then (drule_at (Pat `local_ptrs_rel _ _ _ _`)) >>
  disch_then (drule_at (Pat `lookup_scopes _ _ = _`)) >>
  disch_then (drule_at (Pat `alloca_frontier_inv_from _ _ _ _ _`)) >>
  disch_then (qspecl_then [`env`, `off`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  disch_then (qx_choose_then `buf`
    (qx_choose_then `middle` (map_every assume_tac o CONJUNCTS))) >>
  suspend "recurse"
QED

Resume deploy_ctor_register_suffix_actual[recurse]:
  `LENGTH atys = LENGTH fargs /\ EL i atys = vyper_to_abi_type env h1` by
    simp[vyper_to_abi_types_MAP, MAP_COMPOSE, EL_MAP] >>
  `abi_embedded_static_size ce0.ce_struct_fields h1 = abi_member_head_size (EL i atys)` by
    (drule ctor_coherent_head_size >> simp[]) >>
  `SUM (MAP abi_member_head_size (TAKE (SUC i) atys)) =
    SUM (MAP abi_member_head_size (TAKE i atys)) +
    abi_embedded_static_size ce0.ce_struct_fields h1` by
    (irule EQ_TRANS >> irule_at Any ctor_canonical_offset_step >> simp[]) >>
  `EVERY (\a. ?off. FLOOKUP
     (vars |+ (h0,PtrVar buf (type_memory_bytes ce0 h1))) (FST a) =
     SOME (MemLoc off (type_memory_bytes ce0 (SND a)))) rest` by
    (qpat_assum `EVERY (\a. ?off. _) rest` mp_tac >>
     qpat_assum `ALL_DISTINCT (MAP FST (_::rest))` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[EVERY_MEM, MEM_MAP, FLOOKUP_UPDATE] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >>
     `FST a <> h0` by metis_tac[] >> simp[]) >>
  `next = ce0 with ce_vars := vars |+ (h0,PtrVar buf (type_memory_bytes ce0 h1))` by
    (qpat_x_assum `next = _` SUBST1_TAC >>
     simp[compile_env_component_equality]) >>
  `compile_register_constructor_args
    (ce0 with ce_vars := vars |+ (h0,PtrVar buf (type_memory_bytes ce0 h1)))
    (build_positional_args ce0 rest)
    (SUM (MAP abi_member_head_size (TAKE (SUC i) atys))) data_size sd = (ce,st')` by
    (qpat_assum `SUM (MAP abi_member_head_size (TAKE (SUC i) atys)) = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_assum `next = ce0 with ce_vars := vars |+ _`
       (fn next_eq =>
         qpat_assum `compile_register_constructor_args next _ _ _ sd = _`
           (ACCEPT_TAC o REWRITE_RULE [next_eq, ctor_positional_args_vars]))) >>
  `local_ptrs_rel func
    (ce0 with ce_vars := vars |+ (h0,PtrVar buf (type_memory_bytes ce0 h1)))
    [scope] middle` by
    (qpat_assum `next = ce0 with ce_vars := vars |+ _`
       (fn next_eq => qpat_assum `local_ptrs_rel func next _ middle`
         (ACCEPT_TAC o REWRITE_RULE [next_eq]))) >>
  `mem_bytes_at 0 (LENGTH encoded) middle.vs_data_section = encoded` by
    (qpat_assum `middle.vs_data_section = _` (fn th => pure_rewrite_tac[th]) >>
     first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (MAP FST rest)` by
    (qpat_assum `ALL_DISTINCT (MAP FST (_::rest))` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[MAP, ALL_DISTINCT]) >>
  asm "suffix_ih" (drule_at (Pat `compile_register_constructor_args _ _ _ _ _ = _`)) >>
  disch_then (drule_at (Pat `_ = DROP _ _`)) >>
  disch_then (drule_at (Pat `_ = enc _ _`)) >>
  disch_then (drule_at (Pat `local_ptrs_rel _ _ _ _`)) >>
  disch_then (drule_at (Pat `alloca_frontier_inv_from _ _ _ _ _`)) >>
  disch_then (qspec_then `env` mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> simp[])) >>
  disch_then (qx_choose_then `actual` (map_every assume_tac o CONJUNCTS)) >>
  asm_x "suffix_ih" kall_tac >>
  qexists `actual` >> asm_rewrite_tac[] >>
  conj_tac >- suspend "suffix_effect" >>
  conj_tac >- suspend "suffix_registers" >>
  metis_tac[abi_decode_sim_trans]
QED

Resume deploy_ctor_register_suffix_actual[suffix_effect]:
  irule abi_encoder_registered_effect_trans >> qexists `middle` >> conj_tac
  >- (irule abi_encoder_registered_effect_enlarge >>
      qexistsl [`frag_ids st sd`, `[]:(num#num) list`] >> simp[]) >>
  irule abi_encoder_registered_effect_enlarge >>
  qexistsl [`frag_ids sd st'`, `[]:(num#num) list`] >> simp[]
QED

Resume deploy_ctor_register_suffix_actual[suffix_registers]:
  rpt strip_tac >>
  `not_fresh_at sd x` by
    (fs[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  metis_tac[]
QED

Finalise deploy_ctor_register_suffix_actual

Theorem deploy_ctor_register_args_actual:
 !k ce0 env fargs avs atys encoded scope data_size st ce st' ctx func site initial.
 ALL_DISTINCT (MAP FST fargs) /\ LENGTH avs = LENGTH fargs /\
 atys = vyper_to_abi_types env (MAP SND fargs) /\ has_types atys avs /\
 encoded = enc (Tuple atys) (ListV avs) /\
 LENGTH encoded < dimword (:256) /\
 mem_bytes_at 0 (LENGTH encoded) initial.vs_data_section = encoded /\
 (data_size = 0 \/ LENGTH encoded <= data_size /\ data_size < dimword (:256)) /\
 EVERY (\a. ?off. FLOOKUP ce0.ce_vars (FST a) =
   SOME (MemLoc off (type_memory_bytes ce0 (SND a)))) fargs /\
 EVERY (\a. type_memory_bytes ce0 (SND a) < dimword (:256)) fargs /\
 (!i. i < LENGTH fargs ==>
   ?entry. lookup_scopes (FST (EL i fargs)) [scope] = SOME entry /\
     val_wf entry.type entry.value /\
     type_memory_size entry.type <= type_memory_bytes ce0 (SND (EL i fargs)) /\
     abi_decoder_coherent ce0 env ce0.ce_struct_fields
       (SND (EL i fargs)) entry.type /\
     abi_decoder_metadata ce0 env (SND (EL i fargs)) entry.type
       (type_to_abi_dec_info ce0.ce_struct_fields ce0 (SND (EL i fargs)))
       (EL i avs) entry.value) /\
 compile_register_constructor_args ce0 (build_positional_args ce0 fargs)
   0 data_size st = (ce,st') /\
 local_ptrs_rel func ce0 [scope] initial /\ fresh_vars_wrt st initial /\
 fn_has_code st st' func /\ fn_inst_ids_distinct func /\
 (st.cs_blocks = st'.cs_blocks \/
   !bb. lookup_block st'.cs_current_bb func.fn_blocks = SOME bb ==>
     phi_prefix_length bb.bb_instructions = 0) /\
 alloca_inv initial /\ alloca_frontier_inv_from k ctx func site initial /\
 k + unit_alloca_budget ctx < dimword (:256) /\
 (!aid. st.cs_next_id <= aid ==> FLOOKUP initial.vs_allocas aid = NONE) /\
 ~initial.vs_halted /\ initial.vs_current_bb = st.cs_current_bb /\
 initial.vs_inst_idx = LENGTH st.cs_current_insts ==>
 ?actual.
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
 actual.vs_gas_readings = initial.vs_gas_readings /\ actual.vs_code = initial.vs_code
Proof
 rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
 irule deploy_ctor_register_suffix_actual >> asm_rewrite_tac[] >>
 qexistsl [`atys`, `avs`, `ce0`, `data_size`, `encoded`, `env`, `fargs`, `0`, `fargs`,
   `ce0.ce_vars`] >> simp[]
QED
