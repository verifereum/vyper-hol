(* Compilation and common execution boundary before primitive-word decoding. *)
Theory defaultWordRegistrationPrelude
Ancestors calldataRegistrationExec moduleLowering compileEnv emitHelper
  finite_map words arithmetic ctorDeployMemoryRunPtrPrefixRegisterAlloc
  ctorDeployMemoryRunPtrPrefixRegisterAddress dispatchedDecoderTrace
  ctorDeployLoweringEntryRegisterRun ctorDeployMemoryRunMemEntryRegistration
  abiEncoderProps loweringHalt fragExec context abiDecoderReentry
  loweringStateRelDefs bodyPtrDefs venomState ptrDiscipline localPtrsProps
  ctorDeployLoweringEntryAllocation emitHelperProps venomInst venomExecSemantics
  slotCopyExecution exprLoweringProps rich_list allocaHistory
  defaultBytesRegistrationPrelude defaultBytesAddressPrelude
  ctorDeployMemoryRunMemEntryShiftedFrame
  allocaSiteResource[qualified,ignore_grammar] entryArgPtrs[qualified,ignore_grammar]

Theorem default_word_registration_split:
  compile_register_positional_args ce
    ((name,T,dyn,sz,info)::rest) off st = (cef,final) /\
  FLOOKUP ce.ce_vars name = SOME loc /\
  var_location_memory_size loc = SOME 32 /\
  (?c. info = DecPrimWord c) ==>
  ?buf head_st ce1 src allocated decoded.
    compile_alloc_buffer 32 head_st = (buf,allocated) /\
    ce1 = (ce with ce_vars := ce.ce_vars |+ (name,PtrVar buf.buf_operand 32)) /\
    emit_op ADD [Lit (n2w 4); Lit (n2w (off-4))] st = (src,head_st) /\
    compile_abi_decode_to_buf buf.buf_operand src CALLDATALOAD
      (Lit 0w) (Lit 0w) info allocated = ((),decoded) /\
    compile_register_positional_args ce1 rest (off+sz) decoded = (cef,final)
Proof
  strip_tac >>
  qpat_x_assum `compile_register_positional_args _ _ _ _ = _` mp_tac >>
  simp[Once compile_register_positional_args_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  qpat_assum `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o MATCH_MP entryArgPtrsTheory.compile_register_abi_arg_phases) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`buf`, `after_head`, `head`, `alloc_st`, `cs'`] >>
  asm_rewrite_tac[] >>
  `(ce with ce_vars := ce.ce_vars |+ (name,PtrVar buf.buf_operand 32)) =
    (ce with ce_vars updated_by (\m. m |+ (name,PtrVar buf.buf_operand 32)))` by
    simp[compile_env_component_equality] >>
  pop_assum (fn eq => pure_once_rewrite_tac [eq]) >>
  qpat_assum `cenv' = ce with ce_vars updated_by _` (fn eq =>
    qpat_assum `compile_register_positional_args cenv' _ _ _ = _`
      (ACCEPT_TAC o REWRITE_RULE [eq]))
QED

Theorem default_word_registration_prelude_footprint:
  emit_op ADD [Lit (n2w 4); Lit (n2w (off-4))] st = (src,head_st) /\
  compile_alloc_buffer 32 head_st = (buf,first) /\
  fn_has_code st first fn /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas head_st.cs_next_id = NONE /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size fn s <= w2n s.vs_initial_fmp) /\
  alloca_history fn s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?ready H u p.
    buf.buf_operand = Var p /\
    eval_operand (Var p) ready = SOME (n2w s.vs_alloca_next) /\
    eval_operand src ready = SOME ((n2w 4 + n2w (off-4)):bytes32) /\
    abi_decoder_operand_live first.cs_next_var (Var p) /\
    abi_decoder_operand_live first.cs_next_var src /\
    not_fresh_at first p /\ (!v. src = Var v ==> not_fresh_at first v) /\
    ptr_covers H u p ready 32 /\ op_taint u src = {} /\
    FLOOKUP ready.vs_allocas head_st.cs_next_id = SOME (s.vs_alloca_next,32) /\
    ready.vs_alloca_next = s.vs_alloca_next + 32 /\
    s.vs_alloca_next + 32 < dimword (:256) /\
    alloca_inv ready /\ alloca_frontier_inv_from k ctx fn site ready /\
    allocas_from lo ready /\ lo <= ready.vs_alloca_next /\
    alloca_history fn ready /\
    ~ready.vs_halted /\ ready.vs_current_bb = first.cs_current_bb /\
    ready.vs_inst_idx = LENGTH first.cs_current_insts /\
    ready = (s with <|vs_vars := ready.vs_vars;
      vs_allocas := ready.vs_allocas; vs_alloca_next := ready.vs_alloca_next;
      vs_inst_idx := LENGTH first.cs_current_insts|>) /\
    st.cs_next_id < first.cs_next_id /\ st.cs_next_var <= first.cs_next_var /\
    (!id. id <> head_st.cs_next_id ==> FLOOKUP ready.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
      eval_operand op ready = eval_operand op s) /\
    (!v. not_fresh_at st v ==> FLOOKUP H v = FLOOKUP G v /\
      op_taint u (Var v) = op_taint tn (Var v)) /\
    u.t_mem = tn.t_mem UNION
      {j | s.vs_alloca_next <= j /\ j < s.vs_alloca_next+32} /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    gas_path_mem ctx fn s 0 (OK ready) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK ready,H,u)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u ready) ==>
      !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s) /\
    (!v. ~not_fresh_at first v ==> lookup_var v ready = lookup_var v s)
Proof
  strip_tac >>
  drule prefix_register_address_emit_shape >> strip_tac >>
  `cs_extends head_st first` by metis_tac[compile_alloc_buffer_extends] >>
  drule_all fn_has_code_split >> strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all (Q.INST [`left` |-> `Lit 4w`, `right` |-> `Lit (n2w(off-4))`,
      `a` |-> `4w:bytes32`, `b` |-> `n2w(off-4):bytes32`]
     (SPEC_ALL default_bytes_scalar_add_boundary)
     |> SRULE [eval_operand_def, op_taint_def, op_prov_def]) >>
  disch_then (qspecl_then [`tn`, `PG`, `G`]
    (qx_choose_then `H0` (qx_choose_then `u0` strip_assume_tac))) >>
  qmatch_asmsub_abbrev_tac `gas_origin_ptr_path F _ _ _ (OK a,H0,u0)` >>
  `eval_operand src a = SOME (4w + n2w (off-4)) /\ op_taint u0 src = {}` by
    simp[Abbr `a`, eval_operand_def, update_var_def, lookup_var_def,
      FLOOKUP_UPDATE, op_taint_def] >>
  `a.vs_allocas = s.vs_allocas /\ a.vs_alloca_next = s.vs_alloca_next /\
    ~a.vs_halted /\ a.vs_current_bb = head_st.cs_current_bb /\
    a.vs_inst_idx = LENGTH head_st.cs_current_insts` by simp[Abbr `a`, update_var_def] >>
  `alloca_inv a` by metis_tac[alloca_inv_fields] >>
  `alloca_frontier_inv_from k ctx fn site a` by
    metis_tac[alloca_frontier_inv_from_frame] >>
  `allocas_from lo a` by
    (PURE_REWRITE_TAC [allocas_from_def] >>
     qpat_assum `a.vs_allocas = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `allocas_from lo s` (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
  `alloca_history fn a` by
    (`alloca_history fn (s with vs_inst_idx := SUC s.vs_inst_idx)` by
       (irule history_nonalloca_advance >> simp[] >>
        qpat_assum `fn_has_code st head_st fn`
          (mp_tac o REWRITE_RULE [fn_has_code_def]) >>
        simp[IS_PREFIX_APPEND] >> strip_tac >>
        rename1 `lookup_block st.cs_current_bb fn.fn_blocks = SOME bb` >>
        qexistsl [`bb`, `mk_inst st.cs_next_id ADD [Lit 4w; Lit (n2w (off-4))]
          [STRING #"%" (toString st.cs_next_var)]`] >>
        simp[get_instruction_def, listTheory.EL_APPEND_EQN, mk_inst_def]) >>
     irule alloca_history_frame >>
     qexists_tac `s with vs_inst_idx := SUC s.vs_inst_idx` >>
     simp[ADD1]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp a /\
    a.vs_alloca_next + pending_alloca_size fn a <= w2n a.vs_initial_fmp` by
    (qpat_assum `ctx_has_dalloca ctx ==> _ /\ _` mp_tac >>
     simp[NoAsms, Abbr `a`, allocas_below_fmp_def, pending_alloca_size_def,
       update_var_def] >> metis_tac[]) >>
  `32 < dimword (:256)` by simp[dimword_def] >>
  `lo <= a.vs_alloca_next /\ FLOOKUP a.vs_allocas head_st.cs_next_id = NONE` by
    (qpat_assum `a.vs_alloca_next = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `a.vs_allocas = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all default_registration_alloc_boundary >>
  disch_then (qspecl_then [`u0`, `PG`, `H0`]
    (qx_choose_then `ready` (qx_choose_then `H` (qx_choose_then `u`
     (qx_choose_then `p` strip_assume_tac))))) >>
  drule compile_alloc_buffer_parts >> strip_tac >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK ready,H,u)` by
    (rpt gen_tac >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (s,G,tn) _ _`
       (qspecl_then [`D`, `explicit`] assume_tac) >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (a,H0,u0) _ _`
       (qspecl_then [`D`, `explicit`] assume_tac) >>
     metis_tac[fragGasOriginPtrTheory.gas_origin_ptr_path_append, APPEND]) >>
  `gas_path_mem ctx fn s 0 (OK ready)` by
    (qpat_assum `!D explicit. gas_origin_ptr_path F _ _ _ (OK ready,H,u)`
       (qspecl_then [`ARB`, `ARB`] assume_tac) >>
     drule fragGasOriginPtrTheory.gas_origin_ptr_path_projections >> strip_tac >>
     drule fragGasOriginTheory.gas_origin_path_erase >>
     simp[fragGasModeTheory.gas_marked_path_def]) >>
  `!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u ready) ==>
       !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s` by
    metis_tac[] >>
  `src = Var (STRING #"%" (toString st.cs_next_var))` by simp[] >>
  `p <> STRING #"%" (toString st.cs_next_var)` by
    simp[ASCIInumbersTheory.toString_11] >>
  qexistsl [`ready`,`H`,`u`,`p`] >>
  pure_rewrite_tac[CONJ_ASSOC] >>
  reverse conj_tac >- suspend "fresh_frame" >>
  reverse conj_tac >- (first_assum ACCEPT_TAC) >>
  reverse conj_tac >- (first_assum ACCEPT_TAC) >>
  reverse conj_tac >- (first_assum ACCEPT_TAC) >>
  pure_rewrite_tac[GSYM CONJ_ASSOC] >>
  suspend "fields"
QED
Resume default_word_registration_prelude_footprint[fields]:
  simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
    not_fresh_at_def, ASCIInumbersTheory.toString_11] >>
  rpt conj_tac
  >~ [`eval_operand _ _ = SOME _`] >- suspend "source"
  >~ [`op_taint _ _ = {}`] >- suspend "source_taint"
  >~ [`FLOOKUP _ _ = SOME _`] >- suspend "state"
  >~ [`update_var _ _ _ with vs_inst_idx := _ = _`] >- suspend "state_frame"
  >- suspend "allocas"
  >- suspend "old_ops" >>
  suspend "old_ghost"
QED
Resume default_word_registration_prelude_footprint[source]:
  simp[Abbr `a`, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
    ASCIInumbersTheory.toString_11]
QED
Resume default_word_registration_prelude_footprint[source_taint]:
  qpat_assum `src = Var _` (fn eq =>
    qpat_assum `op_taint u0 src = {}` (mp_tac o PURE_REWRITE_RULE [eq])) >>
  simp[NoAsms, op_taint_def, FLOOKUP_UPDATE, ASCIInumbersTheory.toString_11]
QED
Resume default_word_registration_prelude_footprint[state_frame]:
  simp[Abbr `a`, update_var_def, venom_state_component_equality]
QED
Resume default_word_registration_prelude_footprint[allocas]:
  rpt strip_tac >> simp[update_var_def, FLOOKUP_UPDATE] >> fs[]
QED
Resume default_word_registration_prelude_footprint[old_ghost]:
  rpt strip_tac >>
  `v <> STRING #"%" (toString (st.cs_next_var+1))` by metis_tac[LESS_EQ_ADD] >>
  qpat_assum `!x. not_fresh_at st x ==> _` (qspec_then `v` mp_tac) >>
  simp[not_fresh_at_def, FLOOKUP_UPDATE, op_taint_def]
QED
Resume default_word_registration_prelude_footprint[old_ops]:
  Cases >> simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, eval_operand_def,
    Abbr `a`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  strip_tac >>
  rename1 `!n. st.cs_next_var <= n ==> x <> STRING #"%" (toString n)` >>
  `x <> p /\ x <> STRING #"%" (toString st.cs_next_var)` by
    (simp[] >> metis_tac[LESS_EQ_ADD, LESS_EQ_REFL]) >>
  fs[Abbr `a`, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED
Resume default_word_registration_prelude_footprint[state]:
  simp[update_var_def, FLOOKUP_UPDATE]
QED
Resume default_word_registration_prelude_footprint[fresh_frame]:
  rpt strip_tac >>
  `v <> STRING #"%" (toString (st.cs_next_var+1)) /\
    v <> STRING #"%" (toString st.cs_next_var)` by
    (fs[not_fresh_at_def, ASCIInumbersTheory.toString_11] >> decide_tac) >>
  simp[Abbr `a`, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED
Finalise default_word_registration_prelude_footprint

(* The common endpoint specialized to contexts without dynamic allocation. *)
Theorem default_word_registration_prelude:
  emit_op ADD [Lit (n2w 4); Lit (n2w (off-4))] st = (src,head_st) /\
  compile_alloc_buffer 32 head_st = (buf,first) /\
  fn_has_code st first fn /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas head_st.cs_next_id = NONE /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ ~ctx_has_dalloca ctx /\
  alloca_history fn s /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?ready H u p.
    buf.buf_operand = Var p /\
    eval_operand (Var p) ready = SOME (n2w s.vs_alloca_next) /\
    eval_operand src ready = SOME ((n2w 4 + n2w (off-4)):bytes32) /\
    abi_decoder_operand_live first.cs_next_var (Var p) /\
    abi_decoder_operand_live first.cs_next_var src /\
    not_fresh_at first p /\ (!v. src = Var v ==> not_fresh_at first v) /\
    ptr_covers H u p ready 32 /\ op_taint u src = {} /\
    FLOOKUP ready.vs_allocas head_st.cs_next_id = SOME (s.vs_alloca_next,32) /\
    ready.vs_alloca_next = s.vs_alloca_next + 32 /\
    s.vs_alloca_next + 32 < dimword (:256) /\
    alloca_inv ready /\ alloca_frontier_inv_from k ctx fn site ready /\
    allocas_from lo ready /\ lo <= ready.vs_alloca_next /\
    alloca_history fn ready /\
    ~ready.vs_halted /\ ready.vs_current_bb = first.cs_current_bb /\
    ready.vs_inst_idx = LENGTH first.cs_current_insts /\
    ready = (s with <|vs_vars := ready.vs_vars;
      vs_allocas := ready.vs_allocas; vs_alloca_next := ready.vs_alloca_next;
      vs_inst_idx := LENGTH first.cs_current_insts|>) /\
    st.cs_next_id < first.cs_next_id /\ st.cs_next_var <= first.cs_next_var /\
    (!id. id <> head_st.cs_next_id ==> FLOOKUP ready.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
      eval_operand op ready = eval_operand op s) /\
    (!v. not_fresh_at st v ==> FLOOKUP H v = FLOOKUP G v /\
      op_taint u (Var v) = op_taint tn (Var v)) /\
    u.t_mem = tn.t_mem UNION
      {j | s.vs_alloca_next <= j /\ j < s.vs_alloca_next+32} /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    gas_path_mem ctx fn s 0 (OK ready) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK ready,H,u)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u ready) ==>
      !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size fn s <= w2n s.vs_initial_fmp` by simp[] >>
  drule_all default_word_registration_prelude_footprint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >>
  qexistsl [`ready`,`H`,`u`,`p`] >> simp[]
QED
