(* Actual guarded dynamic positional-registration compilation boundary. *)
Theory defaultBytesRegistrationPrelude
Ancestors calldataRegistrationExec moduleLowering compileEnv emitHelper finite_map
  ctorDeployMemoryRunPtrPrefixRegisterAlloc ctorDeployMemoryRunPtrPrefixRegisterAddress
  fragGasOriginPtr ptrSafeRun ptrDiscipline venomState venomExecSemantics venomInst
  codegenRel contextCodegenRel unitTransformDefs words list arithmetic
  exprLoweringProps fragExec context
  ctorDeployLoweringEntryRegisterRun ctorDeployMemoryRunMemEntryRegistration
  abiDecoderReentry freshWrites bodyPtrDefs localPtrsProps allocaFrontierBound
  entryDispatchPtr abiDecoderGuard emitHelperProps defaultBytesAddressPrelude
  defaultBytesGuardPrelude loweringShapeDefs loweringStateRelDefs loweringHalt
  allocaHistory ctorDeployMemoryRunMemEntryShiftedFrame
  decoderOriginAllocationFrame entryArgPtrs[qualified,ignore_grammar]

Theorem default_bytes_registration_split:
  compile_register_positional_args ce
    ((name,F,T,sz,DecBytestring maxn)::rest) off st = (cef,final) /\
  FLOOKUP ce.ce_vars name = SOME loc /\
  var_location_memory_size loc = SOME cap ==>
  ?buf allocated ce1 head after_head offset after_load src after_src before_alloc decoded.
    compile_alloc_buffer cap before_alloc = (buf,allocated) /\
    ce1 = (ce with ce_vars := ce.ce_vars |+ (name,PtrVar buf.buf_operand cap)) /\
    emit_op ADD [Lit (n2w 4); Lit (n2w (off-4))] st = (head,after_head) /\
    emit_op CALLDATALOAD [head] after_head = (offset,after_load) /\
    emit_op ADD [Lit (n2w 4);offset] after_load = (src,after_src) /\
    compile_abi_arg_ptr_guard CALLDATALOAD src (Lit 4w) after_src = ((),before_alloc) /\
    compile_abi_decode_to_buf buf.buf_operand src CALLDATALOAD (Lit 0w) (Lit 0w)
      (DecBytestring maxn) allocated = ((),decoded) /\
    compile_register_positional_args ce1 rest (off+sz) decoded = (cef,final)
Proof
  strip_tac >>
  qpat_x_assum `compile_register_positional_args _ _ _ _ = _` mp_tac >>
  simp[Once compile_register_positional_args_def, comp_bind_def] >>
  pairarg_tac >> simp[] >> strip_tac >>
  qpat_assum `compile_register_abi_arg _ _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o MATCH_MP entryArgPtrsTheory.compile_register_abi_arg_phases) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`buf`, `alloc_st`, `head`, `after_head`, `offset`, `after_load`, `src`, `after_src`, `before_alloc`, `cs'`] >>
  asm_rewrite_tac[] >>
  `(ce with ce_vars := ce.ce_vars |+ (name,PtrVar buf.buf_operand cap)) =
    (ce with ce_vars updated_by (\m. m |+ (name,PtrVar buf.buf_operand cap)))` by
    simp[compile_env_component_equality] >>
  pop_assum (fn eq => pure_once_rewrite_tac [eq]) >>
  qpat_assum `cenv' = ce with ce_vars updated_by _` (fn eq =>
    qpat_assum `compile_register_positional_args cenv' _ _ _ = _`
      (ACCEPT_TAC o REWRITE_RULE [eq]))
QED

(* Capacity-polymorphic allocation origin, without a source-state invariant. *)
Theorem default_bytes_alloc_origin:
  compile_alloc_buffer cap st = (buf,allocated) /\
  fn_has_code st allocated fn /\
  FLOOKUP s.vs_allocas st.cs_next_id = NONE /\ cap < dimword (:256) /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size fn s <= w2n s.vs_initial_fmp) /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  !D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK ((update_var (STRING #"%" (toString st.cs_next_var)) (n2w s.vs_alloca_next)
      (s with <|vs_allocas := s.vs_allocas |+ (st.cs_next_id,(s.vs_alloca_next,cap));
        vs_alloca_next := s.vs_alloca_next+cap|>))
      with vs_inst_idx := LENGTH allocated.cs_current_insts),
     G |+ (STRING #"%" (toString st.cs_next_var),(s.vs_alloca_next,cap)),
     tn with <|t_var := tn.t_var |+ (STRING #"%" (toString st.cs_next_var),{});
       t_mem := tn.t_mem UNION {j | s.vs_alloca_next <= j /\
         j < s.vs_alloca_next+cap}|>)
Proof
  strip_tac >> rpt gen_tac >>
  `emit_op ALLOCA [Lit (n2w cap)] st = (buf.buf_operand,allocated)` by
    (gvs[compile_alloc_buffer_def, comp_bind_def, comp_return_def] >>
     pairarg_tac >> gvs[]) >>
  irule prefix_register_address_emit_origin >> simp[] >>
  qexistsl_tac [`ALLOCA`,`[Lit (n2w cap)]`,`buf.buf_operand`,`st`] >>
  drule_all prefix_register_alloc_pair >>
  disch_then (qspecl_then [`STRING #"%" (toString st.cs_next_var)`,
    `tn`,`0`,`PG`,`G`,`D`] mp_tac) >>
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  simp[run_inst_seq_def, mk_inst_def, is_terminator_def,
    inst_mem_below_frontier_def, source_memory_read_ranges_def,
    source_memory_write_ranges_def]
QED

Theorem default_registration_alloc_boundary:
  compile_alloc_buffer cap st = (buf,allocated) /\
  fn_has_code st allocated fn /\ cap < dimword (:256) /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas st.cs_next_id = NONE /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size fn s <= w2n s.vs_initial_fmp) /\
  alloca_history fn s /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?a H u p.
    a = (update_var p (n2w s.vs_alloca_next)
      (s with <|vs_allocas := s.vs_allocas |+ (st.cs_next_id,(s.vs_alloca_next,cap));
        vs_alloca_next := s.vs_alloca_next+cap|>))
      with vs_inst_idx := LENGTH allocated.cs_current_insts /\
    p = STRING #"%" (toString st.cs_next_var) /\ buf.buf_operand = Var p /\
    H = G |+ (p,(s.vs_alloca_next,cap)) /\
    u = tn with <|t_var := tn.t_var |+ (p,{});
      t_mem := tn.t_mem UNION {j | s.vs_alloca_next <= j /\
        j < s.vs_alloca_next+cap}|> /\
    eval_operand (Var p) a = SOME (n2w s.vs_alloca_next) /\
    ptr_covers H u p a cap /\
    abi_decoder_operand_live allocated.cs_next_var (Var p) /\
    not_fresh_at allocated p /\
    alloca_inv a /\ alloca_frontier_inv_from k ctx fn site a /\
    s.vs_alloca_next+cap < dimword (:256) /\
    allocas_from lo a /\ lo <= a.vs_alloca_next /\ alloca_history fn a /\
    ~a.vs_halted /\ a.vs_current_bb = allocated.cs_current_bb /\
    a.vs_inst_idx = LENGTH allocated.cs_current_insts /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp a) /\
    gas_path_mem ctx fn s 0 (OK a) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK a,H,u)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u a) ==>
      !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >>
  drule_all deploy_ctor_register_alloc_run >> strip_tac >>
  drule compile_alloc_buffer_parts >> strip_tac >>
  qabbrev_tac `p = STRING #"%" (toString st.cs_next_var)` >>
  qabbrev_tac `H = G |+ (p,(s.vs_alloca_next,cap))` >>
  qabbrev_tac `u = tn with <|t_var := tn.t_var |+ (p,{});
      t_mem := tn.t_mem UNION {j | s.vs_alloca_next <= j /\
        j < s.vs_alloca_next+cap}|>` >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) [] (OK a,H,u)` by
    (drule_all default_bytes_alloc_origin >>
     disch_then (qspecl_then [`tn`, `PG`, `G`] mp_tac) >>
     qpat_assum `a = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp_tac bool_ss [Abbr `H`, Abbr `u`, Abbr `p`]) >>
  `gas_path_mem ctx fn s 0 (OK a) /\ alloca_history fn a` by
    (mp_tac (Q.INST [`n` |-> `cap`, `st` |-> `st`, `buf` |-> `buf`,
        `sa` |-> `allocated`, `func` |-> `fn`, `initial` |-> `s`, `ctx` |-> `ctx`,
        `raw` |-> `update_var (STRING #"%" (toString st.cs_next_var))
          (n2w s.vs_alloca_next) (s with <|vs_allocas :=
            s.vs_allocas |+ (st.cs_next_id,(s.vs_alloca_next,cap));
            vs_alloca_next := s.vs_alloca_next+cap|>)`] ctor_checked_alloc_buffer_edge) >>
     qpat_assum `a = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp[Abbr `p`]) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp a` by
    (`a.vs_fmp = s.vs_fmp` by simp[update_var_def] >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ _ _ _`
       (qspecl_then [`ARB`, `ARB`] assume_tac) >>
     metis_tac[decoder_origin_path_room]) >>
  `!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u a) ==>
    !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s` by
    (gen_tac >>
     drule_all prefix_register_alloc_run_continuation >>
     simp_tac bool_ss [LET_THM] >>
     disch_then (qspecl_then [`tn`, `PG`, `G`, `D`] mp_tac) >>
     qpat_assum `a = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp_tac bool_ss [Abbr `H`, Abbr `u`, Abbr `p`]) >>
  `allocas_from lo a` by
    (simp[allocas_from_def, update_var_def, FLOOKUP_UPDATE] >>
     rpt gen_tac >> IF_CASES_TAC >> simp[] >>
     qpat_assum `allocas_from lo s` (mp_tac o REWRITE_RULE [allocas_from_def]) >>
     disch_then (qspecl_then [`aid`, `b`, `sz`] ACCEPT_TAC)) >>
  qexistsl [`a`, `H`, `u`, `p`] >>
  asm_rewrite_tac[] >>
  simp[Abbr `p`, not_fresh_at_def, abi_decoder_operand_live_def,
    abi_decoder_older_vars_def, ASCIInumbersTheory.toString_11,
    update_var_def, eval_operand_def, lookup_var_def, FLOOKUP_UPDATE,
    Abbr `H`, Abbr `u`, ptr_covers_def, op_taint_def] >>
  `s.vs_alloca_next < dimword (:256)` by decide_tac >>
  simp[w2n_n2w]
QED

Theorem default_bytes_registration_prelude_footprint:
  emit_op ADD [Lit 4w; Lit (n2w (off-4))] st = (head,after_head) /\
  emit_op CALLDATALOAD [head] after_head = (offset,after_load) /\
  emit_op ADD [Lit 4w;offset] after_load = (src,after_src) /\
  compile_abi_arg_ptr_guard CALLDATALOAD src (Lit 4w) after_src = ((),before_alloc) /\
  compile_alloc_buffer cap before_alloc = (buf,first) /\
  0 < cap /\ cap < dimword (:256) /\ fn_has_code st first fn /\
  4 <= w2n ((4w + abi_decode_load CALLDATALOAD ((4w+n2w(off-4)):bytes32) s):bytes32) /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas before_alloc.cs_next_id = NONE /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size fn s <= w2n s.vs_initial_fmp) /\
  alloca_history fn s /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?ready H u p.
    buf.buf_operand = Var p /\
    eval_operand (Var p) ready = SOME (n2w s.vs_alloca_next) /\
    eval_operand src ready = SOME ((4w + abi_decode_load CALLDATALOAD
      ((4w+n2w(off-4)):bytes32) s):bytes32) /\
    abi_decoder_operand_live first.cs_next_var (Var p) /\
    abi_decoder_operand_live first.cs_next_var src /\
    not_fresh_at first p /\ (!v. src = Var v ==> not_fresh_at first v) /\
    ptr_covers H u p ready cap /\ op_taint u src = {} /\ op_prov H src = NONE /\
    FLOOKUP ready.vs_allocas before_alloc.cs_next_id = SOME (s.vs_alloca_next,cap) /\
    ready.vs_alloca_next = s.vs_alloca_next+cap /\
    s.vs_alloca_next+cap < dimword (:256) /\
    alloca_inv ready /\ alloca_frontier_inv_from k ctx fn site ready /\
    allocas_from lo ready /\ lo <= ready.vs_alloca_next /\ alloca_history fn ready /\
    ~ready.vs_halted /\ ready.vs_current_bb = first.cs_current_bb /\
    ready.vs_inst_idx = LENGTH first.cs_current_insts /\
    ready = (s with <|vs_vars := ready.vs_vars; vs_allocas := ready.vs_allocas;
      vs_alloca_next := ready.vs_alloca_next;
      vs_inst_idx := LENGTH first.cs_current_insts|>) /\
    st.cs_next_id < first.cs_next_id /\ st.cs_next_var <= first.cs_next_var /\
    (!id. id <> before_alloc.cs_next_id ==> FLOOKUP ready.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
      eval_operand op ready = eval_operand op s) /\
    (!v. not_fresh_at st v ==> FLOOKUP H v = FLOOKUP G v /\
      op_taint u (Var v) = op_taint tn (Var v)) /\
    u.t_mem = tn.t_mem UNION {j | s.vs_alloca_next <= j /\ j < s.vs_alloca_next+cap} /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    gas_path_mem ctx fn s 0 (OK ready) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK ready,H,u)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u ready) ==>
      !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s) /\
    (!v. ~not_fresh_at first v ==> lookup_var v ready = lookup_var v s) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp ready)
Proof
  strip_tac >>
  drule_all default_bytes_address_shape >> strip_tac >>
  drule default_bytes_guard_shape >> strip_tac >>
  `cs_extends st after_src /\ cs_extends after_src before_alloc` by
    (fs[same_blocks_def, inst_extends_def] >>
     simp[cs_extends_def] >> conj_tac >> qexists_tac `[]` >> simp[]) >>
  `cs_extends before_alloc first` by metis_tac[compile_alloc_buffer_extends] >>
  `fn_has_code st after_src fn /\ fn_has_code after_src before_alloc fn /\
    fn_has_code before_alloc first fn` by
    metis_tac[fn_has_code_split, cs_extends_trans] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all default_bytes_address_joint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] (qx_choose_then `a`
    (qx_choose_then `H0` (qx_choose_then `u0` strip_assume_tac)))) >>
  drule_all default_bytes_address_memory >>
  disch_then (qspec_then `ctx` (qx_choose_then `address` strip_assume_tac)) >>
  `a = address with vs_inst_idx := LENGTH after_src.cs_current_insts` by
    (`raw = address` by
       (qpat_assum `run_inst_seq _ s = OK raw` (fn eq =>
          qpat_assum `run_inst_seq _ s = OK address` (mp_tac o PURE_REWRITE_RULE [eq])) >>
        simp[NoAsms]) >>
     metis_tac[]) >>
  `alloca_history fn a` by metis_tac[] >>
  `allocas_from lo a /\ (ctx_has_dalloca ctx ==> allocas_below_fmp a)` by
    (qpat_assum `a = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     qpat_assum `allocas_from lo s` mp_tac >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` mp_tac >>
     simp[NoAsms, allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  `abi_decoder_operand_live after_src.cs_next_var src` by
    simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def,
      ASCIInumbersTheory.toString_11] >>
  drule_all default_bytes_guard_prelude >>
  disch_then (qspec_then `PG` (qx_choose_then `guarded`
    (qx_choose_then `H1` (qx_choose_then `u1` strip_assume_tac)))) >>
  `guarded = s with <|vs_vars := guarded.vs_vars;
    vs_inst_idx := LENGTH before_alloc.cs_current_insts|>` by
    (qpat_assum `guarded = a with <|vs_vars := _; vs_inst_idx := _|>`
       (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     qpat_assum `a = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     simp[venom_state_component_equality]) >>
  `guarded.vs_allocas = s.vs_allocas /\ guarded.vs_alloca_next = s.vs_alloca_next` by
    (qpat_assum `guarded = s with <|vs_vars := _; vs_inst_idx := _|>`
      (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> simp[]) >>
  `alloca_inv guarded` by metis_tac[alloca_inv_fields] >>
  `alloca_frontier_inv_from k ctx fn site guarded` by
    metis_tac[alloca_frontier_inv_from_frame] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp guarded /\
    guarded.vs_alloca_next + pending_alloca_size fn guarded <= w2n guarded.vs_initial_fmp` by
    (qpat_assum `guarded = s with <|vs_vars := _; vs_inst_idx := _|>`
       (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
     qpat_assum `ctx_has_dalloca ctx ==> _ /\ _` mp_tac >>
     simp[NoAsms, allocas_below_fmp_def, pending_alloca_size_def] >> metis_tac[]) >>
  `lo <= guarded.vs_alloca_next /\ FLOOKUP guarded.vs_allocas before_alloc.cs_next_id = NONE` by
    (qpat_assum `guarded.vs_allocas = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     qpat_assum `guarded.vs_alloca_next = _` (fn eq => PURE_REWRITE_TAC [eq]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all default_registration_alloc_boundary >>
  disch_then (qspecl_then [`u1`, `PG`, `H1`] (qx_choose_then `ready`
    (qx_choose_then `H` (qx_choose_then `u` (qx_choose_then `p` strip_assume_tac))))) >>
  drule compile_alloc_buffer_parts >> strip_tac >>
  `p <> "%" ++ toString (st.cs_next_var+2)` by
    simp[ASCIInumbersTheory.toString_11] >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s,G,tn) [] (OK ready,H,u)` by
    (rpt gen_tac >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (s,G,tn) _ _`
       (qspecl_then [`D`, `explicit`] assume_tac) >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (a,H0,u0) _ _`
       (qspecl_then [`D`, `explicit`] assume_tac) >>
     qpat_assum `!D explicit. gas_origin_ptr_path F _ (guarded,H1,u1) _ _`
       (qspecl_then [`D`, `explicit`] assume_tac) >>
     metis_tac[gas_origin_ptr_path_append, APPEND]) >>
  `gas_path_mem ctx fn s 0 (OK ready)` by
    metis_tac[fragGasPathMemTheory.gas_path_mem_then, ADD] >>
  `!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG H u ready) ==>
       !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s` by metis_tac[] >>
  qexistsl [`ready`,`H`,`u`,`p`] >>
  pure_rewrite_tac[CONJ_ASSOC] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- suspend "fresh_frame" >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  pure_rewrite_tac[GSYM CONJ_ASSOC] >> suspend "fields"
QED
Resume default_bytes_registration_prelude_footprint[fields]:
  simp[abi_decoder_operand_live_def, abi_decoder_older_vars_def, not_fresh_at_def,
    ASCIInumbersTheory.toString_11] >>
  rpt conj_tac
  >~ [`eval_operand _ _ = SOME _`] >- suspend "source"
  >~ [`op_taint _ _ = {}`] >- suspend "source_taint"
  >~ [`op_prov _ _ = NONE`] >- suspend "source_prov"
  >~ [`FLOOKUP _ _ = SOME _`] >- suspend "allocation"
  >~ [`update_var _ _ _ with vs_inst_idx := _ = _`] >- suspend "state_frame"
  >- suspend "allocas"
  >- suspend "old_ops" >>
  suspend "old_ghost"
QED
Resume default_bytes_registration_prelude_footprint[source]:
  qpat_assum `src = Var _` (fn eq =>
    qpat_assum `eval_operand src guarded = SOME _` (mp_tac o PURE_REWRITE_RULE [eq])) >>
  simp[NoAsms, eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
    ASCIInumbersTheory.toString_11]
QED
Resume default_bytes_registration_prelude_footprint[source_taint]:
  qpat_assum `src = Var _` (fn eq =>
    qpat_assum `op_taint u1 src = {}` (mp_tac o PURE_REWRITE_RULE [eq])) >>
  simp[NoAsms, op_taint_def, FLOOKUP_UPDATE, ASCIInumbersTheory.toString_11]
QED
Resume default_bytes_registration_prelude_footprint[source_prov]:
  qpat_assum `src = Var _` (fn eq =>
    qpat_assum `op_prov H1 src = NONE` (mp_tac o PURE_REWRITE_RULE [eq])) >>
  simp[NoAsms, op_prov_def, FLOOKUP_UPDATE, ASCIInumbersTheory.toString_11]
QED
Resume default_bytes_registration_prelude_footprint[allocation]:
  simp[update_var_def, FLOOKUP_UPDATE]
QED
Resume default_bytes_registration_prelude_footprint[state_frame]:
  qpat_assum `guarded = s with <|vs_vars := _; vs_inst_idx := _|>`
    (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
  simp[update_var_def, venom_state_component_equality]
QED
Resume default_bytes_registration_prelude_footprint[allocas]:
  rpt strip_tac >> simp[update_var_def, FLOOKUP_UPDATE] >> fs[]
QED
Resume default_bytes_registration_prelude_footprint[old_ops]:
  Cases >> simp[eval_operand_def, abi_decoder_operand_live_def, abi_decoder_older_vars_def,
    lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  strip_tac >>
  rename1 `!n. st.cs_next_var <= n ==> x <> STRING #"%" (toString n)` >>
  `not_fresh_at st x /\ abi_decoder_operand_live after_src.cs_next_var (Var x) /\
    x <> "%" ++ toString (st.cs_next_var+3+2)` by
    (simp[not_fresh_at_def, abi_decoder_operand_live_def, abi_decoder_older_vars_def] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  qpat_assum `!op. abi_decoder_operand_live after_src.cs_next_var op ==> _`
    (qspec_then `Var x` mp_tac) >>
  qpat_assum `!v. not_fresh_at st v ==> _` (qspec_then `x` mp_tac) >>
  fs[eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED
Resume default_bytes_registration_prelude_footprint[old_ghost]:
  rpt strip_tac >>
  `not_fresh_at st v /\ not_fresh_at after_src v /\
    v <> "%" ++ toString (st.cs_next_var+3+2)` by
    (simp[not_fresh_at_def] >> rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  `FLOOKUP H1 v = FLOOKUP G v /\ op_taint u1 (Var v) = op_taint tn (Var v)` by
    (qpat_assum `!v. not_fresh_at after_src v ==> _` (qspec_then `v` mp_tac) >>
     qpat_assum `!v. not_fresh_at st v ==> _` (qspec_then `v` mp_tac) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  simp[op_taint_def, FLOOKUP_UPDATE] >>
  qpat_assum `op_taint u1 (Var v) = _` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_taint_def])
QED
Resume default_bytes_registration_prelude_footprint[fresh_frame]:
  rpt strip_tac >>
  `!n. st.cs_next_var <= n /\ n < first.cs_next_var ==>
     v <> STRING #"%" (toString n)` by
    (simp[not_fresh_at_def] >> rpt strip_tac >> fs[not_fresh_at_def] >> metis_tac[]) >>
  `v <> STRING #"%" (toString st.cs_next_var) /\
   v <> STRING #"%" (toString (st.cs_next_var+1)) /\
   v <> STRING #"%" (toString (st.cs_next_var+2)) /\
   v <> STRING #"%" (toString (st.cs_next_var+3)) /\
   v <> STRING #"%" (toString (st.cs_next_var+4)) /\
   v <> STRING #"%" (toString (st.cs_next_var+5))` by
    (rpt conj_tac >> first_x_assum irule >> simp[]) >>
  qpat_assum `ready = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
  qpat_assum `guarded = update_var _ _ _ with vs_inst_idx := _`
    (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
  qpat_assum `a = address with vs_inst_idx := _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
  qpat_assum `address = update_var _ _ _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED
Finalise default_bytes_registration_prelude_footprint

Theorem default_bytes_registration_prelude:
  emit_op ADD [Lit 4w; Lit (n2w (off-4))] st = (head,after_head) /\
  emit_op CALLDATALOAD [head] after_head = (offset,after_load) /\
  emit_op ADD [Lit 4w;offset] after_load = (src,after_src) /\
  compile_abi_arg_ptr_guard CALLDATALOAD src (Lit 4w) after_src = ((),before_alloc) /\
  compile_alloc_buffer cap before_alloc = (buf,first) /\
  0 < cap /\ cap < dimword (:256) /\ fn_has_code st first fn /\
  4 <= w2n ((4w + abi_decode_load CALLDATALOAD ((4w+n2w(off-4)):bytes32) s):bytes32) /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas before_alloc.cs_next_id = NONE /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ ~ctx_has_dalloca ctx /\
  alloca_history fn s /\ ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts ==>
  ?ready H u p.
    buf.buf_operand = Var p /\
    eval_operand (Var p) ready = SOME (n2w s.vs_alloca_next) /\
    eval_operand src ready = SOME ((4w + abi_decode_load CALLDATALOAD
      ((4w+n2w(off-4)):bytes32) s):bytes32) /\
    abi_decoder_operand_live first.cs_next_var (Var p) /\
    abi_decoder_operand_live first.cs_next_var src /\
    not_fresh_at first p /\ (!v. src = Var v ==> not_fresh_at first v) /\
    ptr_covers H u p ready cap /\ op_taint u src = {} /\ op_prov H src = NONE /\
    FLOOKUP ready.vs_allocas before_alloc.cs_next_id = SOME (s.vs_alloca_next,cap) /\
    ready.vs_alloca_next = s.vs_alloca_next+cap /\
    s.vs_alloca_next+cap < dimword (:256) /\
    alloca_inv ready /\ alloca_frontier_inv_from k ctx fn site ready /\
    allocas_from lo ready /\ lo <= ready.vs_alloca_next /\ alloca_history fn ready /\
    ~ready.vs_halted /\ ready.vs_current_bb = first.cs_current_bb /\
    ready.vs_inst_idx = LENGTH first.cs_current_insts /\
    ready = (s with <|vs_vars := ready.vs_vars; vs_allocas := ready.vs_allocas;
      vs_alloca_next := ready.vs_alloca_next;
      vs_inst_idx := LENGTH first.cs_current_insts|>) /\
    st.cs_next_id < first.cs_next_id /\ st.cs_next_var <= first.cs_next_var /\
    (!id. id <> before_alloc.cs_next_id ==> FLOOKUP ready.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
      eval_operand op ready = eval_operand op s) /\
    (!v. not_fresh_at st v ==> FLOOKUP H v = FLOOKUP G v /\
      op_taint u (Var v) = op_taint tn (Var v)) /\
    u.t_mem = tn.t_mem UNION {j | s.vs_alloca_next <= j /\ j < s.vs_alloca_next+cap} /\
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
  drule_all default_bytes_registration_prelude_footprint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >>
  qexistsl [`ready`,`H`,`u`,`p`] >> simp[]
QED
