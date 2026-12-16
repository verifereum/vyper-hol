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
  !D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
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
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK a,H,u)) /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG H u a) ==>
      !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >>
  drule_all deploy_ctor_register_alloc_run >> strip_tac >>
  drule compile_alloc_buffer_parts >> strip_tac >>
  qabbrev_tac `p = STRING #"%" (toString st.cs_next_var)` >>
  qabbrev_tac `H = G |+ (p,(s.vs_alloca_next,cap))` >>
  qabbrev_tac `u = tn with <|t_var := tn.t_var |+ (p,{});
      t_mem := tn.t_mem UNION {j | s.vs_alloca_next <= j /\
        j < s.vs_alloca_next+cap}|>` >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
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
     qpat_assum `!D explicit. gas_origin_ptr_path _ _ _ _`
       (qspecl_then [`ARB`, `ARB`] assume_tac) >>
     metis_tac[decoder_origin_path_room]) >>
  `!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG H u a) ==>
    !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s` by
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
  compile_alloc_buffer cap st = (buf,allocated) /\
  emit_op ADD [Lit 4w; Lit (n2w (off-4))] allocated = (head,after_head) /\
  emit_op CALLDATALOAD [head] after_head = (offset,after_load) /\
  emit_op ADD [Lit 4w;offset] after_load = (src,after_src) /\
  compile_abi_arg_ptr_guard CALLDATALOAD src (Lit 4w) after_src = ((),first) /\
  0 < cap /\ cap < dimword (:256) /\ fn_has_code st first fn /\
  4 <= w2n ((4w + abi_decode_load CALLDATALOAD ((4w+n2w(off-4)):bytes32) s):bytes32) /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas st.cs_next_id = NONE /\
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
    FLOOKUP ready.vs_allocas st.cs_next_id = SOME (s.vs_alloca_next,cap) /\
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
    (!id. id <> st.cs_next_id ==> FLOOKUP ready.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
      eval_operand op ready = eval_operand op s) /\
    (!v. not_fresh_at st v ==> FLOOKUP H v = FLOOKUP G v /\
      op_taint u (Var v) = op_taint tn (Var v)) /\
    u.t_mem = tn.t_mem UNION {j | s.vs_alloca_next <= j /\ j < s.vs_alloca_next+cap} /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    gas_path_mem ctx fn s 0 (OK ready) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK ready,H,u)) /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG H u ready) ==>
      !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s) /\
    (!v. ~not_fresh_at first v ==> lookup_var v ready = lookup_var v s) /\
    (ctx_has_dalloca ctx ==> allocas_below_fmp ready)
Proof
  strip_tac >>
  drule default_bytes_guard_shape >> strip_tac >>
  `cs_extends after_src first` by
    (fs[same_blocks_def, inst_extends_def] >>
     simp[cs_extends_def] >> qexists `[]` >> simp[]) >>
  `cs_extends st after_src` by
    (drule compile_alloc_buffer_extends >> strip_tac >>
     qpat_assum `emit_op ADD _ allocated = _`
       (mp_then Any strip_assume_tac prefix_register_address_emit_shape) >>
     qpat_assum `emit_op CALLDATALOAD _ after_head = _`
       (mp_then Any strip_assume_tac prefix_register_address_emit_shape) >>
     qpat_assum `emit_op ADD _ after_load = _`
       (mp_then Any strip_assume_tac prefix_register_address_emit_shape) >>
     metis_tac[cs_extends_trans]) >>
  drule_all fn_has_code_split >> strip_tac >>
  drule_all default_bytes_address_prelude_footprint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] (qx_choose_then `a`
    (qx_choose_then `H0` (qx_choose_then `u0` (qx_choose_then `p` strip_assume_tac))))) >>
  drule_all default_bytes_guard_prelude >>
  disch_then (qspec_then `PG` (qx_choose_then `ready` (qx_choose_then `H`
    (qx_choose_then `u` strip_assume_tac)))) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp ready` by
    (`ready.vs_allocas = a.vs_allocas /\ ready.vs_fmp = a.vs_fmp /\
       ready.vs_initial_fmp = a.vs_initial_fmp` by
       (qpat_assum `ready = update_var _ _ (update_var _ _ a) with vs_inst_idx := _` (PURE_ONCE_REWRITE_TAC o single) >>
        simp[update_var_def]) >>
     PURE_REWRITE_TAC [allocas_below_fmp_def] >>
     qpat_assum `ready.vs_allocas = a.vs_allocas` (PURE_REWRITE_TAC o single) >>
     qpat_assum `ready.vs_fmp = a.vs_fmp` (PURE_REWRITE_TAC o single) >>
     qpat_assum `ready.vs_initial_fmp = a.vs_initial_fmp` (PURE_REWRITE_TAC o single) >>
     qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp a`
       (ACCEPT_TAC o PURE_REWRITE_RULE [allocas_below_fmp_def])) >>
  qexistsl [`ready`,`H`,`u`,`p`] >>
  qpat_assum `ctx_has_dalloca ctx ==> allocas_below_fmp ready`
    (fn th => simp_tac bool_ss [th]) >>
  pure_rewrite_tac[CONJ_ASSOC] >>
  reverse conj_tac >- suspend "footprint" >>
  reverse conj_tac >- suspend "pullback" >>
  reverse conj_tac >- suspend "origin" >>
  reverse conj_tac >- suspend "memory" >>
  suspend "fields"
QED
Resume default_bytes_registration_prelude_footprint[pullback]:
  metis_tac[]
QED
Resume default_bytes_registration_prelude_footprint[origin]:
  rpt gen_tac >>
  metis_tac[fragGasOriginPtrTheory.gas_origin_ptr_path_append, APPEND]
QED
Resume default_bytes_registration_prelude_footprint[memory]:
  metis_tac[fragGasPathMemTheory.gas_path_mem_then, ADD]
QED
Resume default_bytes_registration_prelude_footprint[fields]:
  `ready.vs_allocas = a.vs_allocas /\ ready.vs_alloca_next = a.vs_alloca_next` by
    (qpat_assum `ready = a with <|vs_vars := _; vs_inst_idx := _|>`
      (fn th => once_rewrite_tac[th]) >> simp[]) >>
  qpat_x_assum `ready = _ with vs_inst_idx := _` kall_tac >>
  pure_rewrite_tac[GSYM CONJ_ASSOC] >> simp[] >>
  conj_tac >- (irule abi_decoder_operand_live_mono >>
    qexists `after_src.cs_next_var` >> simp[]) >>
  conj_tac >- (irule abi_decoder_operand_live_mono >>
    qexists `after_src.cs_next_var` >> simp[]) >>
  conj_tac >- (irule loweringShapeDefsTheory.not_fresh_at_mono >>
    qexists `after_src` >> simp[]) >>
  conj_tac >- (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
    qexists `after_src` >> simp[]) >>
  conj_tac >- (
    `eval_operand (Var p) ready = eval_operand (Var p) a` by metis_tac[] >>
    fs[ptr_covers_def, eval_operand_def] >> metis_tac[]) >>
  conj_tac >- (irule alloca_inv_fields >> qexists `a` >> simp[]) >>
  conj_tac >- (irule ctorDeployMemoryRunMemEntryShiftedFrameTheory.alloca_frontier_inv_from_frame >>
    qexistsl [`a`,`site`] >> simp[]) >>
  conj_tac >- gvs[venom_state_component_equality] >>
  conj_tac >- (rpt strip_tac >>
    `abi_decoder_operand_live after_src.cs_next_var op` by
      (irule abi_decoder_operand_live_mono >> qexists `st.cs_next_var` >> simp[]) >>
    metis_tac[]) >>
  `!v. not_fresh_at st v ==> not_fresh_at after_src v` by
    (rpt strip_tac >> irule loweringShapeDefsTheory.not_fresh_at_mono >>
     qexists `st` >> simp[]) >> metis_tac[]
QED
Resume default_bytes_registration_prelude_footprint[footprint]:
  rpt strip_tac >>
  `~not_fresh_at after_src v` by
    (strip_tac >>
     `not_fresh_at first v` by
       (irule loweringShapeDefsTheory.not_fresh_at_mono >>
        qexists `after_src` >> simp[]) >> metis_tac[]) >>
  `v <> "%" ++ toString after_src.cs_next_var /\
   v <> "%" ++ toString (after_src.cs_next_var+1)` by
    (qpat_x_assum `~not_fresh_at first v` mp_tac >>
     simp_tac bool_ss [not_fresh_at_def] >> strip_tac >>
     simp[ASCIInumbersTheory.toString_11]) >>
  qpat_x_assum `ready = _ with vs_inst_idx := _` SUBST1_TAC >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  gvs[lookup_var_def]
QED
Finalise default_bytes_registration_prelude_footprint

Theorem default_bytes_registration_prelude:
  compile_alloc_buffer cap st = (buf,allocated) /\
  emit_op ADD [Lit 4w; Lit (n2w (off-4))] allocated = (head,after_head) /\
  emit_op CALLDATALOAD [head] after_head = (offset,after_load) /\
  emit_op ADD [Lit 4w;offset] after_load = (src,after_src) /\
  compile_abi_arg_ptr_guard CALLDATALOAD src (Lit 4w) after_src = ((),first) /\
  0 < cap /\ cap < dimword (:256) /\ fn_has_code st first fn /\
  4 <= w2n ((4w + abi_decode_load CALLDATALOAD ((4w+n2w(off-4)):bytes32) s):bytes32) /\
  alloca_inv s /\ alloca_frontier_inv_from k ctx fn site s /\
  fn_inst_ids_distinct fn /\ k + unit_alloca_budget ctx < dimword (:256) /\
  FLOOKUP s.vs_allocas st.cs_next_id = NONE /\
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
    FLOOKUP ready.vs_allocas st.cs_next_id = SOME (s.vs_alloca_next,cap) /\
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
    (!id. id <> st.cs_next_id ==> FLOOKUP ready.vs_allocas id = FLOOKUP s.vs_allocas id) /\
    (!op. abi_decoder_operand_live st.cs_next_var op ==>
      eval_operand op ready = eval_operand op s) /\
    (!v. not_fresh_at st v ==> FLOOKUP H v = FLOOKUP G v /\
      op_taint u (Var v) = op_taint tn (Var v)) /\
    u.t_mem = tn.t_mem UNION {j | s.vs_alloca_next <= j /\ j < s.vs_alloca_next+cap} /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\ u.t_imm = tn.t_imm /\
    gas_path_mem ctx fn s 0 (OK ready) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK ready,H,u)) /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG H u ready) ==>
      !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s /\
    s.vs_alloca_next + pending_alloca_size fn s <= w2n s.vs_initial_fmp` by simp[] >>
  drule_all default_bytes_registration_prelude_footprint >>
  disch_then (qspecl_then [`tn`,`PG`,`G`] strip_assume_tac) >>
  qexistsl [`ready`,`H`,`u`,`p`] >> simp[]
QED
