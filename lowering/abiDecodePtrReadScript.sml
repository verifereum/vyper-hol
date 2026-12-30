(* Relative-address reads use provenance only on the src, never on a
   position.  Input windows are independent of ABI validity. *)
Theory abiDecodePtrRead
Ancestors
  loweringStateRelDefs wordLoadStorePtr
  abiDecodePtrMemberFrame assignTuplePtrLoadStep typedCopyPtr
  abiEncoder abiDecodeStaticProps bodyPtrDefs emitHelperProps exprLoweringProps ptrDiscipline venomState
  venomExecSemantics venomInst words arithmetic finite_map emitHelper compileEnv fragGasPathPtr
  exprSimAccounts freshWrites fragExec stateFrame fragGasSeqPtr
  abiDecodePtrEmit assignTuplePtrCopyLen
  fragExecMem instMemFrontier logInstSeqPtr[qualified,ignore_grammar]
  fragGasOriginPtrLoop fragGasOriginPtrDead instSeqPtrLo
  memSafeRun unitShapeDefs compileAllocaProvenance

Theorem abi_decode_relative_load_mem_ok:
  compile_abi_dec_addr (Var src) pos sa = (addr,sb) /\
  emit_op MLOAD [addr] sb = (value,sc) /\
  lookup_var src s = SOME b /\ eval_operand pos s = SOME (n2w p) /\
  w2n b + p < dimword(:256) /\
  w2n b + p + 32 <= s.vs_alloca_next ==>
  run_inst_seq_mem_ok (emitted_insts sa sc) s
Proof
  strip_tac >>
  `emit_op ADD [Var src;pos] sa = (addr,sb)` by
    fs[compile_abi_dec_addr_def] >>
  qpat_assum `emit_op ADD _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  qpat_assum `emit_op MLOAD _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  `emitted_insts sa sc = emitted_insts sa sb ++ emitted_insts sb sc` by
    (irule emitted_insts_append >> simp[]) >>
  `w2n (b + n2w p) = w2n b + p` by
    (irule w2n_add_n2w_lt >> simp[]) >>
  gvs[] >>
  simp[run_inst_seq_mem_ok_def, below_frontier_no_ranges,
    memSafeRunTheory.inst_dload_in_section_other,
    step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def, exec_read1_def,
    eval_operand_def, below_frontier_MLOAD, lookup_var_def, update_var_def,
    FLOOKUP_UPDATE]
QED

Theorem abi_decode_end_operand_add:
  emit_op ADD [Var src;len] sa = (hi,sb) /\
  eval_operand (Var src) s = SOME aw /\ eval_operand len s = SOME nw /\
  op_taint tn (Var src) = {} /\ op_taint tn len = {} /\
  op_prov G len = NONE /\ not_fresh_at sa src /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn' ==>
  abi_decode_end_operand G' tn' (Var src) hi
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_assum `emit_op ADD _ _ = _` (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  qpat_x_assum `hi = Var _` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`opc` |-> `ADD`, `f` |-> `word_add`, `left` |-> `Var src`,
    `right` |-> `len`, `D` |-> `D`, `PG` |-> `PG`, `fn` |-> `func`,
    `sa` |-> `sa`, `out` |-> `STRING #"%" (toString sa.cs_next_var)`,
    `sb` |-> `sb`, `s` |-> `s`, `a` |-> `aw`,
    `b` |-> `nw`, `tn` |-> `tn`, `ctx` |-> `ctx`, `G` |-> `G`]
    logInstSeqPtrTheory.emit_copy_len_binop_seq_ptr) >>
  (impl_tac >- simp[]) >>
  disch_then (qx_choosel_then [`H`, `th`, `t`] (map_every assume_tac o CONJUNCTS)) >>
  `H = G' /\ th = tn'` by metis_tac[inst_seq_ptr_ghost_unique] >> gvs[] >>
  qpat_assum `!p. not_fresh_at sa p ==> _` (qspec_then `src` strip_assume_tac) >>
  Cases_on `op_prov G (Var src)` >>
  fs[abi_decode_end_operand_def, first_prov_def, op_prov_def]
QED

Theorem abi_decode_ptr_relative_window:
  abi_decode_ptr_window G tn s src b h /\
  eval_operand pos s = SOME (n2w p) /\ p <= h /\
  w2n b+h < dimword(:256) ==>
  abi_decode_ptr_window
    (step_prov PG G (mk_inst id ADD [Var src;pos] [out])
      (update_var out (b+n2w p) s))
    (step_taint (mk_inst id ADD [Var src;pos] [out]) s
      (update_var out (b+n2w p) s) tn)
    (update_var out (b+n2w p) s with vs_inst_idx := idx)
    out (b+n2w p) (h-p)
Proof
  strip_tac >>
  `w2n (b+n2w p) = w2n b+p` by
    (irule w2n_add_n2w_lt >> decide_tac) >>
  fs[abi_decode_ptr_window_def, ptr_covers_def] >>
  simp[abi_decode_ptr_window_def, ptr_covers_def,
       copy_len_binop_ghost_frame, lookup_var_def, update_var_def,
       FLOOKUP_UPDATE] >>
  gvs[] >>
  simp[step_prov_def, set_prov_def, out_prov_def, first_prov_def,
       op_prov_def, mk_inst_def, FLOOKUP_UPDATE] >>
  qexistsl_tac [`b'`, `sz'`] >> simp[] >> decide_tac
QED

Theorem abi_decode_ptr_address_mode:
  compile_abi_dec_addr (Var src) pos sa = (addr,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s src b h /\
  eval_operand pos s = SOME (n2w p) /\ op_taint tn pos = {} /\
  p <= h /\ w2n b+h < dimword(:256) ==>
  ?out t G' tn'. addr = Var out /\ not_fresh_at sb out /\
    gas_path_ptr retaint D 0 ctx func PG G tn s 0 G' tn' (OK t) /\
    inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn' /\
    run_inst_seq (emitted_insts sa sb) s =
      OK (t with vs_inst_idx := s.vs_inst_idx) /\
    abi_decode_ptr_window G' tn' t out (b+n2w p) (h-p) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_call_ctx = s.vs_call_ctx /\
    state_frame t = state_frame (s with vs_inst_idx := t.vs_inst_idx) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  `emit_op ADD [Var src;pos] sa = (addr,sb)` by
    fs[compile_abi_dec_addr_def] >>
  `lookup_var src s = SOME b /\ op_taint tn (Var src) = {}` by
    gvs[abi_decode_ptr_window_def, ptr_covers_def] >>
  `!out. ptr_inst_ok D 0 0 ctx func G tn
    (mk_inst sa.cs_next_id ADD [Var src;pos] [out]) s` by
    (gen_tac >> irule ptr_inst_ok_copy_len_binop >> simp[eval_operand_def]) >>
  `!out. step_inst_base (mk_inst sa.cs_next_id ADD [Var src;pos] [out]) s =
    OK (update_var out (b+n2w p) s)` by
    simp[step_inst_base_def, mk_inst_def, exec_pure2_def, eval_operand_def] >>
  drule_all (emit_op_zero_path_ptr_mode |> Q.INST [`opc` |-> `ADD`, `PG` |-> `PG`]
    |> SRULE [is_terminator_def]) >>
  disch_then (qspecl_then [`retaint`, `PG`] strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `gas_path_ptr retaint D 0 ctx func PG G tn s 0 H tm (OK t)` >>
  `tm = step_taint (mk_inst sa.cs_next_id ADD [Var src;pos] [out]) s
    (update_var out (b+n2w p) s) tn` by
    simp[Abbr `tm`, mode_step_taint_non_alloca, mk_inst_def] >>
  qexistsl_tac [`out`, `t`, `H`, `tm`] >> asm_rewrite_tac[] >>
  drule emitted_insts_emit_op >> strip_tac >>
  `sb.cs_current_bb = sa.cs_current_bb` by
    gvs[emit_op_def, comp_bind_def, fresh_var_def, fresh_id_def,
        comp_ignore_bind_def, comp_return_def, emit_def] >>
  conj_tac >- gvs[not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  conj_tac >- (gvs[] >> simp[Abbr `H`, inst_seq_ptr_def,
                            mode_step_taint_non_alloca, mk_inst_def]) >>
  conj_tac >- suspend "address_raw" >>
  conj_tac >- (simp[Abbr `H`, Abbr `t`] >>
              irule abi_decode_ptr_relative_window >> simp[]) >>
  suspend "address_frame"
QED

Resume abi_decode_ptr_address_mode[address_raw]:
  gvs[] >> simp[run_inst_seq_def, step_inst_base_def, mk_inst_def,
    exec_pure2_def, eval_operand_def, Abbr `t`, update_var_def,
    venom_state_component_equality]
QED

Resume abi_decode_ptr_address_mode[address_frame]:
  simp[Abbr `t`, Abbr `H`, copy_len_binop_ghost_frame,
       update_var_def, state_frame_def] >> conj_tac
  >- simp[step_taint_def, imm_taint_def, mk_inst_def] >>
  rpt strip_tac >>
  `x <> out` by (gvs[not_fresh_at_def] >> metis_tac[LESS_EQ_REFL]) >>
  simp[lookup_var_def, FLOOKUP_UPDATE] >>
  pure_rewrite_tac[GSYM update_var_def] >>
  simp[copy_len_binop_ghost_frame]
QED

Finalise abi_decode_ptr_address_mode

Theorem abi_decode_ptr_address:
  compile_abi_dec_addr (Var src) pos sa = (addr,sb) /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s src b h /\
  eval_operand pos s = SOME (n2w p) /\ op_taint tn pos = {} /\
  p <= h /\ w2n b+h < dimword(:256) ==>
  ?out t G' tn'. addr = Var out /\ not_fresh_at sb out /\
    gas_path_ptr F D 0 ctx func PG G tn s 0 G' tn' (OK t) /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s G' tn' /\
    run_inst_seq (emitted_insts sa sb) s =
      OK (t with vs_inst_idx := s.vs_inst_idx) /\
    abi_decode_ptr_window G' tn' t out (b+n2w p) (h-p) /\
    ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\
    t.vs_inst_idx = LENGTH sb.cs_current_insts /\
    t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_call_ctx = s.vs_call_ctx /\
    state_frame t = state_frame (s with vs_inst_idx := t.vs_inst_idx) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_ptr_address_mode)
QED

Theorem abi_decode_ptr_relative_load_mode:
  compile_abi_dec_addr (Var src) pos sa = (addr,sb) /\
  emit_op MLOAD [addr] sb = (v,sc) /\
  fn_has_code sa sc func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s src b h /\
  eval_operand pos s = SOME (n2w p) /\ op_taint tn pos = {} /\
  p+32 <= h /\ w2n b+h < dimword(:256) ==>
  ?out t G' tn'. v = Var out /\ not_fresh_at sc out /\
    gas_path_ptr retaint D 0 ctx func PG G tn s 0 G' tn' (OK t) /\
    inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sc) s G' tn' /\
    run_inst_seq (emitted_insts sa sc) s =
      OK (t with vs_inst_idx := s.vs_inst_idx) /\
    lookup_var out t = SOME (mload (w2n b+p) s) /\
    op_prov G' v = NONE /\ op_taint tn' v = {} /\
    ~t.vs_halted /\ t.vs_current_bb = sc.cs_current_bb /\
    t.vs_inst_idx = LENGTH sc.cs_current_insts /\
    t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_call_ctx = s.vs_call_ctx /\
    state_frame t = state_frame (s with vs_inst_idx := t.vs_inst_idx) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (fresh_vars_wrt sa s ==> fresh_vars_wrt sc t) /\
    (?ap. addr = Var ap /\ not_fresh_at sc ap /\
      abi_decode_ptr_window G' tn' t ap (b+n2w p) (h-p)) /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x))
Proof
  strip_tac >>
  `emit_op ADD [Var src;pos] sa = (addr,sb)` by
    fs[compile_abi_dec_addr_def] >>
  `cs_extends sa sb /\ sa.cs_next_var <= sb.cs_next_var` by
    metis_tac[emit_op_extends_next_var] >>
  `cs_extends sb sc /\ sb.cs_next_var <= sc.cs_next_var` by
    metis_tac[emit_op_extends_next_var] >>
  drule_all fn_has_code_split >> strip_tac >>
  `p <= h` by decide_tac >>
  drule_all (abi_decode_ptr_address_mode |> Q.INST [`D` |-> `D`, `PG` |-> `PG`]) >>
  disch_then (qspecl_then [`retaint`, `PG`, `D`] strip_assume_tac) >>
  rename1 `addr = Var ap` >>
  qmatch_asmsub_abbrev_tac `gas_path_ptr retaint D 0 ctx func PG G tn s 0 H tm (OK u)` >>
  `lookup_var ap u = SOME (b+n2w p) /\ ptr_covers H tm ap u 32 /\
   (!i. w2n (b+n2w p) <= i /\ i < w2n (b+n2w p)+32 ==> i NOTIN tm.t_mem)` by
    gvs[abi_decode_ptr_window_def, ptr_covers_def] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by
    (qpat_assum `state_frame u = _`
       (strip_assume_tac o SRULE [state_frame_def] o Q.AP_TERM `\st. (st.vs_allocas,st.vs_initial_fmp,st.vs_fmp)`) >>
     strip_tac >>
     qpat_x_assum `ctx_has_dalloca ctx ==> allocas_below_fmp s` drule >>
     simp[allocas_below_fmp_def] >> metis_tac[]) >>
  qpat_x_assum `addr = Var ap` SUBST_ALL_TAC >>
  `!out. ptr_inst_ok D 0 0 ctx func H tm
    (mk_inst sb.cs_next_id MLOAD [Var ap] [out]) u` by
    (gen_tac >> irule ptr_inst_ok_mload >> simp[]) >>
  `!out. step_inst_base (mk_inst sb.cs_next_id MLOAD [Var ap] [out]) u =
    OK (update_var out (mload (w2n (b+n2w p)) u) u)` by
    simp[step_inst_base_def, mk_inst_def, exec_read1_def, eval_operand_def] >>
  drule_all (emit_op_zero_path_ptr_mode |> Q.INST [`opc` |-> `MLOAD`]
    |> SRULE [is_terminator_def]) >>
  disch_then (qspecl_then [`retaint`, `PG`] strip_assume_tac) >>
  `mode_step_taint retaint (mk_inst sb.cs_next_id MLOAD [Var ap] [out]) u
    (update_var out (mload (w2n (b+n2w p)) u) u) tm =
   step_taint (mk_inst sb.cs_next_id MLOAD [Var ap] [out]) u
    (update_var out (mload (w2n (b+n2w p)) u) u) tm` by
    simp[mode_step_taint_non_alloca, mk_inst_def] >>
  pop_assum (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  qmatch_asmsub_abbrev_tac `gas_path_ptr retaint D 0 ctx func PG H tm u 0 Hf tmf (OK tf)` >>
  suspend "load_finish"
QED

Resume abi_decode_ptr_relative_load_mode[load_finish]:
  `gas_path_ptr retaint D 0 ctx func PG G tn s 0 Hf tmf (OK tf)` by
    (drule_all gas_path_ptr_then >> simp[]) >>
  drule_all (emit_op_raw_checked_ptr |> Q.INST [`opc` |-> `MLOAD`]
    |> SRULE [is_terminator_def]) >>
  disch_then (qspec_then `PG` mp_tac) >>
  simp[] >> strip_tac >>
  `run_inst_seq (emitted_insts sb sc) u =
    OK (tf with vs_inst_idx := u.vs_inst_idx) /\
    inst_seq_ptr F D 0 ctx func PG H tm (emitted_insts sb sc) u Hf tmf` by
    (simp[Abbr `tf`, Abbr `Hf`, Abbr `tmf`] >>
     simp[update_var_def, venom_state_component_equality]) >>
  qpat_assum `emit_op MLOAD _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  `tf.vs_inst_idx = LENGTH sc.cs_current_insts` by simp[Abbr `tf`] >>
  suspend "load_compose"
QED

Resume abi_decode_ptr_relative_load_mode[load_compose]:
  qpat_assum `emit_op ADD _ _ = _`
    (mp_then Any strip_assume_tac emitted_insts_emit_op) >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sa sb) /\
   EVERY (\i. ~is_terminator i.inst_opcode) (emitted_insts sb sc)` by
    simp[mk_inst_def, is_terminator_def] >>
  `sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
   sc.cs_current_insts = sb.cs_current_insts ++ emitted_insts sb sc` by simp[] >>
  `EVERY (\i. i.inst_opcode <> ALLOCA) (emitted_insts sa sb)` by
    simp[mk_inst_def] >>
  `inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sb) s H tm` by
    (mp_tac (Q.SPECL [`emitted_insts sa sb`, `s`, `G`, `tn`, `H`, `tm`]
       (Q.INST [`retaint` |-> `retaint`, `D` |-> `D`, `lo` |-> `0`,
                `ctx` |-> `ctx`, `fn` |-> `func`, `PG` |-> `PG`]
          inst_seq_ptr_non_alloca)) >> asm_rewrite_tac[]) >>
  drule_all emitted_insts_join_normalized_ptr >> strip_tac >>
  `emitted_insts sa sc = emitted_insts sa sb ++ emitted_insts sb sc` by gvs[] >>
  `inst_seq_ptr retaint D 0 ctx func PG G tn (emitted_insts sa sc) s Hf tmf` by
    simp[inst_seq_ptr_non_alloca, mk_inst_def] >>
  qexistsl_tac [`tf`, `Hf`, `tmf`] >> asm_rewrite_tac[] >>
  suspend "load_fields"
QED

Resume abi_decode_ptr_relative_load_mode[load_fields]:
  `w2n (b+n2w p) = w2n b+p` by
    (irule w2n_add_n2w_lt >> decide_tac) >>
  `state_frame tf = state_frame (s with vs_inst_idx := tf.vs_inst_idx)` by
    fs[Abbr `tf`, update_var_def, state_frame_def, venom_state_component_equality] >>
  `not_fresh_at sc out` by gvs[not_fresh_at_def] >>
  `op_taint tmf (Var out) = {} /\ tmf.t_mem = tm.t_mem /\
   tmf.t_stor = tm.t_stor /\ tmf.t_trans = tm.t_trans` by
    simp[Abbr `tmf`, mload_ghost_clean, eval_operand_def] >>
  `op_prov Hf (Var out) = NONE /\ tmf.t_imm = tm.t_imm` by
    simp[Abbr `Hf`, Abbr `tmf`, op_prov_def, step_prov_def, set_prov_def,
         out_prov_def, mk_inst_def, FLOOKUP_DRESTRICT, step_taint_def, imm_taint_def] >>
  `not_fresh_at sc ap` by
    (irule not_fresh_at_mono >> qexists_tac `sb` >> simp[]) >>
  `ap <> out` by gvs[not_fresh_at_def] >>
  `abi_decode_ptr_window Hf tmf tf ap (b+n2w p) (h-p)` by
    (irule abi_decode_ptr_window_frame >> qexistsl_tac [`H`, `u`, `tm`] >>
     simp[Abbr `tf`, Abbr `Hf`, Abbr `tmf`, lookup_var_def, update_var_def,
          step_prov_def, set_prov_def, out_prov_def, step_taint_def,
          set_var_taint_def, op_taint_def, mk_inst_def,
          FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >> fs[lookup_var_def, op_taint_def]) >>
  `(fresh_vars_wrt sa s ==> fresh_vars_wrt sc tf)` by suspend "load_fresh" >>
  asm_rewrite_tac[] >>
  qpat_assum `state_frame u = _`
    (strip_assume_tac o SRULE [state_frame_def, venom_state_component_equality]) >>
  `sc.cs_current_bb = sb.cs_current_bb` by
    gvs[emit_op_def, comp_bind_def, fresh_var_def, fresh_id_def,
        comp_ignore_bind_def, comp_return_def, emit_def] >>
  `sb.cs_current_bb = sa.cs_current_bb` by metis_tac[] >>
  simp[Abbr `tf`, update_var_def, lookup_var_def, FLOOKUP_UPDATE, mload_def] >>
  qx_gen_tac `x` >> disch_tac >>
  qpat_x_assum `!x. not_fresh_at sa x ==> _`
    (qspec_then `x` mp_tac) >>
  asm_rewrite_tac[] >> strip_tac >>
  `not_fresh_at sb x` by
    (irule not_fresh_at_mono >> qexists_tac `sa` >> simp[]) >>
  `x <> out` by gvs[not_fresh_at_def] >>
  simp[Abbr `Hf`, Abbr `tmf`, step_prov_def, set_prov_def, out_prov_def,
       step_taint_def, set_var_taint_def, op_taint_def, mk_inst_def,
       FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
  qpat_x_assum `lookup_var x u = _` mp_tac >>
  qpat_x_assum `op_taint tm (Var x) = _` mp_tac >>
  simp_tac (srw_ss()) [lookup_var_def, op_taint_def]
QED

Resume abi_decode_ptr_relative_load_mode[load_fresh]:
  strip_tac >>
  `lookup_var src s = SOME b` by fs[abi_decode_ptr_window_def] >>
  `ap = STRING #"%" (toString sa.cs_next_var) /\
   out = STRING #"%" (toString sb.cs_next_var)` by gvs[] >>
  `u.vs_vars = (update_var ap (b+n2w p) s).vs_vars` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = _` mp_tac >>
     simp[run_inst_seq_def, step_inst_base_def, mk_inst_def,
          exec_pure2_def, eval_operand_def, update_var_def,
          venom_state_component_equality]) >>
  `fresh_vars_wrt sb u` by
    (fs[fresh_vars_wrt_def, lookup_var_def] >>
     metis_tac[fresh_vars_wrt_advance]) >>
  `fresh_vars_wrt sc (update_var out (mload (w2n (b+n2w p)) u) u)` by
    (irule fresh_vars_wrt_advance >>
     qexistsl_tac [`sb.cs_next_var`, `sb`] >> simp[]) >>
  fs[Abbr `tf`, fresh_vars_wrt_def]
QED

Finalise abi_decode_ptr_relative_load_mode

Theorem abi_decode_ptr_relative_load:
  compile_abi_dec_addr (Var src) pos sa = (addr,sb) /\
  emit_op MLOAD [addr] sb = (v,sc) /\
  fn_has_code sa sc func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  abi_decode_ptr_window G tn s src b h /\
  eval_operand pos s = SOME (n2w p) /\ op_taint tn pos = {} /\
  p+32 <= h /\ w2n b+h < dimword(:256) ==>
  ?out t G' tn'. v = Var out /\ not_fresh_at sc out /\
    gas_path_ptr F D 0 ctx func PG G tn s 0 G' tn' (OK t) /\
    inst_seq_ptr F D 0 ctx func PG G tn (emitted_insts sa sc) s G' tn' /\
    run_inst_seq (emitted_insts sa sc) s =
      OK (t with vs_inst_idx := s.vs_inst_idx) /\
    lookup_var out t = SOME (mload (w2n b+p) s) /\
    op_prov G' v = NONE /\ op_taint tn' v = {} /\
    ~t.vs_halted /\ t.vs_current_bb = sc.cs_current_bb /\
    t.vs_inst_idx = LENGTH sc.cs_current_insts /\
    t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas /\
    t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
    t.vs_call_ctx = s.vs_call_ctx /\
    state_frame t = state_frame (s with vs_inst_idx := t.vs_inst_idx) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (fresh_vars_wrt sa s ==> fresh_vars_wrt sc t) /\
    (?ap. addr = Var ap /\ not_fresh_at sc ap /\
      abi_decode_ptr_window G' tn' t ap (b+n2w p) (h-p)) /\
    (!x. not_fresh_at sa x ==>
      lookup_var x t = lookup_var x s /\ FLOOKUP G' x = FLOOKUP G x /\
      op_taint tn' (Var x) = op_taint tn (Var x))
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_ptr_relative_load_mode)
QED

Theorem abi_decode_pointer_add_origin_mode:
  emit_op ADD [Var src;bound] sa = (hi,sb) /\
  fn_has_code sa sb func /\ retpc_shape_ok func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  lookup_var src s = SOME ro /\ eval_operand bound s = SOME (n2w L) /\
  op_prov G bound = NONE /\ op_taint tn bound = {} /\
  op_taint tn (Var src) = {} /\ not_fresh_at sa src ==>
  ?v t G' tn'.
    hi = Var v /\ ~retpc_var func v /\ not_fresh_at sb v /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM v i.inst_outputs) /\
    eval_operand hi t = SOME (n2w (w2n ro+L)) /\
    abi_decode_end_operand G' tn' (Var src) hi /\
    t = (s with vs_vars := t.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts /\
    t.vs_vars = s.vs_vars |+ (v, ro + n2w L) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,G',tn')) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule emitted_insts_emit_op >> strip_tac >>
  qabbrev_tac `v = STRING #"%" (toString sa.cs_next_var)` >>
  drule emit_op_same_blocks >> strip_tac >>
  `sb.cs_current_bb = sa.cs_current_bb` by fs[same_blocks_def] >>
  drule inst_extends_emit_op >> strip_tac >>
  `MEM (mk_inst sa.cs_next_id ADD [Var src;bound] [v]) (fn_insts func)` by
    (irule fn_has_code_current_member >> qexistsl_tac [`sa`,`sb`] >>
     simp[Abbr `v`]) >>
  `?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM v i.inst_outputs` by
    (qexists_tac `mk_inst sa.cs_next_id ADD [Var src;bound] [v]` >> simp[mk_inst_def]) >>
  `~retpc_var func v` by
    (strip_tac >>
     qpat_assum `retpc_shape_ok func`
       (mp_tac o Q.SPECL [`mk_inst sa.cs_next_id ADD [Var src;bound] [v]`,`v`]
        o cj 3 o REWRITE_RULE [retpc_shape_ok_def]) >> simp[mk_inst_def]) >>
  `not_fresh_at sb v` by
    simp[Abbr `v`, not_fresh_at_def, ASCIInumbersTheory.toString_inj] >>
  mp_tac (Q.INST [`opc` |-> `ADD`, `f` |-> `word_add`, `left` |-> `Var src`,
    `right` |-> `bound`, `out` |-> `v`, `a` |-> `ro`, `b` |-> `n2w L`,
    `D` |-> `<|d_stor := K (K {}); d_trans := K (K {}); d_imm := K {}; d_ret := K {}|>`,
    `fn` |-> `func`] logInstSeqPtrTheory.emit_copy_len_binop_seq_ptr) >>
  (impl_tac >- simp[Abbr `v`, eval_operand_def]) >>
  disch_then (qx_choosel_then [`G'`,`tn'`,`u`] strip_assume_tac) >>
  `abi_decode_end_operand G' tn' (Var src) hi` by
    (irule abi_decode_end_operand_add >>
     qexistsl_tac [`<|d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {}|>`, `G`, `PG`, `ro`, `ctx`, `func`,
       `bound`, `n2w L`, `s`, `sa`, `sb`, `tn`] >>
     simp[eval_operand_def]) >>
  `inst_seq_ptr F <|d_stor := K (K {}); d_trans := K (K {});
     d_imm := K {}; d_ret := K {}|> lo ctx func PG G tn
     (emitted_insts sa sb) s G' tn'` by
    (irule inst_seq_ptr_zero_to_lo >>
     ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
     qexists_tac `<|d_stor := K (K {}); d_trans := K (K {});
       d_imm := K {}; d_ret := K {}|>` >> asm_rewrite_tac [] >> simp[]) >>
  `u = update_var v (ro + n2w L) s` by
    (qpat_x_assum `run_inst_seq (emitted_insts sa sb) s = OK u` mp_tac >>
     simp[Abbr `v`, run_inst_seq_def, mk_inst_def, step_inst_base_opcode_eqs,
          exec_pure2_def, eval_operand_def]) >>
  `tn'.t_imm = tn.t_imm` by
    (qpat_x_assum `inst_seq_ptr F _ 0 _ _ _ _ _ _ _ _ _` mp_tac >>
     fs[Abbr `v`, inst_seq_ptr_def, mk_inst_def, step_inst_base_opcode_eqs,
        exec_pure2_def, eval_operand_def, step_taint_def, imm_taint_def,
        adopt_reset_def, update_var_def]) >>
  `inst_seq_ptr retaint <|d_stor := K (K {}); d_trans := K (K {});
     d_imm := K {}; d_ret := K {}|> lo ctx func PG G tn
     (emitted_insts sa sb) s G' tn'` by
    simp[inst_seq_ptr_non_alloca, mk_inst_def] >>
  qabbrev_tac `t = u with vs_inst_idx := LENGTH sb.cs_current_insts` >>
  `!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (OK t,G',tn')` by
    (rpt gen_tac >> irule fragGasOriginPtrDeadTheory.gas_origin_ptr_path_from_no_dead >>
     simp[Abbr `t`, NoAsms] >> irule fragGasOriginPtrLoopTheory.emitted_origin_ptr_path >>
     simp[same_blocks_def] >> qexists_tac `sa` >>
     simp[Abbr `v`, mk_inst_def, is_terminator_def, run_inst_seq_mem_ok_def,
          below_frontier_no_ranges, memSafeRunTheory.inst_dload_in_section_other,
          step_inst_base_opcode_eqs, exec_pure2_def, eval_operand_def,
          memSafeRunTheory.dalloca_no_wrap_non_dalloca, same_blocks_def] >>
     rpt strip_tac >> fs[listTheory.APPEND_EQ_SING, mk_inst_def,
                          memSafeRunTheory.dalloca_no_wrap_non_dalloca]) >>
  `!x i. lookup_var x (u with vs_inst_idx := i) = lookup_var x u` by
    simp[lookup_var_def] >>
  `u = s with vs_vars := u.vs_vars` by simp[update_var_def] >>
  `u.vs_vars = s.vs_vars |+ (v, ro + n2w L)` by
    (qpat_assum `u = update_var _ _ _` (fn th => ONCE_REWRITE_TAC [th]) >> simp[update_var_def]) >>
  qexistsl_tac [`v`,`t`,`G'`,`tn'`] >>
  qpat_x_assum `u = update_var _ _ _` kall_tac >>
  simp[Abbr `t`, eval_operand_def, GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
  conj_tac
  >- (qexists_tac `mk_inst sa.cs_next_id ADD [Var src;bound] [v]` >> simp[mk_inst_def]) >>
  qpat_assum `u = s with vs_vars := _` (fn th => ONCE_REWRITE_TAC [th]) >>
  simp[venom_state_component_equality]
QED

Theorem abi_decode_pointer_add_origin:
  emit_op ADD [Var src;bound] sa = (hi,sb) /\
  fn_has_code sa sb func /\ retpc_shape_ok func /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  lookup_var src s = SOME ro /\ eval_operand bound s = SOME (n2w L) /\
  op_prov G bound = NONE /\ op_taint tn bound = {} /\
  op_taint tn (Var src) = {} /\ not_fresh_at sa src ==>
  ?v t G' tn'.
    hi = Var v /\ ~retpc_var func v /\ not_fresh_at sb v /\
    (?i. MEM i (fn_insts func) /\ i.inst_opcode = ADD /\ MEM v i.inst_outputs) /\
    eval_operand hi t = SOME (n2w (w2n ro+L)) /\
    abi_decode_end_operand G' tn' (Var src) hi /\
    t = (s with vs_vars := t.vs_vars) with vs_inst_idx := LENGTH sb.cs_current_insts /\
    t.vs_vars = s.vs_vars |+ (v, ro + n2w L) /\
    sb.cs_current_bb = sa.cs_current_bb /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) [] (OK t,G',tn')) /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] abi_decode_pointer_add_origin_mode)
QED
