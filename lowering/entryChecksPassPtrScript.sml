(* Exact pointer-safe endpoints of passing entry checks. *)
Theory entryChecksPassPtr
Ancestors instMemFrontier arithmetic stmtForRangeMemoryParts fragGasOriginPtr fragGasSeqPtr fragGasPathMem entryChecksLayout entryPrefixPtr entryChecksPtr entryChecksProps moduleLowering
  ptrSafeRun ptrDiscipline fragExec venomExecSemantics venomInst venomState
  compileEnv emitHelperProps exprLoweringProps codegenRel list finite_map words
  moduleLoweringProps typedCopyArrayPtr entryDispatchPtr contextCodegenRel
  loweringStateRelDefs loweringShapeDefs

Theorem checks_joint_edge_path[local]:
  gas_path_mem_edge ctx fn s 0 (OK t) /\
  gas_path_ptr_edge D lo ctx fn PG G tn s 0 G' tn' (OK t) /\
  ~t.vs_halted ==>
  gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,G',tn')
Proof
  strip_tac >>
  `gas_origin_ptr_edge (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,G',tn')` by
    (simp[gas_origin_ptr_edge_def] >>
     metis_tac[fragGasOriginTheory.gas_path_mem_edge_zero_origin]) >>
  metis_tac[gas_origin_ptr_path_rules, APPEND]
QED

Theorem checks_forward_step[local]:
  ~s.vs_halted /\ ~u.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\ i.inst_opcode <> DALLOCA /\ ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  step_inst_base i s = OK u /\
  (!D. ptr_inst_ok D lo 0 ctx fn G tn i s) ==>
  gas_path_mem ctx fn s 0 (OK (u with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx), step_prov PG G i u,
     step_taint i s u tn))
Proof
  strip_tac >>
  `gas_path_mem_edge ctx fn s 0 (OK (u with vs_inst_idx := SUC s.vs_inst_idx))` by
    (irule for_range_straight_line_mem_edge >> simp[] >>
     qexistsl_tac [`bb`, `i`, `u`] >> simp[unitTransformDefsTheory.dalloca_no_wrap_def]) >>
  conj_tac
  >- (drule (cj 2 gas_path_mem_rules) >>
      disch_then (qspec_then `0` mp_tac) >> simp[cj 1 gas_path_mem_rules]) >>
  rpt gen_tac >> irule checks_joint_edge_path >> simp[] >>
  `gas_path_ptr_edge D lo ctx fn PG G tn s
    (if i.inst_opcode = GAS then 1 else 0) (step_prov PG G i u)
    (step_taint i s u tn) (OK (u with vs_inst_idx := SUC s.vs_inst_idx))`
    suffices_by simp[] >>
  irule straight_line_ptr_edge >> simp[] >> qexists_tac `bb` >> simp[]
QED

Theorem checks_mem_then[local]:
  gas_path_mem ctx fn s 0 (OK u) /\ gas_path_mem ctx fn u 0 (OK t) ==>
  gas_path_mem ctx fn s 0 (OK t)
Proof
  metis_tac[gas_path_mem_then, ADD_0]
QED

Theorem checks_joint_then[local]:
  (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,G1,tn1)) /\
  (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (u,G1,tn1) [] (OK t,G2,tn2)) ==>
  !D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,G2,tn2)
Proof
  metis_tac[gas_origin_ptr_path_append, APPEND]
QED

Theorem callvalue_ptr_endpoint:
  !fn bb.
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id CALLVALUE [] [out]) ==>
  !st st_next lo PG G tn.
  out = STRING #"%" (toString st.cs_next_var) /\
  st_next.cs_next_var = SUC st.cs_next_var /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?u G' tn'.
    u = (update_var out s.vs_call_ctx.cc_callvalue s with vs_inst_idx := SUC s.vs_inst_idx) /\
    G' = step_prov PG G (mk_inst id CALLVALUE [] [out])
      (update_var out s.vs_call_ctx.cc_callvalue s) /\
    tn' = step_taint (mk_inst id CALLVALUE [] [out]) s
      (update_var out s.vs_call_ctx.cc_callvalue s) tn /\
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,G',tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st_next u /\ ~u.vs_halted /\
    u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = SUC s.vs_inst_idx /\
    eval_operand (Var out) u = SOME s.vs_call_ctx.cc_callvalue /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    op_taint tn' (Var out) = {} /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!D fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u ==>
              ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `t = update_var out s.vs_call_ctx.cc_callvalue s` >>
  qexistsl_tac [`t with vs_inst_idx := SUC s.vs_inst_idx`,
    `step_prov PG G (mk_inst id CALLVALUE [] [out]) t`,
    `step_taint (mk_inst id CALLVALUE [] [out]) s t tn`] >>
  `fresh_vars_wrt st_next t` by
    (simp[Abbr `t`] >> irule fresh_vars_wrt_advance >>
     qexistsl_tac [`st.cs_next_var`, `st`] >> simp[]) >>
  `op_taint (step_taint (mk_inst id CALLVALUE [] [out]) s t tn) (Var out) = {} /\
   (step_taint (mk_inst id CALLVALUE [] [out]) s t tn).t_mem = tn.t_mem /\
   (step_taint (mk_inst id CALLVALUE [] [out]) s t tn).t_stor = tn.t_stor /\
   (step_taint (mk_inst id CALLVALUE [] [out]) s t tn).t_trans = tn.t_trans /\
   (step_taint (mk_inst id CALLVALUE [] [out]) s t tn).t_imm = tn.t_imm` by
    simp[Abbr `t`, step_taint_def, mk_inst_def, set_var_taint_def,
         FLOOKUP_UPDATE, op_taint_def, out_taint_def, update_var_def,
         mem_taint_def, new_site_bytes_def, step_writes_def,
         written_taint_def, source_memory_write_ranges_def, adopt_reset_def,
         store_taint_def, imm_taint_def, range_bytes_def, FLOOKUP_DEF,
         pred_setTheory.EXTENSION, SF CONJ_ss] >>
  `gas_path_mem ctx fn s 0 (OK (t with vs_inst_idx := SUC s.vs_inst_idx)) /\
   (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
     (OK (t with vs_inst_idx := SUC s.vs_inst_idx),
      step_prov PG G (mk_inst id CALLVALUE [] [out]) t,
      step_taint (mk_inst id CALLVALUE [] [out]) s t tn))` by
    (irule checks_forward_step >> simp[Abbr `t`, update_var_def] >>
     simp[mk_inst_def, is_terminator_def, step_inst_base_opcode_eqs, exec_read0_def,
          step_inst_non_invoke, update_var_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
          source_memory_write_ranges_def, source_memory_read_ranges_def] >>
     irule below_frontier_no_ranges >> simp[]) >>
  simp[Abbr `t`, vars_pc_only_inst_idx, vars_pc_only_update_var,
       vars_pc_only_refl, control_moves_keep_vars, update_var_def,
       eval_operand_def, lookup_var_def, FLOOKUP_UPDATE] >>
  conj_tac >- (fs[allocas_from_def, update_var_def] >> metis_tac[]) >>
  conj_tac >- (rpt strip_tac >> fs[allocas_below_fmp_def] >> metis_tac[]) >>
  rpt strip_tac >>
  irule ptr_safe_run_scalar_continuation >>
  qexistsl_tac [`bb`, `mk_inst id CALLVALUE [] [out]`,
    `update_var out s.vs_call_ctx.cc_callvalue s`] >>
  simp[update_var_def, mk_inst_def, is_terminator_def, step_inst_non_invoke,
       step_inst_base_opcode_eqs, exec_read0_def] >>
  simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
       source_memory_write_ranges_def, source_memory_read_ranges_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs, exec_read0_def,
       mk_inst_def, update_var_def] >>
  fs[mk_inst_def]
QED

Theorem assert_pass_ptr_continuation:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id ASSERT [op] []) /\
  eval_operand op s = SOME v /\ v <> 0w /\ op_taint tn op = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  !D fuel. ptr_safe_run D lo fuel ctx fn PG G tn
    (s with vs_inst_idx := SUC s.vs_inst_idx) ==>
    ptr_safe_run D lo fuel ctx fn PG G tn s
Proof
  strip_tac >>
  `step_prov PG G (mk_inst id ASSERT [op] []) s = G /\
   step_taint (mk_inst id ASSERT [op] []) s s tn = tn` by
    (simp[step_prov_def, step_taint_def, mk_inst_def, set_var_taint_def,
          mem_taint_def, new_site_bytes_def, step_writes_def, written_taint_def,
          source_memory_write_ranges_def, adopt_reset_def, store_taint_def,
          imm_taint_def, range_bytes_def, FLOOKUP_DEF,
          pred_setTheory.EXTENSION, SF CONJ_ss] >>
     simp[set_prov_def, DRESTRICT_UNIV, taint_component_equality]) >>
  rpt strip_tac >> irule ptr_safe_run_scalar_continuation >>
  qexistsl_tac [`bb`, `mk_inst id ASSERT [op] []`, `s`] >>
  simp[step_inst_non_invoke, mk_inst_def, step_inst_base_opcode_eqs, is_terminator_def] >>
  simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
       source_memory_write_ranges_def, source_memory_read_ranges_def,
       step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def]
QED

Theorem assert_pass_forward[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id ASSERT [op] []) /\
  ~s.vs_halted /\ eval_operand op s = SOME v /\ v <> 0w /\ op_taint tn op = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  gas_path_mem ctx fn s 0 (OK (s with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (s with vs_inst_idx := SUC s.vs_inst_idx),G,tn))
Proof
  strip_tac >>
  `step_prov PG G (mk_inst id ASSERT [op] []) s = G /\
   step_taint (mk_inst id ASSERT [op] []) s s tn = tn` by
    (simp[step_prov_def, step_taint_def, mk_inst_def, set_var_taint_def,
          mem_taint_def, new_site_bytes_def, step_writes_def, written_taint_def,
          source_memory_write_ranges_def, adopt_reset_def, store_taint_def,
          imm_taint_def, range_bytes_def, FLOOKUP_DEF,
          pred_setTheory.EXTENSION, SF CONJ_ss] >>
     simp[set_prov_def, DRESTRICT_UNIV, taint_component_equality]) >>
  `gas_path_mem ctx fn s 0 (OK (s with vs_inst_idx := SUC s.vs_inst_idx)) /\
   (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
     (OK (s with vs_inst_idx := SUC s.vs_inst_idx),
      step_prov PG G (mk_inst id ASSERT [op] []) s,
      step_taint (mk_inst id ASSERT [op] []) s s tn))` suffices_by simp[] >>
  irule checks_forward_step >> simp[] >>
  simp[mk_inst_def, is_terminator_def, step_inst_base_opcode_eqs,
       ptr_inst_ok_def, access_ok_def, taint_ok_def, step_inst_non_invoke,
       source_memory_write_ranges_def, source_memory_read_ranges_def] >>
  irule below_frontier_no_ranges >> simp[]
QED

Theorem checks_scalar_keeps_old[local]:
  not_fresh_at st p /\ st.cs_next_var <= n ==>
  lookup_var p
    (update_var (STRING #"%" (toString n)) value s with vs_inst_idx := idx) =
    lookup_var p s /\
  FLOOKUP (step_prov PG G (mk_inst id opc ops [STRING #"%" (toString n)])
    (update_var (STRING #"%" (toString n)) value s)) p = FLOOKUP G p /\
  op_taint (step_taint (mk_inst id opc ops [STRING #"%" (toString n)]) s
    (update_var (STRING #"%" (toString n)) value s) tn) (Var p) =
    op_taint tn (Var p)
Proof
  strip_tac >>
  `p <> STRING #"%" (toString n)` by fs[not_fresh_at_def] >>
  simp[lookup_var_def, update_var_def, FLOOKUP_UPDATE,
    step_taint_single_output_preserves_other_operand] >>
  simp[step_prov_def, mk_inst_def, set_prov_def] >>
  BasicProvers.TOP_CASE_TAC >> simp[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]
QED

Theorem compile_entry_value_check_ptr_endpoint_frame[local]:
  compile_entry_checks 4 pay st = ((),st') /\
  (~pay ==> fn_has_code st st' fn) /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (pay \/ s.vs_call_ctx.cc_callvalue = 0w) ==>
  ?u G' tn'.
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,G',tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st' u /\ ~u.vs_halted /\
    u.vs_current_bb = st'.cs_current_bb /\
    u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!p. not_fresh_at st p ==> lookup_var p u = lookup_var p s /\
      FLOOKUP G' p = FLOOKUP G p /\ op_taint tn' (Var p) = op_taint tn (Var p)) /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u) ==>
         !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  Cases_on `pay`
  >- (simp[compile_entry_checks_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
      rpt strip_tac >> gvs[] >> qexistsl_tac [`s`, `G`, `tn`] >> simp[vars_pc_only_refl, cj 1 gas_path_mem_rules, cj 1 gas_origin_ptr_path_rules]) >>
  strip_tac >> fs[] >> drule_all compile_entry_checks_value_layout >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
   get_instruction bb s.vs_inst_idx =
     SOME (mk_inst st.cs_next_id CALLVALUE [] [STRING #"%" (toString st.cs_next_var)])` by simp[] >>
  drule callvalue_ptr_endpoint >> disch_then drule >>
  disch_then (qspecl_then [`ctx`, `st`, `st with cs_next_var := st.cs_next_var + 1`,
    `lo`, `PG`, `G`, `tn`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `vars_pc_only s s1` >> rename1 `G1 = step_prov PG G _ _` >>
  rename1 `op_taint tn1 (Var _) = {}` >>
  `!p. not_fresh_at st p ==> lookup_var p s1 = lookup_var p s /\
     FLOOKUP G1 p = FLOOKUP G p /\
     op_taint tn1 (Var p) = op_taint tn (Var p)` by
    (gen_tac >> disch_tac >> asm_rewrite_tac[] >>
     irule checks_scalar_keeps_old >> qexists_tac `st` >> simp[]) >>
  qpat_x_assum `s1 = _` kall_tac >> qpat_x_assum `G1 = _` kall_tac >>
  qpat_x_assum `tn1 = _` kall_tac >>
  suspend "iszero"
QED

Resume compile_entry_value_check_ptr_endpoint_frame[iszero]:
  `!fuel. step_inst fuel ctx
    (mk_inst (st.cs_next_id + 1) ISZERO
      [Var (STRING #"%" (toString st.cs_next_var))]
      [STRING #"%" (toString (st.cs_next_var + 1))]) s1 =
    OK (update_var (STRING #"%" (toString (st.cs_next_var + 1))) 1w s1)` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def, exec_pure1_def,
         bool_to_word_def] >>
  drule dispatch_scalar_update_ptr_endpoint >>
  disch_then (qspecl_then [`fn`, `bb`] mp_tac) >>
  disch_then (qspecl_then [`st with cs_next_var := st.cs_next_var + 1`,
    `st'`, `lo`, `PG`, `G1`, `tn1`] mp_tac) >>
  (impl_tac >- fs[arithmeticTheory.ADD1]) >> strip_tac >>
  rename1 `vars_pc_only s1 s2` >> rename1 `G2 = step_prov PG G1 _ _` >>
  rename1 `op_taint tn2 (Var (STRING #"%" (toString (st.cs_next_var + 1)))) = {}` >>
  `!p. not_fresh_at st p ==> lookup_var p s2 = lookup_var p s1 /\
     FLOOKUP G2 p = FLOOKUP G1 p /\
     op_taint tn2 (Var p) = op_taint tn1 (Var p)` by
    (gen_tac >> disch_tac >> asm_rewrite_tac[] >>
     irule checks_scalar_keeps_old >> qexists_tac `st` >> simp[]) >>
  qpat_x_assum `s2 = _` kall_tac >> qpat_x_assum `G2 = _` kall_tac >>
  qpat_x_assum `tn2 = _` kall_tac >>
  `gas_path_mem ctx fn s2 0 (OK (s2 with vs_inst_idx := SUC s2.vs_inst_idx)) /\
   (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s2,G2,tn2) []
     (OK (s2 with vs_inst_idx := SUC s2.vs_inst_idx),G2,tn2))` by
    (irule assert_pass_forward >> simp[] >>
     qexistsl_tac [`st.cs_next_id + 2`,
       `Var (STRING #"%" (toString (st.cs_next_var + 1)))`, `1w`] >>
     fs[ADD1]) >>
  `gas_path_mem ctx fn s 0 (OK s2)` by metis_tac[checks_mem_then] >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK s2,G2,tn2)` by
    (irule checks_joint_then >> qexistsl_tac [`G1`, `tn1`, `s1`] >> simp[]) >>
  `gas_path_mem ctx fn s 0 (OK (s2 with vs_inst_idx := SUC s2.vs_inst_idx))` by
    metis_tac[checks_mem_then] >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (s2 with vs_inst_idx := SUC s2.vs_inst_idx),G2,tn2)` by
    (irule checks_joint_then >> qexistsl_tac [`G2`, `tn2`, `s2`] >> simp[]) >>
  qexistsl_tac [`s2 with vs_inst_idx := SUC s2.vs_inst_idx`, `G2`, `tn2`] >>
  `vars_pc_only s s2` by metis_tac[vars_pc_only_trans] >>
  `allocas_from lo (s2 with vs_inst_idx := SUC s2.vs_inst_idx) /\
   (ctx_has_dalloca ctx ==>
    allocas_below_fmp (s2 with vs_inst_idx := SUC s2.vs_inst_idx))` by
    (fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  simp[vars_pc_only_inst_idx, control_moves_keep_vars, lookup_var_def] >>
  rpt strip_tac >>
  `ptr_safe_run D lo fuel ctx fn PG G2 tn2 s2` suffices_by metis_tac[] >>
  irule assert_pass_ptr_continuation >> simp[] >>
  qexistsl_tac [`st.cs_next_id + 2`,
    `Var (STRING #"%" (toString (st.cs_next_var + 1)))`, `1w`] >>
  fs[arithmeticTheory.ADD1]
QED

Finalise compile_entry_value_check_ptr_endpoint_frame[local]

Theorem compile_entry_size_check_ptr_endpoint_frame[local]:
  compile_entry_checks m T st = ((),st') /\
  (4 < m ==> fn_has_code st st' fn) /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  m <= LENGTH s.vs_call_ctx.cc_calldata /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) ==>
  ?u G' tn'.
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,G',tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st' u /\ ~u.vs_halted /\
    u.vs_current_bb = st'.cs_current_bb /\
    u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!p. not_fresh_at st p ==> lookup_var p u = lookup_var p s /\
      FLOOKUP G' p = FLOOKUP G p /\ op_taint tn' (Var p) = op_taint tn (Var p)) /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u) ==>
         !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  Cases_on `4 < m`
  >- (strip_tac >> `fn_has_code st st' fn` by metis_tac[] >> drule_all compile_entry_checks_size_layout >> strip_tac >>
      suspend "size") >>
  simp[compile_entry_checks_def, comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt strip_tac >> gvs[] >> qexistsl_tac [`s`, `G`, `tn`] >> simp[vars_pc_only_refl, cj 1 gas_path_mem_rules, cj 1 gas_origin_ptr_path_rules]
QED

Resume compile_entry_size_check_ptr_endpoint_frame[size]:
  `!fuel. step_inst fuel ctx
    (mk_inst st.cs_next_id CALLDATASIZE [] [STRING #"%" (toString st.cs_next_var)]) s =
    OK (update_var (STRING #"%" (toString st.cs_next_var))
      (n2w (LENGTH s.vs_call_ctx.cc_calldata)) s)` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def, exec_read0_def] >>
  drule dispatch_scalar_update_ptr_endpoint >>
  disch_then (qspecl_then [`fn`, `bb`] mp_tac) >>
  disch_then (qspecl_then [`st`, `st with cs_next_var := st.cs_next_var + 1`,
    `lo`, `PG`, `G`, `tn`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `vars_pc_only s s1` >> rename1 `G1 = step_prov PG G _ _` >>
  rename1 `op_taint tn1 (Var _) = {}` >>
  `!p. not_fresh_at st p ==> lookup_var p s1 = lookup_var p s /\
     FLOOKUP G1 p = FLOOKUP G p /\
     op_taint tn1 (Var p) = op_taint tn (Var p)` by
    (gen_tac >> disch_tac >> asm_rewrite_tac[] >>
     irule checks_scalar_keeps_old >> qexists_tac `st` >> simp[]) >>
  qpat_x_assum `s1 = _` kall_tac >> qpat_x_assum `G1 = _` kall_tac >>
  qpat_x_assum `tn1 = _` kall_tac >>
  suspend "lt"
QED

Resume compile_entry_size_check_ptr_endpoint_frame[lt]:
  `m < dimword (:256)` by decide_tac >>
  `!fuel. step_inst fuel ctx
    (mk_inst (st.cs_next_id + 1) LT
      [Var (STRING #"%" (toString st.cs_next_var)); Lit (n2w m)]
      [STRING #"%" (toString (st.cs_next_var + 1))]) s1 =
    OK (update_var (STRING #"%" (toString (st.cs_next_var + 1))) 0w s1)` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def, exec_pure2_def,
         eval_operand_def, word_lo_n2w, bool_to_word_def] >>
  drule dispatch_scalar_update_ptr_endpoint >>
  disch_then (qspecl_then [`fn`, `bb`] mp_tac) >>
  disch_then (qspecl_then [`st with cs_next_var := st.cs_next_var + 1`,
    `st with cs_next_var := st.cs_next_var + 2`, `lo`, `PG`, `G1`, `tn1`] mp_tac) >>
  (impl_tac >- fs[arithmeticTheory.ADD1, op_taint_def]) >> strip_tac >>
  rename1 `vars_pc_only s1 s2` >> rename1 `G2 = step_prov PG G1 _ _` >>
  rename1 `op_taint tn2 (Var (STRING #"%" (toString (st.cs_next_var + 1)))) = {}` >>
  `!p. not_fresh_at st p ==> lookup_var p s2 = lookup_var p s1 /\
     FLOOKUP G2 p = FLOOKUP G1 p /\
     op_taint tn2 (Var p) = op_taint tn1 (Var p)` by
    (gen_tac >> disch_tac >> asm_rewrite_tac[] >>
     irule checks_scalar_keeps_old >> qexists_tac `st` >> simp[]) >>
  qpat_x_assum `s2 = _` kall_tac >> qpat_x_assum `G2 = _` kall_tac >>
  qpat_x_assum `tn2 = _` kall_tac >>
  suspend "iszero"
QED

Resume compile_entry_size_check_ptr_endpoint_frame[iszero]:
  `!fuel. step_inst fuel ctx
    (mk_inst (st.cs_next_id + 2) ISZERO
      [Var (STRING #"%" (toString (st.cs_next_var + 1)))]
      [STRING #"%" (toString (st.cs_next_var + 2))]) s2 =
    OK (update_var (STRING #"%" (toString (st.cs_next_var + 2))) 1w s2)` by
    simp[step_inst_non_invoke, step_inst_base_opcode_eqs, mk_inst_def, exec_pure1_def,
         bool_to_word_def] >>
  drule dispatch_scalar_update_ptr_endpoint >>
  disch_then (qspecl_then [`fn`, `bb`] mp_tac) >>
  disch_then (qspecl_then [`st with cs_next_var := st.cs_next_var + 2`,
    `st'`, `lo`, `PG`, `G2`, `tn2`] mp_tac) >>
  (impl_tac >- fs[arithmeticTheory.ADD1]) >> strip_tac >>
  rename1 `vars_pc_only s2 s3` >> rename1 `G3 = step_prov PG G2 _ _` >>
  rename1 `op_taint tn3 (Var (STRING #"%" (toString (st.cs_next_var + 2)))) = {}` >>
  `!p. not_fresh_at st p ==> lookup_var p s3 = lookup_var p s2 /\
     FLOOKUP G3 p = FLOOKUP G2 p /\
     op_taint tn3 (Var p) = op_taint tn2 (Var p)` by
    (gen_tac >> disch_tac >> asm_rewrite_tac[] >>
     irule checks_scalar_keeps_old >> qexists_tac `st` >> simp[]) >>
  qpat_x_assum `s3 = _` kall_tac >> qpat_x_assum `G3 = _` kall_tac >>
  qpat_x_assum `tn3 = _` kall_tac >>
  `gas_path_mem ctx fn s3 0 (OK (s3 with vs_inst_idx := SUC s3.vs_inst_idx)) /\
   (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s3,G3,tn3) []
     (OK (s3 with vs_inst_idx := SUC s3.vs_inst_idx),G3,tn3))` by
    (irule assert_pass_forward >> simp[] >>
     qexistsl_tac [`st.cs_next_id + 3`,
       `Var (STRING #"%" (toString (st.cs_next_var + 2)))`, `1w`] >> fs[ADD1]) >>
  `gas_path_mem ctx fn s 0 (OK s2)` by metis_tac[checks_mem_then] >>
  `gas_path_mem ctx fn s 0 (OK s3)` by metis_tac[checks_mem_then] >>
  `gas_path_mem ctx fn s 0 (OK (s3 with vs_inst_idx := SUC s3.vs_inst_idx))` by
    metis_tac[checks_mem_then] >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK s2,G2,tn2)` by
    (irule checks_joint_then >> qexistsl_tac [`G1`, `tn1`, `s1`] >> simp[]) >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK s3,G3,tn3)` by
    (irule checks_joint_then >> qexistsl_tac [`G2`, `tn2`, `s2`] >> simp[]) >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (s3 with vs_inst_idx := SUC s3.vs_inst_idx),G3,tn3)` by
    (irule checks_joint_then >> qexistsl_tac [`G3`, `tn3`, `s3`] >> simp[]) >>
  qexistsl_tac [`s3 with vs_inst_idx := SUC s3.vs_inst_idx`, `G3`, `tn3`] >>
  `vars_pc_only s s3` by metis_tac[vars_pc_only_trans] >>
  `allocas_from lo (s3 with vs_inst_idx := SUC s3.vs_inst_idx) /\
   (ctx_has_dalloca ctx ==>
    allocas_below_fmp (s3 with vs_inst_idx := SUC s3.vs_inst_idx))` by
    (fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  simp[vars_pc_only_inst_idx, control_moves_keep_vars, lookup_var_def] >>
  rpt strip_tac >>
  `ptr_safe_run D lo fuel ctx fn PG G3 tn3 s3` suffices_by metis_tac[] >>
  irule assert_pass_ptr_continuation >> simp[] >>
  qexistsl_tac [`st.cs_next_id + 3`,
    `Var (STRING #"%" (toString (st.cs_next_var + 2)))`, `1w`] >>
  fs[arithmeticTheory.ADD1]
QED

Finalise compile_entry_size_check_ptr_endpoint_frame[local]

Theorem compile_entry_value_check_ptr_endpoint:
  compile_entry_checks 4 pay st = ((),st') /\
  (~pay ==> fn_has_code st st' fn) /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (pay \/ s.vs_call_ctx.cc_callvalue = 0w) ==>
  ?u G' tn'.
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,G',tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st' u /\ ~u.vs_halted /\
    u.vs_current_bb = st'.cs_current_bb /\
    u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u) ==>
         !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  mp_tac (SPEC_ALL compile_entry_value_check_ptr_endpoint_frame) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`u`,`G'`,`tn'`] strip_assume_tac) >>
  qexistsl_tac [`u`,`G'`,`tn'`] >> asm_rewrite_tac[]
QED

Theorem compile_entry_size_check_ptr_endpoint:
  compile_entry_checks m T st = ((),st') /\
  (4 < m ==> fn_has_code st st' fn) /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  m <= LENGTH s.vs_call_ctx.cc_calldata /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) ==>
  ?u G' tn'.
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK u,G',tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st' u /\ ~u.vs_halted /\
    u.vs_current_bb = st'.cs_current_bb /\
    u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u) ==>
         !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  mp_tac (SPEC_ALL compile_entry_size_check_ptr_endpoint_frame) >>
  asm_rewrite_tac[] >>
  disch_then (qx_choosel_then [`u`,`G'`,`tn'`] strip_assume_tac) >>
  qexistsl_tac [`u`,`G'`,`tn'`] >> asm_rewrite_tac[]
QED

Theorem compile_entry_checks_ptr_endpoint_frame:
  compile_entry_checks m pay st = ((),st') /\ fn_has_code st st' fn /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (pay \/ s.vs_call_ctx.cc_callvalue = 0w) /\
  m <= LENGTH s.vs_call_ctx.cc_calldata /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) ==>
  ?u G' tn'.
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D, lo, explicit, ctx, fn, PG) (s, G, tn) [] (OK u, G', tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st' u /\ ~u.vs_halted /\
    u.vs_current_bb = st'.cs_current_bb /\
    u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!p. not_fresh_at st p ==> lookup_var p u = lookup_var p s /\
      FLOOKUP G' p = FLOOKUP G p /\ op_taint tn' (Var p) = op_taint tn (Var p)) /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u) ==>
         !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >> drule_all compile_entry_checks_split >> strip_tac >>
  drule compile_entry_value_check_ptr_endpoint_frame >>
  disch_then (qspecl_then [`tn`, `s`, `lo`, `fn`, `ctx`, `PG`, `G`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `vars_pc_only s s1` >>
  rename1 `tn1.t_mem = tn.t_mem` >>
  rename1 `ptr_safe_run _ _ _ _ _ _ G1 tn1 s1` >>
  `s1.vs_call_ctx = s.vs_call_ctx` by metis_tac[vars_pc_only_fields] >>
  drule compile_entry_size_check_ptr_endpoint_frame >>
  disch_then (qspecl_then [`tn1`, `s1`, `lo`, `fn`, `ctx`, `PG`, `G1`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >>
  rename1 `vars_pc_only s1 s2` >>
  `gas_path_mem ctx fn s 0 (OK s2)` by metis_tac[checks_mem_then] >>
  `!D explicit. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK s2,G',tn')` by
    (irule checks_joint_then >> qexistsl_tac [`G1`, `tn1`, `s1`] >> simp[]) >>
  qexistsl_tac [`s2`, `G'`, `tn'`] >>
  `st.cs_next_var <= mid.cs_next_var` by
    (Cases_on `pay` >> fs[] >>
     drule_all compile_entry_checks_value_layout >> simp[]) >>
  simp[] >> metis_tac[vars_pc_only_trans, not_fresh_at_mono]
QED

Theorem compile_entry_checks_ptr_endpoint:
  compile_entry_checks m pay st = ((),st') /\ fn_has_code st st' fn /\
  fresh_vars_wrt st s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (pay \/ s.vs_call_ctx.cc_callvalue = 0w) /\
  m <= LENGTH s.vs_call_ctx.cc_calldata /\
  LENGTH s.vs_call_ctx.cc_calldata < dimword (:256) ==>
  ?u G' tn'.
    gas_path_mem ctx fn s 0 (OK u) /\
    (!D explicit. gas_origin_ptr_path (D, lo, explicit, ctx, fn, PG) (s, G, tn) [] (OK u, G', tn')) /\
    vars_pc_only s u /\ fresh_vars_wrt st' u /\ ~u.vs_halted /\
    u.vs_current_bb = st'.cs_current_bb /\
    u.vs_inst_idx = LENGTH st'.cs_current_insts /\
    allocas_from lo u /\ (ctx_has_dalloca ctx ==> allocas_below_fmp u) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!D. (!fuel. ptr_safe_run D lo fuel ctx fn PG G' tn' u) ==>
         !fuel. ptr_safe_run D lo fuel ctx fn PG G tn s)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  mp_tac compile_entry_checks_ptr_endpoint_frame >>
  asm_rewrite_tac[] >> metis_tac[]
QED
