(* Clean scalar validation fragments used by calldata decoders. *)
Theory calldataClampPtr
Ancestors bodyPtrBopScalarCompile bodyPtrBopScalarDynamic bodyPtrBopScalarSeq bodyPtrBopScalarOutcome instSeqComposePtr
  fragGasSeqPtr calldataDecodePtr fragGasOriginPtr fragGasSeqPtr memSafeRun instMemFrontier venomInstProofs abiDecoderClamp abiEncoder compileEnv loweringStateRelDefs emitHelper exprLoweringProps
  unitTransformDefs fragExec venomInst list arithmetic words bodyPtrDefs decoderGhostFramePtr
  ptrDiscipline ptrSafeRun venomState venomExecSemantics entryDispatchPtr
  fragExecPtr ghostPcTransportPtr finite_map pred_set codegenRel instIdxIndep contextCodegenRel

Theorem calldata_clamp_instructions:
  compile_abi_clamp_basetype op clamp sa = ((),sb) ==>
  sb.cs_current_bb = sa.cs_current_bb /\ sb.cs_blocks = sa.cs_blocks /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  (emitted_insts sa sb = [] \/
   ?opc shift signed.
     MEM opc [SIGNEXTEND; SHR; SHL] /\
     emitted_insts sa sb =
       [mk_inst sa.cs_next_id opc [Lit shift; op]
          ["%" ++ toString sa.cs_next_var];
        mk_inst (sa.cs_next_id + 1) (if signed then EQ else ISZERO)
          (if signed then [op; Var ("%" ++ toString sa.cs_next_var)]
           else [Var ("%" ++ toString sa.cs_next_var)])
          ["%" ++ toString (sa.cs_next_var + 1)];
        mk_inst (sa.cs_next_id + 2) ASSERT
          [Var ("%" ++ toString (sa.cs_next_var + 1))] []])
Proof
  Cases_on `clamp`
  >- simp[compile_abi_clamp_basetype_def, comp_return_def, emitted_insts_def] >>
  TRY (rename1 `IntClamp bits signed` >> Cases_on `signed`) >>
  simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def,
       compile_abi_bytes_clamp_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, emit_op_def, emit_void_def, emit_inst_def,
       fresh_var_def, fresh_id_def, emit_def] >>
  strip_tac >> gvs[emitted_insts_def, APPEND_ASSOC, DROP_PREFIX] >>
  metis_tac[]
QED

(* A clean scalar is not necessarily provenance-free.  Signed validation
   compares two variables, and therefore needs a provenance side condition. *)
Theorem clamp_comparison_unmatched_provenance:
  FLOOKUP G u <> NONE /\ FLOOKUP G v = NONE ==>
  ~access_ok lo G fn (mk_inst id EQ [Var u; Var v] [out]) s
Proof
  simp[access_ok_def, mk_inst_def, FLOOKUP_DEF] >> metis_tac[]
QED

Theorem clamp_scalar_step_safe_mode:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  step_inst fuel ctx (mk_inst id opc ops outs) s = OK t /\
  t.vs_requests = s.vs_requests /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ptr_safe_step retaint D lo fuel ctx fn PG G tn (mk_inst id opc ops outs) s
Proof
  strip_tac >>
  `!op. MEM op ops ==> op_taint tn op = {}` by gvs[EVERY_MEM] >>
  `!u. MEM (Var u) ops ==> u NOTIN FDOM G` by
    (gvs[EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `!op. MEM op ops ==> op_prov G op = NONE`
       (qspec_then `Var u` mp_tac) >>
     simp[op_prov_def, FLOOKUP_DEF]) >>
  fs[MEM] >>
  gvs[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
      mk_inst_def, source_memory_write_ranges_def,
      source_memory_read_ranges_def] >> metis_tac[MEM]
QED

Theorem clamp_scalar_step_safe:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  step_inst fuel ctx (mk_inst id opc ops outs) s = OK t /\
  t.vs_requests = s.vs_requests /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ptr_safe_step F D lo fuel ctx fn PG G tn (mk_inst id opc ops outs) s
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] clamp_scalar_step_safe_mode))
QED

Theorem clamp_scalar_out_taint:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {}) ops ==>
  out_taint tn (mk_inst id opc ops outs) s = {}
Proof
  strip_tac >> fs[MEM] >>
  (namedCases_on `ops` ["", "a rest"]
  >- simp[out_taint_def, mk_inst_def] >>
  namedCases_on `rest` ["", "b more"]
  >- (Cases_on `eval_operand a s` >> gvs[out_taint_def, mk_inst_def]) >>
  namedCases_on `more` ["", "c tail"]
  >- (Cases_on `eval_operand a s` >>
      gvs[out_taint_def, mk_inst_def, shift_taint_def, EXTENSION]) >>
  Cases_on `tail` >> simp[out_taint_def, mk_inst_def])
QED

Theorem clamp_scalar_output_ghost:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {}) ops ==>
  op_prov (step_prov PG G (mk_inst id opc ops [out]) t) (Var out) = NONE /\
  op_taint (step_taint (mk_inst id opc ops [out]) s t tn) (Var out) = {}
Proof
  strip_tac >> drule_all clamp_scalar_out_taint >> strip_tac >>
  simp[op_taint_def, step_taint_def, mk_inst_def, set_var_taint_def,
       FLOOKUP_UPDATE] >>
  fs[MEM] >> simp[op_prov_def, step_prov_def, out_prov_def,
    set_prov_def, mk_inst_def, FLOOKUP_DRESTRICT]
QED

Theorem clamp_scalar_state_frame:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  step_inst_base (mk_inst id opc ops outs) s = OK t ==>
  ?vars. t = s with vs_vars := vars
Proof
  strip_tac >> fs[MEM] >> gvs[] >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [mk_inst_def] >>
  simp_tac bool_ss [step_inst_base_opcode_eqs, instruction_accessors,
                    instruction_accfupds, combinTheory.K_THM, opcode_case_def] >>
  simp[exec_pure2_def, exec_pure1_def, AllCaseEqs(), update_var_def] >>
  rpt strip_tac >> gvs[] >> simp[venom_state_component_equality]
QED

Theorem clamp_scalar_taint_frame:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  step_inst_base (mk_inst id opc ops outs) s = OK t ==>
  (step_taint (mk_inst id opc ops outs) s t tn).t_mem = tn.t_mem /\
  (step_taint (mk_inst id opc ops outs) s t tn).t_stor = tn.t_stor /\
  (step_taint (mk_inst id opc ops outs) s t tn).t_trans = tn.t_trans /\
  (step_taint (mk_inst id opc ops outs) s t tn).t_imm = tn.t_imm
Proof
  strip_tac >> drule_all clamp_scalar_state_frame >> strip_tac >>
  gvs[] >> fs[MEM] >>
  simp[step_taint_def, mem_taint_def, new_site_bytes_def,
       step_writes_def, written_taint_def, mk_inst_def,
       source_memory_write_ranges_def, adopt_reset_def,
       store_taint_def, imm_taint_def, range_bytes_def, FLOOKUP_DEF,
       EXTENSION, SF CONJ_ss] >>
  namedCases_on `ops` ["", "a rest"] >> simp[] >>
  namedCases_on `rest` ["", "b more"] >> simp[] >>
  namedCases_on `more` ["", "c tail"] >> simp[] >>
  Cases_on `tail` >> simp[]
QED

Theorem clamp_scalar_continuation_mode:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id opc ops outs) /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!fuel. ptr_safe_run retaint D lo fuel ctx fn PG
    (step_prov PG G (mk_inst id opc ops outs) t)
    (mode_step_taint retaint (mk_inst id opc ops outs) s t tn)
    (t with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  !fuel. ptr_safe_run retaint D lo fuel ctx fn PG G tn s
Proof
  strip_tac >>
  `?vars. t = s with vs_vars := vars` by metis_tac[clamp_scalar_state_frame] >>
  `opc <> INVOKE /\ ~is_terminator opc` by (fs[MEM, is_terminator_def]) >>
  `!fuel. step_inst fuel ctx (mk_inst id opc ops outs) s = OK t` by
    simp[step_inst_non_invoke, mk_inst_def] >>
  gen_tac >> irule ptr_safe_run_scalar_continuation_mode >>
  qexistsl_tac [`bb`, `mk_inst id opc ops outs`, `t`] >>
  simp[mk_inst_def] >>
  irule (SRULE [mk_inst_def] clamp_scalar_step_safe_mode) >>
  simp[GSYM mk_inst_def] >> fs[MEM]
QED

Theorem clamp_scalar_continuation:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME (mk_inst id opc ops outs) /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!fuel. ptr_safe_run F D lo fuel ctx fn PG
    (step_prov PG G (mk_inst id opc ops outs) t)
    (step_taint (mk_inst id opc ops outs) s t tn)
    (t with vs_inst_idx := SUC s.vs_inst_idx)) ==>
  !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s
Proof
  ACCEPT_TAC (REWRITE_RULE [mode_step_taint_false] (Q.INST [`retaint` |-> `F`] clamp_scalar_continuation_mode))
QED

Theorem clamp_scalar_indexed_continuation_mode:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb n = SOME (mk_inst id opc ops outs) /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!fuel. ptr_safe_run retaint D lo fuel ctx fn PG
    (step_prov PG G (mk_inst id opc ops outs) t)
    (mode_step_taint retaint (mk_inst id opc ops outs) s t tn)
    (t with vs_inst_idx := SUC n)) ==>
  !fuel. ptr_safe_run retaint D lo fuel ctx fn PG G tn (s with vs_inst_idx := n)
Proof
  strip_tac >>
  `opc <> INVOKE /\ ~is_terminator opc` by fs[MEM, is_terminator_def] >>
  `~is_terminator (mk_inst id opc ops outs).inst_opcode` by simp[mk_inst_def] >>
  `step_inst_base (mk_inst id opc ops outs) (s with vs_inst_idx := n) =
     OK (t with vs_inst_idx := n)` by
    simp[step_inst_inst_idx_indep, exec_result_map_def] >>
  irule clamp_scalar_continuation_mode >>
  simp_tac (srw_ss()) [allocas_from_def, allocas_below_fmp_def] >>
  asm_rewrite_tac[GSYM allocas_from_def, GSYM allocas_below_fmp_def] >>
  goal_assum $ drule_at (Pat `get_instruction`) >>
  qexists_tac `t with vs_inst_idx := n` >>
  fs[MEM] >> gvs[step_prov_inst_idx, step_taint_inst_idx, mode_step_taint_non_alloca, mk_inst_def]
QED

Theorem clamp_scalar_indexed_continuation:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb n = SOME (mk_inst id opc ops outs) /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  (!fuel. ptr_safe_run F D lo fuel ctx fn PG
    (step_prov PG G (mk_inst id opc ops outs) t)
    (step_taint (mk_inst id opc ops outs) s t tn)
    (t with vs_inst_idx := SUC n)) ==>
  !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn (s with vs_inst_idx := n)
Proof
  ACCEPT_TAC (REWRITE_RULE [mode_step_taint_false] (Q.INST [`retaint` |-> `F`] clamp_scalar_indexed_continuation_mode))
QED

Theorem clamp_scalar_lookup_frame:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\ ~MEM x outs ==>
  lookup_var x t = lookup_var x s
Proof
  strip_tac >> fs[MEM] >> gvs[] >>
  qpat_x_assum `step_inst_base _ _ = _` mp_tac >>
  simp_tac (srw_ss()) [mk_inst_def] >>
  simp_tac bool_ss [step_inst_base_opcode_eqs, instruction_accessors,
                    instruction_accfupds, combinTheory.K_THM, opcode_case_def] >>
  simp[exec_pure2_def, exec_pure1_def, AllCaseEqs(), update_var_def] >>
  rpt strip_tac >> gvs[lookup_var_def, FLOOKUP_UPDATE]
QED

Theorem clamp_scalar_sequence_check[local]:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  !D k. ptr_inst_ok D lo 0 ctx fn G tn (mk_inst id opc ops outs)
    (s with vs_inst_idx := k)
Proof
  strip_tac >> rpt gen_tac >>
  `?vars. t = s with vs_vars := vars` by metis_tac[clamp_scalar_state_frame] >>
  `opc <> INVOKE /\ ~is_terminator opc` by fs[MEM, is_terminator_def] >>
  `step_inst 0 ctx (mk_inst id opc ops outs) (s with vs_inst_idx := k) =
    OK (t with vs_inst_idx := k)` by
    simp[step_inst_non_invoke, mk_inst_def, step_inst_inst_idx_indep,
      exec_result_map_def] >>
  `ptr_safe_step F D lo 0 ctx fn PG G tn (mk_inst id opc ops outs)
    (s with vs_inst_idx := k)` by
    (irule clamp_scalar_step_safe >> simp[] >>
     fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  fs[ptr_safe_step_def]
QED

Theorem clamp_scalar_indexed_origin[local]:
  MEM opc [SIGNEXTEND; SHR; SHL; EQ; ISZERO; ASSERT] /\
  EVERY (\op. op_taint tn op = {} /\ op_prov G op = NONE) ops /\
  ~s.vs_halted /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb n = SOME (mk_inst id opc ops outs) /\
  step_inst_base (mk_inst id opc ops outs) s = OK t /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s with vs_inst_idx := n,G,tn) []
    (OK (t with vs_inst_idx := SUC n),
     step_prov PG G (mk_inst id opc ops outs) t,
     step_taint (mk_inst id opc ops outs) s t tn)
Proof
  strip_tac >>
  `?vars. t = s with vs_vars := vars` by
    metis_tac[clamp_scalar_state_frame] >>
  `opc <> INVOKE` by fs[MEM] >>
  `~is_terminator (mk_inst id opc ops outs).inst_opcode` by
    (fs[MEM] >> simp[mk_inst_def, is_terminator_def]) >>
  `step_inst 0 ctx (mk_inst id opc ops outs) s = OK t` by
    simp[step_inst_non_invoke, mk_inst_def] >>
  `ptr_safe_step F D lo 0 ctx fn PG G tn (mk_inst id opc ops outs)
      (s with vs_inst_idx := n)` by
    (`allocas_from lo (s with vs_inst_idx := n)` by
       (simp_tac (srw_ss()) [allocas_from_def] >>
        qpat_assum `allocas_from lo s`
          (ACCEPT_TAC o REWRITE_RULE [allocas_from_def])) >>
     `step_inst_base (mk_inst id opc ops outs) (s with vs_inst_idx := n) =
       OK (t with vs_inst_idx := n)` by
       simp[step_inst_inst_idx_indep, exec_result_map_def] >>
     `step_inst 0 ctx (mk_inst id opc ops outs) (s with vs_inst_idx := n) =
       OK (t with vs_inst_idx := n)` by
       simp[step_inst_non_invoke, mk_inst_def] >>
     `t.vs_requests = s.vs_requests` by
       (qpat_assum `t = s with vs_vars := vars` SUBST1_TAC >> simp[]) >>
     mp_tac (Q.INST [`s` |-> `s with vs_inst_idx := n`,
       `t` |-> `t with vs_inst_idx := n`, `fuel` |-> `0:num`]
       (SPEC_ALL clamp_scalar_step_safe)) >> simp[allocas_below_fmp_def] >>
     fs[allocas_below_fmp_def]) >>
  irule (Q.INST [`i` |-> `mk_inst id opc ops outs`]
    calldataDecodePtrTheory.decoder_indexed_origin_step) >>
  fs[ptr_safe_step_def, MEM, mk_inst_def, is_terminator_def,
    inst_mem_below_frontier_def, inst_dload_in_section_def,
    source_memory_read_ranges_def, source_memory_write_ranges_def] >> metis_tac[]
QED

Theorem calldata_clamp_overwrite_prefix_uniform_origin_joint:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    (!D. inst_seq_ptr F D lo ctx fn PG G tn (emitted_insts sa sb) s G' tn') /\
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK s',G',tn'))
Proof
  strip_tac >>
  drule calldata_clamp_instructions >> strip_tac
  >- (gvs[run_inst_seq_def] >>
      qexistsl_tac [`G`, `tn`] >>
      `s with vs_inst_idx := LENGTH sa.cs_current_insts = s` by
        simp[venom_state_component_equality] >> simp[inst_seq_ptr_def, cj 1 gas_origin_ptr_path_rules]) >>
  qabbrev_tac `v0 = "%" ++ toString sa.cs_next_var` >>
  qabbrev_tac `v1 = "%" ++ toString (sa.cs_next_var + 1)` >>
  qabbrev_tac `i0 = mk_inst sa.cs_next_id opc [Lit shift; op] [v0]` >>
  qabbrev_tac `i1 = mk_inst (sa.cs_next_id + 1) (if signed then EQ else ISZERO)
    (if signed then [op; Var v0] else [Var v0]) [v1]` >>
  qabbrev_tac `i2 = mk_inst (sa.cs_next_id + 2) ASSERT [Var v1] []` >>
  `emitted_insts sa sb = [i0;i1;i2]` by
    simp[Abbr `i0`, Abbr `i1`, Abbr `i2`, Abbr `v0`, Abbr `v1`] >>
  `?s1 s2. step_inst_base i0 s = OK s1 /\
     step_inst_base i1 s1 = OK s2 /\ step_inst_base i2 s2 = OK t` by
    (qpat_x_assum `run_inst_seq _ s = OK t` mp_tac >>
     simp[run_inst_seq_def, AllCaseEqs()] >> metis_tac[]) >>
  `?vars0. s1 = s with vs_vars := vars0` by
    (irule clamp_scalar_state_frame >>
     qexistsl_tac [`sa.cs_next_id`, `opc`, `[Lit shift;op]`, `[v0]`] >>
     simp[Abbr `i0`] >> fs[MEM]) >>
  `?vars1. s2 = s1 with vs_vars := vars1` by
    (irule clamp_scalar_state_frame >>
     qexistsl_tac [`sa.cs_next_id + 1`, `if signed then EQ else ISZERO`,
       `if signed then [op;Var v0] else [Var v0]`, `[v1]`] >>
     simp[Abbr `i1`] >> Cases_on `signed` >> simp[]) >>
  `?vars2. t = s2 with vs_vars := vars2` by
    (irule clamp_scalar_state_frame >>
     qexistsl_tac [`sa.cs_next_id + 2`, `ASSERT`, `[Var v1]`, `[]:string list`] >>
     simp[Abbr `i2`]) >>
  `(ctx_has_dalloca ctx ==> allocas_below_fmp s1) /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp s2)` by
    (qpat_assum `s2 = s1 with vs_vars := _` SUBST1_TAC >>
     qpat_assum `s1 = s with vs_vars := _` SUBST1_TAC >>
     conj_tac >> simp_tac (srw_ss()) [allocas_below_fmp_def] >>
     first_assum (ACCEPT_TAC o REWRITE_RULE [allocas_below_fmp_def])) >>
  `op <> Var v0` by
    (strip_tac >>
     qpat_x_assum `!x. op = Var x ==> _` drule >>
     simp[not_fresh_at_def, Abbr `v0`]) >>
  qabbrev_tac `G1 = step_prov PG G i0 s1` >>
  qabbrev_tac `tn1 = step_taint i0 s s1 tn` >>
  qabbrev_tac `G2 = step_prov PG G1 i1 s2` >>
  qabbrev_tac `tn2 = step_taint i1 s1 s2 tn1` >>
  qabbrev_tac `G3 = step_prov PG G2 i2 t` >>
  qabbrev_tac `tn3 = step_taint i2 s2 t tn2` >>
  suspend "ghost_frames"
QED

Resume calldata_clamp_overwrite_prefix_uniform_origin_joint[ghost_frames]:
  `op_taint tn1 op = {} /\ op_prov G1 op = NONE` by
    (Cases_on `op` >>
     gvs[Abbr `tn1`, Abbr `G1`, Abbr `i0`, op_prov_def,
       op_taint_def, step_prov_other_output, step_taint_other_output, mk_inst_def]) >>
  `op_prov G1 (Var v0) = NONE /\ op_taint tn1 (Var v0) = {}` by
    (simp[Abbr `tn1`, Abbr `G1`, Abbr `i0`] >>
     irule clamp_scalar_output_ghost >>
     simp[op_taint_def] >> fs[MEM]) >>
  `op_prov G2 (Var v1) = NONE /\ op_taint tn2 (Var v1) = {}` by
    (simp_tac (srw_ss()) [Abbr `tn2`, Abbr `G2`, Abbr `i1`] >>
     irule clamp_scalar_output_ghost >> Cases_on `signed` >> simp[]) >>
  `tn1.t_mem = tn.t_mem /\ tn1.t_stor = tn.t_stor /\
   tn1.t_trans = tn.t_trans /\ tn1.t_imm = tn.t_imm` by
    (simp_tac (srw_ss()) [Abbr `tn1`, Abbr `i0`] >>
     irule clamp_scalar_taint_frame >>
     fs[MEM]) >>
  `tn2.t_mem = tn1.t_mem /\ tn2.t_stor = tn1.t_stor /\
   tn2.t_trans = tn1.t_trans /\ tn2.t_imm = tn1.t_imm` by
    (simp_tac (srw_ss()) [Abbr `tn2`, Abbr `i1`] >>
     irule clamp_scalar_taint_frame >> Cases_on `signed` >> fs[]) >>
  `tn3.t_mem = tn2.t_mem /\ tn3.t_stor = tn2.t_stor /\
   tn3.t_trans = tn2.t_trans /\ tn3.t_imm = tn2.t_imm` by
    (simp_tac (srw_ss()) [Abbr `tn3`, Abbr `i2`] >>
     irule clamp_scalar_taint_frame >> fs[]) >>
  `!x. not_fresh_at sa x ==> x <> v0 /\ x <> v1` by
    (simp[not_fresh_at_def, Abbr `v0`, Abbr `v1`] >>
     metis_tac[LESS_EQ_REFL, arithmeticTheory.LESS_EQ_ADD]) >>
  `!x. not_fresh_at sa x ==> FLOOKUP G3 x = FLOOKUP G x /\
     op_taint tn3 (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> simp[Abbr `G3`, Abbr `G2`, Abbr `G1`,
       Abbr `tn3`, Abbr `tn2`, Abbr `tn1`, Abbr `i0`, Abbr `i1`, Abbr `i2`,
       mk_inst_def, step_prov_other_output, step_taint_other_output]) >>
  `!D. inst_seq_ptr F D lo ctx fn PG G tn (emitted_insts sa sb) s G3 tn3` by
    suspend "sequence" >>
  suspend "endpoint"
QED

Resume calldata_clamp_overwrite_prefix_uniform_origin_joint[endpoint]:
  `?bb. lookup_block sa.cs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb (LENGTH sa.cs_current_insts) = SOME i0 /\
    get_instruction bb (LENGTH sa.cs_current_insts + 1) = SOME i1 /\
    get_instruction bb (LENGTH sa.cs_current_insts + 2) = SOME i2` by
    (drule_all fn_has_code_same_block >> strip_tac >>
     qexists_tac `bb` >> simp[] >>
     first_x_assum (fn th => map_every (fn n => mp_tac (Q.SPEC n th))
       [`0`, `1`, `2`]) >> simp[]) >>
  `(!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G3 tn3
      (t with vs_inst_idx := LENGTH sa.cs_current_insts + 3)) ==>
    !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)` by
    suspend "continuation" >>
  `!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
    (OK (t with vs_inst_idx := LENGTH sb.cs_current_insts),G3,tn3)` by
    suspend "path" >>
  qexistsl_tac [`t with vs_inst_idx := LENGTH sb.cs_current_insts`, `G3`, `tn3`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `t with vs_inst_idx := LENGTH sa.cs_current_insts = t` by
    simp[venom_state_component_equality] >>
  simp[eval_op_inst_idx] >>
  conj_tac >- simp[venom_state_component_equality] >>
  rpt strip_tac >> Cases_on `a`
  >- fs[eval_operand_def]
  >- (rename1 `eval_operand (Var x) s = SOME v` >>
  `not_fresh_at sa x` by
    (qpat_x_assum `!y. Var x = Var y ==> _` (qspec_then `x` mp_tac) >> simp[]) >>
  `x <> v0 /\ x <> v1` by metis_tac[] >>
  `lookup_var x s1 = lookup_var x s` by
    (irule clamp_scalar_lookup_frame >>
     qexistsl_tac [`sa.cs_next_id`, `opc`, `[Lit shift;op]`, `[v0]`] >>
     simp[Abbr `i0`] >> fs[MEM]) >>
  `lookup_var x s2 = lookup_var x s1` by
    (irule clamp_scalar_lookup_frame >>
     qexistsl_tac [`sa.cs_next_id + 1`, `if signed then EQ else ISZERO`,
       `if signed then [op;Var v0] else [Var v0]`, `[v1]`] >>
     simp[Abbr `i1`] >> Cases_on `signed` >> simp[]) >>
  `lookup_var x t = lookup_var x s2` by
    (irule clamp_scalar_lookup_frame >>
     qexistsl_tac [`sa.cs_next_id + 2`, `ASSERT`, `[Var v1]`, `[]:string list`] >>
     simp[Abbr `i2`]) >>
  qpat_x_assum `lookup_var x t = _` mp_tac >>
  qpat_x_assum `eval_operand (Var x) s = _` mp_tac >>
  simp[eval_operand_def]) >>
  fs[eval_operand_def]
QED

Resume calldata_clamp_overwrite_prefix_uniform_origin_joint[continuation]:
  gen_tac >> strip_tac >>
  `!fuel. ptr_safe_run F D lo fuel ctx fn PG G2 tn2
     (s2 with vs_inst_idx := LENGTH sa.cs_current_insts + 2)` by
    (qunabbrev_tac `i2` >>
     irule clamp_scalar_indexed_continuation >>
     conj_tac >- asm_rewrite_tac[] >>
     reverse conj_tac >-
       (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
     goal_assum $ drule_at (Pat `get_instruction`) >>
     qexists_tac `t` >>
     simp[Abbr `G3`, Abbr `tn3`, allocas_from_def] >>
     qpat_x_assum `!fuel. ptr_safe_run F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[arithmeticTheory.ADD1]) >>
  `!fuel. ptr_safe_run F D lo fuel ctx fn PG G1 tn1
     (s1 with vs_inst_idx := LENGTH sa.cs_current_insts + 1)` by
    (qunabbrev_tac `i1` >>
     irule clamp_scalar_indexed_continuation >>
     conj_tac >- asm_rewrite_tac[] >>
     reverse conj_tac >-
       (qpat_x_assum `allocas_from lo s` mp_tac >> simp[allocas_from_def]) >>
     goal_assum $ drule_at (Pat `get_instruction`) >>
     qexists_tac `s2` >>
     simp[Abbr `G2`, Abbr `tn2`] >>
     conj_tac
     >- (qpat_x_assum `!fuel. ptr_safe_run F _ _ _ _ _ _ G2 tn2 _` mp_tac >>
         simp[arithmeticTheory.ADD1]) >>
     Cases_on `signed` >> simp[]) >>
  `!fuel. ptr_safe_run F D lo fuel ctx fn PG G tn
     (s with vs_inst_idx := LENGTH sa.cs_current_insts)` by
    (qunabbrev_tac `i0` >>
     irule clamp_scalar_indexed_continuation >>
     conj_tac >- asm_rewrite_tac[] >>
     reverse conj_tac >- asm_rewrite_tac[] >>
     goal_assum $ drule_at (Pat `get_instruction`) >>
     qexists_tac `s1` >>
     simp[Abbr `G1`, Abbr `tn1`, op_taint_def, op_prov_def] >>
     conj_tac
     >- (qpat_x_assum `!fuel. ptr_safe_run F _ _ _ _ _ _ G1 tn1 _` mp_tac >>
         simp[arithmeticTheory.ADD1]) >>
     fs[MEM]) >>
  qpat_x_assum `!fuel. ptr_safe_run F _ _ _ _ _ _ G tn (s with vs_inst_idx := _)` mp_tac >>
  qpat_x_assum `s.vs_inst_idx = _` (fn th => rewrite_tac[GSYM th]) >>
  simp[]
QED

Resume calldata_clamp_overwrite_prefix_uniform_origin_joint[path]:
  rpt gen_tac >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s with vs_inst_idx := LENGTH sa.cs_current_insts,G,tn) []
    (OK (s1 with vs_inst_idx := SUC (LENGTH sa.cs_current_insts)),G1,tn1)` by
    (simp_tac (srw_ss()) [Abbr `G1`, Abbr `tn1`, Abbr `i0`] >>
     irule clamp_scalar_indexed_origin >>
     simp[op_taint_def, op_prov_def] >> fs[MEM] >> metis_tac[]) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s1 with vs_inst_idx := LENGTH sa.cs_current_insts + 1,G1,tn1) []
    (OK (s2 with vs_inst_idx := SUC (LENGTH sa.cs_current_insts + 1)),G2,tn2)` by
    (simp_tac (srw_ss()) [Abbr `G2`, Abbr `tn2`, Abbr `i1`] >>
     irule clamp_scalar_indexed_origin >>
     simp[] >> conj_tac >- (Cases_on `signed` >> simp[]) >>
     conj_tac >- (Cases_on `signed` >> simp[]) >>
     simp[allocas_from_def] >> metis_tac[allocas_from_def]) >>
  `gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
    (s2 with vs_inst_idx := LENGTH sa.cs_current_insts + 2,G2,tn2) []
    (OK (t with vs_inst_idx := SUC (LENGTH sa.cs_current_insts + 2)),G3,tn3)` by
    (simp_tac (srw_ss()) [Abbr `G3`, Abbr `tn3`, Abbr `i2`] >>
     irule clamp_scalar_indexed_origin >>
     simp[allocas_from_def] >> metis_tac[allocas_from_def]) >>
  qpat_x_assum `s.vs_inst_idx = _` (fn th => assume_tac th) >>
  `s with vs_inst_idx := LENGTH sa.cs_current_insts = s` by
    simp[venom_state_component_equality] >>
  ntac 3 (qpat_x_assum `gas_origin_ptr_path F _ _ _ _` mp_tac) >>
  asm_rewrite_tac[arithmeticTheory.ADD1] >>
  POP_ASSUM_LIST (K all_tac) >>
  simp[venom_state_accfupds, arithmeticTheory.ADD_ASSOC] >>
  metis_tac[gas_origin_ptr_path_append, APPEND_NIL]
QED

Resume calldata_clamp_overwrite_prefix_uniform_origin_joint[sequence]:
  `!D k. ptr_inst_ok D lo 0 ctx fn G tn i0 (s with vs_inst_idx := k)` by
    (simp[Abbr `i0`] >> irule clamp_scalar_sequence_check >>
     simp[op_taint_def, op_prov_def] >> fs[MEM] >> metis_tac[]) >>
  `!D k. ptr_inst_ok D lo 0 ctx fn G1 tn1 i1 (s1 with vs_inst_idx := k)` by
    (simp[NoAsms, Abbr `i1`] >> rpt gen_tac >> irule clamp_scalar_sequence_check >>
     Cases_on `signed` >> fs[allocas_from_def] >> metis_tac[]) >>
  `!D k. ptr_inst_ok D lo 0 ctx fn G2 tn2 i2 (s2 with vs_inst_idx := k)` by
    (simp[NoAsms, Abbr `i2`] >> rpt gen_tac >> irule clamp_scalar_sequence_check >>
     fs[allocas_from_def] >> metis_tac[]) >>
  `ptr_inst_ok D lo 0 ctx fn G tn i0 s` by
    (qpat_x_assum `!D k. ptr_inst_ok D lo 0 ctx fn G tn i0 _`
      (qspecl_then [`D`, `s.vs_inst_idx`] mp_tac) >> simp[]) >>
  `!k. step_inst_base i1 (s1 with vs_inst_idx := k) =
      OK (s2 with vs_inst_idx := k)` by
    (Cases_on `signed` >>
     simp[NoAsms, Abbr `i1`, step_inst_inst_idx_indep, mk_inst_def,
          is_terminator_def] >> fs[mk_inst_def, exec_result_map_def]) >>
  `!k. step_inst_base i2 (s2 with vs_inst_idx := k) =
      OK (t with vs_inst_idx := k)` by
    (simp[NoAsms, Abbr `i2`, step_inst_inst_idx_indep, mk_inst_def,
          is_terminator_def] >>
     fs[mk_inst_def, exec_result_map_def]) >>
  qpat_x_assum `s1 = _` kall_tac >>
  qpat_x_assum `s2 = _` kall_tac >>
  qpat_x_assum `t = _` kall_tac >>
  qx_gen_tac `d` >>
  `ptr_inst_ok d lo 0 ctx fn G tn i0 s` by
    (qpat_x_assum `!D k. ptr_inst_ok D lo 0 ctx fn G tn i0 _`
      (qspecl_then [`d`, `s.vs_inst_idx`] mp_tac) >> simp[]) >>
  simp[inst_seq_ptr_def, Abbr `G3`, Abbr `tn3`, Abbr `G2`, Abbr `tn2`,
       Abbr `G1`, Abbr `tn1`]
QED

Finalise calldata_clamp_overwrite_prefix_uniform_origin_joint

Theorem calldata_clamp_overwrite_prefix_uniform_origin:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (OK s',G',tn'))
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all calldata_clamp_overwrite_prefix_uniform_origin_joint >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED

Theorem calldata_clamp_overwrite_prefix_uniform_joint:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s) /\
    (!D. inst_seq_ptr F D lo ctx fn PG G tn (emitted_insts sa sb) s G' tn') /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK s',G',tn'))
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all calldata_clamp_overwrite_prefix_uniform_origin_joint >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED

Theorem calldata_clamp_overwrite_prefix_uniform_seq:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s) /\
    (!D. inst_seq_ptr F D lo ctx fn PG G tn (emitted_insts sa sb) s G' tn')
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all calldata_clamp_overwrite_prefix_uniform_origin_joint >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED

Theorem calldata_clamp_overwrite_trace_uniform:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG)
      (s,G,tn) [] (OK s',G',tn')) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by simp[] >>
  drule_all calldata_clamp_overwrite_prefix_uniform_origin_joint >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED


Theorem calldata_clamp_overwrite_prefix_uniform:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >> drule_all calldata_clamp_overwrite_prefix_uniform_origin >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED

Theorem evaluated_operand_not_fresh:
  fresh_vars_wrt sa s /\ eval_operand a s = SOME z /\ a = Var x ==>
  not_fresh_at sa x
Proof
  rpt strip_tac >> fs[not_fresh_at_def] >> rpt strip_tac >>
  gvs[eval_operand_def, lookup_var_def, FLOOKUP_DEF, fresh_vars_wrt_def] >>
  metis_tac[]
QED

Theorem calldata_clamp_prefix_framed_uniform:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\ abi_decoder_clamp_valid clamp w /\
  fresh_vars_wrt sa s /\ op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    (!a v. eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    fresh_vars_wrt sb s' /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    (!D. (!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >>
  `!x. op = Var x ==> not_fresh_at sa x` by
    (rpt strip_tac >> irule evaluated_operand_not_fresh >>
     goal_assum $ drule_at (Pat `eval_operand`) >> simp[]) >>
  drule_all abi_decoder_clamp_sequence >> strip_tac >>
  drule_all calldata_clamp_overwrite_prefix_uniform >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >>
  simp[fresh_vars_wrt_def, eval_op_inst_idx] >> fs[fresh_vars_wrt_def]
QED

Theorem calldata_clamp_overwrite_prefix:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\
  run_inst_seq (emitted_insts sa sb) s = OK t /\
  (!x. op = Var x ==> not_fresh_at sa x) /\
  op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    s' = t with vs_inst_idx := LENGTH sb.cs_current_insts /\
    (!a v. (!x. a = Var x ==> not_fresh_at sa x) /\
      eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    ((!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >> drule_all calldata_clamp_overwrite_prefix_uniform >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED

Theorem calldata_clamp_prefix_framed:
  compile_abi_clamp_basetype op clamp sa = ((),sb) /\
  eval_operand op s = SOME w /\ abi_decoder_clamp_valid clamp w /\
  fresh_vars_wrt sa s /\ op_taint tn op = {} /\ op_prov G op = NONE /\
  fn_has_code sa sb fn /\ fn_inst_ids_distinct fn /\
  allocas_from lo s /\ ~ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?s' G' tn'.
    run_inst_seq (emitted_insts sa sb) s =
      OK (s' with vs_inst_idx := s.vs_inst_idx) /\
    ~s'.vs_halted /\ s'.vs_current_bb = sb.cs_current_bb /\
    s'.vs_inst_idx = LENGTH sb.cs_current_insts /\
    s'.vs_memory = s.vs_memory /\ s'.vs_allocas = s.vs_allocas /\
    s'.vs_alloca_next = s.vs_alloca_next /\
    (!a v. eval_operand a s = SOME v ==> eval_operand a s' = SOME v) /\
    fresh_vars_wrt sb s' /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. not_fresh_at sa x ==>
      FLOOKUP G' x = FLOOKUP G x /\ op_taint tn' (Var x) = op_taint tn (Var x)) /\
    ((!fuel. ptr_safe_run F D lo fuel ctx fn PG G' tn' s') ==>
     !fuel. ptr_safe_run F D lo fuel ctx fn PG G tn s)
Proof
  strip_tac >> drule_all calldata_clamp_prefix_framed_uniform >>
  disch_then (qspec_then `PG` strip_assume_tac) >>
  qexistsl_tac [`s'`, `G'`, `tn'`] >> simp[]
QED

Theorem abi_decode_clamp_scalar:
  compile_abi_clamp_basetype value clamp sa = ((),sb) /\ value IN A /\
  (!w. Lit w IN A) /\ (!x. x IN R ==> not_fresh_at sa x) ==>
  ?B. bop_scalar_seq R A (emitted_insts sa sb) B /\ A SUBSET B /\
      sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
      same_blocks sa sb /\ sa.cs_next_var <= sb.cs_next_var
Proof
  Cases_on `clamp`
  >- (simp[compile_abi_clamp_basetype_def, comp_return_def] >> strip_tac >>
      gvs[] >> qexists_tac `A` >> simp[emitted_insts_def, same_blocks_def])
  >~ [`IntClamp bits signed`] >>> HEADGOAL (Cases_on `signed`) >>
  (simp[compile_abi_clamp_basetype_def, compile_abi_int_clamp_def,
       compile_abi_bytes_clamp_def, comp_ignore_bind_def] >> strip_tac >>
  drule bop_scalar_compile_bind_run >>
  disch_then (qspecl_then [`R`, `\v B. T`, `\u B. u IN B`, `A`] mp_tac) >>
  impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> drule bop_scalar_compile_emit_op >> simp[]) >>
      rpt strip_tac >> rule_assum_tac BETA_RULE >>
      `!x. x IN R ==> not_fresh_at m x` by
        metis_tac[freshWritesTheory.not_fresh_at_mono] >>
      `value IN B` by metis_tac[SUBSET_DEF] >>
      Cases_on `v` >> drule bop_scalar_compile_emit_checked >> simp[]) >> simp[])
QED

Theorem scalar_seq_abort_replay_ptr:
  bop_scalar_seq R A code B /\
  (!op. op IN A ==> op_prov G op = NONE /\ op_taint tn op = {}) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ run_inst_seq code s = Abort a t ==>
  ?G' tn'. inst_seq_ptr F D 0 ctx fn PG G tn code s G' tn' /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. x IN R ==> FLOOKUP G' x = FLOOKUP G x /\
                     FLOOKUP tn'.t_var x = FLOOKUP tn.t_var x)
Proof
  strip_tac >> drule_all bop_scalar_seq_abort_prefix >> strip_tac >>
  qpat_x_assum `bop_scalar_seq R A code B` kall_tac >>
  drule bop_scalar_seq_assert_abort_checked >>
  disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then drule >> simp[] >>
  disch_then (drule_at (Pat `step_inst_base _ _ = _`)) >> simp[] >>
  disch_then (qspecl_then [`fn`, `PG`, `D`] strip_assume_tac) >>
  `run_inst_seq (prefix ++ [mk_inst id opc [op] []]) s = Abort a t` by
    (drule run_inst_seq_append >> disch_then (qspec_then `[mk_inst id opc [op] []]` mp_tac) >>
     simp[run_inst_seq_def]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode)
    (prefix ++ [mk_inst id opc [op] []])` by
    (drule bop_scalar_seq_opcodes >> simp[EVERY_CONJ, mk_inst_def, is_terminator_def] >>
     metis_tac[]) >>
  qexistsl_tac [`G'`, `tn'`] >> simp[] >>
  irule inst_seq_ptr_abort_append >> metis_tac[]
QED

Theorem abi_decode_clamp_abort_ptr:
  compile_abi_clamp_basetype value clamp sa = ((),sb) /\
  op_prov G value = NONE /\ op_taint tn value = {} /\
  (!x. x IN R ==> not_fresh_at sa x) /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ run_inst_seq (emitted_insts sa sb) s = Abort a t ==>
  ?G' tn'. inst_seq_ptr F D 0 ctx fn PG G tn (emitted_insts sa sb) s G' tn' /\
    tn'.t_mem = tn.t_mem /\ tn'.t_stor = tn.t_stor /\
    tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm /\
    (!x. x IN R ==> FLOOKUP G' x = FLOOKUP G x /\
                     FLOOKUP tn'.t_var x = FLOOKUP tn.t_var x)
Proof
  strip_tac >>
  `?B. bop_scalar_seq R ({value} UNION IMAGE Lit UNIV)
    (emitted_insts sa sb) B` by
    (drule abi_decode_clamp_scalar >>
     disch_then (qspecl_then [`R`, `{value} UNION IMAGE Lit UNIV`] mp_tac) >>
     simp[] >> metis_tac[]) >>
  `!op. op IN {value} UNION IMAGE Lit UNIV ==>
    op_prov G op = NONE /\ op_taint tn op = {}` by
    (simp[IN_UNION, IN_SING, IN_IMAGE] >> rpt strip_tac >>
     gvs[op_prov_def, op_taint_def]) >>
  drule_all scalar_seq_abort_replay_ptr >> simp[]
QED
