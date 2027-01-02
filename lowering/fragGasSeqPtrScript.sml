(* Straight-line instruction runs as counted pointer-checked paths: the
 * twins of fragGasSeq's and fragGasSeqMem's successful runs and of
 * fragGasSeqAbort's aborting ones, with the ghost carried past each
 * instruction as ghost_step carries it.
 *
 * TOP-LEVEL:
 *   inst_seq_ptr -- the pointer check along a straight-line run, and the
 *     ghost where the run stops
 *   gas_path_ptr_ok_suffix, gas_path_ptr_ok_not_halted -- what a path
 *     that goes on says of its end state
 *   straight_line_ptr_edge, gas_path_ptr_step, gas_path_ptr_abort -- one
 *     straight-line instruction
 *   run_inst_seq_gas_path_ptr, run_inst_seq_abort_gas_path_ptr -- a
 *     checked straight-line run that succeeds, or aborts, is a path
 *)
Theory fragGasSeqPtr
Ancestors
  instMemFrontier
  fragGasPathPtr fragGasSeqAbort fragGasPath fragExec gasCount ptrSafeRun
  ptrDiscipline codegenRel contextCodegenRel venomExecProofs
  exprLoweringProps instIdxIndep venomExecSemantics venomInstProofs
  venomInst venomState list rich_list arithmetic
  fragGasOriginPtr fragGasOrigin fragGasSeqMem fragExecMem gasEvents memSafeRun

(* The pointer check along a straight-line run from s with the ghost
   (G, tn): each instruction the run executes passes ptr_inst_ok in the
   state the counted path reaches it in (the index past the instructions
   before it), and (G', tn') is the ghost where the run stops: past the
   last instruction, or at the one that fails. *)
Definition inst_seq_ptr_def:
  (inst_seq_ptr retaint D lo ctx fn PG G tn [] s G' tn' <=> G' = G /\ tn' = tn) /\
  (inst_seq_ptr retaint D lo ctx fn PG G tn (i::is) s G' tn' <=>
     ptr_inst_ok D lo 0 ctx fn G tn i s /\
     case step_inst_base i s of
       OK u =>
         inst_seq_ptr retaint D lo ctx fn PG (step_prov PG G i u)
           (mode_step_taint retaint i s u tn) is
           (u with vs_inst_idx := SUC s.vs_inst_idx) G' tn'
     | _ => G' = G /\ tn' = tn)
End

Theorem inst_seq_ptr_non_alloca:
  !code s G tn G' tn'.
    EVERY (\i. i.inst_opcode <> ALLOCA) code ==>
    (inst_seq_ptr retaint D lo ctx fn PG G tn code s G' tn' <=>
     inst_seq_ptr F D lo ctx fn PG G tn code s G' tn')
Proof
  Induct >- simp[inst_seq_ptr_def] >>
  rpt gen_tac >> strip_tac >>
  fs[EVERY_DEF] >>
  simp[inst_seq_ptr_def, mode_step_taint_non_alloca] >>
  Cases_on `step_inst_base h s` >> simp[]
QED

(* The ghost where a run stops depends only on the run, not on the dead
   mask the check uses. *)
Theorem inst_seq_ptr_ghost_unique:
  !is s G tn g1 t1 g2 t2.
  inst_seq_ptr F D1 lo ctx fn PG G tn is s g1 t1 /\
  inst_seq_ptr F D2 lo ctx fn PG G tn is s g2 t2 ==>
  g1 = g2 /\ t1 = t2
Proof
  Induct >> simp[inst_seq_ptr_def] >> rpt gen_tac >>
  Cases_on `step_inst_base h s` >> simp[] >> metis_tac[]
QED

Theorem gas_path_ptr_ok_suffix:
  gas_path_ptr F D lo ctx fn PG G tn s n G' tn' (OK t) ==>
  t.vs_gas_readings = DROP n s.vs_gas_readings
Proof
  strip_tac >> drule gas_path_ptr_erase >> strip_tac >>
  drule gas_path_suffix >> simp[gas_count_suffix_def]
QED

Theorem gas_path_ptr_ok_not_halted:
  gas_path_ptr F D lo ctx fn PG G tn s n G' tn' (OK t) ==> ~t.vs_halted
Proof
  metis_tac[gas_path_ptr_erase, gas_path_normal]
QED

Theorem straight_line_ptr_edge:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\
  step_inst_base i s = OK u ==>
  gas_path_ptr_edge retaint D lo ctx fn PG G tn s
    (if i.inst_opcode = GAS then 1 else 0)
    (step_prov PG G i u) (mode_step_taint retaint i s u tn)
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx))
Proof
  strip_tac >>
  `step_inst 0 ctx i s = OK u` by simp[step_inst_non_invoke] >>
  `~u.vs_halted` by metis_tac[step_preserves_halted] >>
  asm_rewrite_tac[gas_path_ptr_edge_def] >>
  qexistsl_tac [`0`, `bb`, `i`, `OK u`] >>
  simp[gas_count_step_def, ptr_safe_step_def, ghost_step_non_invoke]
QED

Theorem gas_path_ptr_step_mode:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\
  step_inst_base i s = OK u /\
  gas_path_ptr retaint D lo ctx fn PG (step_prov PG G i u) (mode_step_taint retaint i s u tn)
    (u with vs_inst_idx := SUC s.vs_inst_idx) n G' tn' r ==>
  gas_path_ptr retaint D lo ctx fn PG G tn s
    ((if i.inst_opcode = GAS then 1 else 0) + n) G' tn' r
Proof
  strip_tac >>
  `gas_path_ptr_edge retaint D lo ctx fn PG G tn s
     (if i.inst_opcode = GAS then 1 else 0)
     (step_prov PG G i u) (mode_step_taint retaint i s u tn)
     (OK (u with vs_inst_idx := SUC s.vs_inst_idx))` by
    metis_tac[straight_line_ptr_edge] >>
  drule (cj 2 gas_path_ptr_rules) >> disch_then drule >> simp[]
QED

Theorem gas_path_ptr_step:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\
  step_inst_base i s = OK u /\
  gas_path_ptr F D lo ctx fn PG (step_prov PG G i u) (step_taint i s u tn)
    (u with vs_inst_idx := SUC s.vs_inst_idx) n G' tn' r ==>
  gas_path_ptr F D lo ctx fn PG G tn s
    ((if i.inst_opcode = GAS then 1 else 0) + n) G' tn' r
Proof
  ACCEPT_TAC (REWRITE_RULE [mode_step_taint_false] (Q.INST [`retaint` |-> `F`] gas_path_ptr_step_mode))
QED

Theorem gas_path_ptr_abort:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\
  step_inst_base i s = Abort a t ==>
  gas_path_ptr F D lo ctx fn PG G tn s
    (if i.inst_opcode = GAS then 1 else 0) G tn (Abort a t)
Proof
  strip_tac >> irule (cj 3 gas_path_ptr_rules) >> simp[exit_result_def] >>
  `step_inst 0 ctx i s = Abort a t` by simp[step_inst_non_invoke] >>
  asm_rewrite_tac[gas_path_ptr_edge_def] >>
  qexistsl_tac [`0`, `bb`, `i`, `Abort a t`] >>
  simp[gas_count_step_def, ptr_safe_step_def, exit_result_def]
QED

Theorem run_inst_seq_gas_path_ptr_mode:
  !code s t G tn G' tn' ctx fn bb.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
    inst_seq_ptr retaint D lo ctx fn PG G tn code s G' tn' /\
    run_inst_seq code s = OK t ==>
    gas_path_ptr retaint D lo ctx fn PG G tn s
      (LENGTH (FILTER (\i. i.inst_opcode = GAS) code)) G' tn'
      (OK (t with vs_inst_idx := s.vs_inst_idx + LENGTH code))
Proof
  Induct
  >- (simp[run_inst_seq_def, inst_seq_ptr_def] >> rpt strip_tac >>
      gvs[] >> irule (cj 1 gas_path_ptr_rules) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  drule instruction_prefix_cursor >> strip_tac >>
  Cases_on `step_inst_base h s` >>
  gvs[run_inst_seq_def, inst_seq_ptr_def] >>
  rename1 `step_inst_base h s = OK u` >>
  `step_inst 0 ctx h s = OK u` by simp[step_inst_non_invoke] >>
  `~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_halted, step_preserves_control_flow] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) code` by fs[EVERY_MEM] >>
  first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
    `t with vs_inst_idx := SUC s.vs_inst_idx`, `step_prov PG G h u`,
    `mode_step_taint retaint h s u tn`, `G'`, `tn'`, `ctx`, `fn`, `bb`] mp_tac) >>
  simp[run_inst_seq_inst_idx, exec_result_map_def] >> strip_tac >>
  drule_at (Pat `gas_path_ptr retaint _ _ _ _ _ _ _ _ _ _ _ _`) gas_path_ptr_step_mode >>
  simp[] >> Cases_on `h.inst_opcode = GAS` >> simp[ADD1]
QED

Theorem run_inst_seq_gas_path_ptr:
  !code s t G tn G' tn' ctx fn bb.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
    inst_seq_ptr F D lo ctx fn PG G tn code s G' tn' /\
    run_inst_seq code s = OK t ==>
    gas_path_ptr F D lo ctx fn PG G tn s
      (LENGTH (FILTER (\i. i.inst_opcode = GAS) code)) G' tn'
      (OK (t with vs_inst_idx := s.vs_inst_idx + LENGTH code))
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] run_inst_seq_gas_path_ptr_mode))
QED

(* An aborting instruction ends the executed prefix: the instructions after
   it are neither counted nor checked. *)
Theorem run_inst_seq_abort_gas_path_ptr:
  !code s t a G tn G' tn' ctx fn bb.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
    inst_seq_ptr F D lo ctx fn PG G tn code s G' tn' /\
    run_inst_seq code s = Abort a t ==>
    ?n j. gas_path_ptr F D lo ctx fn PG G tn s n G' tn'
            (Abort a (t with vs_inst_idx := j))
Proof
  Induct >- simp[run_inst_seq_def] >>
  rpt gen_tac >> strip_tac >>
  drule instruction_prefix_cursor >> strip_tac >>
  Cases_on `step_inst_base h s` >>
  gvs[run_inst_seq_def, inst_seq_ptr_def]
  >~ [`step_inst_base h s = OK u`]
  >- (`step_inst 0 ctx h s = OK u` by simp[step_inst_non_invoke] >>
      `~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb` by
        metis_tac[step_preserves_halted, step_preserves_control_flow] >>
      `EVERY (\i. ~is_terminator i.inst_opcode) code` by fs[EVERY_MEM] >>
      first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
        `t with vs_inst_idx := SUC s.vs_inst_idx`, `a`, `step_prov PG G h u`,
        `step_taint h s u tn`, `G'`, `tn'`, `ctx`, `fn`, `bb`] mp_tac) >>
      simp[run_inst_seq_inst_idx, exec_result_map_def] >> strip_tac >>
      qexistsl_tac [`(if h.inst_opcode = GAS then 1 else 0) + n`, `j`] >>
      irule gas_path_ptr_step >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`if h.inst_opcode = GAS then 1 else 0`, `t.vs_inst_idx`] >>
  simp[] >> irule gas_path_ptr_abort >> simp[] >> metis_tac[]
QED

(* The raw jump a break, continue or constructor return emits: a
   pointer-checked edge that keeps the ghost, above any bound lo the
   allocas respect. *)
Theorem emit_jump_path_ptr:
  sb.cs_blocks = sa.cs_blocks /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++
    [mk_inst sa.cs_next_id JMP [Label lbl] []] /\
  fn_has_code sa sb func /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\ ~s.vs_halted /\
  allocas_from lo s ==>
  gas_path_ptr F D lo ctx func PG G tn s 0 G tn (OK (jump_to lbl s))
Proof
  strip_tac >> drule_all fn_has_code_same_block >> strip_tac >>
  `get_instruction bb (LENGTH sa.cs_current_insts) =
    SOME (mk_inst sa.cs_next_id JMP [Label lbl] [])` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `ptr_safe_step F D lo 0 ctx func PG G tn
     (mk_inst sa.cs_next_id JMP [Label lbl] []) s` by
    (simp[ptr_safe_step_def, ptr_inst_ok_def, access_ok_def, taint_ok_def,
          mk_inst_def, source_memory_write_ranges_def,
          source_memory_read_ranges_def, op_taint_def] >>
     simp[GSYM mk_inst_def, step_inst_non_invoke] >>
     simp[mk_inst_def, step_jmp_behavior, jump_to_def]) >>
  `gas_path_ptr_edge F D lo ctx func PG G tn s 0 G tn (OK (jump_to lbl s))` by
    (rewrite_tac[gas_path_ptr_edge_def] >> simp[] >>
     qexists_tac `0:num` >>
     simp[step_inst_non_invoke, mk_inst_def, gas_count_step_def,
          step_jmp_behavior, is_terminator_def] >>
     fs[mk_inst_def] >> metis_tac[]) >>
  `~(jump_to lbl s).vs_halted` by simp[jump_to_def] >>
  metis_tac[gas_path_ptr_rules, arithmeticTheory.ADD_CLAUSES]
QED

(* A pointer-safe run that halts at a RETURN after plain instructions
   (no INVOKE, no GAS, no terminator) is a zero-count pointer-checked path
   to its halt. *)
Theorem halting_tail_gas_path_ptr:
  !pre ret s fuel ctx fn PG G tn bb final D lo.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX (pre ++ [ret]) (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS /\
               ~is_terminator i.inst_opcode) pre /\
    ret.inst_opcode = RETURN /\
    run_from fuel ctx fn s = Halt final /\
    ptr_safe_run F D lo fuel ctx fn PG G tn s ==>
    ?G' tn'. gas_path_ptr F D lo ctx fn PG G tn s 0 G' tn' (Halt final)
Proof
  Induct
  >- (rpt gen_tac >> strip_tac >>
      qpat_x_assum `isPREFIX _ _` (mp_tac o REWRITE_RULE [APPEND]) >>
      strip_tac >> drule instruction_prefix_cursor >> strip_tac >>
      `step_inst fuel ctx ret s = step_inst_base ret s` by
        simp[step_inst_non_invoke] >>
      `!t. step_inst_base ret s <> OK t` by
        (Cases_on `ret` >> gvs[] >>
         simp[step_inst_base_opcode_eqs, AllCaseEqs(), LET_THM]) >>
      `step_inst_base ret s = Halt final` by
        (qpat_x_assum `run_from _ _ _ _ = _` mp_tac >>
         simp[run_from_def, Once exec_block_def] >>
         Cases_on `step_inst_base ret s` >> gvs[is_terminator_def]) >>
      `~decode_stop G tn fn s` by
        (strip_tac >>
         `?post. exec_block fuel ctx bb s = Abort Revert_abort post` by
           metis_tac[fragExecMemTheory.decode_stop_exec_block_abort] >>
         qpat_x_assum `run_from _ _ _ _ = Halt _` mp_tac >>
         simp[run_from_def]) >>
      `ptr_safe_step F D lo fuel ctx fn PG G tn ret s` by
        (qpat_x_assum `ptr_safe_run F _ _ _ _ _ _ _ _ _` mp_tac >>
         simp[ptr_safe_run_def, Once ptr_safe_block_def]) >>
      qexistsl_tac [`G`, `tn`] >>
      irule (cj 3 gas_path_ptr_rules) >> simp[exit_result_def] >>
      rewrite_tac[gas_path_ptr_edge_def] >> simp[] >>
      qexists_tac `fuel` >> simp[gas_count_step_def, exit_result_def]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `isPREFIX _ _` (mp_tac o REWRITE_RULE [APPEND]) >>
  strip_tac >> drule instruction_prefix_cursor >> strip_tac >> fs[] >>
  `step_inst fuel ctx h s = step_inst_base h s` by simp[step_inst_non_invoke] >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     `?post. exec_block fuel ctx bb s = Abort Revert_abort post` by
       metis_tac[fragExecMemTheory.decode_stop_exec_block_abort] >>
     qpat_x_assum `run_from _ _ _ _ = Halt _` mp_tac >>
         simp[run_from_def]) >>
  `ptr_safe_step F D lo fuel ctx fn PG G tn h s` by
    (qpat_x_assum `ptr_safe_run F _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[ptr_safe_run_def, Once ptr_safe_block_def]) >>
  Cases_on `step_inst_base h s`
  >~ [`step_inst_base h s = OK t`]
  >- (`~t.vs_halted /\ t.vs_current_bb = s.vs_current_bb` by
        metis_tac[step_preserves_halted, step_preserves_control_flow] >>
      `run_from fuel ctx fn (t with vs_inst_idx := SUC s.vs_inst_idx) =
         Halt final` by
        (qpat_x_assum `run_from _ _ _ _ = _` mp_tac >>
         simp[run_from_def, Once exec_block_def]) >>
      `ptr_safe_run F D lo fuel ctx fn PG
         (FST (ghost_step F fuel ctx PG G tn h s))
         (SND (ghost_step F fuel ctx PG G tn h s))
         (t with vs_inst_idx := SUC s.vs_inst_idx)` by
        (qpat_x_assum `ptr_safe_run F _ _ _ _ _ _ _ _ _` mp_tac >>
         simp[ptr_safe_run_def] >>
         drule_all ptr_safe_block_step >> simp[]) >>
      first_x_assum (qspecl_then [`ret`, `t with vs_inst_idx := SUC s.vs_inst_idx`,
          `fuel`, `ctx`, `fn`, `PG`, `FST (ghost_step F fuel ctx PG G tn h s)`,
          `SND (ghost_step F fuel ctx PG G tn h s)`, `bb`, `final`, `D`, `lo`] mp_tac) >>
      simp[] >> strip_tac >>
      qexistsl_tac [`G'`, `tn'`] >>
      `gas_path_ptr F D lo ctx fn PG G tn s (0 + 0) G' tn' (Halt final)`
        suffices_by simp[] >>
      irule (cj 2 gas_path_ptr_rules) >>
      qexistsl_tac [`FST (ghost_step F fuel ctx PG G tn h s)`,
                    `t with vs_inst_idx := SUC s.vs_inst_idx`,
                    `SND (ghost_step F fuel ctx PG G tn h s)`] >>
      simp[] >> rewrite_tac[gas_path_ptr_edge_def] >> simp[] >>
      qexists_tac `fuel` >> simp[gas_count_step_def])
  >~ [`step_inst_base h s = Halt t`]
  >- (`t = final` by
        (qpat_x_assum `run_from _ _ _ _ = _` mp_tac >>
         simp[run_from_def, Once exec_block_def]) >>
      gvs[] >> qexistsl_tac [`G`, `tn`] >>
      irule (cj 3 gas_path_ptr_rules) >> simp[exit_result_def] >>
      rewrite_tac[gas_path_ptr_edge_def] >> simp[] >>
      qexists_tac `fuel` >> simp[gas_count_step_def, exit_result_def]) >>
  qpat_x_assum `run_from _ _ _ _ = _` mp_tac >>
  simp[run_from_def, Once exec_block_def]
QED

(* The checks and the recorded origin use this same concrete step. *)
Theorem straight_line_origin_ptr_edge_mem_safe:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  mem_safe_step 0 ctx i s /\
  ptr_inst_ok D lo 0 ctx func G tn i s /\
  step_inst_base i s = OK u ==>
  gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG) (s, G, tn)
    (if i.inst_opcode = GAS then [(func.fn_name, i.inst_id) IN explicit] else [])
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i u, mode_step_taint retaint i s u tn)
Proof
  strip_tac >>
  `step_inst 0 ctx i s = OK u` by simp[step_inst_non_invoke] >>
  `~u.vs_halted` by metis_tac[step_preserves_halted] >>
  PURE_REWRITE_TAC[gas_origin_ptr_edge_def] >> conj_tac
  >- (rewrite_tac[gas_origin_edge_def] >> conj_tac >- simp[] >>
      qexistsl_tac [`0`, `bb`, `i`, `OK u`] >>
      Cases_on `i.inst_opcode = GAS` >> simp[gas_events_step_def]) >>
  drule_all straight_line_ptr_edge >>
  Cases_on `i.inst_opcode = GAS` >> simp[]
QED

Theorem straight_line_origin_ptr_edge_mode:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_inst_ok D lo 0 ctx func G tn i s /\
  step_inst_base i s = OK u ==>
  gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG) (s, G, tn)
    (if i.inst_opcode = GAS then [(func.fn_name, i.inst_id) IN explicit] else [])
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i u, mode_step_taint retaint i s u tn)
Proof
  strip_tac >>
  irule straight_line_origin_ptr_edge_mem_safe >>
  simp[mem_safe_step_non_invoke] >> goal_assum (drule_at Any) >> simp[]
QED

Theorem straight_line_origin_ptr_edge:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  (ctx_has_dalloca ctx ==>
    dalloca_no_wrap i s /\
    (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i s)) /\
  ptr_inst_ok D lo 0 ctx func G tn i s /\
  step_inst_base i s = OK u ==>
  gas_origin_ptr_edge F (D, lo, explicit, ctx, func, PG) (s, G, tn)
    (if i.inst_opcode = GAS then [(func.fn_name, i.inst_id) IN explicit] else [])
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G i u, step_taint i s u tn)
Proof
  ACCEPT_TAC (REWRITE_RULE [mode_step_taint_false] (Q.INST [`retaint` |-> `F`] straight_line_origin_ptr_edge_mode))
QED

Theorem sha_origin_abort_edge[local]:
  ~s.vs_halted /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  i.inst_opcode <> GAS /\ inst_mem_below_frontier i s /\ inst_dload_in_section i s /\
  ptr_inst_ok D lo 0 ctx fn G tn i s /\ step_inst_base i s = Abort a t ==>
  gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (Abort a t,G,tn)
Proof
  strip_tac >>
  `i.inst_opcode <> DALLOCA` by
    (strip_tac >> qpat_x_assum `step_inst_base i s = Abort a t` mp_tac >>
     pure_once_rewrite_tac[step_inst_base_def] >>
     asm_rewrite_tac[opcode_case_def] >> simp[AllCaseEqs()]) >>
  `step_inst 0 ctx i s = Abort a t` by simp[step_inst_non_invoke] >>
  rewrite_tac[gas_origin_ptr_edge_def] >> conj_tac
  >- (rewrite_tac[gas_origin_edge_def] >> conj_tac >- simp[] >>
      qexistsl_tac [`0`, `bb`, `i`, `Abort a t`] >>
      simp[gas_events_step_def, mem_safe_step_non_invoke, exit_result_def]) >>
  rewrite_tac[gas_path_ptr_edge_def] >> simp[] >>
  qexists_tac `0` >>
  simp[gas_count_step_def, ptr_safe_step_def, exit_result_def]
QED

Theorem sha_zero_origin_abort:
  !code s t a G tn G' tn' ctx fn bb.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE /\
      ~is_terminator i.inst_opcode) code /\
    run_inst_seq_mem_ok code s /\
    (ptrDiscipline$ctx_has_dalloca ctx ==>
      !pre i post u. code = pre ++ i::post /\
        run_inst_seq pre s = OK u ==>
        unitTransformDefs$dalloca_no_wrap i u /\
        (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i u)) /\
    inst_seq_ptr F D lo ctx fn PG G tn code s G' tn' /\
    run_inst_seq code s = Abort a t ==>
    ?j. gas_origin_ptr_path F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
      (Abort a (t with vs_inst_idx := j),G',tn')
Proof
  Induct >- simp[run_inst_seq_def] >>
  rpt gen_tac >> strip_tac >>
  drule instruction_prefix_cursor >> strip_tac >>
  Cases_on `step_inst_base h s` >>
  gvs[run_inst_seq_def, inst_seq_ptr_def, run_inst_seq_mem_ok_def]
  >~ [`step_inst_base h s = OK u`]
  >- (`step_inst 0 ctx h s = OK u` by simp[step_inst_non_invoke] >>
      `~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb` by
        metis_tac[step_preserves_halted, step_preserves_control_flow] >>
      `EVERY (\i. ~is_terminator i.inst_opcode) code` by fs[EVERY_MEM] >>
      `(ctx_has_dalloca ctx ==>
        dalloca_no_wrap h s /\
        (LENGTH s.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound h s))` by
        (disch_tac >>
         qpat_assum `ctx_has_dalloca ctx ==> !pre i post v. _` (mp_tac o UNDISCH) >>
         disch_then (qspecl_then [`[]`, `h`, `code`, `s`] mp_tac) >>
         simp[run_inst_seq_def]) >>
      `(ctx_has_dalloca ctx ==>
        !pre i post v. code = pre ++ i::post /\
          run_inst_seq pre (u with vs_inst_idx := SUC s.vs_inst_idx) = OK v ==>
          dalloca_no_wrap i v /\
          (LENGTH v.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i v))` by
        (rpt disch_tac >> rpt gen_tac >> strip_tac >>
         `EVERY (\i. ~is_terminator i.inst_opcode) pre` by fs[EVERY_APPEND] >>
         qpat_x_assum `run_inst_seq pre _ = OK v` mp_tac >>
         simp[run_inst_seq_inst_idx] >>
         Cases_on `run_inst_seq pre u` >> simp[exec_result_map_def] >>
         disch_then (SUBST1_TAC o SYM) >>
         rename1 `run_inst_seq pre u = OK w` >>
         qpat_assum `ctx_has_dalloca ctx ==> !pre i post v. h::code = _ /\ _ ==> _`
           (mp_tac o UNDISCH) >>
         disch_then (qspecl_then [`h::pre`, `i`, `post`, `w`] mp_tac) >>
         simp[run_inst_seq_def, unitTransformDefsTheory.dalloca_no_wrap_def,
              dalloca_size_bound_def, eval_op_inst_idx]) >>
      first_x_assum (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
        `t with vs_inst_idx := SUC s.vs_inst_idx`] mp_tac) >>
      simp[run_inst_seq_inst_idx, exec_result_map_def] >>
      disch_then (qspecl_then [`step_prov PG G h u`, `step_taint h s u tn`,
        `G'`, `tn'`, `ctx`, `fn`, `bb`] mp_tac) >>
      simp[] >>
      (impl_tac >-
        (pure_once_rewrite_tac[GSYM listTheory.APPEND_ASSOC] >>
         pure_rewrite_tac[listTheory.APPEND] >>
         pure_once_rewrite_tac[GSYM (numLib.REDUCE_CONV (Term `(2:num) ** 64`))] >>
         first_assum ACCEPT_TAC)) >>
      strip_tac >> qexists_tac `j` >>
      `gas_origin_ptr_edge F (D,lo,explicit,ctx,fn,PG) (s,G,tn) []
        (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
          step_prov PG G h u,step_taint h s u tn)` by
        (drule_all straight_line_origin_ptr_edge >> simp[]) >>
      drule (cj 2 gas_origin_ptr_path_rules) >> disch_then drule >> simp[]) >>
  qexists_tac `t.vs_inst_idx` >> simp[] >>
  irule (cj 3 gas_origin_ptr_path_rules) >> simp[exit_result_def] >>
  irule sha_origin_abort_edge >> simp[] >> metis_tac[]
QED

Triviality run_inst_seq_mem_ok_at_prefix:
  !pre i post s u.
    run_inst_seq_mem_ok (pre ++ i::post) s /\
    run_inst_seq pre s = OK u ==>
    inst_mem_below_frontier i u /\ inst_dload_in_section i u
Proof
  Induct >> simp[run_inst_seq_def, run_inst_seq_mem_ok_def] >>
  rpt gen_tac >> Cases_on `step_inst_base h s` >> simp[] >>
  metis_tac[]
QED

Theorem run_inst_seq_mem_safe_append_last:
  !code s.
    run_inst_seq_mem_ok code s /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) code /\
    (!u. run_inst_seq code s = OK u ==> mem_safe_step 0 ctx final_inst u) ==>
    !pre i post u. code ++ [final_inst] = pre ++ i::post /\
      run_inst_seq pre s = OK u ==> mem_safe_step 0 ctx i u
Proof
  Induct
  >- (simp[run_inst_seq_mem_ok_def, run_inst_seq_def] >>
      rpt strip_tac >>
      `pre = [] /\ i = final_inst` suffices_by
        (strip_tac >> gvs[run_inst_seq_def]) >>
      Cases_on `pre` >> gvs[] >> Cases_on `t` >> gvs[]) >>
  rpt gen_tac >> strip_tac >> Cases
  >- fs[run_inst_seq_def, run_inst_seq_mem_ok_def, mem_safe_step_non_invoke] >>
  simp[run_inst_seq_def] >> rpt strip_tac >>
  Cases_on `step_inst_base h s` >> gvs[run_inst_seq_mem_ok_def] >>
  qpat_assum `!s0. run_inst_seq_mem_ok code s0 /\ _ ==> _`
    (qspec_then `v` mp_tac) >>
  simp[] >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_assum `!u. run_inst_seq (h::code) s = OK u ==> _` irule >>
      simp[run_inst_seq_def]) >>
  disch_then (qspecl_then [`t`, `i`, `post`, `u`] mp_tac) >> simp[]
QED

Theorem run_inst_seq_mem_safe_append:
  (!pre i post u. xs = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
    mem_safe_step 0 ctx i u) /\
  run_inst_seq xs s = OK t /\
  (!pre i post u. ys = pre ++ i::post /\ run_inst_seq pre t = OK u ==>
    mem_safe_step 0 ctx i u) ==>
  !pre i post u. xs ++ ys = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
    mem_safe_step 0 ctx i u
Proof
  rpt strip_tac >>
  `(?l. xs = pre ++ [i] ++ l /\ post = l ++ ys) \/
   (?l. pre = xs ++ l /\ ys = l ++ [i] ++ post)` by
    metis_tac[APPEND_EQ_APPEND_MID, APPEND, APPEND_ASSOC] >>
  gvs[] >>
  metis_tac[run_inst_seq_append, APPEND, APPEND_ASSOC]
QED

Theorem run_inst_seq_mem_ok_mem_safe:
  EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) code /\
  run_inst_seq_mem_ok code s ==>
  !pre i post u. code = pre ++ i::post /\ run_inst_seq pre s = OK u ==>
    mem_safe_step 0 ctx i u
Proof
  rpt strip_tac >>
  qspecl_then [`code`, `s`] mp_tac
    (Q.INST [`final_inst` |-> `mk_inst 0 ASSIGN [Lit 0w] []`]
       run_inst_seq_mem_safe_append_last) >>
  impl_tac
  >- simp[mem_safe_step_non_invoke, below_frontier_no_ranges,
          inst_dload_in_section_def, mk_inst_def] >>
  disch_then (qspecl_then [`pre`, `i`, `post ++ [mk_inst 0 ASSIGN [Lit 0w] []]`,
                          `u`] mp_tac) >>
  qpat_assum `code = pre ++ i::post` SUBST1_TAC >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >> asm_rewrite_tac[]
QED

Theorem run_inst_seq_gas_origin_ptr_path_mem_safe:
  !code s t G tn G' tn' ctx func bb.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
    (!pre i post u. code = pre ++ i::post /\
      run_inst_seq pre s = OK u ==> mem_safe_step 0 ctx i u) /\
    inst_seq_ptr retaint D lo ctx func PG G tn code s G' tn' /\
    run_inst_seq code s = OK t ==>
    gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG) (s, G, tn)
      (MAP (\i. (func.fn_name, i.inst_id) IN explicit)
        (FILTER (\i. i.inst_opcode = GAS) code))
      (OK (t with vs_inst_idx := s.vs_inst_idx + LENGTH code), G', tn')
Proof
  Induct
  >- (simp[run_inst_seq_def, inst_seq_ptr_def] >> rpt strip_tac >>
      gvs[] >> irule (cj 1 gas_origin_ptr_path_rules) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  drule instruction_prefix_cursor >> strip_tac >>
  Cases_on `step_inst_base h s` >>
  gvs[run_inst_seq_def, inst_seq_ptr_def] >>
  rename1 `step_inst_base h s = OK u` >>
  `step_inst 0 ctx h s = OK u` by simp[step_inst_non_invoke] >>
  `~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_halted, step_preserves_control_flow] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) code` by fs[EVERY_MEM] >>
  `mem_safe_step 0 ctx h s` by
    (first_x_assum (qspecl_then [`[]`, `h`, `code`, `s`] mp_tac) >>
     simp[run_inst_seq_def]) >>
  `!pre i post v. code = pre ++ i::post /\
      run_inst_seq pre (u with vs_inst_idx := SUC s.vs_inst_idx) = OK v ==>
      mem_safe_step 0 ctx i v` by
    (rpt gen_tac >> strip_tac >>
     `EVERY (\i. ~is_terminator i.inst_opcode) pre` by fs[EVERY_APPEND] >>
     `i.inst_opcode <> INVOKE` by fs[EVERY_APPEND] >>
     qpat_x_assum `run_inst_seq pre _ = OK v` mp_tac >>
     simp[run_inst_seq_inst_idx] >>
     Cases_on `run_inst_seq pre u` >> simp[exec_result_map_def] >>
     disch_then (SUBST1_TAC o SYM) >>
     rename1 `run_inst_seq pre u = OK w` >>
     qpat_assum `!pre i post v. h::code = _ /\ _ ==> _`
       (qspecl_then [`h::pre`, `i`, `post`, `w`] mp_tac) >>
     simp[run_inst_seq_def, mem_safe_step_non_invoke,
          unitTransformDefsTheory.inst_mem_below_frontiers_def,
          unitTransformDefsTheory.dalloca_no_wrap_def, dalloca_size_bound_def,
          eval_op_inst_idx]) >>
  qpat_assum `!s t G tn G' tn' ctx func bb. _ ==> gas_origin_ptr_path retaint _ _ _ _`
    (qspecl_then [`u with vs_inst_idx := SUC s.vs_inst_idx`,
      `t with vs_inst_idx := SUC s.vs_inst_idx`, `step_prov PG G h u`,
      `mode_step_taint retaint h s u tn`, `G'`, `tn'`, `ctx`, `func`, `bb`] mp_tac) >>
  simp[run_inst_seq_inst_idx, exec_result_map_def] >>
  (impl_tac >-
    (pure_once_rewrite_tac[GSYM APPEND_ASSOC] >>
     pure_rewrite_tac[APPEND] >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  `gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG) (s, G, tn)
    (if h.inst_opcode = GAS then [(func.fn_name, h.inst_id) IN explicit] else [])
    (OK (u with vs_inst_idx := SUC s.vs_inst_idx),
     step_prov PG G h u, mode_step_taint retaint h s u tn)` by
    (irule straight_line_origin_ptr_edge_mem_safe >> simp[]) >>
  drule (cj 2 gas_origin_ptr_path_rules) >> disch_then drule >>
  Cases_on `h.inst_opcode = GAS` >> simp[ADD1]
QED

Theorem run_inst_seq_gas_origin_ptr_path:
  !code s t G tn G' tn' ctx func bb.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
    run_inst_seq_mem_ok code s /\
    (ptrDiscipline$ctx_has_dalloca ctx ==>
      !pre i post u. code = pre ++ i::post /\
        run_inst_seq pre s = OK u ==>
        unitTransformDefs$dalloca_no_wrap i u /\
        (LENGTH u.vs_call_ctx.cc_calldata < 2 ** 64 ==> dalloca_size_bound i u)) /\
    inst_seq_ptr retaint D lo ctx func PG G tn code s G' tn' /\
    run_inst_seq code s = OK t ==>
    gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG) (s, G, tn)
      (MAP (\i. (func.fn_name, i.inst_id) IN explicit)
        (FILTER (\i. i.inst_opcode = GAS) code))
      (OK (t with vs_inst_idx := s.vs_inst_idx + LENGTH code), G', tn')
Proof
  rpt strip_tac >> irule run_inst_seq_gas_origin_ptr_path_mem_safe >>
  goal_assum (drule_at Any) >> simp[] >>
  rpt strip_tac >>
  `i.inst_opcode <> INVOKE` by fs[EVERY_APPEND] >>
  qpat_x_assum `code = _`
    (SUBST_ALL_TAC o REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
  drule_all run_inst_seq_mem_ok_at_prefix >>
  fs[mem_safe_step_non_invoke] >> metis_tac[]
QED

Theorem run_inst_seq_ptr_continuation:
  !code s t G tn G' tn' ctx func bb fuel.
    ~s.vs_halted /\
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    isPREFIX code (DROP s.vs_inst_idx bb.bb_instructions) /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) code /\
    inst_seq_ptr F D lo ctx func PG G tn code s G' tn' /\
    run_inst_seq code s = OK t /\
    ptr_safe_run F D lo fuel ctx func PG G' tn'
      (t with vs_inst_idx := s.vs_inst_idx + LENGTH code) ==>
    ptr_safe_run F D lo fuel ctx func PG G tn s
Proof
  Induct >- simp[run_inst_seq_def, inst_seq_ptr_def] >>
  rpt gen_tac >> strip_tac >>
  drule instruction_prefix_cursor >> strip_tac >>
  Cases_on `step_inst_base h s` >>
  gvs[run_inst_seq_def, inst_seq_ptr_def] >>
  rename1 `step_inst_base h s = OK u` >>
  `step_inst fuel ctx h s = OK u` by simp[step_inst_non_invoke] >>
  `~u.vs_halted /\ u.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_preserves_halted, step_preserves_control_flow] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) code` by fs[EVERY_MEM] >>
  `ptr_safe_run F D lo fuel ctx func PG (step_prov PG G h u)
     (step_taint h s u tn) (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (first_x_assum (qspecl_then
       [`u with vs_inst_idx := SUC s.vs_inst_idx`,
        `t with vs_inst_idx := SUC s.vs_inst_idx`, `step_prov PG G h u`,
        `step_taint h s u tn`, `G'`, `tn'`, `ctx`, `func`, `bb`, `fuel`]
       mp_tac) >>
     fs[run_inst_seq_inst_idx, exec_result_map_def, ADD_CLAUSES]) >>
  `ptr_safe_step F D lo fuel ctx func PG G tn h s` by
    (simp[Once ptr_safe_step_def] >> metis_tac[ptr_inst_ok_fuel]) >>
  `ghost_step F fuel ctx PG G tn h s =
     (step_prov PG G h u, step_taint h s u tn)` by
    simp[Once ghost_step_def] >>
  `lookup_block u.vs_current_bb func.fn_blocks = SOME bb` by simp[] >>
  fs[ptr_safe_run_def] >>
  once_rewrite_tac[ptr_safe_block_def] >>
  simp[] >>
  fs[Once ptr_safe_step_def, ptr_inst_ok_def]
QED

Theorem inst_seq_ptr_invariant:
  !code s G tn G' tn' R.
    inst_seq_ptr F D lo ctx fn PG G tn code s G' tn' /\ R G tn /\
    (!i u v H q. MEM i code /\ R H q /\ step_inst_base i u = OK v ==>
      R (step_prov PG H i v) (step_taint i u v q)) ==>
    R G' tn'
Proof
  Induct >> simp[inst_seq_ptr_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `step_inst_base h s` >> gvs[] >>
  first_x_assum irule >> conj_tac >- metis_tac[] >>
  qexistsl_tac [`step_prov PG G h v`,
    `v with vs_inst_idx := SUC s.vs_inst_idx`, `step_taint h s v tn`] >>
  simp[] >> metis_tac[]
QED
