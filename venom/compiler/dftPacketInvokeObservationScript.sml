Theory dftPacketInvokeObservation
Ancestors
  dftGasInvCallerExtract dftGasInvExtraction dftGasInvCrossingProbe
  dftGasInvSSAProbe dftGasInvResidualTrace dftGasInvOracleFrame
  dftRunRel dftScheduleOrder dftGasOracleDefs option
  dftGasNativePrefixReplay dftGasFromListReplayBoundary
  dftGasInvCallerInput dftGasInvInversion dftGasInvFlexibleTrace
  dftWf dftSsaPreserve dftGasInvReachSlice dftGasInvPrefixRun
  dftGasFromListTraceDefs venomEffects venomInst venomWf list rich_list sorting pred_set

(* An INVOKE is a barrier for all the exceptional predecessors below.
   No label-position contract is needed for the instructions that cross it:
   the remaining-row invariant already ensures their operands are defined. *)
Theorem invoke_crossing_nofail[local]:
  inst_wf x /\ ~is_terminator x.inst_opcode /\
  inv_crossing_candidate x.inst_opcode INVOKE (x.inst_outputs = []) ==>
  opcode_fail_class x.inst_opcode = NoFail /\
  ~dft_swap_runtime_error_opcode x.inst_opcode
Proof
  strip_tac >>
  `inv_memory_observation INVOKE` by simp[inv_memory_observation_def] >>
  `Eff_MEMORY NOTIN write_effects x.inst_opcode` by
    metis_tac[inv_memory_writer_cannot_cross] >>
  Cases_on `x.inst_opcode` >>
  gvs[opcode_fail_class_def, dft_swap_runtime_error_opcode_def,
      is_terminator_def, write_effects_def, all_effects_def] >>
  gvs[inst_wf_def] >>
  gvs[inv_crossing_candidate_def, read_effects_def, write_effects_def,
      empty_effects_def, all_effects_def, is_terminator_def]
QED

Theorem inv_remaining_trace_extension_across_invoke:
  !pre s.
  wf_ssa fn /\ wf_function fn /\ MEM bb fn.fn_blocks /\
  EVERY inst_wf bb.bb_instructions /\
  dft_remaining_inv fn bb (pre ++ y::post) s /\
  y.inst_opcode = INVOKE /\
  EVERY (\x. ~is_terminator x.inst_opcode /\ ~dft_must_order x y) pre ==>
  ?t. inv_ev_trace orc p d fuel ctx pre s t /\
    dft_remaining_inv fn bb (y::post) t /\
    (!op. MEM op y.inst_operands ==> eval_operand op t = eval_operand op s)
Proof
  Induct >> simp[inv_ev_trace_def] >> rpt strip_tac >>
  `inv_memory_observation y.inst_opcode` by simp[inv_memory_observation_def] >>
  `inv_crossing_candidate h.inst_opcode INVOKE (h.inst_outputs = [])` by
    metis_tac[inv_crossing_candidate_necessary] >>
  `h.inst_opcode <> INVOKE /\ h.inst_opcode <> CODECOPY` by
    metis_tac[inv_invoke_cannot_cross_memory, inv_codecopy_cannot_cross_memory] >>
  `MEM h bb.bb_instructions /\ ~is_pseudo h.inst_opcode` by
    fs[dft_remaining_inv_def] >>
  `inst_wf h` by (fs[EVERY_MEM] >> metis_tac[]) >>
  `!op. MEM op h.inst_operands ==> ?v. eval_operand op s = SOME v` by
    metis_tac[inv_remaining_head_operands, IS_SOME_EXISTS] >>
  `?u. ev_step orc p d fuel ctx h s = OK u` by
    (Cases_on `h.inst_opcode = ALLOCA`
     >- metis_tac[inv_oracle_alloca_total] >>
     drule_all invoke_crossing_nofail >> strip_tac >>
     irule inv_oracle_nofail_total >> simp[]) >>
  `dft_remaining_inv fn bb (pre ++ y::post)
      (u with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule (SRULE [] (Q.INST [`pre` |-> `[]`] inv_remaining_ev_step)) >>
     simp[] >> goal_assum (drule_at Any) >> simp[]) >>
  first_x_assum (qspec_then `u with vs_inst_idx := SUC s.vs_inst_idx` mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `t` >> simp[] >>
  metis_tac[inv_crossing_operand_frame]
QED

Theorem invoke_missing_predecessors[local]:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. ~is_terminator x.inst_opcode /\ ~dft_must_order x obs)
    (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  strip_tac >> simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
  `MEM x bb.bb_instructions /\ MEM obs bb.bb_instructions /\
   ~is_pseudo x.inst_opcode /\ ~is_pseudo obs.inst_opcode` by
    (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  `x <> obs` by (gvs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `MEM x later` by
    (drule PERM_MEM_EQ >> disch_then (qspec_then `x` mp_tac) >> simp[]) >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id obs.inst_id /\
   id_before (MAP (\i. i.inst_id) bb'.bb_instructions) obs.inst_id x.inst_id` by
    (asm_rewrite_tac[MAP_APPEND] >>
     simp[dftSsaPreserveTheory.id_before_append,
          dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all dft_fn_rel_lookup_order >> strip_tac >>
  `~dft_must_order x obs` by metis_tac[dft_inversion_not_must_order] >>
  drule_all inv_lookup_inversion_swap >> simp[dft_gas_swap_pair_def]
QED

Theorem invoke_normalized_prefix[local]:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\ obs.inst_opcode = INVOKE ==>
  ?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    (!callee args. setup_callee callee args sS = setup_callee callee args sT)
Proof
  strip_tac >>
  `ALL_DISTINCT consumed /\ ~MEM obs consumed /\
   EVERY (\i. MEM i (srcpre ++ obs::srcpost)) consumed` by
    (drule PERM_MEM_EQ >>
     `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
     gvs[ALL_DISTINCT_APPEND, EVERY_MEM] >> metis_tac[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all invoke_missing_predecessors >> strip_tac >>
  drule_all inv_lookup_call_crossings >> strip_tac >>
  `dft_remaining_inv fn bb
      (FILTER (\i. ~MEM i consumed) srcpre ++
       obs::FILTER (\i. ~MEM i consumed) srcpost) sT` by
    (drule_all inv_ftrace_remaining >> simp[FILTER_APPEND_DISTRIB]) >>
  `?u. inv_ev_trace orc p d 0 ctx (FILTER (\i. ~MEM i consumed) srcpre) sT u /\
       (!op. MEM op obs.inst_operands ==> eval_operand op u = eval_operand op sT)` by
    (drule_all inv_remaining_trace_extension_across_invoke >> metis_tac[]) >>
  `inv_ev_ftrace orc p d ctx (FILTER (\i. ~MEM i consumed) srcpre) sT u` by
    metis_tac[inv_ev_trace_ftrace] >>
  `!callee args. setup_callee callee args u = setup_callee callee args sT` by
    metis_tac[inv_ev_invoke_trace_setup] >>
  `inv_ev_ftrace orc p d ctx
     (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s0 u` by
    metis_tac[inv_ev_ftrace_append] >>
  drule_all inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx srcpre s0 sS` >>
  qexists_tac `sS` >> suspend "projection"
QED

Resume invoke_normalized_prefix[projection]:
  `!callee args. setup_callee callee args u = setup_callee callee args sS` by
    metis_tac[inv_ev_invoke_trace_setup] >>
  `EVERY (\z. MEM z bb.bb_instructions /\ ~is_pseudo z.inst_opcode /\
     id_before (MAP (\i. i.inst_id) bb.bb_instructions) obs.inst_id z.inst_id /\
     id_before (MAP (\i. i.inst_id) bb'.bb_instructions) z.inst_id obs.inst_id)
     (FILTER (\i. MEM i consumed) srcpost)` by
    (simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
     `MEM z bb.bb_instructions /\ ~is_pseudo z.inst_opcode` by
       (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     asm_rewrite_tac[MAP_APPEND] >>
     simp[dftSsaPreserveTheory.id_before_append,
          dftSsaPreserveTheory.id_before_cons, MEM_MAP] >> metis_tac[]) >>
  `MEM obs bb.bb_instructions /\ ~is_pseudo obs.inst_opcode` by
    (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  drule_all inv_lookup_trailing_trace_frame >> strip_tac >>
  `inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `obs::srcpost`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  metis_tac[]
QED

Finalise invoke_normalized_prefix

Theorem invoke_scheduled_prefix[local]:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  bb'.bb_instructions = pseudos ++ (scheduled ++ targetobs::targetpost) /\
  targetobs.inst_id = obs.inst_id /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\
  inv_ev_ftrace orc p d ctx scheduled s0 sT /\ obs.inst_opcode = INVOKE ==>
  ?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    (!callee args. setup_callee callee args sS = setup_callee callee args sT)
Proof
  strip_tac >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos /\
   FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = srcpre ++ obs::srcpost` by
    (`FILTER (\i. is_pseudo i.inst_opcode) pseudos = pseudos /\
      FILTER (\i. ~is_pseudo i.inst_opcode) pseudos = [] /\
      FILTER (\i. is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) = [] /\
      FILTER (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) = srcpre ++ obs::srcpost` by
       (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
     asm_rewrite_tac[FILTER_APPEND_DISTRIB, APPEND_NIL, APPEND]) >>
  drule_all dft_fn_rel_lookup_order >> strip_tac >>
  qpat_x_assum `dft_block_rel _ _` mp_tac >>
  simp[dft_block_rel_def] >> strip_tac >> gvs[] >>
  `EVERY (from_block bb.bb_instructions) scheduled /\
   EVERY (from_block bb.bb_instructions) targetpost` by metis_tac[APPEND_ASSOC, APPEND] >>
  drule_all inv_ftrace_original_representatives >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx originals s0 sT` >>
  qpat_assum `EVERY (from_block _) targetpost`
    (mp_tac o MATCH_MP inv_from_block_representatives) >> strip_tac >>
  rename1 `MAP (\i. i.inst_id) later = MAP (\i. i.inst_id) targetpost` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, wf_fn_block_inst_ids_distinct] >>
  `PERM (originals ++ obs::later) (srcpre ++ obs::srcpost)` by
    (irule inv_original_ids_perm >> conj_tac
     >- (qexists_tac `bb.bb_instructions` >>
         fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     asm_rewrite_tac[MAP_APPEND, MAP] >>
     metis_tac[APPEND_ASSOC, APPEND]) >>
  `ALL_DISTINCT (srcpre ++ obs::srcpost)` by
    metis_tac[dft_remaining_inv_def] >>
  `MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++ MAP (\i. i.inst_id) (originals ++ obs::later)` by
    (asm_rewrite_tac[MAP_APPEND, MAP] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  qpat_x_assum `!x y. _` kall_tac >>
  qpat_x_assum `!x y. _` kall_tac >>
  irule invoke_normalized_prefix >>
  simp[] >> qexists_tac `bb'` >> qexists_tac `originals` >>
  goal_assum (drule_at Any) >> simp[] >>
  goal_assum (drule_at Any) >> simp[] >> metis_tac[]
QED

Theorem native_invoke_caller_common_oracle:
  !C C' func func' bb bb' name ps pre i post scheduled yi later
    be u b0 gs p d source_fuel target_fuel orc.
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    dft_fn_rel func func' /\ MEM bb func.fn_blocks /\
    lookup_block name func.fn_blocks = SOME bb /\
    lookup_block name func'.fn_blocks = SOME bb' /\
    bb.bb_instructions = ps ++ (pre ++ i::post) /\
    EVERY (\x. is_pseudo x.inst_opcode) ps /\
    EVERY (\x. ~is_pseudo x.inst_opcode) (pre ++ i::post) /\
    bb'.bb_instructions = ps ++ (scheduled ++ yi::later) /\
    yi.inst_id = i.inst_id /\
    dft_remaining_inv func bb (pre ++ i::post) be /\
    be.vs_inst_idx = LENGTH ps /\ i.inst_opcode = INVOKE /\
    EVERY (\x. ~is_terminator x.inst_opcode) pre /\
    EVERY (\x. ~is_terminator x.inst_opcode) scheduled /\
    FOLDR (dft_exec_cons source_fuel C) OK pre
      (be with vs_gas_readings := gs) = OK u /\
    FOLDR (dft_exec_cons target_fuel C') OK scheduled be = OK b0 /\
    trace_agrees orc
      (trace_block p d source_fuel C func
        (bb with bb_instructions := TAKE (LENGTH ps + LENGTH pre) bb.bb_instructions)
        (be with vs_gas_readings := gs)) /\
    trace_agrees orc
      (trace_block p d target_fuel C' func'
        (bb' with bb_instructions := TAKE (LENGTH ps + LENGTH scheduled) bb'.bb_instructions) be) ==>
    (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op b0) /\
    (!callee args.
      setup_callee callee args (u with vs_gas_readings := b0.vs_gas_readings) =
      setup_callee callee args b0)
Proof
  rpt gen_tac >> strip_tac >>
  `inv_ev_prefix orc p d C bb (LENGTH pre)
     (be with vs_gas_readings := b0.vs_gas_readings)
     (u with vs_gas_readings := b0.vs_gas_readings)` by
    (qspecl_then [`source_fuel`, `C`, `func`, `bb`,
       `be with vs_gas_readings := gs`, `u`, `p`, `d`, `LENGTH pre`,
       `orc`, `b0.vs_gas_readings`] mp_tac native_prefix_oracle >>
     simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
     disch_then irule >>
     qpat_x_assum `trace_agrees orc (trace_block _ _ source_fuel _ _ _ _)` mp_tac >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `inv_ev_prefix orc p d C' bb' (LENGTH scheduled)
     (be with vs_gas_readings := b0.vs_gas_readings) b0` by
    (qspecl_then [`target_fuel`, `C'`, `func'`, `bb'`, `be`, `b0`,
       `p`, `d`, `LENGTH scheduled`, `orc`, `b0.vs_gas_readings`]
       mp_tac native_prefix_oracle >>
     simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
     disch_then irule >>
     qpat_x_assum `trace_agrees orc (trace_block _ _ target_fuel _ _ _ _)` mp_tac >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  drule_all inv_ev_prefix_context_reflect >> strip_tac >>
  `inv_ev_ftrace orc p d C scheduled
     (be with vs_gas_readings := b0.vs_gas_readings) b0` by
    (drule_all inv_ev_prefix_ftrace >>
     simp[DROP_APPEND, TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `dft_remaining_inv func bb (pre ++ i::post)
     (be with vs_gas_readings := b0.vs_gas_readings)` by
    (irule dft_remaining_inv_gas_variant >> qexists_tac `be` >> simp[]) >>
  `(be with vs_gas_readings := b0.vs_gas_readings).vs_inst_idx = LENGTH ps` by simp[] >>
  drule_all invoke_scheduled_prefix >> strip_tac >>
  `sS = (u with vs_gas_readings := b0.vs_gas_readings)` by
    (irule inv_ev_prefix_unique >> metis_tac[]) >>
  gvs[gasOracleReplayTheory.gas_eval_operand]
QED

Theorem native_invoke_caller_from_observations:
  !C C' func func' bb bb' name ps pre i post scheduled yi later
    be u b0 gs p d source_fuel target_fuel obs keys vals.
    LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
    dft_fn_rel func func' /\ MEM bb func.fn_blocks /\
    lookup_block name func.fn_blocks = SOME bb /\
    lookup_block name func'.fn_blocks = SOME bb' /\
    bb.bb_instructions = ps ++ (pre ++ i::post) /\
    EVERY (\x. is_pseudo x.inst_opcode) ps /\
    EVERY (\x. ~is_pseudo x.inst_opcode) (pre ++ i::post) /\
    bb'.bb_instructions = ps ++ (scheduled ++ yi::later) /\
    yi.inst_id = i.inst_id /\
    dft_remaining_inv func bb (pre ++ i::post) be /\
    be.vs_inst_idx = LENGTH ps /\ i.inst_opcode = INVOKE /\
    EVERY (\x. ~is_terminator x.inst_opcode) pre /\
    EVERY (\x. ~is_terminator x.inst_opcode) scheduled /\
    FOLDR (dft_exec_cons source_fuel C) OK pre
      (be with vs_gas_readings := gs) = OK u /\
    FOLDR (dft_exec_cons target_fuel C') OK scheduled be = OK b0 /\
    ALL_DISTINCT (MAP FST obs) /\ ALL_DISTINCT keys /\
    LENGTH keys = LENGTH vals /\
    EVERY (\(key,w).
      ALOOKUP obs key = NONE \/ ALOOKUP obs key = SOME w)
      (ZIP (keys,vals)) /\
    trace_gas
      (trace_block p d source_fuel C func
        (bb with bb_instructions := TAKE (LENGTH ps + LENGTH pre) bb.bb_instructions)
        (be with vs_gas_readings := gs)) = ZIP (keys,vals) /\
    EVERY (\kw. MEM kw obs)
      (trace_gas
        (trace_block p d target_fuel C' func'
          (bb' with bb_instructions := TAKE (LENGTH ps + LENGTH scheduled) bb'.bb_instructions) be)) ==>
    (!op. MEM op i.inst_operands ==> eval_operand op u = eval_operand op b0) /\
    (!callee args.
      setup_callee callee args (u with vs_gas_readings := b0.vs_gas_readings) =
      setup_callee callee args b0)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all trace_agrees_lookup_fill >> strip_tac >>
  drule_all native_invoke_caller_common_oracle >> simp[]
QED
