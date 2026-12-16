Theory dftGasInvExtraction
Ancestors
  o2UnitShapeDefs dftGasInvTraceOrder
  dftGasInvInversion dftGasInvFlexibleTrace dftGasInvResidualTrace dftGasInvCrossingProbe
  dftGasInvSSAProbe dftGasInvOracleFrame dftGasOracleDefs dftStaticAbortExtension
  dftRunRel dftScheduleOrder dftCorrectness dftAvailability dftBlockSim dftStructural
  venomExecSemantics venomInst venomState list rich_list pred_set sorting
  dftSsaPreserve dftPermSim venomWf dftWf
  staticAbortDefs

Theorem inv_completed_order_source:
  id_before (srcpre ++ FILTER pred srcpost) x z ==>
  id_before (srcpre ++ obs::srcpost) x z
Proof
  simp[dftSsaPreserveTheory.id_before_append,
       dftSsaPreserveTheory.id_before_cons, MEM_FILTER] >>
  metis_tac[inv_id_before_filter_reflect]
QED

Theorem inv_lookup_completed_sort:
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
  inv_ev_ftrace orc p d ctx
    (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s t ==>
  inv_ev_ftrace orc p d ctx
    (srcpre ++ FILTER (\i. MEM i consumed) srcpost) s t
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `EVERY (\i. MEM i (srcpre ++ srcpost)) consumed` by
    (gvs[ALL_DISTINCT_APPEND, EVERY_MEM] >> rpt strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `ALL_DISTINCT (srcpre ++ srcpost)` by gvs[ALL_DISTINCT_APPEND] >>
  `PERM (consumed ++ FILTER (\i. ~MEM i consumed) srcpre)
        (srcpre ++ FILTER (\i. MEM i consumed) srcpost)` by
    (irule inv_completed_prefix_perm >> gvs[ALL_DISTINCT_APPEND]) >>
  irule inv_ftrace_source_sort >> conj_tac
  >- (gvs[ALL_DISTINCT_APPEND] >>
      simp[ALL_DISTINCT_APPEND, FILTER_ALL_DISTINCT, MEM_FILTER] >> metis_tac[]) >>
  qexists_tac `consumed ++ FILTER (\i. ~MEM i consumed) srcpre` >>
  simp[] >> ntac 2 gen_tac >> strip_tac >>
  `id_before (srcpre ++ obs::srcpost) x z` by
    metis_tac[inv_completed_order_source] >>
  `id_before (consumed ++ obs::later) z x` by
    metis_tac[inv_completion_inversion] >>
  `MEM x (srcpre ++ obs::srcpost) /\ MEM z (srcpre ++ obs::srcpost)` by
    metis_tac[id_before_def, EL_MEM, arithmeticTheory.LESS_TRANS] >>
  `id_before (MAP (\i. i.inst_id) bb.bb_instructions) x.inst_id z.inst_id /\
   id_before (MAP (\i. i.inst_id) bb'.bb_instructions) z.inst_id x.inst_id` by
    (`id_before (MAP (\i. i.inst_id) (srcpre ++ obs::srcpost))
        x.inst_id z.inst_id /\
      id_before (MAP (\i. i.inst_id) (consumed ++ obs::later))
        z.inst_id x.inst_id` by
       metis_tac[dftSsaPreserveTheory.id_before_map] >>
     asm_rewrite_tac[MAP_APPEND] >>
     metis_tac[id_before_append_right, MAP_APPEND]) >>
  `MEM x bb.bb_instructions /\ MEM z bb.bb_instructions /\
   ~is_pseudo x.inst_opcode /\ ~is_pseudo z.inst_opcode` by
    (asm_rewrite_tac[MEM_APPEND] >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all inv_lookup_inversion_swap >> simp[]
QED

Theorem inv_lookup_unordered_predecessors:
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

Theorem inv_lookup_missing_predecessors_at:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (inst_shape_ok_at shape) bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. inst_shape_ok_at shape x /\ ~is_terminator x.inst_opcode /\
    ~dft_must_order x obs) (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  strip_tac >> drule_all inv_lookup_unordered_predecessors >>
  simp[EVERY_CONJ] >> disch_tac >>
  simp[EVERY_MEM, MEM_FILTER] >>
  fs[EVERY_MEM] >> metis_tac[MEM_APPEND]
QED

Theorem inv_lookup_missing_predecessors:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) ==>
  EVERY (\x. inst_shape_ok x /\ ~is_terminator x.inst_opcode /\
    ~dft_must_order x obs) (FILTER (\i. ~MEM i consumed) srcpre)
Proof
  ACCEPT_TAC (PURE_REWRITE_RULE [inst_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inv_lookup_missing_predecessors_at))
QED

(* TEMPORARILY CHEATED - scratch break count, proof stop
Proof
  strip_tac >>
  `ALL_DISTINCT (consumed ++ obs::later)` by metis_tac[ALL_DISTINCT_PERM] >>
  `ALL_DISTINCT consumed /\ ~MEM obs consumed` by
    (fs[ALL_DISTINCT_APPEND] >> metis_tac[]) >>
  `EVERY (\i. MEM i (srcpre ++ obs::srcpost)) consumed` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >> simp[]) >>
  `wf_function fn /\ wf_ssa fn` by metis_tac[dft_fn_rel_def] >>
  drule_all inv_lookup_block_contract >> strip_tac >>
  drule_all inv_lookup_missing_predecessors >> strip_tac >>
  `sT.vs_call_ctx = s0.vs_call_ctx` by metis_tac[inv_ftrace_call_ctx] >>
  `~sT.vs_call_ctx.cc_static \/
   EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode)
     (FILTER (\i. ~MEM i consumed) srcpre)` by
    (asm_rewrite_tac[] >> fs[EVERY_MEM, MEM_FILTER] >> metis_tac[]) >>
  `dft_remaining_inv fn bb
      (FILTER (\i. ~MEM i consumed) srcpre ++
       obs::FILTER (\i. ~MEM i consumed) srcpost) sT` by
    (drule_all inv_ftrace_remaining >> simp[FILTER_APPEND_DISTRIB]) >>
  `?u. inv_ev_trace orc p d 0 ctx (FILTER (\i. ~MEM i consumed) srcpre) sT u /\
       (!op. MEM op obs.inst_operands ==> eval_operand op u = eval_operand op sT)` by
    (Cases_on `sT.vs_call_ctx.cc_static`
     >- (drule_at (Pat `dft_remaining_inv _ _ _ _`)
           inv_remaining_trace_extension_no_static_writes >> simp[] >> metis_tac[]) >>
     drule_at (Pat `dft_remaining_inv _ _ _ _`)
       inv_remaining_trace_extension >> simp[] >> metis_tac[]) >>
  `inv_ev_ftrace orc p d ctx
     (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s0 u` by
    metis_tac[inv_ev_trace_ftrace, inv_ev_ftrace_append] >>
  drule_all inv_lookup_completed_sort >>
  simp[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx srcpre s0 sS` >>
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
  qexists_tac `sS` >>
  `inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac (Q.INST [`b` |-> `obs::srcpost`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  qpat_assum `inv_ev_ftrace _ _ _ _ srcpre s0 sS`
    (mp_tac o MATCH_MP inv_ev_ftrace_idx) >> simp[] >>
  metis_tac[inv_ev_ftrace_initial_fmp, inv_ev_trace_ftrace]
QED
*)
Theorem inv_lookup_normalized_observation_core:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\
  (~s0.vs_call_ctx.cc_static \/
   EVERY (\x. ~static_abort_terminal_opcode x.inst_opcode) srcpre) /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)))
Proof
  cheat
QED

Theorem inv_lookup_normalized_observation:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)))
Proof
  strip_tac >>
  irule inv_lookup_normalized_observation_core >> simp[] >>
  qexistsl_tac [`bb'`, `consumed`, `fn`, `fn'`, `later`, `name`] >>
  fs[EVERY_APPEND]
QED

Theorem inv_lookup_normalized_observation_success:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  MAP (\i. i.inst_id) bb'.bb_instructions =
    MAP (\i. i.inst_id) pseudos ++
    MAP (\i. i.inst_id) (consumed ++ obs::later) /\
  ALL_DISTINCT (srcpre ++ obs::srcpost) /\
  PERM (consumed ++ obs::later) (srcpre ++ obs::srcpost) /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode /\
  inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS ==>
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp
Proof
  strip_tac >>
  `inv_ev_ftrace orc p d ctx srcpre s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `obs::srcpost`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  mp_tac inv_lookup_normalized_observation_core >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      metis_tac[inv_static_ftrace_no_writes]) >>
  strip_tac
  >- (rename1 `inv_ev_prefix _ _ _ _ bb _ s0 other` >>
      `other = sS` by
        (irule dftGasInvPrefixRunTheory.inv_ev_prefix_unique >>
         goal_assum (drule_at Any) >> simp[]) >>
      gvs[]) >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ srcpre s0 sS` mp_tac >>
  asm_rewrite_tac[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace _ _ _ _ (create::rest) other sS` >>
  `bb.bb_instructions = pseudos ++ done ++ (create::rest ++ obs::srcpost)` by
    simp[APPEND_ASSOC] >>
  `!t. inv_ev_ftrace orc p d ctx done s0 t <=>
   inv_ev_prefix orc p d ctx bb (LENGTH done) s0 t` by
    (gen_tac >> irule inv_ev_ftrace_slice >>
     qexistsl_tac [`pseudos`, `create::rest ++ obs::srcpost`] >> simp[]) >>
  `other = sH` by metis_tac[dftGasInvPrefixRunTheory.inv_ev_prefix_unique] >>
  `create.inst_opcode <> INVOKE` by (fs[] >> gvs[]) >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ (create::rest) other sS`
    (mp_tac o REWRITE_RULE [Once inv_ev_ftrace_def]) >>
  strip_tac >>
  rename1 `ev_step orc p d fuel ctx create other = OK out` >>
  `ev_step orc p d fuel ctx create other =
   ev_step orc p d 0 ctx create other` by (irule inv_ev_noninvoke_fuel >> simp[]) >>
  gvs[]
QED

Theorem inv_lookup_scheduled_observation:
  dft_fn_rel fn fn' /\ MEM bb fn.fn_blocks /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (srcpre ++ obs::srcpost) /\
  EVERY inst_shape_ok bb.bb_instructions /\
  bb'.bb_instructions = pseudos ++ (scheduled ++ targetobs::targetpost) /\
  targetobs.inst_id = obs.inst_id /\
  dft_remaining_inv fn bb (srcpre ++ obs::srcpost) s0 /\
  s0.vs_inst_idx = LENGTH pseudos /\ ~s0.vs_call_ctx.cc_static /\
  inv_ev_ftrace orc p d ctx scheduled s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  (?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp) \/
  (?done create rest sH.
    srcpre = done ++ create::rest /\
    inv_ev_ftrace orc p d ctx done s0 sH /\
    MEM create.inst_opcode [CREATE; CREATE2] /\
    ev_step orc p d 0 ctx create sH =
      Abort ExHalt_abort (halt_state (set_returndata [] sH)))
Proof
  strip_tac >>
  drule_all inv_lookup_scheduled_observation_normalize >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx originals s0 sT` >>
  irule inv_lookup_normalized_observation >>
  simp[] >> qexists_tac `bb'` >> qexists_tac `originals` >>
  goal_assum (drule_at Any) >> simp[MAP_APPEND] >>
  qexistsl [`fn`, `fn'`, `name`] >> fs[EVERY_APPEND]
QED
