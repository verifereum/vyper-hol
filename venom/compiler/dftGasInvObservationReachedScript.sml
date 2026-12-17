Theory dftGasInvObservationReached
Ancestors
  dftGasInvTraceOrder dftGasInvInversion dftGasInvFlexibleTrace
  dftSsaPreserve list

Theorem inv_lookup_normalized_observation_reached:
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
  s0.vs_inst_idx = LENGTH pseudos /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_ev_trace orc p d 0 ctx (FILTER (\i. ~MEM i consumed) srcpre) sT u /\
  (!op. MEM op obs.inst_operands ==> eval_operand op u = eval_operand op sT) ==>
  ?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!op. MEM op obs.inst_operands ==> eval_operand op sS = eval_operand op sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp
Proof
  strip_tac >>
  `inv_ev_ftrace orc p d ctx
     (consumed ++ FILTER (\i. ~MEM i consumed) srcpre) s0 u` by
    metis_tac[inv_ev_trace_ftrace, inv_ev_ftrace_append] >>
  drule_all dftGasInvTraceOrderTheory.inv_lookup_completed_sort >>
  rewrite_tac[inv_ev_ftrace_append] >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx srcpre s0 sS` >>
  `EVERY (\z. MEM z bb.bb_instructions /\ ~is_pseudo z.inst_opcode /\
     id_before (MAP (\i. i.inst_id) bb.bb_instructions) obs.inst_id z.inst_id /\
     id_before (MAP (\i. i.inst_id) bb'.bb_instructions) z.inst_id obs.inst_id)
     (FILTER (\i. MEM i consumed) srcpost)` by
    (simp[EVERY_MEM, MEM_FILTER] >> gen_tac >> strip_tac >>
     `MEM z bb.bb_instructions /\ ~is_pseudo z.inst_opcode` by
       (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
     asm_rewrite_tac[MAP_APPEND] >>
     simp[id_before_append, id_before_cons, MEM_MAP] >> metis_tac[]) >>
  `MEM obs bb.bb_instructions /\ ~is_pseudo obs.inst_opcode` by
    (fs[EVERY_MEM] >> metis_tac[MEM_APPEND, MEM]) >>
  drule_all inv_lookup_trailing_trace_frame >> strip_tac >>
  qexists_tac `sS` >>
  conj_tac
  >- (`inv_ev_ftrace orc p d ctx srcpre s0 sS <=>
       inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS` by
        (irule inv_ev_ftrace_slice >>
         qexistsl_tac [`pseudos`, `obs::srcpost`] >> simp[APPEND_ASSOC]) >>
      fs[]) >>
  conj_tac
  >- metis_tac[inv_ev_ftrace_idx] >>
  conj_tac
  >- metis_tac[] >>
  metis_tac[inv_ev_ftrace_initial_fmp]
QED
