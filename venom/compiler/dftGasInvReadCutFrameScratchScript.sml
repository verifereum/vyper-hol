Theory dftGasInvReadCutFrameScratch
Ancestors
  dftGasInvObservationOracle dftGasInvExtraction dftGasInvInversion
  dftGasInvFlexibleTrace dftGasInvResidualTrace dftGasInvCallPartner
  dftStaticAbortExtension dftRunRel venomState venomWf venomWfProps dftWf
  list sorting

Theorem inv_ev_ftrace_nonoutput_vars:
  !xs s t.
    inv_ev_ftrace orc p d ctx xs s t ==>
    !v. EVERY (\i. ~MEM v i.inst_outputs) xs ==>
      eval_operand (Var v) t = eval_operand (Var v) s
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt strip_tac >>
  first_x_assum drule >> disch_then (qspec_then `v` mp_tac) >> simp[] >>
  `lookup_var v u = lookup_var v s` by
    metis_tac[inv_ev_noninvoke_nonoutput, inv_ev_call_lookup_outside] >>
  fs[eval_operand_def, lookup_var_def]
QED

Triviality inv_joined_traces_nonoutput_vars:
  inv_ev_ftrace orc p d ctx xs sS u /\
  inv_ev_ftrace orc p d ctx ys sT u /\
  EVERY (\i. ~MEM v i.inst_outputs) (xs ++ ys) ==>
  eval_operand (Var v) sS = eval_operand (Var v) sT
Proof
  simp[EVERY_APPEND] >> strip_tac >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ xs sS u`
    (mp_tac o MATCH_MP inv_ev_ftrace_nonoutput_vars) >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ ys sT u`
    (mp_tac o MATCH_MP inv_ev_ftrace_nonoutput_vars) >>
  metis_tac[]
QED

Triviality inv_cut_crossings_nonoutput:
  ssa_form fn /\ MEM bb fn.fn_blocks /\
  bb.bb_instructions = pseudos ++ (srcpre ++ obs::srcpost) /\
  ALL_DISTINCT bb.bb_instructions /\
  EVERY (\i. MEM i (srcpre ++ srcpost)) consumed /\
  ((?i. MEM i (pseudos ++ srcpre) /\ MEM v i.inst_outputs) <=>
   (?i. MEM i (pseudos ++ consumed) /\ MEM v i.inst_outputs)) ==>
  EVERY (\i. ~MEM v i.inst_outputs)
    (FILTER (\i. ~MEM i consumed) srcpre ++ FILTER (\i. MEM i consumed) srcpost)
Proof
  strip_tac >>
  `!x y. MEM x bb.bb_instructions /\ MEM y bb.bb_instructions /\
          MEM v x.inst_outputs /\ MEM v y.inst_outputs ==> x = y` by
    metis_tac[ssa_form_output_unique] >>
  `!i. (MEM i srcpre ==> ~MEM i pseudos) /\
       (MEM i srcpost ==> ~MEM i pseudos /\ ~MEM i srcpre)` by
    (qpat_x_assum `ALL_DISTINCT bb.bb_instructions` mp_tac >>
     asm_rewrite_tac[] >> simp[ALL_DISTINCT_APPEND, MEM_APPEND] >>
     metis_tac[]) >>
  qpat_x_assum `!x y. MEM x bb.bb_instructions /\ _ ==> _` mp_tac >>
  asm_rewrite_tac[] >>
  simp[EVERY_MEM, MEM_APPEND, MEM_FILTER] >>
  fs[EVERY_MEM, MEM_APPEND] >> metis_tac[]
QED

Theorem inv_lookup_normalized_observation_core_vars:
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
   EVERY (\x. ~MEM x.inst_opcode [SSTORE; TSTORE; LOG]) srcpre) /\
  inv_ev_ftrace orc p d ctx consumed s0 sT /\
  inv_memory_observation obs.inst_opcode ==>
  ?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!v. ((?i. MEM i (pseudos ++ srcpre) /\ MEM v i.inst_outputs) <=>
          (?i. MEM i (pseudos ++ consumed) /\ MEM v i.inst_outputs)) ==>
         eval_operand (Var v) sS = eval_operand (Var v) sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp /\
    sS.vs_outcomes = sT.vs_outcomes /\ sS.vs_requests = sT.vs_requests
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
   EVERY (\x. ~MEM x.inst_opcode [SSTORE; TSTORE; LOG])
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
  drule_all inv_completed_observation_oracle >> strip_tac >>
  qexists_tac `sS` >> asm_rewrite_tac[] >>
  `ssa_form fn /\ ALL_DISTINCT bb.bb_instructions` by
    metis_tac[dft_fn_rel_def, wf_ssa_def, wf_fn_block_inst_ids_distinct,
              ALL_DISTINCT_MAP] >>
  rpt strip_tac >>
  `EVERY (\i. ~MEM v i.inst_outputs)
     (FILTER (\i. ~MEM i consumed) srcpre ++
      FILTER (\i. MEM i consumed) srcpost)` by
    (irule inv_cut_crossings_nonoutput >>
     conj_tac
     >- (qpat_x_assum `EVERY (\i. MEM i (srcpre ++ obs::srcpost)) consumed` mp_tac >>
         qpat_x_assum `~MEM obs consumed` mp_tac >>
         POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM] >> metis_tac[]) >>
     qexistsl_tac [`bb`, `fn`, `obs`, `pseudos`] >> simp[]) >>
  `inv_ev_ftrace orc p d ctx (FILTER (\i. ~MEM i consumed) srcpre) sT u` by
    metis_tac[inv_ev_trace_ftrace] >>
  drule_all inv_joined_traces_nonoutput_vars >> simp[]
QED
