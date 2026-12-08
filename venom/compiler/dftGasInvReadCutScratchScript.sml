Theory dftGasInvReadCutScratch
Ancestors
  dftGasInvReadCutFrameScratch dftGasInvMemoryObservation
  dftGasInvExtraction dftGasInvFlexibleTrace dftGasInvTerminalReach
  dftGasInvPairedHistory dftGasInvPairedPrefix dftGasInvPrefixReach
  dftGasInvReachAvailability dftGasInvOracleFrame
  dftScheduleOrder dftStructural dftRunRel dftWf
  o1PassContract unitShapeDefs venomInst venomExecProofs list rich_list sorting

Triviality inv_split_pseudo_filters:
  EVERY (\i. is_pseudo i.inst_opcode) pseudos /\
  EVERY (\i. ~is_pseudo i.inst_opcode) instructions ==>
  FILTER (\i. is_pseudo i.inst_opcode) (pseudos ++ instructions) = pseudos /\
  FILTER (\i. ~is_pseudo i.inst_opcode) (pseudos ++ instructions) = instructions
Proof
  strip_tac >>
  `FILTER (\i. is_pseudo i.inst_opcode) pseudos = pseudos /\
   FILTER (\i. ~is_pseudo i.inst_opcode) pseudos = [] /\
   FILTER (\i. is_pseudo i.inst_opcode) instructions = [] /\
   FILTER (\i. ~is_pseudo i.inst_opcode) instructions = instructions` by
    (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
  asm_rewrite_tac[FILTER_APPEND_DISTRIB, APPEND_NIL, APPEND]
QED

Triviality inv_scheduled_body_from_block:
  dft_fn_rel fn fn' /\
  lookup_block name fn.fn_blocks = SOME bb /\
  lookup_block name fn'.fn_blocks = SOME bb' /\
  FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos /\
  bb'.bb_instructions = pseudos ++ scheduled ==>
  EVERY (from_block bb.bb_instructions) scheduled
Proof
  strip_tac >> drule_all dft_fn_rel_lookup_order >>
  simp[dft_block_rel_def] >> metis_tac[APPEND_11]
QED

Triviality inv_source_prefix_outputs:
  !xs ys.
    ALL_DISTINCT (MAP (\i. i.inst_id) bi) /\
    EVERY (\i. MEM i bi) xs /\ EVERY (from_block bi) ys /\
    MAP (\i. i.inst_id) xs = MAP (\i. i.inst_id) ys ==>
    MAP (\i. i.inst_outputs) xs = MAP (\i. i.inst_outputs) ys
Proof
  Induct >> Cases_on `ys` >> simp[] >> rpt strip_tac >>
  first_x_assum drule_all >> simp[] >>
  metis_tac[from_block_id_cases, flip_operands_inst_outputs]
QED

Theorem inv_lookup_scheduled_cut_vars:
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
  ?sS. inv_ev_prefix orc p d ctx bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!v. ((?i. MEM i (pseudos ++ srcpre) /\ MEM v i.inst_outputs) <=>
          (?i. MEM i (pseudos ++ scheduled) /\ MEM v i.inst_outputs)) ==>
         eval_operand (Var v) sS = eval_operand (Var v) sT) /\
    sS.vs_initial_fmp = sT.vs_initial_fmp /\
    sS.vs_outcomes = sT.vs_outcomes /\ sS.vs_requests = sT.vs_requests
Proof
  strip_tac >> drule_all inv_lookup_scheduled_observation_normalize >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d ctx originals s0 sT` >>
  `LENGTH originals = LENGTH scheduled` by
    metis_tac[inv_ev_ftrace_idx, arithmeticTheory.EQ_ADD_LCANCEL] >>
  `MAP (\i. i.inst_id) originals = MAP (\i. i.inst_id) scheduled` by
    (qpat_x_assum `MAP _ bb'.bb_instructions = _` mp_tac >>
     asm_rewrite_tac[MAP_APPEND, APPEND_11] >>
     simp[APPEND_11_LENGTH]) >>
  `EVERY (\i. MEM i bb.bb_instructions) originals` by
    (simp[EVERY_MEM] >> gen_tac >> strip_tac >>
     drule PERM_MEM_EQ >> disch_then (qspec_then `i` mp_tac) >>
     simp[] >> metis_tac[]) >>
  `EVERY (from_block bb.bb_instructions) scheduled` by
    (`FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos` by
       metis_tac[inv_split_pseudo_filters] >>
     `EVERY (from_block bb.bb_instructions) (scheduled ++ targetobs::targetpost)` by
       metis_tac[inv_scheduled_body_from_block] >>
     fs[EVERY_APPEND]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, wf_fn_block_inst_ids_distinct] >>
  `MAP (\i. i.inst_outputs) originals = MAP (\i. i.inst_outputs) scheduled` by
    metis_tac[inv_source_prefix_outputs] >>
  mp_tac (Q.INST [`consumed` |-> `originals`]
    inv_lookup_normalized_observation_core_vars) >>
  asm_rewrite_tac[] >> strip_tac >>
  qexists_tac `sS` >> asm_rewrite_tac[] >> rpt strip_tac >>
  `(?i. MEM i scheduled /\ MEM v i.inst_outputs) <=>
   (?i. MEM i originals /\ MEM v i.inst_outputs)` by
    (qpat_assum `MAP (\i. i.inst_outputs) originals = _`
       (mp_tac o Q.AP_TERM `\outs. MEM v (FLAT outs)`) >>
     simp[MEM_FLAT, MEM_MAP] >> metis_tac[]) >>
  qpat_x_assum `!v. _ ==> eval_operand (Var v) sS = eval_operand (Var v) sT`
    (irule o Q.SPEC `v`) >>
  fs[MEM_APPEND] >> metis_tac[]
QED

Theorem read_cut_vars_agree:
  LIST_REL (\fn fn'. fn' = dft_fn fn) C.ctx_functions C'.ctx_functions /\
  LIST_REL dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  ev_reachable orc initial C' p d fn' inst t /\
  inv_memory_observation inst.inst_opcode ==>
  ?fn sS bb bb'. MEM fn C.ctx_functions /\ fn' = dft_fn fn /\ dft_fn_rel fn fn' /\
    ev_reachable orc initial C p d fn inst sS /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block t.vs_current_bb fn'.fn_blocks = SOME bb' /\
    sS.vs_current_bb = t.vs_current_bb /\
    sS.vs_initial_fmp = t.vs_initial_fmp /\
    sS.vs_outcomes = t.vs_outcomes /\ sS.vs_requests = t.vs_requests /\
    !v. ((?y. MEM y (TAKE sS.vs_inst_idx bb.bb_instructions) /\ MEM v y.inst_outputs) <=>
         (?y. MEM y (TAKE t.vs_inst_idx bb'.bb_instructions) /\ MEM v y.inst_outputs)) ==>
        eval_operand (Var v) sS = eval_operand (Var v) t
Proof
  strip_tac >> drule inv_paired_history >> disch_then (qspec_then `C` mp_tac) >>
  simp[] >> strip_tac >>
  drule_all inv_paired_prefix_cut >> strip_tac
  >- metis_tac[inv_memory_observation_nonpseudo] >>
  `MEM bb fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = pseudos /\
   FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = sourcebody` by
    metis_tac[inv_split_pseudo_filters] >>
  `from_block bb.bb_instructions inst` by
    (`EVERY (from_block bb.bb_instructions) (scheduled ++ inst::targetpost)` by
       metis_tac[inv_scheduled_body_from_block] >>
     fs[EVERY_APPEND]) >>
  `MEM inst bb.bb_instructions` by metis_tac[inv_memory_observation_original] >>
  `MEM inst sourcebody` by
    (gvs[EVERY_MEM] >> metis_tac[MEM_APPEND, inv_memory_observation_nonpseudo]) >>
  `?srcpre srcpost. sourcebody = srcpre ++ inst::srcpost` by metis_tac[MEM_SPLIT] >>
  `EVERY inst_shape_ok bb.bb_instructions` by
    (fs[o1_ctx_shape_def, EVERY_MEM] >>
     first_x_assum (drule_then assume_tac) >>
     fs[o1_fn_shape_def, fn_shape_ok_def, EVERY_MEM, fn_insts_def] >>
     rpt strip_tac >> first_x_assum irule >>
     simp[fn_insts_blocks_MEM] >> qexists_tac `bb` >> simp[]) >>
  `~s0.vs_call_ctx.cc_static` by
    (irule inv_ev_reachable_nonstatic >> goal_assum (drule_at Any) >>
     gvs[o1_run_state_ok_def]) >>
  `dft_remaining_inv fn bb sourcebody s0` by
    (`s0.vs_inst_idx = LENGTH (FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions)` by simp[] >>
     drule_all inv_ev_reachable_source_initialized >> simp[]) >>
  `?sS. inv_ev_prefix orc p d C bb (LENGTH srcpre) s0 sS /\
    sS.vs_inst_idx = LENGTH pseudos + LENGTH srcpre /\
    (!v. ((?i. MEM i (pseudos ++ srcpre) /\ MEM v i.inst_outputs) <=>
          (?i. MEM i (pseudos ++ scheduled) /\ MEM v i.inst_outputs)) ==>
         eval_operand (Var v) sS = eval_operand (Var v) t) /\
    sS.vs_initial_fmp = t.vs_initial_fmp /\
    sS.vs_outcomes = t.vs_outcomes /\ sS.vs_requests = t.vs_requests` by
    (irule inv_lookup_scheduled_cut_vars >> simp[] >>
     goal_assum (drule_at Any) >> simp[] >>
     qexistsl_tac [`bb'`, `fn'`, `s0.vs_current_bb`, `inst`, `targetpost`] >>
     gvs[] >>
     rule_assum_tac (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
     pure_asm_rewrite_tac [GSYM APPEND_ASSOC, APPEND]) >>
  suspend "reachable"
QED

Resume read_cut_vars_agree[reachable]:
  `inv_ev_ftrace orc p d C srcpre s0 sS` by
    (qspecl_then [`srcpre`, `pseudos`, `s0`, `sS`] mp_tac
       (Q.INST [`b` |-> `inst::srcpost`, `ctx` |-> `C`] inv_ev_ftrace_slice) >>
     simp[APPEND_ASSOC]) >>
  `sS.vs_current_bb = s0.vs_current_bb /\ t.vs_current_bb = s0.vs_current_bb` by
    metis_tac[inv_ev_ftrace_current_bb] >>
  `bb.bb_label = s0.vs_current_bb` by metis_tac[lookup_block_label] >>
  `get_instruction bb sS.vs_inst_idx = SOME inst` by
    simp[get_instruction_def, EL_APPEND_EQN] >>
  `ev_reachable orc initial C p d fn inst sS` by
    (irule inv_ev_prefix_reachable >>
     qexistsl_tac [`bb`, `startinst`, `LENGTH srcpre`, `s0`] >> simp[]) >>
  `t.vs_inst_idx = LENGTH pseudos + LENGTH scheduled` by
    metis_tac[inv_ev_ftrace_idx] >>
  `TAKE sS.vs_inst_idx bb.bb_instructions = pseudos ++ srcpre /\
   TAKE t.vs_inst_idx bb'.bb_instructions = pseudos ++ scheduled` by
    (qspecl_then [`pseudos ++ srcpre`, `inst::srcpost`] mp_tac TAKE_LENGTH_APPEND >>
     qspecl_then [`pseudos ++ scheduled`, `inst::targetpost`] mp_tac TAKE_LENGTH_APPEND >>
     simp[APPEND_ASSOC]) >>
  qexistsl_tac [`fn`, `sS`, `bb`, `bb'`] >>
  qpat_x_assum `fn' = dft_fn fn` SUBST_ALL_TAC >> asm_rewrite_tac[]
QED

Finalise read_cut_vars_agree
