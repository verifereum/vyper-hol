Theory cseBlockSimulationProps
Ancestors cseAssignProps cseZeroReplayProps cseTransformProps cseDefs

(* For eligible opcodes well-formedness fixes the output arity. *)
Theorem cse_same_opcode_zero_outputs:
 inst_wf inst /\ inst_wf src /\ src.inst_opcode = inst.inst_opcode /\
 inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> BUMP /\
 inst.inst_outputs = [] ==> src.inst_outputs = []
Proof
 strip_tac >> qpat_x_assum `inst_wf inst` mp_tac >>
 simp[venomWfTheory.inst_wf_def] >>
 Cases_on `inst.inst_opcode` >> simp[] >> rpt strip_tac >>
 gvs[venomWfTheory.inst_wf_def]
QED

Theorem cse_available_zero_replay:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts fn) /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 get_instruction bb s.vs_inst_idx = SOME inst /\
 inst_wf inst /\ inst_wf src /\ inst.inst_outputs = [] /\ src.inst_outputs = [] /\
 FLOOKUP (ae_lookup_inst fn bb.bb_label s.vs_inst_idx)
   (mk_expr (dfg_build_function fn) inst) = SOME xs /\ MEM src xs /\
 operand_ids_match
   (compute_canon (dfg_build_function fn) (avail_analyze fn) fn)
   (dfg_build_function fn) inst src ==>
 (?e. step_inst n ctx inst s = Error e) \/ step_inst n ctx inst s = OK s
Proof
 strip_tac >>
 drule_all cseHistoryPropsTheory.cse_prefix_exec_avail_interval >> strip_tac >>
 `MEM (CseStep m sb src u v) events` by gvs[listTheory.MEM_APPEND] >>
 drule_all cseHistoryPropsTheory.cse_prefix_event_provenance >> simp[] >> strip_tac >>
 `MEM src (fn_insts fn)` by
   (irule (cj 1 cseSourcePropsTheory.cse_avail_source_provenance) >>
    metis_tac[availExprDefsTheory.ae_lookup_inst_def]) >>
 `~is_pseudo src.inst_opcode /\ src.inst_opcode <> ASSIGN /\
  ~is_terminator src.inst_opcode /\ ~avail_nonidempotent src.inst_opcode /\
  ~has_conflicting_effects src.inst_opcode /\
  mk_expr (dfg_build_function fn) inst = mk_expr (dfg_build_function fn) src` by
   gvs[availExprProofsTheory.avail_source_birth_def] >>
 `inst.inst_opcode = src.inst_opcode` by
   metis_tac[cseReplayPropsTheory.mk_expr_root_inversion] >>
 `src.inst_opcode <> PHI /\ inst.inst_opcode <> PHI /\ LENGTH src.inst_outputs <= 1` by
   (simp[] >> strip_tac >> gvs[venomInstTheory.is_pseudo_def]) >>
 `~is_commutative inst.inst_opcode` by metis_tac[cse_zero_not_commutative] >>
 `MAP (\op. eval_operand op u) src.inst_operands =
    MAP (\op. eval_operand op s) inst.inst_operands` by
   (drule_all cse_final_source_interval_operand_alignment >> simp[]) >>
 `root_effects (mk_expr (dfg_build_function fn) inst) =
    read_effects inst.inst_opcode UNION write_effects inst.inst_opcode` by
   (simp[availExprDefsTheory.mk_expr_def, Once availExprDefsTheory.mk_operand_expr_def,
         availExprDefsTheory.canon_expr_def, availExprDefsTheory.root_effects_def] >>
    IF_CASES_TAC >> simp[availExprDefsTheory.root_effects_def]) >>
 `~is_alloca_op src.inst_opcode` by
   (irule cseObservationPropsTheory.cse_prefix_step_allocation_free >>
    goal_assum (drule_at Any) >> simp[] >>
    metis_tac[]) >>
 `cse_prefix ctx fn fuel0 s0 (pre ++ [CseStep m sb src u v])
    (CseExec m sb (v with vs_inst_idx := SUC u.vs_inst_idx))` by
   (irule cseExecutionPropsTheory.cse_prefix_ordinary_extend >> simp[]) >>
 qpat_assum `step_inst m ctx src u = OK v`
   (mp_then Any mp_tac cseObservationPropsTheory.cse_step_read_observations) >>
 simp[] >> strip_tac >>
 qpat_assum `cse_prefix _ _ _ _ (pre ++ [CseStep m sb src u v]) _`
   (mp_then Any mp_tac cseObservationPropsTheory.cse_prefix_interval_observations) >>
 simp[cseHistoryPropsTheory.cse_phase_state_def, listTheory.APPEND_ASSOC] >>
 disch_then (qspecl_then [`post`, `CseExec n bb s`,
   `mk_expr (dfg_build_function fn) inst`] mp_tac) >>
 simp[cseHistoryPropsTheory.cse_phase_state_def] >> strip_tac >>
 `u.vs_call_ctx = s.vs_call_ctx` by
   gvs[cseObservationPropsTheory.cse_fixed_observation_def] >>
 `(inst.inst_opcode = RETURNDATACOPY ==> u.vs_returndata = s.vs_returndata)` by
   (strip_tac >>
    gvs[venomEffectsTheory.read_effects_def, venomEffectsTheory.write_effects_def,
        venomEffectsTheory.empty_effects_def,
        cseObservationPropsTheory.cse_effect_observation_def]) >>
 `(?e. step_inst n ctx inst s = Error e) \/
  (?t. step_inst n ctx inst s = OK t)` by
   (metis_tac[cse_zero_result_normal]) >>
 gvs[] >>
 `t = s` by (irule cse_zero_history_replay >> simp[] >> metis_tac[]) >> simp[]
QED


Theorem cse_available_nop_replacement:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts fn) /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 get_instruction bb s.vs_inst_idx = SOME inst /\
 inst_wf inst /\ inst_wf src /\ inst.inst_outputs = [] /\ src.inst_outputs = [] /\
 FLOOKUP (ae_lookup_inst fn bb.bb_label s.vs_inst_idx)
   (mk_expr (dfg_build_function fn) inst) = SOME xs /\ MEM src xs /\
 operand_ids_match
   (compute_canon (dfg_build_function fn) (avail_analyze fn) fn)
   (dfg_build_function fn) inst src ==>
 (?e. step_inst n ctx inst s = Error e) \/
 lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
   (step_inst n ctx inst s) (step_inst n ctx (mk_nop_inst inst) s)
Proof
 strip_tac >> drule_all cse_available_zero_replay >> strip_tac >> simp[] >>
 `step_inst n ctx (mk_nop_inst inst) s = OK s` by
   (irule venomInstPropsTheory.step_nop_identity >>
    simp[passSharedDefsTheory.mk_nop_inst_def]) >>
 simp[stateEquivTheory.lift_result_def, stateEquivPropsTheory.state_equiv_refl]
QED

Theorem cse_prefix_inst_replacement:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts fn) /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 get_instruction bb s.vs_inst_idx = SOME inst ==>
 (?e. step_inst n ctx inst s = Error e) \/
 lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
   (step_inst n ctx inst s)
   (step_inst n ctx
     (cse_inst cutoff ids (compute_canon (dfg_build_function fn) (avail_analyze fn) fn)
       (dfg_build_function fn,
        df_at NONE (avail_analyze fn) bb.bb_label s.vs_inst_idx) inst) s)
Proof
 strip_tac >>
 `MEM inst (fn_insts fn)` by
   (drule_all cseExecutionPropsTheory.cse_prefix_exec_control >> strip_tac >>
    simp[venomInstTheory.fn_insts_def] >>
    irule venomInstTheory.fmp_fn_insts_blocks_intro >>
    gvs[venomInstTheory.get_instruction_def, AllCaseEqs()] >>
    metis_tac[venomExecPropsTheory.lookup_block_MEM, listTheory.EL_MEM]) >>
 `inst_wf inst` by
   (gvs[venomWfTheory.fn_inst_wf_def, venomInstTheory.fn_insts_def,
        venomWfPropsTheory.fn_insts_blocks_flat,
        listTheory.EVERY_MEM, listTheory.MEM_FLAT, listTheory.MEM_MAP] >> metis_tac[]) >>
 qabbrev_tac `changed = cse_inst cutoff ids
   (compute_canon (dfg_build_function fn) (avail_analyze fn) fn)
   (dfg_build_function fn,
    df_at NONE (avail_analyze fn) bb.bb_label s.vs_inst_idx) inst` >>
 Cases_on `changed = inst`
 >- (simp[] >> disj2_tac >> irule passSimulationPropsTheory.lift_result_refl >>
     simp[stateEquivPropsTheory.state_equiv_refl,
          stateEquivPropsTheory.execution_equiv_refl]) >>
 `?src xs. FLOOKUP (ae_lookup_inst fn bb.bb_label s.vs_inst_idx)
     (mk_expr (dfg_build_function fn) inst) = SOME xs /\ MEM src xs /\
   operand_ids_match
     (compute_canon (dfg_build_function fn) (avail_analyze fn) fn)
     (dfg_build_function fn) inst src /\
   ((?x y. inst.inst_outputs = [x] /\ src.inst_outputs = [y] /\
      changed = mk_assign_inst inst (Var y)) \/
    (inst.inst_outputs = [] /\ changed = mk_nop_inst inst))` by
   (metis_tac[cse_inst_replay_cases, availExprDefsTheory.ae_lookup_inst_def]) >>
 `MEM src (fn_insts fn) /\
  avail_source_birth (dfg_build_function fn)
    (mk_expr (dfg_build_function fn) inst) src src` by
   (irule cseSourcePropsTheory.cse_avail_source_provenance >>
    metis_tac[availExprDefsTheory.ae_lookup_inst_def]) >>
 `inst_wf src` by
   (gvs[venomWfTheory.fn_inst_wf_def, venomInstTheory.fn_insts_def,
        venomWfPropsTheory.fn_insts_blocks_flat,
        listTheory.MEM_FLAT, listTheory.MEM_MAP] >> metis_tac[])
 >- (gvs[] >> irule cse_available_assign_replacement >> metis_tac[]) >>
 `src.inst_opcode = inst.inst_opcode` by
   (gvs[availExprProofsTheory.avail_source_birth_def] >>
    metis_tac[cseReplayPropsTheory.mk_expr_root_inversion]) >>
 `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> BUMP` by
   (gvs[availExprProofsTheory.avail_source_birth_def,
        availExprDefsTheory.avail_nonidempotent_def,
        venomEffectsTheory.is_nonidempotent_def] >>
    strip_tac >> gvs[venomEffectsTheory.is_nonidempotent_def]) >>
 `src.inst_outputs = []` by metis_tac[cse_same_opcode_zero_outputs] >>
 gvs[] >> irule cse_available_nop_replacement >> metis_tac[]
QED


(* Local instruction law in precisely the prefix simulator's block interface. *)
Theorem cse_prefix_block_replacement:
 wf_function fn /\ fn_inst_wf fn /\ cse_reachable_wf_ssa fn /\
 EVERY (\i. ~is_alloca_op i.inst_opcode) (fn_insts fn) /\
 cse_prefix ctx fn fuel0 s0 events (CseExec n bb s) /\
 state_equiv {} s t /\ get_instruction bb s.vs_inst_idx = SOME inst /\
 get_instruction
   (cse_block_transform cutoff
     (compute_canon (dfg_build_function fn) (avail_analyze fn) fn)
     (dfg_build_function fn) (avail_analyze fn) bb)
   s.vs_inst_idx = SOME j ==>
 (?e. step_inst n ctx inst s = Error e) \/
 lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
   (step_inst n ctx inst s) (step_inst n ctx j t)
Proof
 strip_tac >>
 `t = s` by metis_tac[stateEquivPropsTheory.state_equiv_empty_eq] >>
 gvs[cse_block_transform_def, venomInstTheory.get_instruction_def,
     indexedListsTheory.LENGTH_MAPi, indexedListsTheory.EL_MAPi] >>
 irule cse_prefix_inst_replacement >>
 metis_tac[venomInstTheory.get_instruction_def]
QED
